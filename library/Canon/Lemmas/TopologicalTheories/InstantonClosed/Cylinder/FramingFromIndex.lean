/-
The index of a linear map on admitted spaces, read off borders and kernel bases.
-/
import Canon.InstantonFloer.Framing
import Canon.InstantonFloer.Closed.Complex
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The index of a linear map on admitted spaces

A map `D` that is linear on a subspace `U0` with values in a subspace `T0` restricts to a linear
map `D0` of these spaces.  When `D` has a framing, the kernel and the cokernel of `D0` have finite
dimension and the index of `D0` is the number of equations of the framing less its number of
unknowns, so two framings agree in this difference.  A basis of the kernel with a basis of a
complement of the image reads the index in the same way.

## Main results

* `FarTopology.InstantonClosed.Cylinder.restrictMap`: the map `D0`.
* `FarTopology.InstantonClosed.Cylinder.index_eq_of_isFraming`: the index from a framing.
* `FarTopology.InstantonClosed.Cylinder.isFraming_of_injective`: a framing from the index.
* `FarTopology.InstantonClosed.Cylinder.exists_bases_iff`: the index from bases.
* `FarTopology.InstantonClosed.Cylinder.exists_isFraming_line`: the framing of a line.
* `FarTopology.InstantonClosed.Cylinder.index_prodMap`: additivity on direct sums.
* `FarTopology.InstantonClosed.Cylinder.hasIndexOne_iff`: index one of a path.
-/

open SingularInstanton Module

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]

/-- The linear map of admitted spaces given by a map linear on the admitted unknowns. -/
def restrictMap {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {D : U → T}
    (hD : IsLinearMap ℝ fun u : U0 => D u) (hmaps : ∀ u ∈ U0, D u ∈ T0) : U0 →ₗ[ℝ] T0 :=
  (hD.mk' (fun u : U0 => D u)).codRestrict T0 fun u => hmaps u u.2

variable {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {D : U → T}
  (hD : IsLinearMap ℝ fun u : U0 => D u) (hmaps : ∀ u ∈ U0, D u ∈ T0)

/-- The restricted map is the given map. -/
@[simp] theorem coe_restrictMap (u : U0) : (restrictMap hD hmaps u : T) = D u := rfl

/-- The composite of a section, a map with finite kernel and cokernel and a projection has them
finite and its index is that of the map plus the difference of the two extra dimensions. -/
theorem index_fst_comp_inl {A C : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup C]
    [Module ℝ C] {m n : ℕ} (G : A × (Fin m → ℝ) →ₗ[ℝ] C × (Fin n → ℝ))
    [FiniteDimensional ℝ G.ker] [FiniteDimensional ℝ ((C × (Fin n → ℝ)) ⧸ G.range)]
    (f : A →ₗ[ℝ] C) (hf : ∀ a, f a = (G (a, 0)).1) :
    FiniteDimensional ℝ f.ker ∧ FiniteDimensional ℝ (C ⧸ f.range) ∧
      f.index = G.index + ((n : ℤ) - m) := by
  let i : A →ₗ[ℝ] A × (Fin m → ℝ) := LinearMap.inl ℝ A _
  let p : C × (Fin n → ℝ) →ₗ[ℝ] C := LinearMap.fst ℝ C _
  have hi : Function.Injective i := LinearMap.inl_injective
  have hp : Function.Surjective p := fun c => ⟨(c, 0), rfl⟩
  let e : ((A × (Fin m → ℝ)) ⧸ i.range) ≃ₗ[ℝ] (Fin m → ℝ) :=
    (Submodule.quotEquivOfEq _ _ (LinearMap.range_inl ℝ A _)).trans
      ((LinearMap.snd ℝ A (Fin m → ℝ)).quotKerEquivOfSurjective fun c => ⟨(0, c), rfl⟩)
  let e' : p.ker ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x => x.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨(0, y), rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext (Eq.symm x.2) rfl)
      right_inv := fun _ => rfl }
  have : FiniteDimensional ℝ ((A × (Fin m → ℝ)) ⧸ i.range) := e.symm.finiteDimensional
  have : FiniteDimensional ℝ p.ker := e'.symm.finiteDimensional
  have : FiniteDimensional ℝ i.ker := by rw [LinearMap.ker_eq_bot.2 hi]; infer_instance
  have : FiniteDimensional ℝ (C ⧸ p.range) := by
    rw [LinearMap.range_eq_top.2 hp]; infer_instance
  let g : A × (Fin m → ℝ) →ₗ[ℝ] C := p ∘ₗ G
  have : FiniteDimensional ℝ g.ker := by rw [LinearMap.ker_comp]; infer_instance
  have : FiniteDimensional ℝ (C ⧸ g.range) := by rw [LinearMap.range_comp]; infer_instance
  have hfg : f = g ∘ₗ i := LinearMap.ext hf
  subst hfg
  refine ⟨by rw [LinearMap.ker_comp]; infer_instance,
    by rw [LinearMap.range_comp]; infer_instance, ?_⟩
  rw [LinearMap.index_comp, LinearMap.index_of_injective hi, e.finrank_eq,
    show g.index = p.index + G.index from LinearMap.index_comp p,
    LinearMap.index_of_surjective hp, e'.finrank_eq, finrank_fin_fun, finrank_fin_fun]
  ring

/-- **The index from a framing.** -/
theorem index_eq_of_isFraming {Q0 : Set (U → ℝ)} {b : Border U T}
    (hb : b.IsFraming D U0 T0 Q0) :
    FiniteDimensional ℝ (restrictMap hD hmaps).ker ∧
      FiniteDimensional ℝ (T0 ⧸ (restrictMap hD hmaps).range) ∧
      (restrictMap hD hmaps).index = (b.n : ℤ) - b.m := by
  obtain ⟨hψ, -, hadd, hsmul, hsol⟩ := hb
  let Q : U0 →ₗ[ℝ] (Fin b.n → ℝ) :=
    { toFun := fun u => b.Q u
      map_add' := fun u v => hadd u u.2 v v.2
      map_smul' := fun c u => hsmul c u u.2 }
  let ψ : (Fin b.m → ℝ) →ₗ[ℝ] T0 :=
    Fintype.linearCombination ℝ fun j => (⟨b.ψ j, hψ j⟩ : T0)
  let G : U0 × (Fin b.m → ℝ) →ₗ[ℝ] T0 × (Fin b.n → ℝ) :=
    ((restrictMap hD hmaps).coprod ψ).prod (Q.coprod (Matrix.toLin' b.M))
  have hG : ∀ x : U0 × (Fin b.m → ℝ), Border.extend D b.ψ b.Q b.M ((x.1 : U), x.2) =
      (((G x).1 : T), (G x).2) := fun x => by
    refine Prod.ext ?_ ?_ <;> simp [Border.extend, G, ψ, Q, Fintype.linearCombination_apply,
      Matrix.toLin'_apply]
  have hbij : Function.Bijective G := by
    refine ⟨fun x x' h => ?_, fun z => ?_⟩
    · obtain ⟨w, -, hw⟩ := hsol _ (G x).1.2 (G x).2
      have h₁ := hw ((x.1 : U), x.2) ⟨x.1.2, hG x⟩
      have h₂ := hw ((x'.1 : U), x'.2) ⟨x'.1.2, by rw [hG, h]⟩
      have h₃ := h₁.trans h₂.symm
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h₃ :)) (congrArg Prod.snd h₃ :)
    · obtain ⟨w, ⟨hw, hwe⟩, -⟩ := hsol _ z.1.2 z.2
      refine ⟨(⟨w.1, hw⟩, w.2), ?_⟩
      have h := (hG (⟨w.1, hw⟩, w.2)).symm.trans hwe
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (·.2) h)
  have : FiniteDimensional ℝ G.ker := by
    rw [LinearMap.ker_eq_bot.2 hbij.1]; infer_instance
  have : FiniteDimensional ℝ ((T0 × (Fin b.n → ℝ)) ⧸ G.range) := by
    rw [LinearMap.range_eq_top.2 hbij.2]; infer_instance
  have h := index_fst_comp_inl G (restrictMap hD hmaps) fun u => by simp [G]
  rwa [show G.index = 0 from (LinearEquiv.ofBijective G hbij).index_eq_zero, zero_add] at h

/-- **A framing from the index.**  A border with admitted columns and rows, whose extension has
zero kernel on the admitted unknowns, frames if the restricted map has finite kernel and cokernel
and the index is its number of equations less its number of unknowns. -/
theorem isFraming_of_injective [FiniteDimensional ℝ (restrictMap hD hmaps).ker]
    [FiniteDimensional ℝ (T0 ⧸ (restrictMap hD hmaps).range)] {Q0 : Set (U → ℝ)} {b : Border U T}
    (hψ : ∀ j, b.ψ j ∈ T0) (hQ : ∀ i, (fun u => b.Q u i) ∈ Q0)
    (hadd : ∀ u ∈ U0, ∀ v ∈ U0, b.Q (u + v) = b.Q u + b.Q v)
    (hsmul : ∀ c : ℝ, ∀ u ∈ U0, b.Q (c • u) = c • b.Q u)
    (hindex : (restrictMap hD hmaps).index = (b.n : ℤ) - b.m)
    (hinj : ∀ u ∈ U0, ∀ p, Border.extend D b.ψ b.Q b.M (u, p) = 0 → u = 0 ∧ p = 0) :
    b.IsFraming D U0 T0 Q0 := by
  let Q : U0 →ₗ[ℝ] (Fin b.n → ℝ) :=
    { toFun := fun u => b.Q u
      map_add' := fun u v => hadd u u.2 v v.2
      map_smul' := fun c u => hsmul c u u.2 }
  let ψ : (Fin b.m → ℝ) →ₗ[ℝ] T0 :=
    Fintype.linearCombination ℝ fun j => (⟨b.ψ j, hψ j⟩ : T0)
  let G : U0 × (Fin b.m → ℝ) →ₗ[ℝ] T0 × (Fin b.n → ℝ) :=
    ((restrictMap hD hmaps).coprod ψ).prod (Q.coprod (Matrix.toLin' b.M))
  have hG : ∀ x : U0 × (Fin b.m → ℝ), Border.extend D b.ψ b.Q b.M ((x.1 : U), x.2) =
      (((G x).1 : T), (G x).2) := fun x => by
    refine Prod.ext ?_ ?_ <;> simp [Border.extend, G, ψ, Q, Fintype.linearCombination_apply,
      Matrix.toLin'_apply]
  have hker : G.ker = ⊥ := LinearMap.ker_eq_bot'.2 fun x hx => by
    obtain ⟨h₁, h₂⟩ := hinj x.1 x.1.2 x.2 (by rw [hG, hx]; rfl)
    exact Prod.ext (Subtype.ext h₁) h₂
  -- a complement of the image and the extra equations meet every class
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl (restrictMap hD hmaps).range
  have : FiniteDimensional ℝ V :=
    (Submodule.quotientEquivOfIsCompl _ V hV).finiteDimensional
  have : FiniteDimensional ℝ G.ker := by rw [hker]; infer_instance
  have : FiniteDimensional ℝ ((T0 × (Fin b.n → ℝ)) ⧸ G.range) := by
    refine Module.Finite.of_surjective (G.range.mkQ ∘ₗ V.subtype.prodMap LinearMap.id) fun q => ?_
    obtain ⟨⟨c, y⟩, rfl⟩ := G.range.mkQ_surjective q
    obtain ⟨_, ⟨a, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1
      (hV.sup_eq_top ▸ Submodule.mem_top (x := c))
    refine ⟨(⟨v, hv⟩, y - (G (a, 0)).2), (Submodule.Quotient.eq _).2 ⟨(-a, 0), ?_⟩⟩
    rw [show ((-a, 0) : U0 × (Fin b.m → ℝ)) = -(a, 0) by simp, map_neg]
    refine Prod.ext ?_ ?_ <;> simp [G]
  obtain ⟨-, -, hidx⟩ := index_fst_comp_inl G (restrictMap hD hmaps) fun u => by simp [G]
  rw [LinearMap.index_eq_finrank_sub (f := G), hker, finrank_bot, hindex] at hidx
  have h0 : finrank ℝ ((T0 × (Fin b.n → ℝ)) ⧸ G.range) = 0 := by omega
  have hsurj : Function.Surjective G := LinearMap.range_eq_top.1
    (Submodule.Quotient.subsingleton_iff.1 (Module.finrank_zero_iff.1 h0))
  refine ⟨hψ, hQ, hadd, hsmul, fun f hf y => ?_⟩
  obtain ⟨x, hx⟩ := hsurj (⟨f, hf⟩, y)
  refine ⟨((x.1 : U), x.2), ⟨x.1.2, by rw [hG, hx]⟩, fun w hw => ?_⟩
  have h := LinearMap.ker_eq_bot.1 hker (a₁ := (⟨w.1, hw.1⟩, w.2)) (a₂ := x) (by
    rw [hx]
    have h' := (hG (⟨w.1, hw.1⟩, w.2)).symm.trans hw.2
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (congrArg (·.2) h'))
  exact Prod.ext (congrArg (fun z => ((z.1 : U0) : U)) h) (congrArg Prod.snd h :)

/-- **The index from bases.**  The kernel has a basis of `m + k` vectors and the image a
complement with a basis of `m` vectors, for some `m`, exactly when kernel and cokernel have finite
dimension and the index is `k`. -/
theorem exists_bases_iff (k : ℕ) :
    (∃ (m : ℕ) (v : Fin (m + k) → U) (z : Fin m → T), LinearIndependent ℝ v ∧
      (∀ j, v j ∈ U0 ∧ D (v j) = 0) ∧
      (∀ u ∈ U0, D u = 0 → u ∈ Submodule.span ℝ (Set.range v)) ∧
      (∀ j, z j ∈ T0) ∧
      ∀ w ∈ T0, ∃! c : Fin m → ℝ, ∃ u ∈ U0, D u + ∑ j, c j • z j = w) ↔
    FiniteDimensional ℝ (restrictMap hD hmaps).ker ∧
      FiniteDimensional ℝ (T0 ⧸ (restrictMap hD hmaps).range) ∧
      (restrictMap hD hmaps).index = k := by
  set f := restrictMap hD hmaps with hf
  constructor
  · rintro ⟨m, v, z, hv, hvk, hspan, hz, huniq⟩
    have hvU : ∀ j, (⟨v j, (hvk j).1⟩ : U0) ∈ f.ker := fun j =>
      LinearMap.mem_ker.2 (Subtype.ext (hvk j).2)
    let γ : Basis (Fin (m + k)) ℝ f.ker := Basis.mk
      (v := fun j => (⟨⟨v j, (hvk j).1⟩, hvU j⟩ : f.ker))
      ((LinearMap.linearIndependent_iff (U0.subtype ∘ₗ f.ker.subtype)
          (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective))).1 hv)
      (by
        intro x _
        have hx := hspan _ x.1.2 (congrArg Subtype.val (LinearMap.mem_ker.1 x.2))
        rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
        obtain ⟨c, hc⟩ := hx
        exact ⟨c, Subtype.ext (Subtype.ext (by simpa using hc))⟩)
    let φ : (Fin m → ℝ) →ₗ[ℝ] T0 ⧸ f.range :=
      f.range.mkQ ∘ₗ Fintype.linearCombination ℝ fun j => (⟨z j, hz j⟩ : T0)
    have hval : ∀ (c : Fin m → ℝ), ((Fintype.linearCombination ℝ
        (fun j => (⟨z j, hz j⟩ : T0)) c : T0) : T) = ∑ j, c j • z j := fun c => by
      simp [Fintype.linearCombination_apply]
    have hφ : Function.Bijective φ := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun q => ?_⟩
      · obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).1 hc
        have h1 : ∑ j, c j • z j = D u := by
          rw [← hval, ← hu]; rfl
        refine (huniq _ (hmaps _ u.2)).unique ⟨0, U0.zero_mem, ?_⟩ ⟨u, u.2, by simp⟩
        rw [h1, ← coe_restrictMap hD hmaps ⟨0, U0.zero_mem⟩,
          show (⟨0, U0.zero_mem⟩ : U0) = 0 from rfl, map_zero]
        simp
      · obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        obtain ⟨c, ⟨u, hu, huw⟩, -⟩ := huniq _ w.2
        refine ⟨c, (Submodule.Quotient.eq _).2 ⟨-⟨u, hu⟩, Subtype.ext ?_⟩⟩
        rw [map_neg, NegMemClass.coe_neg, coe_restrictMap, AddSubgroupClass.coe_sub, hval,
          ← huw]
        abel
    let eφ := LinearEquiv.ofBijective φ hφ
    have hk₁ : FiniteDimensional ℝ f.ker := Module.Finite.of_basis γ
    have hk₂ : FiniteDimensional ℝ (T0 ⧸ f.range) := eφ.finiteDimensional
    refine ⟨hk₁, hk₂, ?_⟩
    rw [LinearMap.index_eq_finrank_sub, finrank_eq_card_basis γ, ← eφ.finrank_eq,
      finrank_fin_fun, Fintype.card_fin]
    omega
  · rintro ⟨hK, hC, hidx⟩
    rw [LinearMap.index_eq_finrank_sub] at hidx
    set m := finrank ℝ (T0 ⧸ f.range)
    let γ := finBasisOfFinrankEq ℝ f.ker (n := m + k) (by omega)
    let β := finBasis ℝ (T0 ⧸ f.range)
    have hz₀ : ∀ j, ∃ z : T0, f.range.mkQ z = β j := fun j =>
      Submodule.Quotient.mk_surjective _ (β j)
    choose z hz using hz₀
    have hsum : ∀ c : Fin m → ℝ, f.range.mkQ (∑ j, c j • z j) = ∑ j, c j • β j := fun c => by
      simp only [map_sum, map_smul, hz]
    refine ⟨m, fun j => ((γ j : U0) : U), fun j => (z j : T),
      γ.linearIndependent.map' (U0.subtype ∘ₗ f.ker.subtype)
        (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective)),
      fun j => ⟨(γ j).1.2, congrArg Subtype.val (LinearMap.mem_ker.1 (γ j).2)⟩,
      fun u hu hu0 => ?_, fun j => (z j).2, fun w hw => ?_⟩
    · rw [Submodule.mem_span_range_iff_exists_fun]
      let x : f.ker := ⟨⟨u, hu⟩, LinearMap.mem_ker.2 (Subtype.ext hu0)⟩
      refine ⟨γ.equivFun x, Eq.trans ?_
        (congrArg (fun y : f.ker => ((y : U0) : U)) (γ.sum_equivFun x))⟩
      change _ = (U0.subtype ∘ₗ f.ker.subtype) (∑ i, γ.equivFun x i • γ i)
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => rfl
    · set c := β.equivFun (f.range.mkQ ⟨w, hw⟩) with hc
      refine ⟨c, ?_, fun c' hc' => ?_⟩
      · have hr : (⟨w, hw⟩ : T0) - ∑ j, c j • z j ∈ f.range := by
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hsum,
            β.sum_equivFun, sub_self]
        obtain ⟨u, hu⟩ := hr
        refine ⟨u, u.2, ?_⟩
        have h := congrArg Subtype.val hu
        rw [coe_restrictMap] at h
        rw [h]
        simp
        exact sub_add_cancel _ _
      · obtain ⟨u, hu, huw⟩ := hc'
        have h : (⟨w, hw⟩ : T0) = f ⟨u, hu⟩ + ∑ j, c' j • z j :=
          Subtype.ext (by simp [hf, ← huw])
        have h' := congrArg f.range.mkQ h
        rw [map_add, hsum, Submodule.mkQ_apply _ (f ⟨u, hu⟩),
          (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self f _), zero_add] at h'
        rw [hc, h', ← β.equivFun_symm_apply, LinearEquiv.apply_symm_apply]

include hD hmaps in
/-- **A line of solutions is framed by one equation.**  When `D` is onto and its kernel is the
line of `v`, a form that is positive on `v` frames it at the level `(0, 1)`. -/
theorem exists_isFraming_line {Q0 : Set (U → ℝ)} (hQ : ∀ q ∈ Q0, IsLinearMap ℝ fun u : U0 => q u)
    (hpos : ∀ u ∈ U0, u ≠ 0 → ∃ q ∈ Q0, 0 < q u)
    (hon : ∀ f ∈ T0, ∃ u ∈ U0, D u = f) {v : U} (hv : v ∈ U0) (hv0 : D v = 0) (hne : v ≠ 0)
    (hline : ∀ u ∈ U0, D u = 0 → ∃ c : ℝ, u = c • v) :
    ∃ b : Border U T, b.m = 0 ∧ b.n = 1 ∧ b.IsFraming D U0 T0 Q0 ∧ ∀ i, 0 < b.Q v i := by
  obtain ⟨q, hq, hqv⟩ := hpos v hv hne
  let f := restrictMap hD hmaps
  let φ : U0 →ₗ[ℝ] ℝ := (hQ q hq).mk' _
  let v₀ : U0 := ⟨v, hv⟩
  have hfv : f v₀ = 0 := Subtype.ext hv0
  refine ⟨⟨0, 1, Fin.elim0, fun u _ => q u, 0⟩, rfl, rfl, ⟨fun j => Fin.elim0 j, fun _ => hq,
    fun u hu w hw => funext fun _ => (hQ q hq).map_add ⟨u, hu⟩ ⟨w, hw⟩,
    fun c u hu => funext fun _ => (hQ q hq).map_smul c ⟨u, hu⟩, fun g hg y => ?_⟩,
    fun _ => hqv⟩
  obtain ⟨u₀, hu₀, hu₀g⟩ := hon g hg
  let w : U0 := ⟨u₀, hu₀⟩ + ((y 0 - q u₀) / q v) • v₀
  have hw : f w = ⟨g, hg⟩ := by
    simp only [w, map_add, map_smul, hfv, smul_zero, add_zero]
    exact Subtype.ext hu₀g
  have hw' : φ w = y 0 := by
    simp only [w, map_add, map_smul, smul_eq_mul]
    change q u₀ + (y 0 - q u₀) / q v * q v = y 0
    rw [div_mul_cancel₀ _ hqv.ne']
    ring
  refine ⟨((w : U), Fin.elim0), ⟨w.2, Prod.ext ?_ (funext fun j => ?_)⟩, fun x hx => ?_⟩
  · exact (add_zero _).trans (congrArg Subtype.val hw)
  · rw [show j = 0 from Subsingleton.elim (α := Fin 1) j 0]
    exact (congrArg (q w + ·) (by simp [Border.M])).trans ((add_zero _).trans hw')
  obtain ⟨hxU, hxe⟩ := hx
  have hz : f (⟨x.1, hxU⟩ - w) = 0 := by
    rw [map_sub, hw, sub_eq_zero]
    exact Subtype.ext ((add_zero _).symm.trans (congrArg Prod.fst hxe))
  have hy : q x.1 = y 0 := by
    have h := congrFun (congrArg Prod.snd hxe) 0
    simpa [Border.extend, Border.Q, Border.M] using h
  let z : U0 := ⟨x.1, hxU⟩ - w
  obtain ⟨c, hc⟩ := hline z z.2 (congrArg Subtype.val hz :)
  have hc' : (⟨x.1, hxU⟩ - w : U0) = c • v₀ := Subtype.ext hc
  have h0 : φ (c • v₀) = 0 := by
    rw [← hc', map_sub, hw']
    exact sub_eq_zero.2 hy
  rw [map_smul, smul_eq_mul] at h0
  have hc0 : c = 0 := (mul_eq_zero.1 h0).resolve_right hqv.ne'
  rw [hc0, zero_smul, sub_eq_zero] at hc'
  exact Prod.ext (congrArg Subtype.val hc') (funext fun j => Fin.elim0 j)

/-- **The index is additive on direct sums.** -/
theorem index_prodMap {U' T' : Type*} [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T']
    [Module ℝ T'] (f : U →ₗ[ℝ] T) (g : U' →ₗ[ℝ] T') [FiniteDimensional ℝ f.ker]
    [FiniteDimensional ℝ g.ker] [FiniteDimensional ℝ (T ⧸ f.range)]
    [FiniteDimensional ℝ (T' ⧸ g.range)] :
    (f.prodMap g).index = f.index + g.index := by
  let eK : (f.prodMap g).ker ≃ₗ[ℝ] f.ker × g.ker :=
    { toFun := fun x => (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨(x.1.1, x.2.1), Prod.ext x.1.2 x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let p : T × T' →ₗ[ℝ] (T ⧸ f.range) × (T' ⧸ g.range) := f.range.mkQ.prodMap g.range.mkQ
  have hp : p.ker = (f.prodMap g).range := by
    ext ⟨a, b⟩
    simp [p, LinearMap.mem_range]
  have hps : Function.Surjective p := fun x => by
    obtain ⟨a, ha⟩ := Submodule.mkQ_surjective f.range x.1
    obtain ⟨b, hb⟩ := Submodule.mkQ_surjective g.range x.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  let eC := (Submodule.quotEquivOfEq _ _ hp.symm).trans (p.quotKerEquivOfSurjective hps)
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
    LinearMap.index_eq_finrank_sub, eK.finrank_eq, eC.finrank_eq, finrank_prod, finrank_prod]
  omega

open scoped Manifold ContDiff
open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}

/-- **Index one on decaying sections.**  A path has index one exactly when the restriction of its
linearised operator has finite kernel and cokernel and index one. -/
theorem hasIndexOne_iff {A : ℝ → Form M} {S : Submodule ℝ (PairPath M)}
    (hS : (S : Set (PairPath M)) = sections e)
    (hD : IsLinearMap ℝ fun u : S => linearizedOperator P π A u)
    (hmaps : ∀ u ∈ S, linearizedOperator P π A u ∈ S) :
    HasIndexOne P π A ↔ FiniteDimensional ℝ (restrictMap hD hmaps).ker ∧
      FiniteDimensional ℝ (S ⧸ (restrictMap hD hmaps).range) ∧
      (restrictMap hD hmaps).index = 1 := by
  unfold HasIndexOne
  rw [← hS]
  exact exists_bases_iff hD hmaps 1

end FarTopology.InstantonClosed.Cylinder
