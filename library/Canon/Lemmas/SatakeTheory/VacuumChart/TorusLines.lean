import Canon.Lemmas.SatakeTheory.VacuumChart.WeightFunctions
import Canon.Lemmas.SatakeTheory.VacuumChart.ZeroWeight
import Mathlib.RingTheory.PicardGroup

/-!
# The line bundles of a torsor of a split torus

The functions of a weight on a torsor of a split torus are an invertible module over the functions
on the base, and products of functions of weights have the sum of the weights. Maps of torsors are
the same as semilinear maps between the functions of the weights of a basis of the characters.

## Main definitions

* `SatakeTheory.CoarseFunctor.weightUnit`: the functions of a weight as an invertible submodule.

## Main results

* `SatakeTheory.CoarseFunctor.torusWeight_mul`: products of functions of weights.
* `SatakeTheory.CoarseFunctor.exists_torusHom`: maps of torsors from maps of line bundles.
* `SatakeTheory.CoarseFunctor.algHom_ext_of_torusWeight`: they are determined by these maps.
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k Λ B B' : Type u} [Field k] [AddCommGroup Λ] [CommRing B] [Algebra k B] [CommRing B']
  [Algebra k B'] (U : AffineTorsor k (AddMonoidAlgebra k Λ) B)

/-- The functions of weight zero on a torsor of a split torus are those of the base. -/
theorem torusWeight_zero : torusWeight U 0 = 1 := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.one_le.2 ?_)
  · obtain ⟨b, rfl⟩ := U.isTorsor.mem_range_algebraMap (a := x) hx
    exact Submodule.algebraMap_mem b
  · exact (map_one (algebraMap B U)) ▸ U.isTorsor.isInvariantOver 1

variable {U}

/-- The part of a weight of a product. -/
theorem weightPart_mul {χ ψ : Λ} (x : U) {y : U} (hy : y ∈ torusWeight U ψ) :
    weightPart U.coaction χ (x * y) = weightPart U.coaction (χ - ψ) x * y := by
  have hx : x ∈ ⨆ χ, torusWeight U χ := by rw [iSup_torusWeight]; trivial
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add x x' _ _ hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]
  | mem φ x hx =>
    by_cases h : φ + ψ = χ
    · subst h
      rw [weightPart_eq_self (mul_mem_torusWeight hx hy), add_sub_cancel_right,
        weightPart_eq_self hx]
    · rw [weightPart_eq_zero h (mul_mem_torusWeight hx hy),
        weightPart_eq_zero (fun h' ↦ h (by rw [h', sub_add_cancel])) hx, zero_mul]

variable (U)

/-- The unit is a sum of products of functions of opposite weights. -/
theorem one_mem_torusWeight_mul (χ : Λ) : (1 : U) ∈ torusWeight U (-χ) * torusWeight U χ := by
  have h : (1 : U) ∈ (⊤ : Submodule B U) * torusWeight U χ := by
    have key (z : U ⊗[B] U) : TensorProduct.rid k U ((characterCoefficient k χ).lTensor U
        (U.isAlgebraCoaction.relShear U.isTorsor.isInvariantOver z)) ∈
          (⊤ : Submodule B U) * torusWeight U χ := by
      induction z with
      | zero => simp
      | add x y hx hy => simp only [map_add]; exact add_mem hx hy
      | tmul x y =>
        have h (w : U ⊗[k] AddMonoidAlgebra k Λ) : TensorProduct.rid k U
            ((characterCoefficient k χ).lTensor U ((x ⊗ₜ 1) * w)) =
              x * TensorProduct.rid k U ((characterCoefficient k χ).lTensor U w) := by
          induction w with
          | zero => simp
          | add w w' h h' => simp only [mul_add, map_add, h, h']
          | tmul a b => simp
        rw [IsAlgebraCoaction.relShear_tmul, h]
        exact Submodule.mul_mem_mul trivial (coact_weightPart U.coaction χ y)
    obtain ⟨z, hz⟩ := U.isTorsor.bijective_relShear.2 (1 ⊗ₜ AddMonoidAlgebra.single χ 1)
    have := key z
    rw [hz] at this
    simpa [characterCoefficient_single] using this
  have h1 : (1 : U) ∈ torusWeight U 0 := by rw [torusWeight_zero]; exact Submodule.one_le.1 le_rfl
  rw [← weightPart_eq_self h1]
  generalize (1 : U) = t at h
  induction h using Submodule.mul_induction_on' with
  | mem_mul_mem x _ y hy =>
    rw [weightPart_mul x hy, zero_sub]
    exact Submodule.mul_mem_mul (coact_weightPart U.coaction _ x) hy
  | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy

/-- **Products of functions of weights.** -/
theorem torusWeight_mul (χ ψ : Λ) :
    torusWeight U χ * torusWeight U ψ = torusWeight U (χ + ψ) := by
  have hle (χ ψ : Λ) : torusWeight U χ * torusWeight U ψ ≤ torusWeight U (χ + ψ) :=
    Submodule.mul_le.2 fun x hx y hy ↦ mul_mem_torusWeight hx hy
  refine le_antisymm (hle χ ψ) fun x hx ↦ ?_
  have h := Submodule.mul_mem_mul hx (one_mem_torusWeight_mul U ψ)
  rw [mul_one, ← mul_assoc] at h
  have h₁ := hle (χ + ψ) (-ψ)
  rw [add_neg_cancel_right] at h₁
  exact mul_le_mul_left h₁ _ h

/-- The functions of a weight as an invertible module. -/
def weightUnit (χ : Λ) : (Submodule B U)ˣ :=
  ⟨torusWeight U χ, torusWeight U (-χ), by rw [torusWeight_mul, add_neg_cancel, torusWeight_zero],
    by rw [torusWeight_mul, neg_add_cancel, torusWeight_zero]⟩

instance (χ : Λ) : Module.Invertible B (torusWeight U χ) :=
  have : FaithfulSMul B U := (faithfulSMul_iff_algebraMap_injective _ _).2 U.injective_baseMap
  inferInstanceAs (Module.Invertible B (weightUnit U χ))

section Maps

variable {U} {V : AffineTorsor k (AddMonoidAlgebra k Λ) B'} {ι : Type*} (b : Module.Basis ι ℤ Λ)
  {ψ : B →ₐ[k] B'}

include b in
/-- What holds for a basis, for sums and for negatives holds for all characters. -/
theorem forall_character {P : Λ → Prop} (hb : ∀ i, P (b i)) (add : ∀ χ φ, P χ → P φ → P (χ + φ))
    (neg : ∀ χ, P χ → P (-χ)) (zero : P 0) (χ : Λ) : P χ := by
  let S : AddSubgroup Λ := ⟨⟨⟨{χ | P χ}, fun h h' ↦ add _ _ h h'⟩, zero⟩, fun h ↦ neg _ h⟩
  have h : S.toIntSubmodule = ⊤ := top_unique <| b.span_eq ▸ Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact hb i)
  exact h.ge (Submodule.mem_top (x := χ))

/-- Maps out of a torsor that agree on the base and on the functions of the weights of a basis
agree. -/
theorem algHom_ext_of_torusWeight {A : Type*} [CommRing A] [Algebra k A] {f g : U →ₐ[k] A}
    (h₀ : ∀ s, f (algebraMap B U s) = g (algebraMap B U s))
    (h : ∀ i, ∀ x ∈ torusWeight U (b i), f x = g x) : f = g := by
  have h0 (x : U) (hx : x ∈ torusWeight U 0) : f x = g x := by
    rw [torusWeight_zero] at hx
    obtain ⟨s, rfl⟩ := Submodule.mem_one.1 hx
    exact h₀ s
  have key (χ : Λ) : ∀ x ∈ torusWeight U χ, f x = g x := by
    refine forall_character b (P := fun χ ↦ ∀ x ∈ torusWeight U χ, f x = g x) h
      (fun χ φ hχ hφ x hx ↦ ?_) (fun χ hχ x hx ↦ ?_) h0 χ
    · rw [← torusWeight_mul] at hx
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem y hy z hz => rw [map_mul, map_mul, hχ y hy, hφ z hz]
      | add y _ z _ hy hz => rw [map_add, map_add, hy, hz]
    · have h1 := one_mem_torusWeight_mul U (-χ)
      rw [neg_neg] at h1
      suffices f x * g 1 = g x * g 1 by simpa using this
      generalize (1 : U) = t at h1
      induction h1 using Submodule.mul_induction_on' with
      | mem_mul_mem y hy z hz =>
        have hxy : x * y ∈ torusWeight U 0 := neg_add_cancel χ ▸ mul_mem_torusWeight hx hy
        rw [map_mul g, ← mul_assoc, ← mul_assoc, ← hχ y hy, ← map_mul, h0 _ hxy, map_mul, hχ y hy]
      | add y _ z _ hy hz => rw [map_add, mul_add, mul_add, hy, hz]
  refine AlgHom.ext fun x ↦ ?_
  have hx : x ∈ ⨆ χ, torusWeight U χ := by rw [iSup_torusWeight]; trivial
  induction hx using Submodule.iSup_induction' with
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mem χ x hx => exact key χ x hx

/-- **Maps of torsors of a split torus** are given by semilinear maps between the functions of the
weights of a basis of the characters. -/
theorem exists_torusHom (e : ∀ i, torusWeight U (b i) →+ torusWeight V (b i))
    (he : ∀ i (s : B) x, e i (s • x) = ψ s • e i x)
    (hspan : ∀ i, Submodule.span B' (Set.range (e i)) = ⊤) :
    ∃ f : AffineTorsor.Hom ψ U V, ∀ i (x : torusWeight U (b i)), f.toAlgHom x = e i x := by
  let _ : Algebra B V := ((algebraMap B' V).comp ψ.toRingHom).toAlgebra
  have : IsScalarTower k B V := .of_algebraMap_eq fun x ↦ by
    show algebraMap k V x = algebraMap B' V (ψ (algebraMap k B x))
    rw [ψ.commutes, ← IsScalarTower.algebraMap_apply]
  have := U.isTorsor.faithfullyFlat
  let l : U →ₐ[k] U ⊗[B] V := Algebra.TensorProduct.includeLeft
  let r : V →ₐ[k] U ⊗[B] V :=
    (Algebra.TensorProduct.includeRight : V →ₐ[B] U ⊗[B] V).restrictScalars k
  have hr : Function.Injective r := Module.FaithfullyFlat.tensorProduct_mk_injective (B := U) V
  have hlr (s : B) : l (algebraMap B U s) = r (algebraMap B' V (ψ s)) :=
    ((Algebra.TensorProduct.includeLeft : U →ₐ[B] U ⊗[B] V).commutes s).trans
      ((Algebra.TensorProduct.includeRight : V →ₐ[B] U ⊗[B] V).commutes s).symm
  have h0 {x : U} (hx : x ∈ torusWeight U 0) : ∃ s, algebraMap B U s = x := by
    rw [torusWeight_zero] at hx
    exact Submodule.mem_one.1 hx
  -- sums of products of functions of opposite weights
  let N (χ : Λ) : AddSubmonoid (U ⊗[B] V) := AddSubmonoid.closure
    {z | ∃ a ∈ torusWeight U (-χ), ∃ v ∈ torusWeight V χ, l a * r v = z}
  have hN (χ φ : Λ) {x y : U ⊗[B] V} (hx : x ∈ N χ) (hy : y ∈ N φ) : x * y ∈ N (χ + φ) := by
    induction hx using AddSubmonoid.closure_induction with
    | zero => rw [zero_mul]; exact zero_mem _
    | add x x' _ _ hx hx' => rw [add_mul]; exact add_mem hx hx'
    | mem x hx =>
      obtain ⟨a, ha, v, hv, rfl⟩ := hx
      induction hy using AddSubmonoid.closure_induction with
      | zero => rw [mul_zero]; exact zero_mem _
      | add x x' _ _ hx hx' => rw [mul_add]; exact add_mem hx hx'
      | mem y hy =>
        obtain ⟨a', ha', v', hv', rfl⟩ := hy
        refine AddSubmonoid.subset_closure ⟨a * a', ?_, v * v', mul_mem_torusWeight hv hv', ?_⟩
        · rw [neg_add]
          exact mul_mem_torusWeight ha ha'
        · rw [map_mul, map_mul, mul_mul_mul_comm]
  have hl {χ : Λ} {u : U} (hu : u ∈ torusWeight U χ) {x : U ⊗[B] V} (hx : x ∈ N χ) :
      ∃ v ∈ torusWeight V χ, r v = l u * x := by
    induction hx using AddSubmonoid.closure_induction with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x x' _ _ hx hx' =>
      obtain ⟨v, hv, hx⟩ := hx
      obtain ⟨v', hv', hx'⟩ := hx'
      exact ⟨v + v', add_mem hv hv', by rw [map_add, mul_add, hx, hx']⟩
    | mem x hx =>
      obtain ⟨a, ha, v, hv, rfl⟩ := hx
      obtain ⟨s, hs⟩ := h0 (add_neg_cancel χ ▸ mul_mem_torusWeight hu ha)
      refine ⟨ψ s • v, Submodule.smul_mem _ _ hv, ?_⟩
      rw [← mul_assoc, ← map_mul, ← hs, hlr, ← map_mul, Algebra.smul_def]
  -- the units given by the maps
  have hs (i) : ∃ s ∈ N (b i), ∀ u : torusWeight U (b i), l u * s = r (e i u) := by
    have key (t : U) (ht : t ∈ torusWeight U (-b i) * torusWeight U (b i)) :
        ∃ s ∈ N (b i), ∀ u u' : torusWeight U (b i), (u' : U) = u * t → l u * s = r (e i u') := by
      induction ht using Submodule.mul_induction_on' with
      | mem_mul_mem a ha y hy =>
        refine ⟨l a * r (e i ⟨y, hy⟩), AddSubmonoid.subset_closure ⟨a, ha, _, (e i _).2, rfl⟩,
          fun u u' hu ↦ ?_⟩
        obtain ⟨s, hs⟩ := h0 (add_neg_cancel (b i) ▸ mul_mem_torusWeight u.2 ha)
        rw [show u' = s • ⟨y, hy⟩ from Subtype.ext (hu.trans (by
            rw [← mul_assoc, ← hs, ← Algebra.smul_def]; rfl)), he, ← mul_assoc, ← map_mul, ← hs,
          hlr, ← map_mul, ← Algebra.smul_def]
        rfl
      | add x hx y hy h h' =>
        obtain ⟨s, hs, h⟩ := h
        obtain ⟨s', hs', h'⟩ := h'
        refine ⟨s + s', add_mem hs hs', fun u u' hu ↦ ?_⟩
        have hm {x : U} (hx : x ∈ torusWeight U (-b i) * torusWeight U (b i)) :
            (u : U) * x ∈ torusWeight U (b i) := by
          rw [torusWeight_mul, neg_add_cancel] at hx
          simpa using mul_mem_torusWeight u.2 hx
        rw [mul_add, h u ⟨_, hm hx⟩ rfl, h' u ⟨_, hm hy⟩ rfl, ← map_add, ← Submodule.coe_add,
          ← map_add]
        exact congrArg (fun x ↦ r (e i x)) (Subtype.ext (hu.trans (mul_add _ _ _)).symm)
    obtain ⟨s, hs, h⟩ := key 1 (one_mem_torusWeight_mul U (b i))
    exact ⟨s, hs, fun u ↦ h u u (mul_one _).symm⟩
  choose s hsN hs using hs
  have hs' (i) : ∃ s' ∈ N (-b i), s i * s' = 1 := by
    have hv (v : torusWeight V (b i)) :
        ∀ c ∈ torusWeight V (-b i), ∃ s' ∈ N (-b i), s i * s' = r (v * c) := by
      have hv : v ∈ Submodule.span B' (Set.range (e i)) := hspan i ▸ Submodule.mem_top
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨u, rfl⟩ := hv
        exact fun c hc ↦ ⟨l u * r c, AddSubmonoid.subset_closure
          ⟨u, (neg_neg (b i)).symm ▸ u.2, c, hc, rfl⟩,
            by rw [← mul_assoc, mul_comm (s i), hs, ← map_mul]⟩
      | zero => exact fun c _ ↦ ⟨0, zero_mem _, by simp⟩
      | add v v' _ _ h h' =>
        intro c hc
        obtain ⟨s, hs, h⟩ := h c hc
        obtain ⟨s', hs', h'⟩ := h' c hc
        exact ⟨s + s', add_mem hs hs', by
          rw [mul_add, h, h', ← map_add, ← add_mul, Submodule.coe_add]⟩
      | smul a v _ h =>
        intro c hc
        obtain ⟨s', hs', h⟩ := h (a • c) (Submodule.smul_mem _ a hc)
        exact ⟨s', hs', h.trans (congrArg r (by
          rw [mul_smul_comm, Submodule.coe_smul, smul_mul_assoc]))⟩
    have key (t : V) (ht : t ∈ torusWeight V (- -b i) * torusWeight V (-b i)) :
        ∃ s' ∈ N (-b i), s i * s' = r t := by
      induction ht using Submodule.mul_induction_on' with
      | mem_mul_mem v hv' c hc => exact hv ⟨v, neg_neg (b i) ▸ hv'⟩ c hc
      | add x hx y hy h h' =>
        obtain ⟨s, hs, h⟩ := h
        obtain ⟨s', hs', h'⟩ := h'
        exact ⟨s + s', add_mem hs hs', by rw [mul_add, h, h', map_add]⟩
    obtain ⟨s', hs', h⟩ := key 1 (one_mem_torusWeight_mul V (-b i))
    exact ⟨s', hs', h.trans (map_one r)⟩
  choose s' hsN' hs' using hs'
  let u (i) : (U ⊗[B] V)ˣ := ⟨s i, s' i, hs' i, (mul_comm _ _).trans (hs' i)⟩
  let ε₀ : Λ →+ Additive (U ⊗[B] V)ˣ := (b.constr ℤ fun i ↦ Additive.ofMul (u i)).toAddMonoidHom
  have hε₀ (i) : ε₀ (b i) = Additive.ofMul (u i) :=
    b.constr_basis ℤ (fun i ↦ Additive.ofMul (u i)) i
  let ε : Multiplicative Λ →* U ⊗[B] V := (Units.coeHom _).comp ε₀.toMultiplicativeLeft
  have hε (χ : Λ) : ε (.ofAdd χ) ∈ N χ ∧ ε (.ofAdd (-χ)) ∈ N (-χ) := by
    refine forall_character b (P := fun χ ↦ ε (.ofAdd χ) ∈ N χ ∧ ε (.ofAdd (-χ)) ∈ N (-χ))
      (fun i ↦ ⟨?_, ?_⟩) (fun χ φ hχ hφ ↦ ⟨?_, ?_⟩) (fun χ hχ ↦ ⟨hχ.2, ?_⟩) ?_ χ
    · show ((ε₀ (b i)).toMul : U ⊗[B] V) ∈ _
      rw [hε₀]
      exact hsN i
    · show ((ε₀ (-b i)).toMul : U ⊗[B] V) ∈ _
      rw [map_neg, hε₀]
      exact hsN' i
    · rw [ofAdd_add, map_mul]
      exact hN _ _ hχ.1 hφ.1
    · rw [neg_add, ofAdd_add, map_mul]
      exact hN _ _ hχ.2 hφ.2
    · rw [neg_neg]
      exact hχ.1
    · have h1 : (1 : U ⊗[B] V) ∈ N 0 := AddSubmonoid.subset_closure
        ⟨1, by rw [neg_zero, torusWeight_zero]; exact Submodule.one_le.1 le_rfl,
          1, by rw [torusWeight_zero]; exact Submodule.one_le.1 le_rfl, by simp⟩
      rw [neg_zero, ofAdd_zero, map_one]
      exact ⟨h1, h1⟩
  let Θ : U →ₐ[k] U ⊗[B] V := (Algebra.TensorProduct.lift l (AddMonoidAlgebra.lift k _ Λ ε)
    fun _ _ ↦ Commute.all _ _).comp U.isAlgebraCoaction.algHom
  have hΘ {χ : Λ} {x : U} (hx : x ∈ torusWeight U χ) : Θ x = l x * ε (.ofAdd χ) := by
    have h : U.isAlgebraCoaction.algHom x = x ⊗ₜ AddMonoidAlgebra.single χ 1 := hx
    simp only [Θ, AlgHom.comp_apply, h, Algebra.TensorProduct.lift_tmul]
    simp
  have hsup (x : U) : x ∈ ⨆ χ, torusWeight U χ := by rw [iSup_torusWeight]; trivial
  have hΘr (x : U) : Θ x ∈ r.range := by
    induction hsup x using Submodule.iSup_induction' with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mem χ x hx =>
      obtain ⟨v, -, h⟩ := hl hx (hε χ).1
      exact ⟨v, h.trans (hΘ hx).symm⟩
  let f : U →ₐ[k] V := (AlgEquiv.ofInjective r hr).symm.toAlgHom.comp (Θ.codRestrict r.range hΘr)
  have hf (x) : r (f x) = Θ x :=
    congrArg Subtype.val ((AlgEquiv.ofInjective r hr).apply_symm_apply ⟨Θ x, hΘr x⟩)
  refine ⟨⟨f, LinearMap.ext fun x ↦ ?_, fun s ↦ hr ?_⟩, fun i x ↦ hr ?_⟩
  · induction hsup x using Submodule.iSup_induction' with
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mem χ x hx =>
      obtain ⟨v, hv, h⟩ := hl hx (hε χ).1
      have h : V.coaction.coact (f x) = f x ⊗ₜ AddMonoidAlgebra.single χ 1 := by
        rwa [show f x = v from hr ((hf x).trans ((hΘ hx).trans h.symm))]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, show U.coaction.coact x = _ from hx,
        AlgHom.toLinearMap_apply, h]
      rfl
  · rw [hf, hΘ (χ := 0) (U.isTorsor.isInvariantOver s), ofAdd_zero, map_one, mul_one, hlr]
  · rw [hf, hΘ x.2, ← hs]
    exact congrArg (fun z ↦ l x * (z.toMul : U ⊗[B] V)) (hε₀ i)

end Maps

end SatakeTheory.CoarseFunctor
