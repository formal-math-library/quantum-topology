/-
Finite connected covers of the torus.
-/
import Canon.Lemmas.Covering.ProdMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Finite connected covers of the torus

A connected covering space of the torus with finite fibres is again a torus: the covering by the
plane factors through it as the quotient by a lattice.

## Main result

* `IsCoveringMap.nonempty_homeomorph_torus`
-/

open Topology Real

private noncomputable def planeProj : C(ℝ × ℝ, Circle × Circle) :=
  ⟨fun x => (Circle.exp (2 * π * x.1), Circle.exp (2 * π * x.2)), by fun_prop⟩

private theorem planeProj_eq_iff {x y : ℝ × ℝ} :
    planeProj x = planeProj y ↔ ∃ n : ℤ × ℤ, x = y + ((n.1 : ℝ), (n.2 : ℝ)) := by
  have h : ∀ s t : ℝ, Circle.exp (2 * π * s) = Circle.exp (2 * π * t) ↔ ∃ m : ℤ, s = t + m := by
    intro s t
    rw [Circle.exp_eq_exp]
    refine exists_congr fun m => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
    exact mul_left_cancel₀ two_pi_pos.ne' (h.trans (by ring))
  simp only [planeProj, ContinuousMap.coe_mk, Prod.ext_iff, h, Prod.fst_add, Prod.snd_add,
    Prod.exists]
  exact ⟨fun ⟨⟨a, ha⟩, b, hb⟩ => ⟨a, b, ha, hb⟩, fun ⟨a, b, ha, hb⟩ => ⟨⟨a, ha⟩, b, hb⟩⟩

private theorem isLocalHomeomorph_planeProj : IsLocalHomeomorph planeProj :=
  ((Circle.isCoveringMap_exp.prodMap Circle.isCoveringMap_exp).isLocalHomeomorph.comp
    ((Homeomorph.mulLeft₀ (2 * π) two_pi_pos.ne').prodCongr
      (Homeomorph.mulLeft₀ (2 * π) two_pi_pos.ne')).isLocalHomeomorph)

/-- A connected covering space of the torus with finite fibres is a torus. -/
theorem IsCoveringMap.nonempty_homeomorph_torus {E : Type*} [TopologicalSpace E]
    [PathConnectedSpace E] {p : E → Circle × Circle} (hp : IsCoveringMap p)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) : Nonempty (E ≃ₜ Circle × Circle) := by
  obtain ⟨e₀, he₀⟩ : ∃ e, p e = planeProj 0 := by
    let e : E := Classical.arbitrary E
    let γ : Path (p e) (planeProj 0) := PathConnectedSpace.somePath _ _
    exact ⟨hp.liftPath γ.toContinuousMap e γ.source 1,
      (congrFun (hp.liftPath_lifts γ.toContinuousMap e γ.source) 1).trans γ.target⟩
  obtain ⟨q, ⟨hq0, hpq⟩, -⟩ := hp.existsUnique_continuousMap_lifts planeProj 0 e₀ he₀
  let j : ℤ × ℤ →+ ℝ × ℝ := (Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ)
  -- lifts that agree at one point differ by a translation
  have key : ∀ (a b : ℤ × ℤ) (x₁ : ℝ × ℝ), q (x₁ + j a) = q (x₁ + j b) →
      ∀ x, q (x + j a) = q (x + j b) := fun a b x₁ h x => by
    refine congrFun (hp.eq_of_comp_eq (g₁ := fun x => q (x + j a)) (g₂ := fun x => q (x + j b))
      (by fun_prop) (by fun_prop) (funext fun x => ?_) x₁ h) x
    simp only [Function.comp_apply]
    rw [← Function.comp_apply (f := p), ← Function.comp_apply (f := p) (g := q), hpq]
    exact (planeProj_eq_iff.2 ⟨a, rfl⟩).trans (planeProj_eq_iff.2 ⟨b, rfl⟩).symm
  let L : AddSubgroup (ℤ × ℤ) :=
    { carrier := {n | ∀ x, q (x + j n) = q x}
      zero_mem' := fun x => by simp
      add_mem' := fun {a b} ha hb x => by rw [j.map_add, ← add_assoc, hb, ha]
      neg_mem' := fun {a} ha x => by
        conv_rhs => rw [← neg_add_cancel_right x (j a), ha]
        rw [j.map_neg] }
  have hmem : ∀ {n : ℤ × ℤ} (x : ℝ × ℝ), q (x + j n) = q x → n ∈ L := fun {n} x h y => by
    simpa using key n 0 x (by simpa using h) y
  -- the lattice has finite index
  have hidx : L.FiniteIndex := by
    have := (hfin (planeProj 0)).to_subtype
    let g : (ℤ × ℤ) ⧸ L → p ⁻¹' {planeProj 0} := fun c => ⟨q (j c.out), by
      show (p ∘ q) (j c.out) = planeProj 0
      rw [hpq]
      exact planeProj_eq_iff.2 ⟨c.out, (zero_add _).symm⟩⟩
    have hg : Function.Injective g := fun a b h => by
      have h' : q (j a.out + j (-a.out + b.out)) = q (j a.out) := by
        rw [j.map_add, j.map_neg, add_neg_cancel_left]
        exact (Subtype.ext_iff.1 h).symm
      rw [← a.out_eq', ← b.out_eq']
      exact QuotientAddGroup.eq.2 (hmem _ h')
    have := Finite.of_injective g hg
    exact AddSubgroup.finiteIndex_of_finite_quotient
  -- a basis of the lattice
  let L' : Submodule ℤ (ℤ × ℤ) := L.toIntSubmodule
  have hrank : Module.finrank ℤ L' = 2 := by
    refine le_antisymm ((Submodule.finrank_le L').trans_eq (by simp)) ?_
    let f : ℤ × ℤ →ₗ[ℤ] L' :=
      { toFun := fun n => ⟨L.index • n, AddSubgroup.nsmul_index_mem L n⟩
        map_add' := fun a b => Subtype.ext (smul_add _ _ _)
        map_smul' := fun c a => Subtype.ext (smul_comm _ _ _) }
    have hf : Function.Injective f := fun a b h =>
      smul_right_injective (ℤ × ℤ) hidx.index_ne_zero (Subtype.ext_iff.1 h)
    simpa using LinearMap.finrank_le_finrank_of_injective hf
  let B := Module.finBasisOfFinrankEq ℤ L' hrank
  let b : Fin 2 → ℤ × ℤ := fun i => B i
  have hspan : ∀ {n : ℤ × ℤ}, n ∈ L ↔ ∃ c d : ℤ, n = c • b 0 + d • b 1 := by
    intro n
    refine ⟨fun hn => ⟨B.repr ⟨n, hn⟩ 0, B.repr ⟨n, hn⟩ 1, ?_⟩, ?_⟩
    · have h := congrArg Subtype.val (B.sum_repr ⟨n, hn⟩)
      rw [Fin.sum_univ_two] at h
      exact h.symm
    · rintro ⟨c, d, rfl⟩
      exact L.add_mem (L.zsmul_mem (B 0).2 c) (L.zsmul_mem (B 1).2 d)
  have hdet : (b 0).1 * (b 1).2 - (b 0).2 * (b 1).1 ≠ 0 := by
    intro h
    -- otherwise the two vectors are dependent
    have hindep : ∀ c d : ℤ, c • b 0 + d • b 1 = 0 → c = 0 ∧ d = 0 := fun c d hcd => by
      have h1 := Fintype.linearIndependent_iff.1 B.linearIndependent ![c, d]
        (Subtype.ext (by simpa [Fin.sum_univ_two, b] using hcd))
      exact ⟨h1 0, h1 1⟩
    obtain ⟨h1, h2⟩ := hindep (b 1).2 (-(b 0).2) (Prod.ext (by simp; linarith) (by simp; ring))
    obtain ⟨h3, h4⟩ := hindep (b 1).1 (-(b 0).1) (Prod.ext (by simp; ring) (by simp; linarith))
    obtain ⟨h5, -⟩ := hindep 1 0 (by ext <;> simp at * <;> omega)
    exact one_ne_zero h5
  let T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    (LinearMap.toSpanSingleton ℝ _ (j (b 0))).coprod (LinearMap.toSpanSingleton ℝ _ (j (b 1)))
  have hT : ∀ s t : ℝ, T (s, t) = s • j (b 0) + t • j (b 1) := fun s t => rfl
  have hTi : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun z hz => ?_
    obtain ⟨s, t⟩ := z
    simp only [hT, j, AddMonoidHom.coe_prodMap, Int.coe_castAddHom, Prod.map, Prod.smul_mk,
      smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero] at hz
    have hd : (((b 0).1 * (b 1).2 - (b 0).2 * (b 1).1 : ℤ) : ℝ) ≠ 0 := mod_cast hdet
    push_cast at hd
    have hs : s = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right hd
      linear_combination ((b 1).2 : ℝ) * hz.1 - ((b 1).1 : ℝ) * hz.2
    have ht : t = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right hd
      linear_combination ((b 0).1 : ℝ) * hz.2 - ((b 0).2 : ℝ) * hz.1
    simp [hs, ht]
  let A := (LinearEquiv.ofInjectiveEndo T hTi).toContinuousLinearEquiv
  -- the covering by the plane factors
  let r : C(ℝ × ℝ, E) := q.comp ⟨A, A.continuous⟩
  have hr : ∀ x y, r x = r y ↔ planeProj x = planeProj y := by
    intro x y
    have hjA : ∀ c d : ℤ, j (c • b 0 + d • b 1) = A ((c : ℝ), (d : ℝ)) := fun c d => by
      rw [map_add, map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
      rfl
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : planeProj (A x) = planeProj (A y) := by
        rw [← hpq]; exact congrArg p h
      obtain ⟨n, hn⟩ := planeProj_eq_iff.1 h'
      have hn' : q (A y + j n) = q (A y) := (congrArg q hn).symm.trans h
      obtain ⟨c, d, hcd⟩ := hspan.1 (hmem _ hn')
      refine planeProj_eq_iff.2 ⟨(c, d), A.injective ?_⟩
      rw [map_add, ← hjA, ← hcd]
      exact hn
    · obtain ⟨⟨c, d⟩, rfl⟩ := planeProj_eq_iff.1 h
      show q (A (y + _)) = q (A y)
      rw [map_add, ← hjA]
      exact (hspan.2 ⟨c, d, rfl⟩) (A y)
  have hrs : Function.Surjective r := by
    refine fun e => ?_
    let γ : Path e₀ e := PathConnectedSpace.somePath _ _
    have hlift : IsCoveringMap planeProj :=
      (Circle.isCoveringMap_exp.prodMap Circle.isCoveringMap_exp).comp_homeomorph
        ((Homeomorph.mulLeft₀ (2 * π) two_pi_pos.ne').prodCongr
          (Homeomorph.mulLeft₀ (2 * π) two_pi_pos.ne'))
    let Γ := hlift.liftPath ((⟨p, hp.continuous⟩ : C(E, _)).comp γ.toContinuousMap) 0
      (by simp [he₀])
    have h0 : Γ 0 = 0 := hlift.liftPath_zero _ _ _
    have hΓ : q.comp Γ = γ.toContinuousMap := DFunLike.ext' <| hp.eq_of_comp_eq
      (q.comp Γ).continuous γ.continuous
      (funext fun t => by
        show (p ∘ q) (Γ t) = p (γ t)
        rw [hpq]
        exact congrFun (hlift.liftPath_lifts _ _ _) t) 0 (by simp [h0, hq0])
    refine ⟨A.symm (Γ 1), ?_⟩
    show q (A (A.symm (Γ 1))) = e
    rw [A.apply_symm_apply]
    exact (DFunLike.congr_fun hΓ 1).trans γ.target
  have hro : IsLocalHomeomorph r := by
    have hpq' : IsLocalHomeomorph (p ∘ q) := hpq.symm ▸ isLocalHomeomorph_planeProj
    have : IsLocalHomeomorph q := hpq'.of_comp hp.isLocalHomeomorph q.continuous
    exact this.comp A.toHomeomorph.isLocalHomeomorph
  have hq₀ : IsOpenQuotientMap planeProj := ⟨fun z => by
    obtain ⟨s, hs⟩ := Circle.exp_surjective z.1
    obtain ⟨t, ht⟩ := Circle.exp_surjective z.2
    exact ⟨(s / (2 * π), t / (2 * π)), Prod.ext
      (by simpa [planeProj, mul_div_cancel₀ _ two_pi_pos.ne'] using hs)
      (by simpa [planeProj, mul_div_cancel₀ _ two_pi_pos.ne'] using ht)⟩,
    planeProj.continuous, isLocalHomeomorph_planeProj.isOpenMap⟩
  have hr₀ : IsOpenQuotientMap r := ⟨hrs, r.continuous, hro.isOpenMap⟩
  choose σ hσ using hq₀.surjective
  choose τ hτ using hrs
  refine ⟨⟨⟨fun e => planeProj (τ e), fun z => r (σ z), fun e => ?_, fun z => ?_⟩, ?_, ?_⟩⟩
  · exact ((hr _ _).2 (hσ _)).trans (hτ e)
  · exact ((hr _ _).1 (hτ _)).trans (hσ z)
  · refine hr₀.isQuotientMap.continuous_iff.2 ?_
    convert planeProj.continuous using 1
    exact funext fun x => (hr _ _).1 (hτ _)
  · refine hq₀.isQuotientMap.continuous_iff.2 ?_
    convert r.continuous using 1
    exact funext fun x => (hr _ _).2 (hσ _)
