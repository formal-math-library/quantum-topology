/-
Coordinates adapted to a discrete group with two independent translations.
-/
import Canon.Lemmas.Riemannian.Coordinate.Defs
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Plane lattices of motions

A group acts freely and properly on three-space by orientation preserving isometries, is not
cocompact, and contains two independent translations.  Then it preserves the planes parallel to
the translations up to the reflection in one of them, and the elements that keep each plane are
the translations of a lattice of the plane: in suitable coordinates `((s, t), h)` each element
adds integers to `(s, t)` and keeps `h`, or negates `h`, and all integral translations occur.

## Main results

* `LocalModels.exists_coordinates_of_normal`: coordinates along an invariant family of planes.
* `LocalModels.exists_coordinates_of_translations`: the coordinates without cocompactness.
-/

noncomputable section

open Metric Set Function Module
open scoped RealInnerProductSpace

namespace LocalModels

open Riemannian.Coord (Space)

variable {Γ : Type*} [Group Γ] (ψ : Γ →* (Space 3 ≃ᵢ Space 3))

/-- A motion is its linear part followed by a translation. -/
private theorem apply_eq_linear_add (g : Γ) (x : Space 3) :
    ψ g x = (ψ g).toRealLinearIsometryEquiv x + ψ g 0 := by simp

/-- The powers of a translation translate by the multiples of its vector. -/
theorem apply_zpow_of_translation {c : Γ} {w : Space 3} (hc : ∀ x, ψ c x = x + w) (i : ℤ) :
    ∀ x, ψ (c ^ i) x = x + (i : ℝ) • w := by
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    intro x
    rw [zpow_add_one, map_mul, IsometryEquiv.mul_apply, ih, hc]
    push_cast
    module
  | pred i ih =>
    intro x
    have h := hc (ψ (c ^ (-(i : ℤ) - 1)) x)
    rw [← IsometryEquiv.mul_apply, ← map_mul, ← zpow_one_add,
      show (1 : ℤ) + (-(i : ℤ) - 1) = -(i : ℤ) by ring, ih] at h
    rw [← sub_eq_of_eq_add h]
    push_cast
    module

/-- Two translations and an element that shifts the transverse coordinate make a group cocompact. -/
private theorem false_of_shift {n u v : Space 3} {a b : Γ} (hn : ⟪n, n⟫ = (1 : ℝ))
    (hU : ∀ y : Space 3, ⟪y, n⟫ = 0 → ∃ s t : ℝ, s • u + t • v = y)
    (ha : ∀ x, ψ a x = x + u) (hb : ∀ x, ψ b x = x + v)
    (hnc : ∀ R : ℝ, ∃ x, ∀ g : Γ, R < dist (ψ g 0) x) {g : Γ} {c : ℝ} (hc : c ≠ 0)
    (hg : ∀ x, ⟪ψ g x, n⟫ = ⟪x, n⟫ + c) : False := by
  have hpow : ∀ m : ℤ, ∀ x, ⟪ψ (g ^ m) x, n⟫ = ⟪x, n⟫ + (m : ℝ) * c := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih =>
      intro x
      rw [zpow_add_one, map_mul, IsometryEquiv.mul_apply, ih, hg]
      push_cast
      ring
    | pred i ih =>
      intro x
      have h := hg (ψ (g ^ (-(i : ℤ) - 1)) x)
      rw [← IsometryEquiv.mul_apply, ← map_mul, ← zpow_one_add,
        show (1 : ℤ) + (-(i : ℤ) - 1) = -(i : ℤ) by ring, ih] at h
      push_cast at h ⊢
      linarith
  obtain ⟨x, hx⟩ := hnc (|c| + ‖u‖ + ‖v‖)
  set m := ⌊⟪x, n⟫ / c⌋
  set y := ψ (g ^ m) 0
  have hfr : ⟪x, n⟫ - ⟪y, n⟫ = Int.fract (⟪x, n⟫ / c) * c := by
    rw [hpow, inner_zero_left, zero_add, ← Int.self_sub_floor, sub_mul,
      div_mul_cancel₀ _ hc]
  set r := Int.fract (⟪x, n⟫ / c) * c
  obtain ⟨s, t, hst⟩ := hU (x - y - r • n) (by
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, hn, hfr]; ring)
  refine absurd (hx (a ^ ⌊s⌋ * (b ^ ⌊t⌋ * g ^ m))) (not_lt.2 ?_)
  rw [map_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
    apply_zpow_of_translation ψ ha, apply_zpow_of_translation ψ hb,
    dist_comm, dist_eq_norm]
  have he : x - (ψ (g ^ m) 0 + (⌊t⌋ : ℝ) • v + (⌊s⌋ : ℝ) • u) =
      r • n + (Int.fract s • u + Int.fract t • v) := by
    rw [← Int.self_sub_floor, ← Int.self_sub_floor, sub_smul, sub_smul,
      show x = s • u + t • v + (y + r • n) by rw [hst]; abel]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  rw [norm_smul, norm_smul, norm_smul, (norm_eq_sqrt_real_inner n).trans (by
      rw [hn, Real.sqrt_one]),
    mul_one, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |r| ≤ |c| := by
    rw [abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg c) (Int.fract_lt_one _).le
  have h2 : ∀ (s : ℝ) (w : Space 3), |Int.fract s| * ‖w‖ ≤ ‖w‖ := fun s w => by
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg w) (Int.fract_lt_one _).le
  linarith [h2 s u, h2 t v]

/-- A linear isometry of positive determinant that fixes two orthogonal vectors is the identity. -/
theorem eq_self_of_fix_pair {L : Space 3 ≃ₗᵢ[ℝ] Space 3}
    (hdet : 0 < LinearMap.det (L.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3)) {w n : Space 3}
    (hw0 : w ≠ 0) (hwn : ⟪w, n⟫ = (0 : ℝ)) (hLw : L w = w) (hLn : L n = n)
    (hn : ⟪n, n⟫ = (1 : ℝ)) : ∀ x, L x = x := by
  let P : Submodule ℝ (Space 3) := Submodule.span ℝ {w, n}
  have hPfix : ∀ p ∈ P, L p = p := fun p hp => by
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hp
    rw [map_add, map_smul, map_smul, hLw, hLn]
  have hli : LinearIndependent ℝ ![w, n] := LinearIndependent.pair_iff.2 fun s t h => by
    have h1 := congrArg (fun y => ⟪y, n⟫) h
    simp only [inner_add_left, real_inner_smul_left, hwn, hn, mul_zero, mul_one,
      zero_add, inner_zero_left] at h1
    subst h1
    exact ⟨by simpa [hw0] using h, rfl⟩
  have hP : finrank ℝ P = 2 := by
    have := finrank_span_eq_card hli
    rw [Matrix.range_cons_cons_empty] at this
    simpa using this
  have hP1 : finrank ℝ Pᗮ = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal P
    rw [finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨q, hq0, hspan⟩ := finrank_eq_one_iff'.1 hP1
  have hLq : L q ∈ Pᗮ := (Submodule.mem_orthogonal _ _).2 fun p hp => by
    rw [← hPfix p hp, L.inner_map_map]
    exact (Submodule.mem_orthogonal _ _).1 q.2 p hp
  obtain ⟨c, hc⟩ := hspan ⟨L q, hLq⟩
  have hc' : L q = c • (q : Space 3) := (congrArg Subtype.val hc).symm
  have habs : |c| = 1 := by
    have h := L.norm_map (q : Space 3)
    rw [hc', norm_smul] at h
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 fun h0 => hq0 (Subtype.ext h0))
      ((Real.norm_eq_abs c) ▸ h.trans (one_mul _).symm)
  have hdec : ∀ x, L x = P.starProjection x + c • (x - P.starProjection x) := fun x => by
    have hr : x - P.starProjection x ∈ Pᗮ := P.sub_starProjection_mem_orthogonal x
    obtain ⟨d, hd⟩ := hspan ⟨_, hr⟩
    have hd' : x - P.starProjection x = d • (q : Space 3) := (congrArg Subtype.val hd).symm
    conv_lhs => rw [← add_sub_cancel (P.starProjection x) x]
    rw [map_add, hPfix _ (P.starProjection_apply_mem x), hd', map_smul, hc', smul_comm]
  rcases abs_eq (zero_le_one (α := ℝ)) |>.1 habs with rfl | rfl
  · exact fun x => by rw [hdec, one_smul, add_sub_cancel]
  · have : (L.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3) = P.reflection.toLinearMap :=
        LinearMap.ext fun x => by
      show L x = P.reflection x
      rw [hdec, Submodule.reflection_apply, two_nsmul]
      module
    rw [this, Submodule.det_reflection, hP1] at hdet
    norm_num at hdet

/-- A free orientation preserving motion that keeps the planes orthogonal to a unit vector is a
translation along them. -/
private theorem translation_of_fix_normal {T : Space 3 ≃ᵢ Space 3} {n : Space 3}
    (hn : ⟪n, n⟫ = (1 : ℝ)) (hTn : T.toRealLinearIsometryEquiv n = n) (ht : ⟪T 0, n⟫ = 0)
    (hdet : 0 < LinearMap.det (T.toRealLinearIsometryEquiv.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3))
    (hfree : (∃ x, T x = x) → T = 1) : ∀ x, T x = x + T 0 := by
  set L := T.toRealLinearIsometryEquiv with hLdef
  have hT : ∀ x, T x = L x + T 0 := fun x => by simp [L]
  let U : Submodule ℝ (Space 3) := (ℝ ∙ n)ᗮ
  have hU : ∀ y, y ∈ U ↔ ⟪y, n⟫ = 0 := fun y =>
    Submodule.mem_orthogonal_singleton_iff_inner_left
  suffices hL : ∀ x, L x = x from fun x => by rw [hT, hL]
  by_cases hfix : ∃ w ∈ U, w ≠ 0 ∧ L w = w
  · obtain ⟨w, hwU, hw0, hLw⟩ := hfix
    exact eq_self_of_fix_pair hdet hw0 ((hU w).1 hwU) hLw hTn hn
  · -- otherwise there is a fixed point
    push Not at hfix
    let M : U →ₗ[ℝ] U := ((L.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3) - LinearMap.id).restrict
        fun y hy => by
      show L y - y ∈ U
      rw [hU, inner_sub_left, (hU y).1 hy, sub_zero,
        show ⟪L y, n⟫ = ⟪L y, L n⟫ by rw [hTn], L.inner_map_map]
      exact (hU y).1 hy
    have hinj : Injective M := (injective_iff_map_eq_zero M).2 fun y hy => Subtype.ext (by
      by_contra h0
      exact hfix y y.2 h0 (sub_eq_zero.1 (congrArg Subtype.val hy)))
    obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨-T 0, by simp [hU, ht]⟩
    have h1 := hfree ⟨y, by
      have h : L (y : Space 3) - y = -T 0 := congrArg Subtype.val hy
      rw [hT, eq_add_of_sub_eq h]
      abel⟩
    intro x
    rw [hLdef, IsometryEquiv.toRealLinearIsometryEquiv_apply, h1]
    simp

/-- A unit vector normal to two independent vectors of three-space. -/
theorem exists_unit_normal {u v : Space 3} (hli : LinearIndependent ℝ ![u, v]) :
    ∃ n : Space 3, ⟪n, n⟫ = (1 : ℝ) ∧ ⟪u, n⟫ = 0 ∧ ⟪v, n⟫ = 0 := by
  let P : Submodule ℝ (Space 3) := Submodule.span ℝ (range ![u, v])
  have hP1 : finrank ℝ Pᗮ = 1 := by
    have h1 : finrank ℝ P = 2 := by simpa using finrank_span_eq_card hli
    have := Submodule.finrank_add_finrank_orthogonal P
    rw [finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨q, hq0, -⟩ := finrank_eq_one_iff'.1 hP1
  have hq : (q : Space 3) ≠ 0 := fun h => hq0 (Subtype.ext h)
  refine ⟨‖(q : Space 3)‖⁻¹ • (q : Space 3), ?_, ?_, ?_⟩
  · rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hq), one_pow]
  all_goals
    rw [real_inner_smul_right, (Submodule.mem_orthogonal _ _).1 q.2 _
      (Submodule.subset_span (by simp)), mul_zero]

/-- **Coordinates along invariant planes.**  If the linear parts keep the normal of two independent
translations up to sign, in suitable coordinates `((s, t), h)`, with `h` the height along the
normal measured from `κ`, the elements that keep the height are the integral translations. -/
theorem exists_coordinates_of_normal (hfin : ∀ R : ℝ, {g : Γ | dist (ψ g 0) 0 ≤ R}.Finite)
    (hfree : ∀ g x, ψ g x = x → g = 1)
    (hdet : ∀ g, 0 < LinearMap.det
      ((ψ g).toRealLinearIsometryEquiv.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3))
    {n u v : Space 3} {a b : Γ} (hn : ⟪n, n⟫ = (1 : ℝ)) (hun : ⟪u, n⟫ = 0) (hvn : ⟪v, n⟫ = 0)
    (hli : LinearIndependent ℝ ![u, v]) (ha : ∀ x, ψ a x = x + u) (hb : ∀ x, ψ b x = x + v)
    (hLn : ∀ g, (ψ g).toRealLinearIsometryEquiv n = n ∨ (ψ g).toRealLinearIsometryEquiv n = -n)
    (κ : ℝ) :
    ∃ Ψ : Space 3 ≃ₜ (ℝ × ℝ) × ℝ, (∀ x, (Ψ x).2 = ⟪x, n⟫ - κ) ∧
      (∀ g, (∀ x, ⟪ψ g x, n⟫ = ⟪x, n⟫) →
        ∃ i j : ℤ, ∀ x, Ψ (ψ g x) = Ψ x + (((i : ℝ), (j : ℝ)), 0)) ∧
      ∀ i j : ℤ, ∃ g, ∀ x, Ψ (ψ g x) = Ψ x + (((i : ℝ), (j : ℝ)), 0) := by
  classical
  let U : Submodule ℝ (Space 3) := (ℝ ∙ n)ᗮ
  have hU : ∀ y, y ∈ U ↔ ⟪y, n⟫ = 0 := fun y =>
    Submodule.mem_orthogonal_singleton_iff_inner_left
  have hn0 : n ≠ 0 := fun h => by simp [h] at hn
  have hUrank : finrank ℝ U = 2 := by
    have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n)
    rw [finrank_span_singleton hn0, finrank_euclideanSpace_fin] at this
    show finrank ℝ (ℝ ∙ n)ᗮ = 2
    omega
  have huvU : Submodule.span ℝ ({u, v} : Set (Space 3)) = U := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
    · rintro _ (rfl | rfl)
      exacts [(hU _).2 hun, (hU _).2 hvn]
    · rw [hUrank, ← Matrix.range_cons_cons_empty u v, finrank_span_eq_card hli]
      simp
  have hspan : ∀ y : Space 3, ⟪y, n⟫ = 0 → ∃ s t : ℝ, s • u + t • v = y := fun y hy =>
    Submodule.mem_span_pair.1 (huvU.symm ▸ (hU y).2 hy)
  let L : Γ → (Space 3 ≃ₗᵢ[ℝ] Space 3) := fun g => (ψ g).toRealLinearIsometryEquiv
  have hψ : ∀ g x, ψ g x = L g x + ψ g 0 := apply_eq_linear_add ψ
  set h₀ : Space 3 → ℝ := fun x => ⟪x, n⟫
  -- the elements that keep the normal are translations along the plane
  have htrans : ∀ g, (∀ x, ⟪ψ g x, n⟫ = ⟪x, n⟫) → (∀ x, ψ g x = x + ψ g 0) ∧
      ψ g 0 ∈ U := fun g hg => by
    have h0 : ⟪ψ g 0, n⟫ = 0 := by simpa using hg 0
    have hgn : L g n = n := by
      refine (hLn g).resolve_right fun hneg => ?_
      have h1 := hg n
      rw [hψ, inner_add_left, h0, add_zero, show L g n = -n from hneg, inner_neg_left, hn] at h1
      norm_num at h1
    exact ⟨translation_of_fix_normal hn hgn h0 (hdet g) fun ⟨x, hx⟩ => by
      rw [hfree g x hx, map_one], (hU _).2 h0⟩
  let Λ : Submodule ℤ U := AddSubgroup.toIntSubmodule
    { carrier := {t | ∃ g, ∀ x, ψ g x = x + (t : Space 3)}
      zero_mem' := ⟨1, fun x => by simp⟩
      add_mem' := fun {s t} ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨g * g', fun x => by
        rw [map_mul, IsometryEquiv.mul_apply, hg', hg, Submodule.coe_add]; abel⟩
      neg_mem' := fun {t} ⟨g, hg⟩ => ⟨g⁻¹, fun x => (ψ g).injective (by
        rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, hg, Submodule.coe_neg]
        simp)⟩ }
  have hΛ : ∀ t : U, t ∈ Λ ↔ ∃ g, ∀ x, ψ g x = x + (t : Space 3) := fun t => Iff.rfl
  have : DiscreteTopology Λ := by
    refine discreteTopology_iff_isOpen_singleton_zero.2 ?_
    have hfinite : {t : Λ | ‖((t : U) : Space 3)‖ ≤ 1}.Finite := by
      choose gΛ hgΛ using fun t : Λ => (hΛ t).1 t.2
      refine Set.Finite.of_finite_image ((hfin 1).subset ?_) (f := gΛ) ?_
      · rintro _ ⟨t, ht, rfl⟩
        show dist (ψ (gΛ t) 0) 0 ≤ 1
        rw [hgΛ, zero_add, dist_zero_right]
        exact ht
      · intro s _ t _ hst
        refine Subtype.ext (Subtype.ext ?_)
        have h1 := hgΛ s 0
        rw [hst, hgΛ t 0, zero_add, zero_add] at h1
        exact h1.symm
    have hc : IsClosed ({t : Λ | ‖((t : U) : Space 3)‖ ≤ 1} \ {0}) :=
      (hfinite.subset sdiff_le).isClosed
    have ho : IsOpen {t : Λ | ‖((t : U) : Space 3)‖ < 1} :=
      isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val))
        continuous_const
    convert ho.inter hc.isOpen_compl using 1
    refine Subset.antisymm (singleton_subset_iff.2 ⟨by simp, fun h => h.2 rfl⟩) fun t ht => ?_
    by_contra h0
    exact ht.2 ⟨(show ‖((t : U) : Space 3)‖ < 1 from ht.1).le, h0⟩
  have : IsZLattice ℝ Λ := ⟨by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨s, t, hst⟩ := hspan y ((hU _).1 y.2)
    rw [show y = s • (⟨u, (hU u).2 hun⟩ : U) + t • ⟨v, (hU v).2 hvn⟩ from Subtype.ext hst.symm]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ((hΛ _).2 ⟨a, ha⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ((hΛ _).2 ⟨b, hb⟩)))⟩
  have := ZLattice.module_free ℝ Λ
  have := ZLattice.module_finite ℝ Λ
  let w : Basis (Fin 2) ℤ Λ := Module.finBasisOfFinrankEq ℤ Λ ((ZLattice.rank ℝ Λ).trans hUrank)
  let e : Basis (Fin 2) ℝ U := w.ofZLatticeBasis ℝ Λ
  let pr : Space 3 → U := fun x => ⟨x - ⟪x, n⟫ • n, (hU _).2 (by
    rw [inner_sub_left, real_inner_smul_left, hn, mul_one, sub_self])⟩
  let Ψ : Space 3 ≃ₜ (ℝ × ℝ) × ℝ :=
    { toFun := fun x => ((e.equivFun (pr x) 0, e.equivFun (pr x) 1), h₀ x - κ)
      invFun := fun q => ((e.equivFun.symm ![q.1.1, q.1.2] : U) : Space 3) + (q.2 + κ) • n
      left_inv := fun x => by
        show ((e.equivFun.symm ![e.equivFun (pr x) 0, e.equivFun (pr x) 1] : U) : Space 3) + _ = x
        rw [show ![e.equivFun (pr x) 0, e.equivFun (pr x) 1] = e.equivFun (pr x) by
          ext i; fin_cases i <;> rfl, LinearEquiv.symm_apply_apply]
        simp [pr, h₀]
      right_inv := fun q => by
        set y := e.equivFun.symm ![q.1.1, q.1.2] with hy
        have hin : ⟪(y : Space 3) + (q.2 + κ) • n, n⟫ = q.2 + κ := by
          rw [inner_add_left, (hU _).1 y.2, real_inner_smul_left, hn]; ring
        have hpr : pr ((y : Space 3) + (q.2 + κ) • n) = y := Subtype.ext (by
          show (y : Space 3) + (q.2 + κ) • n - ⟪_, n⟫ • n = y
          rw [hin, add_sub_cancel_right])
        refine Prod.ext ?_ ?_
        · show (e.equivFun (pr _) 0, e.equivFun (pr _) 1) = q.1
          rw [hpr, hy, LinearEquiv.apply_symm_apply]
          rfl
        · show ⟪_, n⟫ - κ = q.2
          rw [hin, add_sub_cancel_right]
      continuous_toFun := by
        have h1 : Continuous fun x => e.equivFun (pr x) :=
          (e.equivFun.toLinearMap.continuous_of_finiteDimensional).comp
            (show Continuous pr from Continuous.subtype_mk (by fun_prop) _)
        exact (((continuous_apply 0).comp h1).prodMk ((continuous_apply 1).comp h1)).prodMk
          ((continuous_id.inner continuous_const).sub continuous_const)
      continuous_invFun :=
        (continuous_subtype_val.comp
          (e.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.comp
          (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => ![q.1.1, q.1.2]))).add
            ((continuous_snd.add continuous_const).smul continuous_const) }
  -- integral translations
  have hint : ∀ (g : Γ) (i j : ℤ),
      (∀ x, ψ g x = x + (((i • w 0 + j • w 1 : Λ) : U) : Space 3)) →
        ∀ x, Ψ (ψ g x) = Ψ x + (((i : ℝ), (j : ℝ)), 0) := by
    intro g i j hg x
    set t : U := ((i • w 0 + j • w 1 : Λ) : U) with htdef
    have ht : t = (i : ℝ) • e 0 + (j : ℝ) • e 1 := by
      simp only [e, Basis.ofZLatticeBasis_apply, htdef, Submodule.coe_add, Submodule.coe_smul,
        Int.cast_smul_eq_zsmul]
    have hpr : pr (x + (t : Space 3)) = pr x + t := Subtype.ext (by
      show x + (t : Space 3) - ⟪x + (t : Space 3), n⟫ • n = x - ⟪x, n⟫ • n + t
      rw [inner_add_left, (hU _).1 t.2, add_zero]; abel)
    rw [hg]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · show e.equivFun (pr (x + t)) 0 = e.equivFun (pr x) 0 + i
      rw [hpr, map_add, Pi.add_apply, ht]
      simp
    · show e.equivFun (pr (x + t)) 1 = e.equivFun (pr x) 1 + j
      rw [hpr, map_add, Pi.add_apply, ht]
      simp
    · show ⟪x + (t : Space 3), n⟫ - κ = ⟪x, n⟫ - κ + 0
      rw [inner_add_left, (hU _).1 t.2, add_zero, add_zero]
  refine ⟨Ψ, fun x => rfl, fun g hg => ?_, fun i j => ?_⟩
  · obtain ⟨hg₁, hg₂⟩ := htrans g hg
    have hmem : (⟨ψ g 0, hg₂⟩ : U) ∈ Λ := (hΛ _).2 ⟨g, hg₁⟩
    refine ⟨w.repr ⟨_, hmem⟩ 0, w.repr ⟨_, hmem⟩ 1, hint g _ _ fun x => ?_⟩
    have := w.sum_repr ⟨_, hmem⟩
    rw [Fin.sum_univ_two] at this
    rw [this]
    exact hg₁ x
  · obtain ⟨g, hg⟩ := (hΛ _).1 (i • w 0 + j • w 1 : Λ).2
    exact ⟨g, hint g i j hg⟩

/-- **Adapted coordinates.**  The group keeps the levels of the third coordinate or negates it,
and the elements that keep them are the integral translations of the first two. -/
theorem exists_coordinates_of_translations (hfin : ∀ R : ℝ, {g : Γ | dist (ψ g 0) 0 ≤ R}.Finite)
    (hnc : ∀ R : ℝ, ∃ x, ∀ g : Γ, R < dist (ψ g 0) x) (hfree : ∀ g x, ψ g x = x → g = 1)
    (hdet : ∀ g, 0 < LinearMap.det
      ((ψ g).toRealLinearIsometryEquiv.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3))
    {u v : Space 3} {a b : Γ} (hli : LinearIndependent ℝ ![u, v]) (ha : ∀ x, ψ a x = x + u)
    (hb : ∀ x, ψ b x = x + v) :
    ∃ Ψ : Space 3 ≃ₜ (ℝ × ℝ) × ℝ,
      (∀ g, (∃ i j : ℤ, ∀ x, Ψ (ψ g x) = Ψ x + (((i : ℝ), (j : ℝ)), 0)) ∨
        ∀ x, (Ψ (ψ g x)).2 = -(Ψ x).2) ∧
      ∀ i j : ℤ, ∃ g, ∀ x, Ψ (ψ g x) = Ψ x + (((i : ℝ), (j : ℝ)), 0) := by
  classical
  -- the unit normal of the plane of the translations
  obtain ⟨n, hn, hun, hvn⟩ := exists_unit_normal hli
  let U : Submodule ℝ (Space 3) := (ℝ ∙ n)ᗮ
  have hU : ∀ y, y ∈ U ↔ ⟪y, n⟫ = 0 := fun y =>
    Submodule.mem_orthogonal_singleton_iff_inner_left
  have hn0 : n ≠ 0 := fun h => by simp [h] at hn
  have hUrank : finrank ℝ U = 2 := by
    have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n)
    rw [finrank_span_singleton hn0, finrank_euclideanSpace_fin] at this
    show finrank ℝ (ℝ ∙ n)ᗮ = 2
    omega
  have huvU : Submodule.span ℝ ({u, v} : Set (Space 3)) = U := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
    · rintro _ (rfl | rfl)
      exacts [(hU _).2 hun, (hU _).2 hvn]
    · rw [hUrank, ← Matrix.range_cons_cons_empty u v, finrank_span_eq_card hli]
      simp
  have hspan : ∀ y : Space 3, ⟪y, n⟫ = 0 → ∃ s t : ℝ, s • u + t • v = y := fun y hy =>
    Submodule.mem_span_pair.1 (huvU.symm ▸ (hU y).2 hy)
  let L : Γ → (Space 3 ≃ₗᵢ[ℝ] Space 3) := fun g => (ψ g).toRealLinearIsometryEquiv
  have hψ : ∀ g x, ψ g x = L g x + ψ g 0 := apply_eq_linear_add ψ
  -- the normal is kept up to sign
  have hLn : ∀ g, L g n = n ∨ L g n = -n := by
    intro g
    have hmem : ∀ w, (∃ c : Γ, ∀ x, ψ c x = x + w) → ⟪L g w, n⟫ = 0 := by
      rintro w ⟨c, hc⟩
      by_contra h0
      refine false_of_shift ψ hn hspan ha hb hnc (g := g * c * g⁻¹) h0 fun x => ?_
      rw [map_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, hc,
        hψ g ((ψ g⁻¹) x + w), map_add, add_right_comm, ← hψ, ← IsometryEquiv.mul_apply,
        ← map_mul, mul_inv_cancel, map_one, inner_add_left]
      rfl
    have hperp : ∀ y, ⟪y, n⟫ = 0 → ⟪L g y, n⟫ = 0 := fun y hy => by
      obtain ⟨s, t, rfl⟩ := hspan y hy
      rw [map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hmem u ⟨a, ha⟩, hmem v ⟨b, hb⟩, mul_zero, mul_zero, add_zero]
    set d := ⟪L g n, n⟫
    have hy : L g n - d • n = 0 := by
      set y := L g n - d • n
      have hyU : y ∈ U := (hU y).2 (by
        rw [inner_sub_left, real_inner_smul_left, hn, mul_one, sub_self])
      -- `y` is orthogonal to the plane, onto which the linear part maps the plane
      let M : U →ₗ[ℝ] U := ((L g).toLinearEquiv : Space 3 →ₗ[ℝ] Space 3).restrict fun z hz =>
        (hU _).2 (hperp z ((hU z).1 hz))
      have hMi : Injective M := fun z z' h => Subtype.ext ((L g).injective (congrArg Subtype.val h))
      obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.1 hMi) ⟨y, hyU⟩
      have hz' : L g (z : Space 3) = y := congrArg Subtype.val hz
      refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
      nth_rewrite 1 [← hz']
      rw [inner_sub_right, (L g).inner_map_map, real_inner_smul_right, hz', (hU y).1 hyU,
        (hU _).1 z.2, mul_zero, sub_zero]
    have hd : L g n = d • n := sub_eq_zero.1 hy
    have habs : d * d = 1 := by
      have h := (L g).inner_map_map n n
      rwa [hd, real_inner_smul_left, real_inner_smul_right, hn, mul_one] at h
    rcases mul_self_eq_one_iff.1 habs with h | h <;> simp [hd, h]
  set h₀ : Space 3 → ℝ := fun x => ⟪x, n⟫
  have hkeep : ∀ g, L g n = n → ∀ x, h₀ (ψ g x) = h₀ x := fun g hg => by
    have h1 : ∀ x, h₀ (ψ g x) = h₀ x + h₀ (ψ g 0) := fun x => by
      show ⟪ψ g x, n⟫ = _
      rw [hψ, inner_add_left, show ⟪L g x, n⟫ = ⟪L g x, L g n⟫ by rw [hg],
        (L g).inner_map_map]
    by_cases hc : h₀ (ψ g 0) = 0
    · intro x; rw [h1, hc, add_zero]
    · exact (false_of_shift ψ hn hspan ha hb hnc hc h1).elim
  have hflip : ∀ g, L g n = -n → ∀ x, h₀ (ψ g x) = -h₀ x + h₀ (ψ g 0) := fun g hg x => by
    show ⟪ψ g x, n⟫ = _
    rw [hψ, inner_add_left, show ⟪L g x, n⟫ = -⟪L g x, L g n⟫ by rw [hg, inner_neg_right, neg_neg],
      (L g).inner_map_map]
  obtain ⟨κ, hκ⟩ : ∃ κ, ∀ g, L g n = -n → h₀ (ψ g 0) = 2 * κ := by
    by_cases h : ∃ g₀, L g₀ n = -n
    · obtain ⟨g₀, hg₀⟩ := h
      refine ⟨h₀ (ψ g₀ 0) / 2, fun g hg => ?_⟩
      have hmul : ∀ x, h₀ (ψ (g * g₀) x) = h₀ x + (h₀ (ψ g 0) - h₀ (ψ g₀ 0)) := fun x => by
        rw [map_mul, IsometryEquiv.mul_apply, hflip g hg, hflip g₀ hg₀]
        ring
      by_contra hne
      exact false_of_shift ψ hn hspan ha hb hnc (sub_ne_zero.2 fun he => hne (by rw [he]; ring))
        hmul
    · exact ⟨0, fun g hg => absurd ⟨g, hg⟩ h⟩
  obtain ⟨Ψ, hΨ, htrans, hint⟩ :=
    exists_coordinates_of_normal ψ hfin hfree hdet hn hun hvn hli ha hb hLn κ
  refine ⟨Ψ, fun g => (hLn g).imp (fun hg => htrans g (hkeep g hg)) fun hg x => ?_, hint⟩
  rw [hΨ, hΨ]
  show h₀ (ψ g x) - κ = -(h₀ x - κ)
  rw [hflip g hg, hκ g hg]
  ring

end LocalModels
