/-
The curves of the invariant of a solid torus.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusRepresents.Model
import Canon.Lemmas.Supplements.BorderedFloer.TorusDisplacement
import Canon.Lemmas.FurtherNotions.TypeDParity.LoopDegree

/-!
# The curves of the invariant bound in the manifold

Every map of a manifold with torus boundary to the circle has degree zero along the curves that
represent its invariant.  So the curves of a solid torus are parallel to the one that bounds a disc.

## Main results

* `Supplements.TypeDGrading.degree_eq_zero_of_isTorusCFD`: the degrees.
* `Supplements.TypeDGrading.displacement_of_solidTorus`: the directions in a solid torus.
-/

open Set BorderedFloer BorderedFloer.GeneratorCount
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Supplements.TypeDGrading

variable {M : Type*} [TopologicalSpace M] {bd : Set M} {φ : ℝ × ℝ → M}

/-- A parametrisation of a torus is periodic. -/
theorem apply_add_latticePoint (hφ : IsBorderedStructure bd φ) (x : ℝ × ℝ) (p : ℤ × ℤ) :
    φ (x + latticePoint p) = φ x :=
  (hφ.apply_eq_iff _ _).2 ⟨p.1, p.2, rfl⟩

/-- A map to the circle, read on the plane over a torus, has a logarithm that changes under the
translations of the lattice by multiples of `2π`. -/
theorem exists_planeLog (hφ : IsBorderedStructure bd φ) (f : C(M, Circle)) :
    ∃ (L : C(ℝ × ℝ, ℝ)) (d : ℤ × ℤ →+ ℤ), (∀ x, Circle.exp (L x) = f (φ x)) ∧
      ∀ x p, L (x + latticePoint p) = L x + d p * (2 * π) := by
  obtain ⟨L, hL⟩ := Bruschlinsky.isNull_of_contractibleSpace (f.comp ⟨φ, hφ.continuous⟩)
  have hd : ∀ p, ∃ m : ℤ, ∀ x, L (x + latticePoint p) = L x + m * (2 * π) := fun p =>
    Circle.exists_int_of_exp_eq (F := fun x => L (x + latticePoint p)) (by fun_prop) L.continuous
      fun x => by rw [← hL, ← hL]; exact congrArg f (apply_add_latticePoint hφ x p)
  choose d hd using hd
  refine ⟨L, AddMonoidHom.mk' d fun p q => ?_, fun x => (hL x).symm, fun x p => hd p x⟩
  have h1 := hd (p + q) 0
  have h2 : (0 : ℝ × ℝ) + latticePoint (p + q) = 0 + latticePoint p + latticePoint q := by
    simp [latticePoint]
  rw [h2, hd, hd, add_assoc, ← add_mul, eq_comm] at h1
  have h3 := mul_right_cancel₀ Real.two_pi_pos.ne' (add_left_cancel h1)
  exact_mod_cast h3

/-- The degree along the image of a periodic path is the change of the logarithm. -/
theorem degree_eq_of_planeLog {f : C(M, Circle)} {L : C(ℝ × ℝ, ℝ)} {d : ℤ × ℤ →+ ℤ}
    (hLe : ∀ x, Circle.exp (L x) = f (φ x))
    (hLd : ∀ x p, L (x + latticePoint p) = L x + d p * (2 * π)) {c : ℝ → ℝ × ℝ} (hc : Continuous c)
    {p : ℤ × ℤ} (hp : c 1 = c 0 + latticePoint p) {γ : C(Circle, M)}
    (hγ : ∀ t : ℝ, γ (Circle.exp (2 * π * t)) = φ (c t)) : Circle.degree (f.comp γ) = d p := by
  refine degree_of_path (g := fun t => φ (c (t / 2))) (fun t _ => ?_) f
    (h := fun t => L (c (t / 2))) (by fun_prop) (fun t _ => hLe _) ?_
  · rw [← hγ]
    congr 2
    ring
  · simp [hp, hLd]

/-- A path that is periodic up to a translation of the lattice gives a loop in the torus. -/
theorem exists_imageLoop (hφ : IsBorderedStructure bd φ) {c : ℝ → ℝ × ℝ} (hc : Continuous c)
    {p : ℤ × ℤ} (hp : ∀ t, c (t + 1) = c t + latticePoint p) :
    ∃ γ : C(Circle, M), ∀ t : ℝ, γ (Circle.exp (2 * π * t)) = φ (c t) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have h : Function.Periodic (fun t => φ (c t)) 1 := fun t =>
    (congrArg φ (hp t)).trans (apply_add_latticePoint hφ _ _)
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  have hl : Continuous h.lift := continuous_quot_lift _ (hφ.continuous.comp hc)
  refine ⟨⟨fun u => h.lift (e.symm u), hl.comp e.symm.continuous⟩, fun t => ?_⟩
  have he : e.symm (Circle.exp (2 * π * t)) = (t : AddCircle (1 : ℝ)) := by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      div_one]
  show h.lift (e.symm _) = _
  rw [he]
  exact h.lift_coe t

/-- If the logarithm does not change under the translations, the map has degree zero along every
loop in the torus. -/
theorem degree_eq_zero_of_periodic [T2Space M] (hφ : IsBorderedStructure bd φ) {f : C(M, Circle)}
    {L : C(ℝ × ℝ, ℝ)} (hLe : ∀ x, Circle.exp (L x) = f (φ x))
    (hL : ∀ x p, L (x + latticePoint p) = L x) {γ : C(Circle, M)} (hγ : ∀ u, γ u ∈ range φ) :
    Circle.degree (f.comp γ) = 0 := by
  let Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have : CompactSpace Q := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let q : C(Q, range φ) := ⟨fun x => ⟨φ x, mem_range_self _⟩,
    (hφ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hs : Function.Surjective q := by
    rintro ⟨_, x, rfl⟩
    refine ⟨⟨(Int.fract x.1, Int.fract x.2), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      Subtype.ext ((hφ.apply_eq_iff _ _).2 ⟨-⌊x.1⌋, -⌊x.2⌋, ?_⟩)⟩
    ext <;> simp [Int.fract, sub_eq_add_neg]
  have hq : Topology.IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hs
  let L' : C(Q, ℝ) := L.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hL' : Function.FactorsThrough L' q := fun x y hxy => by
    obtain ⟨i, j, hp⟩ := (hφ.apply_eq_iff _ _).1 (congrArg Subtype.val hxy)
    show L x = L y
    rw [hp]
    exact hL _ (i, j)
  let g : C(range φ, ℝ) := hq.lift L' hL'
  have hg : ∀ x, g (q x) = L x := fun x => DFunLike.congr_fun (hq.lift_comp L' hL') x
  refine Bruschlinsky.isNull_iff_degree_eq_zero.1
    ⟨g.comp ⟨fun u => ⟨γ u, hγ u⟩, by fun_prop⟩, fun u => ?_⟩
  obtain ⟨x, hx⟩ := hs ⟨γ u, hγ u⟩
  show f (γ u) = Circle.exp (g ⟨γ u, hγ u⟩)
  rw [← hx, hg, hLe]
  exact congrArg f (congrArg Subtype.val hx).symm

section

variable [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G} {r : ℕ} {C : Fin r → DecoratedCurve}

/-- The logarithm takes the same value at both ends of a curve of the invariant. -/
theorem planeLog_displacement (hN : IsTorusCFD φ N)
    (hC : IsTypeDOfCurves N C (Homeomorph.refl (ℝ × ℝ))) {f : C(M, Circle)} {L : C(ℝ × ℝ, ℝ)}
    {d : ℤ × ℤ →+ ℤ} (hLe : ∀ x, Circle.exp (L x) = f (φ x))
    (hLd : ∀ x p, L (x + latticePoint p) = L x + d p * (2 * π)) (c : Fin r) {p : ℤ × ℤ}
    (hp : ∀ t, (C c).curve (t + 1) = (C c).curve t + latticePoint p) : d p = 0 := by
  have hloop : ∀ v : ℤ × ℤ, ∃ γ : C(Circle, M),
      (∀ t : ℝ, γ (Circle.exp (2 * π * t)) = φ (t • latticePoint v)) ∧
        Circle.degree (f.comp γ) = d v := fun v => by
    have hc : Continuous fun t : ℝ => t • latticePoint v := by fun_prop
    obtain ⟨γ, hγ⟩ := exists_imageLoop hN.1 hc (p := v) fun t => by rw [add_smul, one_smul]
    exact ⟨γ, hγ, degree_eq_of_planeLog hLe hLd hc (by simp) hγ⟩
  obtain ⟨α, hα, hdα⟩ := hloop (0, 1)
  obtain ⟨β, hβ, hdβ⟩ := hloop (1, 0)
  have key := displacement_of_isTorusCFD hN f (α := α) (β := β)
    (fun t => by simp [hα, latticePoint]) (fun t => by simp [hβ, latticePoint]) hC c hp
  rw [hdα, hdβ] at key
  have h : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
  rwa [h, map_add, map_zsmul, map_zsmul]

/-- **The curves of the invariant bound in the manifold**, as far as maps to the circle see it: the
degree of such a map along each of them is zero. -/
theorem degree_eq_zero_of_isTorusCFD (hN : IsTorusCFD φ N)
    (hC : IsTypeDOfCurves N C (Homeomorph.refl (ℝ × ℝ))) (f : C(M, Circle)) (c : Fin r)
    {γ : C(Circle, M)} (hγ : ∀ t : ℝ, γ (Circle.exp (2 * π * t)) = φ ((C c).curve t)) :
    Circle.degree (f.comp γ) = 0 := by
  obtain ⟨hc, ⟨p, hp⟩, -⟩ := (C c).isImmersed.1
  obtain ⟨L, d, hLe, hLd⟩ := exists_planeLog hN.1 f
  rw [degree_eq_of_planeLog hLe hLd hc (by simpa using hp 0) hγ,
    planeLog_displacement hN hC hLe hLd c hp]

end

/-- **The curves of a solid torus** are parallel to the one that bounds a disc: if the line in the
direction `v` runs along a meridian disc, the displacements of the curves of the invariant are
parallel to `v`. -/
theorem displacement_of_solidTorus {φ : ℝ × ℝ → SolidModel} {G : Type*} [Fintype G] [DecidableEq G]
    {N : TypeD G} {r : ℕ} {C : Fin r → DecoratedCurve} {v : ℤ × ℤ}
    (hv : ∀ t : ℝ, (SolidModel.coe (φ (t • latticePoint v))).2 = 1) (hN : IsTorusCFD φ N)
    (hC : IsTypeDOfCurves N C (Homeomorph.refl (ℝ × ℝ))) (c : Fin r) {p : ℤ × ℤ}
    (hp : ∀ t, (C c).curve (t + 1) = (C c).curve t + latticePoint p) :
    p.1 * v.2 = p.2 * v.1 := by
  let f : C(SolidModel, Circle) := ⟨SolidModel.angle, SolidModel.continuous_coe.snd.subtype_mk _⟩
  obtain ⟨L, d, hLe, hLd⟩ := exists_planeLog hN.1 f
  have hdp := planeLog_displacement hN hC hLe hLd c hp
  have hdv : d v = 0 := by
    have h1 : L ((1 : ℝ) • latticePoint v) = L 0 := congrFun (Circle.eq_of_exp_eq
      (F := fun t : ℝ => L (t • latticePoint v)) (G := fun _ => L 0) (by fun_prop) continuous_const
      (fun t => Circle.ext (by
        have h0 := hv 0
        rw [zero_smul] at h0
        rw [hLe, hLe]
        exact (hv t).trans h0.symm)) 0 (by simp)) 1
    have h2 := hLd 0 v
    rw [zero_add, ← one_smul ℝ (latticePoint v), h1, left_eq_add] at h2
    exact_mod_cast (mul_eq_zero.1 h2).resolve_right Real.two_pi_pos.ne'
  have hd : ∀ p, d p = p.1 * d (1, 0) + p.2 * d (0, 1) := fun p => by
    have h2 : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    rw [h2, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]
    simp
  -- the circle coordinate is not null on the boundary
  have hne : d (1, 0) ≠ 0 ∨ d (0, 1) ≠ 0 := by
    by_contra! h0
    have hb : ∀ u : Circle, ‖((1 : ℂ), (u : ℂ)).1‖ ≤ 1 ∧ ‖((1 : ℂ), (u : ℂ)).2‖ = 1 :=
      fun u => ⟨norm_one.le, u.norm_coe⟩
    let γ : C(Circle, SolidModel) := ⟨fun u => SolidModel.point (1, u), continuousOn_univ.1
      (SolidModel.continuousOn_point (by fun_prop) fun u _ => hb u)⟩
    have h1 := degree_eq_zero_of_periodic hN.1 hLe (fun x p => by simp [hLd, hd p, h0]) (γ := γ)
      fun u => by
        rw [hN.1.range_eq, SolidModel.boundary_eq]
        simp [γ, SolidModel.coe_point (hb u)]
    rw [show f.comp γ = ContinuousMap.id Circle from ContinuousMap.ext fun u => Circle.ext (by
      show (SolidModel.coe (SolidModel.point (1, u))).2 = u
      rw [SolidModel.coe_point (hb u)]), Circle.degree_id] at h1
    exact one_ne_zero h1
  rw [hd] at hdp hdv
  rcases hne with h | h <;> refine mul_right_cancel₀ h ?_
  · linear_combination v.2 * hdp - p.2 * hdv
  · linear_combination p.1 * hdv - v.1 * hdp

end Supplements.TypeDGrading
