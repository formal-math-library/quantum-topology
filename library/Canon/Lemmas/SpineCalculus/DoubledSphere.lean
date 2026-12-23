/-
The doubled tetrahedron as an idealizable charged D-triangulation of the 3-sphere.
-/
import Canon.QuantumHyperbolic.DTriangulation
import Canon.Lemmas.TuraevViro.GluedTetrahedra
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-!
# The doubled tetrahedron as a triangulation of the 3-sphere

Two tetrahedra glued along their boundaries form the unit sphere of `ℝ⁴`: a point with barycentric
coordinates `x` of the tetrahedron `t` goes to the direction of
`(x₁ - x₀, x₂ - x₀, x₃ - x₀, ± min xᵢ)`.  With the edges `01, 12, 23, 30` as link, the identity
branching, the coboundary of the translations by `0, 1, 2, 3` as cocycle and the charge `1` on the
edges `02, 13` this is a charged D-triangulation of the sphere with trivial character.
-/

noncomputable section

open TuraevViro QuantumHyperbolic

namespace SpineCalculus.DoubledSphere

/-- The unit sphere of `ℝ⁴`. -/
abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The least of four numbers. -/
def least (x : Fin 4 → ℝ) : ℝ := min (min (x 0) (x 1)) (min (x 2) (x 3))

/-- The least number is below each of the four. -/
theorem least_le (x : Fin 4 → ℝ) (a : Fin 4) : least x ≤ x a := by
  fin_cases a <;> simp [least]

/-- The least number is one of the four. -/
theorem exists_least_eq (x : Fin 4 → ℝ) : ∃ a, least x = x a := by
  simp only [least]
  rcases min_choice (x 0) (x 1) with h | h <;> rcases min_choice (x 2) (x 3) with h' | h' <;>
    rw [h, h'] <;>
    first
      | (rcases min_choice (x 0) (x 2) with e | e <;> exact ⟨_, e⟩)
      | (rcases min_choice (x 0) (x 3) with e | e <;> exact ⟨_, e⟩)
      | (rcases min_choice (x 1) (x 2) with e | e <;> exact ⟨_, e⟩)
      | (rcases min_choice (x 1) (x 3) with e | e <;> exact ⟨_, e⟩)

/-- The least of four numbers is continuous. -/
theorem continuous_least : Continuous least :=
  ((continuous_apply 0).min (continuous_apply 1)).min
    ((continuous_apply 2).min (continuous_apply 3))

/-- The sign of a tetrahedron: `1` for the first and `-1` for the second. -/
def sign (t : Bool) : ℝ := if t then -1 else 1

/-- The vector `(x₁ - x₀, x₂ - x₀, x₃ - x₀, ± min xᵢ)`. -/
def vec (t : Bool) (x : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[x 1 - x 0, x 2 - x 0, x 3 - x 0, sign t * least x]

/-- The vector of a point of a tetrahedron is not zero. -/
theorem vec_ne_zero (t : Bool) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) : vec t x ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  have hs := hx.2
  rw [Fin.sum_univ_four] at hs
  simp [vec, sign] at h0 h1 h2 h3
  obtain ⟨a, ha⟩ := exists_least_eq x
  have ha0 : x a = x 0 := by fin_cases a <;> simp <;> linarith
  cases t <;> simp at h3 <;> linarith

/-- The map of the two tetrahedra to the sphere. -/
def toSphere (t : Bool) (x : stdSimplex ℝ (Fin 4)) : S3 :=
  ⟨‖vec t x.1‖⁻¹ • vec t x.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (vec_ne_zero t x.2))]⟩

/-- The map of a tetrahedron to the sphere is continuous. -/
theorem continuous_toSphere (t : Bool) : Continuous (toSphere t) := by
  refine Continuous.subtype_mk ?_ _
  have hv : Continuous fun x : stdSimplex ℝ (Fin 4) => vec t x.1 := by
    have h : ∀ j : Fin 4, Continuous fun x : stdSimplex ℝ (Fin 4) => x.1 j := fun j =>
      (continuous_apply j).comp continuous_subtype_val
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [(h 1).sub (h 0), (h 2).sub (h 0), (h 3).sub (h 0),
      (continuous_least.comp continuous_subtype_val).const_mul _]
  exact ((continuous_norm.comp hv).inv₀ fun x => norm_ne_zero_iff.2 (vec_ne_zero t x.2)).smul hv

/-- On a face the two tetrahedra have the same image. -/
theorem toSphere_eq_of_mem_face (t t' : Bool) (x : stdSimplex ℝ (Fin 4)) {a : Fin 4}
    (ha : x.1 a = 0) : toSphere t x = toSphere t' x := by
  have hm : least x.1 = 0 := by
    refine le_antisymm (ha ▸ least_le _ a) ?_
    obtain ⟨b, hb⟩ := exists_least_eq x.1
    exact hb ▸ x.2.1 b
  have e : vec t x.1 = vec t' x.1 := by simp [vec, hm]
  exact Subtype.ext (by simp only [toSphere, e])

/-- Two points have one image only if they are equal, in one tetrahedron or on a common face. -/
theorem eq_of_toSphere_eq {t t' : Bool} {x x' : stdSimplex ℝ (Fin 4)}
    (h : toSphere t x = toSphere t' x') : x = x' ∧ (t = t' ∨ ∃ a, x.1 a = 0) := by
  set k := ‖vec t x.1‖ / ‖vec t' x'.1‖ with hk
  have hn := norm_pos_iff.2 (vec_ne_zero t x.2)
  have hn' := norm_pos_iff.2 (vec_ne_zero t' x'.2)
  have hk0 : 0 < k := div_pos hn hn'
  have e : vec t x.1 = k • vec t' x'.1 := by
    have h' := congrArg (fun p : S3 => ‖vec t x.1‖ • (p : EuclideanSpace ℝ (Fin 4))) h
    simp only [toSphere] at h'
    rw [smul_inv_smul₀ hn.ne', smul_smul, ← div_eq_mul_inv] at h'
    exact h'
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) e
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) e
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) e
  have e3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) e
  simp [vec] at e0 e1 e2 e3
  have s := x.2.2
  have s' := x'.2.2
  rw [Fin.sum_univ_four] at s s'
  have hlin : ∀ a, x.1 a - 1 / 4 = k * (x'.1 a - 1 / 4) := fun a => by
    fin_cases a <;> simp <;> nlinarith
  obtain ⟨a, ha⟩ := exists_least_eq x.1
  obtain ⟨a', ha'⟩ := exists_least_eq x'.1
  have hm : least x.1 - 1 / 4 = k * (least x'.1 - 1 / 4) := by
    apply le_antisymm
    · calc least x.1 - 1 / 4 ≤ x.1 a' - 1 / 4 := by linarith [least_le x.1 a']
        _ = k * (least x'.1 - 1 / 4) := by rw [hlin, ha']
    · calc k * (least x'.1 - 1 / 4) ≤ k * (x'.1 a - 1 / 4) :=
            mul_le_mul_of_nonneg_left (by linarith [least_le x'.1 a]) hk0.le
        _ = least x.1 - 1 / 4 := by rw [← hlin, ha]
  have p := x.2.1 a
  have p' := x'.2.1 a'
  rw [← ha] at p
  rw [← ha'] at p'
  have key : k = 1 ∧ (t = t' ∨ least x.1 = 0) := by
    have hkm : 0 ≤ k * least x'.1 := mul_nonneg hk0.le p'
    cases t <;> cases t' <;> simp [sign] at e3 <;>
      first
        | exact ⟨by linarith, Or.inl rfl⟩
        | exact ⟨by linarith, Or.inr (by linarith)⟩
  refine ⟨Subtype.ext (funext fun b => ?_), key.2.imp_right fun h0 => ⟨a, ha ▸ h0⟩⟩
  have := hlin b
  rw [key.1] at this
  linarith

/-- The two tetrahedra cover the sphere. -/
theorem surjective_toSphere (w : S3) : ∃ t x, toSphere t x = w := by
  set v : EuclideanSpace ℝ (Fin 4) := (w : EuclideanSpace ℝ (Fin 4))
  set b0 : ℝ := -(v 0 + v 1 + v 2) / 4 with hb0
  set b : Fin 4 → ℝ := ![b0, v 0 + b0, v 1 + b0, v 2 + b0] with hb
  obtain ⟨a, ha⟩ := exists_least_eq b
  have hle := least_le b
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
  simp [hb] at h0 h1 h2 h3
  have hD : 0 < |v 3| - least b := by
    by_contra hc
    have habs := abs_nonneg (v 3)
    have z3 : v 3 = 0 := abs_eq_zero.1 (by linarith)
    have z : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := ⟨by linarith, by linarith, by linarith⟩
    have hw := w.2
    rw [mem_sphere_zero_iff_norm] at hw
    have : v = 0 := by
      ext i
      fin_cases i <;> simp [z.1, z.2.1, z.2.2, z3]
    simp [v, this] at hw
  set r : ℝ := 1 / (4 * (|v 3| - least b)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r * (|v 3| - least b) = 1 / 4 := by rw [hr]; field_simp
  let y : stdSimplex ℝ (Fin 4) := ⟨fun i => 1 / 4 + r * b i, fun i => by
    have := mul_le_mul_of_nonneg_left (hle i) hr0.le
    have := mul_nonneg hr0.le (abs_nonneg (v 3))
    nlinarith [hr1], by simp [Fin.sum_univ_four, hb, hb0]; ring⟩
  have hy : least y.1 = r * |v 3| := by
    obtain ⟨c, hc⟩ := exists_least_eq y.1
    refine le_antisymm ?_ ?_
    · calc least y.1 ≤ y.1 a := least_le _ a
        _ = r * |v 3| := by simp only [y]; rw [← ha]; linarith [hr1]
    · rw [hc]; simp only [y]; nlinarith [mul_le_mul_of_nonneg_left (hle c) hr0.le, hr1]
  refine ⟨decide (v 3 < 0), y, Subtype.ext ?_⟩
  have e : vec (decide (v 3 < 0)) y.1 = r • v := by
    ext i
    fin_cases i <;> simp [vec, y, hb]
    · ring
    · ring
    · ring
    · rw [show least (fun i => (4 : ℝ)⁻¹ + r * ![b0, v 0 + b0, v 1 + b0, v 2 + b0] i) = r * |v 3| by
        simpa [y, hb] using hy]
      by_cases hneg : v 3 < 0
      · simp [sign, hneg, abs_of_neg hneg]
      · simp [sign, hneg, abs_of_nonneg (not_lt.1 hneg)]
  have hw : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
  simp only [toSphere, e, norm_smul, hw, mul_one, Real.norm_of_nonneg hr0.le, smul_smul,
    inv_mul_cancel₀ hr0.ne', one_smul]
  rfl

/-- The doubled tetrahedron with no ideal vertex. -/
abbrev doubled := doubledTetrahedron fun _ => False

/-- The map of the glued space to the sphere. -/
def gluedToSphere : GluedSpace doubled.side doubled.perm doubled.ideal → S3 :=
  Quot.lift (fun p => toSphere p.1 ⟨p.2.1, p.2.2.1⟩) fun p q ⟨f, hp, h0, hq, he⟩ => by
    have e : (⟨q.2.1, q.2.2.1⟩ : stdSimplex ℝ (Fin 4)) = ⟨p.2.1, p.2.2.1⟩ :=
      Subtype.ext (he.trans (funext fun _ => rfl))
    rw [e]
    exact toSphere_eq_of_mem_face _ _ _ h0

/-- The glued tetrahedra map injectively to the sphere. -/
theorem injective_gluedToSphere : Function.Injective gluedToSphere := by
  rintro ⟨t, x⟩ ⟨t', x'⟩ h
  obtain ⟨hx, ht⟩ := eq_of_toSphere_eq (x := ⟨x.1, x.2.1⟩) (x' := ⟨x'.1, x'.2.1⟩) h
  have hx' := congrArg Subtype.val hx
  obtain rfl : x = x' := Subtype.ext hx'
  rcases eq_or_ne t t' with rfl | hne
  · rfl
  obtain ⟨a, ha⟩ := ht.resolve_left hne
  have hstep : Quot.mk (GlueStep doubled.side doubled.perm doubled.ideal) ⟨false, x⟩ =
      Quot.mk _ ⟨true, x⟩ := Quot.sound ⟨a, rfl, ha, rfl, funext fun _ => rfl⟩
  cases t <;> cases t'
  exacts [rfl, hstep, hstep.symm, rfl]

/-- The map of the glued space is continuous. -/
theorem continuous_gluedToSphere : Continuous gluedToSphere :=
  continuous_quot_lift _ (continuous_sigma fun t =>
    (continuous_toSphere t).comp (continuous_subtype_val.subtype_mk _))

/-- The map of the glued space is onto. -/
theorem surjective_gluedToSphere : Function.Surjective gluedToSphere := fun w => by
  obtain ⟨t, x, rfl⟩ := surjective_toSphere w
  exact ⟨Quot.mk _ ⟨t, ⟨x.1, x.2, fun _ h => h.elim⟩⟩, rfl⟩

/-- The glued space is compact. -/
theorem compactSpace_glued : CompactSpace (GluedSpace doubled.side doubled.perm doubled.ideal) := by
  have h : CompactSpace (truncatedTetrahedron fun _ => False) := by
    rw [← isCompact_iff_compactSpace]
    convert isCompact_stdSimplex ℝ (Fin 4) using 1
    exact Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, fun _ h => h.elim⟩⟩
  have hs : CompactSpace (Σ t : doubled.Tet, truncatedTetrahedron (doubled.ideal t)) :=
    haveI : ∀ t : Bool, CompactSpace (truncatedTetrahedron (doubled.ideal t)) := fun _ => h
    inferInstanceAs (CompactSpace (Σ t : Bool, truncatedTetrahedron (doubled.ideal t)))
  exact Quot.compactSpace

/-- The two tetrahedra glue to the sphere. -/
def sphereHomeomorph : GluedSpace doubled.side doubled.perm doubled.ideal ≃ₜ S3 :=
  haveI := compactSpace_glued
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective gluedToSphere ⟨injective_gluedToSphere, surjective_gluedToSphere⟩)
    continuous_gluedToSphere

/-- The triangulation of the sphere by two tetrahedra. -/
def tri : GluedTetrahedra S3 where
  Tet := Bool
  Face := Fin 4
  side := Equiv.prodComm (Fin 4) Bool
  perm _ := 1
  perm_apex _ := rfl
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo := sphereHomeomorph

/-- No vertex of the triangulation is ideal. -/
theorem not_ideal : ∀ t a, ¬ tri.ideal t a := fun _ _ => id

/-- The points of the triangulation are those of the two maps. -/
theorem point_tri (t : Bool) (x : stdSimplex ℝ (Fin 4)) :
    point tri not_ideal t x = toSphere t x := rfl

/-- Corners are one point when they have the same label. -/
theorem corner_eq_iff {t t' : Bool} {a a' : Fin 4} :
    corner tri not_ideal t a = corner tri not_ideal t' a' ↔ a = a' := by
  constructor
  · intro h
    have := congrArg Subtype.val (eq_of_toSphere_eq h).1
    by_contra hne
    simpa [hne] using congrFun this a
  · rintro rfl
    obtain ⟨b, hb⟩ : ∃ b : Fin 4, b ≠ a := exists_ne a
    exact toSphere_eq_of_mem_face t t' _ (a := b) (by simp [hb])

/-- Edges of the two tetrahedra are one edge when they have the same labels. -/
theorem edge_eq_iff {t t' : Bool} {s s' : TetEdge} : tri.edge t s = tri.edge t' s' ↔ s = s' := by
  constructor
  · intro h
    refine QuotInvariant.apply_eq_of_mk_eq (f := fun x : Bool × TetEdge => x.2) ?_ h
    rintro x y ⟨f, -, -, -, hy⟩
    exact Subtype.ext (by simpa [tri] using hy.symm)
  · rintro rfl
    obtain ⟨a, ha⟩ : ∃ a : Fin 4, a ∉ s.1 := by
      revert s; decide
    have hstep : tri.edge false s = tri.edge true s :=
      Quot.sound ⟨a, rfl, ha, rfl, by simp [tri]⟩
    cases t <;> cases t'
    exacts [rfl, hstep, hstep.symm, rfl]

/-- The charge: `1` on the edges `02` and `13`, `0` on the others. -/
def charge (_t : Bool) (s : TetEdge) : ℤ :=
  if s.1 = {0, 2} ∨ s.1 = {1, 3} then 1 else 0

/-- The edges `01, 12, 23, 30` of the link. -/
def square : Set tri.Edge :=
  {e | ∃ s : TetEdge, charge false s = 0 ∧ e = tri.edge false s}

/-- The edges of the square are those of charge zero. -/
theorem edge_mem_square_iff (t : Bool) (s : TetEdge) :
    tri.edge t s ∈ square ↔ charge false s = 0 :=
  ⟨fun ⟨_, h, he⟩ => edge_eq_iff.1 he ▸ h, fun h => ⟨s, h, edge_eq_iff.2 rfl⟩⟩

/-- The link: the union of the four edges of the square. -/
def link : Set S3 :=
  {p | ∃ (t : Bool) (a b : Fin 4) (hab : ({a, b} : Finset (Fin 4)).card = 2),
    tri.edge t ⟨{a, b}, hab⟩ ∈ square ∧ p ∈ Set.range (edgePath tri not_ideal t a b)}

/-- Every vertex is on the link. -/
theorem corner_mem_link (t : Bool) (a : Fin 4) : corner tri not_ideal t a ∈ link := by
  have h : ∀ a : Fin 4, ({a, a + 1} : Finset (Fin 4)).card = 2 := by decide
  refine ⟨t, a, a + 1, h a, ?_, 0, (edgePath tri not_ideal t a (a + 1)).source⟩
  rw [edge_mem_square_iff]
  have key : ∀ (a : Fin 4) (hab : ({a, a + 1} : Finset (Fin 4)).card = 2),
      charge false ⟨{a, a + 1}, hab⟩ = 0 := by decide
  exact key a _

/-- The identity is a branching. -/
theorem isBranching : IsBranching tri fun _ => 1 := fun _ _ _ _ _ => Iff.rfl

/-- The parity of a charge on an edge from the two vertices off it. -/
theorem parity_charge (e l : Fin 4) (s : TetEdge) (hne : e ≠ l) (he : e ∉ s.1) (hl : l ∉ s.1)
    (t : Bool) : (charge t s : ZMod 2) = 1 + (e.1 : ZMod 2) + (l.1 : ZMod 2) := by
  revert e l s t; decide

/-- The charge is an integral charge for the square. -/
theorem isIntegralCharge : IsIntegralCharge tri square charge := by
  classical
  refine ⟨by decide, ?_, fun e => ?_, ?_⟩
  · intro t a
    revert t a; decide
  · obtain ⟨⟨t₀, s₀⟩, rfl⟩ := Quot.exists_rep e
    rw [show (∑ x ∈ Finset.univ.filter (fun x : tri.Tet × TetEdge => tri.edge x.1 x.2 =
      Quot.mk tri.EdgeStep (t₀, s₀)), charge x.1 x.2) = ∑ x ∈ Finset.univ.filter
      (fun x : Bool × TetEdge => tri.edge x.1 x.2 = tri.edge t₀ s₀), charge x.1 x.2 from rfl]
    have hf : Finset.univ.filter (fun x : Bool × TetEdge => tri.edge x.1 x.2 = tri.edge t₀ s₀) =
        {(false, s₀), (true, s₀)} := by
      ext ⟨t, s⟩
      refine Finset.mem_filter.trans ⟨fun h => ?_, fun h => ⟨Finset.mem_univ _, ?_⟩⟩
      · obtain rfl : s = s₀ := (edge_eq_iff (t := t) (t' := t₀)).1 h.2
        cases t <;> simp
      · refine (edge_eq_iff (t := t) (t' := t₀)).2 ?_
        simp at h
        rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
    rw [show (Quot.mk tri.EdgeStep (t₀, s₀) : tri.Edge) = tri.edge t₀ s₀ from rfl, hf]
    rw [Finset.sum_pair (by simp)]
    have hiff := edge_mem_square_iff t₀ s₀
    have key : ∀ s : TetEdge, charge false s + charge true s =
        if charge false s = 0 then 0 else 2 := by decide
    refine (key s₀).trans ?_
    split_ifs with h1 h2 h2
    exacts [rfl, absurd (hiff.2 h1) h2, absurd (hiff.1 h2) h1, rfl]
  · intro m _ tet enter leave s hloop hs
    have hstep : ∀ i, tet (i + 1) = !(tet i) ∧ enter (i + 1) = leave i := fun i => by
      obtain ⟨-, f, b, h1, h2⟩ := hloop i
      have e1 : b = tet i ∧ f = leave i := Prod.ext_iff.1 h1
      have e2 : (!b) = tet (i + 1) ∧ f = enter (i + 1) := Prod.ext_iff.1 h2
      exact ⟨by rw [← e2.1, ← e1.1], e2.2.symm.trans e1.2⟩
    have hshift : ∀ g : Fin m → ZMod 2, ∑ i, g (i + 1) = ∑ i, g i := fun g =>
      Equiv.sum_comp (Equiv.addRight (1 : Fin m)) g
    have hm : (m : ZMod 2) = 0 := by
      let β : Fin m → Bool := tet
      have h := hshift fun i => if β i then 1 else 0
      have e : ∀ i, (if β (i + 1) then 1 else 0 : ZMod 2) = (if β i then 1 else 0) + 1 := by
        intro i; rw [show β (i + 1) = !(β i) from (hstep i).1]; cases β i <;> decide
      simp only [e, Finset.sum_add_distrib] at h
      simpa using h
    have hsum : ((∑ i, charge (tet i) (s i) : ℤ) : ZMod 2) = 0 := by
      push_cast
      rw [Finset.sum_congr rfl fun i _ =>
        parity_charge _ _ _ (hloop i).1 (hs i).1 (hs i).2 (tet i)]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have := hshift fun i => ((enter i).1 : ZMod 2)
      simp only [(hstep _).2] at this
      rw [this, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      simpa using hm
    exact even_iff_two_dvd.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hsum)

/-- The translation by the label `a` of a vertex, as an element of `SL(2, ℂ)`. -/
def shift (a : Fin 4) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, ((a : ℕ) : ℂ); 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The cocycle: the coboundary of the translations. -/
def cocycle (_t : Bool) (a b : Fin 4) : PSL2 :=
  (QuotientGroup.mk (shift a) : PSL2)⁻¹ * QuotientGroup.mk (shift b)

/-- The coboundary of the translations is a cocycle. -/
theorem isCocycle : IsCocycle tri cocycle :=
  ⟨fun _ _ _ _ => by simp [cocycle, mul_assoc], fun _ _ _ _ _ => rfl⟩

open Classical in
/-- The label of a vertex of the sphere. -/
def label (p : S3) : Fin 4 :=
  if h : ∃ a, p = corner tri not_ideal false a then h.choose else 0

/-- The label of a vertex is its number. -/
theorem label_corner (t : Bool) (a : Fin 4) : label (corner tri not_ideal t a) = a := by
  have h : ∃ b, corner tri not_ideal t a = corner tri not_ideal false b :=
    ⟨a, corner_eq_iff.2 rfl⟩
  rw [label, dif_pos h]
  exact (corner_eq_iff.1 h.choose_spec).symm

/-- The cocycle represents the trivial character. -/
theorem represents {x₀ : S3} : Represents tri not_ideal cocycle
    (1 : FundamentalGroup S3 x₀ →* PSL2) :=
  ⟨fun p _ => QuotientGroup.mk (shift (label p)), fun t a b _ => by
    change (QuotientGroup.mk (shift (label (corner tri not_ideal t b))) : PSL2) =
      QuotientGroup.mk (shift (label (corner tri not_ideal t a))) * cocycle t a b
    rw [label_corner t a, label_corner t b]
    exact (mul_inv_cancel_left _ _).symm, fun _ _ _ => by simp⟩

/-- The lift chosen by `moveVec` differs from any lift by a scalar that is not `0`. -/
theorem exists_moveVec_mk (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (q : Fin 2 → ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ moveVec (QuotientGroup.mk M) q = c • (M : Matrix _ _ ℂ).mulVec q := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center _) M
  obtain ⟨r, hr, hr'⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 h.2
  refine ⟨r, fun h0 => by simp [h0] at hr, ?_⟩
  simp only [moveVec, hh, Matrix.SpecialLinearGroup.coe_mul, ← hr',
    Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, mul_smul_comm, mul_one,
    Matrix.smul_mulVec]

/-- The lift of a value of the cocycle carries `(0, 1)` to a multiple of `(b - a, 1)`. -/
theorem exists_moveVec_cocycle (t : Bool) (a b : Fin 4) :
    ∃ c : ℂ, c ≠ 0 ∧ moveVec (cocycle t a b) ![0, 1] =
      c • ![((b : ℕ) : ℂ) - ((a : ℕ) : ℂ), 1] := by
  obtain ⟨c, hc, e⟩ := exists_moveVec_mk ((shift a)⁻¹ * shift b) ![0, 1]
  refine ⟨c, hc, e.trans ?_⟩
  congr 1
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  ext i
  fin_cases i <;> simp [shift, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, sub_eq_add_neg]

/-- The triangulation of the sphere with any order of the four vertices as branching, with the
square as link and trivial character, as a charged D-triangulation. -/
def branched (x₀ : S3) (π : Equiv.Perm (Fin 4)) :
    DTriangulation S3 link (1 : FundamentalGroup S3 x₀ →* PSL2) where
  tri := tri
  not_ideal := not_ideal
  corner_ne _ _ _ h e := h (corner_eq_iff.1 e)
  H := square
  link_eq := rfl
  corner_mem := corner_mem_link
  rank _ := π
  isBranching _ _ _ _ _ := Iff.rfl
  z := cocycle
  isCocycle := isCocycle
  represents := represents
  ne_infty t j := by
    obtain ⟨c, hc, e⟩ := exists_moveVec_cocycle t (π.symm 0) (π.symm j)
    rw [e]
    simpa using hc
  full t j k hjk := by
    obtain ⟨c, hc, e⟩ := exists_moveVec_cocycle t (π.symm 0) (π.symm j)
    obtain ⟨d, hd, e'⟩ := exists_moveVec_cocycle t (π.symm 0) (π.symm k)
    rw [e, e', show det2 _ _ = c * d * (((π.symm j : ℕ) : ℂ) - ((π.symm k : ℕ) : ℂ)) by
      simp [det2]; ring]
    exact mul_ne_zero (mul_ne_zero hc hd) (sub_ne_zero.2 fun h =>
      hjk (π.symm.injective (Fin.ext (by exact_mod_cast h))))
  charge := charge
  isIntegralCharge := isIntegralCharge

/-- The charged D-triangulation of the sphere with the identity as branching. -/
abbrev dTriangulation (x₀ : S3) :
    DTriangulation S3 link (1 : FundamentalGroup S3 x₀ →* PSL2) :=
  branched x₀ 1

end SpineCalculus.DoubledSphere
