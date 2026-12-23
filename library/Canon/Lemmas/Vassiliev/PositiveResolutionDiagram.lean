/-
A positive resolution of a singular knot whose knots have plane diagrams with one shadow.
-/
import Canon.Vassiliev.Symbol
import Canon.Lemmas.Vassiliev.ResolutionDiagram
import Canon.Lemmas.Vassiliev.PositivePushoff
import Canon.Lemmas.Vassiliev.SingularOfCrossings

/-!
# A positive resolution of a singular knot with one shadow

Every singular knot in `ℝ³` has a positive complete resolution whose `2 ^ k` knots have plane
diagrams with the same curve: at the `j`-th double point the branch that passes over when `ε j`
is true is the one for which the crossing is then positive.

The knots are the vertical push-offs of `Vassiliev.exists_isPositiveResolution_pushoff`, with
bump functions supported in windows so short that they vanish at all the other crossings of the
projection (`Vassiliev.exists_window_off_crossings`).

## Main results

* `Vassiliev.exists_planeDiagram_of_pushoff`: the plane diagrams of the vertical push-offs of a
  singular closed curve for which the vertical direction is regular.
* `Vassiliev.exists_positiveResolution_planeDiagram`: a positive resolution with one shadow.
-/

open scoped Manifold ContDiff

namespace Vassiliev

open Knot Diagram

variable {k : ℕ}

/-! ### The vertical projection -/

/-- The vertical projections of two vectors that are linearly independent of each other and of
the vertical unit vector are linearly independent. -/
theorem linearIndependent_vertProj {v w : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![v, w, EuclideanSpace.single 2 1]) :
    LinearIndependent ℝ ![vertProj v, vertProj w] :=
  linearIndependent_vertProj_isometry (A := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
    (e := EuclideanSpace.single 2 1) rfl h

/-- The vertical projection of a vector that is not vertical is not zero. -/
theorem vertProj_ne_zero {v : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![v, EuclideanSpace.single 2 1]) : vertProj v ≠ 0 :=
  vertProj_isometry_ne_zero (A := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
    (e := EuclideanSpace.single 2 1) rfl h

/-- The determinant of the vertical projections of two vectors is their triple product with the
vertical unit vector. -/
theorem planeDet_vertProj (v w : EuclideanSpace ℝ (Fin 3)) :
    planeDet (vertProj v) (vertProj w) = tripleProduct v w (EuclideanSpace.single 2 1) := by
  rw [tripleProduct_single_two]
  simp [planeDet, vertProj]

/-! ### The plane diagrams of the vertical push-offs -/

/-- **The plane diagrams of the vertical push-offs of a singular curve.** Let the vertical
direction be regular for the singular closed curve `κ` with double points at the parameters
`a j`, `b j`, let `up j` say whether the velocities at `a j` and `b j` and the vertical unit
vector form a positive basis, and let `ζ l` be bump functions, equal to `1` at `a l`, that vanish
at the other parameters of double points and of crossings of the vertical projection.  Then the
knots `L ε` with the curves `κ + (∑ l, ± ζ l) • e₃`, the sign being `+` exactly when
`ε l = up l`, are the knots of plane diagrams `D ε` with the same curve, in which the branch
through `p j` (the one of `a j`, `b j` singled out by `up j`) passes over at the `j`-th double
point exactly when `ε j` is true, the tangent vector at the other parameter `q j` points to the
left of the tangent vector at `p j`, and the overcrossings at the other crossings do not depend
on `ε`. -/
theorem exists_planeDiagram_of_pushoff {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    (hκ : IsSingCurve κ a b) (hab : IsChordParams a b)
    (he : IsRegularDir κ a b (EuclideanSpace.single 2 1)) {up : Fin k → Bool}
    (hup : ∀ j, up j = true ↔
      0 < tripleProduct (deriv κ (a j)) (deriv κ (b j)) (EuclideanSpace.single 2 1))
    {ζ : Fin k → ℝ → ℝ} (z1 : ∀ l, ContDiff ℝ ∞ (ζ l)) (z3 : ∀ l, ζ l (a l) = 1)
    (z4 : ∀ l j, j ≠ l → ζ l (a j) = 0) (z5 : ∀ l j, ζ l (b j) = 0)
    (z6 : ∀ (l : Fin k) (s t r : ℝ), r ≠ 0 →
      κ s - κ t = r • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) →
      ζ l s = 0 ∧ ζ l t = 0)
    (L : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hL : ∀ ε t, L ε 0 t = κ t + (∑ l, (if ε l = up l then (1 : ℝ) else -1) * ζ l t) •
      EuclideanSpace.single 2 (1 : ℝ)) :
    ∃ (D : (Fin k → Bool) → PlaneDiagram 1) (p q : Fin k → ℝ),
      (∀ ε, (D ε).IsProjectionOf (L ε)) ∧
      (∀ ε i t, D ε i t = D (fun _ => false) i t) ∧
      (∀ j, D (fun _ => false) 0 (p j) = D (fun _ => false) 0 (q j) ∧
        ¬ Diagram.SameParam (0 : Fin 1) 0 (p j) (q j)) ∧
      (∀ j j', D (fun _ => false) 0 (p j) = D (fun _ => false) 0 (p j') → j = j') ∧
      (∀ ε j, (D ε).IsOver 0 (p j) ↔ ε j = true) ∧
      (∀ ε s, (∀ j, D (fun _ => false) 0 s ≠ D (fun _ => false) 0 (p j)) →
        ((D ε).IsOver 0 s ↔ (D fun _ => false).IsOver 0 s)) ∧
      (∀ j, 0 < planeDet (deriv (D (fun _ => false) 0) (p j))
        (deriv (D (fun _ => false) 0) (q j))) ∧
      ∀ j, p j = (if up j = true then a j else b j) ∧ q j = (if up j = true then b j else a j) := by
  classical
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1 with he_def
  set sg : (Fin k → Bool) → Fin k → ℝ := fun ε l => if ε l = up l then 1 else -1 with hsg
  have hLapp : ∀ ε i t, L ε i t = κ t + (∑ l, sg ε l * ζ l t) • e := fun ε i t => by
    rw [Subsingleton.elim i 0]
    exact hL ε t
  have hsum : ∀ u : Fin k → ℝ, ContDiff ℝ ∞ fun t : ℝ => ∑ l, u l * ζ l t := fun u =>
    ContDiff.sum fun l _ => contDiff_const.mul (z1 l)
  have hvp : ∀ (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ), vertProj (x + r • e) = vertProj x :=
    fun x r => (vertProj_eq_iff_sub_eq_smul _ _).2 ⟨r, add_sub_cancel_left _ _⟩
  have hproj : ∀ ε i t, vertProj (L ε i t) = vertProj (κ t) := fun ε i t => by
    rw [hLapp, hvp]
  have hheight : ∀ ε i t, L ε i t 2 = κ t 2 + ∑ l, sg ε l * ζ l t := by
    intro ε i t
    rw [hLapp]
    simp [he_def]
  have hderiv : ∀ ε i t, deriv (L ε i) t =
      deriv κ t + deriv (fun t => ∑ l, sg ε l * ζ l t) t • e := by
    intro ε i t
    have h3 : L ε i = fun t => κ t + (∑ l, sg ε l * ζ l t) • e := funext fun t => hLapp ε i t
    rw [h3]
    exact deriv_add_height hκ.1 (hsum _) e t
  have hsp : ∀ (i j : Fin 1) (s t : ℝ), Diagram.SameParam i j s t ↔ SamePt s t :=
    fun i j s t => ⟨fun h => h.2, fun h => ⟨Subsingleton.elim _ _, h⟩⟩
  have hπ : ∀ s t, vertProj (κ s) = vertProj (κ t) ↔ ∃ r : ℝ, κ s - κ t = r • e :=
    fun s t => vertProj_eq_iff_sub_eq_smul _ _
  -- the knots are in general position with respect to the vertical direction
  have himm : ∀ ε i t, vertProj (deriv (L ε i) t) ≠ 0 := by
    intro ε i t
    rw [hderiv, hvp]
    exact vertProj_ne_zero (he.1 t)
  have htrans : ∀ ε i j s t, vertProj (L ε i s) = vertProj (L ε j t) →
      ¬ Diagram.SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (L ε i) s), vertProj (deriv (L ε j) t)] := by
    intro ε i j s t h hne
    rw [hproj, hproj] at h
    obtain ⟨r, hr⟩ := (hπ s t).1 h
    rw [hderiv, hderiv, hvp, hvp]
    exact linearIndependent_vertProj
      (he.linearIndependent_of_sub_eq hκ hr fun h' => hne ((hsp i j s t).2 h'))
  have htriple : ∀ ε i j l s t u, vertProj (L ε i s) = vertProj (L ε j t) →
      vertProj (L ε j t) = vertProj (L ε l u) →
      Diagram.SameParam i j s t ∨ Diagram.SameParam j l t u ∨ Diagram.SameParam i l s u := by
    intro ε i j l s t u h h'
    rw [hproj, hproj] at h h'
    obtain ⟨r, hr⟩ := (hπ s t).1 h
    obtain ⟨r', hr'⟩ := (hπ t u).1 h'
    simp only [hsp]
    exact he.samePt_of_sub_eq hκ hab hr hr'
  -- their plane diagrams
  obtain ⟨D, hDapp, hDproj, hDover⟩ : ∃ D : (Fin k → Bool) → PlaneDiagram 1,
      (∀ ε i t, D ε i t = vertProj (κ t)) ∧ (∀ ε, (D ε).IsProjectionOf (L ε)) ∧
      ∀ ε i s, (D ε).IsOver i s ↔ ∃ j t, vertProj (L ε i s) = vertProj (L ε j t) ∧
        ¬ Diagram.SameParam i j s t ∧ L ε j t 2 < L ε i s 2 :=
    ⟨fun ε => PlaneDiagram.ofLink (L ε) (himm ε) (htrans ε) (htriple ε),
      fun ε i t => hproj ε i t, fun ε => PlaneDiagram.isProjectionOf_ofLink _ _ _ _,
      fun ε i s => Iff.rfl⟩
  -- the two branches at the double points
  have hnab : ∀ j, ¬ Diagram.SameParam (0 : Fin 1) 0 (a j) (b j) :=
    fun j h => hab.2.2 j j ((hsp _ _ _ _).1 h)
  have hoverA : ∀ ε j, (D ε).IsOver 0 (a j) ↔ ε j = up j := by
    intro ε j
    have h1 := (hDproj ε).2 0 0 (a j) (b j) (by rw [hDapp, hDapp, hκ.apply_eq j]) (hnab j)
    rw [h1, hheight, hheight, sum_mul_bump_eq z3 z4,
      Finset.sum_eq_zero (fun l _ => by rw [z5, mul_zero]), hκ.apply_eq j]
    by_cases h : ε j = up j <;> simp [hsg, h]
  have hdD : ∀ t, deriv (D (fun _ => false) 0) t = vertProj (deriv κ t) := by
    intro t
    have h3 : (D (fun _ => false) 0 : ℝ → EuclideanSpace ℝ (Fin 2)) = fun s => vertProj (κ s) :=
      funext fun s => hDapp _ 0 s
    rw [h3]
    exact deriv_vertProj_comp (hκ.1.differentiable (by simp) t)
  have hp : ∀ j, κ (if up j = true then a j else b j) = κ (a j) := by
    intro j
    by_cases hu : up j = true
    · rw [if_pos hu]
    · rw [if_neg hu, hκ.apply_eq j]
  refine ⟨D, fun j => if up j = true then a j else b j, fun j => if up j = true then b j else a j,
    hDproj, fun ε i t => by rw [hDapp, hDapp], fun j => ?_, fun j j' h => ?_, fun ε j => ?_,
    fun ε s hs => ?_, fun j => ?_, fun j => ⟨rfl, rfl⟩⟩
  · by_cases hu : up j = true
    · simp only [if_pos hu]
      exact ⟨by rw [hDapp, hDapp, hκ.apply_eq j], hnab j⟩
    · simp only [if_neg hu]
      exact ⟨by rw [hDapp, hDapp, hκ.apply_eq j], fun h => hnab j h.symm⟩
  · simp only [hDapp, hp] at h
    obtain ⟨r, hr⟩ := (hπ _ _).1 h
    by_cases hr0 : r = 0
    · subst hr0
      rw [zero_smul, sub_eq_zero] at hr
      rcases (hκ.2.2.1 _ _).1 hr with h1 | ⟨l, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact hab.1 j j' h1
      · exact absurd h2 (hab.2.2 j' l)
      · exact absurd h1 (hab.2.2 j l)
    · exact absurd rfl (he.ne_of_apply_eq hr0 hr j').2
  · by_cases hu : up j = true
    · simp only [if_pos hu]
      rw [hoverA, hu]
    · simp only [if_neg hu]
      have hxor := (D ε).isOver_xor (i := 0) (j := 0) (s := b j) (t := a j)
        (by rw [hDapp, hDapp, hκ.apply_eq j]) (fun h => hnab j h.symm)
      rw [hxor, hoverA]
      rw [Bool.not_eq_true] at hu
      rw [hu]
      cases ε j <;> simp
  · have hzero : ∀ t, vertProj (κ s) = vertProj (κ t) → ¬ SamePt s t →
        ∀ u : Fin k → ℝ, ∑ l, u l * ζ l s = 0 ∧ ∑ l, u l * ζ l t = 0 := by
      intro t h hne u
      obtain ⟨r, hr⟩ := (hπ s t).1 h
      have hr0 : r ≠ 0 := by
        rintro rfl
        rw [zero_smul, sub_eq_zero] at hr
        obtain ⟨j, hj⟩ := hκ.exists_apply_eq_of_eq hr hne
        exact hs j (by simp only [hDapp, hp, hj])
      exact ⟨Finset.sum_eq_zero fun l _ => by rw [(z6 l s t r hr0 hr).1, mul_zero],
        Finset.sum_eq_zero fun l _ => by rw [(z6 l s t r hr0 hr).2, mul_zero]⟩
    rw [hDover, hDover]
    constructor
    · rintro ⟨j, t, h1, h2, h3⟩
      rw [hproj, hproj] at h1
      have hz := hzero t h1 fun h => h2 ((hsp _ _ _ _).2 h)
      refine ⟨j, t, by rw [hproj, hproj]; exact h1, h2, ?_⟩
      rw [hheight, hheight, (hz (sg ε)).1, (hz (sg ε)).2] at h3
      rw [hheight, hheight, (hz (sg fun _ => false)).1, (hz (sg fun _ => false)).2]
      exact h3
    · rintro ⟨j, t, h1, h2, h3⟩
      rw [hproj, hproj] at h1
      have hz := hzero t h1 fun h => h2 ((hsp _ _ _ _).2 h)
      refine ⟨j, t, by rw [hproj, hproj]; exact h1, h2, ?_⟩
      rw [hheight, hheight, (hz (sg fun _ => false)).1, (hz (sg fun _ => false)).2] at h3
      rw [hheight, hheight, (hz (sg ε)).1, (hz (sg ε)).2]
      exact h3
  · have htp0 : tripleProduct (deriv κ (a j)) (deriv κ (b j)) e ≠ 0 :=
      tripleProduct_ne_zero_of_linearIndependent (he.2.1 j)
    rw [hdD, hdD, planeDet_vertProj]
    by_cases hu : up j = true
    · simp only [if_pos hu]
      exact (hup j).1 hu
    · simp only [if_neg hu]
      have h1 : ¬ 0 < tripleProduct (deriv κ (a j)) (deriv κ (b j)) e :=
        fun h => hu ((hup j).2 h)
      have h2 : tripleProduct (deriv κ (b j)) (deriv κ (a j)) e =
          -tripleProduct (deriv κ (a j)) (deriv κ (b j)) e := by
        rw [he_def, tripleProduct_single_two, tripleProduct_single_two]
        ring
      rw [h2]
      have h3 := lt_of_le_of_ne (not_lt.1 h1) htp0
      linarith

/-! ### The positive resolution -/

/-- **A positive resolution with one shadow.** Every singular knot `K` in `ℝ³` with `k` double
points has a positive complete resolution `T` whose knots have plane diagrams `D ε` with the same
curve.  The two parameters of the `j`-th double point of `K` are, in one of the two orders, the
parameters `p j`, `q j` of a crossing of this curve, a different one for each `j`; the tangent
vector at `q j` points to the left of the tangent vector at `p j`; the branch through `p j`
passes over in `D ε` exactly when `ε j` is true, so that the crossing is then positive; and the
overcrossings at the other crossings are the same in all `D ε`. -/
theorem exists_positiveResolution_planeDiagram
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    ∃ (T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (D : (Fin k → Bool) → PlaneDiagram 1) (p q : Fin k → ℝ),
      K.IsPositiveResolution T ∧ (∀ ε, (D ε).IsDiagramOf (T ε)) ∧
      (∀ ε i t, D ε i t = D (fun _ => false) i t) ∧
      (∀ j, D (fun _ => false) 0 (p j) = D (fun _ => false) 0 (q j) ∧
        ¬ Diagram.SameParam (0 : Fin 1) 0 (p j) (q j)) ∧
      (∀ j j', D (fun _ => false) 0 (p j) = D (fun _ => false) 0 (p j') → j = j') ∧
      (∀ ε j, (D ε).IsOver 0 (p j) ↔ ε j = true) ∧
      (∀ ε s, (∀ j, D (fun _ => false) 0 s ≠ D (fun _ => false) 0 (p j)) →
        ((D ε).IsOver 0 s ↔ (D fun _ => false).IsOver 0 s)) ∧
      (∀ j, 0 < planeDet (deriv (D (fun _ => false) 0) (p j))
        (deriv (D (fun _ => false) 0) (q j))) ∧
      ∀ j, ∃ b, p j = (K.branch j b).2 ∧ q j = (K.branch j (!b)).2 := by
  obtain ⟨A, up, hκ, he, hup, hpush⟩ := exists_isPositiveResolution_pushoff K
  have hab := isChordParams_branch K
  obtain ⟨δ₀, hδ₀, hwin⟩ := exists_window_off_crossings hκ hab he
  obtain ⟨T, ζ, hT, z1, -, z3, -, zsupp, hL⟩ := hpush δ₀ hδ₀
  obtain ⟨z4, z5, z6⟩ := hwin ζ zsupp
  choose L hLiso hLapp using hL
  obtain ⟨D, p, q, hD, hfun, hpq, hinj, hover, hrest, hdet, hbr⟩ :=
    exists_planeDiagram_of_pushoff hκ hab he hup z1 z3 z4 z5 z6 L hLapp
  refine ⟨T, D, p, q, hT, fun ε => ⟨L ε, hLiso ε, hD ε⟩, hfun, hpq, hinj, hover, hrest, hdet,
    fun j => ⟨up j, ?_⟩⟩
  rw [(hbr j).1, (hbr j).2]
  cases up j <;> simp

end Vassiliev
