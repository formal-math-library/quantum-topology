/-
Tests for foams in space.
-/
import Canon.LinkPoly.FoamEvaluation.Embedded
import Canon.LinkPoly.FoamEvaluation.Foam.Sanity
import Canon.LinkPoly.FoamEvaluation.Witnesses.Foams
import Canon.Lemmas.LinkPoly.FoamEvaluation.ThetaPlacement
import Mathlib.Tactic.NormNum

/-!
# Tests for foams in space

* Around the first axis the second axis, the third axis and the opposite of the second follow each
  other by the right-hand rule, and not in the reverse order.
* A single triangle lies in space with its corners in general position, and not with them on a
  line.
* Two triangles without a common corner lie in space one over the other, and not crossing.
* The boundary of a tetrahedron lies in space, and does not with its corners in a plane or with
  two of them at one place.
* The theta foam, its predecessor map written out, lies in space with the discs met thick, lower,
  upper by the left hand; reflected in the plane of the thick disc it does not.
-/

namespace GlFoam.EmbeddedTest

open Triangulation Witness FiniteCheck

/-- A point of space. -/
abbrev point (x y z : ℝ) : (ℝ × ℝ) × ℝ := ((x, y), z)

/-- The right-hand rule around the first axis. -/
theorem rightHandOrder_values :
    RightHandOrder (point 1 0 0) (point 0 1 0) (point 0 0 1) (point 0 (-1) 0) ∧
      RightHandOrder (point 1 0 0) (point 0 (-1) 0) (point 0 1 0) (point 0 0 1) ∧
      RightHandOrder (point 1 0 0) (point 0 0 1) (point 0 (-1) 0) (point 0 1 0) ∧
        ¬ RightHandOrder (point 1 0 0) (point 0 0 1) (point 0 1 0) (point 0 (-1) 0) := by
  norm_num [RightHandOrder, det3, point]

/-- A single triangle, a disc with its boundary, lies in space with its corners in general position,
and not with three different corners on a line. -/
theorem exists_triangle_isEmbedded :
    ∃ F : Foam (Fin 3), F.numTriangles = 1 ∧
      F.IsEmbedded ![((0, 0), 0), ((1, 0), 0), ((0, 1), 0)] ∧
        ¬ F.IsEmbedded ![((0, 0), 0), ((1, 0), 0), ((2, 0), 0)] := by
  refine ⟨FoamTest.disc, rfl, ⟨fun i _ j _ e => ?_, fun t => ?_, fun t t' => ?_, fun s hs => ?_⟩,
    fun h => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at e ⊢
  · rw [affineIndependent_iff_of_fintype]
    intro w hw hs i
    rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_three] at hs
    rw [Fin.sum_univ_three] at hw
    fin_cases i <;> simp [FoamTest.disc, FoamTest.discVertex, Prod.ext_iff] at hs ⊢ <;> linarith
  · obtain rfl : t = t' := Subsingleton.elim (α := Fin 1) t t'
    rw [Set.inter_self, Set.inter_self, Set.range_comp]
  · exact absurd hs.1 ((by decide : ∀ s, ¬ IsBinding FoamTest.discVertex s) s)
  · have h1 := (affineIndependent_iff_of_fintype ℝ _).1 (h.2.1 (0 : Fin 1)) ![1, -2, 1] (by
      simp [Fin.sum_univ_three]; norm_num) (by
      rw [Finset.weightedVSub_eq_linear_combination _ (by simp [Fin.sum_univ_three]; norm_num),
        Fin.sum_univ_three]
      simp [FoamTest.disc, FoamTest.discVertex, Prod.ext_iff]) 0
    simp at h1

/-- The corners of two triangles without a common corner. -/
def twoVertex : Fin 2 → Fin 3 → Fin 6 := ![![0, 1, 2], ![3, 4, 5]]

/-- Two discs of thickness `1` that do not meet. -/
def twoDiscs : Foam (Fin 6) where
  numTriangles := 2
  vertex := twoVertex
  prev := id
  vertex_injective := by decide
  triangle_injective := by decide
  sides_le := by decide +kernel
  regular_opposite := by decide +kernel
  prev_of_not_binding _ _ := rfl
  prev_of_binding s h := absurd h (by revert s; decide +kernel)
  exists_thick s h := absurd h (by revert s; decide +kernel)
  thickness _ := 1
  thickness_pos _ := Nat.one_pos
  flow s h := absurd h.1 (by revert s; decide +kernel)
  link v _ := Or.inr <| by
    have key : ∀ v, ∃ a, reach (linkGraph twoVertex v).Adj 2 a = Finset.univ ∧
        (Finset.univ.filter fun p : neighbours twoVertex v × neighbours twoVertex v =>
          (linkGraph twoVertex v).Adj p.1 p.2).card + 2 =
            2 * Fintype.card (neighbours twoVertex v) ∧
        2 ≤ Fintype.card (neighbours twoVertex v) ∧
        (∀ w, (Finset.univ.filter fun x => (linkGraph twoVertex v).Adj w x).card ≤ 3) ∧
        (branchFinset (linkGraph twoVertex v)).card ≤ 1 := by decide +kernel
    obtain ⟨a, h1, h2, h3, h4, h5⟩ := key v
    exact isBoundaryLink_of_check _ 2 a h1 h2 h3 h4 h5
  compatible v _ :=
    isCompatibleAt_of_certificate twoVertex id
      (fun d => dartOfIndex (([3, 4, 5, 0, 1, 2, 9, 10, 11, 6, 7, 8] : List ℕ).getD (dartIndex d) 0))
      (fun d => ([0, 1, 2, 0, 1, 2, 6, 7, 8, 6, 7, 8] : List ℕ).getD (dartIndex d) 0) 3
      (by decide +kernel) (by decide +kernel) (by decide +kernel) v
      (by revert v; decide +kernel)

/-- Two triangles without a common corner lie in space one over the other, but not when one of them
crosses the other. -/
theorem exists_twoTriangles_isEmbedded :
    ∃ (F : Foam (Fin 6)) (h : F.numTriangles = 2),
      (∀ t, F.vertex t = (![![0, 1, 2], ![3, 4, 5]] : Fin 2 → Fin 3 → Fin 6) (t.cast h)) ∧
      F.IsEmbedded ![point 0 0 0, point 3 0 0, point 0 3 0,
        point 0 0 1, point 3 0 1, point 0 3 1] ∧
      ¬ F.IsEmbedded ![point 0 0 0, point 3 0 0, point 0 3 0,
        point 1 1 (-1), point 1 1 1, point 4 4 0] := by
  refine ⟨twoDiscs, rfl, fun _ => rfl, ⟨Set.injOn_of_injective fun i j e => ?_, fun t => ?_,
    fun t t' => ?_, fun s hs => ?_⟩, fun h => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at e ⊢
  · rw [affineIndependent_iff_of_fintype]
    intro w hw hs i
    rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_three] at hs
    rw [Fin.sum_univ_three] at hw
    obtain rfl | rfl := (by decide : ∀ t : Fin 2, t = 0 ∨ t = 1) t
    all_goals
      fin_cases i <;> simp [twoDiscs, twoVertex, Prod.ext_iff] at hs ⊢ <;> linarith
  · by_cases e : t = t'
    · rw [e, Set.inter_self, Set.inter_self, Set.range_comp]
    · have hz : ∀ t : Fin 2, convexHull ℝ (Set.range (![point 0 0 0, point 3 0 0, point 0 3 0,
          point 0 0 1, point 3 0 1, point 0 3 1] ∘ twoVertex t)) ⊆ {x | x.2 = (t.val : ℝ)} := by
        refine fun t => convexHull_min ?_ (convex_hyperplane (f := fun x : (ℝ × ℝ) × ℝ => x.2)
          ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _)
        rintro _ ⟨i, rfl⟩
        fin_cases t <;> fin_cases i <;> simp [twoVertex]
      exact fun x hx => absurd (Fin.ext (Nat.cast_injective ((hz t hx.1).symm.trans (hz t' hx.2)))) e
  · exact absurd hs.1 ((by decide +kernel : ∀ s, ¬ IsBinding twoVertex s) s)
  · let p : Fin 6 → (ℝ × ℝ) × ℝ := ![point 0 0 0, point 3 0 0, point 0 3 0,
      point 1 1 (-1), point 1 1 1, point 4 4 0]
    have e : point 1 1 0 = (1 / 3 : ℝ) • p 0 + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • p 1 + (1 / 2 : ℝ) • p 2) ∧
        point 1 1 0 = (1 / 2 : ℝ) • p 3 + (1 / 2 : ℝ) • p 4 := by
      constructor <;> simp [p, point] <;> norm_num
    have hc := fun t => convex_convexHull ℝ (Set.range (p ∘ twoVertex t))
    have hp : ∀ t i, p (twoVertex t i) ∈ convexHull ℝ (Set.range (p ∘ twoVertex t)) :=
      fun t i => subset_convexHull ℝ _ ⟨i, rfl⟩
    have m : point 1 1 0 ∈ convexHull ℝ (Set.range (p ∘ twoVertex 0)) := by
      rw [e.1]
      exact hc 0 (hp 0 0) (hc 0 (hp 0 1) (hp 0 2) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num)
    have m' : point 1 1 0 ∈ convexHull ℝ (Set.range (p ∘ twoVertex 1)) := by
      rw [e.2]
      exact hc 1 (hp 1 0) (hp 1 1) (by norm_num) (by norm_num) (by norm_num)
    have hd : Set.range (twoVertex 0) ∩ Set.range (twoVertex 1) = ∅ := by
      rw [← Set.disjoint_iff_inter_eq_empty, Set.disjoint_range_iff]
      decide
    have hm : point 1 1 0 ∈ convexHull ℝ (p '' (Set.range (twoVertex 0) ∩ Set.range (twoVertex 1))) :=
      h.2.2.1 (0 : Fin 2) (1 : Fin 2) ⟨m, m'⟩
    simp [hd] at hm

/-- The places of the corners of a tetrahedron. -/
def tetraPlace : Fin 4 → (ℝ × ℝ) × ℝ := ![point 0 0 0, point 1 0 0, point 0 1 0, point 0 0 1]

/-- The boundary of a tetrahedron lies in space. -/
theorem sphere_isEmbedded (a : ℕ) (ha : 0 < a) : (sphere a ha).IsEmbedded tetraPlace := by
  have hp : AffineIndependent ℝ tetraPlace := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hs i
    rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_four] at hs
    rw [Fin.sum_univ_four] at hw
    fin_cases i <;> simp [tetraPlace, point, Prod.ext_iff] at hs ⊢ <;> linarith
  refine ⟨fun _ _ _ _ e => hp.injective e,
    fun t => hp.comp_embedding ⟨_, (sphere a ha).vertex_injective t⟩, fun t t' => ?_,
    fun s hs => ?_⟩
  · classical
    have hS : AffineIndependent ℝ ((↑) : {x // x ∈ Finset.univ.image tetraPlace} → (ℝ × ℝ) × ℝ) :=
      hp.range.mono (s := ↑(Finset.univ.image tetraPlace)) (by simp)
    have hc := hS.convexHull_inter (t₁ := Finset.univ.image (tetraPlace ∘ (sphere a ha).vertex t))
      (t₂ := Finset.univ.image (tetraPlace ∘ (sphere a ha).vertex t'))
      (by intro x; simp; exact fun i e => ⟨_, e⟩) (by intro x; simp; exact fun i e => ⟨_, e⟩)
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hc
    rw [← hc, Set.range_comp, Set.range_comp, ← Set.image_inter hp.injective]
  · exact absurd hs.1 ((by decide +kernel : ∀ s, ¬ IsBinding sphereVertex s) s)

/-- With all its corners in one plane, or two at one place, the tetrahedron is not in space. -/
theorem sphere_not_isEmbedded (a : ℕ) (ha : 0 < a) :
    ¬ (sphere a ha).IsEmbedded ![point 0 0 0, point 1 0 0, point 2 0 0, point 0 1 0] ∧
      ¬ (sphere a ha).IsEmbedded fun _ => point 0 0 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := (affineIndependent_iff_of_fintype ℝ _).1 (h.2.1 (0 : Fin 4)) ![1, 1, -2] (by
      simp [Fin.sum_univ_three]; norm_num) (by
      rw [Finset.weightedVSub_eq_linear_combination _ (by simp [Fin.sum_univ_three]; norm_num),
        Fin.sum_univ_three]
      simp [sphere, sphereVertex, point, Prod.ext_iff]) 0
    simp at h1
  · have h1 := h.1 (by decide : (0 : Fin 4) ∈ points sphereVertex)
      (by decide : (1 : Fin 4) ∈ points sphereVertex) rfl
    exact absurd h1 (by decide)

/-- With its corners at those of a square the tetrahedron meets itself outside its common sides. -/
theorem sphere_square_not_isEmbedded (a : ℕ) (ha : 0 < a) :
    ¬ (sphere a ha).IsEmbedded ![point 0 0 0, point 1 0 0, point 1 1 0, point 0 1 0] := fun h => by
  let p : Fin 4 → (ℝ × ℝ) × ℝ := ![point 0 0 0, point 1 0 0, point 1 1 0, point 0 1 0]
  let H : Set ((ℝ × ℝ) × ℝ) := convexHull ℝ (Set.range (p ∘ sphereVertex 0))
  let H' : Set ((ℝ × ℝ) × ℝ) := convexHull ℝ (Set.range (p ∘ sphereVertex 1))
  have e : point (1 / 2) (1 / 2) 0 = (1 / 2 : ℝ) • p 0 + (1 / 2 : ℝ) • p 2 ∧
      point (1 / 2) (1 / 2) 0 = (1 / 2 : ℝ) • p 1 + (1 / 2 : ℝ) • p 3 := by
    constructor <;> simp [p, point]
  have m : point (1 / 2) (1 / 2) 0 ∈ H := by
    rw [e.1]
    exact convex_convexHull ℝ (Set.range (p ∘ sphereVertex 0))
      (subset_convexHull ℝ _ ⟨0, rfl⟩) (subset_convexHull ℝ _ ⟨1, rfl⟩)
      (by norm_num) (by norm_num) (by norm_num)
  have m' : point (1 / 2) (1 / 2) 0 ∈ H' := by
    rw [e.2]
    exact convex_convexHull ℝ (Set.range (p ∘ sphereVertex 1))
      (subset_convexHull ℝ _ ⟨1, rfl⟩) (subset_convexHull ℝ _ ⟨2, rfl⟩)
      (by norm_num) (by norm_num) (by norm_num)
  have hc := h.2.2.1 (0 : Fin 4) (1 : Fin 4) ⟨m, m'⟩
  have hs : convexHull ℝ (p '' (Set.range (sphereVertex 0) ∩ Set.range (sphereVertex 1))) ⊆
      {x : (ℝ × ℝ) × ℝ | x.1.2 = 0} := by
    refine convexHull_min ?_ (convex_hyperplane (f := fun x : (ℝ × ℝ) × ℝ => x.1.2)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
    rintro _ ⟨i, ⟨⟨j, rfl⟩, j', hj'⟩, rfl⟩
    have key : ∀ j j', sphereVertex 1 j' = sphereVertex 0 j →
        sphereVertex 0 j = 0 ∨ sphereVertex 0 j = 1 := by decide +kernel
    rcases key j j' hj' with e | e <;> simp [e, p, point]
  have := hs hc
  simp [point] at this

/-- With its corners written out: the tetrahedron in space and in a plane. -/
theorem exists_sphere_isEmbedded :
    ∃ (F : Foam (Fin 4)) (h : F.numTriangles = 4),
      (∀ t, F.vertex t =
        (![![0, 2, 1], ![0, 1, 3], ![1, 2, 3], ![0, 3, 2]] : Fin 4 → Fin 3 → Fin 4) (t.cast h)) ∧
      F.IsEmbedded tetraPlace ∧
        ¬ F.IsEmbedded ![point 0 0 0, point 1 0 0, point 1 1 0, point 0 1 0] :=
  ⟨sphere 1 Nat.one_pos, rfl, fun _ => rfl, sphere_isEmbedded 1 _,
    sphere_square_not_isEmbedded 1 _⟩

/-- The corners of the theta foam, the first thin disc over the thick one for `h = 1`. -/
def thetaPlace (h : ℝ) : Fin 6 → (ℝ × ℝ) × ℝ :=
  ![point 0 0 0, point 3 0 0, point 0 3 0, point 1 1 h, point 1 1 (-h), point 1 1 0]

/-- The corners one by one. -/
theorem thetaPlace_apply (h : ℝ) :
    thetaPlace h 0 = point 0 0 0 ∧ thetaPlace h 1 = point 3 0 0 ∧ thetaPlace h 2 = point 0 3 0 ∧
      thetaPlace h 3 = point 1 1 h ∧ thetaPlace h 4 = point 1 1 (-h) ∧
        thetaPlace h 5 = point 1 1 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The theta foam lies in space with the first thin disc above. -/
theorem theta_isEmbedded (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (theta a b ha hb).IsEmbedded (thetaPlace 1) := by
  refine ⟨Set.injOn_of_injective fun i j e => ?_,
    theta_affineIndependent 1 (Or.inl rfl), theta_hull_inter 1 (Or.inl rfl), fun s hs => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [thetaPlace, point] at e ⊢ <;> linarith
  · have key : ∀ s, IsThick thetaVertex thetaNext s →
        thetaVertex s.1 (s.2 + 2) = 5 ∧
        thetaVertex (thetaNext s).1 ((thetaNext s).2 + 2) = 3 ∧
        thetaVertex (thetaNext (thetaNext s)).1 ((thetaNext (thetaNext s)).2 + 2) = 4 ∧
        ((tail thetaVertex s, head thetaVertex s) = (1, 0) ∨
          (tail thetaVertex s, head thetaVertex s) = (2, 1) ∨
          (tail thetaVertex s, head thetaVertex s) = (0, 2)) := by decide +kernel
    obtain ⟨e5, e3, e4, e⟩ := key s hs
    show RightHandOrder (thetaPlace 1 (tail thetaVertex s) - thetaPlace 1 (head thetaVertex s))
      (thetaPlace 1 (thetaVertex s.1 (s.2 + 2)) - thetaPlace 1 (head thetaVertex s))
      (thetaPlace 1 (thetaVertex (thetaNext s).1 ((thetaNext s).2 + 2)) -
        thetaPlace 1 (head thetaVertex s))
      (thetaPlace 1 (thetaVertex (thetaNext (thetaNext s)).1 ((thetaNext (thetaNext s)).2 + 2)) -
        thetaPlace 1 (head thetaVertex s))
    rw [e5, e3, e4]
    simp only [Prod.mk.injEq] at e
    rcases e with ⟨ht, hh⟩ | ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rw [ht, hh] <;>
      norm_num [RightHandOrder, det3, thetaPlace_apply, point]

/-- Reflected in the plane of the thick disc the theta foam turns by the wrong hand. -/
theorem theta_reflected_not_isEmbedded (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ¬ (theta a b ha hb).IsEmbedded (thetaPlace (-1)) := fun h => by
  have h1 := h.2.2.2 ((6 : Fin 9), (0 : Fin 3)) (by
    show IsThick thetaVertex thetaNext (6, 0)
    decide +kernel)
  change RightHandOrder (thetaPlace (-1) 1 - thetaPlace (-1) 0)
    (thetaPlace (-1) 5 - thetaPlace (-1) 0) (thetaPlace (-1) 3 - thetaPlace (-1) 0)
    (thetaPlace (-1) 4 - thetaPlace (-1) 0) at h1
  norm_num [RightHandOrder, det3, thetaPlace_apply, point] at h1

/-- With its corners written out: the theta foam lies in space one way and not the other. -/
theorem exists_theta_isEmbedded :
    ∃ (F : Foam (Fin 6)) (h : F.numTriangles = 9),
      (∀ t, F.vertex t = (![![0, 1, 3], ![1, 2, 3], ![2, 0, 3], ![0, 1, 4], ![1, 2, 4], ![2, 0, 4],
        ![1, 0, 5], ![2, 1, 5], ![0, 2, 5]] : Fin 9 → Fin 3 → Fin 6) (t.cast h)) ∧
      F.IsEmbedded (thetaPlace 1) ∧ ¬ F.IsEmbedded (thetaPlace (-1)) :=
  ⟨theta 1 1 Nat.one_pos Nat.one_pos, rfl, fun _ => rfl, theta_isEmbedded ..,
    theta_reflected_not_isEmbedded 1 1 Nat.one_pos Nat.one_pos⟩

/-- The handedness.  Directed as its thin discs are, along `1 → 2 → 0`, the circle of the theta
foam has the predecessor map taking the thick disc to the upper thin one and that to the lower one.
Turning by the left hand one meets thick, lower, upper, so this foam lies in space. -/
theorem exists_theta_leftHand :
    ∃ (F : Foam (Fin 6)) (h : F.numTriangles = 9),
      (∀ t, F.vertex t = (![![0, 1, 3], ![1, 2, 3], ![2, 0, 3], ![0, 1, 4], ![1, 2, 4], ![2, 0, 4],
        ![1, 0, 5], ![2, 1, 5], ![0, 2, 5]] : Fin 9 → Fin 3 → Fin 6) (t.cast h)) ∧
      (∀ t, (F.prev (t, 0)).1.cast h = t.cast h + 3 ∧ (F.prev (t, 0)).2 = 0) ∧
      F.IsEmbedded (thetaPlace 1) :=
  ⟨theta 1 1 Nat.one_pos Nat.one_pos, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩,
    theta_isEmbedded ..⟩

end GlFoam.EmbeddedTest
