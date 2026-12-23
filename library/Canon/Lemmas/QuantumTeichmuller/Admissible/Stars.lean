import Canon.Lemmas.QuantumTeichmuller.Admissible.TopCoordinates
import Canon.QuantumTeichmuller.OrderedTriangulation.Space
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Homotopy.Contractible

/-!
# The open stars of the barycentres of a triangulation

The points of a triangulation with top sets of given sizes form an open set, the union of the open
stars of some simplices of the barycentric subdivision.  Every point of it moves along a segment to
the centre of its star, so the set falls into contractible pieces, one for each centre.

## Main definitions

* `QuantumTeichmuller.OrderedTriangulation.stars S`: the points with top sets of the sizes in `S`.
* `QuantumTeichmuller.OrderedTriangulation.slide`: the path of a point to the centre of its star.
-/

noncomputable section

open Finset unitInterval Topology

namespace QuantumTeichmuller.OrderedTriangulation

variable (X : OrderedTriangulation)

/-- A point of a tetrahedron. -/
abbrev Point : Type :=
  Σ _ : X.Tet, stdSimplex ℝ (Fin 4)

variable {X}

/-- The point of the space of the triangulation. -/
def toSpace (p : X.Point) : X.space :=
  Quot.mk _ p

theorem isQuotientMap_toSpace : IsQuotientMap (toSpace : X.Point → X.space) :=
  isQuotientMap_quot_mk

/-- A gluing step joins points glued along a side and its partner. -/
theorem pointStep_iff {p q : X.Point} :
    X.PointStep p q ↔ ∃ i i', X.partner (p.1, i) = (q.1, i') ∧ IsGlued i i' p.2.1 q.2.1 := by
  constructor
  · rintro ⟨i, h, h', h'', e⟩
    exact ⟨i, _, Prod.ext h'.symm rfl, h, h'', e⟩
  · rintro ⟨i, i', h, h'⟩
    exact ⟨i, h'.left_eq_zero, by rw [h], by rw [h]; exact h'.right_eq_zero, by
      rw [h]; exact h'.eq⟩

theorem pointStep_symm {p q : X.Point} (h : X.PointStep p q) : X.PointStep q p := by
  obtain ⟨i, i', h, h'⟩ := pointStep_iff.1 h
  exact pointStep_iff.2 ⟨i', i, by rw [← h, X.partner_involutive], h'.symm⟩

/-- Points glued along a side and its partner are one point of the space. -/
theorem toSpace_eq_of_isGlued {p q : X.Point} {i i' : Fin 4} (h : X.partner (p.1, i) = (q.1, i'))
    (hg : IsGlued i i' p.2.1 q.2.1) : toSpace p = toSpace q :=
  Quot.sound (pointStep_iff.2 ⟨i, i', h, hg⟩)

/-- Points inside tetrahedra are not glued. -/
theorem eq_of_toSpace_eq {p q : X.Point} (hp : ∀ i, 0 < p.2.1 i) (h : toSpace q = toSpace p) :
    q = p := by
  have key : ∀ {a b : X.Point}, X.PointStep a b → (a = p) = (b = p) := by
    intro a b hab
    obtain ⟨i, i', -, hg⟩ := pointStep_iff.1 hab
    exact propext ⟨fun e => absurd hg.left_eq_zero (by rw [e]; exact (hp i).ne'),
      fun e => absurd hg.right_eq_zero (by rw [e]; exact (hp i').ne')⟩
  exact (congrArg (Quot.lift (· = p) fun _ _ => key) h).mpr rfl

/-- Points inside sides are only glued to one other point. -/
theorem eq_or_isGlued_of_toSpace_eq {p q : X.Point} {i : Fin 4} (hi : p.2.1 i = 0)
    (hp : ∀ k : Fin 3, 0 < p.2.1 (i.succAbove k)) (h : toSpace q = toSpace p) :
    q = p ∨ ∃ i', X.partner (p.1, i) = (q.1, i') ∧ IsGlued i i' p.2.1 q.2.1 := by
  let P (a : X.Point) : Prop :=
    a = p ∨ ∃ i', X.partner (p.1, i) = (a.1, i') ∧ IsGlued i i' p.2.1 a.2.1
  have key : ∀ {a b : X.Point}, X.PointStep a b → P a → P b := by
    intro a b hab ha
    obtain ⟨j, j', hj, hg⟩ := pointStep_iff.1 hab
    rcases ha with rfl | ⟨i', hi', hg'⟩
    · obtain rfl : j = i := by
        by_contra hne
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
        exact (hp k).ne' hg.left_eq_zero
      exact Or.inr ⟨j', hj, hg⟩
    · obtain rfl : j = i' := by
        by_contra hne
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
        exact (hp k).ne' ((hg'.eq k).symm.trans hg.left_eq_zero)
      have e : (p.1, i) = (b.1, j') := by rw [← hj, ← hi', X.partner_involutive]
      obtain ⟨u, y⟩ := b
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      refine Or.inl (Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun l => ?_))))
      rcases eq_or_ne l i with rfl | hne
      · exact hg.right_eq_zero.trans hi.symm
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
        exact (hg.eq k).trans (hg'.eq k)
  exact (congrArg (Quot.lift P fun a b hab =>
    propext ⟨key hab, key (pointStep_symm hab)⟩) h).mpr (Or.inl rfl)

variable (X) in
/-- The points with `k + 1` coordinates on top for all `k` in `S`. -/
def stars (S : Finset ℕ) : Set X.space :=
  {z | Quot.lift (fun p : X.Point => ∀ k ∈ S, HasTopSet k p.2.1) (fun _ _ h => by
    obtain ⟨i, i', -, h⟩ := pointStep_iff.1 h
    exact propext (forall₂_congr fun k _ => h.hasTopSet_iff)) z}

variable {S S' : Finset ℕ}

theorem toSpace_mem_stars_iff {p : X.Point} :
    toSpace p ∈ X.stars S ↔ ∀ k ∈ S, HasTopSet k p.2.1 :=
  Iff.rfl

theorem stars_anti (h : S' ⊆ S) : X.stars S ⊆ X.stars S' := fun z hz => by
  obtain ⟨p, rfl⟩ := isQuotientMap_toSpace.surjective z
  exact fun k hk => hz k (h hk)

/-- The stars are open. -/
theorem isOpen_stars : IsOpen (X.stars S) := by
  refine isQuotientMap_toSpace.isOpen_preimage.1 (isOpen_sigma_iff.2 fun t => ?_)
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  exact (continuous_subtype_val.tendsto x).eventually
    ((eventually_starCentre_eq (toSpace_mem_stars_iff.1 hx)).mono fun _ h => h.1)

/-- The point of a segment in a tetrahedron, in the space. -/
def segment (t : X.Tet) (m : stdSimplex ℝ (Fin 4)) : C(stdSimplex ℝ (Fin 4) × I, X.space) where
  toFun y := toSpace ⟨t, (1 - y.2 : ℝ) • y.1.1 + (y.2 : ℝ) • m.1, convex_stdSimplex ℝ _ y.1.2 m.2
    (sub_nonneg.2 y.2.2.2) y.2.2.1 (sub_add_cancel _ _)⟩
  continuous_toFun := isQuotientMap_toSpace.continuous.comp (continuous_sigmaMk.comp
    (Continuous.subtype_mk (by fun_prop) _))

variable (X) in
open Classical in
/-- The path of a point to the centre of its star. -/
def slide (hS : S.Nonempty) : X.space → C(I, X.space) :=
  Quot.lift (fun p : X.Point => if h : ∀ k ∈ S, HasTopSet k p.2.1 then
      (segment p.1 ⟨starCentre S p.2.1, starCentre_mem_stdSimplex hS h⟩).curry p.2
    else ContinuousMap.const _ (toSpace p)) fun p q h => by
  obtain ⟨i, i', hi, hg⟩ := pointStep_iff.1 h
  have hpq : (∀ k ∈ S, HasTopSet k p.2.1) ↔ ∀ k ∈ S, HasTopSet k q.2.1 :=
    forall₂_congr fun k _ => hg.hasTopSet_iff
  by_cases hp : ∀ k ∈ S, HasTopSet k p.2.1
  · rw [dif_pos hp, dif_pos (hpq.1 hp)]
    ext r
    exact toSpace_eq_of_isGlued hi (hg.add_smul (hg.starCentre hp) r)
  · rw [dif_neg hp, dif_neg fun hq => hp (hpq.2 hq), toSpace_eq_of_isGlued hi hg]

theorem slide_toSpace (hS : S.Nonempty) {p : X.Point} (h : ∀ k ∈ S, HasTopSet k p.2.1) :
    X.slide hS (toSpace p) =
      (segment p.1 ⟨starCentre S p.2.1, starCentre_mem_stdSimplex hS h⟩).curry p.2 :=
  dif_pos h

theorem slide_one (hS : S.Nonempty) {p : X.Point} (h : ∀ k ∈ S, HasTopSet k p.2.1) :
    X.slide hS (toSpace p) 1 =
      toSpace ⟨p.1, starCentre S p.2.1, starCentre_mem_stdSimplex hS h⟩ := by
  rw [slide_toSpace hS h]
  exact congrArg toSpace (Sigma.ext rfl (heq_of_eq (Subtype.ext (by simp))))

/-- The path to the centre depends continuously on the point. -/
theorem continuousOn_slide (hS : S.Nonempty) : ContinuousOn (X.slide hS) (X.stars S) := by
  refine (isQuotientMap_toSpace.continuousOn_isOpen_iff isOpen_stars).2 fun ⟨t, x⟩ hx =>
    ContinuousAt.continuousWithinAt ?_
  have h := toSpace_mem_stars_iff.1 hx
  unfold ContinuousAt
  rw [Sigma.nhds_mk, Filter.tendsto_map'_iff, Function.comp_apply, slide_toSpace hS h]
  refine ((segment t ⟨_, starCentre_mem_stdSimplex hS h⟩).curry.continuous.tendsto x).congr' ?_
  filter_upwards [(continuous_subtype_val.tendsto x).eventually (eventually_starCentre_eq h)]
    with y ⟨hy, hy'⟩
  rw [Function.comp_apply, Function.comp_apply, slide_toSpace hS hy]
  simp only [hy']

theorem slide_zero (hS : S.Nonempty) {z : X.space} (hz : z ∈ X.stars S) : X.slide hS z 0 = z := by
  obtain ⟨p, rfl⟩ := isQuotientMap_toSpace.surjective z
  rw [slide_toSpace hS hz]
  exact congrArg toSpace (Sigma.ext rfl (heq_of_eq (Subtype.ext (by simp))))

theorem slide_mem_stars (hS : S.Nonempty) {z : X.space} (hz : z ∈ X.stars S) (r : I) :
    X.slide hS z r ∈ X.stars S := by
  obtain ⟨p, rfl⟩ := isQuotientMap_toSpace.surjective z
  rw [slide_toSpace hS hz]
  exact fun k hk => ⟨_, (hz k hk).card_topSet, isOnTop_add_smul hz hk r.2.1 r.2.2⟩

/-- The centre for fewer sizes does not change on the way to the centre. -/
theorem slide_slide (hS : S.Nonempty) (hS' : S'.Nonempty) (h : S' ⊆ S) {z : X.space}
    (hz : z ∈ X.stars S) (r : I) : X.slide hS' (X.slide hS z r) 1 = X.slide hS' z 1 := by
  obtain ⟨p, rfl⟩ := isQuotientMap_toSpace.surjective z
  have hr := slide_mem_stars hS hz r
  rw [slide_toSpace hS hz] at hr ⊢
  rw [slide_toSpace hS' fun k hk => hz k (h hk)]
  refine (congrArg (fun f => f 1) (slide_toSpace hS' fun k hk => hr k (h hk))).trans ?_
  refine congrArg toSpace (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)))
  simp [starCentre_add_smul hz h r.2.1 r.2.2]

theorem stars_inter (S S' : Finset ℕ) : X.stars S ∩ X.stars S' = X.stars (S ∪ S') := by
  ext z
  obtain ⟨p, rfl⟩ := isQuotientMap_toSpace.surjective z
  simp only [Set.mem_inter_iff, toSpace_mem_stars_iff, mem_union, or_imp, forall_and]

/-- The complement of the vertices is covered by the stars of the edges, of the faces and of the
tetrahedra. -/
theorem stars_union : X.stars {1} ∪ X.stars {2} ∪ X.stars {3} = X.verticesᶜ := by
  refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
  · rintro h ⟨t, x, i, hi, rfl⟩
    have key : ∀ k, toSpace (X := X) ⟨t, x⟩ ∈ X.stars {k} → k = 0 := fun k hk =>
      (toSpace_mem_stars_iff.1 hk k (mem_singleton_self k)).eq_zero x.2 hi
    rcases h with (h | h) | h <;> exact absurd (key _ h) (by decide)
  · obtain ⟨⟨t, x⟩, rfl⟩ := isQuotientMap_toSpace.surjective z
    obtain ⟨k, h₀, h₁, hk⟩ := exists_hasTopSet x.2 fun i hi => hz ⟨t, x, i, hi, rfl⟩
    have hk' : toSpace (X := X) ⟨t, x⟩ ∈ X.stars {k} := fun l hl => by
      rwa [mem_singleton.1 hl]
    rw [Fintype.card_fin] at h₁
    interval_cases k
    exacts [absurd rfl h₀, Or.inl (Or.inl hk'), Or.inl (Or.inr hk'), Or.inr hk']

end QuantumTeichmuller.OrderedTriangulation

end
