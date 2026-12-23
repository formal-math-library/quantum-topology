/-
Glued spaces of ideal triangles whose triangles form a tree are simply connected.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Surface.IdealRealization.Atlas
import Canon.Lemmas.Surface.IdealRealization.ClosedFaces
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Trees of ideal triangles are simply connected

Let `side : F → Fin 3 → E` be a labelling of the sides of a family of ideal triangles in which no
edge is a side three times, and let `d : F → ℕ` be a *rank* that makes the triangles a rooted
tree: two triangles glued along a side have ranks that differ by one, a triangle of positive rank
has exactly one side glued to a triangle of smaller rank, and there is exactly one triangle of
rank `0`.  Then the glued space `Surface.IdealRealization side` is simply connected.

The proof lifts the triangles one at a time through a covering map, by recursion on the rank, to
a section of the covering map through a given point; applied to the universal covering space this
shows that the universal covering map is a homeomorphism.

## Main definitions and statements

* `Surface.sideMidpoint k`: the midpoint of the side `k` of the ideal triangle.
* `Surface.IdealRealization.faceLift`, `Surface.IdealRealization.treeLift`: the lift of a face
  through a covering map with a given value at a point, and the lifts of all the faces of a tree.
* `Surface.IdealRealization.exists_section_of_rank`: every covering map onto the glued space of a
  tree of triangles has a continuous section through a given point over the centre of the root.
* `Surface.IdealRealization.pathConnectedSpace_of_rank`,
  `Surface.IdealRealization.simplyConnectedSpace_of_rank`: the glued space of a tree of triangles
  is path-connected and simply connected.
-/

open Topology Set
open scoped Manifold

noncomputable section

namespace Surface

/-- The ideal triangle is simply connected: it is a convex set. -/
instance instSimplyConnectedSpaceIdealTriangle : SimplyConnectedSpace idealTriangle := by
  have := convex_idealTriangle.contractibleSpace ⟨_, IdealRealization.centre.2⟩
  infer_instance

/-- The ideal triangle is locally path-connected: it is a convex set. -/
instance instLocallyPathConnectedSpaceIdealTriangle : LocallyPathConnectedSpace idealTriangle :=
  convex_idealTriangle.locallyPathConnectedSpace

/-- The midpoint of the side `k` of the ideal triangle, between its vertices `k` and `k + 1`. -/
def sideMidpoint (k : Fin 3) : idealTriangle :=
  ⟨fun i => if i = k + 2 then 0 else 1 / 2, by
    rw [mem_idealTriangle_iff]
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · split_ifs <;> norm_num
    · fin_cases k <;> simp [Fin.ext_iff] <;> norm_num
    · split_ifs <;> norm_num⟩

/-- The midpoint of the side `k` lies on the side `k`. -/
theorem sideMidpoint_add_two (k : Fin 3) : (sideMidpoint k : Fin 3 → ℝ) (k + 2) = 0 := by
  simp [sideMidpoint]

open IdealTriangulation DiagonalExchange

/-- The coordinate of the midpoint of the side `k` at the vertex `k`. -/
theorem sideMidpoint_self (k : Fin 3) : (sideMidpoint k : Fin 3 → ℝ) k = 1 / 2 := by
  have h : k ≠ k + 2 := by fin_cases k <;> decide
  simp [sideMidpoint, h]

/-- The coordinate of the midpoint of the side `k` at the vertex `k + 1`. -/
theorem sideMidpoint_add_one (k : Fin 3) : (sideMidpoint k : Fin 3 → ℝ) (k + 1) = 1 / 2 := by
  have h : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  simp [sideMidpoint, h]

/-- The reflection that carries the side `k` onto the side `l` sends the midpoint of the side `k`
to the midpoint of the side `l`. -/
theorem sideSwap_sideMidpoint (k l : Fin 3) : sideSwap l k (sideMidpoint k) = sideMidpoint l := by
  refine ext_at l ?_ ?_ ?_
  · exact (tri_self l _ _ _).trans ((sideMidpoint_add_one k).trans (sideMidpoint_self l).symm)
  · exact (tri_add_one l _ _ _).trans ((sideMidpoint_self k).trans (sideMidpoint_add_one l).symm)
  · exact (tri_add_two l _ _ _).trans ((sideMidpoint_add_two k).trans (sideMidpoint_add_two l).symm)

/-- The side `k` of the ideal triangle is connected. -/
private theorem isPreconnected_sideSet (k : Fin 3) :
    IsPreconnected {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0} := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  have e : (Subtype.val '' {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0} : Set (Fin 3 → ℝ)) =
      idealTriangle ∩ {x | x (k + 2) = 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hx, h⟩
      exact ⟨⟨x, hx⟩, h, rfl⟩
  rw [e]
  refine (convex_idealTriangle.inter ?_).isPreconnected
  intro x hx y hy a b _ _ _
  simp only [mem_ofPred_eq] at hx hy ⊢
  simp [hx, hy]

variable {F E : Type*} {side : F → Fin 3 → E}

/-- A point of the side `k` of the triangle `f` is glued to its reflection in the triangle `g`
when the side `l` of `g` carries the same label. -/
theorem sideGlued_sideSwap {f g : F} {k l : Fin 3} (hne : (f, k) ≠ (g, l))
    (h : side f k = side g l) {x : idealTriangle} (hx : (x : Fin 3 → ℝ) (k + 2) = 0) :
    SideGlued side ⟨f, x⟩ ⟨g, sideSwap l k x⟩ :=
  ⟨k, l, hne, h, hx, (tri_add_two l _ _ _).trans hx, tri_self l _ _ _, tri_add_one l _ _ _⟩

/-- Of two glued points, the second is the reflection of the first. -/
theorem SideGlued.exists_eq_sideSwap {p q : (_ : F) × idealTriangle} (h : SideGlued side p q) :
    ∃ k l : Fin 3, (p.1, k) ≠ (q.1, l) ∧ side p.1 k = side q.1 l ∧
      (p.2 : Fin 3 → ℝ) (k + 2) = 0 ∧ q.2 = sideSwap l k p.2 := by
  obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := h
  refine ⟨k, l, hne, hs, hp, ext_at l ?_ ?_ ?_⟩
  · exact h1.trans (tri_self l _ _ _).symm
  · exact h2.trans (tri_add_one l _ _ _).symm
  · exact (hq.trans hp.symm).trans (tri_add_two l _ _ _).symm

namespace IdealRealization

variable {X : Type*} [TopologicalSpace X] {q : X → IdealRealization side}

open Classical in
/-- The lift of the face `f` through a covering map `q` onto the glued space that takes the value
`e` at the point `x` of the triangle, when `e` lies over the image of `x`; the constant map `e`
otherwise. -/
def faceLift (hq : IsCoveringMap q) (f : F) (x : idealTriangle) (e : X) : idealTriangle → X :=
  if h : q e = mk side f x then
    (hq.existsUnique_continuousMap_lifts ⟨mk side f, continuous_mk side f⟩ x e h).exists.choose
  else fun _ => e

/-- The lift of a face is continuous. -/
theorem continuous_faceLift (hq : IsCoveringMap q) (f : F) (x : idealTriangle) (e : X) :
    Continuous (faceLift hq f x e) := by
  unfold faceLift
  split_ifs with h
  · exact ContinuousMap.continuous _
  · exact continuous_const

/-- The lift of a face takes the given value at the given point. -/
theorem faceLift_apply (hq : IsCoveringMap q) {f : F} {x : idealTriangle} {e : X}
    (h : q e = mk side f x) : faceLift hq f x e x = e := by
  unfold faceLift
  rw [dif_pos h]
  exact (hq.existsUnique_continuousMap_lifts ⟨mk side f, continuous_mk side f⟩ x e
    h).exists.choose_spec.1

/-- The lift of a face lies over the face. -/
theorem apply_faceLift (hq : IsCoveringMap q) {f : F} {x : idealTriangle} {e : X}
    (h : q e = mk side f x) (z : idealTriangle) : q (faceLift hq f x e z) = mk side f z := by
  unfold faceLift
  rw [dif_pos h]
  exact congrFun (hq.existsUnique_continuousMap_lifts ⟨mk side f, continuous_mk side f⟩ x e
    h).exists.choose_spec.2 z

/-- The lifts of the faces of a tree of triangles through a covering map `q`, by recursion on the
rank `d`: a face of rank `0` is lifted so that its centre goes to `e₀`, and a face of positive
rank so that, at the midpoint of a side glued to a face of smaller rank, its lift agrees with the
lift of that face. -/
def treeLift (hq : IsCoveringMap q) (d : F → ℕ)
    (he : ∀ f, d f ≠ 0 → ∃ (g : F) (k l : Fin 3), side f k = side g l ∧ d f = d g + 1) (e₀ : X)
    (f : F) : idealTriangle → X :=
  if h : d f = 0 then faceLift hq f centre e₀
  else faceLift hq f (sideMidpoint (he f h).choose_spec.choose)
    (treeLift hq d he e₀ (he f h).choose (sideMidpoint (he f h).choose_spec.choose_spec.choose))
termination_by d f
decreasing_by
  have := (he f h).choose_spec.choose_spec.choose_spec.2
  omega

section Lift

variable (hq : IsCoveringMap q) (d : F → ℕ)
  (he : ∀ f, d f ≠ 0 → ∃ (g : F) (k l : Fin 3), side f k = side g l ∧ d f = d g + 1) (e₀ : X)

/-- The lift of a face of rank `0`. -/
theorem treeLift_of_eq_zero {f : F} (h : d f = 0) :
    treeLift hq d he e₀ f = faceLift hq f centre e₀ := by
  rw [treeLift, dif_pos h]

/-- The lift of a face of positive rank is the lift that agrees with the lift of a face of
smaller rank at the midpoint of a common side. -/
theorem exists_treeLift_eq {f : F} (h : d f ≠ 0) :
    ∃ (g : F) (k l : Fin 3), side f k = side g l ∧ d f = d g + 1 ∧
      treeLift hq d he e₀ f =
        faceLift hq f (sideMidpoint k) (treeLift hq d he e₀ g (sideMidpoint l)) := by
  refine ⟨(he f h).choose, (he f h).choose_spec.choose, (he f h).choose_spec.choose_spec.choose,
    (he f h).choose_spec.choose_spec.choose_spec.1,
    (he f h).choose_spec.choose_spec.choose_spec.2, ?_⟩
  rw [treeLift, dif_neg h]

/-- The lifts of the faces are continuous. -/
theorem continuous_treeLift (f : F) : Continuous (treeLift hq d he e₀ f) := by
  by_cases h : d f = 0
  · rw [treeLift_of_eq_zero hq d he e₀ h]
    exact continuous_faceLift hq f _ _
  · obtain ⟨g, k, l, -, -, e⟩ := exists_treeLift_eq hq d he e₀ h
    rw [e]
    exact continuous_faceLift hq f _ _

variable {d} {e₀}

/-- The lifts of the faces lie over the faces. -/
theorem apply_treeLift (h0 : ∀ f g, d f = 0 → d g = 0 → f = g) {f₀ : F} (hf₀ : d f₀ = 0)
    (h₀ : q e₀ = mk side f₀ centre) (f : F) (z : idealTriangle) :
    q (treeLift hq d he e₀ f z) = mk side f z := by
  induction hn : d f using Nat.strong_induction_on generalizing f z with
  | _ n ih =>
    by_cases h : d f = 0
    · rw [treeLift_of_eq_zero hq d he e₀ h]
      obtain rfl := h0 f f₀ h hf₀
      exact apply_faceLift hq h₀ z
    · obtain ⟨g, k, l, hs, hd, e⟩ := exists_treeLift_eq hq d he e₀ h
      rw [e]
      refine apply_faceLift hq ?_ z
      rw [ih (d g) (by omega) g _ rfl]
      refine (mk_eq_mk_of_glued ?_).symm
      have hne : (f, k) ≠ (g, l) := by
        intro h'
        rw [(Prod.mk.inj h').1] at hd
        omega
      have := sideGlued_sideSwap hne hs (sideMidpoint_add_two k)
      rwa [sideSwap_sideMidpoint] at this

/-- The lift of a face agrees along a side with the lift of the face of smaller rank glued to it
along that side. -/
theorem treeLift_eq_of_rank (hs : SideLeTwo side)
    (hu : ∀ (f g g' : F) (k k' l l' : Fin 3), side f k = side g l → side f k' = side g' l' →
      d f = d g + 1 → d f = d g' + 1 → k = k')
    (h0 : ∀ f g, d f = 0 → d g = 0 → f = g) {f₀ : F} (hf₀ : d f₀ = 0)
    (h₀ : q e₀ = mk side f₀ centre) {f g : F} {k l : Fin 3} (hl : side f k = side g l)
    (hd : d f = d g + 1) {x : idealTriangle} (hx : (x : Fin 3 → ℝ) (k + 2) = 0) :
    treeLift hq d he e₀ f x = treeLift hq d he e₀ g (sideSwap l k x) := by
  have hne : (f, k) ≠ (g, l) := by
    intro h'
    rw [(Prod.mk.inj h').1] at hd
    omega
  obtain ⟨g', k', l', hl', hd', e⟩ := exists_treeLift_eq hq d he e₀ (f := f) (by omega)
  obtain rfl : k = k' := hu f g g' k k' l l' hl hl' hd hd'
  have hgl : (g, l) = (g', l') := by
    rcases hs (g, l) (f, k) (g', l') hl.symm hl' with h | h | h
    · exact absurd h.symm hne
    · rw [(Prod.mk.inj h).1] at hd'
      omega
    · exact h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgl
  have hmid : SideGlued side ⟨f, sideMidpoint k⟩ ⟨g, sideMidpoint l⟩ := by
    have := sideGlued_sideSwap hne hl (sideMidpoint_add_two k)
    rwa [sideSwap_sideMidpoint] at this
  have hover : q (treeLift hq d he e₀ g (sideMidpoint l)) = mk side f (sideMidpoint k) := by
    rw [apply_treeLift hq he h0 hf₀ h₀]
    exact (mk_eq_mk_of_glued hmid).symm
  refine hq.eqOn_of_comp_eqOn (isPreconnected_sideSet k)
    (g₁ := treeLift hq d he e₀ f) (g₂ := fun y => treeLift hq d he e₀ g (sideSwap l k y))
    (continuous_treeLift hq d he e₀ f).continuousOn
    ((continuous_treeLift hq d he e₀ g).comp (continuous_sideSwap l k)).continuousOn ?_
    (sideMidpoint_add_two k) ?_ hx
  · intro y hy
    simp only [Function.comp_apply]
    rw [apply_treeLift hq he h0 hf₀ h₀, apply_treeLift hq he h0 hf₀ h₀]
    exact mk_eq_mk_of_glued (sideGlued_sideSwap hne hl hy)
  · rw [sideSwap_sideMidpoint, e]
    exact faceLift_apply hq hover

end Lift

variable {d : F → ℕ} {e₀ : X}

/-- A covering map onto the glued space of a tree of triangles has a continuous section through
any given point over the centre of the root. -/
theorem exists_section_of_rank (hq : IsCoveringMap q) (hs : SideLeTwo side)
    (hd : ∀ (f g : F) (k l : Fin 3), (f, k) ≠ (g, l) → side f k = side g l →
      d f = d g + 1 ∨ d g = d f + 1)
    (hu : ∀ (f g g' : F) (k k' l l' : Fin 3), side f k = side g l → side f k' = side g' l' →
      d f = d g + 1 → d f = d g' + 1 → k = k')
    (he : ∀ f, d f ≠ 0 → ∃ (g : F) (k l : Fin 3), side f k = side g l ∧ d f = d g + 1)
    (h0 : ∀ f g, d f = 0 → d g = 0 → f = g) {f₀ : F} (hf₀ : d f₀ = 0)
    (h₀ : q e₀ = mk side f₀ centre) :
    ∃ s : IdealRealization side → X, Continuous s ∧ (∀ z, q (s z) = z) ∧
      s (mk side f₀ centre) = e₀ := by
  have hglue : ∀ p p' : (_ : F) × idealTriangle, SideGlued side p p' →
      treeLift hq d he e₀ p.1 p.2 = treeLift hq d he e₀ p'.1 p'.2 := by
    intro p p' h
    obtain ⟨k, l, hne, hl, hx, e⟩ := h.exists_eq_sideSwap
    rcases hd p.1 p'.1 k l hne hl with hr | hr
    · rw [e]
      exact treeLift_eq_of_rank hq he hs hu h0 hf₀ h₀ hl hr hx
    · obtain ⟨k', l', hne', hl', hx', e'⟩ := h.symm.exists_eq_sideSwap
      have := treeLift_eq_of_rank hq he hs hu h0 hf₀ h₀ hl' hr hx'
      rw [← e'] at this
      exact this.symm
  refine ⟨lift (treeLift hq d he e₀) hglue, continuous_lift hglue (continuous_treeLift hq d he e₀),
    fun z => ?_, ?_⟩
  · obtain ⟨f, x, rfl⟩ := exists_rep z
    exact apply_treeLift hq he h0 hf₀ h₀ f x
  · rw [lift_mk, treeLift_of_eq_zero hq d he e₀ hf₀]
    exact faceLift_apply hq h₀

/-- A tree of triangles has a triangle of rank `0`. -/
theorem exists_rank_eq_zero [Nonempty F]
    (he : ∀ f, d f ≠ 0 → ∃ (g : F) (k l : Fin 3), side f k = side g l ∧ d f = d g + 1) :
    ∃ f₀ : F, d f₀ = 0 := by
  obtain ⟨f⟩ := (inferInstance : Nonempty F)
  induction hn : d f using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases h : d f = 0
    · exact ⟨f, h⟩
    · obtain ⟨g, k, l, -, hd⟩ := he f h
      exact ih (d g) (by omega) g rfl

/-- The glued space of a tree of triangles is path-connected. -/
theorem pathConnectedSpace_of_rank [Nonempty F]
    (he : ∀ f, d f ≠ 0 → ∃ (g : F) (k l : Fin 3), side f k = side g l ∧ d f = d g + 1)
    (h0 : ∀ f g, d f = 0 → d g = 0 → f = g) : PathConnectedSpace (IdealRealization side) := by
  obtain ⟨f₀, hf₀⟩ := exists_rank_eq_zero he
  have hface : ∀ (f : F) (x y : idealTriangle), Joined (mk side f x) (mk side f y) := fun f x y =>
    ⟨(PathConnectedSpace.somePath x y).map (continuous_mk side f)⟩
  have key : ∀ (f : F) (x : idealTriangle), Joined (mk side f₀ centre) (mk side f x) := by
    intro f
    induction hn : d f using Nat.strong_induction_on generalizing f with
    | _ n ih =>
      intro x
      by_cases h : d f = 0
      · obtain rfl := h0 f f₀ h hf₀
        exact hface f _ _
      · obtain ⟨g, k, l, hs, hd⟩ := he f h
        have hne : (f, k) ≠ (g, l) := by
          intro h'
          rw [(Prod.mk.inj h').1] at hd
          omega
        have hmid : mk side f (sideMidpoint k) = mk side g (sideMidpoint l) := by
          have := sideGlued_sideSwap hne hs (sideMidpoint_add_two k)
          rw [sideSwap_sideMidpoint] at this
          exact mk_eq_mk_of_glued this
        have h1 := ih (d g) (by omega) g rfl (sideMidpoint l)
        rw [← hmid] at h1
        exact h1.trans (hface f _ _)
  refine ⟨⟨mk side f₀ centre⟩, fun a b => ?_⟩
  obtain ⟨f, x, rfl⟩ := exists_rep a
  obtain ⟨g, y, rfl⟩ := exists_rep b
  exact (key f x).symm.trans (key g y)

/-- The glued space of a tree of ideal triangles is simply connected: if no edge is a side three
times, two triangles glued along a side have ranks that differ by one, a triangle of positive rank
has exactly one side glued to a triangle of smaller rank and only one triangle has rank `0`, then
every loop of the glued space is null-homotopic. -/
theorem simplyConnectedSpace_of_rank [Nonempty F] (hs : SideLeTwo side) (d : F → ℕ)
    (hd : ∀ (f g : F) (k l : Fin 3), (f, k) ≠ (g, l) → side f k = side g l →
      d f = d g + 1 ∨ d g = d f + 1)
    (hu : ∀ (f g g' : F) (k k' l l' : Fin 3), side f k = side g l → side f k' = side g' l' →
      d f = d g + 1 → d f = d g' + 1 → k = k')
    (he : ∀ f, d f ≠ 0 → ∃ (g : F) (k l : Fin 3), side f k = side g l ∧ d f = d g + 1)
    (h0 : ∀ f g, d f = 0 → d g = 0 → f = g) : SimplyConnectedSpace (IdealRealization side) := by
  have : Fact (SideLeTwo side) := ⟨hs⟩
  have : PathConnectedSpace (IdealRealization side) := pathConnectedSpace_of_rank he h0
  have : LocallyPathConnectedSpace (IdealRealization side) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) _
  obtain ⟨U, _, q, hq, hsurj, hsc⟩ :=
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 2)
      (IdealRealization side)).exists_isCoveringMap_simplyConnectedSpace
  obtain ⟨f₀, hf₀⟩ := exists_rank_eq_zero he
  obtain ⟨e₀, h₀⟩ := hsurj (mk side f₀ centre)
  obtain ⟨s, hsc', hqs, hs₀⟩ := exists_section_of_rank hq hs hd hu he h0 hf₀ h₀
  have hsq : ∀ e : U, s (q e) = e := by
    intro e
    let γ : Path e₀ e := PathConnectedSpace.somePath e₀ e
    have h := hq.eq_of_comp_eq (g₁ := fun t => s (q (γ t))) (g₂ := γ)
      (hsc'.comp (hq.continuous.comp γ.continuous)) γ.continuous
      (funext fun t => hqs (q (γ t))) 0 (by simp [h₀, hs₀])
    simpa using congrFun h 1
  let φ : IdealRealization side ≃ₜ U :=
    { toFun := s
      invFun := q
      left_inv := hqs
      right_inv := hsq
      continuous_toFun := hsc'
      continuous_invFun := hq.continuous }
  exact φ.toHomotopyEquiv.simplyConnectedSpace

end IdealRealization

end Surface
