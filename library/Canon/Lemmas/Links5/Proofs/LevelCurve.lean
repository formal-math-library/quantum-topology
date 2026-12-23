/-
The points of nearness one half to a subcomplex in the regions of a complex.
-/
import Canon.Lemmas.Links5.Proofs.FlagLevel
import Mathlib.Analysis.Convex.PathConnected

/-!
# Level curves in a complex of flags

In a two-dimensional complex the points of nearness one half to a subcomplex make up curves. In each
triangle they are a straight segment, which goes on in the next triangle at the same vertex, and,
along an edge of the subcomplex, in the next one at the other end, and otherwise in the next one at
the same edge. The components of the curves are told by these steps.

## Main definitions

* `Links5.levelCurve`: the curves.
* `Links5.curveThrough`: the component in a triangle.

## Main results

* `Links5.apply_eq_of_mem_connectedComponentIn`: what the steps keep is kept on a component.
-/

open Set Topology

namespace Links5

variable {X : Type*} {s : Fin 3 → Equiv.Perm X} {l : X → ℕ}

/-- The points of nearness one half to a subcomplex of a surface. -/
def levelCurve (h : IsLevel s l) : Set (FlagSpace s) := {p | nearness h p = 1 / 2}

/-- The middle of the side of a triangle opposite to the vertex `i`. -/
noncomputable def sideMiddle (i : Fin 3) : stdSimplex ℝ (Fin 3) :=
  ⟨fun k => if k = i then 0 else 1 / 2, fun k => by dsimp only; split_ifs <;> norm_num, by
    fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num⟩

/-- The part of a point of a triangle on the first cells of its flag. -/
theorem initialSum_fin_three (m : ℕ) (c : stdSimplex ℝ (Fin 3)) : initialSum m c =
    (if 0 < m then c.1 0 else 0) + (if 1 < m then c.1 1 else 0) + if 2 < m then c.1 2 else 0 := by
  rw [initialSum, Finset.sum_filter, Fin.sum_univ_three]
  rfl

/-- The middle of a side is on the level one half when one of its ends is on the subcomplex. -/
theorem initialSum_sideMiddle :
    initialSum 1 (sideMiddle 1) = 1 / 2 ∧ initialSum 1 (sideMiddle 2) = 1 / 2 ∧
      initialSum 2 (sideMiddle 0) = 1 / 2 ∧ initialSum 2 (sideMiddle 1) = 1 / 2 := by
  simp [initialSum_fin_three, sideMiddle]

/-- Where the level curve meets the sides at the last vertex and the opposite side. -/
theorem eq_of_initialSum {m : ℕ} {c : stdSimplex ℝ (Fin 3)} (h : initialSum m c = 1 / 2) :
    (c.1 0 = 0 → m = 2) ∧ (c.1 2 = 0 → m = 1 ∧ c.1 0 = 1 / 2) := by
  have hs : c.1 0 + c.1 1 + c.1 2 = 1 := (Fin.sum_univ_three c.1).symm.trans c.2.2
  rw [initialSum_fin_three] at h
  match m, h with
  | 0, h => norm_num at h
  | 1, h => exact ⟨fun e => by norm_num [e] at h, fun _ => ⟨rfl, by simpa using h⟩⟩
  | 2, h => exact ⟨fun _ => rfl, fun e => by norm_num [show c.1 0 + c.1 1 = 1 by linarith] at h⟩
  | m + 3, h => norm_num [hs] at h

/-- The part of a triangle on the level one half is connected. -/
theorem isPreconnected_initialSum (m : ℕ) :
    IsPreconnected {a : stdSimplex ℝ (Fin 3) | initialSum m a = 1 / 2} := by
  refine IsInducing.subtypeVal.isPreconnected_image.1 (Convex.isPreconnected ?_)
  have : Subtype.val '' {a : stdSimplex ℝ (Fin 3) | initialSum m a = 1 / 2} =
      stdSimplex ℝ (Fin 3) ∩ {v | ∑ j with j.1 < m, v j = 1 / 2} := by
    ext v
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.2, ha⟩
    · rintro ⟨hv, hv'⟩
      exact ⟨⟨v, hv⟩, hv', rfl⟩
  rw [this]
  refine (convex_stdSimplex ℝ (Fin 3)).inter ?_
  intro v hv w hw a b ha hb hab
  simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hv hw ⊢
  rw [hv, hw, ← add_mul, hab, one_mul]

/-- The middle of a side has no part at the opposite vertex. -/
theorem sideMiddle_self (i : Fin 3) : (sideMiddle i).1 i = 0 := by simp [sideMiddle]

/-- In one triangle the level curve is connected. -/
theorem point_mem_connectedComponentIn (h : IsLevel s l) {x : X} {a b : stdSimplex ℝ (Fin 3)}
    (ha : initialSum (l x) a = 1 / 2) (hb : initialSum (l x) b = 1 / 2) :
    .point s x b ∈ connectedComponentIn (levelCurve h) (.point s x a) :=
  ((isPreconnected_initialSum (l x)).image _
    (FlagSpace.continuous_point x).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ ha) ((image_subset_iff (t := levelCurve h)).2 fun _ hc => hc)
      (mem_image_of_mem _ hb)

/-- The component of the level curve in a triangle. -/
def curveThrough (h : IsLevel s l) (x : X) : Set (FlagSpace s) :=
  connectedComponentIn (levelCurve h) (.point s x (sideMiddle 1))

/-- The level curve goes on in the next triangle at a vertex. -/
theorem curveThrough_one (h : IsLevel s l) (x : X) : curveThrough h (s 1 x) = curveThrough h x := by
  rw [curveThrough, FlagSpace.point_step (sideMiddle_self 1), curveThrough]

/-- The level curve goes on along an edge of the subcomplex. -/
theorem curveThrough_zero (h : IsLevel s l) {x : X} (hx : l x = 2) :
    curveThrough h (s 0 x) = curveThrough h x := by
  have hx' : l (s 0 x) = 2 := by
    have h₁ := h 0 1 x (by decide)
    have h₂ := h 0 2 x (by decide)
    simp only [hx, Fin.val_one, Fin.val_two] at h₁ h₂
    omega
  have key : ∀ y, l y = 2 → curveThrough h y =
      connectedComponentIn (levelCurve h) (.point s y (sideMiddle 0)) := fun y hy =>
    connectedComponentIn_eq (point_mem_connectedComponentIn h
      (by rw [hy]; exact initialSum_sideMiddle.2.2.2)
      (by rw [hy]; exact initialSum_sideMiddle.2.2.1))
  rw [key _ hx', key _ hx, FlagSpace.point_step (sideMiddle_self 0)]

/-- The level curve crosses an edge that ends on the subcomplex. -/
theorem curveThrough_two (h : IsLevel s l) {x : X} (hx : l x = 1) :
    curveThrough h (s 2 x) = curveThrough h x := by
  have hx' : l (s 2 x) = 1 := by
    have h₁ := h 2 0 x (by decide)
    have h₂ := h 2 1 x (by decide)
    simp only [hx, Fin.val_zero, Fin.val_one] at h₁ h₂
    omega
  have key : ∀ y, l y = 1 → curveThrough h y =
      connectedComponentIn (levelCurve h) (.point s y (sideMiddle 2)) := fun y hy =>
    connectedComponentIn_eq (point_mem_connectedComponentIn h
      (by rw [hy]; exact initialSum_sideMiddle.1) (by rw [hy]; exact initialSum_sideMiddle.2.1))
  rw [key _ hx', key _ hx, FlagSpace.point_step (sideMiddle_self 2)]

/-- What is kept along the level curve has one value on every component. -/
theorem apply_eq_of_mem_connectedComponentIn [Finite X] (h : IsLevel s l) {β : Type*} {F : X → β}
    (hF₀ : ∀ x, l x = 2 → F (s 0 x) = F x) (hF₁ : ∀ x, F (s 1 x) = F x)
    (hF₂ : ∀ x, l x = 1 → F (s 2 x) = F x) {x y : X} {a b : stdSimplex ℝ (Fin 3)}
    (hy : .point s y b ∈ connectedComponentIn (levelCurve h) (.point s x a)) : F y = F x := by
  classical
  let A : (X → Prop) → Set (FlagSpace s) := fun P =>
    ⋃ z ∈ {z | P z}, FlagSpace.point s z '' {a | initialSum (l z) a = 1 / 2}
  have hA : ∀ P, IsClosed (A P) := fun P => (toFinite _).isClosed_biUnion fun z _ =>
    ((isClosed_eq (continuous_initialSum _) continuous_const).isCompact.image
      (FlagSpace.continuous_point z)).isClosed
  have hcover : levelCurve h ⊆ A (fun z => F z = F x) ∪ A fun z => F z ≠ F x := fun p hp => by
    obtain ⟨z, c, rfl⟩ := FlagSpace.exists_point p
    by_cases hz : F z = F x
    · exact .inl (mem_biUnion (x := z) hz (mem_image_of_mem _ hp))
    · exact .inr (mem_biUnion (x := z) hz (mem_image_of_mem _ hp))
  -- a point on the curve has one value
  have hone : ∀ {z w c d}, initialSum (l z) c = 1 / 2 → .point s z c = FlagSpace.point s w d →
      F z = F w := fun {z w c d} hc e => by
    obtain ⟨rfl, hzw⟩ := FlagSpace.point_eq_point_iff.1 e
    have key := hzw.apply_eq (f := fun y => if initialSum (l y) c = 1 / 2 then some (F y) else none)
      fun i hi y => by
        have e : initialSum (l (s i y)) c = initialSum (l y) c :=
          congrArg (nearness h) (FlagSpace.point_step hi y)
        rw [e]
        split_ifs with hy
        · match i, hi with
          | 0, hi => rw [hF₀ y ((eq_of_initialSum hy).1 hi)]
          | 1, _ => rw [hF₁]
          | 2, hi => rw [hF₂ y ((eq_of_initialSum hy).2 hi).1]
        · rfl
    have hd : initialSum (l w) c = 1 / 2 := (congrArg (nearness h) e).symm.trans hc
    simpa [hc, hd] using key
  have hx : .point s x a ∈ levelCurve h := by
    by_contra hx
    rw [connectedComponentIn_eq_empty hx] at hy
    exact hy
  have hsub := connectedComponentIn_subset (levelCurve h) (.point s x a)
  have hdis : connectedComponentIn (levelCurve h) (.point s x a) ∩
      (A (fun z => F z = F x) ∩ A fun z => F z ≠ F x) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro p ⟨-, hp, hp'⟩
    obtain ⟨z, hz, c, hc, rfl⟩ := mem_iUnion₂.1 hp
    obtain ⟨w, hw, d, hd, e⟩ := mem_iUnion₂.1 hp'
    exact hw ((hone hd e).trans hz)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    (hA _) (hA _) (hsub.trans hcover) hdis with hC | hC
  · obtain ⟨z, hz, c, hc, e⟩ := mem_iUnion₂.1 (hC hy)
    exact (hone hc e).symm.trans hz
  · obtain ⟨z, hz, c, hc, e⟩ := mem_iUnion₂.1 (hC (mem_connectedComponentIn hx))
    exact absurd (hone hc e) hz

end Links5
