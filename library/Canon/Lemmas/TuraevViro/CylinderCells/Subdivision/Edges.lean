/-
The edges of a combinatorial 3-manifold with cut edges.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.Faces
import Canon.Lemmas.TuraevViro.CylinderCells.VertexCount

/-!
# The edges of a combinatorial 3-manifold with cut edges

When edges of a combinatorial 3-manifold are cut in two by new vertices, the edges that are not cut
are edges of the new manifold, and every cut edge gives two. When one edge in the interior is cut,
there is one more vertex in the interior.

## Main results

* `TuraevViro.CombinatorialThreeManifold.IsSubdivision.edgeOf_eq_iff`: when two darts lie on one
  edge of the new manifold.
* `TuraevViro.CombinatorialThreeManifold.IsSubdivision.exists_edgeEquiv`: the edges of the new
  manifold when one edge is cut.
* `TuraevViro.CombinatorialThreeManifold.IsSubdivision.twiceVertexNumber_eq`: the vertex number.
-/

namespace TuraevViro.CombinatorialThreeManifold.IsSubdivision

open Function Relation

variable {M M' : CombinatorialThreeManifold} {σ : M'.Cell ≃ M.Cell}
  {ι : ∀ p, M'.Dart p → M.Dart (σ p)} (h : M.IsSubdivision M' σ ι)
include h

/-- Darts that run along one edge in the same direction start on one edge of the subdivision. -/
theorem edgeOf_eq_of_eqvGen {x y : Σ p, M'.Dart p}
    (hxy : EqvGen M'.toCellGluing.SameDirection x y) :
    M.toCellGluing.edgeOf (Sigma.map σ ι x) = M.toCellGluing.edgeOf (Sigma.map σ ι y) := by
  induction hxy with
  | rel x y hxy =>
    obtain ⟨hx, rfl⟩ := hxy
    rw [← M.edgeOf_flip (Sigma.map σ ι (M'.toCellGluing.flip (M'.glue x))), ← h.glue_apply hx,
      M.edgeOf_glue ((h.isInterior_iff x).2 hx)]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A dart and the other dart of its edge run along a cut edge at the same time. -/
theorem flip_flip_mem_iff (x : Σ p, M'.Dart p) :
    M.toCellGluing.flip (Sigma.map σ ι (M'.toCellGluing.flip x)) ∈ Set.range (Sigma.map σ ι) ↔
      M.toCellGluing.flip (Sigma.map σ ι x) ∈ Set.range (Sigma.map σ ι) := by
  have key : ∀ x, M.toCellGluing.flip (Sigma.map σ ι x) ∈ Set.range (Sigma.map σ ι) →
      M.toCellGluing.flip (Sigma.map σ ι (M'.toCellGluing.flip x)) ∈
        Set.range (Sigma.map σ ι) := fun x hx => by
    rw [← h.flip_apply hx, M.flip_flip']
    exact ⟨x, rfl⟩
  refine ⟨fun hx => ?_, key x⟩
  have := key _ hx
  rwa [M'.flip_flip'] at this

/-- A dart and the side glued to it run along a cut edge at the same time. -/
theorem flip_glue_mem_iff {x : Σ p, M'.Dart p} (hx : M'.toCellGluing.IsInterior x) :
    M.toCellGluing.flip (Sigma.map σ ι (M'.glue x)) ∈ Set.range (Sigma.map σ ι) ↔
      M.toCellGluing.flip (Sigma.map σ ι x) ∈ Set.range (Sigma.map σ ι) := by
  refine ⟨fun hx' => ?_, h.flip_mem_range_glue hx⟩
  have hi : M'.toCellGluing.IsInterior (M'.glue x) := fun h' =>
    hx (by rwa [M'.glue_glue, eq_comm] at h')
  have := h.flip_mem_range_glue hi hx'
  rwa [M'.glue_glue] at this

/-- **When two darts start on one edge of the subdivision**: when they run along one edge and, if
this edge is cut, in the same direction. -/
theorem edgeOf_eq_iff (o' : M'.EdgeOrientation) (x y : Σ p, M'.Dart p) :
    M.toCellGluing.edgeOf (Sigma.map σ ι x) = M.toCellGluing.edgeOf (Sigma.map σ ι y) ↔
      M'.toCellGluing.edgeOf x = M'.toCellGluing.edgeOf y ∧
        (M.toCellGluing.flip (Sigma.map σ ι x) ∉ Set.range (Sigma.map σ ι) → o'.1 x = o'.1 y) := by
  classical
  constructor
  · let lam : (Σ p, M'.Dart p) → M'.toCellGluing.MEdge × Option Bool := fun x =>
      (M'.toCellGluing.edgeOf x,
        if M.toCellGluing.flip (Sigma.map σ ι x) ∈ Set.range (Sigma.map σ ι) then none
        else some (o'.1 x))
    let Lam : (Σ p, M.Dart p) → M'.toCellGluing.MEdge × Option Bool := fun u =>
      if hu : u ∈ Set.range (Sigma.map σ ι) then lam hu.choose else lam (h.flip_mem hu).choose
    have h₁ : ∀ x, Lam (Sigma.map σ ι x) = lam x := fun x => by
      have hx : Sigma.map σ ι x ∈ Set.range (Sigma.map σ ι) := ⟨x, rfl⟩
      simp only [Lam, hx, dite_true, h.injective hx.choose_spec]
    have h₂ : ∀ x, Lam (M.toCellGluing.flip (Sigma.map σ ι x)) = lam x := fun x => by
      by_cases hx : M.toCellGluing.flip (Sigma.map σ ι x) ∈ Set.range (Sigma.map σ ι)
      · rw [h.flip_apply hx, h₁]
        simp only [lam, M'.edgeOf_flip, hx, (h.flip_flip_mem_iff x).2 hx, if_true]
      · simp only [Lam, hx, dite_false,
          h.injective ((h.flip_mem hx).choose_spec.trans (M.flip_flip' _))]
    have h₃ : ∀ u, Lam (M.toCellGluing.flip u) = Lam u := fun u => by
      by_cases hu : u ∈ Set.range (Sigma.map σ ι)
      · obtain ⟨x, rfl⟩ := hu
        rw [h₁, h₂]
      · obtain ⟨x, hx⟩ := h.flip_mem hu
        rw [← hx, h₁, ← h₂, hx, M.flip_flip']
    have h₄ : ∀ u, M.toCellGluing.IsInterior u → Lam (M.glue u) = Lam u := fun u hu => by
      by_cases hu' : u ∈ Set.range (Sigma.map σ ι)
      · obtain ⟨x, rfl⟩ := hu'
        have hx := (h.isInterior_iff x).1 hu
        rw [h.glue_apply hx, h₂, h₁]
        simp only [lam, M'.edgeOf_flip, M'.edgeOf_glue hx, h.flip_flip_mem_iff,
          h.flip_glue_mem_iff hx, o'.2.1, o'.2.2 x hx, Bool.not_not]
      · obtain ⟨x, hx, rfl⟩ := h.exists_eq_flip hu' hu
        rw [h.glue_flip x hx, h₁, h₂]
        simp only [lam, M'.edgeOf_flip, M'.edgeOf_glue hx, h.flip_flip_mem_iff,
          h.flip_glue_mem_iff hx, o'.2.1, o'.2.2 x hx]
    have h₅ : ∀ {u v}, EqvGen M.toCellGluing.SameDirection u v → Lam u = Lam v := fun huv => by
      induction huv with
      | rel u v huv =>
        obtain ⟨hu, rfl⟩ := huv
        rw [h₃, h₄ u hu]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    intro hxy
    have hL : lam x = lam y := by
      rw [← h₁, ← h₁]
      rcases M.eqvGen_or_of_edgeOf_eq hxy with h' | h'
      · exact h₅ h'
      · exact (h₅ h').trans (h₃ _)
    refine ⟨congrArg Prod.fst hL, fun hx => ?_⟩
    have hL' := congrArg Prod.snd hL
    simp only [lam, hx, if_false] at hL'
    split_ifs at hL'
    exact Option.some_injective _ hL'
  · rintro ⟨hxy, ho⟩
    rcases M'.eqvGen_or_of_edgeOf_eq hxy with h' | h'
    · exact h.edgeOf_eq_of_eqvGen h'
    · by_cases hx : M.toCellGluing.flip (Sigma.map σ ι x) ∈ Set.range (Sigma.map σ ι)
      · rw [← M.edgeOf_flip (Sigma.map σ ι x), h.flip_apply hx]
        refine h.edgeOf_eq_of_eqvGen ?_
        have := M'.eqvGen_flip h'
        rwa [M'.flip_flip'] at this
      · have := o'.eq_of_eqvGen h'
        rw [ho hx, o'.2.1] at this
        exact absurd this.symm (Bool.not_ne_self _)

/-- Every edge of the subdivision has a dart that starts at an old vertex. -/
theorem exists_edgeOf_eq (e : M.toCellGluing.MEdge) :
    ∃ x, M.toCellGluing.edgeOf (Sigma.map σ ι x) = e := by
  obtain ⟨⟨p, e⟩, rfl⟩ := Quot.exists_rep e
  obtain ⟨d, rfl⟩ := (M.sphere p).edge_surjective e
  by_cases hd : (⟨p, d⟩ : Σ p, M.Dart p) ∈ Set.range (Sigma.map σ ι)
  · obtain ⟨x, hx⟩ := hd
    exact ⟨x, congrArg M.toCellGluing.edgeOf hx⟩
  · obtain ⟨x, hx⟩ := h.flip_mem hd
    exact ⟨x, (congrArg M.toCellGluing.edgeOf hx).trans (M.edgeOf_flip _)⟩

/-- **The edges when one edge is cut**: the other edges, and two halves, each with one of the two
directions in which the edge leaves its ends. -/
theorem exists_edgeEquiv (o' : M'.EdgeOrientation) {e₀ : M'.toCellGluing.MEdge}
    (hc : ∀ x, M.toCellGluing.flip (Sigma.map σ ι x) ∉ Set.range (Sigma.map σ ι) ↔
      M'.toCellGluing.edgeOf x = e₀) :
    ∃ ψ : {e // e ≠ e₀} ⊕ Bool ≃ M.toCellGluing.MEdge,
      (∀ x hx, ψ (.inl ⟨M'.toCellGluing.edgeOf x, hx⟩) = M.toCellGluing.edgeOf (Sigma.map σ ι x)) ∧
        ∀ x, M'.toCellGluing.edgeOf x = e₀ →
          ψ (.inr (o'.1 x)) = M.toCellGluing.edgeOf (Sigma.map σ ι x) := by
  have hrep : ∀ e : M'.toCellGluing.MEdge, ∀ b, ∃ x, M'.toCellGluing.edgeOf x = e ∧ o'.1 x = b := by
    intro e b
    obtain ⟨⟨p, e⟩, rfl⟩ := Quot.exists_rep e
    obtain ⟨d, rfl⟩ := (M'.sphere p).edge_surjective e
    by_cases hd : o'.1 ⟨p, d⟩ = b
    · exact ⟨⟨p, d⟩, rfl, hd⟩
    · exact ⟨M'.toCellGluing.flip ⟨p, d⟩, M'.edgeOf_flip _,
        (o'.2.1 _).trans (Bool.not_eq_eq_eq_not.2 (Bool.eq_not.2 hd))⟩
  choose r hr ho using hrep
  let g : {e // e ≠ e₀} ⊕ Bool → M.toCellGluing.MEdge :=
    Sum.elim (fun e => M.toCellGluing.edgeOf (Sigma.map σ ι (r e.1 true)))
      fun b => M.toCellGluing.edgeOf (Sigma.map σ ι (r e₀ b))
  have h₁ : ∀ x hx, g (.inl ⟨M'.toCellGluing.edgeOf x, hx⟩) =
      M.toCellGluing.edgeOf (Sigma.map σ ι x) := fun x hx =>
    (h.edgeOf_eq_iff o' _ _).2 ⟨hr _ _, fun h' => absurd ((hr _ _).symm.trans ((hc _).1 h')) hx⟩
  have h₂ : ∀ x, M'.toCellGluing.edgeOf x = e₀ →
      g (.inr (o'.1 x)) = M.toCellGluing.edgeOf (Sigma.map σ ι x) := fun x hx =>
    (h.edgeOf_eq_iff o' _ _).2 ⟨(hr _ _).trans hx.symm, fun _ => ho _ _⟩
  refine ⟨Equiv.ofBijective g ⟨?_, fun e => ?_⟩, h₁, h₂⟩
  · rintro (⟨a, ha⟩ | a) (⟨b, hb⟩ | b) hab
    · have := ((h.edgeOf_eq_iff o' _ _).1 hab).1
      rw [hr, hr] at this
      exact congrArg _ (Subtype.ext this)
    · have := ((h.edgeOf_eq_iff o' _ _).1 hab).1
      rw [hr, hr] at this
      exact absurd this ha
    · have := ((h.edgeOf_eq_iff o' _ _).1 hab).1
      rw [hr, hr] at this
      exact absurd this.symm hb
    · have := ((h.edgeOf_eq_iff o' _ _).1 hab).2 ((hc _).2 (hr _ _))
      rw [ho, ho] at this
      exact congrArg _ this
  · obtain ⟨x, rfl⟩ := h.exists_edgeOf_eq e
    by_cases hx : M'.toCellGluing.edgeOf x = e₀
    · exact ⟨_, h₂ x hx⟩
    · exact ⟨_, h₁ x hx⟩

/-- The free sides when an edge in the interior is cut are the old ones. -/
theorem card_freeDart {e₀ : M'.toCellGluing.MEdge}
    (hc : ∀ x, M.toCellGluing.flip (Sigma.map σ ι x) ∉ Set.range (Sigma.map σ ι) ↔
      M'.toCellGluing.edgeOf x = e₀) (he₀ : ¬ M'.toCellGluing.IsBoundaryEdge e₀) :
    Nat.card M.FreeDart = Nat.card M'.FreeDart := by
  refine (Nat.card_congr (Equiv.ofBijective (fun x : M'.FreeDart =>
    (⟨Sigma.map σ ι x.1, mt (h.isInterior_iff _).1 x.2⟩ : M.FreeDart)) ⟨fun x y hxy =>
      Subtype.ext (h.injective (congrArg Subtype.val hxy)), fun ⟨y, hy⟩ => ?_⟩)).symm
  by_cases hy' : y ∈ Set.range (Sigma.map σ ι)
  · obtain ⟨x, rfl⟩ := hy'
    exact ⟨⟨x, mt (h.isInterior_iff _).2 hy⟩, rfl⟩
  · obtain ⟨x, hx⟩ := h.flip_mem hy'
    have hy₁ : y = M.toCellGluing.flip (Sigma.map σ ι x) := by rw [hx, M.flip_flip']
    refine absurd ⟨M'.toCellGluing.flip x, fun hi => hy ?_, ?_⟩ he₀
    · rw [hy₁, ← M'.flip_flip' x, ← h.step_symm_apply_step, M.isInterior_step_symm,
        h.isInterior_iff, M'.isInterior_step]
      exact hi
    · rw [M'.edgeOf_flip]
      exact (hc x).1 (hy₁ ▸ hy')

/-- **The vertex number when an edge in the interior is cut**: there is one more vertex in the
interior. -/
theorem twiceVertexNumber_eq {e₀ : M'.toCellGluing.MEdge}
    (hc : ∀ x, M.toCellGluing.flip (Sigma.map σ ι x) ∉ Set.range (Sigma.map σ ι) ↔
      M'.toCellGluing.edgeOf x = e₀) (he₀ : ¬ M'.toCellGluing.IsBoundaryEdge e₀) :
    M.twiceVertexNumber = M'.twiceVertexNumber + 2 := by
  obtain ⟨o'⟩ := M'.nonempty_edgeOrientation
  obtain ⟨b'⟩ := M'.nonempty_firstSides
  obtain ⟨ψ, -⟩ := h.exists_edgeEquiv o' hc
  have h₁ := M.two_mul_twiceVertexNumber_add
  have h₂ := M'.two_mul_twiceVertexNumber_add
  have h₃ := Nat.card_congr (h.faceEquiv b')
  have h₄ := Nat.card_congr σ
  have h₅ := Nat.card_congr ψ
  have h₆ : 1 + Nat.card {e // e ≠ e₀} = Nat.card M'.toCellGluing.MEdge := by
    classical
    rw [← Nat.card_congr (Equiv.sumCompl (· = e₀)), Nat.card_sum,
      Nat.card_unique (α := {e // e = e₀})]
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h₅
  rw [h.card_freeDart hc he₀] at h₁
  omega

end TuraevViro.CombinatorialThreeManifold.IsSubdivision
