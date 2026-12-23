/-
The sides of a product over the patched surface agree where its parts meet.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlagLifts
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.LabelList
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.PatchBits

/-!
# Coherence of the sides

A point seen in two discs is inside one of them, with one lift, or on the boundary of both.  In
either case the bits of the flags and of the corners with weight differ by the shift of the flags.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.cornerBit`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.SplitForests.xor_cornerBits_eq_shift`,
  `isClosed_sidePart`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

open Classical in
/-- The bit of the corner of a triangle over a vertex, no bit over the inner vertices. -/
def cornerBit {W G N : Type*} (π : W → G) (b : W → Bool) (ρ : Finset (Option W ⊕ W))
    (v : (N × Option W) ⊕ G) : Bool :=
  if h : ∃ a, Sum.inr a ∈ ρ ∧ v = Sum.inr (π a) then b h.choose else false

namespace FlagSurface

variable {Φ : Type} {B : FlagSurface Φ} (S : B.SplitForests)

namespace SplitForests

variable [DecidableEq B.Point]

/-- A point with weight on a triangle at a flag is at it. -/
theorem isAt_of_ne_zero [Fintype B.Point] {t : Bool × B.Component} {φ : Φ}
    (hφ : B.componentOf φ = t.2) {σ : Finset B.Point} (hσ : σ ∈ S.kindTriangles t.1 φ)
    {u : B.Point → ℝ} (hu : u ∈ weightsOn σ) {w : B.Point} (hw : u w ≠ 0) : S.IsAt t φ w :=
  ⟨hφ, σ, hσ, by_contra fun h => hw (hu.2.2 w h)⟩

variable [Fintype B.Point] [Fintype B.Spot] [DecidableEq B.Spot]
  [DecidableEq (Bool × B.Component)]

/-- **The bits at a point seen in two discs differ by the shift.** -/
theorem xor_bits_eq_shift {n : ℕ} {L : ProductLabels B n}
    {l : Bool × B.Component → List B.Point} {P : Set B.Spot}
    (hpw : IsPatchwork Prod.fst S.treeTriangles l P)
    {pos : B.Spot → B.Spot → ℝ} {place : Bool × B.Component → B.Point → B.Point → ℝ}
    (hp : IsPlacing Prod.fst l P pos place)
    {f : Bool × B.Component → (B.Point → ℝ) → Option B.Point ⊕ B.Point → ℝ}
    (hf : ∀ t, BijOn (f t) (trianglesSpace (S.treeTriangles t))
      (trianglesSpace ↑(ringTriangles (corners Prod.fst l P t))))
    (hfb : ∀ t, EqOn (f t)
      (fun x => Sum.elim (0 : Option B.Point → ℝ) (Fintype.linearCombination ℝ (place t) x))
      (trianglesSpace (closedEdges (l t))))
    {o : Bool → Φ → Bool} {β : Bool × B.Component → B.Point → Bool}
    (hbit : ∀ t t' φ φ' w w', S.IsAt t φ w → S.IsAt t' φ' w' → w.1 = w'.1 →
      xor (xor (o t.1 φ) (β t w)) (xor (o t'.1 φ') (β t' w')) = L.shift φ φ')
    {t t' : Bool × B.Component} {φ φ' : Φ} {σ σ' : Finset B.Point}
    (hφ : B.componentOf φ = t.2) (hσ : σ ∈ S.kindTriangles t.1 φ)
    (hφ' : B.componentOf φ' = t'.2) (hσ' : σ' ∈ S.kindTriangles t'.1 φ')
    {u u' : B.Point → ℝ} (hu : u ∈ weightsOn σ) (hu' : u' ∈ weightsOn σ')
    (huu : pushWeights Prod.fst u = pushWeights Prod.fst u')
    (he : pushWeights (ringEmb Prod.fst t) (f t u) =
      pushWeights (ringEmb Prod.fst t') (f t' u')) :
    ((∃ a, f t u (.inl a) ≠ 0) → xor (o t.1 φ) (o t'.1 φ') = L.shift φ φ') ∧
      ∀ a a', f t u (.inr a) ≠ 0 → f t' u' (.inr a') ≠ 0 → a.1 = a'.1 →
        xor (xor (o t.1 φ) (β t a)) (xor (o t'.1 φ') (β t' a')) = L.shift φ φ' := by
  classical
  have hg := hpw.glued
  have hK : u ∈ trianglesSpace (S.treeTriangles t) :=
    mem_biUnion (S.mem_treeTriangles.2 ⟨φ, hφ, hσ⟩) hu
  have hK' : u' ∈ trianglesSpace (S.treeTriangles t') :=
    mem_biUnion (S.mem_treeTriangles.2 ⟨φ', hφ', hσ'⟩) hu'
  have hne : ∀ t, ∀ e ∈ sidesFrom (corners Prod.fst l P t ++ (corners Prod.fst l P t).take 1),
      e.1.1 ≠ e.2.1 := fun t e he => hg.corners_ne ⟨e, he, rfl⟩
  -- inside one disc there is one lift
  have hone : (∃ a, f t u (.inl a) ≠ 0) → t' = t ∧ u' = u := by
    rintro ⟨a, ha⟩
    have h1 := congrFun he (.inl (t, a))
    rw [push_ringEmb_inl] at h1
    obtain rfl : t' = t := by
      by_contra hne'
      rw [push_ringEmb_inl_ne (fun e => hne' e.symm)] at h1
      exact ha h1
    exact ⟨rfl, ((hf t').injOn hK hK' (eq_of_push_ringEmb
      (IsGluedLists.nodup_corners hg.nodup t') (hne t') ((hf t').mapsTo hK)
      ((hf t').mapsTo hK') ⟨a, ha⟩ he)).symm⟩
  have hsame : (∃ a, f t u (.inl a) ≠ 0) → xor (o t.1 φ) (o t'.1 φ') = L.shift φ φ' := by
    intro hin
    obtain ⟨rfl, rfl⟩ := hone hin
    obtain ⟨w, hw⟩ : ∃ w, u' w ≠ 0 := by
      by_contra! h
      simpa [h] using hu.2.1
    have := hbit t' t' φ φ' w w (S.isAt_of_ne_zero hφ hσ hu hw)
      (S.isAt_of_ne_zero hφ' hσ' hu' hw) rfl
    revert this
    cases o t'.1 φ <;> cases o t'.1 φ' <;> cases β t' w <;> simp
  refine ⟨hsame, fun a a' ha ha' haa => ?_⟩
  by_cases hin : ∃ a, f t u (.inl a) ≠ 0
  · -- one lift, one corner
    have h1 := hsame hin
    obtain ⟨rfl, rfl⟩ := hone hin
    obtain ⟨ρ, hρ, hvρ⟩ := mem_iUnion₂.1 ((hf t').mapsTo hK)
    have hmem : ∀ b, f t' u' b ≠ 0 → b ∈ ρ := fun b hb => by_contra fun h => hb (hvρ.2.2 b h)
    obtain rfl : a = a' := Sum.inr_injective
      (injOn_ringEmb (hne t') t' hρ (hmem _ ha) (hmem _ ha') (by simp [ringEmb, haa]))
    revert h1
    cases o t'.1 φ <;> cases o t'.1 φ' <;> cases β t' a <;> simp
  -- on the boundary of both
  push Not at hin
  have hin' : ∀ b, f t' u' (.inl b) = 0 := fun b => by
    have h1 := congrFun he (.inl (t', b))
    rw [push_ringEmb_inl] at h1
    rw [← h1]
    by_cases ht : t' = t
    · subst ht; rw [push_ringEmb_inl, hin]
    · exact push_ringEmb_inl_ne ht _ _
  have hbdy : ∀ {t : Bool × B.Component} {u : B.Point → ℝ},
      u ∈ trianglesSpace (S.treeTriangles t) → (∀ b, f t u (.inl b) = 0) →
        u ∈ trianglesSpace (closedEdges (l t)) := by
    intro t u hu h0
    obtain ⟨y, hy, hvy⟩ := exists_closedEdges_of_inner_eq_zero ((hf t).mapsTo hu) h0
    obtain ⟨x, hx, rfl⟩ := (hg.bijOn_place hp t).surjOn hy
    have hxK : x ∈ trianglesSpace (S.treeTriangles t) := by
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
      obtain ⟨τ, hτ, hcτ⟩ := hpw.edge t c hc
      exact IsPolygonChart.weightsOn_subset hcτ hτ hxc
    exact (hf t).injOn hxK hu ((hfb t hx).trans hvy.symm) ▸ hx
  have hx := hbdy hK hin
  have hx' := hbdy hK' hin'
  rw [hfb t hx] at ha
  rw [hfb t' hx'] at ha'
  have hat : ∀ {t a b}, s(a, b) ∈ cyclicSides (l t) → ∃ χ, S.IsAt t χ a ∧ S.IsAt t χ b := by
    rintro t a b ⟨p, hp, hab⟩
    obtain ⟨τ, hτ, hsub⟩ := hpw.edge t _ ⟨p, hp, rfl⟩
    obtain ⟨χ, hχ, hτ⟩ := S.mem_treeTriangles.1 hτ
    rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨χ, ⟨hχ, τ, hτ, hsub (by simp)⟩, ⟨hχ, τ, hτ, hsub (by simp)⟩⟩,
      ⟨χ, ⟨hχ, τ, hτ, hsub (by simp)⟩, ⟨hχ, τ, hτ, hsub (by simp)⟩⟩]
  obtain ⟨w, w', hw, hw', hww, hxor⟩ := hg.exists_xor_eq hp (β := β)
    (fun t t' a b a' b' hs hs' e e' => by
      obtain ⟨χ, ha, hb⟩ := hat hs
      obtain ⟨χ', ha', hb'⟩ := hat hs'
      have h1 := hbit _ _ _ _ _ _ ha ha' e
      have h2 := hbit _ _ _ _ _ _ hb hb' e'
      revert h1 h2
      cases o t.1 χ <;> cases o t'.1 χ' <;> cases β t a <;> cases β t b <;> cases β t' a' <;>
        cases β t' b' <;> simp)
    hx hx' huu (b := a) (b' := a') ha ha' haa
  have h1 := hbit t t' φ φ' w w' (S.isAt_of_ne_zero hφ hσ hu hw)
    (S.isAt_of_ne_zero hφ' hσ' hu' hw') hww
  revert h1 hxor
  cases o t.1 φ <;> cases o t'.1 φ' <;> cases β t a <;> cases β t' a' <;> cases β t w <;>
    cases β t' w' <;> simp

/-- **Over a vertex with weight the sides differ by the shift.** -/
theorem xor_cornerBits_eq_shift {n : ℕ} {L : ProductLabels B n}
    {l : Bool × B.Component → List B.Point} {P : Set B.Spot}
    (hpw : IsPatchwork Prod.fst S.treeTriangles l P)
    {pos : B.Spot → B.Spot → ℝ} {place : Bool × B.Component → B.Point → B.Point → ℝ}
    (hp : IsPlacing Prod.fst l P pos place)
    {f : Bool × B.Component → (B.Point → ℝ) → Option B.Point ⊕ B.Point → ℝ}
    (hf : ∀ t, BijOn (f t) (trianglesSpace (S.treeTriangles t))
      (trianglesSpace ↑(ringTriangles (corners Prod.fst l P t))))
    (hfb : ∀ t, EqOn (f t)
      (fun x => Sum.elim (0 : Option B.Point → ℝ) (Fintype.linearCombination ℝ (place t) x))
      (trianglesSpace (closedEdges (l t))))
    {o : Bool → Φ → Bool} {β : Bool × B.Component → B.Point → Bool}
    (hbit : ∀ t t' φ φ' w w', S.IsAt t φ w → S.IsAt t' φ' w' → w.1 = w'.1 →
      xor (xor (o t.1 φ) (β t w)) (xor (o t'.1 φ') (β t' w')) = L.shift φ φ')
    {t t' : Bool × B.Component} {φ φ' : Φ} {σ σ' : Finset B.Point}
    (hφ : B.componentOf φ = t.2) (hσ : σ ∈ S.kindTriangles t.1 φ)
    (hφ' : B.componentOf φ' = t'.2) (hσ' : σ' ∈ S.kindTriangles t'.1 φ')
    {u u' : B.Point → ℝ} (hu : u ∈ weightsOn σ) (hu' : u' ∈ weightsOn σ')
    {ρ ρ' : Finset (Option B.Point ⊕ B.Point)}
    (hρ : ρ ∈ ringTriangles (corners Prod.fst l P t))
    (hρ' : ρ' ∈ ringTriangles (corners Prod.fst l P t'))
    (hfu : f t u ∈ weightsOn ρ) (hfu' : f t' u' ∈ weightsOn ρ')
    (huu : pushWeights Prod.fst u = pushWeights Prod.fst u')
    (he : pushWeights (ringEmb Prod.fst t) (f t u) =
      pushWeights (ringEmb Prod.fst t') (f t' u'))
    {v : ((Bool × B.Component) × Option B.Point) ⊕ B.Spot}
    (hv : pushWeights (ringEmb Prod.fst t) (f t u) v ≠ 0) :
    xor (xor (o t.1 φ) (cornerBit Prod.fst (β t) ρ v))
      (xor (o t'.1 φ') (cornerBit Prod.fst (β t') ρ' v)) = L.shift φ φ' := by
  classical
  obtain ⟨hin, hout⟩ :=
    S.xor_bits_eq_shift hpw hp hf hfb hbit hφ hσ hφ' hσ' hu hu' huu he
  have hend : ∀ {t : Bool × B.Component} {ρ : Finset (Option B.Point ⊕ B.Point)}
      (_ : ρ ∈ ringTriangles (corners Prod.fst l P t)) {a : B.Point}, Sum.inr a ∈ ρ →
        v = Sum.inr a.1 → cornerBit Prod.fst (β t) ρ v = β t a := fun {t ρ} hρ {a} ha hva => by
    have hex : ∃ a, Sum.inr a ∈ ρ ∧ v = Sum.inr a.1 := ⟨a, ha, hva⟩
    simp only [cornerBit, dif_pos hex]
    refine congrArg _ (Sum.inr_injective (injOn_ringEmb
      (fun e he => hpw.glued.corners_ne ⟨e, he, rfl⟩) t hρ hex.choose_spec.1 ha ?_))
    simpa [ringEmb] using hex.choose_spec.2.symm.trans hva
  obtain ⟨b, hb, hfb'⟩ := exists_of_pushWeights_ne_zero _ hv
  obtain ⟨b', hb', hfb''⟩ := exists_of_pushWeights_ne_zero _ (he ▸ hv)
  rcases b with q | a <;> rcases b' with q' | a' <;> simp [ringEmb] at hb hb'
  · have hno : ∀ {β : B.Point → Bool} {ρ}, cornerBit Prod.fst β ρ v = false := fun {β ρ} => by
      refine dif_neg fun ⟨a, _, ha⟩ => ?_
      rw [← hb] at ha
      cases ha
    rw [hno, hno, Bool.xor_false, Bool.xor_false]
    exact hin ⟨q, hfb'⟩
  · rw [← hb] at hb'; cases hb'
  · rw [← hb] at hb'; cases hb'
  · rw [hend hρ (by_contra fun h => hfb' (hfu.2.2 _ h)) hb.symm,
      hend hρ' (by_contra fun h => hfb'' (hfu'.2.2 _ h)) hb'.symm]
    exact hout a a' hfb' hfb'' (Sum.inr_injective (hb.trans hb'.symm))

omit [DecidableEq (Bool × B.Component)] in
/-- **The part of a flag over a triangle of a disc is closed.** -/
theorem isClosed_sidePart [Finite Φ] [Fintype B.CellPoint] [DecidableEq B.CellPoint]
    {t : Bool × B.Component} {φ : Φ} (hφ : B.componentOf φ = t.2)
    {f : (B.Point → ℝ) → Option B.Point ⊕ B.Point → ℝ}
    (hf : ContinuousOn f (trianglesSpace (S.treeTriangles t)))
    (ρ : Finset (Option B.Point ⊕ B.Point)) :
    IsClosed (⋃ σ ∈ S.kindTriangles t.1 φ,
      (fun u => B.spotMap (pushWeights Prod.fst u)) '' (weightsOn σ ∩ f ⁻¹' weightsOn ρ)) := by
  refine (Set.toFinite _).isClosed_biUnion fun σ hσ => IsCompact.isClosed ?_
  refine ((isCompact_weightsOn σ).of_isClosed_subset ?_ inter_subset_left).image
    (B.spotMap.comp (pushWeights Prod.fst)).continuous_of_finiteDimensional
  refine (hf.mono fun u hu => ?_).preimage_isClosed_of_isClosed
    (isClosed_weightsOn σ) (isClosed_weightsOn _)
  exact mem_biUnion (S.mem_treeTriangles.2 ⟨φ, hφ, hσ⟩) hu

end SplitForests

end FlagSurface

end LowDimensionalTopology.Tower.Bundle
