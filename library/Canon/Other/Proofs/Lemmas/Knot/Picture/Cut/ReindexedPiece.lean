import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Existence
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RefinedCut
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ReindexedCut

/-!
# The holes of a piece in another order

Two pieces in one region whose holes are listed in different orders differ by a reindexing, and so
do cuts along them given by places.

## Main results

* `Link.IsPiece.exists_reindexing`, `Link.IsPiece.isReindexing`
-/

noncomputable section

open Set Function Sum Relation

namespace Canon.Link

variable {L : Link} {d d₁ : ℕ} {k : Fin d → ℕ} {l : ℕ} {R : PictureRegion d} {A : ArcCode k l}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))} {π : Fin d₁ ≃ Fin d}
  {A₁ : ArcCode (fun i => k (π i)) l}
  {circle₁ : Fin A₁.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- A piece with its holes in another order is a reindexing, circles corresponding by places. -/
theorem IsPiece.exists_reindexing (hA : L.IsPiece R hole rim circle A.arc)
    (hA₁ : L.IsPiece ⟨R.centre, R.radius, fun i => R.hole (π i)⟩ (fun i => hole (π i)) rim circle₁
      A₁.arc) :
    ∃ h : ArcCode.Reindexing π A₁ A, ∀ a, circle (h.free a) = circle₁ a := by
  have hint : R.interior =
      (show PictureRegion d₁ from ⟨R.centre, R.radius, fun i => R.hole (π i)⟩).interior :=
    congrArg (openRoundDisc R.centre R.radius \ ·) (π.surjective.iUnion_comp _).symm
  obtain ⟨τ, hτ⟩ := hA₁.exists_circleEquiv hA hint
  refine ⟨⟨τ, fun x => (hA₁.arc_congr hA hint (ArcCode.reindexPoint π) ?_ x).symm⟩, hτ⟩
  rintro (⟨i, j⟩ | o) <;> rfl

variable {T : ∀ i, VirtualTangleDiagram (k i)} {point : ∀ i, Fin (T i).numCrossings → ℝ × ℝ}
  {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {circle' : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

open UnorientedVirtualTangleDiagram in
/-- Two spots on one component without crossings lie on one component in every state. -/
theorem IsPiece.fillComponent_eq (hA : L.IsPiece R hole rim circle A.arc)
    (hT : ∀ i, (T i).IsPlanar)
    (hfill : ∀ i, L.IsFilling (R.hole i) (hole i) (T i) (point i) (ends i) (circle' i))
    {m : Fin L.numComponents} (hm : ∀ t, L.shadow m t ∈ openRoundDisc R.centre R.radius)
    (hfree : ∀ i x t, L.shadow m t ≠ point i x) (B : ∀ i, Finset (Fin (T i).numCrossings))
    {s s' : A.FillSpot fun i => (T i).toUnorientedVirtualTangleDiagram.Spot}
    (hs : A.SpotOn (range (L.curve m)) hole rim circle
      (fun i => (T i).SpotOn (range (L.curve m)) (hole i) (circle' i)) s)
    (hs' : A.SpotOn (range (L.curve m)) hole rim circle
      (fun i => (T i).SpotOn (range (L.curve m)) (hole i) (circle' i)) s') :
    A.fillComponent (fun i => stateSmoothing (hT i) (B i))
        (fun i => stateComponent (hT i) (B i)) s =
      A.fillComponent (fun i => stateSmoothing (hT i) (B i))
        (fun i => stateComponent (hT i) (B i)) s' := by
  set Sm := fun i => stateSmoothing (hT i) (B i)
  set τ := fun i => stateComponent (hT i) (B i)
  have huniq : ∀ {m' : Fin L.numComponents},
      range (L.curve m) = range (L.curve m') → m' = m := fun {m'} hmm => by
    obtain ⟨t, ht⟩ : L.curve m 0 ∈ range (L.curve m') := hmm ▸ ⟨0, rfl⟩
    exact (L.eq_imp m' m t 0 ht).1
  have hA' : ∀ c, circle c = range (L.curve m) → ∀ t, L.shadow m t ∈ R.interior := fun c hc t => by
    obtain ⟨m', hm', hin⟩ := (Set.ext_iff.1 hA.range_circle _).1 ⟨c, rfl⟩
    rw [← huniq (hc.symm.trans hm')]; exact hin t
  have hT' : ∀ i g, circle' i g = range (L.curve m) → ∃ c r, R.hole i = .disc c r ∧
      L.IsPiece ⟨c, r, fun x => .crossing (point i x)⟩ (fun x => ends i x) (hole i) (circle' i)
        (tangleArc (T i)) ∧
      ∀ t, L.shadow m t ∈ openRoundDisc c r := fun i g hg => by
    rcases (hfill i).refines with ⟨c, r, hH, hp⟩ | ⟨-, h0⟩
    · obtain ⟨m', hm', hin⟩ := (Set.ext_iff.1 hp.range_circle _).1 ⟨g, rfl⟩
      obtain rfl := huniq (hg.symm.trans hm')
      exact ⟨c, r, hH, hp, fun t => (hin t).1⟩
    · exact absurd g.isLt (by omega)
  have hup : ∀ i c r, R.hole i = .disc c r → openRoundDisc c r ⊆ (R.hole i).carrier :=
    fun i c r hH Q hQ => by rw [hH]; exact le_of_lt (show _ < r ^ 2 from hQ)
  have hplace : ∀ a, (setsOff hole rim a).1 ∈ range (L.curve m) →
      (¬ ∀ t, L.shadow m t ∈ R.interior) ∧
      ∀ i c r, R.hole i = .disc c r → ¬ ∀ t, L.shadow m t ∈ openRoundDisc c r := by
    rintro a ⟨t, ht⟩
    have hpt : L.shadow m t = ((setsOff hole rim a).1 0, (setsOff hole rim a).1 1) := by
      rw [← ht]; rfl
    refine ⟨fun H => setsOff_notMem_interior hA.isHoleList hA.isRimList a (hpt ▸ H t),
      fun i c r hH H => ?_⟩
    have hmem := hpt ▸ H t
    rcases a with ⟨i', o⟩ | o
    · have hin := (hA.isHoleList i').shadow_mem o
      obtain rfl : i = i' := by_contra fun hne =>
        Set.disjoint_left.1 (hA.proper.disjoint hne) (hup i c r hH hmem) hin
      have hl := hA.isHoleList i
      rw [hH] at hl
      exact hl.notMem_openRoundDisc o hmem
    · exact hA.isRimList.notMem_openRoundDisc o (hA.proper.subset i (hup i c r hH hmem))
  have hcases : ∀ s, A.SpotOn (range (L.curve m)) hole rim circle
      (fun i => (T i).SpotOn (range (L.curve m)) (hole i) (circle' i)) s →
      (∃ c, s = inr c ∧ circle c = range (L.curve m)) ∨
      (∃ i g, s = inl (inl ⟨i, inr g⟩) ∧ circle' i g = range (L.curve m)) ∨
      ∃ a, (setsOff hole rim a).1 ∈ range (L.curve m) ∧
        A.fillComponent Sm τ s = A.pointComponent Sm a := by
    rintro ((⟨i, (x | o) | g⟩ | a) | c) hs
    · exact hs.elim
    · refine .inr (.inr ⟨inl ⟨i, o⟩, hs, ?_⟩)
      show A.holeComponent Sm i (stateComponent (hT i) (B i) (inl (inr o))) = _
      rw [stateComponent_of_rim (hT i) (B i) (.refl _)]
      rfl
    · exact .inr (.inl ⟨i, g, rfl, hs⟩)
    · exact .inr (.inr ⟨a, hs, rfl⟩)
    · exact .inl ⟨c, rfl, hs⟩
  have hAT : ∀ c i g, circle c = range (L.curve m) → circle' i g ≠ range (L.curve m) :=
    fun c i g hc hg => by
      obtain ⟨c', r', hH, -, hin⟩ := hT' i g hg
      exact (mem_interior_iff.1 (hA' c hc 0)).2 i (hup i c' r' hH (hin 0))
  rcases hcases s hs with ⟨c, rfl, hc⟩ | ⟨i, g, rfl, hg⟩ | ⟨a, ha, e⟩ <;>
    rcases hcases s' hs' with ⟨c', rfl, hc'⟩ | ⟨i', g', rfl, hg'⟩ | ⟨a', ha', e'⟩
  · rw [hA.circle_injective (hc.trans hc'.symm)]
  · exact absurd hg' (hAT c i' g' hc)
  · exact absurd (hA' c hc) (hplace a' ha').1
  · exact absurd hg (hAT c' i g hc')
  · obtain ⟨c, r, hH, hp, hin⟩ := hT' i g hg
    obtain ⟨c', r', hH', -, hin'⟩ := hT' i' g' hg'
    obtain rfl : i' = i := by_contra fun hne =>
      Set.disjoint_left.1 (hA.proper.disjoint hne) (hup i' c' r' hH' (hin' 0))
        (hup i c r hH (hin 0))
    rw [hp.circle_injective (hg.trans hg'.symm)]
  · obtain ⟨c, r, hH, -, hin⟩ := hT' i g hg
    exact absurd hin ((hplace a' ha').2 i c r hH)
  · exact absurd (hA' c' hc') (hplace a ha).1
  · obtain ⟨c, r, hH, -, hin⟩ := hT' i' g' hg'
    exact absurd hin ((hplace a ha).2 i' c r hH)
  · rw [e, e']
    exact A.pointComponent_eq_of_eqvGen Sm (hA.joined_of_component hT hfill hm hfree ha ha' B)

variable {D : VirtualTangleDiagram l} {point₀ : Fin D.numCrossings → ℝ × ℝ}
  {ends₀ : Fin D.numCrossings → Fin 4 → PictureEnd}
  {circle₀ : Fin D.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- Cuts given by places along the two orders of the holes differ by the reindexing. -/
theorem IsPiece.isReindexing (hA : L.IsPiece R hole rim circle A.arc)
    (hfill : ∀ i, L.IsFilling (R.hole i) (hole i) (T i) (point i) (ends i) (circle' i))
    (hD : L.IsTangleIn R.centre R.radius D point₀ ends₀ rim circle₀)
    {h : ArcCode.Reindexing π A₁ A} (hfree : ∀ a, circle (h.free a) = circle₁ a)
    {c₁ : BarNatan.Cut A₁ (fun i => T (π i)) D} {c : BarNatan.Cut A T D}
    (h₁ : ∀ i x, point₀ (c₁.crossing ⟨i, x⟩) = point (π i) x)
    (h₁' : ∀ z, circle₀ (c₁.circle z) = L.filledCircle (fun i => ends (π i))
      (fun i => hole (π i)) rim circle₁ (fun i => circle' (π i)) (Equiv.sumAssoc _ _ _ z))
    (hc : ∀ i x, point₀ (c.crossing ⟨i, x⟩) = point i x)
    (hc' : ∀ z, circle₀ (c.circle z) =
      L.filledCircle ends hole rim circle circle' (Equiv.sumAssoc _ _ _ z)) :
    BarNatan.Cut.IsReindexing h c₁ c where
  crossing_eq i x := by
    refine by_contra fun hne => Set.disjoint_left.1 (hD.isPiece.proper.disjoint hne)
      (show point₀ _ ∈ ({point₀ _} : Set (ℝ × ℝ)) from rfl) ?_
    show point₀ _ = point₀ _
    rw [h₁, hc]
  linked f hT B := by
    obtain ⟨m, hf, hin⟩ := (Set.ext_iff.1 hD.isPiece.range_circle _).1 ⟨f, rfl⟩
    have hne : ∀ i x t, L.shadow m t ≠ point i x := fun i x t he => by
      refine (mem_interior_iff.1 (hin t)).2 (c.crossing ⟨i, x⟩) ?_
      show L.shadow m t = point₀ _
      rw [hc, he]
    have hcurve : ∀ i j, ∃ a s, L.curve a s = (hole i j).1 :=
      fun i => (hA.isHoleList i).exists_curve_eq
    refine hA.fillComponent_eq hT hfill (fun t => (hin t).1) hne B ?_ (spotOn_spot hcurve c hc' hf)
    have hs := spotOn_spot (fun i => hcurve (π i)) c₁ h₁' hf
    revert hs
    generalize c₁.spot (inr f) = s
    intro hs
    rcases s with (⟨i, q⟩ | (⟨i, j⟩ | o)) | a
    · exact hs
    · exact hs
    · exact hs
    · exact (hfree a).trans hs

end Canon.Link

end
