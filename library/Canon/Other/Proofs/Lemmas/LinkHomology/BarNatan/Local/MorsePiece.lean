import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.FlatWindow
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MorsePieceEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SlotMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.Saddle.Move

/-!
# The formal maps of Morse moves are local

Two diagrams are cut along one arc diagram into pieces that agree outside one crossingless hole,
where the two smoothings bound discs. If the points that a birth, a death or a saddle links are
read by common points outside the hole, the formal map of the step is, up to homotopy and sign,
the map of the cuts given by any generator of the degree of those discs in the hole.

## Main results

* `Canon.BarNatan.Cut.toKobUpToSign_eq_map_slot_birth`,
  `Canon.BarNatan.Cut.toKobUpToSign_eq_map_slot_death`,
  `Canon.BarNatan.Cut.toKobUpToSign_eq_map_slot_saddle`.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory UnorientedVirtualTangleDiagram VirtualTangleDiagram LinkHomology Sum

namespace Cut

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {i₀ : Fin d} [IsEmpty (Fin (T i₀).numCrossings)] [IsEmpty (Fin (T' i₀).numCrossings)]
  (hsame : ∀ i, i ≠ i₀ → T i = T' i) {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
  {F : Cobordism (stateSmoothing (hT i₀) ∅) (stateSmoothing (hT' i₀) ∅)} (hF : F.IsDiscs)
  {g : (T i₀).bracket ℤ (hT i₀) ⟶ (T' i₀).bracket ℤ (hT' i₀)}
  (hg : IsDegreeGenerator F.degree g)

section

variable {D D' : LinkDiagram} (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
  (c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D'))
  {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}
  {old : Fin D.numCrossings → Fin D'.numCrossings}

include hF hg in
/-- A chain map that in every state is the surface of points linked outside the hole is, up to
homotopy and sign, given by any generator of the degree of the discs in the hole. -/
theorem toKobUpToSign_eq_map_slot (hmono : StrictMono old)
    (hold : ∀ i (h : i ≠ i₀) x, old (c.crossing ⟨i, x⟩) = c'.crossing ⟨i,
      finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i h)) x⟩)
    {link : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
    (hlink : ∀ B p q, link p q → ReadOutside hsame c c' (hT := hT) (hT' := hT') B p q)
    (hU : ∀ S S', S' = S.image old →
      ∃ U : Finset (Atom (stateSmoothing hD S) (stateSmoothing hD' S')),
        (U.card : ℤ) ≤ F.degree + 1 ∧ ∀ a, a ∉ U → ∃ p q, link p q ∧
          (a = inl (closedCircleOf hD S p) ∨ a = inr (inl (closedCircleOf hD' S' q))))
    {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
    (hφ : ∀ r B B', chainEntry ℤ hD hD' φ r B B' =
      if layerState B' = (layerState B).image old then
        pointSurface ℤ hD hD' (layerState B) (layerState B') link
      else 0) :
    (toKobUpToSign ℤ).map φ = (toKobUpToSign ℤ).map (c.map c' hD hD' (slotFamily i₀ g)) := by
  obtain ⟨g₀, h₀⟩ := exists_hom_entry (R := ℤ) (T := T i₀) (T' := T' i₀) F hF
  have hgen : IsDegreeGenerator F.degree g₀ := by
    let : Unique ((((T i₀).bracket ℤ (hT i₀)).X 0).ι) :=
      ⟨⟨emptyLayer (T i₀)⟩, fun B => Subtype.ext (layer_of_isEmpty (T i₀) B).1⟩
    let : Unique ((((T' i₀).bracket ℤ (hT' i₀)).X 0).ι) :=
      ⟨⟨emptyLayer (T' i₀)⟩, fun B => Subtype.ext (layer_of_isEmpty (T' i₀) B).1⟩
    exact isDegreeGenerator_of_single 0 (fun r hr => ⟨fun B => hr (layer_of_isEmpty _ B).2⟩)
      (fun r hr => ⟨fun B => hr (layer_of_isEmpty _ B).2⟩) g₀ F hF h₀
  have hne : ∀ p ∈ F.components, p.boundary.Nonempty := fun p hp => by
    have h := (hF p hp).1.2.1
    rw [ComponentData.boundaryCircles_eq_card_image] at h
    exact Finset.Nonempty.of_image (Finset.card_pos.1 (h ▸ one_pos))
  have hentry : ∀ (a : Σ s, (((T i₀).bracket ℤ (hT i₀)).X s).ι)
      (b : Σ s, (((T' i₀).bracket ℤ (hT' i₀)).X s).ι), a.1 = b.1 →
      ∃ (G : Cobordism (stateSmoothing (hT i₀) (summandState a))
          (stateSmoothing (hT' i₀) (summandState b))) (hG : G.IsUndotted),
        G.degree = F.degree ∧ (∀ p ∈ G.components, p.boundary.Nonempty) ∧
          HomologicalComplex.homEntry g₀ a b = UndottedCob.ofCobordism G hG := by
    rintro ⟨s, (x : (T i₀).Layer s)⟩ ⟨t, (y : (T' i₀).Layer t)⟩ -
    obtain ⟨hx, rfl⟩ := layer_of_isEmpty _ x
    obtain ⟨hy, rfl⟩ := layer_of_isEmpty _ y
    obtain rfl : x = emptyLayer (T i₀) := Subtype.ext hx
    obtain rfl : y = emptyLayer (T' i₀) := Subtype.ext hy
    refine ⟨F, hF.isUndotted, rfl, hne, ?_⟩
    rw [HomologicalComplex.homEntry, HomologicalComplex.degreeMatrix_self]
    exact h₀
  rw [eq_map_slot_of_pointSurface hsame c c' hD hD' hmono hold g₀ hentry hlink hU hφ]
  exact c.toKobUpToSign_map_slot_eq c' hD hD' hgen hg

end

variable {D : LinkDiagram} {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}

section

variable {hE : (VirtualTangleDiagram.ofLinkDiagram D.addCircle).IsPlanar}

include hF hg in
/-- The formal map of a birth through cuts. -/
theorem toKobUpToSign_eq_map_slot_birth (hdeg : F.degree = 1)
    (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
    (c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D.addCircle))
    (hold : ∀ i (h : i ≠ i₀) x, c.crossing ⟨i, x⟩ = c'.crossing ⟨i,
      finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i h)) x⟩)
    (hkept : ∀ B p, ReadOutside hsame c c' (hT := hT) (hT' := hT') B p (keptPoint D p))
    {φ : _} (hφ : (MovieStep.birth D).IsFormalStepMap ℤ hD hE φ) :
    (toKobUpToSign ℤ).map φ = (toKobUpToSign ℤ).map (c.map c' hD hE (slotFamily i₀ g)) := by
  classical
  refine toKobUpToSign_eq_map_slot hsame hF hg c c' (old := id) strictMono_id hold
    (link := fun p q => q = keptPoint D p) (fun B p q h => h ▸ hkept B p) (fun S S' _ => ?_)
    fun r B B' => ?_
  · refine ⟨{inr (inl (closedCircleOf hE S' (inr (Fin.last D.numFreeCircles))))},
      by simp [hdeg], fun a ha => ?_⟩
    rcases a with a | a | a
    · obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD a
      exact ⟨p, _, rfl, .inl rfl⟩
    · obtain ⟨x | i, rfl⟩ := closedCircleOf_surjective hE a
      · exact ⟨inl x, _, rfl, .inr rfl⟩
      · revert i
        show ∀ i : Fin (D.numFreeCircles + 1), _
        intro i
        induction i using Fin.lastCases with
        | last => exact fun ha => absurd (Finset.mem_singleton_self _) ha
        | cast i => exact fun _ => ⟨inr i, _, rfl, .inr rfl⟩
    · exact a.elim0
  · exact (hφ r B B').trans (if_congr (iff_of_eq (congrArg _ Finset.image_id.symm)) rfl rfl)

include hF hg in
/-- The formal map of a death through cuts. -/
theorem toKobUpToSign_eq_map_slot_death (hdeg : F.degree = 1)
    (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D.addCircle))
    (c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D))
    (hold : ∀ i (h : i ≠ i₀) x, c.crossing ⟨i, x⟩ = c'.crossing ⟨i,
      finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i h)) x⟩)
    (hkept : ∀ B p, ReadOutside hsame c c' (hT := hT) (hT' := hT') B (keptPoint D p) p)
    {φ : _} (hφ : (MovieStep.death D).IsFormalStepMap ℤ hE hD φ) :
    (toKobUpToSign ℤ).map φ = (toKobUpToSign ℤ).map (c.map c' hE hD (slotFamily i₀ g)) := by
  classical
  refine toKobUpToSign_eq_map_slot hsame hF hg c c' (old := id) strictMono_id hold
    (link := fun p q => p = keptPoint D q) (fun B p q h => h ▸ hkept B q) (fun S S' _ => ?_)
    fun r B B' => ?_
  · refine ⟨{inl (closedCircleOf hE S (inr (Fin.last D.numFreeCircles)))},
      by simp [hdeg], fun a ha => ?_⟩
    rcases a with a | a | a
    · obtain ⟨x | i, rfl⟩ := closedCircleOf_surjective hE a
      · exact ⟨_, inl x, rfl, .inl rfl⟩
      · revert i
        show ∀ i : Fin (D.numFreeCircles + 1), _
        intro i
        induction i using Fin.lastCases with
        | last => exact fun ha => absurd (Finset.mem_singleton_self _) ha
        | cast i => exact fun _ => ⟨_, inr i, rfl, .inl rfl⟩
    · obtain ⟨q, rfl⟩ := closedCircleOf_surjective hD a
      exact ⟨_, q, rfl, .inr rfl⟩
    · exact a.elim0
  · exact (hφ r B B').trans (if_congr (iff_of_eq (congrArg _ Finset.image_id.symm)) rfl rfl)

end

include hF hg in
/-- The formal map of a saddle through cuts. -/
theorem toKobUpToSign_eq_map_slot_saddle (hdeg : F.degree = -1) {band : D.SaddleBand}
    {hE : (VirtualTangleDiagram.ofLinkDiagram (D.saddle band)).IsPlanar}
    (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
    (c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram (D.saddle band)))
    (hold : ∀ i (h : i ≠ i₀) x, c.crossing ⟨i, x⟩ = c'.crossing ⟨i,
      finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i h)) x⟩)
    (hkept : ∀ B p, ReadOutside hsame c c' (hT := hT) (hT' := hT') B p (band.point p))
    (hends : ∀ B p q, (p = band.ends.1 ∨ p = band.ends.2) →
      (q = band.newEnds.1 ∨ q = band.newEnds.2) →
      ReadOutside hsame c c' (hT := hT) (hT' := hT') B p q)
    {φ : _} (hφ : (MovieStep.saddle D band).IsFormalStepMap ℤ hD hE φ) :
    (toKobUpToSign ℤ).map φ = (toKobUpToSign ℤ).map (c.map c' hD hE (slotFamily i₀ g)) := by
  classical
  refine toKobUpToSign_eq_map_slot hsame hF hg c c' (old := id) strictMono_id hold
    (link := fun p q => q = band.point p ∨
      ((p = band.ends.1 ∨ p = band.ends.2) ∧ (q = band.newEnds.1 ∨ q = band.newEnds.2)))
    (fun B p q h => h.elim (fun h => h ▸ hkept B p) fun h => hends B p q h.1 h.2)
    (fun S S' _ => ?_) fun r B B' => ?_
  · refine ⟨∅, by simp [hdeg], fun a _ => ?_⟩
    rcases a with a | a | a
    · obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD a
      exact ⟨p, _, .inl rfl, .inl rfl⟩
    · obtain ⟨q, rfl⟩ := closedCircleOf_surjective hE a
      obtain ⟨p | side, rfl⟩ := pointAfter_surjective band q
      · exact ⟨p, _, .inl rfl, .inr rfl⟩
      · exact ⟨band.ends.1, _, .inr ⟨.inl rfl, by cases side; exacts [.inl rfl, .inr rfl]⟩,
          .inr rfl⟩
    · exact a.elim0
  · exact (hφ r B B').trans (if_congr (iff_of_eq (congrArg _ Finset.image_id.symm)) rfl rfl)

end Cut

end Canon.BarNatan

end
