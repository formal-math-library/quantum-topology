import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.KeptCarry
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.MirrorThirdKept
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.ThirdMoveTwinLinks

/-!
# Kept entries of third moves carry the points off the sides

The links of the kept entries of a third move lead a point off the sides of the triangle to itself
and on to the point that it becomes in the slide, so those entries pass the tubes at such points.
Among these points are the outer ends of the sliding strand.

## Main results

* `ReidemeisterThreeData.tubeEnd_comp_keptEntry`,
  `ReidemeisterThreeData.tubeEnd_comp_inverseKeptEntry`, and the same for the second configuration.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory
open VirtualTangleDiagram (ofLinkDiagram)

variable {k : Type*} [CommRing k] {D E : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hE : (ofLinkDiagram E).IsPlanar}

/-- An entry whose links join two points to two others passes their tubes. -/
private theorem tubeEnd_comp_linkEntry {B : Finset (Fin D.numCrossings)}
    {C : Finset (Fin E.numCrossings)}
    {l : Option (MarkedPoint D.toUnorientedDiagram → MarkedPoint E.toUnorientedDiagram → Prop)}
    {p q : MarkedPoint D.toUnorientedDiagram} {p' q' : MarkedPoint E.toUnorientedDiagram}
    (hp : ∀ R, l = some R → R p p') (hq : ∀ R, l = some R → R q q') :
    tubeEnd k hD B p q ≫ linkEntry k hD hE B C l =
      linkEntry k hD hE B C l ≫ tubeEnd k hE C p' q' := by
  rcases l with _ | R
  · simp [linkEntry]
  · exact tubeEnd_comp_pointSurface ⟨p, p', hp R rfl, rfl, rfl⟩ ⟨q, q', hq R rfl, rfl, rfl⟩

/-- Entries of links that lead two points on in turn pass their tubes, with any factors. -/
private theorem tubeEnd_comp_linkEntries {F : LinkDiagram} {hF : (ofLinkDiagram F).IsPlanar}
    {B : Finset (Fin D.numCrossings)} {A : Finset (Fin E.numCrossings)}
    {C : Finset (Fin F.numCrossings)}
    {l₁ : Option (MarkedPoint D.toUnorientedDiagram → MarkedPoint E.toUnorientedDiagram → Prop)}
    {l₂ : Option (MarkedPoint E.toUnorientedDiagram → MarkedPoint F.toUnorientedDiagram → Prop)}
    {p q : MarkedPoint D.toUnorientedDiagram} {p' q' : MarkedPoint E.toUnorientedDiagram}
    {p'' q'' : MarkedPoint F.toUnorientedDiagram} (c d : k)
    (hp : ∀ R, l₁ = some R → R p p') (hq : ∀ R, l₁ = some R → R q q')
    (hp' : ∀ R, l₂ = some R → R p' p'') (hq' : ∀ R, l₂ = some R → R q' q'') :
    tubeEnd k hD B p q ≫
        (c • ((d • linkEntry k hD hE B A l₁) ≫ linkEntry k hE hF A C l₂) :
          StateHom k hD hF B C) =
      (c • ((d • linkEntry k hD hE B A l₁) ≫ linkEntry k hE hF A C l₂) :
          StateHom k hD hF B C) ≫ tubeEnd k hF C p'' q'' := by
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc,
    ← tubeEnd_comp_linkEntry hp' hq']
  rw [← Category.assoc, tubeEnd_comp_linkEntry hp hq, Category.assoc]

namespace ReidemeisterThreeData

variable {D' : LinkDiagram}

section Links

variable (M : ReidemeisterThreeData D D') {X A : Finset (Fin D.numCrossings)}
  {C : Finset (Fin D'.numCrossings)} {p : MarkedPoint D.toUnorientedDiagram}
  (hp : ¬M.IsSidePoint p)
include hp

/-- The left links join a point off the sides to itself. -/
theorem leftLink_of_not_isSidePoint {R} (hR : M.leftLink X A = some R) : R p p := by
  unfold leftLink at hR
  split_ifs at hR with h₁ h₂
  · cases hR
    rfl
  · cases hR
    obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
    refine ⟨rfl, fun e => hp ((M.markedCircle_small ?_ ?_ ?_ p).1 e)⟩ <;> rw [h₂.2]
    · simp [h₂.1, hbc.symm]
    · simp [hab]
    · simp

/-- The right links join it to the point that it becomes in the slide. -/
theorem rightLink_of_not_isSidePoint (hX : M.InSummand X) {R} (hR : M.rightLink X C = some R) :
    R p (M.slidPoint p) := by
  simp only [rightLink] at hR
  split_ifs at hR with h₁ h₂ h₃ h₄ <;> cases hR
  · exact (M.isotopyPoint_of_not_isSidePoint hp).symm
  · exact (M.bigonPoint_of_not_isSidePoint hp).symm
  · obtain ⟨ha, hb⟩ := hX.resolve_left h₁
    refine ⟨by rw [M.bigonPoint_of_not_isSidePoint hp], fun e => ?_⟩
    subst h₄
    obtain ⟨l, hl, el⟩ := (M.markedCircle_slid_small
      (by rw [M.samePlace_injective.mem_finset_image]; exact h₁)
      (by rw [M.samePlace_injective.mem_finset_image]; exact ha)
      (by rw [M.samePlace_injective.mem_finset_image]; exact hb) _).1 e
    refine hp ⟨l, hl, ?_⟩
    rcases p with x | i
    · rw [M.slidPoint_inl, M.slidPoint_inl] at el
      exact congrArg Sum.inl (M.slideEquiv.injective (Sum.inl.inj el))
    · exact nomatch el

end Links

variable {hD' : (ofLinkDiagram D').IsPlanar} {p q : MarkedPoint D.toUnorientedDiagram}

/-- The kept entries of a third move pass the tubes at points off the sides. -/
theorem tubeEnd_comp_keptEntry (M : ReidemeisterThreeData D D') (hp : ¬M.IsSidePoint p)
    (hq : ¬M.IsSidePoint q) (B : Finset (Fin D.numCrossings))
    (C : Finset (Fin D'.numCrossings)) :
    tubeEnd k hD B p q ≫ M.keptEntry k hD hD' B C =
      M.keptEntry k hD hD' B C ≫ tubeEnd k hD' C (M.slidPoint p) (M.slidPoint q) := by
  have flipped : ∀ {u}, ¬M.IsSidePoint u → ∀ R,
      (M.leftLink (M.middle B) B).map flip = some R → R u u := by
    intro u hu R hR
    obtain ⟨R', e, rfl⟩ := Option.map_eq_some_iff.1 hR
    show R' u u
    exact M.leftLink_of_not_isSidePoint hu e
  have h := tubeEnd_comp_linkEntries (k := k) (hD := hD) (hE := hD) (hF := hD') (B := B)
    (A := M.middle B) (C := C) (M.collapseSign k B) 1 (flipped hp) (flipped hq)
    (l₂ := M.rightLink (M.middle B) C)
    (fun _ e => M.rightLink_of_not_isSidePoint hp (M.inSummand_middle B) e)
    (fun _ e => M.rightLink_of_not_isSidePoint hq (M.inSummand_middle B) e)
  simpa only [keptEntry, one_smul] using h

/-- So do those of the inverse. -/
theorem tubeEnd_comp_inverseKeptEntry (M : ReidemeisterThreeData D D') (hp : ¬M.IsSidePoint p)
    (hq : ¬M.IsSidePoint q) (C : Finset (Fin D'.numCrossings))
    (B : Finset (Fin D.numCrossings)) :
    tubeEnd k hD' C (M.slidPoint p) (M.slidPoint q) ≫ M.inverseKeptEntry k hD hD' C B =
      M.inverseKeptEntry k hD hD' C B ≫ tubeEnd k hD B p q := by
  have flipped : ∀ {u}, ¬M.IsSidePoint u → ∀ R,
      (M.rightLink (M.inverseMiddle C) C).map flip = some R → R (M.slidPoint u) u := by
    intro u hu R hR
    obtain ⟨R', e, rfl⟩ := Option.map_eq_some_iff.1 hR
    show R' u (M.slidPoint u)
    exact M.rightLink_of_not_isSidePoint hu (M.inSummand_middle _) e
  have h := tubeEnd_comp_linkEntries (k := k) (hD := hD') (hE := hD) (hF := hD) (B := C)
    (A := M.inverseMiddle C) (C := B) (M.inverseCollapseSign k C) 1 (flipped hp) (flipped hq)
    (l₂ := M.leftLink (M.inverseMiddle C) B)
    (fun _ e => M.leftLink_of_not_isSidePoint hp e) (fun _ e => M.leftLink_of_not_isSidePoint hq e)
  simpa only [inverseKeptEntry, one_smul] using h

section Mirror

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D.mirror D'.mirror)
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {p q : MarkedPoint D.mirror.toUnorientedDiagram}

/-- The kept entries of a third move in the second configuration pass the tubes at the points
over points off the sides. -/
theorem tubeEnd_comp_mirrorKeptEntry (hp : ¬M.IsSidePoint p) (hq : ¬M.IsSidePoint q)
    (B : Finset (Fin D.numCrossings)) (C : Finset (Fin D'.numCrossings)) :
    tubeEnd k hD B (mirrorPoint D p) (mirrorPoint D q) ≫ M.mirrorKeptEntry k hD hD' B C =
      M.mirrorKeptEntry k hD hD' B C ≫
        tubeEnd k hD' C (mirrorPoint D' (M.slidPoint p)) (mirrorPoint D' (M.slidPoint q)) := by
  have hJ : M.InSummand ((M.mirrorSlidMiddle C)ᶜ : Finset (Fin D.numCrossings)) := by
    rw [mirrorSlidMiddle]
    exact (compl_compl (M.inverseMiddle _)).symm ▸ M.inSummand_middle _
  have h₁ : ∀ {u}, ¬M.IsSidePoint u → ∀ R,
      (M.leftLink ((M.mirrorSlidMiddle C)ᶜ : Finset (Fin D.numCrossings))
          (Bᶜ : Finset (Fin D.numCrossings))).map
        (fun R a b => ∃ b' a', R b' a' ∧ mirrorPoint D b' = b ∧ mirrorPoint D a' = a) = some R →
      R (mirrorPoint D u) (mirrorPoint D u) := by
    intro u hu R hR
    obtain ⟨R', e, rfl⟩ := Option.map_eq_some_iff.1 hR
    exact ⟨u, u, M.leftLink_of_not_isSidePoint hu e, rfl, rfl⟩
  have h₂ : ∀ {u}, ¬M.IsSidePoint u → ∀ R,
      mirrorLinks (M.rightLink ((M.mirrorSlidMiddle C)ᶜ : Finset (Fin D.numCrossings))
          (Cᶜ : Finset (Fin D'.numCrossings))) = some R →
      R (mirrorPoint D u) (mirrorPoint D' (M.slidPoint u)) := by
    intro u hu R hR
    obtain ⟨R', e, rfl⟩ := Option.map_eq_some_iff.1 hR
    exact ⟨u, M.slidPoint u, M.rightLink_of_not_isSidePoint hu hJ e, rfl, rfl⟩
  exact tubeEnd_comp_linkEntries (k := k) (hD := hD) (hE := hD) (hF := hD') (B := B)
    (A := M.mirrorSlidMiddle C) (C := C) _ _ (h₁ hp) (h₁ hq) (h₂ hp) (h₂ hq)

/-- So do those of the inverse. -/
theorem tubeEnd_comp_mirrorInverseKeptEntry (hp : ¬M.IsSidePoint p) (hq : ¬M.IsSidePoint q)
    (C : Finset (Fin D'.numCrossings)) (B : Finset (Fin D.numCrossings)) :
    tubeEnd k hD' C (mirrorPoint D' (M.slidPoint p)) (mirrorPoint D' (M.slidPoint q)) ≫
        M.mirrorInverseKeptEntry k hD hD' C B =
      M.mirrorInverseKeptEntry k hD hD' C B ≫
        tubeEnd k hD B (mirrorPoint D p) (mirrorPoint D q) := by
  have hJ : M.InSummand ((M.mirrorMiddle B)ᶜ : Finset (Fin D.numCrossings)) := by
    rw [mirrorMiddle]
    exact (compl_compl (M.middle _)).symm ▸ M.inSummand_middle _
  have h₁ : ∀ {u}, ¬M.IsSidePoint u → ∀ R,
      (M.rightLink ((M.mirrorMiddle B)ᶜ : Finset (Fin D.numCrossings))
          (Cᶜ : Finset (Fin D'.numCrossings))).map
        (fun R a b => ∃ b' a', R b' a' ∧ mirrorPoint D b' = b ∧ mirrorPoint D' a' = a) = some R →
      R (mirrorPoint D' (M.slidPoint u)) (mirrorPoint D u) := by
    intro u hu R hR
    obtain ⟨R', e, rfl⟩ := Option.map_eq_some_iff.1 hR
    exact ⟨u, M.slidPoint u, M.rightLink_of_not_isSidePoint hu hJ e, rfl, rfl⟩
  have h₂ : ∀ {u}, ¬M.IsSidePoint u → ∀ R,
      mirrorLinks (M.leftLink ((M.mirrorMiddle B)ᶜ : Finset (Fin D.numCrossings))
          (Bᶜ : Finset (Fin D.numCrossings))) = some R →
      R (mirrorPoint D u) (mirrorPoint D u) := by
    intro u hu R hR
    obtain ⟨R', e, rfl⟩ := Option.map_eq_some_iff.1 hR
    exact ⟨u, u, M.leftLink_of_not_isSidePoint hu e, rfl, rfl⟩
  have h := tubeEnd_comp_linkEntries (k := k) (hD := hD') (hE := hD) (hF := hD) (B := C)
    (A := M.mirrorMiddle B) (C := B) 1
    ((-1) ^ ((∑ c ∈ Cᶜ, (c : ℕ)) + ∑ c ∈ (M.mirrorMiddle B)ᶜ, (c : ℕ)))
    (h₁ hp) (h₁ hq) (h₂ hp) (h₂ hq)
  simpa only [mirrorInverseKeptEntry, mirrorEntry, one_smul] using h

end Mirror

variable (M : ReidemeisterThreeData D D')

theorem isSidePoint_crossingA_iff (r : Fin 4) (hr : r = M.s ∨ r = M.s + 2) :
    M.IsSidePoint (.inl (M.crossingA, r)) ↔ r = M.s := by
  obtain ⟨-, e01, -, e03, -⟩ := M.localSlot_eq
  have hne : ∀ s : Fin 4, s + 2 ≠ s := by decide
  rcases hr with rfl | rfl
  · rw [← e01, M.isSidePoint_inl_iff]; simp; decide
  · rw [← e03, M.isSidePoint_inl_iff]; simp [hne]; decide

theorem isSidePoint_crossingB_iff (r : Fin 4) (hr : r = M.t ∨ r = M.t + 2) :
    M.IsSidePoint (.inl (M.crossingB, r)) ↔ r = M.t := by
  obtain ⟨-, -, -, -, -, e11, -, e13, -⟩ := M.localSlot_eq
  have hne : ∀ t : Fin 4, t + 2 ≠ t := by decide
  rcases hr with rfl | rfl
  · rw [← e11, M.isSidePoint_inl_iff]; simp; decide
  · rw [← e13, M.isSidePoint_inl_iff]; simp [hne]; decide

/-- The outer ends of the sliding strand go to the inner slots at the other ends. -/
theorem slidPoint_outer :
    M.slidPoint (.inl (M.crossingA, M.s + 2)) = .inl (M.samePlace M.crossingA, M.t) ∧
      M.slidPoint (.inl (M.crossingB, M.t + 2)) = .inl (M.samePlace M.crossingB, M.s) := by
  obtain ⟨-, e01, -, e03, -, e11, -, e13, -⟩ := M.localSlot_eq
  constructor
  · rw [← e03, M.slidPoint_inl, M.slideEquiv_localSlot,
      show Triangle.slide (0, 3) = (1, 1) by decide]
    refine congrArg Sum.inl (Prod.ext rfl ?_)
    exact (congrArg Prod.snd e11 :)
  · rw [← e13, M.slidPoint_inl, M.slideEquiv_localSlot,
      show Triangle.slide (1, 3) = (0, 1) by decide]
    refine congrArg Sum.inl (Prod.ext rfl ?_)
    exact (congrArg Prod.snd e01 :)

end ReidemeisterThreeData

end Canon.LinkHomology

end
