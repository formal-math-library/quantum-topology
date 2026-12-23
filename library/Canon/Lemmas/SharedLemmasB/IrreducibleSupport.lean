/-
Irreducible smooth curve diagrams are those whose points form an irreducible diagram.
-/
import Canon.Lemmas.ComplementaryLemmas.CurveDiagram.ClosedPart
import Canon.Lemmas.SharedLemmasB.CrossinglessDiagram
import Canon.Lemmas.SharedLemmasB.ReductionPictures
import Canon.Lemmas.Checks.MarkedSurface.IrreducibleDiagram
import Canon.Lemmas.MarkedSurface.Numbering.Hom

/-!
# Irreducible diagrams as families of curves and as sets of points

The library has irreducible diagrams twice. `CurveDiagram.IsIrreducible` speaks of a family of
smooth parametrised curves and of the discs that its components bound; `MarkedSurface.IsIrreducible`
speaks of a set of points and of the moves (U), (P), (M). The two agree.

## Main statements

* `SharedLemmasB.isIrreducible_iff_support`: a diagram is irreducible exactly when the set of its
  points is.
* `SharedLemmasB.isIrreducible_iff_not_isPictureIn`: on an oriented surface a diagram is irreducible
  exactly when it has no crossing and no disc shows the picture of one of the moves (U), (P), (M).
-/

open Set Metric Topology MarkedSurface CurveDiagram
open scoped Manifold ContDiff

namespace SharedLemmasB

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {P : Finset S}
  {D : CurveDiagram (𝓡∂ 2) S P}

/-- A diagram is irreducible when it has no crossing and no reducible component. -/
theorem isIrreducible_iff_cross_eq_empty :
    D.IsIrreducible ↔ D.cross = ∅ ∧ ∀ c, ¬ D.IsReducibleComponent c := by
  have h1 : D.cross.ncard = 0 ↔ D.cross = ∅ := ncard_eq_zero D.doublePoints_finite
  have h2 : D.reducibleCount = 0 ↔ ∀ c, ¬ D.IsReducibleComponent c := by
    rw [reducibleCount, Finite.card_eq_zero_iff, isEmpty_subtype]
  rw [← h1, ← h2, CurveDiagram.IsIrreducible, complexity, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk_inj]

/-- A diagram made of a circle in the middle of a disc and of a set off the interior of this disc
shows the circle as its picture in the disc. -/
theorem isPictureIn_of_eq_union {e : closedBall (0 : ℂ) 1 → S} (he : IsEmbedding e) {a : ℂ}
    {C K' : Set S} {Q A : Set ℂ} (hA : ∀ z : ℂ, z ∈ A ↔ ‖2 * z - a‖ = 1)
    (hC : e '' {z | ‖2 * (z : ℂ) - a‖ = 1} = C) (hK : D.support = K' ∪ C)
    (hK' : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → e z ∉ K')
    (hQ : ∀ z : closedBall (0 : ℂ) 1, e z ∈ P ↔ (z : ℂ) ∈ Q) : D.IsPictureIn e Q A := by
  refine ⟨he, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, z, rfl⟩
      exact ⟨z, (hQ z).1 hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(hQ z).2 hz, mem_range_self z⟩
  · rw [hK, ← hC]
    ext x
    constructor
    · rintro ⟨hx | ⟨w, hw, hwx⟩, z, hz, rfl⟩
      · exact absurd hx (hK' z hz)
      · obtain rfl := he.injective hwx
        exact ⟨w, ⟨hz, (hA w).2 hw⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzA⟩, rfl⟩
      exact ⟨Or.inr ⟨z, (hA z).1 hzA, rfl⟩, z, hz, rfl⟩

variable [T2Space S]

/-- A closed curve of a diagram without crossings is a component, if it bounds a disc with at most
one marked point and meets the rest of the diagram at marked points only. -/
theorem exists_image_eq_of_isDisk (hcross : D.cross = ∅) {B C K' : Set S} (hB : IsDisk B C)
    (hK' : IsClosed K') (hKC : D.support = K' ∪ C) (hCK : C ∩ K' ⊆ P)
    (hP : (B ∩ P).Subsingleton) : ∃ c, D.path c '' dom c = C := by
  obtain ⟨q, hq⟩ : ∃ q, q ∉ C := by
    obtain ⟨f, hf, -, rfl⟩ := hB
    refine ⟨f ⟨0, by simp⟩, ?_⟩
    rintro ⟨z, hz, hz0⟩
    rw [hf.injective hz0] at hz
    simp at hz
  obtain ⟨p, hp⟩ : ∃ p, C \ P = C \ {p} := by
    rcases (C ∩ P).eq_empty_or_nonempty with h | ⟨p, hpC, hpP⟩
    · refine ⟨q, ?_⟩
      rw [sdiff_singleton_eq_self hq, ← sdiff_inter_self_eq_sdiff, inter_comm, h, sdiff_empty]
    · refine ⟨p, Set.ext fun x => and_congr_right fun hx => not_congr ⟨fun h => ?_, fun h => ?_⟩⟩
      · exact hP ⟨hB.boundary_subset hx, h⟩ ⟨hB.boundary_subset hpC, hpP⟩
      · exact h ▸ hpP
  have hconn : IsPreconnected C := by
    simpa [sdiff_singleton_eq_self hq] using hB.isPreconnected_circle_diff q
  have hnt : C.Nontrivial := by
    obtain ⟨x, hx, -⟩ := hB.nonempty_circle_diff q
    obtain ⟨y, hy, hyx⟩ := hB.nonempty_circle_diff x
    exact ⟨y, hy, x, hx, hyx⟩
  refine ComplementaryLemmas.CurveBranches.exists_image_eq (hcross ▸ disjoint_empty _)
    hB.isCompact_circle.isClosed hK' hKC.symm hCK
    (hp ▸ ⟨hB.nonempty_circle_diff p, hB.isPreconnected_circle_diff p⟩) fun x hx => ?_
  rw [hp]
  by_cases hxp : x = p
  · rw [mem_closure_iff_clusterPt, ← hxp, ← accPt_principal_iff_clusterPt]
    exact hconn.preperfect_of_nontrivial hnt x hx
  · exact subset_closure ⟨hx, hxp⟩

variable [SecondCountableTopology S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **A smooth diagram is irreducible when its points form an irreducible diagram.** -/
theorem isIrreducible_iff_support : D.IsIrreducible ↔ MarkedSurface.IsIrreducible ↑P D.support := by
  have hSM : IsMarkedSurface (𝓡∂ 2) S ↑P := ⟨finrank_euclideanSpace_fin, P.finite_toSet⟩
  rw [isIrreducible_iff_cross_eq_empty]
  constructor
  · rintro ⟨hcross, hred⟩
    obtain ⟨hK, hline⟩ := isCurveDiagram_support hcross
    -- a closed curve which bounds a disc with at most one marked point is a reducible component
    have key : ∀ {B C K' : Set S}, IsDisk B C → IsClosed K' → D.support = K' ∪ C → B ∩ K' ⊆ P →
        ¬ (B ∩ P).Subsingleton := by
      rintro B C K' hB hK' hKC hBK hP
      obtain ⟨c, hc⟩ := exists_image_eq_of_isDisk hcross hB hK' hKC
        (fun x hx => hBK ⟨hB.boundary_subset hx.1, hx.2⟩) hP
      obtain ⟨f, hf, rfl, rfl⟩ := hB
      exact hred c ⟨hcross ▸ disjoint_empty _, f, hf, hc, inter_comm _ _ ▸ hP⟩
    have hloop : ∀ (K' Q : Set S), Q.Subsingleton → ¬ IsLoopRemoval ↑P D.support K' Q := by
      intro K' Q hQ h
      have hK' : IsClosed K' := (h.isClosed_and_isClosed_diff hK fun p hp =>
        (hline p hp.1 hp.2.1).not_cross hp.2.2).1
      obtain ⟨B, C, hB, hKC, hBK, hBP, -⟩ := h
      exact key hB hK' hKC (hBK ▸ empty_subset _) (hBP ▸ hQ)
    refine ⟨hK, hline, fun K' => hloop K' _ subsingleton_empty,
      fun K' p => hloop K' _ subsingleton_singleton, ?_⟩
    rintro ⟨B, C, K', p, hB, hK', hKC, hBK, hBP, -⟩
    exact key hB hK' hKC (hBK.trans (hBP ▸ inter_subset_right)) (hBP ▸ subsingleton_singleton)
  · intro h
    refine ⟨cross_eq_empty_of_planarAt h.2.1, ?_⟩
    rintro c ⟨-, e, he, hc, hP⟩
    exact ((Checks.MarkedSurface.isIrreducible_iff_forall_isDisk hSM).1 h).2.2 _ _
      ⟨e, he, rfl, hc.symm⟩ (fun x hx => mem_iUnion.2 ⟨c, hx⟩) (inter_comm _ _ ▸ hP)

/-- If no disc shows the picture of a small loop of a diagram without crossings, no loop of it
bounds a disc which holds at most one marked point, off the loop, and no other points of the
diagram. -/
theorem not_isLoopRemoval (o : Manifold.Orientation (𝓡∂ 2) S) (hcross : D.cross = ∅)
    (hpic : ∀ e, ¬ (D.IsPictureIn e ∅ circlePicture ∨ D.IsPictureIn e {0} circlePicture))
    {K' Q : Set S} (hQ : Q.Subsingleton) : ¬ IsLoopRemoval ↑P D.support K' Q := fun h => by
  obtain ⟨hK, hline⟩ := isCurveDiagram_support hcross
  have hSM : IsMarkedSurface (𝓡∂ 2) S ↑P := ⟨finrank_euclideanSpace_fin, P.finite_toSet⟩
  have hK' : IsClosed K' := (h.isClosed_and_isClosed_diff hK fun p hp =>
    (hline p hp.1 hp.2.1).not_cross hp.2.2).1
  obtain ⟨B, C, hB, hKC, hBK, hBP, hQC⟩ := h
  have hCB := hB.circle_subset_disc
  have hBK' : ∀ x ∈ B, x ∉ K' := fun x hx hxK => (hBK.subset ⟨hx, hxK⟩).elim
  have hCP : ∀ x ∈ C, x ∉ P := fun x hx hxP =>
    (hQC.subset ⟨hBP.subset ⟨hCB hx, hxP⟩, hx⟩).elim
  -- the marked point of the disc, or any point inside
  obtain ⟨q, hq, hqQ⟩ : ∃ q ∈ B \ C, Q ⊆ {q} := by
    rcases Q.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · obtain ⟨f, hf, hfB, hfC⟩ := hB
      refine ⟨f ⟨0, by simp⟩, ⟨hfB ▸ mem_range_self _, fun h => ?_⟩, empty_subset _⟩
      rw [← hfC] at h
      obtain ⟨z, hz, hz0⟩ := h
      rw [hf.injective hz0] at hz
      simp at hz
    · exact ⟨q, ⟨(hBP.symm.subset hq).1, fun h => (hQC.subset ⟨hq, h⟩).elim⟩,
        fun x hx => hQ hx hq⟩
  obtain ⟨e, he, he0, hin, hC, hout⟩ := exists_disc_of_circle o (W := (K' ∪ ↑P)ᶜ) hB
    (hB.isOpen_diff_of_isMarkedSurface hSM)
    (fun x hx => (hline x (hKC ▸ Or.inr hx) (hCP x hx)).of_inter_eq hK'.isOpen_compl
      (hBK' x (hCB hx)) (by rw [hKC, union_inter_distrib_right, inter_compl_self, empty_union]))
    (hK'.union P.finite_toSet.isClosed).isOpen_compl
    (fun x hx h => h.elim (hBK' x (hCB hx)) (hCP x hx)) hq
  have hzB : ∀ z : closedBall (0 : ℂ) 1, e z ∈ B ∨ e z ∈ (K' ∪ ↑P)ᶜ := fun z => by
    rcases le_or_gt ‖2 * (z : ℂ)‖ 1 with h | h
    · exact Or.inl (hin ▸ ⟨z, h, rfl⟩)
    · exact Or.inr (hout z h).1
  have hcirc : ∀ A : Set ℂ, (∀ z, e z ∈ P ↔ (z : ℂ) ∈ A) → D.IsPictureIn e A circlePicture := by
    refine fun A hA => isPictureIn_of_eq_union he (a := 0) (fun z => ?_) (by simpa using hC) hKC
      (fun z _ => (hzB z).elim (hBK' _) fun h h' => h (Or.inl h')) hA
    rw [sub_zero, norm_mul, Complex.norm_two, mul_comm, ← eq_div_iff two_ne_zero, one_div]
    rfl
  have hP : ∀ z, e z ∈ P → e z ∈ Q := fun z hz =>
    hBP.subset ⟨(hzB z).resolve_right fun h => h (Or.inr hz), hz⟩
  refine hpic e ?_
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q', hq'⟩
  · exact Or.inl (hcirc ∅ fun z => ⟨fun h => hP z h, fun h => h.elim⟩)
  · refine Or.inr (hcirc {0} fun z => ⟨fun h => ?_, fun h => ?_⟩)
    · exact congrArg Subtype.val (he.injective ((hqQ (hP z h)).trans he0.symm))
    · obtain rfl : z = ⟨0, by simp⟩ := Subtype.ext h
      rw [he0, ← show q' = q from hqQ hq']
      exact (hBP.symm.subset hq').2

/-- A diagram without crossings has no monogon if no disc shows the picture of a monogon. -/
theorem not_hasMonogon (o : Manifold.Orientation (𝓡∂ 2) S) (hcross : D.cross = ∅)
    (hpic : ∀ e, ¬ D.IsPictureIn e {1} monogonPicture) : ¬ HasMonogon ↑P D.support := by
  rintro ⟨B, C, K', p, hB, hK', hKC, hBK, hBP, hpC⟩
  obtain ⟨-, hline⟩ := isCurveDiagram_support hcross
  have hSM : IsMarkedSurface (𝓡∂ 2) S ↑P := ⟨finrank_euclideanSpace_fin, P.finite_toSet⟩
  have hCB := hB.circle_subset_disc
  have hBK' : ∀ x ∈ B, x ≠ p → x ∉ K' := fun x hx hxp hxK => hxp (hBK ⟨hx, hxK⟩)
  have hCP : ∀ x ∈ C, x ≠ p → x ∉ P := fun x hx hxp hxP => hxp (hBP.subset ⟨hCB hx, hxP⟩)
  obtain ⟨e, he, he1, hin, hC, hout⟩ := exists_disc_of_monogon o (W := (K' ∪ ↑P)ᶜ) hB
    (hB.isOpen_diff_of_isMarkedSurface hSM)
    (fun x hx hxp => (hline x (hKC ▸ Or.inr hx) (hCP x hx hxp)).of_inter_eq hK'.isOpen_compl
      (hBK' x (hCB hx) hxp)
      (by rw [hKC, union_inter_distrib_right, inter_compl_self, empty_union]))
    (hK'.union P.finite_toSet.isClosed).isOpen_compl
    (fun x hx h => h.elim (hBK' x (hCB hx.1) hx.2) (hCP x hx.1 hx.2)) hpC
  have hzB : ∀ z : closedBall (0 : ℂ) 1, e z ∈ B ∨ e z ∈ (K' ∪ ↑P)ᶜ := fun z => by
    rcases le_or_gt ‖2 * (z : ℂ) - 1‖ 1 with h | h
    · exact Or.inl (hin ▸ ⟨z, h, rfl⟩)
    · exact Or.inr (hout z h).1
  have hz1 : ∀ z : closedBall (0 : ℂ) 1, e z = p → (z : ℂ) = 1 := fun z hz =>
    congrArg Subtype.val (he.injective (hz.trans he1.symm))
  refine hpic e (isPictureIn_of_eq_union he (a := 1) (fun z => ?_) hC hKC (fun z hz => ?_)
    fun z => ⟨fun h => ?_, fun h => ?_⟩)
  · rw [show 2 * z - 1 = 2 * (z - 2⁻¹) by ring, norm_mul, Complex.norm_two, mul_comm,
      ← eq_div_iff two_ne_zero, one_div]
    rfl
  · rcases hzB z with h | h
    · refine hBK' _ h fun hp => ?_
      rw [hz1 z hp, norm_one] at hz
      exact lt_irrefl _ hz
    · exact fun h' => h (Or.inl h')
  · exact hz1 z (hBP.subset ⟨(hzB z).resolve_right fun h' => h' (Or.inr h), h⟩)
  · obtain rfl : z = ⟨1, by simp⟩ := Subtype.ext h
    exact he1 ▸ (hBP.symm.subset rfl).2

/-- **A diagram is irreducible when no move applies to it**: on an oriented surface a diagram is
irreducible exactly when it has no crossing and no disc shows the picture of one of the moves (U),
(P), (M). -/
theorem isIrreducible_iff_not_isPictureIn (o : Manifold.Orientation (𝓡∂ 2) S) :
    D.IsIrreducible ↔ D.cross = ∅ ∧ ∀ e, ¬ (D.IsPictureIn e ∅ circlePicture ∨
      D.IsPictureIn e {0} circlePicture ∨ D.IsPictureIn e {1} monogonPicture) := by
  constructor
  · intro h
    obtain ⟨hK, -, hU, hP, hM⟩ := isIrreducible_iff_support.1 h
    refine ⟨(isIrreducible_iff_cross_eq_empty.1 h).1, ?_⟩
    rintro e (he | he | he)
    · exact hU _ (by simpa using ReductionPictures.isLoopRemoval (empty_subset _) he)
    · refine hP (D.support \ e '' {z | ‖(z : ℂ)‖ < 1}) (e ⟨0, by simp⟩) ?_
      convert ReductionPictures.isLoopRemoval Subset.rfl he
      rw [← image_singleton]
      congr 1
      ext z
      exact ⟨fun h => h ▸ rfl, fun h => Subtype.ext h⟩
    · exact hM (ReductionPictures.hasMonogon hK.isCompact.isClosed he)
  · rintro ⟨hcross, hpic⟩
    obtain ⟨hK, hline⟩ := isCurveDiagram_support hcross
    have hloop := fun e h => hpic e (Or.imp_right Or.inl h)
    exact isIrreducible_iff_support.2 ⟨hK, hline,
      fun K' => not_isLoopRemoval o hcross hloop subsingleton_empty,
      fun K' p => not_isLoopRemoval o hcross hloop subsingleton_singleton,
      not_hasMonogon o hcross fun e h => hpic e (Or.inr (Or.inr h))⟩

end SharedLemmasB
