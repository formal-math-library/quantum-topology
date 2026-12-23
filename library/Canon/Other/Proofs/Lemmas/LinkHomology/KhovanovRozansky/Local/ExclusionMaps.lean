import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Equivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Induced
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.ExclusionTower

/-!
# Chain maps do not depend on the marks inside the disc

Where the markings of a replacement are refined inside its disc only, every chain map on the finer
markings gives one on the coarser that induces the same maps in homology, that is null-homotopic
exactly when it is.

## Main results

* `DiagramMatching.InsideRefinement.exists_isChainMap_induces`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

namespace DiagramMatching

variable {D D' : LinkDiagram}

/-- The replacement `L` is `L₀` with marks added inside: the outside is that of `L₀`, and no added
mark or arc is matched. -/
structure InsideRefinement (L₀ L : DiagramMatching D D') where
  /-- The finer marking of the first diagram. -/
  left : L₀.marking.Refinement L.marking
  /-- The finer marking of the second diagram. -/
  right : L₀.marking'.Refinement L.marking'
  addsInside : L.AddsInside left
  addsInside' : L.symm.AddsInside right
  crossings_eq : L₀.crossings = L.crossings
  marks_iff : ∀ m m', right.mark m' ∈ L.marks (left.mark m) ↔ m' ∈ L₀.marks m
  arcs_iff : ∀ j j', right.arc j' ∈ L.arcs (left.arc j) ↔ j' ∈ L₀.arcs j

variable {L : DiagramMatching D D'} {n : ℕ} {p : ZMod 2} {q : ℤ}
  {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

/-- A null map after the source is null on the replacement. -/
lemma IsNullHomotopic.restrict_source_trans (hf : (L.source.trans L rfl).IsNullHomotopic n p q f) :
    L.IsNullHomotopic n p q f := by
  have h : ∀ {α β : Type} (σ : α ≃. β), σ ≤ (σ.trans σ.symm).trans σ := fun σ a b hb =>
    (PEquiv.mem_trans _ _ _ _).2
      ⟨a, (PEquiv.mem_trans _ _ _ _).2 ⟨b, hb, (PEquiv.mem_iff_mem _).2 hb⟩, hb⟩
  exact IsNullHomotopic.restrict (L := L.source.trans L rfl) hf (σ := L.crossings) (τ := L.marks)
    (α := L.arcs) (hσ := h L.crossings) (hslot := L.slot_eq) (harc := L.arc_eq) (h L.marks)
    (h L.arcs)

/-- A null map before the source of the reverse is null on the replacement. -/
lemma IsNullHomotopic.restrict_trans_source
    (hf : (L.trans L.symm.source rfl).IsNullHomotopic n p q f) : L.IsNullHomotopic n p q f := by
  have h : ∀ {α β : Type} (σ : α ≃. β), σ ≤ σ.trans (σ.symm.trans σ.symm.symm) := fun σ a b hb =>
    (PEquiv.mem_trans _ _ _ _).2
      ⟨b, hb, (PEquiv.mem_trans _ _ _ _).2 ⟨a, (PEquiv.mem_iff_mem _).2 hb, hb⟩⟩
  exact IsNullHomotopic.restrict (L := L.trans L.symm.source rfl) hf (σ := L.crossings)
    (τ := L.marks) (α := L.arcs) (hσ := h L.crossings) (hslot := L.slot_eq) (harc := L.arc_eq)
    (h L.marks) (h L.arcs)

section Exclusion

variable {μ : LinkMarking D} {R : μ.Refinement L.marking} {h : L.AddsInside R}
  {I : μ.Chain →ₗ[ℚ] L.marking.Chain}

/-- The projection after the inclusion is, relative to the outside, a chain map of the finer
marked diagram to itself. -/
lemma IsInclusion.isChainMap_comp (hI : L.IsInclusion n h I) :
    L.source.IsChainMap n 0 0 (I ∘ₗ R.project) := by
  have hc := IsChainMap.comp (L := L.exclusion h) (L' := (L.exclusion h).symm) rfl hI.isChainMap
    (L.isChainMap_project n h)
  rw [show (0 : ZMod 2) + 0 = 0 from rfl, show (0 : ℤ) + 0 = 0 from rfl] at hc
  exact IsChainMap.restrict (L := (L.exclusion h).trans (L.exclusion h).symm rfl) hc
    (σ := L.source.crossings) (τ := L.source.marks) (α := L.source.arcs)
    (hσ := fun c c' hc' => by
      obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 hc'
      obtain rfl := L.crossings.inj hd ((PEquiv.mem_iff_mem _).1 hd')
      exact (PEquiv.mem_trans _ _ _ _).2 ⟨c, mem_exclusion_crossings.2 ⟨rfl, d, hd⟩,
        (PEquiv.mem_iff_mem _).2 (mem_exclusion_crossings.2 ⟨rfl, d, hd⟩)⟩)
    (hslot := L.source.slot_eq) (harc := L.source.arc_eq)
    (fun m m'' hm => by
      obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 hm
      obtain rfl := L.marks.inj hd ((PEquiv.mem_iff_mem _).1 hd')
      obtain ⟨x, rfl⟩ := h.marks _ _ hd
      exact (PEquiv.mem_trans _ _ _ _).2 ⟨x, mem_exclusion_marks.2 ⟨rfl, d, hd⟩,
        (PEquiv.mem_iff_mem _).2 (mem_exclusion_marks.2 ⟨rfl, d, hd⟩)⟩)
    (fun i i'' hi => by
      obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 hi
      obtain rfl := L.arcs.inj hd ((PEquiv.mem_iff_mem _).1 hd')
      obtain ⟨k, rfl⟩ := h.arcs _ _ hd
      exact (PEquiv.mem_trans _ _ _ _).2 ⟨k, mem_exclusion_arcs.2 ⟨rfl, d, hd⟩,
        (PEquiv.mem_iff_mem _).2 (mem_exclusion_arcs.2 ⟨rfl, d, hd⟩)⟩)

end Exclusion

namespace InsideRefinement

variable {L₀ : DiagramMatching D D'} (R : InsideRefinement L₀ L)

/-- Out of the coarser marking, across and into the coarser one. -/
abbrev through : DiagramMatching D D' :=
  ((L.exclusion R.addsInside).symm.trans L rfl).trans (L.symm.exclusion R.addsInside') rfl

lemma marks_le_through : L₀.marks ≤ R.through.marks := fun m m' hm => by
  have hL := (R.marks_iff m m').2 hm
  exact (PEquiv.mem_trans _ _ _ _).2 ⟨R.right.mark m', (PEquiv.mem_trans _ _ _ _).2
    ⟨R.left.mark m, (PEquiv.mem_iff_mem _).2 (mem_exclusion_marks.2 ⟨rfl, _, hL⟩), hL⟩,
    mem_exclusion_marks.2 ⟨rfl, R.left.mark m, (PEquiv.mem_iff_mem _).2 hL⟩⟩

lemma arcs_le_through : L₀.arcs ≤ R.through.arcs := fun j j' hj => by
  have hL := (R.arcs_iff j j').2 hj
  exact (PEquiv.mem_trans _ _ _ _).2 ⟨R.right.arc j', (PEquiv.mem_trans _ _ _ _).2
    ⟨R.left.arc j, (PEquiv.mem_iff_mem _).2 (mem_exclusion_arcs.2 ⟨rfl, _, hL⟩), hL⟩,
    mem_exclusion_arcs.2 ⟨rfl, R.left.arc j, (PEquiv.mem_iff_mem _).2 hL⟩⟩

lemma crossings_le_through : L₀.crossings ≤ R.through.crossings := fun c c' hc => by
  have hL : c' ∈ L.crossings c := R.crossings_eq ▸ hc
  exact (PEquiv.mem_trans _ _ _ _).2 ⟨c', (PEquiv.mem_trans _ _ _ _).2
    ⟨c, (PEquiv.mem_iff_mem _).2 (mem_exclusion_crossings.2 ⟨rfl, _, hL⟩), hL⟩,
    mem_exclusion_crossings.2 ⟨rfl, c, (PEquiv.mem_iff_mem _).2 hL⟩⟩

/-- Out of the finer marking, across and into the finer one. -/
abbrev back : DiagramMatching D D' :=
  ((L.exclusion R.addsInside).trans L₀ rfl).trans (L.symm.exclusion R.addsInside').symm rfl

lemma marks_le_back : L.marks ≤ R.back.marks := fun x x' hx => by
  obtain ⟨m, rfl⟩ := R.addsInside.marks _ _ hx
  obtain ⟨m', rfl⟩ := R.addsInside'.marks x' (R.left.mark m) ((PEquiv.mem_iff_mem _).2 hx)
  exact (PEquiv.mem_trans _ _ _ _).2 ⟨m', (PEquiv.mem_trans _ _ _ _).2
    ⟨m, mem_exclusion_marks.2 ⟨rfl, _, hx⟩, (R.marks_iff m m').1 hx⟩,
    (PEquiv.mem_iff_mem _).2 (mem_exclusion_marks.2 ⟨rfl, _, (PEquiv.mem_iff_mem _).2 hx⟩)⟩

lemma arcs_le_back : L.arcs ≤ R.back.arcs := fun x x' hx => by
  obtain ⟨j, rfl⟩ := R.addsInside.arcs _ _ hx
  obtain ⟨j', rfl⟩ := R.addsInside'.arcs x' (R.left.arc j) ((PEquiv.mem_iff_mem _).2 hx)
  exact (PEquiv.mem_trans _ _ _ _).2 ⟨j', (PEquiv.mem_trans _ _ _ _).2
    ⟨j, mem_exclusion_arcs.2 ⟨rfl, _, hx⟩, (R.arcs_iff j j').1 hx⟩,
    (PEquiv.mem_iff_mem _).2 (mem_exclusion_arcs.2 ⟨rfl, _, (PEquiv.mem_iff_mem _).2 hx⟩)⟩

lemma crossings_le_back : L.crossings ≤ R.back.crossings := fun c c' hc => by
  exact (PEquiv.mem_trans _ _ _ _).2 ⟨c', (PEquiv.mem_trans _ _ _ _).2
    ⟨c, mem_exclusion_crossings.2 ⟨rfl, _, hc⟩, R.crossings_eq.symm ▸ hc⟩,
    (PEquiv.mem_iff_mem _).2
      (mem_exclusion_crossings.2 ⟨rfl, _, (PEquiv.mem_iff_mem _).2 hc⟩)⟩

variable {I : L₀.marking.Chain →ₗ[ℚ] L.marking.Chain}

/-- The map carried to the coarser markings induces what the map induces. -/
lemma induces_project_comp (hI : L.IsInclusion n R.addsInside I) (hf : L.IsChainMap n p q f)
    (hp : resolutionParity D + p = resolutionParity D') {φ : GradedMap n D D'}
    (hφ : L.Induces n q f φ) : L₀.Induces n q (R.right.project ∘ₗ f ∘ₗ I) φ := by
  refine ⟨hφ.1, fun i j w => ?_⟩
  obtain ⟨u, hu⟩ := L₀.marking.exists_isCycleOver L₀.circleMarks_pos n w
  have hfI : L.marking.forget L.circleMarks_pos (I u) = L₀.marking.forget L₀.circleMarks_pos u := by
    rw [← R.left.forget_project L₀.circleMarks_pos, hI.project_apply]
  have hIu : L.marking.IsCycleOver L.circleMarks_pos n i j (I u) (w : CubeChain D) := by
    have h := hI.isChainMap.isCycleOver (add_zero _) hu
    rw [add_zero] at h
    exact ⟨h.1, hfI.trans hu.2.1, h.2.2⟩
  have e : L₀.marking'.forget L₀.circleMarks_pos' (R.right.project (f (I u))) =
      L.marking'.forget L.circleMarks_pos' (f (I u)) :=
    R.right.forget_project L₀.circleMarks_pos' L.circleMarks_pos' _
  exact ⟨u, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2,
    show _ ∈ complexCycles n D' i (j + q) from e.symm ▸ hf.forget_mem_complexCycles hp hIu,
    (hφ.apply_eq hf hp w hIu).trans (congrArg Submodule.Quotient.mk (Subtype.ext e.symm))⟩

/-- The map carried to the coarser markings is a chain map. -/
lemma isChainMap_project_comp (hI : L.IsInclusion n R.addsInside I) (hf : L.IsChainMap n p q f) :
    L₀.IsChainMap n p q (R.right.project ∘ₗ f ∘ₗ I) := by
  have hc := IsChainMap.comp (L := (L.exclusion R.addsInside).symm.trans L rfl)
    (L' := L.symm.exclusion R.addsInside') rfl (L.symm.isChainMap_project n R.addsInside')
    (IsChainMap.comp (L := (L.exclusion R.addsInside).symm) (L' := L) rfl hf hI.isChainMap)
  rw [zero_add p, add_zero p, zero_add q, add_zero q] at hc
  exact IsChainMap.restrict (L := R.through) hc (σ := L₀.crossings) (τ := L₀.marks)
    (α := L₀.arcs) (hσ := R.crossings_le_through) (hslot := L₀.slot_eq) (harc := L₀.arc_eq)
    R.marks_le_through R.arcs_le_through

/-- A null map carried to the coarser markings is null. -/
lemma isNullHomotopic_project_comp (hI : L.IsInclusion n R.addsInside I)
    (hf : L.IsNullHomotopic n p q f) :
    L₀.IsNullHomotopic n p q (R.right.project ∘ₗ f ∘ₗ I) := by
  have hc := IsChainMap.comp_isNullHomotopic (L := (L.exclusion R.addsInside).symm.trans L rfl)
    (L' := L.symm.exclusion R.addsInside') rfl (L.symm.isChainMap_project n R.addsInside')
    (IsNullHomotopic.comp (L := (L.exclusion R.addsInside).symm) (L' := L) rfl hf hI.isChainMap)
  rw [zero_add p, add_zero p, zero_add q, add_zero q] at hc
  exact IsNullHomotopic.restrict (L := R.through) hc (σ := L₀.crossings) (τ := L₀.marks)
    (α := L₀.arcs) (hσ := R.crossings_le_through) (hslot := L₀.slot_eq) (harc := L₀.arc_eq)
    R.marks_le_through R.arcs_le_through

/-- A map is null if carried to the coarser markings it is. -/
lemma isNullHomotopic_of_project_comp {I' : L₀.marking'.Chain →ₗ[ℚ] L.marking'.Chain}
    (hI : L.IsInclusion n R.addsInside I) (hI' : L.symm.IsInclusion n R.addsInside' I')
    (hf : L.IsChainMap n p q f)
    (hg : L₀.IsNullHomotopic n p q (R.right.project ∘ₗ f ∘ₗ I)) :
    L.IsNullHomotopic n p q f := by
  set g := R.right.project ∘ₗ f ∘ₗ I
  have hback := IsChainMap.comp_isNullHomotopic (L := (L.exclusion R.addsInside).trans L₀ rfl)
    (L' := (L.symm.exclusion R.addsInside').symm) rfl hI'.isChainMap
    (IsNullHomotopic.comp (L := L.exclusion R.addsInside) (L' := L₀) rfl hg
      (L.isChainMap_project n R.addsInside))
  rw [zero_add p, add_zero p, zero_add q, add_zero q] at hback
  have h₁ : L.IsNullHomotopic n p q (I' ∘ₗ g ∘ₗ R.left.project) :=
    IsNullHomotopic.restrict (L := R.back) hback (σ := L.crossings) (τ := L.marks)
      (α := L.arcs) (hσ := R.crossings_le_back) (hslot := L.slot_eq) (harc := L.arc_eq)
      R.marks_le_back R.arcs_le_back
  have hA := IsNullHomotopic.comp (L := L) (L' := L.symm.source) rfl hI'.isNullHomotopic hf
  rw [add_zero p, add_zero q] at hA
  have hA' := IsNullHomotopic.restrict_trans_source hA
  have hB := IsNullHomotopic.comp (L := L.source) (L' := L) rfl hA' hI.isChainMap_comp
  rw [zero_add p, zero_add q] at hB
  have hC := IsChainMap.comp_isNullHomotopic (L := L.source) (L' := L) rfl hf hI.isNullHomotopic
  rw [zero_add p, zero_add q] at hC
  have hsum := (h₁.sub (IsNullHomotopic.restrict_source_trans hB)).sub
    (IsNullHomotopic.restrict_source_trans hC)
  refine (congrArg (L.IsNullHomotopic n p q) ?_).mp hsum
  refine LinearMap.ext fun v => ?_
  show I' (g (R.left.project v)) - (I' (R.right.project (f (I (R.left.project v)))) -
    f (I (R.left.project v))) - f (I (R.left.project v) - v) = f v
  rw [map_sub]
  show I' (R.right.project (f (I (R.left.project v)))) - _ - _ = _
  abel

include R in
/-- Every chain map on the finer markings gives one on the coarser that induces the same maps in
homology and is null-homotopic exactly when it is. -/
theorem exists_isChainMap_induces (hf : L.IsChainMap n p q f)
    (hp : resolutionParity D + p = resolutionParity D') :
    ∃ g, L₀.IsChainMap n p q g ∧ (L₀.IsNullHomotopic n p q g ↔ L.IsNullHomotopic n p q f) ∧
      ∀ φ : GradedMap n D D', L₀.Induces n q g φ ↔ L.Induces n q f φ := by
  obtain ⟨I, hI, -⟩ := exists_isInclusion n R.addsInside
  obtain ⟨I', hI', -⟩ := exists_isInclusion n R.addsInside'
  refine ⟨_, R.isChainMap_project_comp hI hf,
    ⟨R.isNullHomotopic_of_project_comp hI hI' hf, R.isNullHomotopic_project_comp hI⟩,
    fun φ => ⟨fun hφ => ?_, R.induces_project_comp hI hf hp⟩⟩
  obtain ⟨ψ, hψ⟩ := hf.exists_induces hp
  exact (R.induces_project_comp hI hf hp hψ).eq hφ (R.isChainMap_project_comp hI hf) hp ▸ hψ

end InsideRefinement

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
