import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerChains
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Merge

/-!
# All marks inside a disc can be taken away

A refinement that adds marks and arcs inside a disc is made of merges of one mark each, so its
projection has an inverse up to homotopy relative to the outside, one that carries chains of the
inside into the inside.

## Main results

* `DiagramMatching.exists_isInclusion`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open LinkMarking.Refinement

namespace LinkMarking

variable {D : LinkDiagram}

/-- Each edge has one mark more than arcs and each circle as many. -/
lemma card_internalMark_eq (μ : LinkMarking D) :
    Fintype.card μ.InternalMark =
      Fintype.card (DiagramEdge (VirtualTangleDiagram.ofLinkDiagram D)) + μ.arcs.length := by
  classical
  have hlist : ∀ {α : Type} [Fintype α] {l : List α}, l.Nodup → (∀ x, x ∈ l) → ∀ f : α → ℕ,
      (l.map f).sum = ∑ x, f x := fun hl hmem f => by
    rw [← List.sum_toFinset f hl, Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (hmem x)]
  have hlen : μ.arcs.length = (∑ x, (μ.edgeMarks x - 1)) + ∑ f, μ.circleMarks f := by
    simp [Marking.arcs, List.length_flatMap, μ.edgeArcs_eq, μ.circleArcs_eq,
      hlist Marking.nodup_edgeList Marking.mem_edgeList,
      hlist (List.nodup_finRange _) List.mem_finRange]
  have hedge : ∑ x, μ.edgeMarks x =
      (∑ x, (μ.edgeMarks x - 1)) + Fintype.card (DiagramEdge
          (VirtualTangleDiagram.ofLinkDiagram D)) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => (Nat.sub_add_cancel (μ.edgeMarks_pos_of_link x)).symm
  rw [hlen, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  omega

namespace Refinement

variable {μ ν : LinkMarking D} (R : μ.Refinement ν)

/-- A refinement that adds no arc adds no mark. -/
lemma mark_retract_of_arc_surjective (h : Function.Surjective R.arc) (x : ν.InternalMark) :
    R.mark (R.retract x) = x := by
  classical
  have hb : Function.Bijective R.retract :=
    (Fintype.bijective_iff_surjective_and_card R.retract).2 ⟨R.retract_surjective, by
      rw [card_internalMark_eq, card_internalMark_eq]
      exact congrArg _ (Fintype.card_fin μ.arcs.length ▸ Fintype.card_fin ν.arcs.length ▸
        (Fintype.card_of_bijective ⟨R.strictMono_arc.injective, h⟩).symm)⟩
  exact hb.1 (R.retract_mark _)

lemma mem_range_row_of_arc_surjective (h : Function.Surjective R.arc) (r : Fin ν.numRows) :
    r ∈ Set.range R.row := by
  induction r using Fin.addCases with
  | left a => exact ⟨_, R.row_castAdd a⟩
  | right k =>
    obtain ⟨l, rfl⟩ := h k
    exact ⟨_, R.row_natAdd l⟩

lemma lift_project_of_arc_surjective (h : Function.Surjective R.arc) (v : ν.Chain) :
    R.lift (R.project v) = v := by
  funext t T
  obtain ⟨S, rfl⟩ := R.exists_map_row_eq (T := T) fun r _ => mem_range_row_of_arc_surjective R h r
  rw [R.lift_map, R.project_apply]
  show rename R.mark (rename R.retract _) = _
  rw [rename_rename, show R.mark ∘ R.retract = id from
    funext (mark_retract_of_arc_surjective R h), rename_id_apply]

/-- Where one mark is merged, dividing by the difference of the ends of its arc is possible and
lowers degrees by two. -/
lemma exists_arcSection {j : Fin ν.arcs.length} {d : ν.InternalMark}
    (hd : ∀ x, x ∈ Set.range R.mark ↔ x ≠ d) {a b : ν.InternalMark}
    (hj : ν.arcs.get j = (X a, X b)) (hab : a ≠ b) (hr : R.retract a = R.retract b) :
    ∃ e : R.ArcSection j, (∀ u, e.lift u = rename R.mark u) ∧
      ∀ (u : ν.Ring) (k : ℤ), HasTotalDegree u k → HasTotalDegree (e.quot u) (k - 2) := by
  classical
  let g : Option μ.InternalMark → ν.InternalMark := fun o => o.elim d R.mark
  have hg : Function.Bijective g := by
    refine ⟨?_, fun x => ?_⟩
    · rintro (_ | y) (_ | y') h
      · rfl
      · exact absurd h.symm ((hd _).1 ⟨y', rfl⟩)
      · exact absurd h ((hd _).1 ⟨y, rfl⟩)
      · exact congrArg some (Function.LeftInverse.injective R.retract_mark h)
    · by_cases hx : x = d
      · exact ⟨none, hx.symm⟩
      · obtain ⟨y, rfl⟩ := (hd x).2 hx
        exact ⟨some y, rfl⟩
  let ε : Option μ.InternalMark ≃ ν.InternalMark := Equiv.ofBijective g hg
  let p : MvPolynomial μ.InternalMark (MvPolynomial (Fin 0) ℚ) := X (R.retract d)
  have hπ : substitution ε p = rename R.retract := by
    refine MvPolynomial.algHom_ext fun x => ?_
    obtain ⟨o, rfl⟩ := ε.surjective x
    cases o with
    | none => exact (substitution_X_none ε p).trans (rename_X R.retract d).symm
    | some y =>
      exact (substitution_X_some ε p y).trans
        ((rename_X R.retract (R.mark y)).trans (congrArg X (R.retract_mark y))).symm
  have hfix : ∀ x, x ≠ d → R.mark (R.retract x) = x := fun x hx => by
    obtain ⟨y, rfl⟩ := (hd x).2 hx
    rw [R.retract_mark]
  have hform : exclusionForm ε p = X d - X (R.mark (R.retract d)) := by
    show X d - rename _ (X (R.retract d)) = _
    rw [rename_X]
    rfl
  have hdiff : ν.arcDiff j = X a - X b := by unfold LinkMarking.arcDiff; rw [hj]
  have hβ : (fun _ : Fin (0 + 1) => ν.arcDiff j) 0 = exclusionForm ε p ∨
      (fun _ : Fin (0 + 1) => ν.arcDiff j) 0 = -exclusionForm ε p := by
    simp only [hdiff, hform]
    have : a = d ∨ b = d := by
      by_contra hc
      rw [not_or] at hc
      exact hab (((hfix a hc.1).symm.trans (congrArg R.mark hr)).trans (hfix b hc.2))
    rcases this with rfl | rfl
    · left
      rw [hr, hfix b hab.symm]
    · right
      rw [← hr, hfix a hab, neg_sub]
  have key : ∀ π : ν.Ring →ₐ[MvPolynomial (Fin 0) ℚ] μ.Ring, π = substitution ε p →
      ∃ s : RowSection π (ν.arcDiff j), (∀ u, s.lift u = rename (fun i => ε (some i)) u) ∧
        ∀ (u : ν.Ring) (k : ℤ), HasTotalDegree u k → HasTotalDegree (s.quot u) (k - 2) := by
    rintro _ rfl
    exact ⟨exclusionSection (b := fun _ : Fin (0 + 1) => ν.arcDiff j) (r := 0) hβ,
      exclusionSection_lift hβ,
      fun u k hu => hasTotalDegree_exclusionSection_quot hβ (hasTotalDegree_X _) hu⟩
  obtain ⟨s, hs, hsq⟩ := key _ hπ.symm
  have hε : (fun i => ε (some i)) = R.mark := funext fun i => rfl
  exact ⟨s, fun u => (hs u).trans (by rw [hε]), hsq⟩

end Refinement

/-- An arc left out by a refinement has two different ends, and either of them can be merged into
the other. -/
lemma exists_merge_of_notMem {μ ν : LinkMarking D} (R : μ.Refinement ν)
    (hμ : ∀ k, 0 < μ.circleMarks k) (hν : ∀ k, 0 < ν.circleMarks k) {j : Fin ν.arcs.length}
    (hj : j ∉ Set.range R.arc) :
    ∃ a b, a ≠ b ∧ ν.arcs.get j = (X a, X b) ∧ ∀ d, d = a ∨ d = b →
      ∃ (μ₁ : LinkMarking D) (R₁ : μ₁.Refinement ν),
        R₁.retract a = R₁.retract b ∧ ν.IsMerge j d μ₁ R₁ := by
  obtain ⟨⟨x, k⟩ | ⟨f, k⟩, hm, e⟩ := ν.mem_arcs.1 (List.get_mem ν.arcs j)
  · have hk : (k : ℕ) ≠ 0 := hm
    let q : Fin (ν.edgeMarks x) := ⟨(k : ℕ) - 1, (Nat.sub_le _ _).trans_lt k.2⟩
    have hq : (q : ℕ) + 1 < ν.edgeMarks x := by show (k : ℕ) - 1 + 1 < _; omega
    have hkq : k = ⟨(q : ℕ) + 1, hq⟩ := Fin.ext (by show (k : ℕ) = (k : ℕ) - 1 + 1; omega)
    refine ⟨.inl ⟨x, k⟩, .inl ⟨x, q⟩, fun he => ?_, e, fun d hd => ?_⟩
    · have h' : (k : ℕ) = (k : ℕ) - 1 :=
        congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inl.inj he)).2)
      omega
    · rw [hkq] at hd e ⊢
      obtain ⟨μ₁, j', R₁, hj', hret, hM⟩ := ν.exists_merge_edge hν x q hq hd.symm
      obtain rfl : j' = j := ν.arc_ext (by rw [hj', e]; rfl)
      exact ⟨μ₁, R₁, hret, hM⟩
  · have hk : (k : ℕ) ≠ 0 := fun h0 => hj ⟨μ.circleRow hμ f, by
      refine (R.arc_circleRow hμ hν f).trans (ν.arc_ext ?_)
      rw [ν.circleRow_get, e, show k = ⟨0, hν f⟩ from Fin.ext h0]⟩
    refine ⟨ν.neighbour (.inr ⟨f, k⟩), .inr ⟨f, k⟩, fun he => ?_, e, fun d hd => ?_⟩
    · have h' : ((k : ℕ) + 1) % ν.circleMarks f = k :=
        congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj he)).2)
      rcases lt_or_eq_of_le (show (k : ℕ) + 1 ≤ ν.circleMarks f by omega) with h | h
      · rw [Nat.mod_eq_of_lt h] at h'; omega
      · rw [h, Nat.mod_self] at h'; omega
    · obtain ⟨μ₁, j', R₁, hj', hret, hM⟩ := ν.exists_merge_circle hν f k hk hd.symm
      obtain rfl : j' = j := ν.arc_ext (by rw [hj', e])
      exact ⟨μ₁, R₁, hret, hM⟩

end LinkMarking

namespace DiagramMatching

variable {D D' : LinkDiagram} (n : ℕ)

/-- A refinement that adds no arc is undone by the lift. -/
lemma exists_isInclusion_of_surjective {L : DiagramMatching D D'} {μ : LinkMarking D}
    {R : μ.Refinement L.marking} (h : L.AddsInside R) (hs : Function.Surjective R.arc) :
    ∃ I, L.IsInclusion n h I ∧ ∀ A, L.HasInnerMarks n A →
      ∀ u ∈ (L.coarsen h).innerChains (R.retract '' A), I u ∈ L.innerChains A := by
  have hLP := R.lift_project_of_arc_surjective hs
  have key : ∀ (A : μ.Chain → μ.Chain) (B : L.marking.Chain → L.marking.Chain),
      (∀ v, R.project (B v) = A (R.project v)) → ∀ u, R.lift (A u) = B (R.lift u) :=
    fun A B hAB u => by
      conv_lhs => rw [← R.project_lift u, ← hAB, hLP]
  refine ⟨R.lift, ⟨R.project_lift, ⟨?_, fun p₀ i j u hu => ?_, ?_, 0,
    isOutsideLinear_zero _ _ _, fun p₀ i j u _ s S a b hne => absurd (by simp) hne, ?_⟩, ?_⟩,
    fun A _ u hu => R.lift_mem_chainsOn (fun x hx => (R.mark_retract_of_arc_surjective hs x).symm ▸
      hx) ((innerChains_coarsen _).le hu)⟩
  · refine isOutsideLinear_of_skew (ε := (-1 : ℚ) ^ (0 : ℕ)) (δ := (-1 : ℚ) ^ (0 : ℕ)) rfl rfl
      (fun x m hm u => ?_) (fun r r' hr => ?_) fun c c' hc => ?_
    · obtain ⟨rfl, -⟩ := mem_exclusion_marks.1 ((PEquiv.mem_iff_mem _).1 hm)
      exact R.lift_X_smul x u
    · obtain ⟨rfl, -⟩ := rowsMatch_exclusion (rowsMatch_symm hr)
      rw [pow_zero]
      exact ⟨.of_apply fun u => (key _ _ (R.project_rowUp r) u).trans (one_smul _ _).symm,
        .of_apply fun u => (key _ _ (R.project_rowDown r) u).trans (one_smul _ _).symm⟩
    · obtain ⟨rfl, -⟩ := mem_exclusion_crossings.1 ((PEquiv.mem_iff_mem _).1 hc)
      rw [pow_zero]
      exact ⟨.of_apply fun u => (key _ _ (R.project_wideUp c) u).trans (one_smul _ _).symm,
        .of_apply fun u => (key _ _ (R.project_wideDown c) u).trans (one_smul _ _).symm⟩
  · show R.lift u ∈ L.marking.part n (p₀ + 0) (i + 0) (j + 0)
    rw [add_zero, add_zero, add_zero]
    exact R.lift_mem_part n hu
  · refine LinearMap.ext fun u => ?_
    show L.marking.totalDifferential n (R.lift u) =
      (-1 : ℚ) ^ (0 : ℕ) • R.lift (μ.totalDifferential n u)
    rw [pow_zero, one_smul]
    exact (key _ _ (R.project_totalDifferential n) u).symm
  · rw [LinearMap.comp_zero, LinearMap.zero_comp, smul_zero, add_zero]
    exact LinearMap.ext fun u => sub_eq_zero.2 (key _ _ (R.project_edgeDifferential n) u).symm
  · refine ⟨0, 0, isOutsideLinear_zero _ _ _,
      fun p₀ i j v _ s S a b hne => absurd (by simp) hne, ?_, isOutsideLinear_zero _ _ _,
      fun p₀ i j v _ s S a b hne => absurd (by simp) hne, ?_⟩
    · rw [LinearMap.comp_zero, LinearMap.zero_comp, smul_zero]
    · simp only [LinearMap.comp_zero, LinearMap.zero_comp, smul_zero, add_zero]
      exact LinearMap.ext fun v => sub_eq_zero.2 (hLP v)

/-- Inclusions along two refinements compose to one along their composite. -/
lemma IsInclusion.comp {L : DiagramMatching D D'} {μ μ₁ : LinkMarking D}
    {R₁ : μ₁.Refinement L.marking} {h₁ : L.AddsInside R₁} {R₂ : μ.Refinement μ₁}
    {h₂ : (L.coarsen h₁).AddsInside R₂} {R : μ.Refinement L.marking} {h : L.AddsInside R}
    {I₁ : μ₁.Chain →ₗ[ℚ] L.marking.Chain} {I₂ : μ.Chain →ₗ[ℚ] μ₁.Chain}
    (hI₁ : L.IsInclusion n h₁ I₁) (hI₂ : (L.coarsen h₁).IsInclusion n h₂ I₂)
    (hmark : ∀ x, R₁.mark (R₂.mark x) = R.mark x) (harc : ∀ i, R₁.arc (R₂.arc i) = R.arc i)
    (hproj : ∀ v, R₂.project (R₁.project v) = R.project v) :
    L.IsInclusion n h (I₁ ∘ₗ I₂) := by
  have hA : ∀ (x : μ.InternalMark) m', m' ∈ L.marks (R.mark x) →
      m' ∈ L.marks (R₁.mark (R₂.mark x)) := fun x m' hx => by rwa [hmark]
  have hB : ∀ (i : Fin μ.arcs.length) j', j' ∈ L.arcs (R.arc i) →
      j' ∈ L.arcs (R₁.arc (R₂.arc i)) := fun i j' hi => by rwa [harc]
  refine ⟨fun u => ?_, ?_, ?_⟩
  · show R.project (I₁ (I₂ u)) = u
    rw [← hproj, hI₁.project_apply]
    exact hI₂.project_apply u
  · have hc := IsChainMap.comp (L := ((L.coarsen h₁).exclusion h₂).symm)
      (L' := (L.exclusion h₁).symm) rfl hI₁.isChainMap hI₂.isChainMap
    rw [show (0 : ZMod 2) + 0 = 0 from rfl, show (0 : ℤ) + 0 = 0 from rfl] at hc
    have h' := IsChainMap.restrict
      (L := (((L.coarsen h₁).exclusion h₂).symm).trans (L.exclusion h₁).symm rfl) hc
      (σ := (L.exclusion h).symm.crossings)
      (τ := (L.exclusion h).symm.marks) (α := (L.exclusion h).symm.arcs)
      (hσ := fun c c' hcc => by
        obtain ⟨rfl, d, hd⟩ := mem_exclusion_crossings.1 ((PEquiv.mem_iff_mem _).1 hcc)
        exact (PEquiv.mem_trans _ _ _ _).2
          ⟨c, (PEquiv.mem_iff_mem _).2 (mem_exclusion_crossings.2 ⟨rfl, d, hd⟩),
            (PEquiv.mem_iff_mem _).2 (mem_exclusion_crossings.2 ⟨rfl, d, hd⟩)⟩)
      (hslot := (L.exclusion h).symm.slot_eq) (harc := (L.exclusion h).symm.arc_eq)
      (fun x m hm => by
        obtain ⟨rfl, m', hm'⟩ := mem_exclusion_marks.1 ((PEquiv.mem_iff_mem _).1 hm)
        exact (PEquiv.mem_trans _ _ _ _).2
          ⟨R₂.mark x, (PEquiv.mem_iff_mem _).2
              (mem_exclusion_marks.2 ⟨rfl, m', mem_coarsen_marks.2 (hA x m' hm')⟩),
            (PEquiv.mem_iff_mem _).2 (mem_exclusion_marks.2 ⟨hmark x, m', hm'⟩)⟩)
      (fun i k hk => by
        obtain ⟨rfl, k', hk'⟩ := mem_exclusion_arcs.1 ((PEquiv.mem_iff_mem _).1 hk)
        exact (PEquiv.mem_trans _ _ _ _).2
          ⟨R₂.arc i, (PEquiv.mem_iff_mem _).2
              (mem_exclusion_arcs.2 ⟨rfl, k', mem_coarsen_arcs.2 (hB i k' hk')⟩),
            (PEquiv.mem_iff_mem _).2 (mem_exclusion_arcs.2 ⟨harc i, k', hk'⟩)⟩)
    exact h'
  · have hn := IsChainMap.comp_isNullHomotopic
      (L := (L.exclusion h₁).trans (L.coarsen h₁).source rfl) (L' := (L.exclusion h₁).symm) rfl
      hI₁.isChainMap (IsNullHomotopic.comp (L := L.exclusion h₁) (L' := (L.coarsen h₁).source) rfl
        hI₂.isNullHomotopic (L.isChainMap_project n h₁))
    rw [show (0 : ZMod 2) + 0 + 0 = 0 from rfl, show (0 : ℤ) + 0 + 0 = 0 from rfl] at hn
    have h' := IsNullHomotopic.restrict
      (L := ((L.exclusion h₁).trans (L.coarsen h₁).source rfl).trans (L.exclusion h₁).symm rfl) hn
      (σ := L.source.crossings) (τ := L.source.marks) (α := L.source.arcs)
      (hσ := fun c c' hcc => by
        obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 hcc
        obtain rfl := L.crossings.inj hd ((PEquiv.mem_iff_mem _).1 hd')
        exact (PEquiv.mem_trans _ _ _ _).2 ⟨c, (PEquiv.mem_trans _ _ _ _).2
          ⟨c, mem_exclusion_crossings.2 ⟨rfl, d, hd⟩, mem_source_crossings hd⟩,
          (PEquiv.mem_iff_mem _).2 (mem_exclusion_crossings.2 ⟨rfl, d, hd⟩)⟩)
      (hslot := L.source.slot_eq) (harc := L.source.arc_eq)
      (fun m m'' hm => by
        obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 hm
        obtain rfl := L.marks.inj hd ((PEquiv.mem_iff_mem _).1 hd')
        obtain ⟨x, rfl⟩ := h₁.marks _ _ hd
        exact (PEquiv.mem_trans _ _ _ _).2 ⟨x, (PEquiv.mem_trans _ _ _ _).2
          ⟨x, mem_exclusion_marks.2 ⟨rfl, d, hd⟩, mem_source_marks (mem_coarsen_marks.2 hd)⟩,
          (PEquiv.mem_iff_mem _).2 (mem_exclusion_marks.2 ⟨rfl, d, hd⟩)⟩)
      (fun i i'' hi => by
        obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 hi
        obtain rfl := L.arcs.inj hd ((PEquiv.mem_iff_mem _).1 hd')
        obtain ⟨k, rfl⟩ := h₁.arcs _ _ hd
        exact (PEquiv.mem_trans _ _ _ _).2 ⟨k, (PEquiv.mem_trans _ _ _ _).2
          ⟨k, mem_exclusion_arcs.2 ⟨rfl, d, hd⟩, (PEquiv.mem_trans _ _ _ _).2
            ⟨d, mem_coarsen_arcs.2 hd, (PEquiv.mem_iff_mem _).2 (mem_coarsen_arcs.2 hd)⟩⟩,
          (PEquiv.mem_iff_mem _).2 (mem_exclusion_arcs.2 ⟨rfl, d, hd⟩)⟩)
    have e : (I₁ ∘ₗ I₂) ∘ₗ R.project - LinearMap.id =
        I₁ ∘ₗ (I₂ ∘ₗ R₂.project - LinearMap.id) ∘ₗ R₁.project +
          (I₁ ∘ₗ R₁.project - LinearMap.id) := by
      refine LinearMap.ext fun v => ?_
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.id_apply, map_sub, hproj]
      abel
    exact (congrArg (L.source.IsNullHomotopic n (0 : ZMod 2) (0 : ℤ)) e).mpr
      (IsNullHomotopic.add (L := L.source) h' hI₁.isNullHomotopic)

/-- A refinement that adds marks and arcs inside only has an inverse of its projection up to
homotopy relative to the outside that carries chains of the inside into the inside. -/
theorem exists_isInclusion {L : DiagramMatching D D'} {μ : LinkMarking D}
    {R : μ.Refinement L.marking} (h : L.AddsInside R) :
    ∃ I, L.IsInclusion n h I ∧ ∀ A, L.HasInnerMarks n A →
      ∀ u ∈ (L.coarsen h).innerChains (R.retract '' A), I u ∈ L.innerChains A := by
  classical
  suffices ∀ N (L : DiagramMatching D D') (R : μ.Refinement L.marking) (h : L.AddsInside R),
      L.marking.arcs.length = N → ∃ I, L.IsInclusion n h I ∧ ∀ A, L.HasInnerMarks n A →
        ∀ u ∈ (L.coarsen h).innerChains (R.retract '' A), I u ∈ L.innerChains A from
    this _ L R h rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro L R h hN
  by_cases hs : Function.Surjective R.arc
  · exact exists_isInclusion_of_surjective n h hs
  obtain ⟨j, hj⟩ := not_forall.1 hs
  obtain ⟨a, b, hab, hget, hmerge⟩ := LinkMarking.exists_merge_of_notMem R h.circleMarks_pos
    L.circleMarks_pos (j := j) hj
  have hRab : R.retract a = R.retract b := by
    have := R.arc_retract_of_notMem j hj
    rw [hget, rename_X, rename_X] at this
    exact X_injective this
  obtain ⟨d, hd, hdR⟩ : ∃ d, (d = a ∨ d = b) ∧ d ∉ Set.range R.mark := by
    by_cases ha : a ∈ Set.range R.mark
    · refine ⟨b, .inr rfl, ?_⟩
      rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := ha
      rw [R.retract_mark, R.retract_mark] at hRab
      exact hab (congrArg R.mark hRab)
    · exact ⟨a, .inl rfl, ha⟩
  obtain ⟨μ₁, R₁, hab₁, hM⟩ := hmerge d hd
  have hret : ∀ x, R.retract (R₁.mark (R₁.retract x)) = R.retract x := by
    have hfix : ∀ x, x ≠ d → R₁.mark (R₁.retract x) = x := fun x hx => by
      obtain ⟨y, rfl⟩ := (hM.range_mark x).2 hx
      rw [R₁.retract_mark]
    intro x
    by_cases hx : x = d
    · subst hx
      rcases hd with rfl | rfl
      · rw [hab₁, hfix b hab.symm, hRab]
      · rw [← hab₁, hfix a hab, hRab]
    · rw [hfix x hx]
  have hcomp : ∀ P : L.marking.Ring,
      rename (R.retract ∘ R₁.mark) (rename R₁.retract P) = rename R.retract P := fun P => by
    rw [rename_rename]
    exact congrArg (fun g => rename g P) (funext hret)
  choose arc₂ harc₂ using fun i =>
    (hM.range_arc (R.arc i)).2 fun e => hj ⟨i, e⟩
  let R₂ : μ.Refinement μ₁ :=
    { mark := R₁.retract ∘ R.mark
      retract := R.retract ∘ R₁.mark
      retract_mark := fun m => (hret _).trans (R.retract_mark m)
      toMark_retract := fun y => by
        show μ.toMark (R.retract (R₁.mark y)) = μ₁.toMark y
        rw [R.toMark_retract, ← R₁.toMark_retract, R₁.retract_mark]
      arc := arc₂
      strictMono_arc := fun i i' hlt => R₁.strictMono_arc.lt_iff_lt.1 (by
        rw [harc₂, harc₂]; exact R.strictMono_arc hlt)
      slotVariable_retract := fun y => by
        rw [← R₁.slotVariable_retract, hcomp, R.slotVariable_retract]
      arc_retract := fun i => by
        rw [← (R₁.arc_retract (arc₂ i)).1, ← (R₁.arc_retract (arc₂ i)).2, hcomp, hcomp, harc₂]
        exact R.arc_retract i
      arc_retract_of_notMem := fun k hk => by
        rw [← (R₁.arc_retract k).1, ← (R₁.arc_retract k).2, hcomp, hcomp]
        exact R.arc_retract_of_notMem _ fun ⟨i, hi⟩ =>
          hk ⟨i, R₁.strictMono_arc.injective ((harc₂ i).trans hi)⟩
      arc_circleRow := fun hμ' hμ₁ f => R₁.strictMono_arc.injective (by
        rw [harc₂, R.arc_circleRow hμ' L.circleMarks_pos, R₁.arc_circleRow hμ₁ L.circleMarks_pos]) }
  have hmark₂ : ∀ x, R₁.mark (R₂.mark x) = R.mark x := fun x => by
    obtain ⟨y, hy⟩ := (hM.range_mark (R.mark x)).2 fun e => hdR ⟨x, e⟩
    show R₁.mark (R₁.retract (R.mark x)) = R.mark x
    rw [← hy, R₁.retract_mark]
  have h₁ : L.AddsInside R₁ := ⟨hM.circleMarks_pos,
    fun m m' hm => (hM.range_mark m).2 fun e => hdR (e ▸ h.marks m m' hm),
    fun i i' hi => (hM.range_arc i).2 fun e => hj (e ▸ h.arcs i i' hi)⟩
  have h₂ : (L.coarsen h₁).AddsInside R₂ := ⟨h.circleMarks_pos, fun y y' hy => by
      obtain ⟨x, hx⟩ := h.marks _ _ (mem_coarsen_marks.1 hy)
      exact ⟨x, (congrArg R₁.retract hx).trans (R₁.retract_mark y)⟩,
    fun i i' hi => by
      obtain ⟨k, hk⟩ := h.arcs _ _ (mem_coarsen_arcs.1 hi)
      exact ⟨k, R₁.strictMono_arc.injective ((harc₂ k).trans hk)⟩⟩
  have hrow : ∀ r, R₁.row (R₂.row r) = R.row r := fun r => by
    induction r using Fin.addCases with
    | left r => erw [R₂.row_castAdd, R₁.row_castAdd, R.row_castAdd]
    | right i =>
      erw [R₂.row_natAdd, R₁.row_natAdd, R.row_natAdd]
      exact congrArg _ (harc₂ i)
  have hproj : ∀ v, R₂.project (R₁.project v) = R.project v := fun v => by
    funext t S
    rw [R₂.project_apply, R₁.project_apply, R.project_apply, Finset.map_map]
    refine (hcomp _).trans (congrArg (fun T => rename R.retract (v t T)) ?_)
    exact congrArg (Finset.map · S) (Function.Embedding.ext hrow)
  have hlt : μ₁.arcs.length < N := by
    have := eq_add_one_of_range R₁.strictMono_arc hM.range_arc
    omega
  obtain ⟨I₂, hI₂, hin₂⟩ := ih μ₁.arcs.length hlt (L.coarsen h₁) R₂ h₂ rfl
  obtain ⟨e, he, hq⟩ := R₁.exists_arcSection hM.range_mark hget hab hab₁
  refine ⟨_, (isInclusion_inclusion n e h₁ he hq hM.range_arc).comp n hI₂ hmark₂ harc₂ hproj,
    fun A hA u hu => ?_⟩
  have hj₁ : j ∉ Set.range R₁.arc := fun hj' => (hM.range_arc j).1 hj' rfl
  refine inclusion_mem_innerChains e h₁ he hj₁ hA (fun x hx => hA.mark_retract_mem h₁ hget hab hd
    hab₁ (fun y hy => ?_) hj₁ hx) (hin₂ _ hA.coarsen u ?_)
  · obtain ⟨z, rfl⟩ := (hM.range_mark y).2 hy
    rw [R₁.retract_mark]
  have himage : R₂.retract '' (R₁.retract '' A) = R.retract '' A :=
    (Set.image_image _ _ _).trans (Set.image_congr fun x _ => hret x)
  refine (innerChains_coarsen (h := h₂) _).ge ((congrArg₂
    (fun B ρ => u ∈ μ.chainsOn B ρ ↑L.innerCrossings) himage.symm (Set.ext fun r => ?_)).mp
    ((innerChains_coarsen (h := h) _).le hu))
  show R.row r ∈ L.innerRows ↔ R₂.row r ∈ (L.coarsen h₁).innerRows
  exact hrow r ▸ (mem_innerRows_coarsen (h := h₁)).symm

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
