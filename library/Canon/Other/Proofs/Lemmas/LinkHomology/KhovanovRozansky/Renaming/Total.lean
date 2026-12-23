import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.SelfReplacement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.Chains
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.Vacuum

/-!
# Replacements with nothing inside

Such a replacement matches all crossings, marks and arcs, so it is a relabelling of the markings.
Its maps commute with everything: those of quantum degree zero are multiples of the renaming of
chains, and a null-homotopic one is zero, so an equivalence is a non-zero multiple.

## Main results

* `DiagramMatching.IsTotal.exists_eq_smul_renameChains`: a homotopy equivalence with nothing
  inside is a non-zero multiple of the renaming;
* `LinkMarking.isHomotopyEquivalence_renameChains`: the renaming is one.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open LinkMarking (renameChains crossingEquiv CommutesOutside)

/-- The bijection of a partial bijection that is defined everywhere, on both sides. -/
def totalEquiv {α β : Type*} (f : α ≃. β) (h : ∀ a, (f a).isSome) (h' : ∀ b, (f.symm b).isSome) :
    α ≃ β where
  toFun a := (f a).get (h a)
  invFun b := (f.symm b).get (h' b)
  left_inv _ := Option.get_of_eq_some _
    ((PEquiv.eq_some_iff f).2 (Option.some_get _).symm)
  right_inv _ := Option.get_of_eq_some _
    ((PEquiv.eq_some_iff f).1 (Option.some_get _).symm)

lemma mem_iff_totalEquiv {α β : Type*} (f : α ≃. β) (h : ∀ a, (f a).isSome)
    (h' : ∀ b, (f.symm b).isSome) {a : α} {b : β} : b ∈ f a ↔ totalEquiv f h h' a = b := by
  rw [Option.mem_def]
  exact ⟨fun e => Option.get_of_eq_some _ e, fun e => e ▸ (Option.some_get _).symm⟩

namespace DiagramMatching

variable {D D' : LinkDiagram} {L : DiagramMatching D D'}

/-- Nothing is inside the replacement: all crossings, marks and arcs of both sides are matched. -/
structure IsTotal (L : DiagramMatching D D') : Prop where
  crossings : ∀ c, (L.crossings c).isSome
  crossings_symm : ∀ c, (L.crossings.symm c).isSome
  marks : ∀ m, (L.marks m).isSome
  marks_symm : ∀ m, (L.marks.symm m).isSome
  arcs : ∀ j, (L.arcs j).isSome
  arcs_symm : ∀ j, (L.arcs.symm j).isSome

namespace IsTotal

variable (hT : L.IsTotal)

/-- The bijection of the marks. -/
def markEquiv : L.marking.InternalMark ≃ L.marking'.InternalMark :=
  totalEquiv L.marks hT.marks hT.marks_symm

lemma slot (c : Fin D.numCrossings) (k : Fin 4) :
    L.marking'.slotVariable (totalEquiv L.crossings hT.crossings hT.crossings_symm c, k) =
      rename hT.markEquiv (L.marking.slotVariable (c, k)) := by
  obtain ⟨m, m', hm, e, e'⟩ := L.slot_eq c _ ((mem_iff_totalEquiv L.crossings hT.crossings
    hT.crossings_symm).2 rfl) k
  rw [e, e', rename_X, markEquiv, (mem_iff_totalEquiv _ _ _).1 hm]

lemma arc (j : Fin L.marking.arcs.length) :
    L.marking'.arcs.get (totalEquiv L.arcs hT.arcs hT.arcs_symm j) =
      Prod.map (rename hT.markEquiv) (rename hT.markEquiv) (L.marking.arcs.get j) := by
  obtain ⟨m, m', l, l', hm, hl, e, e'⟩ := L.arc_eq j _ ((mem_iff_totalEquiv L.arcs hT.arcs
    hT.arcs_symm).2 rfl)
  rw [e, e', Prod.map_apply, rename_X, rename_X, markEquiv, (mem_iff_totalEquiv _ _ _).1 hm,
    (mem_iff_totalEquiv _ _ _).1 hl]

/-- The relabelling of the markings. -/
def relabelling : Marking.Relabelling L.marking L.marking' where
  crossing := totalEquiv L.crossings hT.crossings hT.crossings_symm
  mark := hT.markEquiv
  circle :=
    haveI : IsEmpty (Marking.MarklessCircle L.marking) :=
      ⟨fun f => (L.circleMarks_pos f.1).ne' f.2⟩
    haveI : IsEmpty (Marking.MarklessCircle L.marking') :=
      ⟨fun f => (L.circleMarks_pos' f.1).ne' f.2⟩
    Equiv.equivOfIsEmpty _ _
  isPositive_crossing c := L.isPositive_eq c _ ((mem_iff_totalEquiv _ _ _).2 rfl)
  cornerVariable_crossing c k := by
    have hp : D'.isPositive (totalEquiv L.crossings hT.crossings hT.crossings_symm c) =
        D.isPositive c := L.isPositive_eq c _ ((mem_iff_totalEquiv _ _ _).2 rfl)
    exact (congrArg (fun b : Bool => L.marking'.slotVariable
      (totalEquiv L.crossings hT.crossings hT.crossings_symm c,
        (if b then (![2, 1, 0, 3] : Fin 4 → Fin 4) else ![3, 2, 1, 0]) k)) hp).trans (hT.slot c _)
  arcs_perm := by
    refine (List.perm_ext_iff_of_nodup ?_ L.marking'.nodup_arcs).2 fun a => ?_
    · exact L.marking.nodup_arcs.map
        ((rename_injective _ hT.markEquiv.injective).prodMap
          (rename_injective _ hT.markEquiv.injective))
    · simp only [List.mem_map]
      constructor
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hb
        exact List.mem_iff_get.2 ⟨_, hT.arc j⟩
      · intro ha
        obtain ⟨j', rfl⟩ := List.mem_iff_get.1 ha
        obtain ⟨j, rfl⟩ := (totalEquiv L.arcs hT.arcs hT.arcs_symm).surjective j'
        exact ⟨_, List.get_mem _ j, (hT.arc j).symm⟩

lemma mem_crossings {c : Fin D.numCrossings} {c' : Fin D'.numCrossings} :
    c' ∈ L.crossings c ↔ crossingEquiv hT.relabelling c = c' :=
  mem_iff_totalEquiv _ hT.crossings hT.crossings_symm

lemma mem_marks {m : L.marking.InternalMark} {m' : L.marking'.InternalMark} :
    m' ∈ L.marks m ↔ hT.relabelling.mark m = m' :=
  mem_iff_totalEquiv _ hT.marks hT.marks_symm

lemma mem_arcs {j : Fin L.marking.arcs.length} {j' : Fin L.marking'.arcs.length} :
    j' ∈ L.arcs j ↔ hT.relabelling.arc j = j' := by
  rw [mem_iff_totalEquiv _ hT.arcs hT.arcs_symm,
    show hT.relabelling.arc j = totalEquiv L.arcs hT.arcs hT.arcs_symm j from
      L.marking'.nodup_arcs.injective_get
        ((hT.relabelling.get_arc j).trans (hT.arc j).symm)]

lemma rowsMatch_iff {r : Fin L.marking.numRows} {r' : Fin L.marking'.numRows} :
    L.RowsMatch r r' ↔ hT.relabelling.rowEquiv r = r' := by
  constructor
  · rintro (⟨c, c', t, hc, rfl, rfl⟩ | ⟨j, j', hj, rfl, rfl⟩)
    · obtain rfl := hT.mem_crossings.1 hc
      exact hT.relabelling.rowEquiv_row c t
    · obtain rfl := hT.mem_arcs.1 hj
      exact hT.relabelling.rowEquiv_natAdd j
  · rintro rfl
    induction r using Fin.addCases with
    | left r =>
      obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective r
      exact .inl ⟨c, _, t, hT.mem_crossings.2 rfl, rfl, hT.relabelling.rowEquiv_row c t⟩
    | right j =>
      exact .inr ⟨j, _, hT.mem_arcs.2 rfl, rfl, hT.relabelling.rowEquiv_natAdd j⟩

include hT in
lemma source : L.source.IsTotal := by
  have key : ∀ {α β : Type} (f : α ≃. β), (∀ a, (f a).isSome) →
      ∀ a, ((f.trans f.symm) a).isSome := by
    intro α β f hf a
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hf a)
    exact Option.isSome_iff_exists.2
      ⟨a, (PEquiv.mem_trans _ _ _ _).2 ⟨b, hb, (PEquiv.mem_iff_mem _).2 hb⟩⟩
  have hs : ∀ {α β : Type} (f : α ≃. β), (f.trans f.symm).symm = f.trans f.symm := fun f =>
    PEquiv.ext fun a => Option.ext fun b => by
      simp only [← Option.mem_def, PEquiv.mem_iff_mem, PEquiv.mem_trans]
      exact exists_congr fun x => and_comm
  refine ⟨key _ hT.crossings, fun c => ?_, key _ hT.marks, fun m => ?_, key _ hT.arcs,
    fun j => ?_⟩
  · show ((L.crossings.trans L.crossings.symm).symm c).isSome
    rw [hs]
    exact key _ hT.crossings c
  · show ((L.marks.trans L.marks.symm).symm m).isSome
    rw [hs]
    exact key _ hT.marks m
  · show ((L.arcs.trans L.arcs.symm).symm j).isSome
    rw [hs]
    exact key _ hT.arcs j

variable {p h : ZMod 2} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

/-- Followed by the inverse renaming a map with nothing inside commutes with the outside. -/
lemma commutesOutside (hf : L.IsOutsideLinear p h f) :
    L.marking.CommutesOutside ((-1) ^ p.val) ((-1) ^ h.val)
      ((renameChains hT.relabelling).symm.toLinearMap ∘ₗ f) := by
  refine ⟨fun m v => ?_, fun r v => ?_, fun c v => ?_⟩
  · apply (renameChains hT.relabelling).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinkMarking.renameChains_X_smul]
    exact hf.1 m _ (hT.mem_marks.2 rfl) v
  · obtain ⟨hu, hd⟩ := hf.2.1 r _ (hT.rowsMatch_iff.2 rfl)
    constructor <;> apply (renameChains hT.relabelling).injective
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_smul,
        ← LinkMarking.rowUp_renameChains]
      exact LinearMap.congr_fun hu v
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_smul,
        ← LinkMarking.rowDown_renameChains]
      exact LinearMap.congr_fun hd v
  · obtain ⟨hu, hd⟩ := hf.2.2 c _ (hT.mem_crossings.2 rfl)
    constructor <;> apply (renameChains hT.relabelling).injective
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_smul,
        ← LinkMarking.wideUp_renameChains]
      exact LinearMap.congr_fun hu v
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_smul,
        ← LinkMarking.wideDown_renameChains]
      exact LinearMap.congr_fun hd v

variable {n : ℕ} {i q : ℤ}

lemma mapsTo_part (hf : L.IsHomogeneous n p i q f) (p₀ : ZMod 2) (i₀ j : ℤ) :
    Set.MapsTo ((renameChains hT.relabelling).symm.toLinearMap ∘ₗ f)
      (L.marking.part n p₀ i₀ j) (L.marking.part n (p₀ + p) (i₀ + i) (j + q)) := fun v hv => by
  have e := (renameChains hT.relabelling).apply_symm_apply (f v)
  have h := hf p₀ i₀ j hv
  rw [← e] at h
  exact (LinkMarking.renameChains_mem_part_iff hT.relabelling n).1 h

include hT in
/-- A map with nothing inside whose degrees are not those of a scalar is zero. -/
lemma eq_zero (hf : L.IsOutsideLinear p h f) (hh : L.IsHomogeneous n p i q f)
    (hdeg : p ≠ 0 ∨ i ≠ 0 ∨ q < 0) : f = 0 := by
  have hne : ∀ z : ZMod 2, ((-1 : ℚ) ^ z.val) ≠ 0 := fun z => pow_ne_zero _ (by norm_num)
  have h0 := LinkMarking.eq_zero_of_commutesOutside n (hT.commutesOutside hf) (hne p) (hne h)
    (hT.mapsTo_part hh) hdeg
  refine LinearMap.ext fun v => (renameChains hT.relabelling).symm.injective ?_
  rw [LinearMap.zero_apply, map_zero]
  exact LinearMap.congr_fun h0 v

/-- A map of degree zero with nothing inside is a multiple of the renaming. -/
lemma exists_eq_smul (hlin : L.IsOutsideLinear 0 0 f) (hhom : L.IsHomogeneous n 0 0 0 f) :
    ∃ a : ℚ, f = a • (renameChains hT.relabelling).toLinearMap := by
  have hc := hT.commutesOutside hlin
  simp only [ZMod.val_zero, pow_zero] at hc
  obtain ⟨a, ha⟩ := LinkMarking.exists_eq_smul_id n hc (hT.mapsTo_part hhom)
  refine ⟨a, LinearMap.ext fun v => ?_⟩
  have e := congrArg (renameChains hT.relabelling) (LinearMap.congr_fun ha v)
  simpa using e

/-- An equivalence with nothing inside is a non-zero multiple of the renaming, unless the chains
are zero. -/
theorem exists_eq_smul_renameChains (hf : L.IsHomotopyEquivalence n 0 f) :
    ∃ a : ℚ, a ≠ 0 ∧ f = a • (renameChains hT.relabelling).toLinearMap := by
  obtain ⟨⟨hlin, hhom, -, -⟩, g, -, ⟨h, K, hh, hh', -, hK, hK', heq⟩, -⟩ := hf
  obtain ⟨a, hfa⟩ := hT.exists_eq_smul hlin hhom
  refine ⟨a, fun h0 => ?_, hfa⟩
  have hf0 : ∀ v, g (f v) = 0 := fun v => by
    rw [hfa, h0, LinearMap.smul_apply, zero_smul]
    exact map_zero g
  rw [hT.source.eq_zero hh hh' (.inr (.inl (by norm_num))),
    hT.source.eq_zero hK hK' (.inl (by decide))] at heq
  rw [LinearMap.comp_zero, LinearMap.comp_zero, LinearMap.zero_comp, LinearMap.zero_comp,
    smul_zero, add_zero, add_zero] at heq
  have hv : (g (f L.marking.baseChain) : L.marking.Chain) = L.marking.baseChain :=
    sub_eq_zero.1 (LinearMap.congr_fun heq L.marking.baseChain)
  have := congrFun (congrFun ((hf0 _).symm.trans hv) ∅) ∅
  simp [LinkMarking.baseChain] at this
  have h10 : (0 : L.marking.Ring) = 1 := this.trans (Pi.single_eq_same _ _)
  exact zero_ne_one h10

end IsTotal

end DiagramMatching

namespace LinkMarking

variable {D D' : LinkDiagram} {μ : LinkMarking D} {μ' : LinkMarking D'}

/-- The replacement of a relabelling, with nothing inside. -/
abbrev replacementOf (h : ∀ k, 0 < μ.circleMarks k) (h' : ∀ k, 0 < μ'.circleMarks k)
    (R : Marking.Relabelling μ μ') : DiagramMatching D D' where
  marking := μ
  marking' := μ'
  circleMarks_pos := h
  circleMarks_pos' := h'
  crossings := (crossingEquiv R).toPEquiv
  marks := R.mark.toPEquiv
  arcs := R.arc.toPEquiv
  isPositive_eq c c' hc := by
    obtain rfl : crossingEquiv R c = c' := Option.some.inj hc
    exact R.isPositive_crossing c
  slot_eq c c' hc k := by
    obtain rfl : crossingEquiv R c = c' := Option.some.inj hc
    obtain ⟨x, i, e⟩ := μ.exists_slotVariable_eq (c, k)
    obtain ⟨k', hk'⟩ : ∃ k', (if D.isPositive c then ![2, 1, 0, 3] else ![3, 2, 1, 0]) k' = k := by
      generalize D.isPositive c = b
      clear e
      revert b k
      decide
    refine ⟨_, R.mark (.inl ⟨x, i⟩), rfl, e, ?_⟩
    have := R.cornerVariable_crossing c k'
    simp only [Marking.cornerVariable] at this
    rw [show μ'.slotVariable (crossingEquiv R c, k) = μ'.slotVariable (crossingEquiv R c,
      (if D'.isPositive (crossingEquiv R c) then ![2, 1, 0, 3] else ![3, 2, 1, 0]) k') by
        rw [show D'.isPositive (crossingEquiv R c) = D.isPositive c from R.isPositive_crossing c,
          hk']]
    refine this.trans ((congrArg (rename R.mark) ?_).trans (rename_X _ _))
    exact (congrArg (fun k => μ.slotVariable (c, k)) hk').trans e
  arc_eq j j' hj := by
    obtain rfl : R.arc j = j' := Option.some.inj hj
    obtain ⟨m, l, e, -⟩ := μ.exists_arc_eq j
    exact ⟨m, R.mark m, l, R.mark l, rfl, rfl, e, by
      rw [R.get_arc, e, Prod.map_apply, rename_X, rename_X]⟩

lemma replacementOf_isTotal (h : ∀ k, 0 < μ.circleMarks k) (h' : ∀ k, 0 < μ'.circleMarks k)
    (R : Marking.Relabelling μ μ') : (replacementOf h h' R).IsTotal :=
  ⟨fun _ => rfl, fun c => by
      simp [← Equiv.toPEquiv_symm],
    fun _ => rfl, fun c => by
      simp [replacementOf, ← Equiv.toPEquiv_symm],
    fun _ => rfl, fun c => by
      simp [replacementOf, ← Equiv.toPEquiv_symm]⟩

variable (h : ∀ k, 0 < μ.circleMarks k) (h' : ∀ k, 0 < μ'.circleMarks k)
  (R : Marking.Relabelling μ μ')

lemma symm_comp_of_comp {A : μ.Chain →ₗ[ℚ] μ.Chain} {A' : μ'.Chain →ₗ[ℚ] μ'.Chain}
    (hA : ∀ v, A' (renameChains R v) = renameChains R (A v)) :
    (renameChains R).symm.toLinearMap ∘ₗ A' = A ∘ₗ (renameChains R).symm.toLinearMap := by
  generalize renameChains R = e at hA ⊢
  refine LinearMap.ext fun v => e.injective ?_
  obtain ⟨w, rfl⟩ := e.surjective v
  simp [hA w]

lemma rename_isOutsideLinear :
    (replacementOf h h' R).IsOutsideLinear 0 0 (renameChains R).toLinearMap := by
  refine ⟨fun m m' hm v => ?_, fun r r' hr => ?_, fun c c' hc => ?_⟩
  · obtain rfl : R.mark m = m' := Option.some.inj hm
    exact renameChains_X_smul R m v
  · obtain rfl : R.rowEquiv r = r' := by
      rcases hr with ⟨c, c', t, hc, rfl, rfl⟩ | ⟨j, j', hj, rfl, rfl⟩
      · obtain rfl : crossingEquiv R c = c' := Option.some.inj hc
        exact R.rowEquiv_row c t
      · obtain rfl : R.arc j = j' := Option.some.inj hj
        exact R.rowEquiv_natAdd j
    constructor <;> refine Eq.trans ?_ ((congrArg (· • _) (pow_zero (-1 : ℚ))).trans
        (one_smul _ _)).symm
    · exact LinearMap.ext fun v => (rowUp_renameChains R r v).symm
    · exact LinearMap.ext fun v => (rowDown_renameChains R r v).symm
  · obtain rfl : crossingEquiv R c = c' := Option.some.inj hc
    constructor <;> refine Eq.trans ?_ ((congrArg (· • _) (pow_zero (-1 : ℚ))).trans
        (one_smul _ _)).symm
    · exact LinearMap.ext fun v => (wideUp_renameChains R c v).symm
    · exact LinearMap.ext fun v => (wideDown_renameChains R c v).symm

lemma renameInverse_isOutsideLinear :
    (replacementOf h h' R).symm.IsOutsideLinear 0 0 (renameChains R).symm.toLinearMap := by
  refine ⟨fun m' m hm v => ?_, fun r' r hr => ?_, fun c' c hc => ?_⟩
  · obtain rfl : R.mark m = m' := Option.some.inj ((PEquiv.mem_iff_mem _).1 hm)
    refine (renameChains R).injective ?_
    exact ((renameChains R).apply_symm_apply _).trans ((renameChains_X_smul R m _).trans
      (congrArg ((X (R.mark m) : μ'.Ring) • ·) ((renameChains R).apply_symm_apply v))).symm
  · obtain rfl : R.rowEquiv r = r' := by
      rcases hr with ⟨c', c, t, hc, rfl, rfl⟩ | ⟨j', j, hj, rfl, rfl⟩
      · obtain rfl : crossingEquiv R c = c' := Option.some.inj ((PEquiv.mem_iff_mem _).1 hc)
        exact R.rowEquiv_row c t
      · obtain rfl : R.arc j = j' := Option.some.inj ((PEquiv.mem_iff_mem _).1 hj)
        exact R.rowEquiv_natAdd j
    constructor <;> refine Eq.trans ?_ ((congrArg (· • _) (pow_zero (-1 : ℚ))).trans
        (one_smul _ _)).symm
    · exact symm_comp_of_comp R (rowUp_renameChains R r)
    · exact symm_comp_of_comp R (rowDown_renameChains R r)
  · obtain rfl : crossingEquiv R c = c' := Option.some.inj ((PEquiv.mem_iff_mem _).1 hc)
    constructor <;> refine Eq.trans ?_ ((congrArg (· • _) (pow_zero (-1 : ℚ))).trans
        (one_smul _ _)).symm
    · exact symm_comp_of_comp R (wideUp_renameChains R c)
    · exact symm_comp_of_comp R (wideDown_renameChains R c)

variable (n : ℕ)

/-- The renaming is an equivalence of the replacement of a relabelling. -/
theorem isHomotopyEquivalence_renameChains :
    (replacementOf h h' R).IsHomotopyEquivalence n 0 (renameChains R).toLinearMap := by
  refine ⟨⟨rename_isOutsideLinear h h' R, fun p i j v hv => ?_, ?_, 0,
      DiagramMatching.isOutsideLinear_zero _ _ _,
      DiagramMatching.isHomogeneous_zero _ _ _ _, ?_⟩,
    (renameChains R).symm.toLinearMap, ⟨renameInverse_isOutsideLinear h h' R,
      fun p i j v hv => ?_, ?_, 0, DiagramMatching.isOutsideLinear_zero _ _ _,
      DiagramMatching.isHomogeneous_zero _ _ _ _, ?_⟩, ?_, ?_⟩
  · rw [add_zero, add_zero, add_zero]
    exact (renameChains_mem_part_iff R n).2 hv
  · refine Eq.trans ?_ ((congrArg (· • _) (pow_zero (-1 : ℚ))).trans (one_smul _ _)).symm
    exact LinearMap.ext fun v => totalDifferential_renameChains R n v
  · rw [LinearMap.comp_zero, LinearMap.zero_comp, smul_zero, add_zero]
    exact LinearMap.ext fun v => sub_eq_zero.2 (edgeDifferential_renameChains R n v)
  · rw [add_zero, add_zero, add_zero]
    exact (renameChains_mem_part_iff R n).1
      ((congrArg (· ∈ μ'.part n p i j) ((renameChains R).apply_symm_apply v)).mpr hv)
  · refine Eq.trans ?_ ((congrArg (· • _) (pow_zero (-1 : ℚ))).trans (one_smul _ _)).symm
    exact (symm_comp_of_comp R (totalDifferential_renameChains R n)).symm
  · rw [LinearMap.comp_zero, LinearMap.zero_comp, smul_zero, add_zero]
    exact sub_eq_zero.2 (symm_comp_of_comp R (edgeDifferential_renameChains R n)).symm
  · convert (replacementOf h h' R).source.isNullHomotopic_zero (n := n) 0 0
    exact LinearMap.ext fun v => sub_eq_zero.2 ((renameChains R).symm_apply_apply v)
  · convert (replacementOf h h' R).symm.source.isNullHomotopic_zero (n := n) 0 0
    exact LinearMap.ext fun v => sub_eq_zero.2 ((renameChains R).apply_symm_apply v)

end LinkMarking

end Canon.LinkHomology.KhovanovRozansky
