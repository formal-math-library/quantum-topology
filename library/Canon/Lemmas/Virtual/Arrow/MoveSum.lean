/-
The state sum of the classical code of a diagram under the moves of virtual diagrams.
-/
import Canon.Lemmas.Virtual.Arrow.ClassicalSum
import Canon.Lemmas.Virtual.Arrow.MoveCode

/-!
# The moves on the classical signed code

Isotopies, virtual moves and mixed moves rename the classical code of a diagram, the classical
moves act on it as the moves of signed codes.  So they keep the writhe, the state sum and the
number of components, apart from the factor of a first move.

## Main results

* `Virtual.Arrow.SameSum`: equal writhes, state sums and numbers of components.
* `Virtual.Arrow.sameSum_of_isPlanarIsotopic`, `Virtual.Arrow.sameSum_of_isClassicalMove2`,
  `Virtual.Arrow.sameSum_of_isClassicalMove3`, `Virtual.Arrow.sameSum_of_isVirtualMove`.
* `Virtual.Arrow.arrowSum_of_addsCurl`: the first move.
-/

open Diagram Reidemeister LaurentPolynomial

namespace Virtual.Arrow

/-- A renamed code with the renaming is an embedding. -/
theorem embeds_map {C C' : Type*} (G : GaussCode C) (e : C ≃ C') : G.Embeds (G.map e) e :=
  ⟨e.injective, fun p => by simp, fun c => by simp, rfl⟩

/-- A triangle move of codes keeps the writhe, the state sum and the number of components. -/
theorem codeSum_triangleFlip {C : Type*} [Fintype C] [DecidableEq C] {R : Type*} [CommRing R]
    (u : Rˣ) {f : ℕ → R} (hf : f 0 = Arrow.loopValue u) (hreg : IsLeftRegular (f 0))
    {G : GaussCode C} {x y z : C} {dT dM dB : Bool} (h : G.IsTriangle x y z dT dM dB) :
    codeWrithe (G.triangleFlip x y z) = codeWrithe G ∧
      codeSum u f (G.triangleFlip x y z) = codeSum u f G ∧
      componentCount (G.triangleFlip x y z) = componentCount G := by
  have hinv := GaussCode.triangleSwap_inv h.1 h.2.1 h.2.2.1
  have hnxt : ∀ q, (G.triangleFlip x y z).nxt (GaussCode.triangleSwap x y z q) =
      GaussCode.triangleSwap x y z (G.nxt q) := by
    intro q
    have hq : GaussCode.triangleSwap x y z (GaussCode.triangleSwap x y z q) = q := by
      nth_rw 1 [← hinv]
      exact Equiv.symm_apply_apply _ q
    simp only [GaussCode.triangleFlip, Equiv.Perm.mul_apply, hq]
  obtain ⟨hw, hs⟩ := codeSum_triangle u hf hreg h (G' := G.triangleFlip x y z) hnxt rfl rfl
  exact ⟨hw, hs, componentCount_of_conj _ hnxt rfl⟩

variable (X Y : OrientedDiagram)

/-- The state sum of the classical code of a diagram at `A`. -/
noncomputable def arrowSum : MvPolynomial ℕ+ ℤ[T;T⁻¹] :=
  codeSum laurentUnit arrowLoop (diagramCode X)

/-- Two diagrams with equal writhes, state sums and numbers of components. -/
def SameSum : Prop :=
  X.writhe = Y.writhe ∧ arrowSum X = arrowSum Y ∧
    componentCount (diagramCode X) = componentCount (diagramCode Y)

/-- The writhe of a diagram is that of its classical code. -/
theorem writhe_eq : X.writhe = codeWrithe (diagramCode X) :=
  writhe_eq_codeWrithe X (GaussCode.classicalCode_embeds _ _)

/-- The classical code has a component exactly when the diagram has one. -/
theorem componentCount_diagramCode_pos :
    0 < componentCount (diagramCode X) ↔ 0 < X.code.numComponentsB :=
  componentCount_pos_iff X (Finset.nodup_toList _) (fun _ => GaussCode.mem_virtualList)
    (GaussCode.classicalCode_embeds _ _)

/-- The arrow polynomial of a diagram with a component, times `d`. -/
theorem C_delta_mul_arrowBracket_eq (hX : 0 < X.code.numComponentsB) :
    MvPolynomial.C delta * X.arrowBracket = arrowSum X :=
  C_delta_mul_arrowBracket X hX (Finset.nodup_toList _) (fun _ => GaussCode.mem_virtualList)
    (GaussCode.classicalCode_embeds _ _)

variable {X Y}

/-- The relation is symmetric. -/
theorem SameSum.symm (h : SameSum X Y) : SameSum Y X :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- Diagrams whose classical codes differ by a renaming. -/
theorem sameSum_of_iso (h : (diagramCode X).Iso (diagramCode Y)) : SameSum X Y := by
  obtain ⟨e, he⟩ := h
  have hem := embeds_map (diagramCode X) e
  rw [← he] at hem
  obtain ⟨hw, hs⟩ := codeSum_eq_of_embeds laurentUnit arrowLoop hem e.surjective
  exact ⟨by rw [writhe_eq, writhe_eq, hw], hs.symm,
    (componentCount_of_embeds hem e.surjective).symm⟩

/-- An isotopy. -/
theorem sameSum_of_isPlanarIsotopic (h : X.IsPlanarIsotopic Y) : SameSum X Y :=
  sameSum_of_iso (iso_diagramCode_of_isPlanarIsotopic h)

/-- A virtual or mixed move. -/
theorem sameSum_of_isVirtualMove (h : X.IsVirtualMove Y) : SameSum X Y :=
  sameSum_of_iso (iso_diagramCode_of_isVirtualMove h)

/-- A bigon of two classical crossings between an over and an under strand. -/
theorem sameSum_of_addsClassicalBigon (h : OrientedDiagram.AddsClassicalBigon X Y) :
    SameSum X Y := by
  obtain ⟨a, b, ⟨hab, h₁, h₂⟩, ha, hb, hlev, hl, f, r, hf, hcs, hedge, hV, hover, hdir⟩ := h
  set x : Y.ClassicalCrossing := ⟨a.1, ha⟩ with hx
  set y : Y.ClassicalCrossing := ⟨b.1, hb⟩ with hy
  have hxy : x ≠ y := fun e => hab (congrArg Subtype.val e)
  have hem : ∀ l : List Y.ClassicalCrossing, l.Nodup → (∀ z, z ∈ l ↔ z = x ∨ z = y) →
      (diagramCode X).Embeds ((diagramCode Y).killList l)
        fun z => ⟨f z.1, (hV z.1).trans z.2⟩ := fun l hnd hmem =>
    embeds_classicalCode_of_erase (cs := [a.1, b.1]) (by simp [hab]) hf hcs hl hedge hV hover hdir
      hnd fun z => by simp [hmem, hx, hy, Subtype.ext_iff]
  have hrange : ∀ z : Y.ClassicalCrossing,
      (∃ w : X.ClassicalCrossing, (⟨f w.1, (hV w.1).trans w.2⟩ : Y.ClassicalCrossing) = z) ↔
        z ≠ x ∧ z ≠ y := by
    intro z
    constructor
    · rintro ⟨w, rfl⟩
      constructor <;> intro e
      · exact (hcs a.1).1 (by simp) w.1 (congrArg Subtype.val e)
      · exact (hcs b.1).1 (by simp) w.1 (congrArg Subtype.val e)
    · rintro ⟨hzx, hzy⟩
      obtain ⟨w, hw⟩ : ∃ w, f w = z.1 := by
        by_contra hne
        have := (hcs z.1).2 fun w e => hne ⟨w, e⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with e | e
        · exact hzx (Subtype.ext e)
        · exact hzy (Subtype.ext e)
      exact ⟨⟨w, by rw [← hV, hw, z.2]⟩, Subtype.ext hw⟩
  have hcount : componentCount (diagramCode Y) = componentCount (diagramCode X) :=
    componentCount_of_deletion (hem [x, y] (by simp [hxy]) fun z => by simp)
      (by simp [hxy]) fun z => by
        rw [← not_iff_not, not_forall]
        simp [hrange]
  rcases exists_isBigon_classicalCode (o := Y.orientation) (V := Y.isVirtual) hab h₁ h₂ hlev ha hb
    with hB | hB
  · obtain ⟨hw, hs⟩ := codeSum_bigon laurentUnit arrowLoop_zero_eq isLeftRegular_arrowLoop_zero
      (hem [x, y] (by simp [hxy]) fun z => by simp) hrange hB
    exact ⟨by rw [writhe_eq, writhe_eq]; exact hw.symm, hs.symm, hcount.symm⟩
  · obtain ⟨hw, hs⟩ := codeSum_bigon laurentUnit arrowLoop_zero_eq isLeftRegular_arrowLoop_zero
      (hem [y, x] (by simp [hxy.symm]) fun z => by simp [or_comm])
      (fun z => (hrange z).trans and_comm) hB
    exact ⟨by rw [writhe_eq, writhe_eq]; exact hw.symm, hs.symm, hcount.symm⟩

/-- A strand moved across a triangle of classical crossings in three layers. -/
theorem sameSum_of_flipsClassicalTriangle (h : OrientedDiagram.FlipsClassicalTriangle X Y) :
    SameSum X Y := by
  obtain ⟨a, b, c, ⟨hab, hbc, hac, h₁, h₂, h₃⟩, ha, hb, hc, hlay, hl, e, r, hedge, hV, hover,
    hdir⟩ := h
  obtain ⟨x, y, z, dT, dM, dB, e', hT, he'⟩ := classicalCode_flip (q := Y.orientation)
    (W := Y.isVirtual) hab hbc hac h₁ h₂ h₃ ha hb hc hlay e hl hedge hV hover hdir
  set G := diagramCode X with hG
  have hem := embeds_map (G.triangleFlip x y z) e'
  rw [show (G.triangleFlip x y z).map e' = diagramCode Y from he'.symm] at hem
  obtain ⟨hw, hs⟩ := codeSum_eq_of_embeds laurentUnit arrowLoop hem e'.surjective
  obtain ⟨hw', hs', hc'⟩ :=
    codeSum_triangleFlip laurentUnit arrowLoop_zero_eq isLeftRegular_arrowLoop_zero hT
  refine ⟨?_, (hs.trans hs').symm,
    ((componentCount_of_embeds hem e'.surjective).trans hc').symm⟩
  rw [writhe_eq, writhe_eq]
  exact (hw.trans hw').symm

/-- A second classical move. -/
theorem sameSum_of_isClassicalMove2 (h : X.IsClassicalMove2 Y) : SameSum X Y :=
  h.elim sameSum_of_addsClassicalBigon fun h => (sameSum_of_addsClassicalBigon h).symm

/-- A third classical move. -/
theorem sameSum_of_isClassicalMove3 (h : X.IsClassicalMove3 Y) : SameSum X Y :=
  h.elim sameSum_of_flipsClassicalTriangle fun h => (sameSum_of_flipsClassicalTriangle h).symm

/-- A classical curl: the writhe changes by the sign `ε` of its crossing and the state sum is
multiplied by `-A ^ (3 ε)`. -/
theorem arrowSum_of_addsCurl (h : OrientedDiagram.AddsCurl false X Y) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ Y.writhe = X.writhe + ε ∧
      arrowSum Y = MvPolynomial.C (-LaurentPolynomial.T (3 * ε)) * arrowSum X ∧
      componentCount (diagramCode Y) = componentCount (diagramCode X) := by
  obtain ⟨d, hd, hv, hl, f, r, hf, hcs, hedge, hV, hover, hdir⟩ := h
  set x : Y.ClassicalCrossing := ⟨d.1, hv⟩ with hx
  have hem : (diagramCode X).Embeds ((diagramCode Y).killList [x])
      fun z => ⟨f z.1, (hV z.1).trans z.2⟩ :=
    embeds_classicalCode_of_erase (cs := [d.1]) (List.nodup_singleton _) hf hcs hl hedge hV hover
      hdir (List.nodup_singleton _) fun z => by simp [hx, Subtype.ext_iff]
  have hrange : ∀ z : Y.ClassicalCrossing,
      (∃ w : X.ClassicalCrossing, (⟨f w.1, (hV w.1).trans w.2⟩ : Y.ClassicalCrossing) = z) ↔
        z ≠ x := by
    intro z
    constructor
    · rintro ⟨w, rfl⟩ e
      exact (hcs d.1).1 (by simp) w.1 (congrArg Subtype.val e)
    · intro hzx
      obtain ⟨w, hw⟩ : ∃ w, f w = z.1 := by
        by_contra hne
        have := (hcs z.1).2 fun w e => hne ⟨w, e⟩
        exact hzx (Subtype.ext (List.mem_singleton.1 this))
      exact ⟨⟨w, by rw [← hV, hw, z.2]⟩, Subtype.ext hw⟩
  obtain ⟨hw, hs⟩ := codeSum_kink laurentUnit arrowLoop_zero_eq isLeftRegular_arrowLoop_zero hem
    hrange (isKink_classicalCode (o := Y.orientation) (V := Y.isVirtual) hd hv)
  refine ⟨(codeSign (diagramCode Y) x : ℤ), ?_, by rw [writhe_eq, writhe_eq]; exact hw, ?_, ?_⟩
  · rcases Int.units_eq_one_or (codeSign (diagramCode Y) x) with e | e <;> simp [e]
  · rw [← neg_laurentUnit_zpow]
    exact hs
  · exact componentCount_of_deletion hem (List.nodup_singleton _) fun z => by
      rw [← not_iff_not, not_forall]
      simp [hrange]

end Virtual.Arrow
