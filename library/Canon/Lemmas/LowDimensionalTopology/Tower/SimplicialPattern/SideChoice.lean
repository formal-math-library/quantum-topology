/-
The sides of flat discs read from a coorientation.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern.Converse
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.FoldedNumbers

/-!
# Side choices from coorientations

A coorientation of a pattern has one value at the points of one number on the darts with one
pair of labels, where the tetrahedra at an edge are joined through faces at it. So a coorientation
of the pattern of numbers of flat discs is a side choice on the discs, the same at every common
point on an edge.

## Main results

* `IsStageData.induction_of_labels`, `IsStageData.side_eq_of_labels`: one side at one place of an
  edge.
* `IsStageData.exists_sideSign_eq`: a coorientation is the sign of a side on every disc.
* `IsStageData.isEdgeSideChoice_of_sideSign`: this side is an edge side choice.
-/

open NormalSurface NormalSurfaces NormalSurfaces.Retriangulate NormalSurfaces.Haken.Hierarchy
  TetrahedralGluing LowDimensionalTopology.Tower

namespace NormalSurfaces.Knottedness.IsStageData

open Simplicial PatternedComplex

variable {n N : ℕ} {v : Fin n → Fin 4 → Fin N} (h : IsStageData v)
  (hlink : ∀ t u b c b' c', b ≠ c → v t b = v u b' → v t c = v u c' →
    Relation.ReflTransGen (fun w w' => ∃ a i j, i ≠ j ∧ i ≠ a ∧ j ≠ a ∧ v w i = v t b ∧
      v w j = v t c ∧ w ≠ w' ∧ ∀ d, d ≠ a → v w d ∈ Set.range (v w')) t u)

include hlink in
/-- **A property that is kept across the faces at an edge is had at one place of it.** -/
theorem induction_of_labels {P : h.simplicialComplex.Pattern} {M : Point P.count → Prop}
    (hfg : ∀ r, M r → h.simplicialComplex.kind r.1 = .glued → M (P.flipPoint (P.gluePoint r)))
    (hgf : ∀ r, M r → h.simplicialComplex.kind (P.flipPoint r).1 = .glued →
      M (P.gluePoint (P.flipPoint r)))
    {p q : Point P.count} (hp : M p)
    (ha : v (h.dartCoord p.1).1 (h.dartCoord p.1).2.1 = v (h.dartCoord q.1).1 (h.dartCoord q.1).2.1)
    (hb : v (h.dartCoord p.1).1 (far (h.dartCoord p.1).2) =
      v (h.dartCoord q.1).1 (far (h.dartCoord q.1).2))
    (hi : p.2.1 = q.2.1) : M q := by
  set t := (h.dartCoord p.1).1
  set b := (h.dartCoord p.1).2.1
  set c := far (h.dartCoord p.1).2
  have hinj : Function.Injective h.dartCoord := (edgeDartEquiv n).injective
  -- the point of this number on the darts of the chain
  suffices key : ∀ w, Relation.ReflTransGen (fun w w' => ∃ a i j, i ≠ j ∧ i ≠ a ∧ j ≠ a ∧
      v w i = v t b ∧ v w j = v t c ∧ w ≠ w' ∧ ∀ d, d ≠ a → v w d ∈ Set.range (v w')) t w →
      ∃ r : Point P.count, (h.dartCoord r.1).1 = w ∧ v w (h.dartCoord r.1).2.1 = v t b ∧
        v w (far (h.dartCoord r.1).2) = v t c ∧ r.2.1 = p.2.1 ∧ M r by
    obtain ⟨r, rw', rb, rc, ri, rs⟩ := key _ (hlink t _ b c _ _ (ends_ne _).1 ha hb)
    have hd : r.1 = q.1 := hinj (Prod.ext rw' (eq_of_fst_eq_far_eq _ _
      (h.injective _ (rb.trans ha)) (h.injective _ (rc.trans hb))))
    exact Point.ext_val hd (ri.trans hi) ▸ rs
  intro w hw
  induction hw with
  | refl => exact ⟨p, rfl, rfl, rfl, rfl, hp⟩
  | @tail w w' _ hstep ih =>
    obtain ⟨r, rw', rb, rc, ri, rs⟩ := ih
    obtain ⟨a, i, j, -, hia, hja, ei, ej, hne, hsub⟩ := hstep
    obtain ⟨a', e⟩ := h.exists_matched_of_subset hne hsub
    have za : (h.dartCoord r.1).2.1 ≠ a := by
      rw [h.injective w (rb.trans ei.symm)]; exact hia
    have zb : far (h.dartCoord r.1).2 ≠ a := by
      rw [h.injective w (rc.trans ej.symm)]; exact hja
    -- across the glued face
    have cross : ∀ r₁ : Point P.count, (h.dartCoord r₁.1).1 = w →
        apex (h.dartCoord r₁.1).2 = a →
        h.simplicialComplex.kind r₁.1 = .glued ∧
        (h.dartCoord (P.gluePoint r₁).1).1 = w' ∧
        v w' (h.dartCoord (P.gluePoint r₁).1).2.1 = v w (far (h.dartCoord r₁.1).2) ∧
        v w' (far (h.dartCoord (P.gluePoint r₁).1).2) = v w (h.dartCoord r₁.1).2.1 := by
      intro r₁ h₁ h₂
      have ec : h.dartCoord r₁.1 = (w, (h.dartCoord r₁.1).2) := Prod.ext h₁ rfl
      subst h₂
      obtain ⟨k₁, k₂, -⟩ :=
        glueFun_of_matched h (d := (w, (h.dartCoord r₁.1).2)) e
      rw [← ec] at k₁
      have ek : h.dartCoord (P.gluePoint r₁).1 =
          (w', mapEdge (Stage.matchPerm h e) (Simplicial.flip (h.dartCoord r₁.1).2)) := by
        rw [Pattern.fst_gluePoint, show h.dartCoord (h.simplicialComplex.glue r₁.1) =
          glueFun v (h.dartCoord r₁.1) from edgeDartEquiv_gluePerm h _]
        conv_lhs => rw [ec]
        exact k₂
      refine ⟨k₁, by rw [ek], ?_, ?_⟩
      · rw [ek, (ends_mapEdge _ _).1, (ends_flip_rot _).1]
        exact (Stage.matchFun_spec h e (ends_ne _).2.2).2
      · rw [ek, (ends_mapEdge _ _).2, (ends_flip_rot _).2.1]
        exact (Stage.matchFun_spec h e (ends_ne _).2.1).2
    have hlt := r.2.2
    rcases apex_or_apex_flip _ a za zb with hy | hy
    · obtain ⟨hk, g₁, g₂, g₃⟩ := cross r rw' hy
      refine ⟨P.flipPoint (P.gluePoint r), ?_, ?_, ?_, ?_, ?_⟩
      · rw [Pattern.fst_flipPoint, h.dartCoord_flip]; exact g₁
      · rw [Pattern.fst_flipPoint, h.dartCoord_flip, (ends_flip_rot _).1, g₃, rb]
      · rw [Pattern.fst_flipPoint, h.dartCoord_flip, (ends_flip_rot _).2.1, g₂, rc]
      · rw [P.val_flipPoint, P.val_gluePoint hk, Pattern.fst_gluePoint, P.count_glue]
        omega
      · exact hfg r rs hk
    · have e₁ : h.dartCoord (P.flipPoint r).1 = (w, Simplicial.flip (h.dartCoord r.1).2) := by
        rw [Pattern.fst_flipPoint, h.dartCoord_flip, rw']
      obtain ⟨hk, g₁, g₂, g₃⟩ := cross (P.flipPoint r) (by rw [e₁]) (by rw [e₁]; exact hy)
      simp only [e₁, (ends_flip_rot _).1, (ends_flip_rot _).2.1] at g₂ g₃
      refine ⟨P.gluePoint (P.flipPoint r), g₁, g₂.trans rb, g₃.trans rc, ?_, ?_⟩
      · rw [P.val_gluePoint hk, P.val_flipPoint, Pattern.fst_flipPoint, P.count_flip]
        omega
      · exact hgf r rs hk

include hlink in
/-- **A coorientation has one value at one place of an edge.** -/
theorem side_eq_of_labels {P : h.simplicialComplex.Pattern} {s : Point P.count → Bool}
    (hs : P.IsCoorientation s) {p q : Point P.count}
    (ha : v (h.dartCoord p.1).1 (h.dartCoord p.1).2.1 = v (h.dartCoord q.1).1 (h.dartCoord q.1).2.1)
    (hb : v (h.dartCoord p.1).1 (far (h.dartCoord p.1).2) =
      v (h.dartCoord q.1).1 (far (h.dartCoord q.1).2))
    (hi : p.2.1 = q.2.1) : s p = s q :=
  (h.induction_of_labels hlink (M := fun r => s r = s p)
    (fun r rs hk => by rw [hs.flip, hs.glue r hk, Bool.not_not, rs])
    (fun r rs hk => by rw [hs.glue _ hk, hs.flip, Bool.not_not, rs]) rfl ha hb hi).symm

variable {x : Fin n × Fin 10 → ℕ} (hx : IsLabelledNumbers v x)
include hx

/-- **A coorientation of the pattern of numbers is the sign of a side on every disc.** -/
theorem exists_sideSign_eq {s : Point (h.edgePoints x) → Bool}
    (hs : (h.numbersPattern hx).IsCoorientation s) :
    ∃ σ : Fin n → Fin 7 → ℕ → Bool, h.sideSign hx σ = s := by
  classical
  let val : Point (h.edgePoints x) → Bool := fun p =>
    s p == decide ((h.dartCoord p.1).2.1 ∈ separatedCorners (h.pointDisc hx p).1)
  -- one value on every curve
  have hcurve : ∀ p q, (h.numbersPattern hx).SameCurve p q → val p = val q := by
    intro p q hpq
    induction hpq with
    | rel p q e =>
      rcases e with rfl | rfl
      · have hsep : (h.dartCoord ((h.numbersPattern hx).arc p).1).2.1 ∈
            separatedCorners (h.pointDisc hx p).1 ↔
            (h.dartCoord p.1).2.1 ∉ separatedCorners (h.pointDisc hx p).1 := by
          have sp := (h.val_add_eq_of_pointDisc hx p).1
          have sz := (h.val_add_eq_of_pointDisc hx ((h.numbersPattern hx).arc p)).1
          rw [(h.pointDisc_arc hx p).2] at sz
          have hne : ((h.numbersPattern hx).arc p).1 ≠ p.1 :=
            (isArcSystem_triangleArc h.next_next_next_simplicialComplex (h.edgePoints_eq x)
              h.next_simplicialComplex_ne).dart_ne p
          rcases eq_of_apex_eq (h.dartCoord p.1).2 _
            (h.apex_dartCoord_of_sameRegion ((h.numbersPattern hx).sameRegion_arc p)).symm with
            e | e | e
          · exact absurd ((edgeDartEquiv n).injective (Prod.ext (h.pointDisc_arc hx p).1 e)) hne
          · rw [e, (ends_next _).1]
            exact ⟨fun b a => sp.1 a b, fun a => not_not.1 fun b => a (sp.2 b)⟩
          · rw [e] at sz ⊢
            rw [(ends_next _).2.1] at sz
            exact sz
        have h₁ := hs.arc p
        simp only [val, h₁, (h.pointDisc_arc hx p).2]
        by_cases ha : (h.dartCoord p.1).2.1 ∈ separatedCorners (h.pointDisc hx p).1
        · simp [ha, mt hsep.1 (not_not.2 ha)]
        · simp [ha, hsep.2 ha]
      · have sp := (h.val_add_eq_of_pointDisc hx p).1
        have h₁ := hs.flip p
        have ea : (h.dartCoord ((h.numbersPattern hx).flipPoint p).1).2.1 =
            far (h.dartCoord p.1).2 := by
          rw [Pattern.fst_flipPoint, h.dartCoord_flip, (ends_flip_rot _).1]
        simp only [val, h₁, (h.pointDisc_flipPoint hx p).2, ea]
        by_cases ha : (h.dartCoord p.1).2.1 ∈ separatedCorners (h.pointDisc hx p).1
        · simp [ha, sp.1 ha]
        · simp [ha, not_not.1 (mt sp.2 ha)]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨fun t k j => if e : ∃ p, (h.dartCoord p.1).1 = t ∧ h.pointDisc hx p = (k, j)
    then val e.choose else false, funext fun p => ?_⟩
  have e : ∃ q, (h.dartCoord q.1).1 = (h.dartCoord p.1).1 ∧
      h.pointDisc hx q = ((h.pointDisc hx p).1, (h.pointDisc hx p).2) := ⟨p, rfl, rfl⟩
  rw [sideSign, dif_pos e]
  rw [hcurve _ p ((h.sameCurve_numbersPattern_iff hx _ _).2 e.choose_spec)]
  simp only [val]
  cases s p <;> simp

include hlink in
/-- **The side of a coorientation is an edge side choice.** -/
theorem isEdgeSideChoice_of_sideSign {σ : Fin n → Fin 7 → ℕ → Bool}
    (hs : (h.numbersPattern hx).IsCoorientation (h.sideSign hx σ)) :
    IsEdgeSideChoice v x fun q => σ q.1 q.2.1 q.2.2 := by
  intro t u k k' j j' y y' b b' hj hj' hy hy' hp hcard hb hbV
  -- the point is inside an edge
  have hlev : ∀ {w : Fin n} {m : Fin 7} {i : ℕ} {z : stdSimplex ℝ (Fin 4)},
      z ∈ flatPiece x w m i → discLevel x w m z = i + 1 := fun {w m i z} hz => by
    simp only [flatPiece, Set.mem_ofPred_eq] at hz
    unfold discLevel
    split_ifs at hz ⊢ <;> exact hz
  obtain ⟨c, hcb, hsupp⟩ : ∃ c, c ≠ b ∧ ∀ a, (y : Fin 4 → ℝ) a ≠ 0 → a = b ∨ a = c := by
    by_cases h₁ : ∃ c, c ≠ b ∧ (y : Fin 4 → ℝ) c ≠ 0
    · obtain ⟨c, hcb, hc⟩ := h₁
      refine ⟨c, hcb, fun a ha => ?_⟩
      by_contra hne
      rw [not_or] at hne
      have h3 : ({a, b, c} : Finset (Fin 4)).card ≤ 2 := (Finset.card_le_card fun e he => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rcases he with rfl | rfl | rfl <;> assumption).trans hcard
      rw [Finset.card_insert_of_notMem (by simp [hne.1, hne.2]),
        Finset.card_pair hcb.symm] at h3
      omega
    · push Not at h₁
      exact ⟨b + 1, (by decide : ∀ b : Fin 4, b + 1 ≠ b) b,
        fun a ha => Or.inl (by_contra fun e => ha (h₁ a e))⟩
  have hsum : (y : Fin 4 → ℝ) b + (y : Fin 4 → ℝ) c = 1 := by
    rw [← y.2.2, ← Finset.sum_pair (f := fun a => (y : Fin 4 → ℝ) a) hcb.symm]
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact by_contra fun e => (hsupp a e).elim ha.1 ha.2
  set r : ℝ := (y : Fin 4 → ℝ) c
  have hyE : (y : Fin 4 → ℝ) = LowDimensionalTopology.Tower.edgePoint b c r := by
    obtain ⟨e₁, e₂, e₃⟩ := LowDimensionalTopology.Tower.edgePoint_apply hcb.symm r
    funext a
    by_cases hab : a = b
    · subst hab; rw [e₁]; linarith
    by_cases hac : a = c
    · subst hac; rw [e₂]
    rw [e₃ a hab hac]
    exact by_contra fun e => (hsupp a e).elim hab hac
  -- a disc has no corner
  have hsplit := isLevelSplit_discWeight hx.numbers t k
  have hL := hlev hy
  rw [hyE, discLevel_eq_sum, sum_edgePoint_mul] at hL
  have hj₁ : (j : ℝ) + 1 ≤ x (t, k.castLE (by norm_num)) := by exact_mod_cast hj
  have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hy₀ : 0 ≤ (y : Fin 4 → ℝ) b := y.2.1 b
  have hr₀ : 0 ≤ r := y.2.1 c
  have hr : r ≠ 0 := fun e => by
    rw [e] at hL
    by_cases hbk : b ∈ separatedCorners k
    · have := hsplit.nonpos b hbk; linarith
    · have := hsplit.le b hbk; linarith
  have hsep : b ∈ separatedCorners k ↔ c ∉ separatedCorners k := by
    constructor
    · intro hbk hck
      nlinarith [hsplit.nonpos b hbk, hsplit.nonpos c hck]
    · intro hck
      by_contra hbk
      nlinarith [hsplit.le b hbk, hsplit.le c hck]
  -- the point on the edge
  obtain ⟨z, hz₁, hz₂⟩ : ∃ z : EdgeDart, z.1 = b ∧ far z = c :=
    (by decide +kernel : ∀ b c : Fin 4, c ≠ b → ∃ z : EdgeDart, z.1 = b ∧ far z = c) b c hcb
  have hd : h.dartCoord ((edgeDartEquiv n).symm (t, z)) = (t, z) :=
    (edgeDartEquiv n).apply_symm_apply _
  obtain ⟨i, hi⟩ := h.exists_pointDisc_eq hx ((edgeDartEquiv n).symm (t, z)) (k := k) (j := j)
    (by rw [hd]; exact hj) (by rw [hd, hz₁, hz₂]; exact hsep)
  obtain ⟨-, hlp⟩ := h.discLevel_pointDisc hx
    (⟨(edgeDartEquiv n).symm (t, z), i⟩ : Point (h.edgePoints x))
  rw [hi] at hlp
  simp only [pointSpot, hd, hz₁, hz₂] at hlp
  rw [discLevel_eq_sum,
    show (edgePoint b c _ : Fin 4 → ℝ) = LowDimensionalTopology.Tower.edgePoint b c _ from rfl,
    sum_edgePoint_mul] at hlp
  have hN := h.edgeGaps_dart x ((edgeDartEquiv n).symm (t, z))
  rw [hd] at hN
  simp only [hz₁, hz₂] at hN
  have hw : discWeight x t k c ≠ discWeight x t k b := fun e => by
    by_cases hbk : b ∈ separatedCorners k
    · linarith [hsplit.nonpos b hbk, hsplit.le c (hsep.1 hbk)]
    · linarith [hsplit.le b hbk, hsplit.nonpos c (not_not.1 (mt hsep.2 hbk))]
  have hri : r = ((i.1 : ℝ) + 1) / edgeGaps x t b c := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right (sub_ne_zero.2 hw))
    linear_combination hL - hlp
  -- the point in the other tetrahedron
  obtain ⟨c', hc'⟩ : ∃ c', v u c' = v t c := by
    by_contra hno
    push Not at hno
    refine hr ?_
    have := congrFun hp (v t c)
    rw [placeMap_apply_label hx.label_injective, placeMap_apply_of_notMem u _ hno] at this
    exact this
  have hbc' : b' ≠ c' := fun e => hcb (hx.label_injective t (by rw [← hc', ← e, ← hbV]))
  have hy'E : (y' : Fin 4 → ℝ) = LowDimensionalTopology.Tower.edgePoint b' c' r := by
    obtain ⟨e₁, e₂, e₃⟩ := LowDimensionalTopology.Tower.edgePoint_apply hbc' r
    funext a
    have hva := congrFun hp (v u a)
    rw [placeMap_apply_label hx.label_injective u] at hva
    by_cases hab : a = b'
    · subst hab
      rw [← hbV, placeMap_apply_label hx.label_injective t] at hva
      rw [← hva, e₁]; linarith
    by_cases hac : a = c'
    · subst hac
      rw [hc', placeMap_apply_label hx.label_injective t] at hva
      rw [← hva, e₂]
    rw [e₃ a hab hac, ← hva]
    by_cases hm : ∃ a', v t a' = v u a
    · obtain ⟨a', ha'⟩ := hm
      rw [← ha', placeMap_apply_label hx.label_injective t]
      refine by_contra fun e => ?_
      rcases hsupp a' e with rfl | rfl
      · exact hab (hx.label_injective u (ha'.symm.trans hbV))
      · exact hac (hx.label_injective u (ha'.symm.trans hc'.symm))
    · push Not at hm
      exact placeMap_apply_of_notMem t _ hm
  obtain ⟨z', hz₁', hz₂'⟩ : ∃ z : EdgeDart, z.1 = b' ∧ far z = c' :=
    (by decide +kernel : ∀ b c : Fin 4, c ≠ b → ∃ z : EdgeDart, z.1 = b ∧ far z = c) b' c' hbc'.symm
  have hd' : h.dartCoord ((edgeDartEquiv n).symm (u, z')) = (u, z') :=
    (edgeDartEquiv n).apply_symm_apply _
  have hNN := hx.edgeGaps_eq t u b c b' c' hbV hc'.symm
  have hN' := h.edgeGaps_dart x ((edgeDartEquiv n).symm (u, z'))
  rw [hd'] at hN'
  simp only [hz₁', hz₂'] at hN'
  have hcount : h.edgePoints x ((edgeDartEquiv n).symm (t, z)) =
      h.edgePoints x ((edgeDartEquiv n).symm (u, z')) := by omega
  let p : Point (h.edgePoints x) := ⟨(edgeDartEquiv n).symm (t, z), i⟩
  let q : Point (h.edgePoints x) := ⟨(edgeDartEquiv n).symm (u, z'), ⟨i.1, hcount ▸ i.2⟩⟩
  have hq : h.pointDisc hx q = (k', j') := by
    refine h.pointDisc_eq hx (by simp only [q, hd']; exact hj') ?_
    have := hlev hy'
    simp only [q, hd', pointSpot, hz₁', hz₂']
    rw [← hNN, ← hri,
      show (edgePoint b' c' r : Fin 4 → ℝ) = LowDimensionalTopology.Tower.edgePoint b' c' r from rfl, ← hy'E]
    exact this
  have hpq := h.side_eq_of_labels hlink hs (p := p) (q := q)
    (by simp only [p, q, hd, hd', hz₁, hz₁']; exact hbV)
    (by simp only [p, q, hd, hd', hz₂, hz₂']; exact hc'.symm) rfl
  simp only [sideSign, show h.pointDisc hx p = (k, j) from hi, hq] at hpq
  simp only [p, q, hd, hd', hz₁, hz₁'] at hpq
  show xor _ (σ t k j) = xor _ (σ u k' j')
  revert hpq
  cases σ t k j <;> cases σ u k' j' <;> cases decide (b ∈ separatedCorners k) <;>
    cases decide (b' ∈ separatedCorners k') <;> decide

end NormalSurfaces.Knottedness.IsStageData
