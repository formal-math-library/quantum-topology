import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceCriterion
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceEnds
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceNatural
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceStabilised
import Canon.Lemmas.Tangle.Higher.Colimit.SequenceCocone

/-!
# The moves on the colimit of the sequence of tangles

A tangle of the stage `j` stabilised to the stage `n ≥ j + (m + k)` is thin for `m + k`, so it
can be moved; the moves are natural in the simplex and do not depend on the stage.  So the
comparison with framed bordisms is a weak equivalence at a level once a right inverse up to
homotopy sends every tangle to the end of its move.

## Main results

* `HigherTangle.Bridge.moveLeg`: the moved tangles in the colimit.
* `HigherTangle.Bridge.isWeakEquivalence_desc_tangSequence_one_of_inverse`.
-/

open CategoryTheory Limits Simplicial Opposite

namespace HigherTangle.Bridge

open HigherBord HigherCat

/-- A thin family is thin for smaller numbers. -/
theorem IsThin.mono {M k l q q' : ℕ} {K : Fin (M + k) → ℕ} {σ : TangSimplex 0 M k K l}
    (h : IsThin σ q') (hq : q ≤ q') : IsThin σ q where
  point x hx i hi := h.point x hx i (hi.trans (by omega))
  compl x τ v i hi := h.compl x τ v i (hi.trans (by omega))

/-- Each coordinate put in makes a family thinner. -/
theorem IsThin.insertCoord_succ {M k l q : ℕ} {K : Fin (M + k) → SimplexCategory}
    {σ : TangSimplex 0 M k (fun i => (K i).len) l} (h : IsThin σ q) :
    IsThin σ.insertCoord (q + 1) where
  point x hx i hi := by
    induction i using Fin.lastCases with
    | last => exact hx.2
    | cast j =>
      have e := h.point (dropNew x) hx.1 j (by simp only [Fin.val_castSucc] at hi; omega)
      simpa [dropNew, skipNew_castAdd] using e
  compl x τ v i hi := by
    rw [σ.complPath_insertCoord x]
    simp only [ProjectionPath.conj, ContinuousLinearMap.comp_apply]
    rw [LinearIsometry.coe_toContinuousLinearMap, inclNew_apply]
    induction i using Fin.lastCases with
    | last =>
      rw [show insertSlot M k (Fin.castAdd k (Fin.last M)) = none from insertSlot_newCoord]
      rfl
    | cast j =>
      rw [← skipNew_castAdd, insertSlot_skipNew]
      exact h.compl _ τ _ j (by simp only [Fin.val_castSucc] at hi; omega)

variable {m k : ℕ} (K₀ : Fin (m + k) → SimplexCategory)

/-- The tangles of a stage at a level. -/
abbrev StageSimplex (j l : ℕ) : Type :=
  TangSimplex 0 (m + j) k (fun i => (((insertIndexIter m k j).obj K₀) i).len) l

/-- The entries put in carry single gaps. -/
theorem len_insertIndexIter_of_le :
    ∀ (j : ℕ) (i : Fin (m + j)), m ≤ (i : ℕ) →
      (((insertIndexIter m k j).obj K₀) (Fin.castAdd k i)).len = 1
  | 0, i, hi => absurd hi (by have := i.2; omega)
  | j + 1, i, hi =>
    len_insertIndex_of_le (K := (insertIndexIter m k j).obj K₀) (len_insertIndexIter_of_le j) i hi

variable {K₀}

/-- A tangle of a stage stabilised to a later one. -/
noncomputable def stabStage {j n : ℕ} (h : j ≤ n) {L : SimplexCategoryᵒᵖ}
    (σ : StageSimplex K₀ j L.unop.len) : StageSimplex K₀ n L.unop.len :=
  (((tangSequence m k).map (homOfLE h)).app ((1 : Fin 2), op K₀)).app L σ

/-- Stabilising to the same stage. -/
theorem stabStage_refl {j : ℕ} {L : SimplexCategoryᵒᵖ} (σ : StageSimplex K₀ j L.unop.len) :
    stabStage le_rfl σ = σ := by
  have e : (tangSequence m k).map (homOfLE (le_refl j)) = 𝟙 _ :=
    (tangSequence m k).map_id j
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (congr_app e ((1 : Fin 2), op K₀)) L) σ

/-- Stabilising in two steps. -/
theorem stabStage_trans {j n n' : ℕ} (h : j ≤ n) (h' : n ≤ n') {L : SimplexCategoryᵒᵖ}
    (σ : StageSimplex K₀ j L.unop.len) :
    stabStage h' (stabStage h σ) = stabStage (h.trans h') σ := by
  have e : (tangSequence m k).map (homOfLE (h.trans h')) =
      (tangSequence m k).map (homOfLE h) ≫ (tangSequence m k).map (homOfLE h') := by
    rw [← Functor.map_comp]
    rfl
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (congr_app e ((1 : Fin 2), op K₀)) L) σ).symm

/-- Stabilising by one step puts a coordinate in. -/
theorem stabStage_succ {j : ℕ} {L : SimplexCategoryᵒᵖ} (σ : StageSimplex K₀ j L.unop.len) :
    stabStage j.le_succ σ = σ.insertCoord := by
  simp only [stabStage, tangSequence, Functor.ofSequence_map_homOfLE_succ]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (Tang.stabilisationPointed_app (m + j) k
    (op ((insertIndexIter m k j).obj K₀))).2 L) σ

/-- Stabilisation is natural in the simplex. -/
theorem stabStage_spatial {j n : ℕ} (h : j ≤ n) {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (σ : StageSimplex K₀ j L.unop.len) :
    stabStage h (σ.spatial f.unop.toOrderHom) = (stabStage h σ).spatial f.unop.toOrderHom :=
  NatTrans.naturality_apply (((tangSequence m k).map (homOfLE h)).app ((1 : Fin 2), op K₀)) f σ

/-- A stabilised tangle is thin. -/
theorem isThin_stabStage {j n : ℕ} (h : j ≤ n) {L : SimplexCategoryᵒᵖ}
    (σ : StageSimplex K₀ j L.unop.len) : IsThin (stabStage h σ) (n - j) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [stabStage_refl, Nat.sub_self]
    exact ⟨fun _ _ i hi => absurd hi (by have := i.2; omega),
      fun _ _ _ i hi => absurd hi (by have := i.2; omega)⟩
  | succ n hn ih =>
    rw [← stabStage_trans hn n.le_succ, stabStage_succ, Nat.succ_sub hn]
    exact ih.insertCoord_succ

/-- The moved stabilised tangle. -/
noncomputable def stageMove {j : ℕ} (n : ℕ) (hn : j + (m + k) ≤ n) {L : SimplexCategoryᵒᵖ}
    (σ : StageSimplex K₀ j L.unop.len) (t : Fin (L.unop.len + 1) → ℝ) :
    StageSimplex K₀ n L.unop.len :=
  movedTang ((isThin_stabStage (by omega) σ).mono (q := m + k) (by omega)) t
    (Nat.le_add_left k m) (by omega)
    (fun i hi => len_insertIndexIter_of_le K₀ n i (le_trans (Nat.le_add_right m k) hi))

/-- Moves of equal thin tangles are equal. -/
theorem movedTang_congr {M l q : ℕ} {K : Fin (M + k) → ℕ} {σ σ' : TangSimplex 0 M k K l}
    (e : σ = σ') (h : IsThin σ q) (h' : IsThin σ' q) (c : Fin (l + 1) → ℝ) (hkq : k ≤ q)
    (hqM : q ≤ M) (hK : ∀ i : Fin M, q ≤ (i : ℕ) → K (Fin.castAdd k i) = 1) :
    movedTang h c hkq hqM hK = movedTang h' c hkq hqM hK := by
  subst e
  rfl

/-- The moves commute with stabilisation. -/
theorem stabStage_stageMove {j : ℕ} (n : ℕ) (hn : j + (m + k) ≤ n) {L : SimplexCategoryᵒᵖ}
    (σ : StageSimplex K₀ j L.unop.len) (t : Fin (L.unop.len + 1) → ℝ) :
    stabStage n.le_succ (stageMove n hn σ t) = stageMove (n + 1) (hn.trans n.le_succ) σ t := by
  rw [stabStage_succ]
  refine (movedTang_insertCoord _ t _ _ _).symm.trans ?_
  exact movedTang_congr ((stabStage_succ _).symm.trans (stabStage_trans _ n.le_succ σ)) _ _ _ _
    _ _

/-- The moves do not see the stage of the tangle. -/
theorem stageMove_stabStage {j : ℕ} (n : ℕ) (hn : j + 1 + (m + k) ≤ n) {L : SimplexCategoryᵒᵖ}
    (σ : StageSimplex K₀ j L.unop.len) (t : Fin (L.unop.len + 1) → ℝ) :
    stageMove n hn (stabStage j.le_succ σ) t = stageMove n (by omega) σ t :=
  movedTang_congr (stabStage_trans j.le_succ _ σ) _ _ _ _ _ _

/-- The moves are natural in the simplex. -/
theorem stageMove_spatial {j : ℕ} (n : ℕ) (hn : j + (m + k) ≤ n) {L L' : SimplexCategoryᵒᵖ}
    (f : L ⟶ L') (σ : StageSimplex K₀ j L.unop.len) (t : Fin (L.unop.len + 1) → ℝ) :
    (stageMove n hn σ t).spatial f.unop.toOrderHom =
      stageMove n hn (σ.spatial f.unop.toOrderHom) (t ∘ f.unop.toOrderHom) := by
  refine (movedTang_spatial f.unop.toOrderHom _ t _ _ _).symm.trans ?_
  exact movedTang_congr (stabStage_spatial _ f σ).symm _ _ _ _ _ _

variable {c : Cocone (tangSequence m k)}

/-- A tangle of the stage `n` in the colimit. -/
noncomputable def toColimit (c : Cocone (tangSequence m k)) {n : ℕ} {L : SimplexCategoryᵒᵖ}
    (σ : StageSimplex K₀ n L.unop.len) : (c.pt.obj ((1 : Fin 2), op K₀)).obj L :=
  ((c.ι.app n).app ((1 : Fin 2), op K₀)).app L σ

/-- The stabilised tangle is the same in the colimit. -/
theorem toColimit_stabStage {j n : ℕ} (h : j ≤ n) {L : SimplexCategoryᵒᵖ}
    (σ : StageSimplex K₀ j L.unop.len) : toColimit c (stabStage h σ) = toColimit c σ :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (congr_app (c.w (homOfLE h)) ((1 : Fin 2), op K₀)) L) σ

variable (K₀) in
/-- The moved tangles in the colimit. -/
noncomputable def moveLeg (c : Cocone (tangSequence m k)) (j : ℕ) (L : SimplexCategoryᵒᵖ)
    (σ : StageSimplex K₀ j L.unop.len) (t : Fin (L.unop.len + 1) → ℝ) :
    (c.pt.obj ((1 : Fin 2), op K₀)).obj L :=
  toColimit c (stageMove (k + (m + j)) (by omega) σ t)

/-- The moved tangles in the colimit, read at any late enough stage. -/
theorem moveLeg_eq {j : ℕ} {L : SimplexCategoryᵒᵖ} (σ : StageSimplex K₀ j L.unop.len)
    (t : Fin (L.unop.len + 1) → ℝ) (n : ℕ) (hn : k + (m + j) ≤ n) :
    moveLeg K₀ c j L σ t = toColimit c (stageMove n (by omega) σ t) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [ih, ← toColimit_stabStage (c := c) n.le_succ, stabStage_stageMove]

/-- **The comparison with framed bordisms at a level of tangles** is a weak equivalence when a
right inverse up to homotopy sends every tangle to the end of its move. -/
theorem isWeakEquivalence_desc_tangSequence_one_of_inverse (hc : IsColimit c)
    (g : (tangSequenceCocone m k).pt.obj ((1 : Fin 2), op K₀) ⟶ c.pt.obj ((1 : Fin 2), op K₀))
    (hg : HomotopyClass.mk (g ≫ (hc.desc (tangSequenceCocone m k)).app ((1 : Fin 2), op K₀)) =
      HomotopyClass.mk (𝟙 _))
    (h₁ : ∀ j (L : SimplexCategoryᵒᵖ) (σ : StageSimplex K₀ j L.unop.len),
      moveLeg K₀ c j L σ (fun _ => 1) =
      g.app L ((((tangSequenceCocone m k).ι.app j).app ((1 : Fin 2), op K₀)).app L σ)) :
    IsWeakEquivalence ((hc.desc (tangSequenceCocone m k)).app ((1 : Fin 2), op K₀)) := by
  refine isWeakEquivalence_desc_app_of_inverse hc _ _ g hg (moveLeg K₀ c) ?_ ?_ ?_ h₁
  · intro j L L' f σ t
    refine (NatTrans.naturality_apply
      ((c.ι.app (k + (m + j))).app ((1 : Fin 2), op K₀)) f _).symm.trans ?_
    exact congrArg (toColimit c) (stageMove_spatial _ _ f σ t)
  · intro j L σ t
    refine (moveLeg_eq (K₀ := K₀) (stabStage j.le_succ σ) t _ le_rfl).trans ?_
    refine (congrArg (toColimit c) (stageMove_stabStage _ (by omega) σ t)).trans ?_
    exact (moveLeg_eq (K₀ := K₀) σ t _ (by omega)).symm
  · intro j L σ
    refine Eq.trans ?_ (toColimit_stabStage (c := c) (show j ≤ k + (m + j) by omega) σ)
    exact congrArg (toColimit c) (movedTang_zero _ _ _ _)

end HigherTangle.Bridge
