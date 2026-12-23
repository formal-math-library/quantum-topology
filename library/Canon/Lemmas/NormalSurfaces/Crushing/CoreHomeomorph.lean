/-
The central cells on the chains between survivors are the cores of the crushed gluing.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.NextCell

/-!
# The survivor region and the crushed cores

Two points of cells on the chains between surviving tetrahedra are glued exactly when their images
are glued after crushing, and every point of a crushed core is an image.  So the part of the
central region on these chains is homeomorphic to the union of the cores of the crushed gluing.

## Main definitions and results

* `NormalSurfaces.survivorRegion`, `NormalSurfaces.IsCentralData.centralMap`,
  `NormalSurfaces.IsCentralData.imageMap`.
* `NormalSurfaces.IsCentralData.centralMap_eq_iff`: the two maps have the same fibres.
* `NormalSurfaces.IsCentralData.exists_coreHomeomorph`: the homeomorphism.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv Set NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} [Finite τ] {g : TetrahedralGluing τ} {q : τ → Option (Fin 3)}
  {x : τ × Fin 10 → ℕ} {η ε : ℝ}

variable (g q x η ε) in
/-- The part of the central region on the chains between surviving tetrahedra. -/
def survivorRegion : Set g.space :=
  {p | ∃ i : CoreCell g q, ∃ y : stdSimplex ℝ (Fin 4),
    (y : Fin 4 → ℝ) ∈ cellSet x η ε i ∧ Quot.mk g.Glued ⟨cellTet i, y⟩ = p}

namespace IsCentralData

variable (H : IsCentralData g q x η ε)
include H

/-- A point in the glued space. -/
def centralMap (a : CellPoint g q x η ε) : g.space := Quot.mk g.Glued (H.cellRep a)

/-- The image of a point in the crushed space. -/
noncomputable def imageMap (a : CellPoint g q x η ε) : (crush g q).space :=
  Quot.mk (crush g q).Glued (H.imageRep a)

/-- The cells cover the region of the survivors. -/
theorem range_centralMap : range H.centralMap = survivorRegion g q x η ε := by
  ext p
  constructor
  · rintro ⟨⟨i, y⟩, rfl⟩
    exact ⟨i, ⟨_, H.cell_nonneg i y, cell_sum i y⟩, y.2, rfl⟩
  · rintro ⟨i, y, hy, rfl⟩
    exact ⟨⟨i, ⟨_, hy⟩⟩, rfl⟩

/-- The map of the cells to the space is continuous. -/
theorem continuous_centralMap : Continuous H.centralMap :=
  continuous_quot_mk.comp (continuous_sigma fun i =>
    (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)) (i := cellTet i)).comp
      ((continuous_subtype_val : Continuous fun y : cellSet x η ε i => (y : Fin 4 → ℝ)).subtype_mk
        fun y => ⟨H.cell_nonneg i y, cell_sum i y⟩))

/-- The map of the cells to the crushed space is continuous. -/
theorem continuous_imageMap : Continuous H.imageMap :=
  continuous_quot_mk.comp (continuous_sigma fun i =>
    (continuous_sigmaMk (σ := fun _ : Survivor q => stdSimplex ℝ (Fin 4)) (i := imageTet i)).comp
      ((H.continuous_imageCoord i).subtype_mk
        fun y => ⟨fun b => (H.image_mem i y).2 (.inl b), (H.image_mem i y).1⟩))

/-- Two points with one image of a cell are equal. -/
theorem eq_of_imageRep {i : CoreCell g q} {y y' : cellSet x η ε i}
    (h : H.imageRep ⟨i, y⟩ = H.imageRep ⟨i, y'⟩) : y = y' :=
  H.imageCoord_injective i (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2))

/-- Points glued from an exit face have the same image. -/
theorem imageMap_eq_of_exit {a a' : CellPoint g q x η ε} {b : Fin 4}
    (hb : (a.2 : Fin 4 → ℝ) b = 0) {f : Survivor q × Fin 4} (hf : IsOwner g f) {j : ℕ}
    (hj : j ≤ chainLength g f) (hexit : g.partner (cellTet a.1, b) = chainFace g f j)
    (h : H.cellRep a' = ⟨(g.partner (cellTet a.1, b)).1,
      relabelPoint (g.vertexMap (cellTet a.1, b))⁻¹ (H.cellRep a).2⟩) :
    H.imageMap a = H.imageMap a' := by
  rw [hexit] at h
  obtain ⟨h1, h2⟩ := H.exists_next a hb hf hj hexit
  rcases hj.lt_or_eq with hlt | heq
  · obtain ⟨z, hz, hz'⟩ := h1 hlt
    rw [← H.eq_of_cellRep (hz.trans h.symm)]
    exact congrArg (Quot.mk _) hz'.symm
  · obtain ⟨z, hz, htet, h0, hz'⟩ := h2 heq
    rw [← H.eq_of_cellRep (hz.trans h.symm)]
    refine Quot.sound ⟨f.2, h0, ?_, fun c => ?_⟩
    · show ((crush g q).partner (imageTet a.1, f.2)).1 = _
      rw [congrArg Sigma.fst hz', htet]
      rfl
    · obtain ⟨-, hz''⟩ := Sigma.mk.inj_iff.1 hz'
      have := congrArg (fun w : stdSimplex ℝ (Fin 4) => (w : Fin 4 → ℝ) (crushMap g f c))
        (eq_of_heq hz'')
      show (H.imageRep ⟨_, z⟩).2 (crushMap g ((H.imageRep a).1, f.2) c) = _
      rw [show (((H.imageRep a).1, f.2) : Survivor q × Fin 4) = f from Prod.ext htet rfl]
      refine this.trans ?_
      show (H.imageRep a).2 ((crushMap g f)⁻¹ (crushMap g f c)) = _
      rw [Perm.inv_def, symm_apply_apply]

/-- Glued points have the same image. -/
theorem imageMap_eq_of_centralMap_eq {a a' : CellPoint g q x η ε}
    (h : H.centralMap a = H.centralMap a') : H.imageMap a = H.imageMap a' := by
  rcases (mk_eq_mk_iff_of_face fun _ _ => H.cell_zero_coord a.1 a.2).1 h with e | ⟨b, hb, e⟩
  · rw [H.eq_of_cellRep e]
  replace hb : (a.2 : Fin 4 → ℝ) b = 0 := hb
  obtain ⟨f, hf, j, hj, hf' | hf'⟩ := H.exists_face a hb
  · -- an entry face: go back from the other point
    set b' := (g.partner (cellTet a.1, b)).2
    have ht : cellTet a'.1 = (g.partner (cellTet a.1, b)).1 := congrArg Sigma.fst e
    have hp : g.partner (cellTet a'.1, b') = (cellTet a.1, b) := by
      rw [ht, Prod.mk.eta, g.partner_partner]
    have hy : (a'.2 : Fin 4 → ℝ) b' = 0 := by
      have h' := congrArg (fun r : Σ _ : τ, stdSimplex ℝ (Fin 4) => (r.2 : Fin 4 → ℝ) b') e
      refine h'.trans ?_
      show (a.2 : Fin 4 → ℝ) ((g.vertexMap (cellTet a.1, b))⁻¹ b') = 0
      rw [show b' = g.vertexMap (cellTet a.1, b) b from (g.vertexMap_self _).symm, Perm.inv_def,
        symm_apply_apply, hb]
    refine (H.imageMap_eq_of_exit hy hf hj (hp.trans hf') ?_).symm
    refine Sigma.ext (by rw [hp]; rfl) (heq_of_eq (stdSimplex.ext (funext fun c => ?_)))
    have h' := congrArg
      (fun r : Σ _ : τ, stdSimplex ℝ (Fin 4) => (r.2 : Fin 4 → ℝ)
        (g.vertexMap (cellTet a.1, b) c)) e
    rw [show g.vertexMap (cellTet a'.1, b') = (g.vertexMap (cellTet a.1, b))⁻¹ by
      rw [ht, Prod.mk.eta, g.vertexMap_partner]]
    rw [inv_inv]
    refine Eq.symm (h'.trans ?_)
    show (H.cellRep a).2 ((g.vertexMap (cellTet a.1, b))⁻¹ (g.vertexMap (cellTet a.1, b) c)) = _
    rw [Perm.inv_def, symm_apply_apply]
  · exact H.imageMap_eq_of_exit hb hf hj (by rw [hf', g.partner_partner]) e

/-- The image of a point of a prism, with the forms of its layer. -/
theorem exists_layerPoint (s : ChainPlace g q) (y : cellSet x η ε (.inr s : CoreCell g q)) :
    ∃ w : Fin 4 → ℝ, w ∈ sumOne ∧
      (∀ a, H.imageCoord (.inr s) y a = w (chainPerm g s.1.1 s.2 a)) ∧
      (∀ i, 0 ≤ layerForm (placeFace s).2 (chainDepth g s.1.1 (s.2 + 1))
        (chainDepth g s.1.1 s.2) i w) ∧
      ∀ i, layerForm (placeFace s).2 (chainDepth g s.1.1 (s.2 + 1))
        (chainDepth g s.1.1 s.2) i w = 0 ↔
          prismForm x η ε (placeFace s).1 (placeKind s) (placeFace s).2 i y = 0 :=
  ⟨_, (cellMap (H.prismModel s) (layerModel s) y).2.1, H.imageCoord_inr s y,
    (cellMap (H.prismModel s) (layerModel s) y).2.2,
    cellMap_form_eq_zero_iff (H.prismModel s) (layerModel s) y⟩

/-- The image of a point of a core, with the forms of the shrunk core. -/
theorem exists_shrunkPoint (t : Survivor q) (y : cellSet x η ε (.inl t : CoreCell g q)) :
    (∀ i, 0 ≤ shrunkForm (shrinking g t) i (H.imageCoord (.inl t) y)) ∧
      ∀ i, shrunkForm (shrinking g t) i (H.imageCoord (.inl t) y) = 0 ↔
        coreForm x η ε t.1 i y = 0 :=
  ⟨(cellMap (H.coreModel t) (shrunkModel g t) y).2.2,
    cellMap_form_eq_zero_iff (H.coreModel t) (shrunkModel g t) y⟩

/-- A point of a prism goes near the face of the owner and away from the other faces. -/
theorem layer_bounds (s : ChainPlace g q) (y : cellSet x η ε (.inr s : CoreCell g q)) :
    chainDepth g s.1.1 (s.2 + 1) ≤ H.imageCoord (.inr s) y s.1.1.2 ∧
      H.imageCoord (.inr s) y s.1.1.2 ≤ chainDepth g s.1.1 s.2 ∧
      (H.imageCoord (.inr s) y s.1.1.2 = chainDepth g s.1.1 (s.2 + 1) →
        (y : Fin 4 → ℝ) (squareMate (placeKind s) (placeFace s).2) = 0) ∧
      ∀ b, b ≠ s.1.1.2 → 1 / 64 < H.imageCoord (.inr s) y b := by
  obtain ⟨w, -, himg, hnn, hzero⟩ := H.exists_layerPoint s y
  have hc : H.imageCoord (.inr s) y s.1.1.2 = w (placeFace s).2 := by
    rw [himg, chainPerm_apply]; rfl
  have h0 := hnn (.inl false)
  have h1 := hnn (.inl true)
  simp only [layerForm, Bool.false_eq_true, if_false, if_true] at h0 h1
  refine ⟨by linarith, by linarith, fun e => ?_, fun b hb => ?_⟩
  · have h := (hzero (.inl true)).1 (by simp only [layerForm, if_true]; linarith)
    simpa [prismForm] using h
  · have hne : chainPerm g s.1.1 s.2 b ≠ (placeFace s).2 := fun e =>
      hb ((chainPerm g s.1.1 s.2).injective (e.trans (chainPerm_apply g s.1.1 s.2).symm))
    have h2 := hnn (.inr (.inr (chainPerm g s.1.1 s.2 b)))
    simp only [layerForm, if_neg hne] at h2
    rw [himg]
    linarith [chainDepth_le (g := g) (f := s.1.1) s.2.2.le]

/-- A point of a core goes at least as far from each face as the room left there. -/
theorem shrunk_bounds (t : Survivor q) (y : cellSet x η ε (.inl t : CoreCell g q)) (b : Fin 4) :
    faceDepth g (t, b) ≤ H.imageCoord (.inl t) y b ∧
      (H.imageCoord (.inl t) y b = faceDepth g (t, b) → (y : Fin 4 → ℝ) b = 0) := by
  obtain ⟨hnn, hzero⟩ := H.exists_shrunkPoint t y
  exact ⟨sub_nonneg.1 (hnn (.inl b)), fun e => (hzero (.inl b)).1 (sub_eq_zero.2 e)⟩

/-- A point just before the next cell has the image only of the points glued to it. -/
theorem centralMap_eq_of_next {a : CellPoint g q x η ε} {b : Fin 4}
    (hb : (a.2 : Fin 4 → ℝ) b = 0) {f : Survivor q × Fin 4} (hf : IsOwner g f) {j : ℕ}
    (hlt : j < chainLength g f) (hexit : g.partner (cellTet a.1, b) = chainFace g f j)
    (y : cellSet x η ε (.inr ⟨⟨f, hf⟩, ⟨j, hlt⟩⟩ : CoreCell g q))
    (h : H.imageRep ⟨_, y⟩ = H.imageRep a) : H.centralMap a = H.centralMap ⟨_, y⟩ := by
  obtain ⟨z, hz, hz'⟩ := (H.exists_next a hb hf hlt.le hexit).1 hlt
  rw [← H.eq_of_imageRep (hz'.trans h.symm)]
  refine Quot.sound ⟨b, hb, ?_, fun c => ?_⟩
  · rw [hz]; exact congrArg Prod.fst hexit
  · rw [hz]
    show (a.2 : Fin 4 → ℝ) ((g.vertexMap (cellTet a.1, b))⁻¹ (g.vertexMap (cellTet a.1, b) c)) = _
    rw [Perm.inv_def, symm_apply_apply]
    rfl

/-- Points with one place in a crushed core are glued. -/
theorem centralMap_eq_of_imageRep {a a' : CellPoint g q x η ε}
    (h : H.imageRep a = H.imageRep a') : H.centralMap a = H.centralMap a' := by
  -- a point of a shrunk core and one of a layer
  have mixed : ∀ (t : Survivor q) (y : cellSet x η ε (.inl t : CoreCell g q)) (s : ChainPlace g q)
      (y' : cellSet x η ε (.inr s : CoreCell g q)),
      H.imageRep ⟨_, y⟩ = H.imageRep ⟨_, y'⟩ →
        H.centralMap ⟨_, y⟩ = H.centralMap ⟨_, y'⟩ := by
    intro t y s y' h
    obtain ⟨ht, hu⟩ := Sigma.mk.inj_iff.1 h
    have hval : H.imageCoord (.inl t) y = H.imageCoord (.inr s) y' :=
      congrArg Subtype.val (eq_of_heq hu)
    obtain ⟨⟨f, hf⟩, j, hj⟩ := s
    obtain rfl : t = f.1 := ht
    obtain ⟨h1, h2, -, -⟩ := H.layer_bounds ⟨⟨f, hf⟩, ⟨j, hj⟩⟩ y'
    obtain ⟨h3, h4⟩ := H.shrunk_bounds f.1 y f.2
    rw [faceDepth, if_pos hf] at h3 h4
    rw [hval] at h3 h4
    dsimp only at h1 h2
    obtain rfl : j = 0 := by
      by_contra hne
      linarith [chainDepth_strictAnti (g := g) (f := f) (Nat.pos_of_ne_zero hne) hj.le]
    exact H.centralMap_eq_of_next (a := ⟨_, y⟩) (h4 (le_antisymm h2 h3)) hf hj
      (chainFace_zero g f).symm y' h.symm
  obtain ⟨i, y⟩ := a
  obtain ⟨i', y'⟩ := a'
  rcases i with t | s <;> rcases i' with t' | s'
  · obtain rfl : t = t' := congrArg Sigma.fst h
    rw [H.eq_of_imageRep h]
  · exact mixed t y s' y' h
  · exact (mixed t' y' s y h.symm).symm
  · have hval : H.imageCoord (.inr s) y = H.imageCoord (.inr s') y' :=
      congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    obtain ⟨p1, p2, p3, p4⟩ := H.layer_bounds s y
    obtain ⟨p1', p2', p3', p4'⟩ := H.layer_bounds s' y'
    have hff : s.1.1 = s'.1.1 := by
      refine Prod.ext (congrArg Sigma.fst h) (by_contra fun hne => ?_)
      have := p4' _ hne
      rw [← hval] at this
      linarith [chainDepth_le (g := g) (f := s.1.1) s.2.2.le]
    obtain ⟨⟨f, hf⟩, j, hj⟩ := s
    obtain ⟨⟨f', hf'⟩, j', hj'⟩ := s'
    obtain rfl : f = f' := hff
    dsimp only at p1 p2 p3 p1' p2' p3'
    rw [hval] at p1 p2 p3
    have step : ∀ {j j' : ℕ} {hj : j < chainLength g f} {hj' : j' < chainLength g f}
        (y : cellSet x η ε (.inr ⟨⟨f, hf⟩, ⟨j, hj⟩⟩ : CoreCell g q))
        (y' : cellSet x η ε (.inr ⟨⟨f, hf⟩, ⟨j', hj'⟩⟩ : CoreCell g q)),
        H.imageRep ⟨_, y⟩ = H.imageRep ⟨_, y'⟩ → j < j' →
        (∀ u, u = H.imageCoord (.inr ⟨⟨f, hf⟩, ⟨j', hj'⟩⟩) y' f.2 →
          chainDepth g f (j + 1) ≤ u ∧ u ≤ chainDepth g f j' ∧
          (u = chainDepth g f (j + 1) → (y : Fin 4 → ℝ)
            (squareMate (placeKind (⟨⟨f, hf⟩, ⟨j, hj⟩⟩ : ChainPlace g q))
              (placeFace (⟨⟨f, hf⟩, ⟨j, hj⟩⟩ : ChainPlace g q)).2) = 0)) →
        H.centralMap ⟨_, y⟩ = H.centralMap ⟨_, y'⟩ := by
      intro j j' hj hj' y y' h hlt hu
      obtain ⟨u1, u2, u3⟩ := hu _ rfl
      obtain rfl : j' = j + 1 := by
        by_contra hne
        linarith [chainDepth_strictAnti (g := g) (f := f) (show j + 1 < j' by omega) hj'.le]
      refine H.centralMap_eq_of_next (u3 (le_antisymm u2 u1)) hf hj' ?_ y' h.symm
      have e := chainTurn_placeFace_eq (⟨⟨f, hf⟩, ⟨j, hj⟩⟩ : ChainPlace g q)
      rw [chainTurn_placeFace] at e
      exact (congrArg g.partner e).trans (g.partner_partner _)
    rcases lt_trichotomy j j' with hlt | heq | hlt
    · exact step y y' h hlt fun u hu => hu ▸ ⟨p1, p2', p3⟩
    · subst heq
      rw [H.eq_of_imageRep h]
    · refine (step y' y h.symm hlt fun u hu => ?_).symm
      rw [hu, hval]
      exact ⟨p1', p2, p3'⟩

/-- A point at the owner's side of the glued cores is glued to those with the mate's image. -/
theorem centralMap_eq_of_owner {a a' : CellPoint g q x η ε} {b : Fin 4}
    (hown : IsOwner g (imageTet a.1, b)) (hu : H.imageCoord a.1 a.2 b = 0)
    (h : H.imageRep a' = ⟨(crushPartner g (imageTet a.1, b)).1,
      relabelPoint (crushMap g (imageTet a.1, b))⁻¹ (H.imageRep a).2⟩) :
    H.centralMap a = H.centralMap a' := by
  set F : Survivor q × Fin 4 := (imageTet a.1, b) with hF
  have key : ∃ b₀, (a.2 : Fin 4 → ℝ) b₀ = 0 ∧
      g.partner (cellTet a.1, b₀) = chainFace g F (chainLength g F) := by
    obtain ⟨t | s, y⟩ := a
    · obtain ⟨h1, h2⟩ := H.shrunk_bounds t y b
      have hu : H.imageCoord (.inl t) y b = 0 := hu
      have hown : IsOwner g (t, b) := hown
      have hd : faceDepth g (t, b) = 0 :=
        le_antisymm (hu ▸ h1) (faceDepth_mem g (t, b)).1
      refine ⟨b, h2 (hu.trans hd.symm), ?_⟩
      have hlen : chainLength g (t, b) = 0 := by
        by_contra hne
        rw [faceDepth, if_pos hown] at hd
        linarith [chainDepth_strictAnti (g := g) (f := (t, b)) (Nat.pos_of_ne_zero hne) le_rfl,
          chainDepth_length g (t, b)]
      show g.partner (t.1, b) = chainFace g (t, b) (chainLength g (t, b))
      rw [hlen, chainFace_zero]
    · obtain ⟨h1, -, h3, h4⟩ := H.layer_bounds s y
      have hu : H.imageCoord (.inr s) y b = 0 := hu
      obtain rfl : b = s.1.1.2 := by_contra fun hne => by
        have := h4 b hne
        rw [hu] at this
        norm_num at this
      have hd : chainDepth g s.1.1 (s.2 + 1) = 0 :=
        le_antisymm (hu ▸ h1) (chainDepth_nonneg s.2.2)
      refine ⟨_, h3 (hu.trans hd.symm), ?_⟩
      have hlen : chainLength g s.1.1 = s.2 + 1 := by
        refine le_antisymm (not_lt.1 fun hlt => ?_) s.2.2
        linarith [chainDepth_strictAnti (g := g) (f := s.1.1) hlt le_rfl,
          chainDepth_length g s.1.1]
      have e' := chainTurn_placeFace_eq s
      rw [chainTurn_placeFace] at e'
      show g.partner ((placeFace s).1, _) = chainFace g s.1.1 (chainLength g s.1.1)
      rw [hlen]
      exact (congrArg g.partner e').trans (g.partner_partner _)
  obtain ⟨b₀, hb₀, hexit⟩ := key
  obtain ⟨z, hz, -, -, hz'⟩ := (H.exists_next a hb₀ hown le_rfl hexit).2 rfl
  have hcell : a'.1 = .inl (crushPartner g F).1 := by
    have hzero : H.imageCoord a'.1 a'.2 (crushPartner g F).2 = 0 := by
      have h' := congrArg
        (fun r : Σ _ : Survivor q, stdSimplex ℝ (Fin 4) => (r.2 : Fin 4 → ℝ) (crushPartner g F).2) h
      refine h'.trans ?_
      show H.imageCoord a.1 a.2 ((crushMap g F)⁻¹ (crushPartner g F).2) = 0
      rw [← crushMap_self, Perm.inv_def, symm_apply_apply]
      exact hu
    have ht : imageTet a'.1 = (crushPartner g F).1 := congrArg Sigma.fst h
    obtain ⟨t | s, y'⟩ := a'
    · exact congrArg Sum.inl ht
    · obtain ⟨-, -, -, h4⟩ := H.layer_bounds s y'
      have hs : s.1.1.2 = (crushPartner g F).2 := by_contra fun hne => by
        have := h4 _ (Ne.symm hne)
        rw [show H.imageCoord (.inr s) y' (crushPartner g F).2 = 0 from hzero] at this
        norm_num at this
      exact (not_isOwner_crushPartner hown
        ((Prod.ext ht hs : s.1.1 = crushPartner g F) ▸ s.1.2)).elim
  obtain ⟨i', y'⟩ := a'
  obtain rfl : i' = .inl (crushPartner g F).1 := hcell
  rw [← H.eq_of_imageRep (hz'.trans h.symm)]
  refine Quot.sound ⟨b₀, hb₀, ?_, fun c => ?_⟩
  · rw [hz]; exact congrArg Prod.fst hexit
  · rw [hz]
    show (a.2 : Fin 4 → ℝ)
      ((g.vertexMap (cellTet a.1, b₀))⁻¹ (g.vertexMap (cellTet a.1, b₀) c)) = _
    rw [Perm.inv_def, symm_apply_apply]
    rfl

/-- **The two maps have the same fibres.** -/
theorem centralMap_eq_iff (a a' : CellPoint g q x η ε) :
    H.centralMap a = H.centralMap a' ↔ H.imageMap a = H.imageMap a' := by
  refine ⟨H.imageMap_eq_of_centralMap_eq, fun h => ?_⟩
  have hzero : ∀ (a : CellPoint g q x η ε) b b',
      H.imageCoord a.1 a.2 b = 0 → H.imageCoord a.1 a.2 b' = 0 → b = b' :=
    fun a _ _ => isCrushedCore_coord_zero (H.image_mem a.1 a.2).2
  rcases (mk_eq_mk_iff_of_face (hzero a)).1 h with e | ⟨b, hb, e⟩
  · exact H.centralMap_eq_of_imageRep e.symm
  replace hb : H.imageCoord a.1 a.2 b = 0 := hb
  by_cases hown : IsOwner g (imageTet a.1, b)
  · exact H.centralMap_eq_of_owner hown hb e
  rcases (mk_eq_mk_iff_of_face (hzero a')).1 h.symm with e' | ⟨b', hb', e'⟩
  · exact H.centralMap_eq_of_imageRep e'
  replace hb' : H.imageCoord a'.1 a'.2 b' = 0 := hb'
  refine (H.centralMap_eq_of_owner (a := a') ?_ hb' e').symm
  have hbb : b' = (crushPartner g (imageTet a.1, b)).2 := by
    refine hzero a' b' _ hb' ?_
    have h' := congrArg (fun r : Σ _ : Survivor q, stdSimplex ℝ (Fin 4) =>
      (r.2 : Fin 4 → ℝ) (crushPartner g (imageTet a.1, b)).2) e
    refine h'.trans ?_
    show H.imageCoord a.1 a.2 ((crushMap g (imageTet a.1, b))⁻¹ _) = 0
    rw [← crushMap_self, Perm.inv_def, symm_apply_apply]
    exact hb
  have ht : imageTet a'.1 = (crushPartner g (imageTet a.1, b)).1 := congrArg Sigma.fst e
  rw [show ((imageTet a'.1, b') : Survivor q × Fin 4) = crushPartner g (imageTet a.1, b) from
    Prod.ext ht hbb]
  exact (isOwner_or (g := g)).resolve_left hown

/-- Every point of a crushed core is the place of an image. -/
theorem exists_imageRep (t : Survivor q) {u : stdSimplex ℝ (Fin 4)} (hu : u ∈ crushedCore) :
    ∃ a : CellPoint g q x η ε, H.imageRep a = ⟨t, u⟩ := by
  classical
  by_cases hmid : ∀ b, faceDepth g (t, b) ≤ (u : Fin 4 → ℝ) b
  · have hm : (u : Fin 4 → ℝ) ∈ {y | y ∈ sumOne ∧ ∀ i, 0 ≤ shrunkForm (shrinking g t) i y} :=
      ⟨u.2.2, fun i => by
        rcases i with b | i
        exacts [sub_nonneg.2 (hmid b), hu (.inr i)]⟩
    refine ⟨⟨.inl t, (cellMap (H.coreModel t) (shrunkModel g t)).symm ⟨_, hm⟩⟩,
      Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))⟩
    exact ((H.imageCoord_inl t _).trans (congrArg Subtype.val
      ((cellMap (H.coreModel t) (shrunkModel g t)).apply_symm_apply ⟨_, hm⟩)) :)
  push Not at hmid
  obtain ⟨b, hb⟩ := hmid
  have hu0 : 0 ≤ (u : Fin 4 → ℝ) b := hu (.inl b)
  have hown : IsOwner g (t, b) := by
    by_contra h
    rw [faceDepth, if_neg h] at hb
    exact not_lt.2 hu0 hb
  rw [faceDepth, if_pos hown] at hb
  have hex : ∃ j, j < chainLength g (t, b) ∧ chainDepth g (t, b) (j + 1) ≤ (u : Fin 4 → ℝ) b := by
    refine ⟨chainLength g (t, b) - 1, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (chainLength g (t, b)) with h | h
      · have := chainDepth_length g (t, b)
        rw [h] at this
        linarith
      · omega
    · rcases Nat.eq_zero_or_pos (chainLength g (t, b)) with h | h
      · have := chainDepth_length g (t, b)
        rw [h] at this
        linarith
      · rw [Nat.sub_add_cancel h, chainDepth_length]
        exact hu0
  obtain ⟨hj, hlow⟩ := Nat.find_spec hex
  have hhigh : (u : Fin 4 → ℝ) b ≤ chainDepth g (t, b) (Nat.find hex) := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]; exact hb.le
    · by_contra h'
      refine Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega) ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel h]
      exact (not_le.1 h').le
  let s : ChainPlace g q := ⟨⟨(t, b), hown⟩, ⟨Nat.find hex, hj⟩⟩
  set ρ := chainPerm g (t, b) (Nat.find hex) with hρ
  have hc : ρ b = (placeFace s).2 := chainPerm_apply g (t, b) _
  have hw : (fun i => (u : Fin 4 → ℝ) (ρ⁻¹ i)) ∈ {y | y ∈ sumOne ∧ ∀ i, 0 ≤
      layerForm (placeFace s).2 (chainDepth g (t, b) (Nat.find hex + 1))
        (chainDepth g (t, b) (Nat.find hex)) i y} := by
    refine ⟨(Equiv.sum_comp ρ⁻¹ _).trans u.2.2, fun i => ?_⟩
    have hinv : ρ⁻¹ (placeFace s).2 = b := by rw [← hc, Perm.inv_def, symm_apply_apply]
    rcases i with e | a | a
    · cases e <;>
        simp only [layerForm, Bool.false_eq_true, if_false, if_true, hinv] <;> linarith
    · simp only [layerForm]
      split_ifs with h
      · exact zero_le_one
      · exact hu (.inr (.inl _))
    · simp only [layerForm]
      split_ifs with h
      · exact zero_le_one
      · have hne : b ≠ ρ⁻¹ a := fun e => h (by rw [← hc, e, Perm.inv_def, apply_symm_apply])
        have h' := hu (.inr (.inr ⟨{b, ρ⁻¹ a}, Finset.card_pair hne⟩))
        simp only [crushedForm, Finset.sum_pair hne] at h'
        rw [hinv]
        exact h'
  refine ⟨⟨.inr s, (cellMap (H.prismModel s) (layerModel s)).symm ⟨_, hw⟩⟩,
    Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i => ?_)))⟩
  refine ((H.imageCoord_inr s _ i).trans (congrFun (congrArg Subtype.val
    ((cellMap (H.prismModel s) (layerModel s)).apply_symm_apply ⟨_, hw⟩)) _)).trans ?_
  show (u : Fin 4 → ℝ) (ρ⁻¹ (ρ i)) = _
  rw [Perm.inv_def, symm_apply_apply]
  rfl

/-- The images cover the crushed region. -/
theorem range_imageMap : range H.imageMap = crushedRegion (crush g q) := by
  ext p
  simp only [crushedRegion, mem_iUnion, mem_image, mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨imageTet a.1, (H.imageRep a).2, (H.image_mem a.1 a.2).2, rfl⟩
  · rintro ⟨t, u, hu, rfl⟩
    obtain ⟨a, ha⟩ := H.exists_imageRep t hu
    exact ⟨a, congrArg (Quot.mk (crush g q).Glued) ha⟩

/-- **The survivor region is the union of the crushed cores.** -/
theorem exists_coreHomeomorph :
    ∃ Φ : survivorRegion g q x η ε ≃ₜ crushedRegion (crush g q),
      ∀ a, (Φ ⟨H.centralMap a, H.range_centralMap.subset (mem_range_self a)⟩ : (crush g q).space)
        = H.imageMap a := by
  have : ∀ i : CoreCell g q, CompactSpace (cellSet x η ε i) := compactSpace_cellSet H
  have := g.t2Space_space
  have := (crush g q).t2Space_space
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_range H.continuous_centralMap H.continuous_imageMap
    H.centralMap_eq_iff
  refine ⟨(Homeomorph.setCongr H.range_centralMap.symm).trans
    (Φ.trans (Homeomorph.setCongr H.range_imageMap)), fun a => ?_⟩
  exact hΦ a

end IsCentralData

end NormalSurfaces
