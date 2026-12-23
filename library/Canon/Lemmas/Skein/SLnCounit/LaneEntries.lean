/-
Lanes of strands in both directions and the entries of block crossings.
-/
import Canon.Lemmas.RibbonGraph.LaneBraid
import Canon.Lemmas.Skein.SLnCounit.Resolved
import Canon.Lemmas.Skein.SLnCounit.ValuesJuxtapose
import Canon.Lemmas.Skein.SLnTriangle.EndWord

/-!
# The entries of lanes of strands

Morphisms between different objects are compared by their entries at lists of states.  Lanes of
coloured strands whose points carry labels realise a morphism when their value has its entries.
Realisable morphisms are closed under composition and juxtaposition, contain the inverse
braiding of two words, and are determined by the orders of the labels at the two ends.

## Main definitions

* `Skein.SLnCounit.SameEntries`: morphisms with the same entries.
* `Skein.SLnCounit.lanesVal`: the value of lanes of strands with given letters.
* `Skein.SLnCounit.Realises`: realisation by layered lanes.

## Main results

* `Skein.SLnCounit.Realises.sameEntries`: uniqueness.
* `Skein.SLnCounit.realises_tensorδ`: the exchange of the middle two of four words.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped ContDiff

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} {v : Rˣ}
  {X Y Z X' Y' Z' X'' Y'' : VectorCat R n v}

/-- Two morphisms have the same entries, their ends having as many strands. -/
def SameEntries (f : X ⟶ Y) (g : X' ⟶ Y') : Prop :=
  strandCount X.word = strandCount X'.word ∧ strandCount Y.word = strandCount Y'.word ∧
    ∀ a b, entry f a b = entry g a b

namespace SameEntries

/-- A morphism has its own entries. -/
theorem refl (f : X ⟶ Y) : SameEntries f f :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

/-- Having the same entries is symmetric. -/
theorem symm {f : X ⟶ Y} {g : X' ⟶ Y'} (h : SameEntries f g) : SameEntries g f :=
  ⟨h.1.symm, h.2.1.symm, fun a b => (h.2.2 a b).symm⟩

/-- Having the same entries is transitive. -/
theorem trans {f : X ⟶ Y} {g : X' ⟶ Y'} {h : X'' ⟶ Y''} (e : SameEntries f g)
    (e' : SameEntries g h) : SameEntries f h :=
  ⟨e.1.trans e'.1, e.2.1.trans e'.2.1, fun a b => (e.2.2 a b).trans (e'.2.2 a b)⟩

/-- A morphism that keeps the states may be put before. -/
theorem comp_left {f : X ⟶ Y} (hf : Preserves f) (g : Y ⟶ Z) : SameEntries (f ≫ g) g :=
  ⟨hf.1, rfl, hf.entry_comp_left g⟩

/-- A morphism that keeps the states may be put after. -/
theorem comp_right (f : X ⟶ Y) {g : Y ⟶ Z} (hg : Preserves g) : SameEntries (f ≫ g) f :=
  ⟨rfl, hg.1.symm, hg.entry_comp_right f⟩

/-- All morphisms that keep the states have the same entries for one number of strands. -/
theorem of_preserves {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : Preserves f) (hg : Preserves g)
    (h : strandCount X.word = strandCount X'.word) : SameEntries f g :=
  ⟨h, hf.1.symm.trans (h.trans hg.1), fun a b => by rw [hf.2, hg.2, h]⟩

/-- Composites of morphisms with the same entries have the same entries. -/
theorem comp {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'} (hf : SameEntries f f')
    (hg : SameEntries g g') : SameEntries (f ≫ g) (f' ≫ g') := by
  refine ⟨hf.1, hg.2.1, fun a c => ?_⟩
  rw [entry_comp, entry_comp]
  have hex : ∀ p : ((vectorBraiding (R := R) n v).val Y.word).ι,
      ∃ p', stateList v Y'.word p' = stateList v Y.word p := fun p =>
    exists_stateList_eq v _ _ ((length_stateList _ p).trans hf.2.1)
  choose φ hφ using hex
  refine Fintype.sum_bijective φ ⟨fun p q h => stateList_injective _ ?_, fun q => ?_⟩ _ _
    fun p => by rw [hf.2.2, hg.2.2, hφ]
  · rw [← hφ p, h, hφ q]
  · obtain ⟨p, hp⟩ := exists_stateList_eq v Y.word (stateList v Y'.word q)
      ((length_stateList _ q).trans hf.2.1.symm)
    exact ⟨p, stateList_injective _ ((hφ p).trans hp)⟩

/-- Juxtapositions of morphisms with the same entries have the same entries. -/
theorem tensorHom {f : X ⟶ Y} {f' : X' ⟶ Y'} {Z₁ Z₂ W₁ W₂ : VectorCat R n v} {g : Z₁ ⟶ Z₂}
    {g' : W₁ ⟶ W₂} (hf : SameEntries f f') (hg : SameEntries g g') :
    SameEntries (f ⊗ₘ g) (f' ⊗ₘ g') := by
  refine ⟨congrArg₂ (· + ·) hf.1 hg.1, congrArg₂ (· + ·) hf.2.1 hg.2.1, fun a b => ?_⟩
  by_cases ha : a.length = strandCount X.word + strandCount Z₁.word
  · by_cases hb : b.length = strandCount Y.word + strandCount Z₂.word
    · have h1 : (a.take (strandCount X.word)).length = strandCount X.word :=
        List.length_take_of_le (by omega)
      have h2 : (b.take (strandCount Y.word)).length = strandCount Y.word :=
        List.length_take_of_le (by omega)
      rw [← List.take_append_drop (strandCount X.word) a,
        ← List.take_append_drop (strandCount Y.word) b, entry_tensorHom f g h1 h2,
        entry_tensorHom f' g' (h1.trans hf.1) (h2.trans hf.2.1), hf.2.2, hg.2.2]
    · rw [entry_eq_zero_right (f ⊗ₘ g) a hb, entry_eq_zero_right]
      exact fun e => hb (e.trans (congrArg₂ (· + ·) hf.2.1 hg.2.1).symm)
  · rw [entry_eq_zero_left (f ⊗ₘ g) ha, entry_eq_zero_left]
    exact fun e => ha (e.trans (congrArg₂ (· + ·) hf.1 hg.1).symm)

/-- Morphisms between the same objects with the same entries are equal. -/
theorem eq {f g : X ⟶ Y} (h : SameEntries f g) : f = g :=
  hom_ext_entry h.2.2

end SameEntries

variable {k a b : ℕ}

variable (v) in
/-- The moving points of lanes of strands with the given letters. -/
abbrev strandTracks (L : Lanes k) (ℓ : Fin k → Bool) : MovingPoints (Fin k) (VectorCat R n v) :=
  L.tracks (fun _ => colour v) fun i => !ℓ i

variable (v) in
/-- The value of lanes of strands with the given letters. -/
def lanesVal (L : Lanes k) (ℓ : Fin k → Bool) :
    ((strandTracks (R := R) (n := n) v L ℓ).boundary 0).evalObj ⟶
      ((strandTracks (R := R) (n := n) v L ℓ).boundary 1).evalObj :=
  (strandTracks v L ℓ).diagram.presentedVal (VectorCat.isRibbon_twist v)
    (L.isCentred_tracks_zero _ _) (L.isCentred_tracks_one _ _)

/-- A point with a letter contributes that letter. -/
theorem ptObj_letter (p w : ℝ × ℝ) (x : Bool) :
    Boundary.ptObj ((p, w, colour (R := R) (n := n) v, !x) : _ × _ × VectorCat R n v × Bool) =
      ⟨.gen x⟩ := by
  cases x <;> rfl

/-- The objects of lanes, listed upwards. -/
theorem map_ptObj_strandTracks (L : Lanes k) (ℓ : Fin k → Bool) {t : ℝ}
    (e : Equiv.Perm (Fin k)) (hmono : StrictMono fun i => (L.pos (e i) t).2) :
    ((strandTracks (R := R) (n := n) v L ℓ).boundary t).pointList.map Boundary.ptObj =
      List.ofFn fun i => (⟨.gen (ℓ (e i))⟩ : VectorCat R n v) := by
  rw [← Boundary.eq_pointList _ (l := List.ofFn fun i =>
      (L.pos (e i) t, ((1 : ℝ), (0 : ℝ)), colour (R := R) v, !ℓ (e i)))
    (List.pairwise_ofFn.2 fun i j hij => Or.inl (hmono hij)) fun p => ?_, List.map_ofFn]
  · exact congrArg List.ofFn (funext fun i => ptObj_letter _ _ _)
  · show p ∈ _ ↔ p ∈ range _
    rw [List.mem_ofFn, mem_range]
    exact ⟨fun ⟨i, h⟩ => ⟨e i, h⟩, fun ⟨i, h⟩ => ⟨e.symm i, by rw [e.apply_symm_apply]; exact h⟩⟩

/-- Lanes have a strand for each point. -/
theorem strandCount_strandTracks (L : Lanes k) (ℓ : Fin k → Bool) (t : ℝ) :
    strandCount ((strandTracks (R := R) (n := n) v L ℓ).boundary t).evalObj.word = k := by
  rw [strandCount_evalObj (x := false) (by rintro _ ⟨i, rfl⟩; rfl)]
  classical
  set A := (strandTracks (R := R) (n := n) v L ℓ).boundary t
  have hnd : A.pointList.Nodup :=
    A.pairwise_pointList.imp fun {p q} h => fun e => Boundary.Before.irrefl q (e ▸ h)
  rw [← List.toFinset_card_of_nodup hnd,
    show A.pointList.toFinset =
      Finset.univ.image fun i => (L.pos i t, ((1 : ℝ), (0 : ℝ)), colour (R := R) v, !ℓ i) by
      ext p
      rw [List.mem_toFinset, Boundary.mem_pointList, Finset.mem_image]
      exact ⟨fun ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩,
    Finset.card_image_of_injective _ fun i j h => L.pos_injective i j t (Prod.mk.inj h).1,
    Finset.card_univ, Fintype.card_fin]

/-- Every diagram with the figure of lanes has the entries of their value. -/
theorem sameEntries_lanesVal (L : Lanes k) (ℓ : Fin k → Bool)
    {A B : Boundary (VectorCat R n v)} (hA : A.IsCentred) (hB : B.IsCentred)
    (hAp : A.pts = ((strandTracks v L ℓ).boundary 0).pts)
    (hBp : B.pts = ((strandTracks v L ℓ).boundary 1).pts) {D : Diagram A B}
    (hD : D.figure = (strandTracks v L ℓ).figure) :
    SameEntries (D.presentedVal (VectorCat.isRibbon_twist v) hA hB) (lanesVal v L ℓ) := by
  obtain rfl : A = _ := Boundary.eq_of_pts_eq hAp
  obtain rfl : B = _ := Boundary.eq_of_pts_eq hBp
  rw [lanesVal, Diagram.presentedVal_eq_of_figure_eq (VectorCat.isRibbon_twist v) hA hB
    (hD.trans (MovingPoints.figure_diagram _).symm)]
  exact SameEntries.refl _

/-- The numbering of the lanes does not change the entries. -/
theorem sameEntries_lanesVal_reindex (L : Lanes k) (ℓ : Fin k → Bool) (e : Equiv.Perm (Fin k)) :
    SameEntries (lanesVal (R := R) (n := n) v (L.reindex e) (ℓ ∘ e)) (lanesVal v L ℓ) :=
  sameEntries_lanesVal L ℓ _ _ (MovingPoints.boundary_reindex (strandTracks v L ℓ) e 0)
    (MovingPoints.boundary_reindex (strandTracks v L ℓ) e 1)
    ((MovingPoints.figure_diagram _).trans ((strandTracks v L ℓ).figure_reindex e))

/-- One family after another has the entries of the composite. -/
theorem sameEntries_lanesVal_concat {Y₀ Z₀ : VectorCat R n v} {L M : Lanes k}
    (h : ∀ i, L.pos i 1 = M.pos i 0) {ℓ : Fin k → Bool} {f : X ⟶ Y₀} {g : Y₀ ⟶ Z₀}
    (hL : SameEntries (lanesVal v L ℓ) f) (hM : SameEntries (lanesVal v M ℓ) g) :
    SameEntries (lanesVal v (L.concat M h) ℓ) (f ≫ g) := by
  rw [lanesVal, Lanes.presentedVal_concat]
  refine (SameEntries.comp_left (Preserves.eqToHom _) _).trans (hL.comp ?_)
  refine (SameEntries.comp_left (Preserves.eqToHom _) _).trans ?_
  exact (SameEntries.comp_right _ (Preserves.eqToHom _)).trans hM

/-- Lanes that slide keeping their order keep the states. -/
theorem sameEntries_lanesVal_slide {p q : Fin k → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    (hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1) (hinj : Function.Injective p)
    (hpq : ∀ i j, p i < p j → q i < q j) (ℓ : Fin k → Bool)
    (hX : strandCount X.word = k) :
    SameEntries (lanesVal v (Lanes.slide p q hp hq hinj hpq) ℓ) (𝟙 X) := by
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm (Fin k), StrictMono (p ∘ e) :=
    ⟨Tuple.sort p, (Tuple.monotone_sort p).strictMono_of_injective
      (hinj.comp (Tuple.sort p).injective)⟩
  have hw := map_ptObj_strandTracks (R := R) (n := n) (v := v) (Lanes.slide p q hp hq hinj hpq) ℓ
    (t := 0) e fun i j hij => by simpa [Lanes.slide_pos_zero] using he hij
  have hw' := map_ptObj_strandTracks (R := R) (n := n) (v := v) (Lanes.slide p q hp hq hinj hpq) ℓ
    (t := 1) e fun i j hij => by simpa [Lanes.slide_pos_one] using hpq _ _ (he hij)
  rw [lanesVal, Lanes.presentedVal_slide _ _ _ hp hq hinj hpq (hw.trans hw'.symm)]
  exact SameEntries.of_preserves (Preserves.eqToHom _) (Preserves.id X)
    ((strandCount_strandTracks _ _ _).trans hX.symm)

/-- Lanes side by side have the entries of the juxtaposition. -/
theorem sameEntries_lanesVal_juxtapose (L : Lanes a) (M : Lanes b) (ℓ : Fin a → Bool)
    (ℓ' : Fin b → Bool) :
    SameEntries (lanesVal (R := R) (n := n) v (L.juxtapose M) (Fin.append ℓ ℓ'))
      (lanesVal v L ℓ ⊗ₘ lanesVal v M ℓ') := by
  set N := strandTracks (R := R) (n := n) v (L.juxtapose M) (Fin.append ℓ ℓ')
  have hb : ∀ t, (((strandTracks (R := R) (n := n) v L ℓ).boundary t).tensor
      ((strandTracks v M ℓ').boundary t)).pts = (N.boundary t).pts := fun t => by
    ext z
    simp only [Boundary.tensor, MovingPoints.boundary, Lanes.tracks, mem_union, mem_image,
      mem_range, N]
    constructor
    · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
      · exact ⟨Fin.castAdd b i, by
          simp [Lanes.juxtapose, Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect]⟩
      · exact ⟨Fin.natAdd a j, by
          simp [Lanes.juxtapose, Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect]⟩
    · rintro ⟨l, rfl⟩
      induction l using Fin.addCases with
      | left i => exact Or.inl ⟨_, ⟨i, rfl⟩, by
          simp [Lanes.juxtapose, Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect]⟩
      | right j => exact Or.inr ⟨_, ⟨j, rfl⟩, by
          simp [Lanes.juxtapose, Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect]⟩
  have hcA := (L.isCentred_tracks_zero (fun _ => colour (R := R) (n := n) v) fun i => !ℓ i).tensor
    (M.isCentred_tracks_zero (fun _ => colour (R := R) (n := n) v) fun i => !ℓ' i)
  have hcB := (L.isCentred_tracks_one (fun _ => colour (R := R) (n := n) v) fun i => !ℓ i).tensor
    (M.isCentred_tracks_one (fun _ => colour (R := R) (n := n) v) fun i => !ℓ' i)
  obtain ⟨H, hH⟩ := N.exists_diagram _ _ (hb 0) (hb 1)
  have hT : (strandTracks v L ℓ).diagram.IsTensor (strandTracks v M ℓ').diagram H := by
    show H.figure = _
    rw [hH, MovingPoints.figure_diagram, MovingPoints.figure_diagram]
    refine (Lanes.figure_juxtapose L M _ _).trans ?_
    simp [strandTracks, Fin.append]
  refine (sameEntries_lanesVal _ _ hcA hcB (hb 0) (hb 1) hH).symm.trans ?_
  rw [hT.presentedVal_eq R (VectorCat.isRibbon_twist v) (L.isCentred_tracks_zero _ _)
    (L.isCentred_tracks_one _ _) (M.isCentred_tracks_zero _ _) (M.isCentred_tracks_one _ _)]
  exact (SameEntries.comp_left (Preserves.inv (Preserves.evalObjTensor _ _)) _).trans
    (SameEntries.comp_right _ (Preserves.evalObjTensor _ _))

/-! ### Realisations -/

variable {ι : Type*}

variable (v) in
/-- **Labelled layered lanes realise the morphism `f`**: their points are labelled from below by
`l` at the bottom and by `l'` at the top, carry the letters of the labels, are layered by the
ranks of the labels, and their value has the entries of `f`. -/
def Realises (letter : ι → Bool) (rank : ι → ℝ) (l l' : List ι) (f : X ⟶ Y) : Prop :=
  ∃ (k : ℕ) (L : Lanes k) (lab : Fin k → ι) (e : Equiv.Perm (Fin k)),
    List.ofFn lab = l ∧ List.ofFn (lab ∘ e) = l' ∧ StrictMono (fun i => (L.pos i 0).2) ∧
      StrictMono (fun i => (L.pos (e i) 1).2) ∧ L.Layered (rank ∘ lab) ∧
        SameEntries (lanesVal v L (letter ∘ lab)) f

namespace Realises

variable {letter : ι → Bool} {rank : ι → ℝ} {l l' l'' m m' : List ι}

/-- Realisation depends only on the entries. -/
theorem congr {f : X ⟶ Y} {g : X' ⟶ Y'} (h : Realises v letter rank l l' f)
    (hg : SameEntries f g) : Realises v letter rank l l' g := by
  obtain ⟨k, L, lab, e, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨k, L, lab, e, h1, h2, h3, h4, h5, h6.trans hg⟩

/-- Resting lanes realise the identities. -/
theorem id (letter : ι → Bool) (rank : ι → ℝ) (l : List ι)
    (hX : strandCount X.word = l.length) : Realises v letter rank l l (𝟙 X) := by
  refine ⟨l.length, Lanes.straight l.length, l.get, Equiv.refl _, List.ofFn_get l,
    List.ofFn_get l, fun i j h => ?_, fun i j h => ?_, Lanes.layered_slide _ _ _ _ _,
    sameEntries_lanesVal_slide _ _ _ _ _ hX⟩ <;>
  simpa [Lanes.straight_pos] using Lanes.strictMono_evenPos _ h

/-- **Realisations compose.** -/
theorem comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Realises v letter rank l l' f)
    (hg : Realises v letter rank l' l'' g) : Realises v letter rank l l'' (f ≫ g) := by
  obtain ⟨k, L, lab, e, hl, hl', hL0, hL1, hLlay, hLv⟩ := hf
  obtain ⟨k', M, lab', e', hm, hm', hM0, hM1, hMlay, hMv⟩ := hg
  obtain rfl : k' = k := by
    simpa using congrArg List.length (hm.trans hl'.symm)
  obtain rfl : lab' = lab ∘ e := List.ofFn_injective (hm.trans hl'.symm)
  set M' := M.reindex e.symm
  have hord : ∀ i j, (L.pos i 1).2 < (L.pos j 1).2 → (M'.pos i 0).2 < (M'.pos j 0).2 := by
    intro i j h
    refine hM0 (hL1.lt_iff_lt.1 ?_)
    simpa using h
  set S := Lanes.slide (fun i => (L.pos i 1).2) (fun i => (M'.pos i 0).2)
    (fun i => (L.pos_mem i 1).2) (fun i => (M'.pos_mem i 0).2)
    (Lanes.snd_injective_of_fst L.fst_one) hord
  have hS : ∀ i, L.pos i 1 = S.pos i 0 := fun i => by
    rw [Lanes.slide_pos_zero]
    exact Prod.ext (L.fst_one i) rfl
  have hM' : ∀ i, (L.concat S hS).pos i 1 = M'.pos i 0 := fun i => by
    rw [Lanes.concat_pos_one, Lanes.slide_pos_one]
    exact Prod.ext (M'.fst_zero i).symm rfl
  refine ⟨k', (L.concat S hS).concat M' hM', lab, e * e', hl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hm']; rfl
  · simpa only [Lanes.concat_pos_zero] using hL0
  · intro i j h
    simp only [Lanes.concat_pos_one]
    simpa [M', Lanes.reindex] using hM1 h
  · refine (hLlay.concat (Lanes.layered_slide _ _ _ _ _) hS).concat ?_ hM'
    intro t i j hy hr
    exact hMlay t (e.symm i) (e.symm j) hy (by simpa using hr)
  · refine (sameEntries_lanesVal_concat hM'
      (sameEntries_lanesVal_concat hS hLv (g := 𝟙 Y) (sameEntries_lanesVal_slide _ _ _ _ _ ?_))
      (?_ : SameEntries _ g)).trans ?_
    · rw [← hLv.2.1, strandCount_strandTracks]
    · refine SameEntries.trans ?_ hMv
      rw [show letter ∘ lab = (letter ∘ lab ∘ e) ∘ e.symm by funext i; simp]
      exact sameEntries_lanesVal_reindex M (letter ∘ lab ∘ e) e.symm
    · rw [Category.comp_id]
      exact SameEntries.refl _

/-- **Realisations juxtapose.** -/
theorem tensorHom {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : Realises v letter rank l l' f)
    (hg : Realises v letter rank m m' g) :
    Realises v letter rank (l ++ m) (l' ++ m') (f ⊗ₘ g) := by
  obtain ⟨a, L, lab, e, hl, hl', hL0, hL1, hLlay, hLv⟩ := hf
  obtain ⟨b, M, lab', e', hm, hm', hM0, hM1, hMlay, hMv⟩ := hg
  set E : Equiv.Perm (Fin (a + b)) := finSumFinEquiv.permCongr (e.sumCongr e')
  have hEl : ∀ i, E (Fin.castAdd b i) = Fin.castAdd b (e i) := fun i => by
    simp [E, Equiv.permCongr_apply]
  have hEr : ∀ j, E (Fin.natAdd a j) = Fin.natAdd a (e' j) := fun j => by
    simp [E, Equiv.permCongr_apply]
  have hmono : ∀ t (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) (P : Equiv.Perm (Fin (a + b))),
      (∀ i, P (Fin.castAdd b i) = Fin.castAdd b (p i)) →
      (∀ j, P (Fin.natAdd a j) = Fin.natAdd a (q j)) →
      StrictMono (fun i => (L.pos (p i) t).2) → StrictMono (fun j => (M.pos (q j) t).2) →
      StrictMono fun i => ((L.juxtapose M).pos (P i) t).2 := by
    intro t p q P hPl hPr hp hq i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        have := hp (show i < j from hij)
        simp [hPl, Lanes.juxtapose, Block.lHalf, Block.app_rect]
        linarith
      | right j =>
        simp [hPl, hPr, Lanes.juxtapose, Block.lHalf, Block.rHalf, Block.app_rect]
        linarith [(L.pos_mem (p i) t).2.2, (M.pos_mem (q j) t).2.1]
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij
        omega
      | right j =>
        have := hq (show i < j from Fin.lt_def.2 (Nat.lt_of_add_lt_add_left (Fin.lt_def.1 hij)))
        simp [hPr, Lanes.juxtapose, Block.rHalf, Block.app_rect]
        linarith
  refine ⟨a + b, L.juxtapose M, Fin.append lab lab', E, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.ofFn_fin_append, hl, hm]
  · rw [show Fin.append lab lab' ∘ E = Fin.append (lab ∘ e) (lab' ∘ e') from ?_,
      List.ofFn_fin_append, hl', hm']
    funext i
    induction i using Fin.addCases with
    | left i => simp only [Function.comp_apply, hEl, Fin.append_left]
    | right i => simp only [Function.comp_apply, hEr, Fin.append_right]
  · simpa using hmono 0 1 1 1 (fun _ => rfl) (fun _ => rfl) hL0 hM0
  · exact hmono 1 e e' E hEl hEr hL1 hM1
  · exact Lanes.layered_juxtapose (by simpa [Function.comp_def] using hLlay)
      (by simpa [Function.comp_def] using hMlay)
  · rw [show letter ∘ Fin.append lab lab' = Fin.append (letter ∘ lab) (letter ∘ lab') from ?_]
    · exact (sameEntries_lanesVal_juxtapose _ _ _ _).trans (hLv.tensorHom hMv)
    funext i
    induction i using Fin.addCases <;> simp

/-- **Uniqueness**: for distinct labels with distinct ranks the orders at the ends determine the
entries. -/
theorem sameEntries {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : Realises v letter rank l l' f)
    (hg : Realises v letter rank l l' g) (hnd : (l.map rank).Nodup) : SameEntries f g := by
  obtain ⟨k, L, lab, e, hl, hl', hL0, hL1, hLlay, hLv⟩ := hf
  obtain ⟨k', M, lab', e', hm, hm', hM0, hM1, hMlay, hMv⟩ := hg
  obtain rfl : k' = k := by simpa using congrArg List.length (hm.trans hl.symm)
  obtain rfl : lab' = lab := List.ofFn_injective (hm.trans hl.symm)
  have hinj : Function.Injective (rank ∘ lab') := by
    rw [← List.nodup_ofFn, ← List.map_ofFn, hl]
    exact hnd
  obtain rfl : e' = e :=
    Equiv.ext fun i => hinj.of_comp (congrFun (List.ofFn_injective (hm'.trans hl'.symm)) i)
  refine hLv.symm.trans (SameEntries.trans ?_ hMv)
  have hS : ∀ i j, (L.pos i 0).2 < (L.pos j 0).2 → (M.pos i 0).2 < (M.pos j 0).2 := fun i j h =>
    hM0 (hL0.lt_iff_lt.1 h)
  have hT : ∀ i j, (M.pos i 1).2 < (M.pos j 1).2 → (L.pos i 1).2 < (L.pos j 1).2 := fun i j h => by
    obtain ⟨i, rfl⟩ := e'.surjective i
    obtain ⟨j, rfl⟩ := e'.surjective j
    exact hL1 (hM1.lt_iff_lt.1 h)
  set S := Lanes.slide (fun i => (L.pos i 0).2) (fun i => (M.pos i 0).2)
    (fun i => (L.pos_mem i 0).2) (fun i => (M.pos_mem i 0).2)
    (Lanes.snd_injective_of_fst L.fst_zero) hS
  set T := Lanes.slide (fun i => (M.pos i 1).2) (fun i => (L.pos i 1).2)
    (fun i => (M.pos_mem i 1).2) (fun i => (L.pos_mem i 1).2)
    (Lanes.snd_injective_of_fst M.fst_one) hT
  have hSM : ∀ i, S.pos i 1 = M.pos i 0 := fun i =>
    (Lanes.slide_pos_one ..).trans (Prod.ext (M.fst_zero i).symm rfl)
  have hMT : ∀ i, (S.concat M hSM).pos i 1 = T.pos i 0 := fun i => by
    rw [Lanes.concat_pos_one, Lanes.slide_pos_zero]
    exact Prod.ext (M.fst_one i) rfl
  set N := (S.concat M hSM).concat T hMT
  have h0 : ∀ i, L.pos i 0 = N.pos i 0 := fun i => by
    rw [Lanes.concat_pos_zero, Lanes.concat_pos_zero, Lanes.slide_pos_zero]
    exact Prod.ext (L.fst_zero i) rfl
  have h1 : ∀ i, L.pos i 1 = N.pos i 1 := fun i => by
    rw [Lanes.concat_pos_one, Lanes.slide_pos_one]
    exact Prod.ext (L.fst_one i) rfl
  have hN : N.Layered (rank ∘ lab') :=
    ((Lanes.layered_slide _ _ _ _ _).concat hMlay hSM).concat (Lanes.layered_slide _ _ _ _ _) hMT
  set ℓ := letter ∘ lab'
  obtain ⟨D, hD⟩ := (strandTracks (R := R) (n := n) v N ℓ).exists_diagram
    ((strandTracks v L ℓ).boundary 0) ((strandTracks v L ℓ).boundary 1)
    (by simp [MovingPoints.boundary, Lanes.tracks, h0])
    (by simp [MovingPoints.boundary, Lanes.tracks, h1])
  refine SameEntries.trans (g := lanesVal v N ℓ) ?_ ?_
  · rw [lanesVal, Lanes.presentedVal_eq_of_same_ends (VectorCat.isRibbon_twist v) _ _ L N hinj
      hLlay hN h0 h1 (L.isCentred_tracks_zero _ _) (L.isCentred_tracks_one _ _) rfl rfl
      (MovingPoints.figure_diagram _) hD]
    exact sameEntries_lanesVal N ℓ _ _ (by simp [MovingPoints.boundary, Lanes.tracks, h0])
      (by simp [MovingPoints.boundary, Lanes.tracks, h1]) hD
  · refine (sameEntries_lanesVal_concat hMT
      (sameEntries_lanesVal_concat hSM (f := 𝟙 _)
        (sameEntries_lanesVal_slide _ _ _ _ _ (strandCount_strandTracks (v := v) M ℓ 0))
        (SameEntries.refl (lanesVal v M ℓ)))
      (sameEntries_lanesVal_slide _ _ _ _ _ (strandCount_strandTracks (v := v) M ℓ 1) :
        SameEntries _ (𝟙 _))).trans ?_
    rw [Category.id_comp, Category.comp_id]
    exact SameEntries.refl _

end Realises

/-- Two lanes that cross, the first from the lower to the upper quarter through the back. -/
def backLanes : Lanes 2 where
  pos i t := (1 - (Lanes.crossLanes.pos i t).1, (Lanes.crossLanes.pos i t).2)
  contDiff_pos i := (contDiff_const.sub (Lanes.crossLanes.contDiff_pos i).fst).prodMk
    (Lanes.crossLanes.contDiff_pos i).snd
  pos_mem i t := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := Lanes.crossLanes.pos_mem i t
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
  pos_injective i j t h := Lanes.crossLanes.pos_injective i j t
    (Prod.ext (sub_right_injective (congrArg Prod.fst h)) (congrArg Prod.snd h : _))
  const_near := by
    obtain ⟨δ, hδ, h⟩ := Lanes.crossLanes.const_near
    exact ⟨δ, hδ, fun i t => ⟨fun ht => by rw [(h i t).1 ht], fun ht => by rw [(h i t).2 ht]⟩⟩
  fst_zero i := by rw [Lanes.crossLanes.fst_zero]; norm_num
  fst_one i := by rw [Lanes.crossLanes.fst_one]; norm_num

/-- The ends of two lanes that cross. -/
theorem snd_crossLanes :
    StrictMono (fun i => (Lanes.crossLanes.pos i 0).2) ∧
      StrictMono fun i => (Lanes.crossLanes.pos (Equiv.swap 0 1 i) 1).2 := by
  constructor <;> intro i j h <;> fin_cases i <;> fin_cases j <;>
    simp [Lanes.crossLanes, braidLine_of_le _ (show (0 : ℝ) ≤ 1 / 9 by norm_num),
      braidLine_of_ge _ (show (8 / 9 : ℝ) ≤ 1 by norm_num)] at h ⊢ <;> norm_num

variable {letter : ι → Bool} {rank : ι → ℝ}

/-- Two lanes that cross, the first in front, realise the braiding. -/
theorem realises_braiding_gen {p q : ι} (h : rank q < rank p) :
    Realises v letter rank [p, q] [q, p]
      (β_ (⟨.gen (letter p)⟩ : VectorCat R n v) (⟨.gen (letter q)⟩ : VectorCat R n v)).hom := by
  refine ⟨2, Lanes.crossLanes, ![p, q], Equiv.swap 0 1, by simp, by simp, snd_crossLanes.1,
    snd_crossLanes.2, Lanes.layered_crossLanes h, ?_⟩
  let P : ι → Boundary (VectorCat R n v) := fun i => Boundary.point (1 / 2, 1 / 2)
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩ (colour v) (!letter i)
  have hP : ∀ i, (P i).pts = {((1 / 2, 1 / 2), (1, 0), colour v, !letter i)} := fun i => rfl
  have hPc : ∀ i, (P i).IsCentred := fun i => Boundary.isCentred_of_pts_eq_singleton (hP i)
  have hPo : ∀ i, (P i).evalObj = ⟨.gen (letter i)⟩ := fun i => by
    rw [Boundary.evalObj_of_pts_eq_singleton' (hP i), ptObj_letter]
  have hends : ∀ (t : ℝ) (x y : ι) (i₀ i₁ : Fin 2),
      Lanes.crossLanes.pos i₀ t = (1 / 2, 1 / 4) → Lanes.crossLanes.pos i₁ t = (1 / 2, 3 / 4) →
      ![p, q] i₀ = x → ![p, q] i₁ = y → (∀ i, i = i₀ ∨ i = i₁) →
      ((P x).tensor (P y)).pts =
        ((strandTracks v Lanes.crossLanes (letter ∘ ![p, q])).boundary t).pts := by
    intro t x y i₀ i₁ h₀ h₁ e₀ e₁ hall
    ext z
    simp only [Boundary.tensor, hP, image_singleton, mem_union, mem_singleton_iff,
      MovingPoints.boundary, Lanes.tracks, mem_range, Function.comp_apply]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨i₀, by simp [h₀, e₀, Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect]
                      norm_num⟩
      · exact ⟨i₁, by simp [h₁, e₁, Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect]
                      norm_num⟩
    · rintro ⟨i, rfl⟩
      rcases hall i with rfl | rfl
      · left; simp [h₀, e₀, Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect]
        norm_num
      · right; simp [h₁, e₁, Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect]
        norm_num
  have h0 := hends 0 p q 0 1
    (by simp [Lanes.crossLanes, braidLine_of_le _ (show (0 : ℝ) ≤ 1 / 9 by norm_num)]; norm_num)
    (by simp [Lanes.crossLanes, braidLine_of_le _ (show (0 : ℝ) ≤ 1 / 9 by norm_num)]; norm_num)
    rfl rfl (fun i => by fin_cases i <;> simp)
  have h1 := hends 1 q p 1 0
    (by simp [Lanes.crossLanes, braidLine_of_ge _ (show (8 / 9 : ℝ) ≤ 1 by norm_num)]; norm_num)
    (by simp [Lanes.crossLanes, braidLine_of_ge _ (show (8 / 9 : ℝ) ≤ 1 by norm_num)]; norm_num)
    rfl rfl (fun i => by fin_cases i <;> simp)
  obtain ⟨E, hE⟩ := (strandTracks v Lanes.crossLanes (letter ∘ ![p, q])).exists_diagram _ _ h0 h1
  refine (sameEntries_lanesVal _ _ ((hPc p).tensor (hPc q)) ((hPc q).tensor (hPc p)) h0 h1
    hE).symm.trans ?_
  rw [Lanes.presentedVal_crossLanes (VectorCat.isRibbon_twist v) (hP p) (hP q) _ _ E
    (hE.trans (congrArg MovingPoints.figure (by
      unfold strandTracks
      congr 1 <;> funext i <;> fin_cases i <;> rfl)))]
  refine (SameEntries.comp_left (Preserves.inv (Preserves.evalObjTensor _ _)) _).trans
    ((SameEntries.comp_right _ (Preserves.evalObjTensor _ _)).trans ?_)
  rw [hPo, hPo]
  exact SameEntries.refl _

/-- Two lanes that cross, the first in the back, realise the inverse braiding. -/
theorem realises_braidingInv_gen {p q : ι} (h : rank p < rank q) :
    Realises v letter rank [p, q] [q, p]
      (β_ (⟨.gen (letter q)⟩ : VectorCat R n v) (⟨.gen (letter p)⟩ : VectorCat R n v)).inv := by
  set g := lanesVal (R := R) (n := n) v backLanes (letter ∘ ![p, q])
  have hg : Realises v letter rank [p, q] [q, p] g := by
    refine ⟨2, backLanes, ![p, q], Equiv.swap 0 1, by simp, by simp, snd_crossLanes.1,
      snd_crossLanes.2, ?_, SameEntries.refl _⟩
    intro t i j hy hr
    have := Lanes.layered_crossLanes (rank := fun i => -(rank ∘ ![p, q]) i) (by simpa using h) t j
      i hy.symm (neg_lt_neg hr)
    show 1 - _ < 1 - _
    linarith
  have hwA : ((strandTracks (R := R) (n := n) v backLanes (letter ∘ ![p, q])).boundary 0).evalObj =
      (⟨.gen (letter p)⟩ : VectorCat R n v) ⊗ ⟨.gen (letter q)⟩ := by
    rw [Boundary.evalObj, map_ptObj_strandTracks backLanes _ (Equiv.refl _)
      (show StrictMono fun i => (backLanes.pos i 0).2 from snd_crossLanes.1)]
    rfl
  have hwB : ((strandTracks (R := R) (n := n) v backLanes (letter ∘ ![p, q])).boundary 1).evalObj =
      (⟨.gen (letter q)⟩ : VectorCat R n v) ⊗ ⟨.gen (letter p)⟩ := by
    rw [Boundary.evalObj, map_ptObj_strandTracks backLanes _ (Equiv.swap 0 1)
      (show StrictMono fun i => (backLanes.pos (Equiv.swap 0 1 i) 1).2 from snd_crossLanes.2)]
    rfl
  set g' := eqToHom hwA.symm ≫ g ≫ eqToHom hwB
  have hg' : Realises v letter rank [p, q] [q, p] g' := hg.congr
    ((SameEntries.comp_left (Preserves.eqToHom _) _).trans
      (SameEntries.comp_right _ (Preserves.eqToHom _))).symm
  have hne : rank p ≠ rank q := h.ne
  have e := ((hg'.comp (realises_braiding_gen (v := v) (letter := letter) h)).sameEntries
    (Realises.id letter rank [p, q] rfl) (by simp [hne])).eq
  exact hg'.congr (by rw [Iso.comp_hom_eq_id _ |>.1 e]; exact SameEntries.refl _)

/-- A word with its labels: their letters are the letters of the word. -/
theorem strandCount_eq_length {w : Word Bool} {l : List ι} (h : l.map letter = w.leaves) :
    strandCount w = l.length := by
  rw [← List.length_map (as := l) (f := letter), h]
  clear h
  induction w with
  | unit => rfl
  | gen => rfl
  | tensor a b iha ihb => simp [strandCount, Word.leaves, iha, ihb]

/-- The crossing of a label behind a word. -/
theorem realises_braidingInv_word_gen {p : ι} : ∀ (w : Word Bool) (m : List ι),
    m.map letter = w.leaves → (∀ q ∈ m, rank p < rank q) →
      Realises v letter rank (p :: m) (m ++ [p])
        (β_ (⟨w⟩ : VectorCat R n v) (⟨.gen (letter p)⟩ : VectorCat R n v)).inv
  | .unit, m, hm, _ => by
    obtain rfl : m = [] := List.map_eq_nil_iff.1 hm
    refine (Realises.id (v := v) letter rank [p] (X := ⟨.gen (letter p)⟩) rfl).congr ?_
    refine SameEntries.of_preserves (Preserves.id _) ?_ rfl
    show Preserves (β_ (𝟙_ (VectorCat R n v)) _).inv
    rw [braiding_inv_tensorUnit_left]
    exact Preserves.comp (Preserves.rightUnitor _) (Preserves.inv (Preserves.leftUnitor _))
  | .gen x, m, hm, hr => by
    obtain ⟨q, rfl⟩ : ∃ q, m = [q] :=
      List.length_eq_one_iff.1 (by simpa [Word.leaves] using congrArg List.length hm)
    obtain rfl : letter q = x := by simpa [Word.leaves] using hm
    exact realises_braidingInv_gen (hr q (by simp))
  | .tensor w₁ w₂, m, hm, hr => by
    obtain ⟨m₁, m₂, rfl, h1, h2⟩ : ∃ m₁ m₂, m = m₁ ++ m₂ ∧ m₁.map letter = w₁.leaves ∧
        m₂.map letter = w₂.leaves := List.map_eq_append_iff.1 hm
    have i1 := (realises_braidingInv_word_gen w₁ m₁ h1 fun q hq => hr q (by simp [hq])).tensorHom
      (Realises.id letter rank m₂ (X := (⟨w₂⟩ : VectorCat R n v)) (strandCount_eq_length h2))
    have i2 := (Realises.id letter rank m₁ (X := (⟨w₁⟩ : VectorCat R n v))
      (strandCount_eq_length h1)).tensorHom
      (realises_braidingInv_word_gen w₂ m₂ h2 fun q hq => hr q (by simp [hq]))
    rw [tensorHom_id] at i1
    rw [id_tensorHom] at i2
    simp only [List.cons_append, List.append_assoc, List.nil_append] at i1 i2
    show Realises v letter rank (p :: (m₁ ++ m₂)) _
      (β_ ((⟨w₁⟩ : VectorCat R n v) ⊗ (⟨w₂⟩ : VectorCat R n v)) _).inv
    rw [BraidedCategory.braiding_tensor_left_inv, List.append_assoc]
    have j1 := i1.congr ((SameEntries.comp_left (Preserves.inv
        (Preserves.associator (⟨.gen (letter p)⟩ : VectorCat R n v) ⟨w₁⟩ ⟨w₂⟩)) _).trans
      (SameEntries.comp_right _
        (Preserves.associator (⟨w₁⟩ : VectorCat R n v) ⟨.gen (letter p)⟩ ⟨w₂⟩))).symm
    have j2 := i2.congr (SameEntries.comp_right _ (Preserves.inv
      (Preserves.associator (⟨w₁⟩ : VectorCat R n v) ⟨w₂⟩ ⟨.gen (letter p)⟩))).symm
    exact (j1.comp j2).congr (by simp only [Category.assoc]; exact SameEntries.refl _)

/-- **The crossing of a word behind a word** realises the inverse braiding. -/
theorem realises_braidingInv : ∀ (u : Word Bool) (l : List ι) (w : Word Bool) (m : List ι),
    l.map letter = u.leaves → m.map letter = w.leaves → (∀ p ∈ l, ∀ q ∈ m, rank p < rank q) →
      Realises v letter rank (l ++ m) (m ++ l)
        (β_ (⟨w⟩ : VectorCat R n v) (⟨u⟩ : VectorCat R n v)).inv
  | .unit, l, w, m, hl, hm, _ => by
    obtain rfl : l = [] := List.map_eq_nil_iff.1 hl
    rw [List.append_nil]
    refine (Realises.id (v := v) letter rank m (X := ⟨w⟩) (strandCount_eq_length hm)).congr ?_
    refine SameEntries.of_preserves (Preserves.id _) ?_ ?_
    · show Preserves (β_ _ (𝟙_ (VectorCat R n v))).inv
      rw [braiding_inv_tensorUnit_right]
      exact Preserves.comp (Preserves.leftUnitor _) (Preserves.inv (Preserves.rightUnitor _))
    · exact (Nat.zero_add _).symm
  | .gen x, l, w, m, hl, hm, hr => by
    obtain ⟨p, rfl⟩ : ∃ p, l = [p] :=
      List.length_eq_one_iff.1 (by simpa [Word.leaves] using congrArg List.length hl)
    obtain rfl : letter p = x := by simpa [Word.leaves] using hl
    exact realises_braidingInv_word_gen w m hm (hr p (by simp))
  | .tensor u₁ u₂, l, w, m, hl, hm, hr => by
    obtain ⟨l₁, l₂, rfl, h1, h2⟩ : ∃ l₁ l₂, l = l₁ ++ l₂ ∧ l₁.map letter = u₁.leaves ∧
        l₂.map letter = u₂.leaves := List.map_eq_append_iff.1 hl
    have i1 := (Realises.id letter rank l₁ (X := (⟨u₁⟩ : VectorCat R n v))
      (strandCount_eq_length h1)).tensorHom
      (realises_braidingInv u₂ l₂ w m h2 hm fun p hp => hr p (by simp [hp]))
    have i2 := (realises_braidingInv u₁ l₁ w m h1 hm fun p hp => hr p (by simp [hp])).tensorHom
      (Realises.id letter rank l₂ (X := (⟨u₂⟩ : VectorCat R n v)) (strandCount_eq_length h2))
    rw [id_tensorHom] at i1
    rw [tensorHom_id] at i2
    simp only [List.append_assoc] at i1 i2 ⊢
    show Realises v letter rank _ _
      (β_ _ ((⟨u₁⟩ : VectorCat R n v) ⊗ (⟨u₂⟩ : VectorCat R n v))).inv
    rw [BraidedCategory.braiding_tensor_right_inv]
    have j1 := i1.congr ((SameEntries.comp_left
        (Preserves.associator (⟨u₁⟩ : VectorCat R n v) ⟨u₂⟩ ⟨w⟩) _).trans
      (SameEntries.comp_right _ (Preserves.inv
        (Preserves.associator (⟨u₁⟩ : VectorCat R n v) ⟨w⟩ ⟨u₂⟩)))).symm
    have j2 := i2.congr (SameEntries.comp_right _
      (Preserves.associator (⟨w⟩ : VectorCat R n v) ⟨u₁⟩ ⟨u₂⟩)).symm
    exact (j1.comp j2).congr (by simp only [Category.assoc]; exact SameEntries.refl _)

/-- **The exchange of the middle two of four words**, the first of them behind. -/
theorem realises_tensorδ {x₁ x₂ y₁ y₂ : Word Bool} {a₁ a₂ b₁ b₂ : List ι}
    (ha₁ : a₁.map letter = x₁.leaves) (ha₂ : a₂.map letter = x₂.leaves)
    (hb₁ : b₁.map letter = y₁.leaves) (hb₂ : b₂.map letter = y₂.leaves)
    (hr : ∀ p ∈ b₁, ∀ q ∈ a₂, rank p < rank q) :
    Realises v letter rank ((a₁ ++ b₁) ++ (a₂ ++ b₂)) ((a₁ ++ a₂) ++ (b₁ ++ b₂))
      (tensorδ (⟨x₁⟩ : VectorCat R n v) ⟨x₂⟩ ⟨y₁⟩ ⟨y₂⟩) := by
  have i := (Realises.id letter rank a₁ (X := (⟨x₁⟩ : VectorCat R n v))
    (strandCount_eq_length ha₁)).tensorHom
    ((realises_braidingInv y₁ b₁ x₂ a₂ hb₁ ha₂ hr).tensorHom
      (Realises.id letter rank b₂ (X := (⟨y₂⟩ : VectorCat R n v)) (strandCount_eq_length hb₂)))
  rw [id_tensorHom, tensorHom_id] at i
  simp only [List.append_assoc] at i ⊢
  refine i.congr (SameEntries.symm ?_)
  unfold tensorδ
  exact (SameEntries.comp_left (Preserves.associator _ _ _) _).trans
    ((SameEntries.comp_left
      ((Preserves.inv (Preserves.associator _ _ _)).whiskerLeft _) _).trans
    (SameEntries.comp_right _ (((Preserves.associator _ _ _).whiskerLeft _).comp
      (Preserves.inv (Preserves.associator _ _ _)))))

end Skein.SLnCounit

end
