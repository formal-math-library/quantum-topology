import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Place
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Rows
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Placement

/-!
# The dual handlebody in the picture

Each tetrahedron's part of the dual handlebody goes by the model of its block and then into its
place; the two parts at a triangle agree in the disc where their routes end.

## Main definitions

* `Canon.ChainMail.tetPicture`, `Canon.ChainMail.pictureMap`.

## Main results

* `Canon.ChainMail.tetPicture_agree`, `Canon.ChainMail.continuous_pictureMap`,
  `Canon.ChainMail.pictureMap_injective`.
-/

open Set

noncomputable section

namespace Canon.ChainMail

attribute [local instance high] instBEqOfDecidableEq

variable {V : Type} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V)

/-- The picture of the part of a tetrahedron. -/
def tetPicture (t : T.Simplex 3) (x : Space T) : EuclideanSpace ℝ (Fin 3) :=
  placeBlock (blockRow T) (capRow T) (tetPlace T) (holeSide T) t
    (blockMap (isPositive T t) (tetWeights T t x))

open Classical in
/-- The picture of the dual handlebody. -/
def pictureMap (x : lowSet T (2 / 3)) : EuclideanSpace ℝ (Fin 3) :=
  if h : ∃ t, x.1 ∈ tetPart T t then tetPicture T h.choose x.1 else 0

variable {T}

omit [DecidableEq V] [Fintype V] in
/-- A face goes into the end disc of its leg. -/
theorem blockMap_eq_of_zero (b : Bool) (k : Fin 4) {w : Fin 4 → ℝ} (hw : w ∈ lowWeights (2 / 3))
    (h0 : w (blockFace b k) = 0) :
    let d := faceDisc (faceSide b (blockFace b k)) (w ∘ (blockFace b k).succAbove)
    blockMap b w = axisPoint k 2 d.1 d.2 ∧ |d.1| ≤ 1 / 8 ∧ |d.2| ≤ 1 / 8 := by
  have hsum := hw.1.2
  rw [Fin.sum_univ_succAbove _ (blockFace b k), h0, zero_add, Fin.sum_univ_three] at hsum
  obtain ⟨hu, hv⟩ := abs_faceDisc_le (faceSide b (blockFace b k))
    (w ∘ (blockFace b k).succAbove)
  set v := w ∘ (blockFace b k).succAbove with hv'
  have hg : faceGauge 0 (v 0 - v 1, 2 / 3 * (2 * v 2 - v 0 - v 1)) ≤ 1 := by
    have h : ∀ m, 0 ≤ v m := fun m => hw.1.1 _
    have hs : v 0 + v 1 + v 2 = 1 := hsum
    rw [faceGauge]
    refine max_le ?_ ?_ <;> norm_num [apexSign]
    · linarith [h 2]
    · rcases abs_choice (v 0 - v 1) with e | e <;> rw [e] <;> linarith [h 0, h 1]
  exact ⟨blockMap_face b k hw.1 h0 (blockHeight_le_of_mem_lowWeights hw), by linarith, by linarith⟩

omit [DecidableEq V] [Fintype V] in
/-- The model of a block keeps near its centre and inside its legs. -/
theorem isModelPoint_blockMap (b : Bool) {w : Fin 4 → ℝ} (hw : w ∈ lowWeights (2 / 3)) :
    IsModelPoint (blockMap b w) := by
  have hc := blockHeight_le_of_mem_lowWeights hw
  refine ⟨(blockMap_bounded b hw.1 hc).1, fun k hk => ?_⟩
  obtain ⟨⟨h2, -⟩, hu, hv⟩ :=
    blockMap_leg b k hw.1 hc (axisPoint_axisCoord k _).symm hk.1 hk.2.1
  exact ⟨h2, hu, hv⟩

omit [DecidableEq V] [Fintype V] in
/-- Only a face reaches the end of a leg. -/
theorem eq_zero_of_axisCoord_eq_two (b : Bool) (k : Fin 4) {w : Fin 4 → ℝ}
    (hw : w ∈ lowWeights (2 / 3)) (hk : blockMap b w ∈ legRegion k)
    (h2 : (axisCoord k (blockMap b w)).1 = 2) : w (blockFace b k) = 0 :=
  (blockMap_leg b k hw.1 (blockHeight_le_of_mem_lowWeights hw) (axisPoint_axisCoord k _).symm
    hk.1 hk.2.1).1.2.1 h2

omit [DecidableEq V] [Fintype V] in
theorem surjective_blockFace (b : Bool) : Function.Surjective (blockFace b) := by
  cases b <;> decide

omit [DecidableEq V] [Fintype V] in
theorem blockFace_injective (b : Bool) : Function.Injective (blockFace b) :=
  Finite.injective_iff_surjective.2 (surjective_blockFace b)

omit [DecidableEq V] [Fintype V] in
theorem faceDisc_not (b : Bool) (w : Fin 3 → ℝ) :
    faceDisc (!b) w = (-(faceDisc b w).1, (faceDisc b w).2) := by
  cases b <;> simp [faceDisc]

omit [DecidableEq V] [Fintype V] in
theorem axisPoint_mem_legRegion (k : Fin 4) {u v : ℝ} (hu : |u| ≤ 1 / 8) (hv : |v| ≤ 1 / 8) :
    axisPoint k 2 u v ∈ legRegion k := by
  simp only [legRegion, mem_ofPred_eq, axisCoord_axisPoint]
  exact ⟨by norm_num, hu, hv⟩

variable [Nontrivial V]

/-- Two tetrahedra put a common low point in one place. -/
theorem tetPicture_agree {t t' : T.Simplex 3} {x : Space T} (hx : x ∈ lowSet T (2 / 3))
    (ht : x ∈ tetPart T t) (ht' : x ∈ tetPart T t') :
    tetPicture T t x = tetPicture T t' x := by
  rcases eq_or_ne t t' with rfl | hne
  · rfl
  obtain ⟨i, j, hf, xi, xj, hε⟩ := exists_common_face hne (by norm_num) hx ht ht'
  obtain ⟨k, rfl⟩ := surjective_blockFace (isPositive T t) i
  obtain ⟨k', rfl⟩ := surjective_blockFace (isPositive T t') j
  have hz : ∀ (t : T.Simplex 3) (k : Fin 4), x ∈ tetPart T t →
      x.1 (t (blockFace (isPositive T t) k)) = 0 →
      ∃ u v, |u| ≤ 1 / 8 ∧ |v| ≤ 1 / 8 ∧ (u, v) = faceDisc (holeSide T t k).2
          (fun m => x.1 ((holeSide T t k).1 m)) ∧
        tetPicture T t x = routePoint (blockRow T) (capRow T) (holeSide T t k) 2 u v := by
    intro t k ht hk
    obtain ⟨he, hu, hv⟩ := blockMap_eq_of_zero _ k (tetWeights_mem ht hx) hk
    refine ⟨_, _, hu, hv, ?_, ?_⟩
    · rw [holeSide_eq]
      rfl
    · rw [tetPicture, he, placeBlock_of_mem _ (axisPoint_mem_legRegion k hu hv),
        axisCoord_axisPoint]
  obtain ⟨u, v, hu, hv, e, P⟩ := hz t k ht xi
  obtain ⟨u', v', hu', hv', e', P'⟩ := hz t' k' ht' xj
  have hs : (holeSide T t' k').1 = (holeSide T t k).1 := hf.symm
  have hb : (holeSide T t' k').2 = !(holeSide T t k).2 := by
    show decide (T.inducedSign (t', _) = 1) = !decide (T.inducedSign (t, _) = 1)
    rw [hε]
    rcases Int.units_eq_one_or (T.inducedSign (t, blockFace (isPositive T t) k)) with h | h <;>
      simp [h]
  rw [hs, hb, faceDisc_not, ← e] at e'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
  have hside : holeSide T t' k' = ((holeSide T t k).1, !(holeSide T t k).2) := Prod.ext hs hb
  rw [P, P', hside]
  generalize holeSide T t k = p
  obtain ⟨s, _ | _⟩ := p <;> obtain ⟨c₀, c₁⟩ := idxOf_capRow (T := T) s
  · have := routePoint_two (blockRow_perm_capRow T) c₀ c₁ (u := -u)
      (by rwa [abs_neg]) hv
    rwa [neg_neg] at this
  · exact (routePoint_two (blockRow_perm_capRow T) c₀ c₁ hu hv).symm

/-- The picture of a point is that of any tetrahedron round it. -/
theorem pictureMap_eq {t : T.Simplex 3} {x : lowSet T (2 / 3)} (ht : x.1 ∈ tetPart T t) :
    pictureMap T x = tetPicture T t x.1 := by
  rw [pictureMap, dif_pos ⟨t, ht⟩]
  exact tetPicture_agree x.2 (Exists.choose_spec (⟨t, ht⟩ : ∃ t, x.1 ∈ tetPart T t)) ht

theorem continuous_pictureMap : Continuous (pictureMap T) := by
  refine (locallyFinite_of_finite fun t : T.Simplex 3 =>
    (Subtype.val : lowSet T (2 / 3) → Space T) ⁻¹' tetPart T t).continuous ?_
    (fun t => (isClosed_tetPart t).preimage continuous_subtype_val) fun t => ?_
  · exact eq_univ_of_forall fun x => mem_iUnion.2 (exists_mem_tetPart x.1 (by norm_num) x.2)
  · refine ContinuousOn.congr ?_ fun x hx => pictureMap_eq hx
    refine (continuousOn_placeBlock (idxOf_holeSide (T := T)) (blockRow_perm_capRow T) t).comp
      (((continuousOn_blockMap _).comp
        ((continuous_tetWeights t).comp continuous_subtype_val).continuousOn fun x hx =>
          (tetWeights_mem hx x.2).1)) fun x hx => isModelPoint_blockMap _ (tetWeights_mem hx x.2)

/-- Distinct points have distinct pictures. -/
theorem pictureMap_injective : Function.Injective (pictureMap T) := by
  intro x y h
  obtain ⟨t, ht⟩ := exists_mem_tetPart x.1 (by norm_num) x.2
  obtain ⟨t', ht'⟩ := exists_mem_tetPart y.1 (by norm_num) y.2
  rw [pictureMap_eq ht, pictureMap_eq ht'] at h
  have hw := tetWeights_mem ht x.2
  have hw' := tetWeights_mem ht' y.2
  have ext' : ∀ u, (∀ i, x.1.1 (t' i) = y.1.1 (t' i)) → x.1 ∈ tetPart T t' →
      x.1.1 u = y.1.1 u := fun u hi hx' => by
    by_cases hu : u ∈ t'.vertices
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      exact hi i
    · rw [hx' u hu, ht' u hu]
  rcases placeBlock_inj (idxOf_holeSide (T := T)) (blockRow_perm_capRow T) capRow_nodup
      tetPlace_injective holeSide_mem (isModelPoint_blockMap _ hw)
      (isModelPoint_blockMap _ hw') h with
    ⟨rfl, e⟩ | ⟨k, k', hk, hk', hpair, hne, h2, h2', eu, ev⟩
  · exact Subtype.ext (Subtype.ext (funext fun u =>
      ext' u (congrFun (blockMap_injOn _ hw.1 hw'.1 e)) ht))
  have zx := eq_zero_of_axisCoord_eq_two _ k hw hk h2
  have zy := eq_zero_of_axisCoord_eq_two _ k' hw' hk' h2'
  have hs : (holeSide T t' k').1 = (holeSide T t k).1 := by
    revert hpair
    generalize holeSide T t k = p
    generalize holeSide T t' k' = p'
    obtain ⟨s, b⟩ := p
    obtain ⟨s', b'⟩ := p'
    intro hpair
    obtain ⟨c₀, c₁⟩ := idxOf_capRow (T := T) s
    obtain ⟨c₀', c₁'⟩ := idxOf_capRow (T := T) s'
    have mem : ∀ y, y ∈ capRow T := fun y => List.mem_flatMap.2
      ⟨y.1, by simp, by obtain ⟨y₁, _ | _⟩ := y <;> simp [triangleSides]⟩
    have : (capRow T).idxOf (s', true) = (capRow T).idxOf (s, true) := by
      cases b <;> cases b' <;> omega
    exact (Prod.mk.inj ((List.idxOf_inj (mem (s', true))).1 this)).1
  have hb : (holeSide T t' k').2 = !(holeSide T t k).2 :=
    Bool.eq_not.2 fun e => hne (Prod.ext hs.symm e.symm)
  -- the point of the first tetrahedron seen in the second
  have hx' : x.1 ∈ tetPart T t' := by
    intro u hu
    by_cases hut : u ∈ t.vertices
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hut
      rcases Fin.eq_self_or_eq_succAbove (blockFace (isPositive T t) k) i with rfl | ⟨m, rfl⟩
      · exact zx
      · refine absurd ?_ hu
        have : t ((blockFace (isPositive T t) k).succAbove m) =
            t' ((blockFace (isPositive T t') k').succAbove m) :=
          congrArg (fun s : T.Simplex 2 => s.1 m) hs.symm
        rw [this]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · exact ht u hut
  obtain ⟨e₁, -, -⟩ := blockMap_eq_of_zero _ k hw zx
  obtain ⟨e₂, -, -⟩ := blockMap_eq_of_zero _ k' hw' zy
  have hwx := tetWeights_mem hx' x.2
  have zx' : tetWeights T t' x.1 (blockFace (isPositive T t') k') = 0 := by
    refine ht _ fun hv => ?_
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hv
    rcases Fin.eq_self_or_eq_succAbove (blockFace (isPositive T t) k) i with rfl | ⟨m, rfl⟩
    · have : t = t' := OrderedSimplicialComplex.Simplex.eq_of_vertices_eq <| by
        refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by simp
          [OrderedSimplicialComplex.Simplex.card_vertices])
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
        rcases Fin.eq_self_or_eq_succAbove (blockFace (isPositive T t) k) i with rfl | ⟨m, rfl⟩
        · rw [hi]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · rw [show t ((blockFace (isPositive T t) k).succAbove m) =
            t' ((blockFace (isPositive T t') k').succAbove m) from
            congrArg (fun s : T.Simplex 2 => s.1 m) hs.symm]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      subst this
      exact hne (Prod.ext hs.symm (by
        rw [holeSide_eq, holeSide_eq, blockFace_injective _ (t.injective hi)]))
    · have : t' (blockFace (isPositive T t') k') =
          t' ((blockFace (isPositive T t') k').succAbove m) :=
        hi.symm.trans (congrArg (fun s : T.Simplex 2 => s.1 m) hs.symm)
      exact Fin.succAbove_ne _ m (t'.injective this).symm
  obtain ⟨e₃, -, -⟩ := blockMap_eq_of_zero _ k' hwx zx'
  refine Subtype.ext (Subtype.ext (funext fun u => ext' u
    (congrFun (blockMap_injOn (isPositive T t') hwx.1 hw'.1 ?_)) hx'))
  have fd : faceDisc (faceSide (isPositive T t') (blockFace (isPositive T t') k'))
      (tetWeights T t' x.1 ∘ (blockFace (isPositive T t') k').succAbove) =
      faceDisc (faceSide (isPositive T t') (blockFace (isPositive T t') k'))
        (tetWeights T t' y.1 ∘ (blockFace (isPositive T t') k').succAbove) := by
    have hbb : faceSide (isPositive T t') (blockFace (isPositive T t') k') =
        !faceSide (isPositive T t) (blockFace (isPositive T t) k) := by
      simpa [holeSide_eq] using hb
    have hxx : tetWeights T t' x.1 ∘ (blockFace (isPositive T t') k').succAbove =
        tetWeights T t x.1 ∘ (blockFace (isPositive T t) k).succAbove :=
      funext fun m => congrArg x.1.1 (congrArg (fun s : T.Simplex 2 => s.1 m) hs)
    rw [hxx, hbb, faceDisc_not]
    rw [e₁, axisCoord_axisPoint, e₂, axisCoord_axisPoint, hbb] at eu ev
    simp only at eu ev
    exact Prod.ext eu.symm ev.symm
  show blockMap _ (tetWeights T t' x.1) = blockMap _ (tetWeights T t' y.1)
  rw [e₃, e₂, fd]

end Canon.ChainMail

end
