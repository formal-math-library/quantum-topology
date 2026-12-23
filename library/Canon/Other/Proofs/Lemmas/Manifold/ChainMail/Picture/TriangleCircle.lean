import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Strand

/-!
# The picture of the ring of a triangle

The end disc of the positive side of a triangle takes the ring of the triangle to the circle of
radius `3/40`, so the picture of that ring is the meridian of the pair.

## Main results

* `Canon.ChainMail.image_faceDisc_ring`: the ring goes onto the circle;
* `Canon.ChainMail.pictureMap_image_triangleRing`: the picture of the ring is the meridian.
-/

open Set Real

noncomputable section

namespace Canon.ChainMail

attribute [local instance high] instBEqOfDecidableEq

/-- The gauge in a face is one less three times the least coordinate. -/
theorem faceGauge_face_eq {w : Fin 3 → ℝ} (hs : w 0 + w 1 + w 2 = 1) {c : ℝ} (hle : ∀ i, c ≤ w i)
    (he : ∃ i, w i = c) :
    faceGauge 0 (w 0 - w 1, 2 / 3 * (2 * w 2 - w 0 - w 1)) = 1 - 3 * c := by
  obtain ⟨i, hi⟩ := he
  have h0 := hle 0
  have h1 := hle 1
  have h2 := hle 2
  simp only [faceGauge, apexSign]
  norm_num
  refine le_antisymm (max_le (by linarith) ?_) ?_
  · rcases abs_choice (w 0 - w 1) with e | e <;> rw [e] <;> linarith
  · rw [le_max_iff]
    have := le_abs_self (w 0 - w 1)
    have := neg_le_abs (w 0 - w 1)
    fin_cases i <;> simp at hi
    · exact .inr (by linarith)
    · exact .inr (by linarith)
    · exact .inl (by linarith)

/-- The points of a face whose least coordinate is `2/15` go onto the circle of radius `3/40`. -/
theorem image_faceDisc_ring :
    faceDisc true '' {w | w 0 + w 1 + w 2 = 1 ∧ (∀ i, 2 / 15 ≤ w i) ∧ ∃ i, w i = 2 / 15} =
      range fun θ => (3 / 40 * cos θ, 3 / 40 * sin θ) := by
  have hd : discShare 0 = 1 := by
    rw [discShare, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by norm_num)), sub_zero]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, ⟨hs, hle, he⟩, rfl⟩
    set q : ℝ × ℝ := (w 0 - w 1, 2 / 3 * (2 * w 2 - w 0 - w 1)) with hq
    have hg : faceGauge 0 q = 3 / 5 := by
      rw [hq, faceGauge_face_eq hs hle he]
      norm_num
    have hq0 : q ≠ 0 := fun h => by norm_num [h, faceGauge] at hg
    have hl := planeLength_cellDirection (σ := 0) (.inl rfl) 0 hq0
    set d := cellDirection 0 0 q with hd'
    have hz : ‖Complex.mk d.1 d.2‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      exact hl
    refine ⟨Complex.arg (Complex.mk d.1 d.2), ?_⟩
    have hc := Complex.norm_mul_cos_arg (Complex.mk d.1 d.2)
    have hsin := Complex.norm_mul_sin_arg (Complex.mk d.1 d.2)
    rw [hz, one_mul] at hc hsin
    simp only [faceDisc, ← hq, hg, ← hd', if_true, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hc,
      hsin]
    norm_num
  · rintro _ ⟨θ, rfl⟩
    -- the point of the shifted circle on the ray, and the point of its gauge
    have hk : sin θ ^ 2 ≤ 1 := by nlinarith [sin_le_one θ, neg_one_le_sin θ]
    have hD : 0 ≤ 9 / 16 * sin θ ^ 2 + 7 / 16 := by positivity
    set r := √(9 / 16 * sin θ ^ 2 + 7 / 16) with hr
    have hr2 : r ^ 2 = 9 / 16 * sin θ ^ 2 + 7 / 16 := sq_sqrt hD
    set l := -(3 / 4) * sin θ + r with hl
    have hl0 : 0 < l := by
      have : |3 / 4 * sin θ| < r := by
        rw [← sqrt_sq_eq_abs, hr]
        exact sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
      linarith [le_abs_self (3 / 4 * sin θ)]
    set p : ℝ × ℝ := (l * cos θ, l * sin θ + 3 / 4) with hp
    have hp1 : planeLength p = 1 := by
      rw [planeLength, hp, show (l * cos θ) ^ 2 + (l * sin θ + 3 / 4) ^ 2 = 1 by
        rw [hl]; linear_combination l ^ 2 * cos_sq_add_sin_sq θ + hr2, sqrt_one]
    have hp0 : p ≠ 0 := fun h => by simp [h, planeLength] at hp1
    have hg0 := faceGauge_pos (σ := 0) (.inl rfl) hp0
    set c := 3 / 5 / faceGauge 0 p
    have hc : 0 < c := div_pos (by norm_num) hg0
    set q := c • p with hq
    have hgq : faceGauge 0 q = 3 / 5 := by
      rw [hq, faceGauge_smul hc.le, div_mul_cancel₀ _ hg0.ne']
    let w : Fin 3 → ℝ := ![1 / 3 + q.1 / 2 - q.2 / 4, 1 / 3 - q.1 / 2 - q.2 / 4, 1 / 3 + q.2 / 2]
    have e : (w 0 - w 1, 2 / 3 * (2 * w 2 - w 0 - w 1)) = q := by
      ext <;> simp [w] <;> ring
    have hs : w 0 + w 1 + w 2 = 1 := by simp [w]; ring
    refine ⟨w, ⟨hs, ?_⟩, ?_⟩
    · obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
      have := faceGauge_face_eq hs (c := w i) (fun j => hi j (Finset.mem_univ j)) ⟨i, rfl⟩
      rw [e, hgq] at this
      refine ⟨fun j => ?_, i, by linarith⟩
      have := hi j (Finset.mem_univ j)
      linarith
    · have harm : cellArm 0 1 q = (c * (l * cos θ), c * (l * sin θ)) := by
        have hT : cellTurn 0 1 q = q := by ext <;> simp [cellTurn]
        simp only [cellArm, sub_self, zero_mul, zero_smul, add_zero, hT]
        rw [hq, planeLength_smul hc.le, hp1]
        ext <;> simp [hp]
        ring
      have hlen : planeLength (c * (l * cos θ), c * (l * sin θ)) = c * l := by
        rw [planeLength, show (c * (l * cos θ)) ^ 2 + (c * (l * sin θ)) ^ 2 = (c * l) ^ 2 by
          linear_combination (c * l) ^ 2 * cos_sq_add_sin_sq θ, sqrt_sq (mul_pos hc hl0).le]
      simp only [faceDisc, e, hgq, cellDirection, hd, harm, hlen, if_true]
      have hcl := (mul_pos hc hl0).ne'
      ext <;> simp <;> field_simp <;> ring

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V} [Nontrivial V]

/-- The picture of the ring of a triangle is the meridian of its pair. -/
theorem pictureMap_image_triangleRing (s : T.Simplex 2) :
    pictureMap T '' {x | x.1 ∈ triangleRing T s} =
      range (pairMeridian (capRow T) ((capRow T).idxOf (s, true))) := by
  have hperm := blockRow_perm_capRow T
  obtain ⟨⟨t, i⟩, hside⟩ := (side_bijective T).2 (s, true)
  obtain ⟨k, rfl⟩ := surjective_blockFace (isPositive T t) i
  have hhole : holeSide T t k = (s, true) := hside
  have hf : t.face (blockFace (isPositive T t) k) = s := congrArg Prod.fst hhole
  have hb : faceSide (isPositive T t) (blockFace (isPositive T t) k) = true := by
    have := congrArg Prod.snd hhole
    rwa [holeSide_eq] at this
  have hsv : ∀ m, t ((blockFace (isPositive T t) k).succAbove m) = s m := fun m =>
    congrArg (fun s : T.Simplex 2 => s.1 m) hf
  have hpt : ∀ (x : lowSet T (2 / 3)), x.1 ∈ tetPart T t →
      x.1.1 (t (blockFace (isPositive T t) k)) = 0 →
      pictureMap T x = legPoint (blockRow T) (capRow T) (s, true)
        (joinHeight (capRow T) + (faceDisc true fun m => x.1.1 (s m)).2 / 4)
        (faceDisc true fun m => x.1.1 (s m)).1 (faceDisc true fun m => x.1.1 (s m)).2 := by
    intro x ht h0
    obtain ⟨e, hu, hv⟩ := blockMap_eq_of_zero _ k (tetWeights_mem ht x.2) h0
    have hw : tetWeights T t x.1 ∘ (blockFace (isPositive T t) k).succAbove =
        fun m => x.1.1 (s m) := funext fun m => congrArg x.1.1 (hsv m)
    rw [hb, hw] at e hu hv
    rw [pictureMap_eq ht, tetPicture, e, placeBlock_of_mem _ (axisPoint_mem_legRegion k hu hv),
      axisCoord_axisPoint, hhole, routePoint, if_pos (idxOf_capRow s).1]
    norm_num
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, ⟨hout, hle, he⟩, rfl⟩
    have ht : x.1 ∈ tetPart T t := fun u hu => hout u fun h => by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 h
      exact hu (hsv m ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have h0 : x.1.1 (t (blockFace (isPositive T t) k)) = 0 := hout _ fun h => by
      obtain ⟨m, -, hm⟩ := Finset.mem_image.1 h
      exact Fin.succAbove_ne _ m (t.injective ((hsv m).trans hm))
    have hs : x.1.1 (s 0) + x.1.1 (s 1) + x.1.1 (s 2) = 1 := by
      have h := sum_coord x.1
      rw [← Finset.sum_subset (Finset.subset_univ s.vertices) fun v _ hv => hout v hv,
        OrderedSimplicialComplex.Simplex.vertices,
        Finset.sum_image fun a _ b _ e => s.injective e, Fin.sum_univ_three] at h
      exact h
    obtain ⟨θ, hθ⟩ := image_faceDisc_ring ▸ mem_image_of_mem (faceDisc true)
      (show (fun m => x.1.1 (s m)) ∈ {w : Fin 3 → ℝ | w 0 + w 1 + w 2 = 1 ∧
        (∀ i, 2 / 15 ≤ w i) ∧ ∃ i, w i = 2 / 15} from ⟨hs, hle, he⟩)
    refine ⟨θ, ?_⟩
    rw [hpt x ht h0, ← hθ]
    exact pairMeridian_eq_legPoint hperm (s, true) θ
  · rintro _ ⟨θ, rfl⟩
    obtain ⟨w, ⟨hs, hle, he⟩, hwθ⟩ := image_faceDisc_ring.symm ▸ mem_range_self (f := fun θ =>
      ((3 / 40 * cos θ, 3 / 40 * sin θ) : ℝ × ℝ)) θ
    set i := blockFace (isPositive T t) k
    have hmem : Fin.insertNth i 0 w ∈ stdSimplex ℝ (Fin 4) := by
      refine ⟨fun l => ?_, ?_⟩
      · rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨m, rfl⟩
        · simp
        · simp only [Fin.insertNth_apply_succAbove]
          linarith [hle m]
      · rw [Fin.sum_univ_succAbove _ i]
        simp [Fin.sum_univ_three, hs]
    obtain ⟨x, ht, hxw⟩ := exists_tetWeights_eq t hmem
    have hx0 : x.1 (t i) = 0 := (congrFun hxw i).trans (by simp)
    have hxs : ∀ m, x.1 (s m) = w m := fun m => by
      rw [← hsv m]
      exact (congrFun hxw _).trans (by simp [i])
    have hring : x ∈ triangleRing T s := by
      refine ⟨fun u hu => ?_, fun m => (hxs m).symm ▸ hle m,
        he.imp fun m hm => (hxs m).trans hm⟩
      by_cases hut : u ∈ t.vertices
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hut
        rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨m, rfl⟩
        · exact hx0
        · exact absurd (hsv m ▸ Finset.mem_image_of_mem _ (Finset.mem_univ m)) hu
      · exact ht u hut
    refine ⟨⟨x, lowSet_mono (by norm_num) (triangleRing_subset_levelSet s hring).1⟩, hring, ?_⟩
    rw [hpt _ ht hx0]
    simp only [hxs, hwθ]
    exact (pairMeridian_eq_legPoint hperm (s, true) θ).symm

end Canon.ChainMail

end
