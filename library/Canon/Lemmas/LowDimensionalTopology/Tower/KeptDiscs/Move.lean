/-
Moving the discs of some numbers onto discs of others along the segments across them.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatBase
import Canon.Lemmas.NormalSurfaces.Crushing.FlatCollar
import Canon.Lemmas.NormalSurfaces.Crushing.LevelPoint
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutCells

/-!
# Moving discs

Let numbers `x` and `y` on the same labelled tetrahedra be given and send some discs of `x` to
discs of `y` of the same types, so that crossings at one place of an edge go to crossings at one
place.  Moving every point along the segment across its disc onto the other disc is then one
continuous map of the placed discs: two discs through a common point cross the same edges of the
common face at the same places, so they split its corners alike and their levels are proportional
there.

## Main definitions and results

* `LowDimensionalTopology.Tower.discSpot`: the crossing of a disc and an edge.
* `LowDimensionalTopology.Tower.exists_discSpot_eq`: discs through a common point cross alike.
* `LowDimensionalTopology.Tower.exists_discMap`: the map.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {N : ℕ} {V : τ → Fin 4 → Fin N} {x y : τ × Fin 10 → ℕ}

/-- The point in which the disc number `j` of a type crosses an edge across it. -/
def discSpot (x : τ × Fin 10 → ℕ) (t : τ) (k : Fin 7) (j : ℕ) (e : CrossingEdge k) :
    Fin 4 → ℝ :=
  edgePoint e.1.1 e.1.2 (((j : ℝ) + 1 - discWeight x t k e.1.1) / edgeGaps x t e.1.1 e.1.2)

/-- Weights summed against a function of the labels. -/
theorem sum_placeMap_mul (t : τ) (w : Fin 4 → ℝ) (g : Fin N → ℝ) :
    ∑ v, placeMap V t w v * g v = ∑ b, w b * g (V t b) := by
  simp only [placeMap, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [Pi.single_apply, mul_ite, ite_mul]

/-- A point of the simplex on which a tetrahedron has all labels with weight is placed in it. -/
theorem exists_pull (hV : ∀ t, Injective (V t)) {t u : τ} {z z' w : stdSimplex ℝ (Fin 4)}
    (he : placeMap V t z = placeMap V u z')
    (hw : ∀ b, (z : Fin 4 → ℝ) b = 0 → (w : Fin 4 → ℝ) b = 0) :
    ∃ w' : stdSimplex ℝ (Fin 4), (∀ b, (w' : Fin 4 → ℝ) b = placeMap V t w (V u b)) ∧
      placeMap V u w' = placeMap V t w := by
  have hlab : ∀ b, (w : Fin 4 → ℝ) b ≠ 0 → ∃ b', V u b' = V t b := fun b hb =>
    (exists_label_of_ne_zero hV he fun h => hb (hw b h)).imp fun _ h => h.1
  have heq : placeMap V u (fun b => placeMap V t w (V u b)) = placeMap V t w := by
    funext v
    by_cases hv : ∃ b, V u b = v
    · obtain ⟨b, rfl⟩ := hv
      rw [placeMap_apply_label hV]
    · push Not at hv
      rw [placeMap_apply_of_notMem _ _ hv]
      by_cases hv' : ∃ b, V t b = v
      · obtain ⟨b, rfl⟩ := hv'
        rw [placeMap_apply_label hV]
        by_contra h
        obtain ⟨b', hb'⟩ := hlab b (Ne.symm h)
        exact hv b' hb'
      · push Not at hv'
        rw [placeMap_apply_of_notMem _ _ hv']
  refine ⟨⟨fun b => placeMap V t w (V u b), fun b => ?_, ?_⟩, fun b => rfl, heq⟩
  · show 0 ≤ placeMap V t w (V u b)
    by_cases hv : ∃ c, V t c = V u b
    · obtain ⟨c, hc⟩ := hv
      rw [← hc, placeMap_apply_label hV]
      exact coord_nonneg w c
    · push Not at hv
      rw [placeMap_apply_of_notMem _ _ hv]
  · have h₁ := sum_placeMap_mul (V := V) u (fun b => placeMap V t w (V u b)) 1
    have h₂ := sum_placeMap_mul (V := V) t w 1
    simp only [Pi.one_apply, mul_one] at h₁ h₂
    rw [← h₁, heq, h₂, coord_sum]

section Spot

variable {t : τ} {k : Fin 7} {j : ℕ} (hx : IsDiscNumbers x)
  (hj : j < x (t, k.castLE (by norm_num)))
include hx hj

/-- A disc crosses an edge across it at an inner point, on its level. -/
theorem discSpot_spec (e : CrossingEdge k) :
    discSpot x t k j e ∈ stdSimplex ℝ (Fin 4) ∧
      (∀ c, c ≠ e.1.1 → c ≠ e.1.2 → discSpot x t k j e c = 0) ∧
      0 < discSpot x t k j e e.1.1 ∧ 0 < discSpot x t k j e e.1.2 ∧
      ∑ c, discSpot x t k j e c * discWeight x t k c = j + 1 := by
  have hd := discWeight_sub_eq_edgeGaps hx (Nat.lt_of_le_of_lt (Nat.zero_le j) hj) e
  have h₁ := (isLevelSplit_discWeight hx t k).nonpos _ e.2.1
  have h₂ := (isLevelSplit_discWeight hx t k).le _ e.2.2
  have hj' : (j : ℝ) + 1 ≤ x (t, k.castLE (by norm_num)) := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hg : (0 : ℝ) < edgeGaps x t e.1.1 e.1.2 := by rw [← hd]; linarith
  have hr0 : 0 < ((j : ℝ) + 1 - discWeight x t k e.1.1) / edgeGaps x t e.1.1 e.1.2 :=
    div_pos (by linarith) hg
  have hr1 : ((j : ℝ) + 1 - discWeight x t k e.1.1) / edgeGaps x t e.1.1 e.1.2 < 1 :=
    (div_lt_one hg).2 (by rw [← hd]; linarith)
  have hne : e.1.1 ≠ e.1.2 := fun h => e.2.2 (h ▸ e.2.1)
  refine ⟨⟨fun c => ?_, ?_⟩, fun c hc hc' => ?_, ?_, ?_, ?_⟩
  · simp only [discSpot, edgePoint, Pi.add_apply, Pi.single_apply]
    split_ifs <;> linarith
  · simp [discSpot, edgePoint, Finset.sum_add_distrib]
  · simp [discSpot, edgePoint, hc, hc']
  · simp [discSpot, edgePoint, hne, hr1]
  · simp [discSpot, edgePoint, hne.symm, hr0]
  · simp only [discSpot, edgePoint, Pi.add_apply, Pi.single_apply, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← hd]
    have : discWeight x t k e.1.2 - discWeight x t k e.1.1 ≠ 0 := by linarith
    field_simp
    ring

omit hj in
/-- The crossing is the only point of the edge on the disc. -/
theorem eq_discSpot (hj : j < x (t, k.castLE (by norm_num))) (e : CrossingEdge k) {w : Fin 4 → ℝ}
    (hsum : ∑ c, w c = 1) (hsupp : ∀ c, c ≠ e.1.1 → c ≠ e.1.2 → w c = 0)
    (hlev : ∑ c, w c * discWeight x t k c = j + 1) : w = discSpot x t k j e := by
  have hd := discWeight_sub_eq_edgeGaps hx (Nat.lt_of_le_of_lt (Nat.zero_le j) hj) e
  have h₁ := (isLevelSplit_discWeight hx t k).nonpos _ e.2.1
  have h₂ := (isLevelSplit_discWeight hx t k).le _ e.2.2
  have hne : e.1.1 ≠ e.1.2 := fun h => e.2.2 (h ▸ e.2.1)
  obtain ⟨hm, hs, -, -, hl⟩ := discSpot_spec hx hj e
  have two : ∀ (f : Fin 4 → ℝ) (g : Fin 4 → ℝ), (∀ c, c ≠ e.1.1 → c ≠ e.1.2 → f c = 0) →
      ∑ c, f c * g c = f e.1.1 * g e.1.1 + f e.1.2 * g e.1.2 := fun f g hf =>
    Fintype.sum_eq_add _ _ hne fun c hc => by rw [hf c hc.1 hc.2, zero_mul]
  have hw1 := two w 1 hsupp
  have hd1 := two (discSpot x t k j e) 1 hs
  simp only [Pi.one_apply, mul_one, hsum, hm.2] at hw1 hd1
  rw [two w _ hsupp] at hlev
  rw [two _ _ hs] at hl
  have hpos : 0 < discWeight x t k e.1.2 - discWeight x t k e.1.1 := by
    have : (0 : ℝ) ≤ x (t, k.castLE (by norm_num)) := Nat.cast_nonneg _
    linarith
  have hb : w e.1.2 = discSpot x t k j e e.1.2 := mul_right_cancel₀ hpos.ne' (by
    linear_combination hlev - hl + discWeight x t k e.1.1 * (hw1 - hd1))
  funext c
  rcases eq_or_ne c e.1.1 with rfl | hc
  · linarith
  rcases eq_or_ne c e.1.2 with rfl | hc'
  · exact hb
  rw [hsupp c hc hc', hs c hc hc']

end Spot

/-- The level of a point of a disc. -/
theorem sum_mul_discWeight {t : τ} {k : Fin 7} {j : ℕ} {z : stdSimplex ℝ (Fin 4)}
    (hz : z ∈ flatPiece x t k j) : ∑ c, (z : Fin 4 → ℝ) c * discWeight x t k c = j + 1 := by
  rw [← discLevel_eq_sum]
  exact mem_flatPiece_iff.1 hz

/-- A disc is closed. -/
theorem isClosed_flatPiece (x : τ × Fin 10 → ℕ) (t : τ) (k : Fin 7) (j : ℕ) :
    IsClosed (flatPiece x t k j) := by
  have : flatPiece x t k j =
      {z : stdSimplex ℝ (Fin 4) | discLevel x t k (z : Fin 4 → ℝ) = j + 1} :=
    ext fun z => mem_flatPiece_iff
  rw [this]
  exact isClosed_eq (continuous_discLevel x t k) continuous_const

/-- **Discs through a common point cross the edges of its face at common points.** -/
theorem exists_discSpot_eq (hx : IsLabelledNumbers V x) {t u : τ} {k k' : Fin 7} {j j' : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) (hj' : j' < x (u, k'.castLE (by norm_num)))
    {z z' : stdSimplex ℝ (Fin 4)} (hz : z ∈ flatPiece x t k j) (hz' : z' ∈ flatPiece x u k' j')
    (he : placeMap V t z = placeMap V u z') (e : CrossingEdge k)
    (ha : (z : Fin 4 → ℝ) e.1.1 ≠ 0) (hb : (z : Fin 4 → ℝ) e.1.2 ≠ 0) :
    ∃ e' : CrossingEdge k', (V u e'.1.1 = V t e.1.1 ∧ V u e'.1.2 = V t e.1.2 ∨
        V u e'.1.1 = V t e.1.2 ∧ V u e'.1.2 = V t e.1.1) ∧
      placeMap V t (discSpot x t k j e) = placeMap V u (discSpot x u k' j' e') := by
  classical
  have hV := hx.label_injective
  obtain ⟨hm, hs, hpa, hpb, hl⟩ := discSpot_spec hx.numbers hj e
  set s : stdSimplex ℝ (Fin 4) := ⟨_, hm⟩
  -- the points of the disc in the face
  set C : Set (stdSimplex ℝ (Fin 4)) :=
    {w | w ∈ flatPiece x t k j ∧ ∀ b, (z : Fin 4 → ℝ) b = 0 → (w : Fin 4 → ℝ) b = 0}
  have hsC : s ∈ C := ⟨mem_flatPiece_iff.2 ((discLevel_eq_sum k _).trans hl), fun b hb0 =>
    hs b (fun h => ha (h ▸ hb0)) fun h => hb (h ▸ hb0)⟩
  have hzC : z ∈ C := ⟨hz, fun _ h => h⟩
  choose f hf hfe using fun w : C => exists_pull hV he w.2.2
  have hfz : f ⟨z, hzC⟩ = z' :=
    stdSimplex.ext (placeMap_injective hV u ((hfe ⟨z, hzC⟩).trans he))
  -- the disc of a point of the face
  have hband : ∀ w : C, f w ∈ flatBand x u {0} := fun w =>
    (hx.mem_flatBand_iff (by simp) (by simp) (hfe w).symm).2
      (by rw [flatBand_singleton]; exact mem_iUnion₂.2 ⟨k, j, mem_iUnion.2 ⟨hj, w.2.1⟩⟩)
  have hC : IsPreconnected (range (fun w : C => ((w : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ))) := by
    have : range (fun w : C => ((w : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ)) =
        stdSimplex ℝ (Fin 4) ∩ ({w | ∑ c, w c * discWeight x t k c = j + 1} ∩
          {w | ∀ b, (z : Fin 4 → ℝ) b = 0 → w b = 0}) := by
      ext w
      constructor
      · rintro ⟨⟨w, hw, hw0⟩, rfl⟩
        exact ⟨w.2, sum_mul_discWeight hw, hw0⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨⟨w, h1⟩, mem_flatPiece_iff.2 ((discLevel_eq_sum k _).trans h2), h3⟩, rfl⟩
    rw [this]
    refine ((convex_stdSimplex ℝ _).inter (Convex.inter ?_ ?_)).isPreconnected
    · intro a hA b hB p q _ _ hpq
      simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hA hB ⊢
      rw [hA, hB, ← add_mul, hpq, one_mul]
    · intro a hA b hB p q _ _ _ c hc
      simp [hA c hc, hB c hc]
  let g : (Fin 4 → ℝ) → Fin 4 → ℝ := fun w b => placeMap V t w (V u b)
  have hgc : Continuous g :=
    continuous_pi fun b => (continuous_apply _).comp (placeMap V t).continuous_of_finiteDimensional
  have hval := Topology.IsClosedEmbedding.subtypeVal (isClosed_stdSimplex ℝ (Fin 4))
  set P : Fin 7 × ℕ → Set (Fin 4 → ℝ) := fun q => Subtype.val '' flatPiece x u q.1 q.2
  set I : Finset (Fin 7 × ℕ) := ((Finset.univ : Finset (Fin 7)).biUnion fun q =>
    (Finset.range (x (u, q.castLE (by norm_num)))).image (Prod.mk q)).erase (k', j')
  have hI : ∀ q, q ∈ I ↔ q ≠ (k', j') ∧ q.2 < x (u, q.1.castLE (by norm_num)) := fun q => by
    simp only [I, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_range]
    exact and_congr_right fun _ => ⟨by rintro ⟨a, b, hb, rfl⟩; exact hb, fun h => ⟨_, _, h, rfl⟩⟩
  have hdis : Disjoint (P (k', j')) (⋃ q ∈ I, P q) := disjoint_iUnion₂_right.2 fun q hq => by
    obtain ⟨hne, hq⟩ := (hI q).1 hq
    exact Set.disjoint_image_of_injective Subtype.val_injective
      (hx.numbers.isFlatCoordinates.disjoint_flatPiece (t := (u, false)) hj' hq
        fun h => hne (Prod.ext h.1.symm h.2.symm))
  have hzP : g (z : Fin 4 → ℝ) ∈ P (k', j') :=
    ⟨z', hz', funext fun b => by rw [← hfz]; exact hf ⟨z, hzC⟩ b⟩
  have hsub : g '' range (fun w : C => ((w : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ)) ⊆ P (k', j') := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 (hC.image _ hgc.continuousOn)
      (P (k', j')) (⋃ q ∈ I, P q) (hval.isClosedMap _ (isClosed_flatPiece x u k' j'))
      (I.finite_toSet.isClosed_biUnion fun q _ => hval.isClosedMap _ (isClosed_flatPiece _ _ _ _))
      ?_ (by rw [hdis.inter_eq, inter_empty])).resolve_right fun h =>
        Set.disjoint_left.1 hdis hzP (h ⟨_, ⟨⟨z, hzC⟩, rfl⟩, rfl⟩)
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    have hw := hband w
    rw [flatBand_singleton] at hw
    simp only [mem_iUnion] at hw
    obtain ⟨k₁, j₁, hj₁, hw⟩ := hw
    have hgw : g ((w : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) = f w := funext fun b => (hf w b).symm
    dsimp only
    rw [hgw]
    by_cases h : (k₁, j₁) = (k', j')
    · exact Or.inl (h ▸ mem_image_of_mem _ hw)
    · exact Or.inr (mem_biUnion ((hI (k₁, j₁)).2 ⟨h, hj₁⟩) (mem_image_of_mem _ hw))
  obtain ⟨s', hs', hse⟩ := hsub ⟨_, ⟨⟨s, hsC⟩, rfl⟩, rfl⟩
  have hs'g : ∀ b, (s' : Fin 4 → ℝ) b = placeMap V t s (V u b) := fun b => congrFun hse b
  have hplace : placeMap V u s' = placeMap V t s := by
    rw [← hfe ⟨s, hsC⟩]
    exact congrArg _ (funext fun b => (hs'g b).trans (hf ⟨s, hsC⟩ b).symm)
  obtain ⟨a', ha', -⟩ := exists_label_of_ne_zero hV hplace.symm hpa.ne'
  obtain ⟨b', hb', -⟩ := exists_label_of_ne_zero hV hplace.symm hpb.ne'
  have hne : e.1.1 ≠ e.1.2 := fun h => e.2.2 (h ▸ e.2.1)
  have hab : a' ≠ b' := fun h => hne (hV t (ha'.symm.trans ((congrArg _ h).trans hb')))
  have hsupp : ∀ c, c ≠ a' → c ≠ b' → (s' : Fin 4 → ℝ) c = 0 := fun c hca hcb => by
    rw [hs'g]
    by_cases hv : ∃ d, V t d = V u c
    · obtain ⟨d, hd⟩ := hv
      rw [← hd, placeMap_apply_label hV]
      exact hs d (fun h => hca (hV u (hd.symm.trans (h ▸ ha'.symm))))
        fun h => hcb (hV u (hd.symm.trans (h ▸ hb'.symm)))
    · push Not at hv
      exact placeMap_apply_of_notMem _ _ hv
  have hlev := sum_mul_discWeight hs'
  have hsum := coord_sum s'
  rw [Fintype.sum_eq_add _ _ hab fun c hc => by rw [hsupp c hc.1 hc.2, zero_mul]] at hlev
  rw [Fintype.sum_eq_add _ _ hab fun c hc => hsupp c hc.1 hc.2] at hsum
  have hcast : ((j' : ℕ) : ℝ) + 1 ≤ x (u, k'.castLE (by norm_num)) := by exact_mod_cast hj'
  have hsplit := isLevelSplit_discWeight hx.numbers u k'
  have hna := coord_nonneg s' a'
  have hnb := coord_nonneg s' b'
  by_cases hA : a' ∈ separatedCorners k' <;> by_cases hB : b' ∈ separatedCorners k'
  · exfalso
    nlinarith [hsplit.nonpos a' hA, hsplit.nonpos b' hB, (Nat.cast_nonneg j' : (0 : ℝ) ≤ _)]
  · refine ⟨⟨(a', b'), hA, hB⟩, Or.inl ⟨ha', hb'⟩, hplace.symm.trans (congrArg _ ?_)⟩
    exact eq_discSpot hx.numbers hj' ⟨(a', b'), hA, hB⟩ (coord_sum s') hsupp
      (sum_mul_discWeight hs')
  · refine ⟨⟨(b', a'), hB, hA⟩, Or.inr ⟨hb', ha'⟩, hplace.symm.trans (congrArg _ ?_)⟩
    exact eq_discSpot hx.numbers hj' ⟨(b', a'), hB, hA⟩ (coord_sum s')
      (fun c h₁ h₂ => hsupp c h₂ h₁) (sum_mul_discWeight hs')
  · exfalso
    nlinarith [mul_le_mul_of_nonneg_left (hsplit.le a' hA) hna,
      mul_le_mul_of_nonneg_left (hsplit.le b' hB) hnb]

/-- A point of a disc is off both sides. -/
theorem sides_pos_of_mem_flatPiece (hx : IsDiscNumbers x) {t : τ} {k : Fin 7} {j : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) {z : stdSimplex ℝ (Fin 4)}
    (hz : z ∈ flatPiece x t k j) :
    0 < ∑ b ∈ separatedCorners k, (z : Fin 4 → ℝ) b ∧
      0 < ∑ b ∈ (separatedCorners k)ᶜ, (z : Fin 4 → ℝ) b :=
  (isLevelSplit_discWeight hx t k).sides_pos (coord_nonneg z) (coord_sum z)
    (sum_mul_discWeight hz ▸ ⟨by positivity, by exact_mod_cast Nat.succ_lt_succ hj⟩)

/-- A disc number lies between the bounds. -/
theorem succ_mem_Ioo {t : τ} {k : Fin 7} {i : ℕ} (hi : i < x (t, k.castLE (by norm_num))) :
    ((i : ℝ) + 1) ∈ Ioo 0 ((x (t, k.castLE (by norm_num)) : ℝ) + 1) :=
  ⟨by positivity, by exact_mod_cast Nat.succ_lt_succ hi⟩

/-- The moved point of a disc lies on the disc of the new number. -/
theorem exists_levelMove_mem (hx : IsDiscNumbers x) (hy : IsDiscNumbers y) {t : τ} {k : Fin 7}
    {j i : ℕ} (hj : j < x (t, k.castLE (by norm_num))) (hi : i < y (t, k.castLE (by norm_num)))
    {z : stdSimplex ℝ (Fin 4)} (hz : z ∈ flatPiece x t k j) :
    ∃ w : stdSimplex ℝ (Fin 4), w ∈ flatPiece y t k i ∧ (w : Fin 4 → ℝ) =
      levelMove (separatedCorners k) (discWeight y t k) (i + 1) z := by
  obtain ⟨hu, hv⟩ := sides_pos_of_mem_flatPiece hx hj hz
  have hs := isLevelSplit_discWeight hy t k
  exact ⟨⟨_, hs.levelMove_mem (coord_nonneg z) hu hv (Ioo_subset_Icc_self (succ_mem_Ioo hi))⟩,
    mem_flatPiece_iff.2 ((discLevel_eq_sum k _).trans (hs.sum_levelMove (coord_nonneg z) hu hv)),
    rfl⟩

/-- **Moving to another level and back is staying.** -/
theorem levelMove_levelMove_self (hx : IsDiscNumbers x) (hy : IsDiscNumbers y) {t : τ} {k : Fin 7}
    {j i : ℕ} (hj : j < x (t, k.castLE (by norm_num))) (hi : i < y (t, k.castLE (by norm_num)))
    {z : stdSimplex ℝ (Fin 4)} (hz : z ∈ flatPiece x t k j) :
    levelMove (separatedCorners k) (discWeight x t k) (j + 1)
      (levelMove (separatedCorners k) (discWeight y t k) (i + 1) z) = z := by
  set G := separatedCorners k
  set w := discWeight y t k
  obtain ⟨m, hm, hme⟩ := exists_levelMove_mem hx hy hj hi hz
  rw [← hme]
  obtain ⟨hu, hv⟩ := sides_pos_of_mem_flatPiece hy hi hm
  set α := ((∑ b ∈ Gᶜ, (z : Fin 4 → ℝ) b * w b) - (i + 1) * ∑ b ∈ Gᶜ, (z : Fin 4 → ℝ) b) /
    moveDet G w z
  set β := ((i + 1) * (∑ b ∈ G, (z : Fin 4 → ℝ) b) - ∑ b ∈ G, (z : Fin 4 → ℝ) b * w b) /
    moveDet G w z
  have hval : ∀ b, (m : Fin 4 → ℝ) b = (z : Fin 4 → ℝ) b * if b ∈ G then α else β :=
    fun b => congrFun hme b
  have hα : α ≠ 0 := fun h => hu.ne' (Finset.sum_eq_zero fun b hb => by
    rw [hval, if_pos hb, h, mul_zero])
  have hβ : β ≠ 0 := fun h => hv.ne' (Finset.sum_eq_zero fun b hb => by
    rw [hval, if_neg (Finset.mem_compl.1 hb), h, mul_zero])
  refine ((isLevelSplit_discWeight hx t k).eq_levelMove (coord_nonneg m) hu hv
    (α := α⁻¹) (β := β⁻¹) (fun b => ?_) (coord_sum z) (sum_mul_discWeight hz)).symm
  rw [hval]
  split_ifs <;> field_simp

/-- **Discs through a common point move to common points**, when their crossings do. -/
theorem placeMap_levelMove_eq (hx : IsLabelledNumbers V x) (hy : IsDiscNumbers y) {t u : τ}
    {k k' : Fin 7} {j j' i i' : ℕ} (hj : j < x (t, k.castLE (by norm_num)))
    (hj' : j' < x (u, k'.castLE (by norm_num))) (hi : i < y (t, k.castLE (by norm_num)))
    (hi' : i' < y (u, k'.castLE (by norm_num))) {z z' : stdSimplex ℝ (Fin 4)}
    (hz : z ∈ flatPiece x t k j) (hz' : z' ∈ flatPiece x u k' j')
    (he : placeMap V t z = placeMap V u z')
    (hspot : ∀ e e', placeMap V t (discSpot x t k j e) = placeMap V u (discSpot x u k' j' e') →
      placeMap V t (discSpot y t k i e) = placeMap V u (discSpot y u k' i' e')) :
    placeMap V t (levelMove (separatedCorners k) (discWeight y t k) (i + 1) z) =
      placeMap V u (levelMove (separatedCorners k') (discWeight y u k') (i' + 1) z') := by
  classical
  have hV := hx.label_injective
  obtain ⟨m, hm, hme⟩ := exists_levelMove_mem hx.numbers hy hj hi hz
  rw [← hme]
  have hm0 : ∀ b, (z : Fin 4 → ℝ) b = 0 → (m : Fin 4 → ℝ) b = 0 := fun b hb => by
    rw [hme, levelMove, hb, zero_mul]
  obtain ⟨m', hm'v, hm'e⟩ := exists_pull hV he hm0
  rw [← hm'e]
  congr 1
  obtain ⟨hu', hv'⟩ := sides_pos_of_mem_flatPiece hx.numbers hj' hz'
  set G := separatedCorners k
  set G' := separatedCorners k'
  -- corners of the face that are apart in one tetrahedron are apart in the other
  have apart : ∀ a b a' b', V u a' = V t a → V u b' = V t b → (z : Fin 4 → ℝ) a ≠ 0 →
      (z : Fin 4 → ℝ) b ≠ 0 → a ∈ G → b ∉ G → ¬(a' ∈ G' ↔ b' ∈ G') := by
    intro a b a' b' ha' hb' ha hb haG hbG
    obtain ⟨e', ho, -⟩ := exists_discSpot_eq hx hj hj' hz hz' he ⟨(a, b), haG, hbG⟩ ha hb
    rcases ho with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [← hV u (h₁.trans ha'.symm), ← hV u (h₂.trans hb'.symm)]
      simp [G', e'.2.1, e'.2.2]
    · rw [← hV u (h₂.trans ha'.symm), ← hV u (h₁.trans hb'.symm)]
      simp [G', e'.2.1, e'.2.2]
  obtain ⟨hu, hv⟩ := sides_pos_of_mem_flatPiece hx.numbers hj hz
  obtain ⟨a₀, ha₀, ha₀z⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu.ne'
  obtain ⟨b₀, hb₀, hb₀z⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv.ne'
  rw [Finset.mem_compl] at hb₀
  -- the levels are proportional on the face
  set F : Fin 4 → ℝ := fun b => discWeight y t k b - (i + 1)
  set F' : Fin 4 → ℝ := fun b => discWeight y u k' b - (i' + 1)
  set g : Fin N → ℝ := Function.extend (V u) F' 0
  have cross : ∀ a b, a ∈ G → b ∉ G → (z : Fin 4 → ℝ) a ≠ 0 → (z : Fin 4 → ℝ) b ≠ 0 →
      g (V t a) * F b = g (V t b) * F a := by
    intro a b ha hb haz hbz
    obtain ⟨e', -, hs⟩ := exists_discSpot_eq hx hj hj' hz hz' he ⟨(a, b), ha, hb⟩ haz hbz
    obtain ⟨hsm, hss, hsa, hsb, hsl⟩ := discSpot_spec hy hi ⟨(a, b), ha, hb⟩
    obtain ⟨hsm', -, -, -, hsl'⟩ := discSpot_spec hy hi' e'
    set s := discSpot y t k i ⟨(a, b), ha, hb⟩
    set s' := discSpot y u k' i' e'
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    have h₁ : ∑ c, s c * F c = 0 := by
      simp only [F, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsl, hsm.2, one_mul,
        sub_self]
    have h₂ : ∑ c, s c * g (V t c) = 0 := by
      rw [← sum_placeMap_mul, hspot ⟨(a, b), ha, hb⟩ e' hs, sum_placeMap_mul]
      simp only [g, (hV u).extend_apply, F', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        s', hsl', hsm'.2, one_mul, sub_self]
    rw [Fintype.sum_eq_add _ _ hab fun c hc => by rw [hss c hc.1 hc.2, zero_mul]] at h₁ h₂
    refine mul_left_cancel₀ hsa.ne' ?_
    linear_combination F b * h₂ - g (V t b) * h₁
  have hFb : F b₀ ≠ 0 := by
    have := (isLevelSplit_discWeight hy t k).le _ hb₀
    have := (succ_mem_Ioo hi).2
    simp only [F]
    linarith
  have hFa : F a₀ ≠ 0 := by
    have := (isLevelSplit_discWeight hy t k).nonpos _ ha₀
    have := (succ_mem_Ioo hi).1
    simp only [F]
    linarith
  have prop : ∀ b, (z : Fin 4 → ℝ) b ≠ 0 → g (V t b) = g (V t b₀) / F b₀ * F b := by
    intro b hb
    by_cases hbG : b ∈ G
    · have := cross b b₀ hbG hb₀ hb hb₀z
      field_simp
      linarith
    · have h₁ := cross a₀ b ha₀ hbG ha₀z hb
      have h₂ := cross a₀ b₀ ha₀ hb₀ ha₀z hb₀z
      field_simp
      refine mul_left_cancel₀ hFa ?_
      linear_combination F b * h₂ - F b₀ * h₁
  have hlev : ∑ b, (m' : Fin 4 → ℝ) b * discWeight y u k' b = i' + 1 := by
    have h₁ : ∑ b, (m : Fin 4 → ℝ) b * F b = 0 := by
      simp only [F, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_mul_discWeight hm,
        coord_sum, one_mul, sub_self]
    have h₂ : ∑ b, (m' : Fin 4 → ℝ) b * F' b = 0 := by
      rw [show ∑ b, (m' : Fin 4 → ℝ) b * F' b = ∑ b, (m' : Fin 4 → ℝ) b * g (V u b) by
        simp only [g, (hV u).extend_apply], ← sum_placeMap_mul, hm'e, sum_placeMap_mul]
      have h₃ : ∀ b, (m : Fin 4 → ℝ) b * g (V t b) =
          g (V t b₀) / F b₀ * ((m : Fin 4 → ℝ) b * F b) := fun b => by
        by_cases hb : (z : Fin 4 → ℝ) b = 0
        · simp [hm0 b hb]
        · rw [prop b hb]; ring
      rw [Finset.sum_congr rfl fun b _ => h₃ b, ← Finset.mul_sum, h₁, mul_zero]
    simp only [F', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, coord_sum, one_mul] at h₂
    linarith
  -- the proportions on either side
  have hprop : ∀ a b, (a ∈ G' ↔ b ∈ G') →
      (m' : Fin 4 → ℝ) a * (z' : Fin 4 → ℝ) b = (m' : Fin 4 → ℝ) b * (z' : Fin 4 → ℝ) a := by
    intro a b hab
    have zero : ∀ c, (z' : Fin 4 → ℝ) c = 0 → (m' : Fin 4 → ℝ) c = 0 := fun c hc => by
      rw [hm'v]
      by_cases hv : ∃ d, V t d = V u c
      · obtain ⟨d, hd⟩ := hv
        rw [← hd, placeMap_apply_label hV]
        refine hm0 d ?_
        rw [← placeMap_apply_label hV t (z : Fin 4 → ℝ) d, he, hd, placeMap_apply_label hV, hc]
      · push Not at hv
        exact placeMap_apply_of_notMem _ _ hv
    by_cases ha : (z' : Fin 4 → ℝ) a = 0
    · rw [ha, zero a ha]; ring
    by_cases hb : (z' : Fin 4 → ℝ) b = 0
    · rw [hb, zero b hb]; ring
    obtain ⟨c, hc, hcz⟩ := exists_label_of_ne_zero hV he.symm ha
    obtain ⟨d, hd, hdz⟩ := exists_label_of_ne_zero hV he.symm hb
    rw [hm'v, hm'v, ← hc, ← hd, placeMap_apply_label hV, placeMap_apply_label hV, ← hcz, ← hdz,
      hme]
    have hcd : c ∈ G ↔ d ∈ G := by
      constructor <;> intro h <;> by_contra h'
      · exact apart c d a b hc.symm hd.symm (hcz ▸ ha) (hdz ▸ hb) h h' hab
      · exact apart d c b a hd.symm hc.symm (hdz ▸ hb) (hcz ▸ ha) h h' hab.symm
    simp only [levelMove, G, hcd]
    ring
  refine (isLevelSplit_discWeight hy u k').eq_levelMove (coord_nonneg z') hu' hv'
    (α := (∑ b ∈ G', (m' : Fin 4 → ℝ) b) / ∑ b ∈ G', (z' : Fin 4 → ℝ) b)
    (β := (∑ b ∈ G'ᶜ, (m' : Fin 4 → ℝ) b) / ∑ b ∈ G'ᶜ, (z' : Fin 4 → ℝ) b)
    (fun a => ?_) (coord_sum m') hlev
  split_ifs with ha
  · rw [mul_div_assoc', eq_div_iff hu'.ne', Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb => by rw [hprop a b (iff_of_true ha hb), mul_comm]
  · rw [mul_div_assoc', eq_div_iff hv'.ne', Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb => by
      rw [hprop a b (iff_of_false ha (Finset.mem_compl.1 hb)), mul_comm]

/-- **The map of the placed discs** that moves them onto discs of the other numbers. -/
theorem exists_discMap [Finite τ] (hx : IsLabelledNumbers V x) (hy : IsDiscNumbers y)
    (D : τ → Fin 7 → ℕ → Prop) (σ : τ → Fin 7 → ℕ → ℕ)
    (hD : ∀ t k j, D t k j → j < x (t, k.castLE (by norm_num)))
    (hσ : ∀ t k j, D t k j → σ t k j < y (t, k.castLE (by norm_num)))
    (hspot : ∀ t u k k' j j' e e', D t k j → D u k' j' →
      placeMap V t (discSpot x t k j e) = placeMap V u (discSpot x u k' j' e') →
      placeMap V t (discSpot y t k (σ t k j) e) = placeMap V u (discSpot y u k' (σ u k' j') e')) :
    ∃ p : (Fin N → ℝ) → Fin N → ℝ,
      ContinuousOn p {P | ∃ t k j, D t k j ∧ ∃ z ∈ flatPiece x t k j, placeMap V t z = P} ∧
      ∀ t k j, D t k j → ∀ z ∈ flatPiece x t k j, p (placeMap V t z) =
        placeMap V t (levelMove (separatedCorners k) (discWeight y t k) (σ t k j + 1) z) := by
  classical
  have hV := hx.label_injective
  set A : Set (Fin N → ℝ) :=
    {P | ∃ t k j, D t k j ∧ ∃ z ∈ flatPiece x t k j, placeMap V t z = P}
  set mv : τ → Fin 7 → ℕ → (Fin 4 → ℝ) → Fin N → ℝ := fun t k j z =>
    placeMap V t (levelMove (separatedCorners k) (discWeight y t k) (σ t k j + 1) z)
  set p : (Fin N → ℝ) → Fin N → ℝ := fun P =>
    if h : P ∈ A then mv h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
      (fun b => P (V h.choose b)) else 0
  have hpull : ∀ (t : τ) (z : Fin 4 → ℝ), (fun b => placeMap V t z (V t b)) = z := fun t z =>
    funext fun b => placeMap_apply_label hV t z b
  have hp : ∀ t k j, D t k j → ∀ z ∈ flatPiece x t k j, p (placeMap V t z) = mv t k j z := by
    intro t k j hd z hz
    have h : placeMap V t z ∈ A := ⟨t, k, j, hd, z, hz, rfl⟩
    obtain ⟨hd', z', hz', he⟩ := h.choose_spec.choose_spec.choose_spec
    simp only [p, dif_pos h, mv]
    rw [show (fun b => placeMap V t z (V h.choose b)) = (z' : Fin 4 → ℝ) from funext fun b =>
      (congrFun he _).symm.trans (placeMap_apply_label hV _ _ _)]
    exact placeMap_levelMove_eq hx hy (hD _ _ _ hd') (hD _ _ _ hd) (hσ _ _ _ hd') (hσ _ _ _ hd)
      hz' hz he fun e e' => hspot _ _ _ _ _ _ e e' hd' hd
  refine ⟨p, ?_, hp⟩
  set ι := {q : τ × Fin 7 × ℕ // D q.1 q.2.1 q.2.2}
  have : Finite ι := Finite.of_injective (β := Σ c : τ × Fin 7, Fin (x (c.1, c.2.castLE
      (by norm_num)))) (fun q => ⟨(q.1.1, q.1.2.1), q.1.2.2, hD _ _ _ q.2⟩)
    fun q q' h => Subtype.ext (by
      simp only [Sigma.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
      refine Prod.ext h₁ (Prod.ext h₂ ?_)
      exact (Fin.heq_ext_iff (by rw [h₁, h₂])).1 h₃)
  set f : ι → Set (Fin N → ℝ) := fun q =>
    (fun z : stdSimplex ℝ (Fin 4) => placeMap V q.1.1 z) '' flatPiece x q.1.1 q.1.2.1 q.1.2.2
  have hA : A = ⋃ q, f q := by
    ext P
    simp only [A, f, mem_ofPred_eq, mem_iUnion, mem_image]
    exact ⟨fun ⟨t, k, j, hd, z, hz, he⟩ => ⟨⟨(t, k, j), hd⟩, z, hz, he⟩,
      fun ⟨⟨⟨t, k, j⟩, hd⟩, z, hz, he⟩ => ⟨t, k, j, hd, z, hz, he⟩⟩
  have hplace : ∀ t, Continuous (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) := fun t =>
    (placeMap V t).continuous_of_finiteDimensional.comp continuous_subtype_val
  rw [hA]
  refine (locallyFinite_of_finite f).continuousOn_iUnion (fun q => ?_) fun q => ?_
  · exact ((isClosed_flatPiece ..).isCompact.image (hplace _)).isClosed
  obtain ⟨⟨t, k, j⟩, hd⟩ := q
  refine ContinuousOn.congr
    (f := fun P => mv t k j (fun b => P (V t b))) ?_ fun P ⟨z, hz, he⟩ => ?_
  · refine (placeMap V t).continuous_of_finiteDimensional.comp_continuousOn ?_
    refine continuousOn_levelMove.comp (f := fun P : Fin N → ℝ =>
      (((σ t k j : ℝ) + 1), fun b => P (V t b))) (by fun_prop) fun P ⟨z, hz, he⟩ => ?_
    subst he
    simp only [mem_ofPred_eq, hpull]
    obtain ⟨hu, hv⟩ := sides_pos_of_mem_flatPiece hx.numbers (hD _ _ _ hd) hz
    exact ((isLevelSplit_discWeight hy t k).moveDet_pos (coord_nonneg z) hu hv).ne'
  · subst he
    exact (hp t k j hd z hz).trans (by simp only [mv, hpull])

end LowDimensionalTopology.Tower
