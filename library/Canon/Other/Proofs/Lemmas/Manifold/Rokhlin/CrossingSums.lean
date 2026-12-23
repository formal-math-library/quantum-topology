import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SaddlePieces

/-!
# Sums along the legs of a saddle as slices

When the legs of a saddle lie in two pieces of the level below, the connected sum of the pieces
along the legs is a slice, by the tube; when they lie in one piece, its sum with itself is. In
both cases the spin structures agree off the closed balls.

## Main results

* `Canon.IsSaddleBox.exists_slice_connectedSum`;
* `Canon.IsSaddleBox.exists_slice_selfSum`.
-/

noncomputable section

open Module Set Filter Function Metric Bundle TopologicalSpace Topology
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E₃ := EuclideanSpace ℝ (Fin 3)

/-- Reversing the radius at a point of a ray. -/
theorem radiusFlip_one_sub_smul {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    radiusFlip ((1 - t) • u) = t • u := by
  rw [radiusFlip, norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one,
    Real.norm_of_nonneg (by linarith [ht.2]), smul_smul, sub_sub_cancel]
  rw [div_mul_cancel₀ _ (by linarith [ht.2])]

/-- A multiple of a unit vector by a number between zero and one is in the punctured unit
ball. -/
theorem smul_mem_puncturedUnitBall {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    t • u ∈ puncturedUnitBall n := by
  have hn : ‖t • u‖ = t := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_of_nonneg ht.1.le]
  exact ⟨mem_ball_zero_iff.2 (hn.trans_lt ht.2), fun e => ht.1.ne' (by
    rw [← hn, mem_singleton_iff.1 e, norm_zero])⟩

/-- A connected three-manifold less finitely many points is connected. -/
theorem isPreconnected_compl_pair {P : Type} [TopologicalSpace P] [ChartedSpace E₃ P] [T2Space P]
    [PreconnectedSpace P] (a b : P) : IsPreconnected (({a} : Set P)ᶜ ∩ {b}ᶜ) := by
  have hE : 1 < Module.rank ℝ E₃ := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have h := isPreconnected_diff_singleton hE (isOpen_compl_singleton (x := a))
    (by simpa [compl_eq_univ_sdiff] using
      isPreconnected_diff_singleton hE isOpen_univ isPreconnected_univ a) b
  rwa [sdiff_eq] at h

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] [T2Space X] {oX : ManifoldOrientation (𝓡 4) X}
  {v : X → EuclideanSpace ℝ (Fin 4)} {f : X → ℝ} {φ : ℝ → X → X} {p : X}
  {χ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4))} {r δ ε : ℝ}

namespace IsSaddleBox

variable (hb : IsSaddleBox f v p χ r δ ε) (hg : IsGradientLike f v) (hφ : IsFlowOf φ v)
  (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
  {hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) X)}
include hb

include hg hφ hf hv in
/-- The tube misses the level below outside the unit balls of the legs. -/
theorem saddleBoxTube_ne {w : E₃} (hw : w ∈ puncturedUnitBall 3) {z : X} (hz : f z = f p - δ)
    (hzB : z ∉ saddleLeg χ δ ε (-1) '' ball 0 1 ∪ saddleLeg χ δ ε 1 '' ball 0 1) :
    saddleBoxTube χ δ ε w ≠ z := fun e => by
  obtain ⟨s, hs, w', hw', rfl, -⟩ := hb.exists_leg_of_flow_tube hg hφ hf hv (fun h => hw.2 h)
    (mem_ball_zero_iff.1 hw.1) hz ((hφ.map_zero _).trans e)
  rcases hs with rfl | rfl
  · exact hzB (.inr (mem_image_of_mem _ (mem_ball_zero_iff.2 hw')))
  · exact hzB (.inl (mem_image_of_mem _ (mem_ball_zero_iff.2 hw')))

include hg hφ hf hv in
/-- The tube is injective. -/
theorem injOn_saddleTube : InjOn (saddleBoxTube χ δ ε) (puncturedUnitBall 3) :=
  fun _ hw _ hw' e => hb.eq_of_flow_tube hg hφ hf hv (fun h => hw.2 h) (mem_ball_zero_iff.1 hw.1)
    (fun h => hw'.2 h) (mem_ball_zero_iff.1 hw'.1) ((hφ.map_zero _).trans e)

variable (hsign : IsPositiveTangentFrame oX (sliceTuple v (saddleLeg χ δ ε (-1))
    fun i => ⟨0, EuclideanSpace.single i 1⟩))

include hg hφ hf hsign in
/-- The connected sum of two slices along the legs is a slice of the tube. -/
theorem exists_slice_connectedSum {P Q : ClosedOrientedManifold 3} [ConnectedSpace P.carrier]
    [ConnectedSpace Q.carrier] {κ₁ : P.carrier → X} {κ₂ : Q.carrier → X}
    (h₁ : IsFlowSlice oX v P.orientation κ₁) (h₂ : IsFlowSlice oX v Q.orientation κ₂)
    (hl₁ : ∀ a, f (κ₁ a) = f p - δ) (hl₂ : ∀ b, f (κ₂ b) = f p - δ)
    (hinj₁ : Injective κ₁) (hinj₂ : Injective κ₂) (hne : ∀ a b, κ₁ a ≠ κ₂ b)
    {i : E₃ → P.carrier} {j : E₃ → Q.carrier} (hi : Continuous i) (hj : Continuous j)
    (hie : ∀ w, κ₁ (i w) = saddleLeg χ δ ε (-1) w) (hje : ∀ w, κ₂ (j w) = saddleLeg χ δ ε 1 w)
    (τ : ManifoldSpinStructure oX 4) :
    ∃ (N : ClosedOrientedManifold 3) (ψ₁ : puncturedAt (𝓡 3) (i 0) → N.carrier)
      (ψ₂ : puncturedAt (𝓡 3) (j 0) → N.carrier) (κ : N.carrier → X)
      (h : IsFlowSlice oX v N.orientation κ),
      IsOrientedConnectedSumBy P.orientation Q.orientation N.orientation i j ψ₁ ψ₂ ∧
      ConnectedSpace N.carrier ∧ Injective κ ∧
      range κ = (range κ₁ ∪ range κ₂) \
          (saddleLeg χ δ ε (-1) '' ball 0 1 ∪ saddleLeg χ δ ε 1 '' ball 0 1) ∪
        saddleBoxTube χ δ ε '' puncturedUnitBall 3 ∧
      (h₁.restrictSpin hv τ).AgreesAlong (h.restrictSpin hv τ) ψ₁ (i '' closedBall 0 1) ∧
      (h₂.restrictSpin hv τ).AgreesAlong (h.restrictSpin hv τ) ψ₂ (j '' closedBall 0 1) := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨hio, hil, hiP⟩ := h₁.exists_disc_lift (hb.isFlowSlice_negLeg hv hsign)
    (fun _ _ e => (hb.leg_injective (.inr rfl) (.inr rfl) e).2) hi hie
  obtain ⟨hjo, hjl, hjP⟩ := h₂.exists_disc_lift (hb.isFlowSlice_posLeg hv hsign)
    (fun _ _ e => (hb.leg_injective (.inl rfl) (.inl rfl) e).2) hj hje
  obtain ⟨N₀, _, _, _, o, ψ₁, ψ₂, hsum⟩ := exists_isOrientedConnectedSumBy
    (IsOrientedDisc.of_isOrientationPreserving hio hil hiP)
    (IsOrientedDisc.of_isOrientationPreserving hjo hjl fun w =>
      preservesOrientationAt_neg_left_iff.1 (hjP w))
  have : CompactSpace N₀ := hsum.compactSpace
  have : T2Space N₀ := hsum.t2Space
  let γ := saddleBoxTube χ δ ε
  let K₁ := insertAlong κ₁ i γ
  let K₂ := insertAlong κ₂ j (γ ∘ radiusFlip)
  have hK : ∀ a b, ψ₁ a = ψ₂ b → K₁ a = K₂ b := fun a b e => by
    obtain ⟨u, hu, t, ht, ha, hb'⟩ := (hsum.eq_iff a b).1 e
    have h1 := smul_mem_puncturedUnitBall hu ht
    have h2 := smul_mem_puncturedUnitBall hu (t := 1 - t)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simp only [K₁, K₂, ha, hb', insertAlong_of_lt hio.injective (mem_ball_zero_iff.1 h1.1),
      insertAlong_of_lt hjo.injective (mem_ball_zero_iff.1 h2.1), comp_apply,
      radiusFlip_one_sub_smul hu ht]
  let κ : N₀ → X := fun y => if h : y ∈ range ψ₁ then K₁ h.choose else
    K₂ ((hsum.exists_eq y).resolve_left h).choose
  have hκ₁ : ∀ a, κ (ψ₁ a) = K₁ a := fun a => by
    simp only [κ, dif_pos (mem_range_self a)]
    rw [hsum.injective₁ (mem_range_self (f := ψ₁) a).choose_spec]
  have hκ₂ : ∀ b, κ (ψ₂ b) = K₂ b := fun b => by
    by_cases h : ψ₂ b ∈ range ψ₁
    · obtain ⟨a, ha⟩ := h
      rw [← ha, hκ₁, hK a b ha]
    · simp only [κ, dif_neg h]
      rw [hsum.injective₂ ((hsum.exists_eq (ψ₂ b)).resolve_left h).choose_spec]
  have hS₁ : ∀ a : puncturedAt (𝓡 3) (i 0), IsFlowSliceAt oX v P.orientation K₁ a := fun a =>
    IsFlowSliceAt.insertAlong hil hio.injective hiP (hb.isFlowSlice_tube hv hsign)
      (fun w h _ => (saddleBoxTube_of_ge χ hb.ε_pos h).trans (hie w).symm) a.2
      fun _ => h₁.isFlowSliceAt _
  have hS₂ : ∀ b : puncturedAt (𝓡 3) (j 0), IsFlowSliceAt oX v Q.orientation K₂ b := fun b =>
    IsFlowSliceAt.insertAlong hjl hjo.injective hjP (hb.isFlowSlice_tube_radiusFlip hv hsign)
      (fun w h h' => (hb.saddleBoxTube_radiusFlip h h').trans (hje w).symm) b.2
      fun _ => h₂.isFlowSliceAt _
  have hslice : IsFlowSlice oX v o κ := IsFlowSliceAt.isFlowSlice fun y => by
    rcases hsum.exists_eq y with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · refine IsFlowSliceAt.of_comp (g := ψ₁) ?_ (hsum.isLocalDiffeomorph₁ a) (hsum.orientation₁ a)
      rw [show κ ∘ ψ₁ = K₁ ∘ Subtype.val from funext hκ₁]
      exact (hS₁ a).comp ((puncturedAt _ _).isLocalDiffeomorph_val a).contMDiffAt
        (P.orientation.isOrientationPreserving_restrict _ a)
    · refine IsFlowSliceAt.of_comp (g := ψ₂) ?_ (hsum.isLocalDiffeomorph₂ b) (hsum.orientation₂ b)
      rw [show κ ∘ ψ₂ = K₂ ∘ Subtype.val from funext hκ₂]
      exact (hS₂ b).comp ((puncturedAt _ _).isLocalDiffeomorph_val b).contMDiffAt
        (Q.orientation.isOrientationPreserving_restrict _ b)
  -- the three kinds of points of the sum
  set B := saddleLeg χ δ ε (-1) '' ball 0 1 ∪ saddleLeg χ δ ε 1 '' ball 0 1
  have hout₁ : ∀ a, a ∉ i '' ball 0 1 → κ₁ a ∉ B := by
    rintro a ha (⟨w, hw, e⟩ | ⟨w, -, e⟩)
    · exact ha ⟨w, hw, hinj₁ ((hie w).trans e)⟩
    · exact hne a (j w) (e.symm.trans (hje w).symm)
  have hout₂ : ∀ b, b ∉ j '' ball 0 1 → κ₂ b ∉ B := by
    rintro b hb' (⟨w, -, e⟩ | ⟨w, hw, e⟩)
    · exact hne (i w) b ((hie w).trans e)
    · exact hb' ⟨w, hw, hinj₂ ((hje w).trans e)⟩
  have hkind : ∀ y : N₀,
      (∃ a : puncturedAt (𝓡 3) (i 0), (a : P.carrier) ∉ i '' ball 0 1 ∧ y = ψ₁ a ∧ κ y = κ₁ a) ∨
      (∃ b : puncturedAt (𝓡 3) (j 0), (b : Q.carrier) ∉ j '' ball 0 1 ∧ y = ψ₂ b ∧ κ y = κ₂ b) ∨
      ∃ w ∈ puncturedUnitBall 3, ∃ a : puncturedAt (𝓡 3) (i 0),
        (a : P.carrier) = i w ∧ y = ψ₁ a ∧ κ y = γ w := by
    have h3 : ∀ a : puncturedAt (𝓡 3) (i 0), (a : P.carrier) ∈ i '' ball 0 1 →
        ∃ w ∈ puncturedUnitBall 3, ∃ a' : puncturedAt (𝓡 3) (i 0),
          (a' : P.carrier) = i w ∧ ψ₁ a = ψ₁ a' ∧ κ (ψ₁ a) = γ w := fun a ⟨w, hw, e⟩ =>
      ⟨w, ⟨hw, fun h => a.2 (by rw [← e, mem_singleton_iff.1 h]; rfl)⟩, a, e.symm, rfl, by
        rw [hκ₁]
        exact e ▸ insertAlong_of_lt hio.injective (mem_ball_zero_iff.1 hw)⟩
    intro y
    rcases hsum.exists_eq y with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : (a : P.carrier) ∈ i '' ball 0 1
      · exact .inr (.inr (h3 a ha))
      · exact .inl ⟨a, ha, rfl, (hκ₁ a).trans (insertAlong_of_notMem ha)⟩
    · by_cases hb' : (b : Q.carrier) ∈ j '' ball 0 1
      · obtain ⟨w, hw, e⟩ := hb'
        have hU : w ∈ puncturedUnitBall 3 :=
          ⟨hw, fun h => b.2 (by rw [← e, mem_singleton_iff.1 h]; rfl)⟩
        have hF := radiusFlip_mem hU
        let a : puncturedAt (𝓡 3) (i 0) :=
          ⟨i (radiusFlip w), fun h => hF.2 (hio.injective h)⟩
        obtain ⟨u, hu, t, ht, h1, h2⟩ := (exists_radiusFlip_iff
          (P := fun x z => (a : P.carrier) = i x ∧ (b : Q.carrier) = j z)).2
          ⟨radiusFlip w, hF, rfl, by rw [radiusFlip_radiusFlip hU, e]⟩
        rw [← (hsum.eq_iff a b).2 ⟨u, hu, t, ht, h1, h2⟩]
        exact .inr (.inr (h3 a ⟨_, hF.1, rfl⟩))
      · exact .inr (.inl ⟨b, hb', rfl, (hκ₂ b).trans (insertAlong_of_notMem hb')⟩)
  have hinj : Injective κ := by
    intro y y' e
    have hne₁ : ∀ w ∈ puncturedUnitBall 3, ∀ a, a ∉ i '' ball 0 1 → γ w ≠ κ₁ a :=
      fun w hw a ha => hb.saddleBoxTube_ne hg hφ hf (hv := hv) hw (hl₁ a) (hout₁ a ha)
    have hne₂ : ∀ w ∈ puncturedUnitBall 3, ∀ b, b ∉ j '' ball 0 1 → γ w ≠ κ₂ b :=
      fun w hw b hb' => hb.saddleBoxTube_ne hg hφ hf (hv := hv) hw (hl₂ b) (hout₂ b hb')
    rcases hkind y with ⟨a, ha, rfl, hy⟩ | ⟨b, hb', rfl, hy⟩ | ⟨w, hw, a, ha, rfl, hy⟩ <;>
      rcases hkind y' with ⟨a', ha', rfl, hy'⟩ | ⟨b', hb'', rfl, hy'⟩ |
        ⟨w', hw', a', ha', rfl, hy'⟩ <;>
      rw [hy, hy'] at e
    · rw [Subtype.ext (hinj₁ e)]
    · exact absurd e (hne _ _)
    · exact absurd e.symm (hne₁ _ hw' _ ha)
    · exact absurd e.symm (hne _ _)
    · rw [Subtype.ext (hinj₂ e)]
    · exact absurd e.symm (hne₂ _ hw' _ hb')
    · exact absurd e (hne₁ _ hw _ ha')
    · exact absurd e (hne₂ _ hw _ hb'')
    · obtain rfl := hb.injOn_saddleTube hg hφ hf (hv := hv) hw hw' e
      rw [Subtype.ext (ha.trans ha'.symm)]
  have hrange : range κ = (range κ₁ ∪ range κ₂) \ B ∪ γ '' puncturedUnitBall 3 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      rcases hkind y with ⟨a, ha, -, hy⟩ | ⟨b, hb', -, hy⟩ | ⟨w, hw, a, -, -, hy⟩ <;> rw [hy]
      exacts [.inl ⟨.inl ⟨_, rfl⟩, hout₁ _ ha⟩, .inl ⟨.inr ⟨_, rfl⟩, hout₂ _ hb'⟩,
        .inr (mem_image_of_mem _ hw)]
    · rintro z (⟨⟨a, rfl⟩ | ⟨b, rfl⟩, hzB⟩ | ⟨w, hw, rfl⟩)
      · have ha : a ∉ i '' ball 0 1 := fun ⟨w, hw, e⟩ =>
          hzB (.inl ⟨w, hw, by rw [← e, hie]⟩)
        exact ⟨ψ₁ ⟨a, fun e => ha ⟨0, mem_ball_self one_pos, e.symm⟩⟩,
          (hκ₁ _).trans (insertAlong_of_notMem ha)⟩
      · have hb' : b ∉ j '' ball 0 1 := fun ⟨w, hw, e⟩ =>
          hzB (.inr ⟨w, hw, by rw [← e, hje]⟩)
        exact ⟨ψ₂ ⟨b, fun e => hb' ⟨0, mem_ball_self one_pos, e.symm⟩⟩,
          (hκ₂ _).trans (insertAlong_of_notMem hb')⟩
      · exact ⟨ψ₁ ⟨i w, fun e => hw.2 (hio.injective e)⟩,
          (hκ₁ _).trans (insertAlong_of_lt hio.injective (mem_ball_zero_iff.1 hw.1))⟩
  have hconn : ConnectedSpace N₀ := by
    have h1 : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace E₃ M] [T2Space M]
        [PreconnectedSpace M] {x : M} {ψ : puncturedAt (𝓡 3) x → N₀}, Continuous ψ →
        IsPreconnected (range ψ) := fun {M _ _ _ _ x ψ} hψ => by
      have : PreconnectedSpace (puncturedAt (𝓡 3) x) :=
        Subtype.preconnectedSpace
          (show IsPreconnected ({x}ᶜ : Set M) by simpa using isPreconnected_compl_pair x x)
      exact isPreconnected_range hψ
    set w₀ : E₃ := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
    have hu : (EuclideanSpace.single 0 1 : E₃) ∈ sphere (0 : E₃) 1 := by simp
    have hw₀ := smul_mem_puncturedUnitBall hu (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    let a₀ : puncturedAt (𝓡 3) (i 0) := ⟨i w₀, fun e => hw₀.2 (hio.injective e)⟩
    obtain ⟨q, hq⟩ := (hsum.mem_range_iff a₀).2 ⟨w₀, hw₀.1, rfl⟩
    have hU := IsPreconnected.union (ψ₁ a₀) (mem_range_self a₀)
      (⟨q, hq⟩ : ψ₁ a₀ ∈ range ψ₂)
      (h1 hsum.isLocalDiffeomorph₁.contMDiff.continuous)
      (h1 hsum.isLocalDiffeomorph₂.contMDiff.continuous)
    rw [hsum.cover] at hU
    exact { toPreconnectedSpace := ⟨hU⟩, toNonempty := ⟨ψ₁ a₀⟩ }
  refine ⟨{ carrier := N₀, orientation := o }, ψ₁, ψ₂, κ, hslice, hsum, hconn, hinj, hrange,
    ?_, ?_⟩
  · refine h₁.agreesAlong (hv := hv) hφ hslice τ hsum.isLocalDiffeomorph₁.contMDiff
      ((isCompact_closedBall _ _).image hio.continuous).isClosed fun a ha => (hκ₁ a).trans ?_
    exact insertAlong_of_notMem fun h => ha (image_mono ball_subset_closedBall h)
  · refine h₂.agreesAlong (hv := hv) hφ hslice τ hsum.isLocalDiffeomorph₂.contMDiff
      ((isCompact_closedBall _ _).image hjo.continuous).isClosed fun b hb' => (hκ₂ b).trans ?_
    exact insertAlong_of_notMem fun h => hb' (image_mono ball_subset_closedBall h)

include hg hφ hf hsign in
/-- The sum of a slice with itself along the legs is a slice of the tube. -/
theorem exists_slice_selfSum {P N : ClosedOrientedManifold 3} [ConnectedSpace P.carrier]
    {κ₀ : P.carrier → X} (h₀ : IsFlowSlice oX v P.orientation κ₀)
    (hl : ∀ a, f (κ₀ a) = f p - δ) (hinj₀ : Injective κ₀)
    {i j : E₃ → P.carrier} (hie : ∀ w, κ₀ (i w) = saddleLeg χ δ ε (-1) w)
    (hje : ∀ w, κ₀ (j w) = saddleLeg χ δ ε 1 w)
    {ψ : ↥(puncturedAt (𝓡 3) (i 0) ⊓ puncturedAt (𝓡 3) (j 0)) → N.carrier}
    (hsum : IsSelfSumBy P.orientation N.orientation i j ψ) (τ : ManifoldSpinStructure oX 4) :
    ∃ (κ : N.carrier → X) (h : IsFlowSlice oX v N.orientation κ),
      ConnectedSpace N.carrier ∧ Injective κ ∧
      range κ = range κ₀ \
          (saddleLeg χ δ ε (-1) '' ball 0 1 ∪ saddleLeg χ δ ε 1 '' ball 0 1) ∪
        saddleBoxTube χ δ ε '' puncturedUnitBall 3 ∧
      (h₀.restrictSpin hv τ).AgreesAlong (h.restrictSpin hv τ) ψ
        (i '' closedBall 0 1 ∪ j '' closedBall 0 1) := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨hio, hil, hiP⟩ := h₀.exists_disc_lift (hb.isFlowSlice_negLeg hv hsign)
    (fun _ _ e => (hb.leg_injective (.inr rfl) (.inr rfl) e).2)
    hsum.disc₁.isOpenEmbedding.continuous hie
  obtain ⟨hjo, hjl, hjP⟩ := h₀.exists_disc_lift (hb.isFlowSlice_posLeg hv hsign)
    (fun _ _ e => (hb.leg_injective (.inl rfl) (.inl rfl) e).2)
    hsum.disc₂.isOpenEmbedding.continuous hje
  have hij : ∀ w w', i w ≠ j w' := fun w w' e => by
    have := hb.leg_injective (.inr rfl) (.inl rfl) ((hie w).symm.trans (e ▸ hje w'))
    norm_num at this
  have hiJ : ∀ w, i w ∉ j '' ball 0 1 := fun w ⟨w', _, e⟩ => hij w w' e.symm
  have hjI : ∀ w, j w ∉ i '' ball 0 1 := fun w ⟨w', _, e⟩ => hij w' w e
  let γ := saddleBoxTube χ δ ε
  let K₀ := insertAlong κ₀ j (γ ∘ radiusFlip)
  let K := insertAlong K₀ i γ
  have hKi : ∀ {w : E₃}, ‖w‖ < 1 → K (i w) = γ w := fun hw => insertAlong_of_lt hio.injective hw
  have hKj : ∀ {w : E₃}, ‖w‖ < 1 → K (j w) = γ (radiusFlip w) := fun {w} hw =>
    (insertAlong_of_notMem (hjI w)).trans (insertAlong_of_lt hjo.injective hw)
  have hKout : ∀ {a}, a ∉ i '' ball 0 1 → a ∉ j '' ball 0 1 → K a = κ₀ a := fun h h' =>
    (insertAlong_of_notMem h).trans (insertAlong_of_notMem h')
  have hK : ∀ a b, ψ a = ψ b → K a = K b := by
    intro a b e
    rcases (hsum.eq_iff a b).1 e with rfl | ⟨u, hu, t, ht, h⟩
    · rfl
    have h1 := smul_mem_puncturedUnitBall hu ht
    have h2 := smul_mem_puncturedUnitBall hu (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rcases h with ⟨ha, hb'⟩ | ⟨ha, hb'⟩ <;>
      rw [ha, hb', hKi (mem_ball_zero_iff.1 h1.1), hKj (mem_ball_zero_iff.1 h2.1),
        radiusFlip_one_sub_smul hu ht]
  choose s hs using hsum.surjective
  let κ : N.carrier → X := fun y => K (s y)
  have hκ : ∀ a, κ (ψ a) = K a := fun a => hK _ a (hs _)
  let D : Opens P.carrier := puncturedAt (𝓡 3) (i 0) ⊓ puncturedAt (𝓡 3) (j 0)
  have hS : ∀ a : D, IsFlowSliceAt oX v P.orientation K a := fun a =>
    IsFlowSliceAt.insertAlong hil hio.injective hiP (hb.isFlowSlice_tube hv hsign)
      (fun w h _ => ((saddleBoxTube_of_ge χ hb.ε_pos h).trans (hie w).symm).trans
        (insertAlong_of_notMem (hiJ w)).symm) a.2.1
      fun _ => IsFlowSliceAt.insertAlong hjl hjo.injective hjP
        (hb.isFlowSlice_tube_radiusFlip hv hsign)
        (fun w h h' => (hb.saddleBoxTube_radiusFlip h h').trans (hje w).symm) a.2.2
        fun _ => h₀.isFlowSliceAt _
  have hslice : IsFlowSlice oX v N.orientation κ := IsFlowSliceAt.isFlowSlice fun y => by
    obtain ⟨a, rfl⟩ := hsum.surjective y
    refine IsFlowSliceAt.of_comp (g := ψ) ?_ (hsum.isLocalDiffeomorph a) (hsum.orientation a)
    rw [show κ ∘ ψ = K ∘ Subtype.val from funext hκ]
    exact (hS a).comp (D.isLocalDiffeomorph_val a).contMDiffAt
      (P.orientation.isOrientationPreserving_restrict _ a)
  set B := saddleLeg χ δ ε (-1) '' ball 0 1 ∪ saddleLeg χ δ ε 1 '' ball 0 1
  have hout : ∀ a, a ∉ i '' ball 0 1 → a ∉ j '' ball 0 1 → κ₀ a ∉ B := by
    rintro a ha ha' (⟨w, hw, e⟩ | ⟨w, hw, e⟩)
    · exact ha ⟨w, hw, hinj₀ ((hie w).trans e)⟩
    · exact ha' ⟨w, hw, hinj₀ ((hje w).trans e)⟩
  have hkind : ∀ y : N.carrier,
      (∃ a : D, (a : P.carrier) ∉ i '' ball 0 1 ∧ (a : P.carrier) ∉ j '' ball 0 1 ∧ y = ψ a ∧
        κ y = κ₀ a) ∨
      ∃ w ∈ puncturedUnitBall 3, ∃ a : D, (a : P.carrier) = i w ∧ y = ψ a ∧ κ y = γ w := by
    intro y
    obtain ⟨a, rfl⟩ := hsum.surjective y
    by_cases ha : (a : P.carrier) ∈ i '' ball 0 1
    · obtain ⟨w, hw, e⟩ := ha
      exact .inr ⟨w, ⟨hw, fun h => a.2.1 (by rw [← e, mem_singleton_iff.1 h]; rfl)⟩, a, e.symm,
        rfl, by rw [hκ, ← e, hKi (mem_ball_zero_iff.1 hw)]⟩
    by_cases ha' : (a : P.carrier) ∈ j '' ball 0 1
    · obtain ⟨w, hw, e⟩ := ha'
      have hU : w ∈ puncturedUnitBall 3 :=
        ⟨hw, fun h => a.2.2 (by rw [← e, mem_singleton_iff.1 h]; rfl)⟩
      have hF := radiusFlip_mem hU
      let a' : D := ⟨i (radiusFlip w), fun h => hF.2 (hio.injective h), fun h => hij _ _ h⟩
      obtain ⟨u, hu, t, ht, h1, h2⟩ := (exists_radiusFlip_iff
        (P := fun x z => (a' : P.carrier) = i x ∧ (a : P.carrier) = j z)).2
        ⟨radiusFlip w, hF, rfl, by rw [radiusFlip_radiusFlip hU, e]⟩
      refine .inr ⟨radiusFlip w, hF, a', rfl,
        ((hsum.eq_iff a' a).2 (.inr ⟨u, hu, t, ht, .inl ⟨h1, h2⟩⟩)).symm, ?_⟩
      rw [hκ, ← e, hKj (mem_ball_zero_iff.1 hw)]
    · exact .inl ⟨a, ha, ha', rfl, (hκ a).trans (hKout ha ha')⟩
  have hinj : Injective κ := by
    intro y y' e
    rcases hkind y with ⟨a, ha₁, ha₂, rfl, hy⟩ | ⟨w, hw, a, ha, rfl, hy⟩ <;>
      rcases hkind y' with ⟨a', ha₁', ha₂', rfl, hy'⟩ | ⟨w', hw', a', ha', rfl, hy'⟩ <;>
      rw [hy, hy'] at e
    · rw [Subtype.ext (hinj₀ e)]
    · exact absurd e.symm (hb.saddleBoxTube_ne hg hφ hf (hv := hv) hw' (hl _) (hout _ ha₁ ha₂))
    · exact absurd e (hb.saddleBoxTube_ne hg hφ hf (hv := hv) hw (hl _) (hout _ ha₁' ha₂'))
    · obtain rfl := hb.injOn_saddleTube hg hφ hf (hv := hv) hw hw' e
      rw [Subtype.ext (ha.trans ha'.symm)]
  have hrange : range κ = range κ₀ \ B ∪ γ '' puncturedUnitBall 3 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      rcases hkind y with ⟨a, ha, ha', -, hy⟩ | ⟨w, hw, a, -, -, hy⟩ <;> rw [hy]
      exacts [.inl ⟨⟨_, rfl⟩, hout _ ha ha'⟩, .inr (mem_image_of_mem _ hw)]
    · rintro z (⟨⟨a, rfl⟩, hzB⟩ | ⟨w, hw, rfl⟩)
      · have ha : a ∉ i '' ball 0 1 := fun ⟨w, hw, e⟩ =>
          hzB (.inl ⟨w, hw, by rw [← e, hie]⟩)
        have ha' : a ∉ j '' ball 0 1 := fun ⟨w, hw, e⟩ =>
          hzB (.inr ⟨w, hw, by rw [← e, hje]⟩)
        exact ⟨ψ ⟨a, fun e => ha ⟨0, mem_ball_self one_pos, e.symm⟩,
          fun e => ha' ⟨0, mem_ball_self one_pos, e.symm⟩⟩, (hκ _).trans (hKout ha ha')⟩
      · exact ⟨ψ ⟨i w, fun e => hw.2 (hio.injective e), fun e => hij _ _ e⟩,
          (hκ _).trans (hKi (mem_ball_zero_iff.1 hw.1))⟩
  have hconn : ConnectedSpace N.carrier := by
    have : PreconnectedSpace D := Subtype.preconnectedSpace (isPreconnected_compl_pair (i 0) (j 0))
    set u : E₃ := EuclideanSpace.single 0 1
    have hw := smul_mem_puncturedUnitBall (show u ∈ sphere (0 : E₃) 1 by simp [u]) (t := 1 / 2)
      ⟨by norm_num, by norm_num⟩
    have hne : Nonempty N.carrier :=
      ⟨ψ ⟨i _, fun e => hw.2 (hio.injective e), fun e => hij _ _ e⟩⟩
    exact { toPreconnectedSpace :=
              ⟨hsum.surjective.range_eq ▸
                isPreconnected_range hsum.isLocalDiffeomorph.contMDiff.continuous⟩
            toNonempty := hne }
  refine ⟨κ, hslice, hconn, hinj, hrange, ?_⟩
  refine h₀.agreesAlong (hv := hv) hφ hslice τ hsum.isLocalDiffeomorph.contMDiff
    (((isCompact_closedBall _ _).image hio.continuous).isClosed.union
      ((isCompact_closedBall _ _).image hjo.continuous).isClosed) fun a ha => (hκ a).trans ?_
  exact hKout (fun h => ha (.inl (image_mono ball_subset_closedBall h)))
    fun h => ha (.inr (image_mono ball_subset_closedBall h))

end IsSaddleBox

end Canon

end
