/-
The derivative of the embedding of a cell.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Chart
import Canon.Lemmas.StatementNotions.KhovanovFlow.Realization.Embed
import Canon.Lemmas.StatementNotions.KhovanovFlow.Thickening.Smooth

/-!
# The derivative of the embedding of a cell

The cells of a homotopy colimit over the cube are embedded in the cells of a framed flow category.
If the immersions of the cube flow category are smooth and its frames are transverse to them, then
the embedding has an injective derivative at the centre of the cell.

## Main results

* `StatementNotions.KhovanovFlow.exists_hasFDerivAt_embed`: the derivative.
-/

open CategoryTheory Bicategory Burnside Topology Filter
open scoped ContDiff

namespace StatementNotions.KhovanovFlow

variable {n N b : ℕ} {d e : Fin N → ℕ} {u : Burnside.Cube n}

open Classical in
/-- The centre of the cell of a vertex `u`. -/
noncomputable def coneCenter (u : Cube n) (K : ℕ) : ConeDirection u K :=
  (⟨if u = bottom n then 0 else 1 / 2, fun h => if_pos h⟩, 0, fun _ => 1 / 2)

/-- The centre lies in the interior. -/
theorem coneCenter_mem (u : Cube n) (K : ℕ) : coneCenter u K ∈ coneInterior u K := by
  refine ⟨fun hu => ?_, fun T hT hT0 => ?_, fun j => ?_⟩
  · have h : ((coneCenter u K).1 : ℝ) = 1 / 2 := if_neg hu
    rw [h]
    norm_num
  · change 0 < slack (faceCenter (dropped u (bottom n)) ∅ + 0) T
    rw [add_zero]
    have h := half_le_slack_faceCenter hT.subset hT0.ne_empty hT0.ne_empty hT.ne
    linarith
  · change 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1
    norm_num

variable (J : FlowFraming (CubeFlowCategory n) (FlowCategory.level b) d) (ε R : ℝ)

open Classical in
/-- The coordinates in the unit cube of the point of a cell that belongs to a vector. -/
noncomputable def embedVector (w : ConeDirection u (sphereDimension b d e)) :
    BoxCoordinate (fun i => d i + e i) (b + u.weight) → ℝ :=
  unitCoordinates R ε (b + u.weight)
    (if h : faceCenter (dropped u (bottom n)) ∅ + (w.2.1 : Fin n → ℝ) ∈
        permutohedron (dropped u (bottom n)) then
      embed J ε R w.1 ⟨_, h⟩ fun j => w.2.2 (Fintype.equivFin _ j) else 0)

variable {J ε R}

/-- **The derivative of the embedding of a cell.** -/
theorem exists_hasFDerivAt_embed (hJ : IsTransverseFamily fun _ => J) (hε : 0 < ε) (hR : 0 < R)
    (hN : b + u.weight ≤ N) :
    ∃ L : ConeDirection u (sphereDimension b d e) →L[ℝ]
        (BoxCoordinate (fun i => d i + e i) (b + u.weight) → ℝ),
      HasFDerivAt (embedVector (e := e) J ε R) L (coneCenter u _) ∧ Function.Injective L := by
  set m := b + u.weight with hm
  set S := dropped u (bottom n) with hS
  set c₀ : Fin n → ℝ := faceCenter S ∅ with hc₀
  have hc₀S : c₀ ∈ permutohedron S := faceCenter_mem (Finset.empty_subset S)
  set x₀ : ConeDirection u (sphereDimension b d e) := coneCenter u _ with hx₀
  have hP : ∀ᶠ w in 𝓝 x₀, w ∈ coneInterior u (sphereDimension b d e) :=
    (isOpen_coneInterior u _).mem_nhds (coneCenter_mem u _)
  obtain ⟨ι, φ, hs, h⟩ := hJ (x := FlowCategory.mk u PUnit.unit)
    (y := FlowCategory.mk (bottom n) PUnit.unit) (FlowCategory.pointSheet (toBottom u))
  replace h := h 0
  have hs0 : ContDiffAt ℝ 1 ι (0, c₀) ∧ ∀ k, ContDiffAt ℝ 1 (φ k) (0, c₀) := hs 0 ⟨c₀, hc₀S⟩
  -- the points of the tube in terms of the smooth extensions
  set a : (Σ i : Fin N, Fin (d i)) → ConeDirection u (sphereDimension b d e) → ℝ :=
    fun k w => ε * (2 * w.2.2 (Fintype.equivFin _ (.inr (.inl k))) - 1) with ha
  set G : ConeDirection u (sphereDimension b d e) → FlowSpace d :=
    fun w => ι (0, c₀ + w.2.1) + ∑ k, a k w • φ k (0, c₀ + w.2.1) with hG
  have htube : ∀ w (hw : w ∈ coneInterior u (sphereDimension b d e)),
      J.tube (cubeHom (toBottom u) ⟨_, add_mem_permutohedron hw⟩)
        (coefficient ε fun j : SphereCoordinate b d e => w.2.2 (Fintype.equivFin _ j)) = G w := by
    intro w hw
    have h1 := h ⟨_, add_mem_permutohedron hw⟩
    rw [FlowFraming.tube]
    refine congrArg₂ (· + ·) h1.1 (Finset.sum_congr rfl fun k _ => ?_)
    exact congrArg₂ (· • ·) rfl (congrFun h1.2.1 k)
  -- the derivative of the points of the tube
  set A : ConeDirection u (sphereDimension b d e) →L[ℝ] ℝ × (Fin n → ℝ) :=
    (0 : ConeDirection u (sphereDimension b d e) →L[ℝ] ℝ).prod
      ((tangent S).subtypeL.comp ((ContinuousLinearMap.fst ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ _ _))) with hA
  set π : SphereCoordinate b d e → ConeDirection u (sphereDimension b d e) →L[ℝ] ℝ := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Fintype.equivFin _ j)).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) with hπ
  set G' : ConeDirection u (sphereDimension b d e) →L[ℝ] FlowSpace d :=
    (fderiv ℝ ι (0, c₀)).comp A +
      ∑ k, ((2 * ε) • π (.inr (.inl k))).smulRight (φ k (0, c₀)) with hG'
  have hGd : HasFDerivAt G G' x₀ := by
    have h1 : HasFDerivAt (fun w : ConeDirection u (sphereDimension b d e) =>
        ((0 : ℝ), c₀ + (w.2.1 : Fin n → ℝ))) A x₀ := by
      have h2 := (A.hasFDerivAt (x := x₀)).const_add ((0 : ℝ), c₀)
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      exact Prod.ext (add_zero _).symm rfl
    have h2 : ∀ f : ℝ × (Fin n → ℝ) → FlowSpace d, ContDiffAt ℝ 1 f (0, c₀) → HasFDerivAt
        (fun w : ConeDirection u (sphereDimension b d e) => f (0, c₀ + w.2.1))
          ((fderiv ℝ f (0, c₀)).comp A) x₀ := fun f hf => by
      have h3 : HasFDerivAt f (fderiv ℝ f (0, c₀)) ((0 : ℝ), c₀ + (x₀.2.1 : Fin n → ℝ)) := by
        rw [show c₀ + (x₀.2.1 : Fin n → ℝ) = c₀ from add_zero c₀]
        exact (hf.differentiableAt (by norm_num)).hasFDerivAt
      exact h3.comp x₀ h1
    have h3 : ∀ k, HasFDerivAt (a k) ((2 * ε) • π (.inr (.inl k))) x₀ := fun k => by
      have h4 := (((2 * ε) • π (.inr (.inl k))).hasFDerivAt (x := x₀)).add_const (-ε)
      refine h4.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      change ε * (2 * π (.inr (.inl k)) w - 1) = 2 * ε * π (.inr (.inl k)) w + -ε
      ring
    have h4 : ∀ k, a k x₀ = 0 := fun k => by
      change ε * (2 * (1 / 2) - 1) = 0
      ring
    refine (h2 ι hs0.1).add ?_
    have h5 := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (h3 k).fun_smul (h2 (φ k) (hs0.2 k))
    refine h5.congr_fderiv (Finset.sum_congr rfl fun k _ => ?_)
    rw [h4, zero_smul, zero_add, show c₀ + (x₀.2.1 : Fin n → ℝ) = c₀ from add_zero c₀]
  -- the coordinates of the embedding
  have hvec : ∀ w (hw : w ∈ coneInterior u (sphereDimension b d e)),
      embedVector (e := e) J ε R w = unitCoordinates R ε m (embed J ε R w.1
        ⟨_, add_mem_permutohedron hw⟩ fun j => w.2.2 (Fintype.equivFin _ j)) := fun w hw =>
    congrArg _ (dif_pos (add_mem_permutohedron hw))
  have hcongr : ∀ {κ : BoxCoordinate (fun i => d i + e i) m}
      {f : ConeDirection u (sphereDimension b d e) → ℝ}
      {f' : ConeDirection u (sphereDimension b d e) →L[ℝ] ℝ}, HasFDerivAt f f' x₀ →
      (∀ w (hw : w ∈ coneInterior u (sphereDimension b d e)), unitCoordinates R ε m (embed J ε R w.1
        ⟨_, add_mem_permutohedron hw⟩ fun j => w.2.2 (Fintype.equivFin _ j)) κ = f w) →
      HasFDerivAt (fun w => embedVector (e := e) J ε R w κ) f' x₀ := fun hf hκ =>
    hf.congr_of_eventuallyEq (hP.mono fun w hw => (congrFun (hvec w hw) _).trans (hκ w hw))
  have hπd : ∀ j, HasFDerivAt (fun w : ConeDirection u (sphereDimension b d e) =>
      w.2.2 (Fintype.equivFin _ j)) (π j) x₀ := fun j => (π j).hasFDerivAt
  have hlt : ∀ (i : Fin N) (hi : (i : ℕ) < b) (hi' : (i : ℕ) < m), HasFDerivAt
      (fun w => embedVector (e := e) J ε R w (.inl ⟨i, hi'⟩)) (π (.inl ⟨i, hi⟩)) x₀ :=
    fun i hi hi' => hcongr (hπd _) fun w hw => by
      change embed J ε R _ _ _ (.inl i) / R = _
      rw [embed_inl_of_lt hi, mul_div_cancel_left₀ _ hR.ne']
  have heq : ∀ (i : Fin N) (hi : (i : ℕ) = b) (hi' : (i : ℕ) < m), HasFDerivAt
      (fun w => embedVector (e := e) J ε R w (.inl ⟨i, hi'⟩))
        ((heights (u = bottom n)).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)) x₀ :=
    fun i hi hi' => hcongr (ContinuousLinearMap.hasFDerivAt _) fun w hw => by
      change embed J ε R _ _ _ (.inl i) / R = _
      rw [embed_inl_of_eq hi, mul_div_cancel_left₀ _ hR.ne']
      rfl
  have hgt : ∀ (i : Fin N) (hi : b < i) (hi' : (i : ℕ) < m), HasFDerivAt
      (fun w => embedVector (e := e) J ε R w (.inl ⟨i, hi'⟩))
        (R⁻¹ • (EuclideanSpace.proj (Sum.inl i : FlowCoordinate d) :
          FlowSpace d →L[ℝ] ℝ).comp G') x₀ :=
    fun i hi hi' => hcongr (((EuclideanSpace.proj (Sum.inl i : FlowCoordinate d) :
      FlowSpace d →L[ℝ] ℝ).hasFDerivAt.comp x₀ hGd).const_smul R⁻¹) fun w hw => by
      change embed J ε R _ _ _ (.inl i) / R = _
      rw [embed_inl_of_gt hi, htube w hw, div_eq_inv_mul]
      rfl
  have hnew : ∀ l : Σ i : Fin N, Fin (e i), HasFDerivAt
      (fun w => embedVector (e := e) J ε R w (.inr ⟨l.1, Fin.natAdd _ l.2⟩))
        (π (.inr (.inr l))) x₀ :=
    fun l => hcongr (hπd _) fun w hw => by
      change (embed J ε R _ _ _ (.inr ⟨l.1, Fin.natAdd _ l.2⟩) / _ + 1) / 2 = _
      rw [embed_new, mul_div_cancel_left₀ _ (size_pos hR hε m l.1).ne']
      ring
  have hold : ∀ k : Σ i : Fin N, Fin (d i), ¬ (b ≤ k.1 ∧ k.1 < m) → HasFDerivAt
      (fun w => embedVector (e := e) J ε R w (.inr ⟨k.1, Fin.castAdd _ k.2⟩))
        (π (.inr (.inl k))) x₀ :=
    fun k hk => hcongr (hπd _) fun w hw => by
      change (embed J ε R _ _ _ (.inr ⟨k.1, Fin.castAdd _ k.2⟩) /
        (if (k.1 : ℕ) < m then R else ε) + 1) / 2 = _
      rw [embed_old]
      by_cases hkb : (k.1 : ℕ) < b
      · rw [if_pos hkb, if_pos (hkb.trans_le (Nat.le_add_right _ _)), mul_div_cancel_left₀ _ hR.ne']
        ring
      · have hkm : ¬ (k.1 : ℕ) < m := fun h => hk ⟨not_lt.1 hkb, h⟩
        rw [if_neg hkb, if_neg hkm, if_neg hkm, coefficient, mul_div_cancel_left₀ _ hε.ne']
        ring
  have hmid : ∀ k : Σ i : Fin N, Fin (d i), b ≤ k.1 → k.1 < m → HasFDerivAt
      (fun w => embedVector (e := e) J ε R w (.inr ⟨k.1, Fin.castAdd _ k.2⟩))
        ((2 * R)⁻¹ • (EuclideanSpace.proj (Sum.inr k : FlowCoordinate d) :
          FlowSpace d →L[ℝ] ℝ).comp G') x₀ :=
    fun k hk hk' => hcongr ((((EuclideanSpace.proj (Sum.inr k : FlowCoordinate d) :
      FlowSpace d →L[ℝ] ℝ).hasFDerivAt.comp x₀ hGd).const_smul (2 * R)⁻¹).add_const (1 / 2))
        fun w hw => by
      change (embed J ε R _ _ _ (.inr ⟨k.1, Fin.castAdd _ k.2⟩) /
        (if (k.1 : ℕ) < m then R else ε) + 1) / 2 = (2 * R)⁻¹ * G w (.inr k) + 1 / 2
      rw [embed_old, if_neg (not_lt.2 hk), if_pos hk', if_pos hk', htube w hw]
      field_simp
  -- the derivative of the points of the tube is zero in the other coordinates
  have hout : ∀ κ : FlowCoordinate d, (∀ p c, J.tube (cubeHom (toBottom u) p) c κ = 0) →
      ∀ w, G' w κ = 0 := fun κ hκ w => by
    have h1 := (EuclideanSpace.proj κ : FlowSpace d →L[ℝ] ℝ).hasFDerivAt.comp x₀ hGd
    have h2 : HasFDerivAt (fun w => G w κ)
        (0 : ConeDirection u (sphereDimension b d e) →L[ℝ] ℝ) x₀ :=
      (hasFDerivAt_const (0 : ℝ) x₀).congr_of_eventuallyEq (hP.mono fun w hw =>
        (congrArg (fun v : FlowSpace d => v κ) (htube w hw)).symm.trans (hκ _ _))
    exact DFunLike.congr_fun (h1.unique h2) w
  choose L hL using show ∀ κ : BoxCoordinate (fun i => d i + e i) m,
    ∃ L : ConeDirection u (sphereDimension b d e) →L[ℝ] ℝ,
      HasFDerivAt (fun w => embedVector (e := e) J ε R w κ) L x₀ by
    rintro (⟨i, hi⟩ | ⟨i, j⟩)
    · rcases lt_trichotomy (i : ℕ) b with h1 | h1 | h1
      · exact ⟨_, hlt i h1 hi⟩
      · exact ⟨_, heq i h1 hi⟩
      · exact ⟨_, hgt i h1 hi⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · by_cases hk : b ≤ i ∧ i < m
        · exact ⟨_, hmid ⟨i, j⟩ hk.1 hk.2⟩
        · exact ⟨_, hold ⟨i, j⟩ hk⟩
      · exact ⟨_, hnew ⟨i, j⟩⟩
  refine ⟨ContinuousLinearMap.pi L, hasFDerivAt_pi.2 hL, ?_⟩
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  replace hw : ∀ κ, L κ w = 0 := congrFun hw
  have key : ∀ {κ f'}, HasFDerivAt (fun w => embedVector (e := e) J ε R w κ) f' x₀ → f' w = 0 :=
    fun {κ f'} hf => by rw [hf.unique (hL κ), hw]
  -- the derivative of the point of the tube is zero
  have hG0 : G' w = 0 := by
    ext κ
    rcases κ with i | k
    · by_cases hi : b < i ∧ i < m
      · have h1 := key (hgt i hi.1 hi.2)
        exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero hR.ne')
      · exact hout _ (fun p c => (isBetween_tube_cubeHom p c).1 i hi) w
    · by_cases hk : b ≤ k.1 ∧ k.1 < m
      · have h1 := key (hmid k hk.1 hk.2)
        exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (mul_ne_zero two_ne_zero hR.ne'))
      · exact hout _ (fun p c => (isBetween_tube_cubeHom p c).2 k hk) w
  have hτ := (h ⟨c₀, hc₀S⟩).2.2.1 w.2.1 w.2.1.2 (fun k => 2 * ε * π (.inr (.inl k)) w) (by
    rw [hG', add_apply, sum_apply] at hG0
    exact hG0)
  refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext hτ.1) (funext fun j => ?_))
  · by_cases hu : u = bottom n
    · exact w.1.2 hu
    · have hw0 : u.weight ≠ 0 := fun h => hu (Cube.eq_zero_of_weight_eq_zero h)
      exact key (heq ⟨b, by omega⟩ rfl (by change b < m; omega))
  · obtain ⟨j, rfl⟩ := (Fintype.equivFin (SphereCoordinate b d e)).surjective j
    rcases j with i | k | l
    · exact key (hlt i.1 i.2 (i.2.trans_le (Nat.le_add_right _ _)))
    · by_cases hk : b ≤ k.1 ∧ k.1 < m
      · have h1 := hτ.2 k (by rw [FlowCategory.level, weight_bottom]; exact hk.1) hk.2
        exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero two_ne_zero hε.ne')
      · exact key (hold k hk)
    · exact key (hnew l)

end StatementNotions.KhovanovFlow
