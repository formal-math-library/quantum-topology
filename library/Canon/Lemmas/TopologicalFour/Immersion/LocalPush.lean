/-
Pushing a sheet which crosses an immersed Whitney disc down past one of its arcs.
-/
import Canon.Lemmas.TopologicalFour.Immersion.LocalMove
import Canon.Lemmas.TopologicalFour.Immersion.StraightenFibre
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Pushing a sheet down across an immersed Whitney disc

Let `Φ` be a local diffeomorphism on an open set of the model, part of an immersed Whitney disc,
and let a map `f` of a
surface lift through `Φ` near a point `a₀` to a germ crossing the bigon transversally at an
interior point, from which the vertical segment to one arc lies in that set.  A motion of `f`,
stationary outside a small neighbourhood of `a₀`, pushes the crossing past this arc: afterwards the lifted part misses the bigon and the other arc's
surface and passes through this arc's surface at exactly two points, transversally, with opposite
signs and joined in the neighbourhood.

## Main results

* `TopologicalFour.Whitney.exists_straightenedLift`: the crossing as a fibre.
* `TopologicalFour.Whitney.exists_pushDownMove_sheet`,
  `TopologicalFour.Whitney.exists_pushDownMove_bowl`: the two moves.
-/

open Set Function Filter Manifold Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace TopologicalFour.Whitney

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} {A : Type*}
  [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {Φ : Space → M} {O : Set Space} {f : A → M} {V : Set A} {l : A → Space} {a₀ : A} {x₀ r₀ : ℝ}

/-- The crossing germ as a fibre: a family supported in the open bigon straightens it, and near
`a₀` the `(u, v)` of the lift are coordinates running over a disc. -/
theorem exists_straightenedLift (hO : IsOpen O) (hV : IsOpen V) (ha₀ : a₀ ∈ V)
    (hint : IA.IsInteriorPoint a₀) (hl : ContMDiffOn IA 𝓘(ℝ, Space) ∞ l V)
    (hr : r₀ < 0) (hb : x₀ ^ 2 - 1 < r₀) (hqO : (((x₀, 0, 0), r₀) : Space) ∈ O)
    (hla₀ : l a₀ = ((x₀, 0, 0), r₀))
    (htr : Bijective fun v => (show Space from mfderiv IA 𝓘(ℝ, Space) l a₀ v).1.2) :
    ∃ (Θ : ℝ → Space → Space) (κ : A → ℝ × ℝ) (κ' : ℝ × ℝ → A) (ρ : ℝ), 0 < ρ ∧
      IsSupportedFamily (O ∩ {z | z.2 < 0 ∧ z.1.1 ^ 2 - 1 < z.2}) Θ ∧
      (∀ t z, (Θ t z).1.2 = 0 ↔ z.1.2 = 0) ∧ κ' 0 = a₀ ∧
      ContinuousOn κ' (closedBall 0 ρ) ∧ κ' '' closedBall 0 ρ ⊆ V ∧
      IsOpen (κ' '' ball 0 ρ) ∧ ContMDiffOn IA 𝓘(ℝ, ℝ × ℝ) ∞ κ (κ' '' ball 0 ρ) ∧
      (∀ w ∈ closedBall 0 ρ, κ (κ' w) = w) ∧
      (∀ a ∈ κ' '' ball 0 ρ, IsLocalDiffeomorphAt IA 𝓘(ℝ, ℝ × ℝ) ∞ κ a) ∧
      (∀ w ∈ closedBall 0 ρ, fibre x₀ r₀ w ∈ O) ∧
      ∀ w ∈ closedBall 0 ρ, Θ 1 (fibre x₀ r₀ w) = l (κ' w) := by
  set π : Space →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ)
  set κ : A → ℝ × ℝ := fun a => π (l a) with hκ
  have hκV : ContMDiffOn IA 𝓘(ℝ, ℝ × ℝ) ∞ κ V := π.contDiff.contMDiff.comp_contMDiffOn hl
  have hld : MDifferentiableAt IA 𝓘(ℝ, Space) l a₀ :=
    (hl.contMDiffAt (hV.mem_nhds ha₀)).mdifferentiableAt (by simp)
  have hκd : mfderiv IA 𝓘(ℝ, ℝ × ℝ) κ a₀ =
      π.comp (show EA →L[ℝ] Space from mfderiv IA 𝓘(ℝ, Space) l a₀) := by
    rw [show κ = π ∘ l from rfl, mfderiv_comp a₀ π.differentiableAt.mdifferentiableAt hld,
      mfderiv_eq_fderiv, π.fderiv]
    rfl
  obtain ⟨e, he₀, he⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (I := IA) (J := 𝓘(ℝ, ℝ × ℝ))
    (n := ∞) (by simp) hint (mem_of_superset (hV.mem_nhds ha₀) fun y hy =>
      hκV.contMDiffAt (hV.mem_nhds hy)) (by rw [hκd]; exact htr)
  have hκa₀ : κ a₀ = 0 := by simp [κ, π, hla₀, Prod.mk_zero_zero]
  have he0 : (0 : ℝ × ℝ) ∈ e.target := by
    rw [← hκa₀, he he₀]
    exact e.map_source he₀
  have hsym0 : e.symm 0 = a₀ := by
    rw [← hκa₀, he he₀]
    exact e.left_inv he₀
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
    e.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hV
  let S : ℝ × ℝ → Space := l ∘ e.symm
  have hSat : ∀ w ∈ e.target ∩ e.symm ⁻¹' V, ContDiffAt ℝ ∞ S w := fun w hw =>
    contMDiffAt_iff_contDiffAt.1 ((hl.contMDiffAt (hV.mem_nhds hw.2)).comp w
      (e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds hw.1)))
  have hmem0 : (0 : ℝ × ℝ) ∈ e.target ∩ e.symm ⁻¹' V := ⟨he0, by
    show e.symm 0 ∈ V
    rw [hsym0]
    exact ha₀⟩
  have hSπ : ∀ w ∈ e.target, (S w).1.2 = w := fun w hw =>
    (he (e.map_target hw)).trans (e.right_inv hw)
  obtain ⟨Θ, hΘ, hkeep, hfib, -⟩ := exists_straightenToFibre (x₀ := x₀) (r₀ := r₀) (S := S)
    (O := O ∩ {z | z.2 < 0 ∧ z.1.1 ^ 2 - 1 < z.2})
    (hO.inter ((isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt (((continuous_fst.comp continuous_fst).pow 2).sub continuous_const)
        continuous_snd)))
    ⟨hqO, hr, hb⟩ (mem_of_superset (hopen.mem_nhds hmem0) hSat)
    (by show l (e.symm 0) = _; rw [hsym0, hla₀]) (by
      have hd : HasFDerivAt (fun w => (S w).1.2) (π.comp (fderiv ℝ S 0)) 0 :=
        π.hasFDerivAt.comp 0 ((hSat 0 hmem0).differentiableAt (by simp)).hasFDerivAt
      have hid : (fun w => (S w).1.2) =ᶠ[𝓝 0] id :=
        mem_of_superset (e.open_target.mem_nhds he0) hSπ
      have e1 : π.comp (fderiv ℝ S 0) = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
        hd.unique ((hasFDerivAt_id 0).congr_of_eventuallyEq hid)
      exact fun v w h => (congr($e1 v)).symm.trans (h.trans congr($e1 w)))
  have hfc : Continuous (fibre x₀ r₀) := by
    unfold fibre
    fun_prop
  obtain ⟨ρ₀, hρ₀, hρ⟩ := Metric.eventually_nhds_iff.1 ((hfib.and (hopen.mem_nhds hmem0)).and
    ((hO.preimage hfc).mem_nhds hqO))
  have hball : ∀ w ∈ closedBall (0 : ℝ × ℝ) (ρ₀ / 2), (Θ 1 (fibre x₀ r₀ (S w).1.2) = S w) ∧
      w ∈ e.target ∩ e.symm ⁻¹' V := fun w hw =>
    (hρ ((mem_closedBall.1 hw).trans_lt (half_lt_self hρ₀))).1
  refine ⟨Θ, κ, e.symm, ρ₀ / 2, half_pos hρ₀, hΘ, hkeep, hsym0, ?_, ?_, ?_, ?_, fun w hw => ?_,
    ?_, fun w hw => (hρ ((mem_closedBall.1 hw).trans_lt (half_lt_self hρ₀))).2, fun w hw => ?_⟩
  · exact e.contMDiffOn_invFun.continuousOn.mono fun w hw => (hball w hw).2.1
  · rintro _ ⟨w, hw, rfl⟩
    exact (hball w hw).2.2
  · exact e.toOpenPartialHomeomorph.isOpen_image_symm_of_subset_target isOpen_ball
      fun w hw => (hball w (ball_subset_closedBall hw)).2.1
  · refine hκV.mono ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (hball w (ball_subset_closedBall hw)).2.2
  · exact hSπ w (hball w hw).2.1
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨e, e.map_target (hball w (ball_subset_closedBall hw)).2.1, he⟩
  · have h := (hball w hw).1
    rwa [hSπ w (hball w hw).2.1] at h

omit [TopologicalSpace M] in
/-- A family supported in the open bigon which keeps its plane keeps the closed bigon. -/
theorem notMem_bigon_of_keep {Θ : ℝ → Space → Space}
    (hΘ : IsSupportedFamily (O ∩ {z | z.2 < 0 ∧ z.1.1 ^ 2 - 1 < z.2}) Θ)
    (hkeep : ∀ t z, (Θ t z).1.2 = 0 ↔ z.1.2 = 0) {z : Space} (hz : z ∉ bigon) :
    Θ 1 z ∉ bigon := by
  intro hmem
  by_cases hzO : z ∈ O ∩ {z | z.2 < 0 ∧ z.1.1 ^ 2 - 1 < z.2}
  · exact hz ⟨(hkeep 1 z).1 hmem.1, hzO.2.2.le, hzO.2.1.le⟩
  · rw [hΘ.eq_of_notMem 1 hzO] at hmem
    exact hz hmem

variable [T2Space A]

omit [FiniteDimensional ℝ EA] [IsManifold IA ∞ A] in
/-- **The move of a straightened crossing** by a family supported over the disc of the `(u, v)`. -/
theorem exists_fibreMove (hΦ : ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, Space) I ∞ Φ z)
    (hf : ContMDiff IA I ∞ f) (hfl : EqOn f (Φ ∘ l) V)
    {Θ : ℝ → Space → Space} (hΘ : IsSupportedFamily O Θ) {κ : A → ℝ × ℝ} {κ' : ℝ × ℝ → A} {ρ : ℝ}
    (hκ'c : ContinuousOn κ' (closedBall 0 ρ)) (hκ'V : κ' '' closedBall 0 ρ ⊆ V)
    (hκ'o : IsOpen (κ' '' ball 0 ρ)) (hκ : ContMDiffOn IA 𝓘(ℝ, ℝ × ℝ) ∞ κ (κ' '' ball 0 ρ))
    (hκκ' : ∀ w ∈ closedBall 0 ρ, κ (κ' w) = w)
    (hfib : ∀ w ∈ closedBall 0 ρ, Θ 1 (fibre x₀ r₀ w) = l (κ' w))
    (hfibO : ∀ w ∈ ball 0 ρ, fibre x₀ r₀ w ∈ O) {R : ℝ → Space → Space}
    (hR : IsSupportedFamily (O ∩ {z | z.1.2 ∈ ball 0 ρ}) R) :
    ∃ G : ℝ → A → M, ContMDiff (𝓘(ℝ, ℝ).prod IA) I ∞ (fun p : ℝ × A => G p.1 p.2) ∧
      (∀ a, G 0 a = f a) ∧ (∀ t, ∀ a ∉ κ' '' ball 0 ρ, G t a = f a) ∧
      (∃ C, IsClosed C ∧ C ⊆ κ' '' ball 0 ρ ∧ ∀ t, ∀ a ∉ C, G t a = f a) ∧
      (∀ t a, Injective (mfderiv IA I f a) → Injective (mfderiv IA I (G t) a)) ∧
      (∀ t a, ∀ x ∉ Φ '' O, (G t a = x ↔ f a = x)) ∧
      ∀ t, ∀ a ∈ κ' '' ball 0 ρ, G t a = Φ (Θ 1 (R t (fibre x₀ r₀ (κ a)))) := by
  set U := κ' '' ball 0 ρ with hU
  have hin : ∀ a ∈ U, ∃ w ∈ ball (0 : ℝ × ℝ) ρ, κ' w = a ∧ κ a = w := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl, hκκ' w (ball_subset_closedBall hw)⟩
  have hD : IsLocalDiffeomorph 𝓘(ℝ, Space) 𝓘(ℝ, Space) ∞ (Θ 1) := fun z =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => (hΘ.contDiff 1).contMDiff.contMDiffAt)
      (by rw [mfderiv_eq_fderiv]; exact hΘ.bijective_fderiv 1 z)
  have hΦD : ∀ z ∈ O ∩ {z : Space | z.1.2 ∈ ball 0 ρ},
      IsLocalDiffeomorphAt 𝓘(ℝ, Space) I ∞ (Φ ∘ Θ 1) z := fun z hz =>
    IsLocalDiffeomorphAt.comp I M (hD z) (hΦ _ (hΘ.mapsTo 1 hz.1))
  obtain ⟨G, hsmooth, h0, hGin, hGout, hstat, hinj, hpre⟩ :=
    exists_moveThroughLift hΦD hf (U := U) hκ'o (l := fun a => fibre x₀ r₀ (κ a))
      (by
        have : ContDiff ℝ ∞ (fibre x₀ r₀) := by
          unfold fibre
          fun_prop
        exact this.contMDiff.comp_contMDiffOn hκ)
      (fun a ha => by
        obtain ⟨w, hw, -, hκa⟩ := hin a ha
        show fibre x₀ r₀ (κ a) ∈ _
        rw [hκa]
        exact ⟨hfibO w hw, hw⟩)
      (fun a ha => by
        obtain ⟨w, hw, hκ'a, hκa⟩ := hin a ha
        simp only [Function.comp_apply, hκa]
        rw [hfib w (ball_subset_closedBall hw), hκ'a]
        exact hfl (hκ'V ⟨w, ball_subset_closedBall hw, hκ'a⟩))
      (fun K hK hKc => by
        have hfc : Continuous (fibre x₀ r₀) := by
          unfold fibre
          fun_prop
        have hP : IsCompact (closedBall (0 : ℝ × ℝ) ρ ∩ fibre x₀ r₀ ⁻¹' K) :=
          (isCompact_closedBall _ _).inter_right (hKc.isClosed.preimage hfc)
        have heq : U ∩ (fun a => fibre x₀ r₀ (κ a)) ⁻¹' K =
            κ' '' (closedBall 0 ρ ∩ fibre x₀ r₀ ⁻¹' K) := by
          ext a
          constructor
          · rintro ⟨ha, haK⟩
            obtain ⟨w, hw, hκ'a, hκa⟩ := hin a ha
            exact ⟨w, ⟨ball_subset_closedBall hw, by simpa [hκa] using haK⟩, hκ'a⟩
          · rintro ⟨w, ⟨hw, hwK⟩, rfl⟩
            refine ⟨⟨w, (hK hwK).2, rfl⟩, ?_⟩
            simpa [hκκ' w hw] using hwK
        rw [heq]
        exact (hP.image_of_continuousOn (hκ'c.mono inter_subset_left)).isClosed)
      hR
  refine ⟨G, hsmooth, h0, hGout, hstat, hinj, fun t a x hx => hpre t a x fun h => hx ?_,
    fun t a ha => hGin t a ha⟩
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨_, hΘ.mapsTo 1 hz.1, rfl⟩

/-- The common part of the two push downs: the crossing is straightened, then the family given by
`hmodel` moves the fibre.  Outside the open bigon the moved lift is the moved fibre. -/
theorem exists_pushMove (hO : IsOpen O) (hq : (((x₀, 0, 0), r₀) : Space) ∈ O)
    (hΦ : ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, Space) I ∞ Φ z) (hf : ContMDiff IA I ∞ f)
    (hV : IsOpen V) (ha₀ : a₀ ∈ V) (hint : IA.IsInteriorPoint a₀)
    (hl : ContMDiffOn IA 𝓘(ℝ, Space) ∞ l V) (hfl : EqOn f (Φ ∘ l) V)
    (hr : r₀ < 0) (hb : x₀ ^ 2 - 1 < r₀) (hla₀ : l a₀ = ((x₀, 0, 0), r₀))
    (htr : Bijective fun v => (show Space from mfderiv IA 𝓘(ℝ, Space) l a₀ v).1.2)
    {J : Set ℝ} (hJ : ∀ r ∈ J, (((x₀, 0, 0), r) : Space) ∈ O) {P : (ℝ × ℝ → ℝ) → Prop}
    (hmodel : ∀ O' : Set Space, IsOpen O' → (∀ r ∈ J, (((x₀, 0, 0), r) : Space) ∈ O') →
      ∃ (R : ℝ → Space → Space) (h : ℝ × ℝ → ℝ), IsSupportedFamily O' R ∧ ContDiff ℝ ∞ h ∧
        (∀ w, ∀ᶠ w' in 𝓝 w, R 1 (fibre x₀ r₀ w') = movedFibre x₀ r₀ h w') ∧ P h) :
    ∃ (G : ℝ → A → M) (U : Set A) (L : A → Space) (κ : A → ℝ × ℝ) (h : ℝ × ℝ → ℝ),
      P h ∧ ContDiff ℝ ∞ h ∧ IsOpen U ∧ a₀ ∈ U ∧ U ⊆ V ∧ IsPreconnected U ∧
      ContMDiff (𝓘(ℝ, ℝ).prod IA) I ∞ (fun p : ℝ × A => G p.1 p.2) ∧
      (∀ a, G 0 a = f a) ∧ (∀ t, ∀ a ∉ U, G t a = f a) ∧
      (∃ C, IsClosed C ∧ C ⊆ U ∧ ∀ t, ∀ a ∉ C, G t a = f a) ∧
      (∀ t a, Injective (mfderiv IA I f a) → Injective (mfderiv IA I (G t) a)) ∧
      (∀ t a, ∀ x ∉ Φ '' O, (G t a = x ↔ f a = x)) ∧
      (∀ a ∈ U, IsLocalDiffeomorphAt IA 𝓘(ℝ, ℝ × ℝ) ∞ κ a) ∧ InjOn κ U ∧
      (∀ w, h w ≠ 0 → w ∈ κ '' U) ∧
      (∀ a ∈ U, G 1 a = Φ (L a) ∧ L a ∈ O ∧
        (movedFibre x₀ r₀ h (κ a) ∉ bigon → L a ∉ bigon)) ∧
      (∀ (T : Set Space), Disjoint T {z | z.2 < 0 ∧ z.1.1 ^ 2 - 1 < z.2} →
        ∀ a ∈ U, L a ∈ T ↔ movedFibre x₀ r₀ h (κ a) ∈ T) ∧
      ∀ a ∈ U, movedFibre x₀ r₀ h (κ a) ∉ {z | z.2 < 0 ∧ z.1.1 ^ 2 - 1 < z.2} →
        L =ᶠ[𝓝 a] fun a' => movedFibre x₀ r₀ h (κ a') := by
  obtain ⟨Θ, κ, κ', ρ, hρ, hΘ, hkeep, hκ'0, hκ'c, hκ'V, hκ'o, hκ, hκκ', hκd, hfibO, hfib⟩ :=
    exists_straightenedLift hO hV ha₀ hint hl hr hb hq hla₀ htr
  have hfc : Continuous fun z : Space => z.1.2 := continuous_snd.comp continuous_fst
  obtain ⟨R, h, hR, hh, hgerm, hP⟩ := hmodel (O ∩ {z | z.1.2 ∈ ball 0 ρ})
    (hO.inter (isOpen_ball.preimage hfc))
    fun r hrJ => ⟨hJ r hrJ, mem_ball_self hρ⟩
  have hΘO : IsSupportedFamily O Θ := hΘ.mono inter_subset_left
  obtain ⟨G, hsmooth, h0, hGout, hstat, hinj, hpre, hGin⟩ :=
    exists_fibreMove hΦ hf hfl hΘO hκ'c hκ'V hκ'o hκ hκκ' hfib
      (fun w hw => hfibO w (ball_subset_closedBall hw)) hR
  have hR1 : ∀ w, R 1 (fibre x₀ r₀ w) = movedFibre x₀ r₀ h w := fun w => (hgerm w).self_of_nhds
  set U := κ' '' ball 0 ρ with hU
  let L : A → Space := fun a => Θ 1 (movedFibre x₀ r₀ h (κ a))
  have hκU : ∀ a ∈ U, κ a ∈ ball 0 ρ ∧ κ' (κ a) = a := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hκκ' w (ball_subset_closedBall hw)]
    exact ⟨hw, rfl⟩
  refine ⟨G, U, L, κ, h, hP, hh, hκ'o, ⟨0, mem_ball_self hρ, hκ'0⟩,
    (image_mono ball_subset_closedBall).trans hκ'V,
    (convex_ball 0 ρ).isPreconnected.image κ' (hκ'c.mono ball_subset_closedBall),
    hsmooth, h0, hGout, hstat, hinj, hpre, hκd, fun a ha b hb' e => ?_, fun w hw => ?_,
    fun a ha => ⟨by rw [hGin 1 a ha, hR1], ?_, ?_⟩, fun T hT a _ => ⟨fun hmem => ?_,
      fun hmem => ?_⟩, fun a ha hout => ?_⟩
  · rw [← (hκU a ha).2, ← (hκU b hb').2, e]
  · by_cases hball : w ∈ ball (0 : ℝ × ℝ) ρ
    · exact ⟨κ' w, mem_image_of_mem κ' hball, hκκ' w (ball_subset_closedBall hball)⟩
    · refine absurd ?_ hw
      have hout : fibre x₀ r₀ w ∉ O ∩ {z : Space | z.1.2 ∈ ball 0 ρ} := fun hmem => hball hmem.2
      have e := congrArg Prod.snd ((hR.eq_of_notMem 1 hout).symm.trans (hR1 w))
      simpa [fibre, movedFibre] using e
  · show Θ 1 (movedFibre x₀ r₀ h (κ a)) ∈ O
    rw [← hR1]
    exact hΘO.mapsTo 1 (hR.mapsTo 1 ⟨hfibO _ (ball_subset_closedBall (hκU a ha).1), (hκU a ha).1⟩).1
  · exact fun hz => notMem_bigon_of_keep hΘ hkeep hz
  · -- outside the open bigon `Θ 1` is the identity
    have hnot : L a ∉ O ∩ {z : Space | z.2 < 0 ∧ z.1.1 ^ 2 - 1 < z.2} := fun h' =>
      disjoint_left.1 hT hmem h'.2
    have : movedFibre x₀ r₀ h (κ a) ∉ O ∩ {z : Space | z.2 < 0 ∧ z.1.1 ^ 2 - 1 < z.2} :=
      fun h' => hnot (hΘ.mapsTo 1 h')
    rwa [← hΘ.eq_of_notMem 1 this]
  · show Θ 1 (movedFibre x₀ r₀ h (κ a)) ∈ T
    rwa [hΘ.eq_of_notMem 1 fun h' => disjoint_left.1 hT hmem h'.2]
  · obtain ⟨-, -, -, C, hC, hCO, hid⟩ := id hΘ
    have hcont : ContinuousAt (fun a' => movedFibre x₀ r₀ h (κ a')) a := by
      have h1 : Continuous (movedFibre x₀ r₀ h) := by
        unfold movedFibre
        have := hh.continuous
        fun_prop
      exact h1.continuousAt.comp (hκd a ha).contMDiffAt.continuousAt
    filter_upwards [hcont.preimage_mem_nhds (hC.isClosed.isOpen_compl.mem_nhds
      fun h' => hout (hCO h').2)] with a' ha'
    exact hid 1 _ ha'

/-- **Push down past the sheet across an immersed Whitney disc.**  The lifted crossing is pushed
past the sheet: afterwards its lift misses the bigon and the bowl and passes through the sheet
exactly at two points of the neighbourhood, over `(x₀, ± ξ)`, transversally and with opposite
signs in the model. -/
theorem exists_pushDownMove_sheet (hO : IsOpen O)
    (hseg : ∀ r ∈ Icc r₀ 0, (((x₀, 0, 0), r) : Space) ∈ O)
    (hΦ : ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, Space) I ∞ Φ z) (hf : ContMDiff IA I ∞ f)
    (hV : IsOpen V) (ha₀ : a₀ ∈ V) (hint : IA.IsInteriorPoint a₀)
    (hl : ContMDiffOn IA 𝓘(ℝ, Space) ∞ l V) (hfl : EqOn f (Φ ∘ l) V)
    (hr : r₀ < 0) (hb : x₀ ^ 2 - 1 < r₀) (hla₀ : l a₀ = ((x₀, 0, 0), r₀))
    (htr : Bijective fun v => (show Space from mfderiv IA 𝓘(ℝ, Space) l a₀ v).1.2) :
    ∃ (G : ℝ → A → M) (U : Set A) (L : A → Space) (κ : A → ℝ × ℝ) (h : ℝ × ℝ → ℝ) (ξ : ℝ)
        (a₁ a₂ : A),
      IsOpen U ∧ a₀ ∈ U ∧ U ⊆ V ∧ IsPreconnected U ∧
      ContMDiff (𝓘(ℝ, ℝ).prod IA) I ∞ (fun p : ℝ × A => G p.1 p.2) ∧
      (∀ a, G 0 a = f a) ∧ (∀ t, ∀ a ∉ U, G t a = f a) ∧
      (∃ C, IsClosed C ∧ C ⊆ U ∧ ∀ t, ∀ a ∉ C, G t a = f a) ∧
      (∀ t a, Injective (mfderiv IA I f a) → Injective (mfderiv IA I (G t) a)) ∧
      (∀ t a, ∀ x ∉ Φ '' O, (G t a = x ↔ f a = x)) ∧
      (∀ a ∈ U, IsLocalDiffeomorphAt IA 𝓘(ℝ, ℝ × ℝ) ∞ κ a) ∧ ContDiff ℝ ∞ h ∧
      (∀ a ∈ U, G 1 a = Φ (L a) ∧ L a ∈ O ∧ L a ∉ bigon ∧ L a ∉ range (bowl (-1)) ∧
        (L a ∈ range sheet ↔ a = a₁ ∨ a = a₂)) ∧
      a₁ ∈ U ∧ a₂ ∈ U ∧ a₁ ≠ a₂ ∧ κ a₁ = (ξ, 0) ∧ κ a₂ = (-ξ, 0) ∧
      L a₁ = sheet (x₀, ξ) ∧ L a₂ = sheet (x₀, -ξ) ∧
      (∀ a, a = a₁ ∨ a = a₂ → L =ᶠ[𝓝 a] fun a' => movedFibre x₀ r₀ h (κ a')) ∧
      (∀ w s, movedFibre x₀ r₀ h w = sheet s →
        Surjective ((fderiv ℝ (movedFibre x₀ r₀ h) w).coprod (fderiv ℝ sheet s))) ∧
      ∀ e : Space ≃ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ),
        LinearMap.det (((fderiv ℝ (movedFibre x₀ r₀ h) (ξ, 0)).coprod
            (fderiv ℝ sheet (x₀, ξ))).toLinearMap ∘ₗ e.toLinearMap) *
          LinearMap.det (((fderiv ℝ (movedFibre x₀ r₀ h) (-ξ, 0)).coprod
            (fderiv ℝ sheet (x₀, -ξ))).toLinearMap ∘ₗ e.toLinearMap) < 0 := by
  obtain ⟨G, U, L, κ, h, ⟨ξ, hξ, hbig, hbowl, hiff, htrans, hsign⟩, hh, hU, ha₀U, hUV, hUc,
      hsmooth, h0, hGout, hstat, hinj, hpre, hκd, hκi, hrange, hL, hT, hgerm⟩ :=
    exists_pushMove hO (hseg r₀ (left_mem_Icc.2 hr.le)) hΦ hf hV ha₀ hint hl hfl hr hb hla₀ htr
      (J := Icc r₀ 0) hseg (P := fun h => ∃ ξ, 0 < ξ ∧
        (∀ w, movedFibre x₀ r₀ h w ∉ bigon) ∧ (∀ w b, movedFibre x₀ r₀ h w ≠ bowl (-1) b) ∧
        (∀ w s, movedFibre x₀ r₀ h w = sheet s ↔
          (w = (ξ, 0) ∧ s = (x₀, ξ)) ∨ (w = (-ξ, 0) ∧ s = (x₀, -ξ))) ∧
        (∀ w s, movedFibre x₀ r₀ h w = sheet s →
          Surjective ((fderiv ℝ (movedFibre x₀ r₀ h) w).coprod (fderiv ℝ sheet s))) ∧
        ∀ e : Space ≃ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ),
          LinearMap.det (((fderiv ℝ (movedFibre x₀ r₀ h) (ξ, 0)).coprod
              (fderiv ℝ sheet (x₀, ξ))).toLinearMap ∘ₗ e.toLinearMap) *
            LinearMap.det (((fderiv ℝ (movedFibre x₀ r₀ h) (-ξ, 0)).coprod
              (fderiv ℝ sheet (x₀, -ξ))).toLinearMap ∘ₗ e.toLinearMap) < 0)
      fun O' hO' hJ => by
        obtain ⟨R, h, ξ, h1, h2, h3, h4, h5⟩ := exists_pushDown_sheet hO' hr hb hJ
        exact ⟨R, h, h1, h2, h4, ξ, h3, h5⟩
  have hTsheet : Disjoint (range sheet) {z : Space | z.2 < 0 ∧ z.1.1 ^ 2 - 1 < z.2} :=
    disjoint_left.2 fun _ ⟨s, hs⟩ hz => by
      rw [← hs] at hz
      exact lt_irrefl (0 : ℝ) hz.1
  have hTbowl : Disjoint (range (bowl (-1))) {z : Space | z.2 < 0 ∧ z.1.1 ^ 2 - 1 < z.2} :=
    disjoint_left.2 fun _ ⟨b, hb'⟩ hz => by
      rw [← hb'] at hz
      have h2 : b.1 ^ 2 - 1 < b.1 ^ 2 + -1 := hz.2
      linarith
  have hm : ∀ p : ℝ × ℝ, (p = (ξ, 0) ∨ p = (-ξ, 0)) →
      movedFibre x₀ r₀ h p = sheet (x₀, p.1) := fun p hp => (hiff p _).2 (by
    rcases hp with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩)
  have hne : ∀ p : ℝ × ℝ, (p = (ξ, 0) ∨ p = (-ξ, 0)) → h p ≠ 0 := fun p hp h0' => by
    have h4 : r₀ + h p = 0 := congrArg Prod.snd (hm p hp)
    linarith
  obtain ⟨a₁, ha₁, hκ₁⟩ := hrange (ξ, 0) (hne _ (Or.inl rfl))
  obtain ⟨a₂, ha₂, hκ₂⟩ := hrange (-ξ, 0) (hne _ (Or.inr rfl))
  have hLs : ∀ a ∈ U, L a ∈ range sheet ↔ a = a₁ ∨ a = a₂ := fun a ha => by
    rw [hT _ hTsheet a ha]
    refine ⟨fun ⟨s, hs⟩ => ?_, fun hcase => ?_⟩
    · rcases (hiff _ s).1 hs.symm with ⟨e, -⟩ | ⟨e, -⟩
      · exact Or.inl (hκi ha ha₁ (e.trans hκ₁.symm))
      · exact Or.inr (hκi ha ha₂ (e.trans hκ₂.symm))
    · rcases hcase with rfl | rfl
      · exact ⟨_, (hm _ (Or.inl hκ₁)).symm⟩
      · exact ⟨_, (hm _ (Or.inr hκ₂)).symm⟩
  have hgerm' : ∀ a, a = a₁ ∨ a = a₂ → L =ᶠ[𝓝 a] fun a' => movedFibre x₀ r₀ h (κ a') := by
    rintro a (rfl | rfl)
    · exact hgerm _ ha₁ (fun hz => disjoint_left.1 hTsheet ⟨_, (hm _ (Or.inl hκ₁)).symm⟩ hz)
    · exact hgerm _ ha₂ (fun hz => disjoint_left.1 hTsheet ⟨_, (hm _ (Or.inr hκ₂)).symm⟩ hz)
  refine ⟨G, U, L, κ, h, ξ, a₁, a₂, hU, ha₀U, hUV, hUc, hsmooth, h0, hGout, hstat, hinj, hpre, hκd,
    hh, fun a ha => ⟨(hL a ha).1, (hL a ha).2.1, (hL a ha).2.2 (hbig _), ?_, hLs a ha⟩, ha₁, ha₂,
    ?_, hκ₁, hκ₂, ?_, ?_, hgerm', htrans, hsign⟩
  · rw [hT _ hTbowl a ha]
    rintro ⟨b, hb'⟩
    exact hbowl _ b hb'.symm
  · intro e
    rw [e] at hκ₁
    have : (-ξ : ℝ) = ξ := congrArg Prod.fst (hκ₂.symm.trans hκ₁)
    linarith
  · have e1 : L a₁ = movedFibre x₀ r₀ h (κ a₁) := (hgerm' a₁ (Or.inl rfl)).self_of_nhds
    rw [e1, hκ₁, hm _ (Or.inl rfl)]
  · have e1 : L a₂ = movedFibre x₀ r₀ h (κ a₂) := (hgerm' a₂ (Or.inr rfl)).self_of_nhds
    rw [e1, hκ₂, hm _ (Or.inr rfl)]

/-- **Push down past the bowl across an immersed Whitney disc.**  The lifted crossing is pushed
past the bowl at level `-1`: afterwards its lift misses the bigon and the sheet and passes through
the bowl exactly at two points of the neighbourhood, over `(x₀, ± ξ)`, transversally and with
opposite signs in the model. -/
theorem exists_pushDownMove_bowl (hO : IsOpen O)
    (hseg : ∀ r ∈ Icc (x₀ ^ 2 - 1) r₀, (((x₀, 0, 0), r) : Space) ∈ O)
    (hΦ : ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, Space) I ∞ Φ z) (hf : ContMDiff IA I ∞ f)
    (hV : IsOpen V) (ha₀ : a₀ ∈ V) (hint : IA.IsInteriorPoint a₀)
    (hl : ContMDiffOn IA 𝓘(ℝ, Space) ∞ l V) (hfl : EqOn f (Φ ∘ l) V)
    (hr : r₀ < 0) (hb : x₀ ^ 2 - 1 < r₀) (hla₀ : l a₀ = ((x₀, 0, 0), r₀))
    (htr : Bijective fun v => (show Space from mfderiv IA 𝓘(ℝ, Space) l a₀ v).1.2) :
    ∃ (G : ℝ → A → M) (U : Set A) (L : A → Space) (κ : A → ℝ × ℝ) (h : ℝ × ℝ → ℝ) (ξ : ℝ)
        (a₁ a₂ : A),
      IsOpen U ∧ a₀ ∈ U ∧ U ⊆ V ∧ IsPreconnected U ∧
      ContMDiff (𝓘(ℝ, ℝ).prod IA) I ∞ (fun p : ℝ × A => G p.1 p.2) ∧
      (∀ a, G 0 a = f a) ∧ (∀ t, ∀ a ∉ U, G t a = f a) ∧
      (∃ C, IsClosed C ∧ C ⊆ U ∧ ∀ t, ∀ a ∉ C, G t a = f a) ∧
      (∀ t a, Injective (mfderiv IA I f a) → Injective (mfderiv IA I (G t) a)) ∧
      (∀ t a, ∀ x ∉ Φ '' O, (G t a = x ↔ f a = x)) ∧
      (∀ a ∈ U, IsLocalDiffeomorphAt IA 𝓘(ℝ, ℝ × ℝ) ∞ κ a) ∧ ContDiff ℝ ∞ h ∧
      (∀ a ∈ U, G 1 a = Φ (L a) ∧ L a ∈ O ∧ L a ∉ bigon ∧ L a ∉ range sheet ∧
        (L a ∈ range (bowl (-1)) ↔ a = a₁ ∨ a = a₂)) ∧
      a₁ ∈ U ∧ a₂ ∈ U ∧ a₁ ≠ a₂ ∧ κ a₁ = (0, ξ) ∧ κ a₂ = (0, -ξ) ∧
      L a₁ = bowl (-1) (x₀, ξ) ∧ L a₂ = bowl (-1) (x₀, -ξ) ∧
      (∀ a, a = a₁ ∨ a = a₂ → L =ᶠ[𝓝 a] fun a' => movedFibre x₀ r₀ h (κ a')) ∧
      (∀ w b, movedFibre x₀ r₀ h w = bowl (-1) b →
        Surjective ((fderiv ℝ (movedFibre x₀ r₀ h) w).coprod (fderiv ℝ (bowl (-1)) b))) ∧
      ∀ e : Space ≃ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ),
        LinearMap.det (((fderiv ℝ (movedFibre x₀ r₀ h) (0, ξ)).coprod
            (fderiv ℝ (bowl (-1)) (x₀, ξ))).toLinearMap ∘ₗ e.toLinearMap) *
          LinearMap.det (((fderiv ℝ (movedFibre x₀ r₀ h) (0, -ξ)).coprod
            (fderiv ℝ (bowl (-1)) (x₀, -ξ))).toLinearMap ∘ₗ e.toLinearMap) < 0 := by
  obtain ⟨G, U, L, κ, h, ⟨ξ, hξ, hbig, hsheet, hiff, htrans, hsign⟩, hh, hU, ha₀U, hUV, hUc,
      hsmooth, h0, hGout, hstat, hinj, hpre, hκd, hκi, hrange, hL, hT, hgerm⟩ :=
    exists_pushMove hO (hseg r₀ (right_mem_Icc.2 hb.le)) hΦ hf hV ha₀ hint hl hfl hr hb hla₀ htr
      (J := Icc (x₀ ^ 2 - 1) r₀) hseg (P := fun h => ∃ ξ, 0 < ξ ∧
        (∀ w, movedFibre x₀ r₀ h w ∉ bigon) ∧ (∀ w s, movedFibre x₀ r₀ h w ≠ sheet s) ∧
        (∀ w b, movedFibre x₀ r₀ h w = bowl (-1) b ↔
          (w = (0, ξ) ∧ b = (x₀, ξ)) ∨ (w = (0, -ξ) ∧ b = (x₀, -ξ))) ∧
        (∀ w b, movedFibre x₀ r₀ h w = bowl (-1) b →
          Surjective ((fderiv ℝ (movedFibre x₀ r₀ h) w).coprod (fderiv ℝ (bowl (-1)) b))) ∧
        ∀ e : Space ≃ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ),
          LinearMap.det (((fderiv ℝ (movedFibre x₀ r₀ h) (0, ξ)).coprod
              (fderiv ℝ (bowl (-1)) (x₀, ξ))).toLinearMap ∘ₗ e.toLinearMap) *
            LinearMap.det (((fderiv ℝ (movedFibre x₀ r₀ h) (0, -ξ)).coprod
              (fderiv ℝ (bowl (-1)) (x₀, -ξ))).toLinearMap ∘ₗ e.toLinearMap) < 0)
      fun O' hO' hJ => by
        obtain ⟨R, h, ξ, h1, h2, h3, h4, h5⟩ := exists_pushDown_bowl hO' hr hb hJ
        exact ⟨R, h, h1, h2, h4, ξ, h3, h5⟩
  have hTsheet : Disjoint (range sheet) {z : Space | z.2 < 0 ∧ z.1.1 ^ 2 - 1 < z.2} :=
    disjoint_left.2 fun _ ⟨s, hs⟩ hz => by
      rw [← hs] at hz
      exact lt_irrefl (0 : ℝ) hz.1
  have hTbowl : Disjoint (range (bowl (-1))) {z : Space | z.2 < 0 ∧ z.1.1 ^ 2 - 1 < z.2} :=
    disjoint_left.2 fun _ ⟨b, hb'⟩ hz => by
      rw [← hb'] at hz
      have h2 : b.1 ^ 2 - 1 < b.1 ^ 2 + -1 := hz.2
      linarith
  have hm : ∀ p : ℝ × ℝ, (p = (0, ξ) ∨ p = (0, -ξ)) →
      movedFibre x₀ r₀ h p = bowl (-1) (x₀, p.2) := fun p hp => (hiff p _).2 (by
    rcases hp with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩)
  have hne : ∀ p : ℝ × ℝ, (p = (0, ξ) ∨ p = (0, -ξ)) → h p ≠ 0 := fun p hp h0' => by
    have h4 : r₀ + h p = x₀ ^ 2 + -1 := congrArg Prod.snd (hm p hp)
    linarith
  obtain ⟨a₁, ha₁, hκ₁⟩ := hrange (0, ξ) (hne _ (Or.inl rfl))
  obtain ⟨a₂, ha₂, hκ₂⟩ := hrange (0, -ξ) (hne _ (Or.inr rfl))
  have hLb : ∀ a ∈ U, L a ∈ range (bowl (-1)) ↔ a = a₁ ∨ a = a₂ := fun a ha => by
    rw [hT _ hTbowl a ha]
    refine ⟨fun ⟨b, hb'⟩ => ?_, fun hcase => ?_⟩
    · rcases (hiff _ b).1 hb'.symm with ⟨e, -⟩ | ⟨e, -⟩
      · exact Or.inl (hκi ha ha₁ (e.trans hκ₁.symm))
      · exact Or.inr (hκi ha ha₂ (e.trans hκ₂.symm))
    · rcases hcase with rfl | rfl
      · exact ⟨_, (hm _ (Or.inl hκ₁)).symm⟩
      · exact ⟨_, (hm _ (Or.inr hκ₂)).symm⟩
  have hgerm' : ∀ a, a = a₁ ∨ a = a₂ → L =ᶠ[𝓝 a] fun a' => movedFibre x₀ r₀ h (κ a') := by
    rintro a (rfl | rfl)
    · exact hgerm _ ha₁ (fun hz => disjoint_left.1 hTbowl ⟨_, (hm _ (Or.inl hκ₁)).symm⟩ hz)
    · exact hgerm _ ha₂ (fun hz => disjoint_left.1 hTbowl ⟨_, (hm _ (Or.inr hκ₂)).symm⟩ hz)
  refine ⟨G, U, L, κ, h, ξ, a₁, a₂, hU, ha₀U, hUV, hUc, hsmooth, h0, hGout, hstat, hinj, hpre, hκd,
    hh, fun a ha => ⟨(hL a ha).1, (hL a ha).2.1, (hL a ha).2.2 (hbig _), ?_, hLb a ha⟩, ha₁, ha₂,
    ?_, hκ₁, hκ₂, ?_, ?_, hgerm', htrans, hsign⟩
  · rw [hT _ hTsheet a ha]
    rintro ⟨s, hs⟩
    exact hsheet _ s hs.symm
  · intro e
    rw [e] at hκ₁
    have : (-ξ : ℝ) = ξ := congrArg Prod.snd (hκ₂.symm.trans hκ₁)
    linarith
  · have e1 : L a₁ = movedFibre x₀ r₀ h (κ a₁) := (hgerm' a₁ (Or.inl rfl)).self_of_nhds
    rw [e1, hκ₁, hm _ (Or.inl rfl)]
  · have e1 : L a₂ = movedFibre x₀ r₀ h (κ a₂) := (hgerm' a₂ (Or.inr rfl)).self_of_nhds
    rw [e1, hκ₂, hm _ (Or.inr rfl)]

end TopologicalFour.Whitney
