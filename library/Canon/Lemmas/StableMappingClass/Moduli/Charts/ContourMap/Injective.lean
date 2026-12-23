/-
The contour map of a family of covers is injective to first order in the extra parameters.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.ContourMap.Values
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Infinitesimal

/-!
# The contour map is injective to first order along the extra parameters

At the model curve of the origin the members of a family of covers are functions on the curve
itself. Their variation in a direction of the extra parameters is holomorphic off the poles of the
cover, has at most double poles there, and vanishes at the critical points, branches and marks
where the derivative of the contour map kills the direction. So it is zero, and so is the
direction.

## Main definitions

* `CoverDiscs.variation`: the derivative of the members at the origin in a direction.

## Main results

* `CoverDiscs.Normalises.isGenericCover`.
* `CoverDiscs.IsCoverFamily.injective_fderiv_contourParam`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {V : Type}
  {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ} {pole : P → V → C.carrier}
  {G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ}
  {O : Set (Param F.crit C.nodes n × V)}

/-- A branch is the centre of its disc. -/
theorem center_of_mem_branchSet {x : C.carrier} (hx : x ∈ C.branchSet) :
    ∃ p : Fin C.nodes × Bool, x = F.center (.inl (.inr p)) := by
  rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩
  exacts [⟨(k, false), (F.coord_branch k false).symm⟩, ⟨(k, true), (F.coord_branch k true).symm⟩]

/-- A cover normalised by discs and zero at its poles is a generic cover. -/
theorem Normalises.isGenericCover (hF : F.Normalises f P r) (hf0 : ∀ p ∈ P, f p = 0) :
    IsGenericCover (toNodalCurve C) f P where
  mdifferentiableAt := hF.mdifferentiableAt
  order_pole := hF.order_pole
  apply_pole := hf0
  node_eq := hF.node_eq
  order_le x hx := by
    by_cases h : ∀ j, x ≠ F.center (.inl (.inl j))
    · rw [hF.regular x hx h]
      exact_mod_cast one_le_two
    · obtain ⟨j, rfl⟩ := not_forall_not.1 h
      exact (hF.ramification_center j).1.le
  special x hx := by
    obtain ⟨s, hs, rfl⟩ : ∃ s : Cut F.crit C.nodes ⊕ Fin n,
        (∀ j, s ≠ .inl (.inl j)) ∧ x = F.center s := by
      rcases hx with hx | ⟨i, rfl⟩
      · obtain ⟨p, rfl⟩ := center_of_mem_branchSet (F := F)
          ((toNodalCurve_branchSet C).subset hx)
        exact ⟨_, fun j h => (by simp at h), rfl⟩
      · exact ⟨.inr i, fun j h => (by simp at h), (F.coord_mark i).symm⟩
    have hP : F.center s ∉ P := fun h =>
      hF.pole_notMem _ h s ⟨0, mem_closedBall_self two_pos.le, rfl⟩
    exact ⟨hP, hF.regular _ hP fun j h => hs j (F.center_injective h)⟩

/-- The inverse of the identification of the model curve at zero with the curve, on the core. -/
theorem baseHomeomorph_symm_of_mem_core {x : C.carrier} (hx : x ∈ F.core) :
    F.baseHomeomorph.symm x = F.ofCore 0 F.norm_zero_lt ⟨x, hx⟩ := by
  rw [F.baseHomeomorph.symm_apply_eq, baseHomeomorph_ofCore]

/-- The inverse of the identification of the model curve at zero with the curve, on a disc. -/
theorem baseHomeomorph_symm_coord_symm {s : Cut F.crit C.nodes} {z : ℂ}
    (hz : z ∈ pieceDom (0 : Param F.crit C.nodes n) s) :
    F.baseHomeomorph.symm ((F.coord (.inl s)).symm z) =
      F.ofPiece 0 F.norm_zero_lt ⟨_, shift_add_mem hz⟩ := by
  rw [F.baseHomeomorph.symm_apply_eq, ← F.piecePatch_apply 0 F.norm_zero_lt hz]
  exact (F.baseMap_piecePatch hz).symm

variable [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The derivative at the origin, in a direction of the extra parameters, of the members of a
family of covers read on the curve. -/
def variation (G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ)
    (v : V) (x : C.carrier) : ℂ :=
  fderiv ℂ (fun v' => G (0, v') F.norm_zero_lt (F.baseHomeomorph.symm x)) 0 v

variable (G) (v : V)

/-- On the core the variation is the derivative of the values on the core. -/
theorem variation_of_mem_core {x : C.carrier} (hx : x ∈ F.core) :
    variation G v x = fderiv ℂ (fun v' => F.coreValue G (0, v') x) 0 v := by
  refine congrArg (fun h : V → ℂ => fderiv ℂ h 0 v) (funext fun v' => ?_)
  rw [coreValue, dif_pos ⟨F.norm_zero_lt, hx⟩, baseHomeomorph_symm_of_mem_core hx]

/-- In a disc the variation is the derivative of the values on the model. -/
theorem variation_coord_symm {s : Cut F.crit C.nodes} {z : ℂ} (hz : ‖z‖ < 2) :
    variation G v ((F.coord (.inl s)).symm z) =
      fderiv ℂ (fun v' => F.modelValue G (0, v') s z) 0 v := by
  have hu : z ∈ pieceDom (0 : Param F.crit C.nodes n) s := by
    rw [pieceDom_zero]
    exact mem_ball_zero_iff.2 hz
  refine congrArg (fun h : V → ℂ => fderiv ℂ h 0 v) (funext fun v' => ?_)
  rw [baseHomeomorph_symm_coord_symm hu,
    modelValue_eq (q := ((0 : Param F.crit C.nodes n), v')) F.norm_zero_lt hu]

variable {G v}

/-- The derivative of a slice is a partial derivative. -/
theorem fderiv_slice {Ψ : (Param F.crit C.nodes n × V) × ℂ → ℂ} {z : ℂ}
    (hΨ : DifferentiableAt ℂ Ψ (0, z)) :
    fderiv ℂ (fun v' => Ψ (((0 : Param F.crit C.nodes n), v'), z)) 0 v =
      fderiv ℂ Ψ (0, z) ((0, v), 0) := by
  have h := hΨ.hasFDerivAt.comp (0 : V)
    (f := fun v' : V => (((0 : Param F.crit C.nodes n), v'), z))
    ((hasFDerivAt_prodMk_right (0 : Param F.crit C.nodes n) (0 : V)).prodMk
      (hasFDerivAt_const z (0 : V)))
  exact DFunLike.congr_fun h.fderiv v

/-- A variation that is the partial derivative of a holomorphic function is holomorphic. -/
theorem differentiableAt_variation {Ψ : (Param F.crit C.nodes n × V) × ℂ → ℂ}
    [FiniteDimensional ℂ V] {φ : ℂ → C.carrier} {z₀ : ℂ}
    (hΨ : ∀ᶠ a in 𝓝 (0, z₀), DifferentiableAt ℂ Ψ a)
    (h : ∀ᶠ z in 𝓝 z₀, variation G v (φ z) =
      fderiv ℂ (fun v' => Ψ (((0 : Param F.crit C.nodes n), v'), z)) 0 v) :
    DifferentiableAt ℂ (fun z => variation G v (φ z)) z₀ := by
  obtain ⟨W, hW, hWo, hz₀⟩ := _root_.eventually_nhds_iff.1 hΨ
  have hd : DifferentiableOn ℂ Ψ W := fun a ha => (hW a ha).differentiableWithinAt
  have hD := ((differentiableOn_fderiv_apply hWo hd ((0, v), 0)) _ hz₀).differentiableAt
    (hWo.mem_nhds hz₀)
  refine (hD.comp (f := fun z : ℂ => ((0 : Param F.crit C.nodes n × V), z)) z₀
    (by fun_prop)).congr_of_eventuallyEq ?_
  filter_upwards [h, (by fun_prop : Continuous fun z : ℂ =>
    ((0 : Param F.crit C.nodes n × V), z)).continuousAt.preimage_mem_nhds
      (hWo.mem_nhds hz₀)] with z hz hzW
  rw [hz]
  exact fderiv_slice (hW _ hzW)

omit [NormedSpace ℂ V] in
/-- Near the origin of the extra parameters the parameters are near the origin. -/
theorem eventually_inr {S : Set (Param F.crit C.nodes n × V)} (hS : S ∈ 𝓝 0) :
    ∀ᶠ v' in 𝓝 (0 : V), ((0 : Param F.crit C.nodes n), v') ∈ S :=
  (by fun_prop : Continuous fun v' : V => ((0 : Param F.crit C.nodes n), v')
    ).continuousAt.preimage_mem_nhds hS

/-- A function holomorphic in a coordinate is holomorphic. -/
theorem mdifferentiableAt_of_coord {e : OpenPartialHomeomorph C.carrier ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier) {u : C.carrier → ℂ} {x : C.carrier}
    (hx : x ∈ e.source) (hu : DifferentiableAt ℂ (fun z => u (e.symm z)) (e x)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u x := by
  refine ((mdifferentiableAt_iff_differentiableAt.2 hu).comp x
    ((contMDiffAt_of_mem_maximalAtlas he hx).mdifferentiableAt (n := ω)
      (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  simp [e.left_inv hy]

variable [FiniteDimensional ℂ V]

/-- The integral that gives the values of the members on a disc. -/
theorem IsCoverFamily.differentiableAt_cauchyIntegral (hG : F.IsCoverFamily f P r pole G O)
    (s : Cut F.crit C.nodes) {a : (Param F.crit C.nodes n × V) × ℂ} (hq : a.1 ∈ O)
    (hz : ‖a.2‖ < 3 / 2) :
    DifferentiableAt ℂ (fun a : (Param F.crit C.nodes n × V) × ℂ => (2 * Real.pi * Complex.I)⁻¹ •
      ∮ u in C(0, 3 / 2), (u - a.2)⁻¹ • F.collarValue (F.coreValue G) s a.1 u) a := by
  set W : Set (((Param F.crit C.nodes n × V) × ℂ) × ℂ) :=
    (fun b => (b.1.1, b.2)) ⁻¹' F.collarSet O s ∩ {b | b.2 ≠ b.1.2}
  have hW : IsOpen W :=
    ((hG.isOpen_collarSet s).preimage (by fun_prop)).inter
      (isOpen_ne_fun (by fun_prop) (by fun_prop))
  have hd : DifferentiableOn ℂ (fun b : ((Param F.crit C.nodes n × V) × ℂ) × ℂ =>
      (b.2 - b.1.2)⁻¹ • F.collarValue (F.coreValue G) s b.1.1 b.2) W :=
    (((by fun_prop : Differentiable ℂ fun b : ((Param F.crit C.nodes n × V) × ℂ) × ℂ =>
        b.2 - b.1.2).differentiableOn (s := W)).fun_inv fun b hb => sub_ne_zero.2 hb.2).smul
      ((hG.differentiableOn_collarValue s).comp
        (f := fun b : ((Param F.crit C.nodes n × V) × ℂ) × ℂ => (b.1.1, b.2))
        (by fun_prop : Differentiable ℂ fun b : ((Param F.crit C.nodes n × V) × ℂ) × ℂ =>
          (b.1.1, b.2)).differentiableOn fun b hb => hb.1)
  obtain ⟨L, hL, -⟩ := hasFDerivAt_circleIntegral_param hW hd (b₀ := a) (c := 0) (R := 3 / 2)
    (by norm_num) fun u hu => by
      rw [mem_sphere_zero_iff_norm] at hu
      exact ⟨F.mem_collarSet hq (hG.norm_lt _ hq) s hu, fun h => hz.ne (h ▸ hu)⟩
  simpa only [smul_eq_mul] using hL.differentiableAt.const_mul (2 * Real.pi * Complex.I)⁻¹

omit [FiniteDimensional ℂ V] in
/-- At the model curve of the origin the values on a disc are the integrals of those on its
collar. -/
theorem IsCoverFamily.eventually_modelValue_eq (hG : F.IsCoverFamily f P r pole G O)
    (s : Cut F.crit C.nodes) {z : ℂ} (hz : ‖z‖ < 3 / 2) :
    ∀ᶠ v' in 𝓝 (0 : V), F.modelValue G (0, v') s z = (2 * Real.pi * Complex.I)⁻¹ •
      ∮ u in C(0, 3 / 2), (u - z)⁻¹ • F.collarValue (F.coreValue G) s (0, v') u := by
  filter_upwards [eventually_inr (hG.isOpen.mem_nhds hG.zero_mem)] with v' hv'
  have hsub : closedBall (0 : ℂ) (3 / 2) ⊆ pieceDom (0 : Param F.crit C.nodes n) s := by
    rw [pieceDom_zero]
    exact closedBall_subset_ball (by norm_num)
  have hq : ((0 : Param F.crit C.nodes n), v') ∈ O := hv'
  have hd : DifferentiableOn ℂ (F.modelValue G ((0 : Param F.crit C.nodes n), v') s)
      (closedBall 0 (3 / 2)) := (hG.differentiableOn_modelValue hq s).mono hsub
  have hci : (∮ u in C(0, 3 / 2),
      (u - z)⁻¹ • F.collarValue (F.coreValue G) s ((0 : Param F.crit C.nodes n), v') u) =
      ∮ u in C(0, 3 / 2), (u - z)⁻¹ • F.modelValue G ((0 : Param F.crit C.nodes n), v') s u :=
    circleIntegral.integral_congr (by norm_num) fun u hu => congrArg ((u - z)⁻¹ • ·)
      (collarValue_eventuallyEq (F := F) (G := G) (q := ((0 : Param F.crit C.nodes n), v'))
        F.norm_zero_lt (fun k b _ => Or.inr rfl) (mem_sphere_zero_iff_norm.1 hu)).self_of_nhds
  rw [hci]
  exact ((hd.diffContOnCl_ball subset_rfl).two_pi_i_inv_smul_circleIntegral_sub_inv_smul
    (mem_ball_zero_iff.2 hz)).symm

/-- The variation is holomorphic off the poles of the cover. -/
theorem IsCoverFamily.mdifferentiableAt_variation (hG : F.IsCoverFamily f P r pole G O)
    (v : V) {x : C.carrier} (hx : x ∉ P) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (variation G v) x := by
  by_cases hxc : x ∈ F.core
  · set c := chartAt ℂ x
    have hcx := mem_chart_source ℂ x
    refine mdifferentiableAt_of_coord (IsManifold.chart_mem_maximalAtlas x) hcx
      (differentiableAt_variation (Ψ := fun a => F.coreValue G a.1 (c.symm a.2)) ?_ ?_)
    · have hsymm : ContinuousAt (fun a : (Param F.crit C.nodes n × V) × ℂ => c.symm a.2)
          (0, c x) :=
        (c.continuousAt_symm (c.map_source hcx)).comp
          (f := fun a : (Param F.crit C.nodes n × V) × ℂ => a.2) continuous_snd.continuousAt
      have hp : ∀ᶠ a in 𝓝 ((0 : Param F.crit C.nodes n × V), c x),
          ∀ p, pole p a.1.2 ≠ c.symm a.2 := eventually_all.2 fun p => by
        have hπ : ContinuousAt (fun a : (Param F.crit C.nodes n × V) × ℂ => pole p a.1.2)
            (0, c x) :=
          (hG.pole_continuousAt p).comp (f := fun a : (Param F.crit C.nodes n × V) × ℂ => a.1.2)
            (continuous_snd.comp continuous_fst).continuousAt
        refine (hπ.prodMk hsymm).preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds ?_)
        simp only [Prod.snd_zero, hG.pole_zero, c.left_inv hcx, mem_compl_iff, mem_diagonal_iff]
        exact fun h => hx (h ▸ p.2)
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          (hG.isOpen.mem_nhds hG.zero_mem),
        continuous_snd.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds (c.map_source hcx)),
        hsymm.preimage_mem_nhds (F.core.isOpen.mem_nhds (by rwa [c.left_inv hcx])),
        hp] with a h₁ h₂ h₃ h₄
      exact hG.differentiableAt_coreValue (IsManifold.chart_mem_maximalAtlas x) h₂ h₁ h₃ h₄
    · filter_upwards [(c.continuousAt_symm (c.map_source hcx)).preimage_mem_nhds
        (F.core.isOpen.mem_nhds (by rwa [c.left_inv hcx]))] with z hz
      exact variation_of_mem_core G v hz
  · obtain ⟨s, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hxc)
    rw [mem_closedBall_zero_iff] at hz
    have hz32 : ‖z‖ < 3 / 2 := hz.trans_lt (by norm_num)
    obtain ⟨hsrc, hcoord⟩ := F.coord_symm (s := .inl s) (hz.trans one_le_two)
    refine mdifferentiableAt_of_coord (F.coord_mem _) hsrc ?_
    rw [hcoord]
    refine differentiableAt_variation (Ψ := fun a => (2 * Real.pi * Complex.I)⁻¹ •
      ∮ u in C(0, 3 / 2), (u - a.2)⁻¹ • F.collarValue (F.coreValue G) s a.1 u) ?_ ?_
    · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          (hG.isOpen.mem_nhds hG.zero_mem),
        continuous_snd.norm.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hz32)]
        with a h₁ h₂
      exact hG.differentiableAt_cauchyIntegral s h₁ h₂
    · filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hz32)]
        with z' hz'
      rw [variation_coord_symm G v (lt_trans hz' (by norm_num))]
      exact DFunLike.congr_fun (EventuallyEq.fderiv_eq (hG.eventually_modelValue_eq s hz')) v

/-- The variation has at most double poles at the poles of the cover. -/
theorem IsCoverFamily.order_variation (hF : F.Normalises f P r)
    (hG : F.IsCoverFamily f P r pole G O) (v : V) {p : C.carrier} (hp : p ∈ P) :
    RiemannSurface.MeromorphicAt (variation G v) p ∧
      ((-2 : ℤ) : WithTop ℤ) ≤ RiemannSurface.order (variation G v) p := by
  obtain ⟨hπ, N, hNd, hNeq⟩ := hG.numerator ⟨p, hp⟩
  set c := chartAt ℂ p
  set zp := c p
  set π : V → ℂ := fun v' => c (pole ⟨p, hp⟩ v')
  have hπ0 : π 0 = zp := by simp [π, zp, hG.pole_zero]
  obtain ⟨W, hW, hWo, h0⟩ := _root_.eventually_nhds_iff.1 (hNd.and hNeq)
  have hd : DifferentiableOn ℂ N W := fun a ha => (hW a ha).1.differentiableWithinAt
  set U := (fun z : ℂ => ((0 : Param F.crit C.nodes n × V), z)) ⁻¹' W
  have hU : IsOpen U := hWo.preimage (by fun_prop)
  have hemb : DifferentiableOn ℂ (fun z : ℂ => ((0 : Param F.crit C.nodes n × V), z)) U := by
    fun_prop
  set A : ℂ → ℂ := fun z => fderiv ℂ N (0, z) ((0, v), 0) * (z - zp) +
    N (0, z) * fderiv ℂ π 0 v
  have hA : AnalyticAt ℂ A zp :=
    DifferentiableOn.analyticAt ((((differentiableOn_fderiv_apply hWo hd ((0, v), 0)).comp hemb
      fun z hz => hz).mul (differentiableOn_id.sub_const zp)).add
        ((hd.comp hemb fun z hz => hz).mul_const _)) (hU.mem_nhds h0)
  have hev : (variation G v ∘ c.symm) =ᶠ[𝓝[≠] zp] fun z => A z * (z - zp) ^ (-2 : ℤ) := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [hU.mem_nhds h0, (c.continuousAt_symm (c.map_source (mem_chart_source ℂ p))
      ).preimage_mem_nhds (F.core.isOpen.mem_nhds (by
        rw [c.left_inv (mem_chart_source ℂ p)]; exact hF.mem_core hp))] with z hz hcore hne
    have hne' : z - zp ≠ 0 := sub_ne_zero.2 hne
    rw [comp_apply, variation_of_mem_core G v hcore]
    have heq : (fun v' => F.coreValue G (0, v') (c.symm z)) =ᶠ[𝓝 0]
        fun v' => N ((0, v'), z) * (z - π v')⁻¹ := by
      have hmem : ∀ᶠ v' in 𝓝 (0 : V), (((0 : Param F.crit C.nodes n), v'), z) ∈ W :=
        (by fun_prop : Continuous fun v' : V => (((0 : Param F.crit C.nodes n), v'), z)
          ).continuousAt.preimage_mem_nhds (hWo.mem_nhds hz)
      filter_upwards [hmem, hπ.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds
        (show π 0 ≠ z from hπ0 ▸ Ne.symm hne))] with v' h₁ h₂
      rw [← div_eq_mul_inv]
      exact (hW _ h₁).2 (Ne.symm h₂)
    rw [heq.fderiv_eq]
    have hsl : DifferentiableAt ℂ (fun v' => N (((0 : Param F.crit C.nodes n), v'), z)) 0 :=
      (hW _ hz).1.comp (f := fun v' : V => (((0 : Param F.crit C.nodes n), v'), z)) (0 : V)
        (by fun_prop)
    have hinv := (hasDerivAt_inv (show z - π 0 ≠ 0 by rwa [hπ0])).comp_hasFDerivAt (0 : V)
      (hπ.hasFDerivAt.const_sub z)
    have hmul := (hsl.hasFDerivAt.mul hinv).fderiv
    rw [show fderiv ℂ (fun v' => N (((0 : Param F.crit C.nodes n), v'), z) * (z - π v')⁻¹) 0 = _
      from hmul]
    simp only [add_apply, smul_apply, smul_eq_mul, neg_apply, comp_apply, hπ0,
      fderiv_slice (hW _ hz).1, A, zpow_neg, zpow_ofNat]
    change _ * (_ * -fderiv ℂ π 0 v) + _ = _
    rw [show N ((0, 0), z) = N (0, z) from rfl]
    field_simp
    ring
  have hB : MeromorphicAt (fun z => (z - zp) ^ (-2 : ℤ)) zp := by fun_prop
  refine ⟨(hA.meromorphicAt.mul hB).congr hev.symm, ?_⟩
  rw [RiemannSurface.order, meromorphicOrderAt_congr hev,
    fun_meromorphicOrderAt_mul hA.meromorphicAt hB, fun_meromorphicOrderAt_zpow_id_sub_const]
  exact le_add_of_nonneg_left hA.meromorphicOrderAt_nonneg

/-- At a critical point the derivative of the contour map is that of the value on the model. -/
theorem IsCoverFamily.variation_center_crit (hF : F.Normalises f P r)
    (hG : F.IsCoverFamily f P r pole G O) (v : V)
    (hker : fderiv ℂ (F.contourParam f r (F.coreValue G)) 0 (0, v) = 0)
    (hΛ : DifferentiableAt ℂ (F.contourParam f r (F.coreValue G)) 0) (j : Fin F.crit) :
    variation G v (F.center (.inl (.inl j))) = 0 := by
  set s : Cut F.crit C.nodes := .inl j
  set H : (Param F.crit C.nodes n × V) × ℂ → ℂ :=
    fun a => F.collarValue (F.coreValue G) s a.1 a.2
  set W := F.collarSet O s
  have hW : IsOpen W := hG.isOpen_collarSet s
  have hH : DifferentiableOn ℂ H W := hG.differentiableOn_collarValue s
  have hR : (0 : ℝ) ≤ 3 / 2 := by norm_num
  set c₀ : ℂ := (2 * Real.pi * Complex.I)⁻¹
  have hcirc : ∀ u ∈ sphere (0 : ℂ) (3 / 2), ((0 : Param F.crit C.nodes n × V), u) ∈ W :=
    fun u hu => F.mem_collarSet hG.zero_mem (hG.norm_lt 0 hG.zero_mem) s
      (mem_sphere_zero_iff_norm.1 hu)
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hF.scale_ne_zero
  have hd₁ : ∀ u ∈ sphere (0 : ℂ) (3 / 2),
      deriv (fun z => H (0, z)) u = 2 * r ^ 2 * u ∧
        deriv (deriv fun z => H (0, z)) u = 2 * r ^ 2 := by
    intro u hu
    rw [mem_sphere_zero_iff_norm] at hu
    have hev : (fun z => H (0, z)) =ᶠ[𝓝 u] F.pieceFun f r 0 s := by
      filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds
        (show ‖u‖ ∈ Ioo (1 : ℝ) 2 by rw [hu]; norm_num))] with z hz
      exact hG.collarValue_zero hF s hz.1 hz.2
    have hfun : deriv (F.pieceFun f r 0 s) = fun u => 2 * r ^ 2 * u :=
      funext fun u => (deriv_pieceFun_zero f r u).1 j
    rw [hev.deriv_eq, hev.deriv.deriv_eq, hfun]
    simp
  have hne : ∀ u ∈ sphere (0 : ℂ) (3 / 2), (1 : ℂ) * deriv (fun z => H (0, z)) u ≠ 0 := by
    intro u hu
    rw [one_mul, (hd₁ u hu).1]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hr2) (ne_of_mem_sphere hu (by norm_num))
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_contourValue_one hW hH (c := fun _ => 1)
    (differentiable_const _) hR hcirc hne
  obtain ⟨L', hL', hL'v⟩ := hasFDerivAt_circleIntegral_param hW
    (Φ := fun a => a.2⁻¹ * H a) (b₀ := (0 : Param F.crit C.nodes n × V)) (c := 0)
    (R := 3 / 2) ((DifferentiableOn.fun_inv (by fun_prop) fun a ha h => by
      have h1 := ha.2.2.1
      rw [h, norm_zero] at h1
      exact zero_lt_one.not_gt h1).mul hH) hR hcirc
  -- the two derivatives agree in the direction
  have hLL : L (0, v) = L' (0, v) := by
    rw [hLv, hL'v]
    refine circleIntegral.integral_congr hR fun u hu => ?_
    have hu0 : u ≠ 0 := ne_of_mem_sphere hu (by norm_num)
    have hHd := (hH _ (hcirc u hu)).differentiableAt (hW.mem_nhds (hcirc u hu))
    have hmul := ((((hasDerivAt_inv hu0).comp_hasFDerivAt
      ((0 : Param F.crit C.nodes n × V), u) (hasFDerivAt_snd)).mul hHd.hasFDerivAt).fderiv)
    rw [show fderiv ℂ (fun a => a.2⁻¹ * H a) (0, u) = _ from hmul]
    have hr := hF.scale_ne_zero
    simp [(hd₁ u hu).1, (hd₁ u hu).2]
    field_simp
  -- the contour parameter gives the first, the value at the centre the second
  have hzero : L (0, v) = 0 := by
    let T : Param F.crit C.nodes n →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ (Fin F.crit → ℂ) _)
    have hφ : HasFDerivAt (fun q => (F.contourParam f r (F.coreValue G) q).1 j)
        (((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ _ _)).comp
          (fderiv ℂ (F.contourParam f r (F.coreValue G)) 0)) 0 :=
      HasFDerivAt.comp (g := fun p : Param F.crit C.nodes n => p.1 j)
        (0 : Param F.crit C.nodes n × V) T.hasFDerivAt hΛ.hasFDerivAt
    have hψ := ((hL.const_mul c₀).sub_const (f (F.center (.inl (.inl j))))).mul_const (r ^ 2)⁻¹
    simp only [one_mul] at hψ
    have h := DFunLike.congr_fun (hφ.unique hψ) (0, v)
    simp [hker, hF.scale_ne_zero, c₀, Real.pi_ne_zero] at h
    exact h
  have hval : (fun v' => F.modelValue G (0, v') s 0) =ᶠ[𝓝 0]
      fun v' => c₀ * ∮ u in C(0, 3 / 2), u⁻¹ * H (((0 : Param F.crit C.nodes n), v'), u) := by
    filter_upwards [hG.eventually_modelValue_eq s (z := 0) (by norm_num)] with v' hv'
    simpa [H, c₀] using hv'
  rw [center, variation_coord_symm G v (by norm_num), hval.fderiv_eq]
  have hc := ((hL'.const_mul c₀).comp (0 : V)
    (hasFDerivAt_prodMk_right (0 : Param F.crit C.nodes n) (0 : V))).fderiv
  rw [show fderiv ℂ (fun v' => c₀ * ∮ u in C(0, 3 / 2),
    u⁻¹ * H (((0 : Param F.crit C.nodes n), v'), u)) 0 = _ from hc]
  simp [← hLL, hzero]

/-- **The contour map is injective to first order in the extra parameters.** -/
theorem IsCoverFamily.injective_fderiv_contourParam (hF : F.Normalises f P r)
    (hf0 : ∀ p ∈ P, f p = 0) (hG : F.IsCoverFamily f P r pole G O)
    (hcount : ∀ x₀, (({x | x ∉ P ∧ RiemannSurface.order (fun y => f y - f x) x =
      ((2 : ℤ) : WithTop ℤ)} ∩ connectedComponent x₀).ncard : ℤ) =
        2 * (Surface.genus (connectedComponent x₀) : ℤ) - 2 +
          2 * (((P : Set C.carrier) ∩ connectedComponent x₀).ncard : ℤ))
    {v : V} (hker : fderiv ℂ (F.contourParam f r (F.coreValue G)) 0 (0, v) = 0) : v = 0 := by
  have hΛ : DifferentiableAt ℂ (F.contourParam f r (F.coreValue G)) 0 := by
    obtain ⟨N, hN, h0, -, hd, -⟩ := hG.exists_contourMap hF
    exact (hd 0 h0).differentiableAt (hN.mem_nhds h0)
  -- a parameter read off the members, killed by the direction
  have hkill : ∀ (T : Param F.crit C.nodes n →L[ℂ] ℂ) (a : ℂ) (ψ : V → ℂ),
      (ψ =ᶠ[𝓝 0] fun v' => T (F.contourParam f r (F.coreValue G) (0, v')) * r + a) →
        fderiv ℂ ψ 0 v = 0 := fun T a ψ hψ => by
    have h := ((T.hasFDerivAt.comp (0 : Param F.crit C.nodes n × V) hΛ.hasFDerivAt).comp (0 : V)
      (hasFDerivAt_prodMk_right (0 : Param F.crit C.nodes n) (0 : V)) |>.mul_const r
      |>.add_const a).fderiv
    rw [hψ.fderiv_eq]
    exact (DFunLike.congr_fun h v).trans (by simp [hker])
  have hr := hF.scale_ne_zero
  have hmark : ∀ i, variation G v (F.center (.inr i)) = 0 := fun i => by
    have hc : F.center (.inr i) ∈ F.core :=
      (F.symm_mem_core_iff (z := 0) (by simp)).2 (by simp)
    rw [variation_of_mem_core G v hc]
    refine hkill ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))) (f (F.center (.inr i))) _
        (Eventually.of_forall fun v' => ?_)
    show F.coreValue G (0, v') (F.center (.inr i)) = _
    simp [contourParam, center, hr]
  have hfalse : ∀ k, variation G v (F.center (.inl (.inr (k, false)))) = 0 := fun k => by
    rw [center, variation_coord_symm G v (by norm_num)]
    refine hkill ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp ((ContinuousLinearMap.proj k).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))))
      (f (F.center (.inl (.inr (k, false))))) _ ?_
    filter_upwards [eventually_inr (hG.eventually_slope hF)] with v' hv'
    obtain ⟨hq, -, hs⟩ := hv'
    have h := hG.contourParam_node hq (k := k) rfl fun b u hu => by
      simpa only [(deriv_pieceFun_zero f r u).2] using hs (.inr (k, b)) u hu
    simp [h, hr]
  have hbranch : ∀ k b, variation G v (F.center (.inl (.inr (k, b)))) = 0 := fun k b => by
    rcases b with _ | _
    · exact hfalse k
    rw [← hfalse k, center, center, variation_coord_symm G v (by norm_num),
      variation_coord_symm G v (by norm_num)]
    refine DFunLike.congr_fun (EventuallyEq.fderiv_eq ?_) v
    filter_upwards [eventually_inr (hG.isOpen.mem_nhds hG.zero_mem)] with v' hv'
    exact (hG.modelValue_node_eq hv' rfl).symm
  have hu := eq_zero_of_eq_zero_at_critical (hF.isGenericCover hf0) hcount
    (fun x hx => hG.mdifferentiableAt_variation v hx)
    (fun p hp => (hG.order_variation hF v hp).1) (fun p hp => (hG.order_variation hF v hp).2)
    (fun x hx h2 => by
      by_cases h : ∀ j, x ≠ F.center (.inl (.inl j))
      · exact absurd (h2.symm.trans (hF.regular x hx h)) (by simp)
      · obtain ⟨j, rfl⟩ := not_forall_not.1 h
        exact hG.variation_center_crit hF v hker hΛ j)
    fun x hx => by
      rcases hx with ⟨i, rfl⟩ | hx
      · rw [← F.coord_mark i]
        exact hmark i
      · obtain ⟨⟨k, b⟩, rfl⟩ := center_of_mem_branchSet (F := F) hx
        exact hbranch k b
  exact hG.separate v fun x hx hxP => (variation_of_mem_core G v hx).symm.trans (hu x hxP)

end StableMappingClass.Moduli.CoverDiscs
