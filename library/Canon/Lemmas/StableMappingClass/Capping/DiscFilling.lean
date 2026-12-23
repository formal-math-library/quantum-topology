/-
A capped surface of each genus is a filling of a surface with one boundary circle by a disc.
-/
import Canon.Lemmas.Skein.FiniteGeneration.EndPush
import Canon.Lemmas.StableMappingClass.Gluing.Existence
import Canon.Lemmas.StableMappingClass.Holed.Filling
import Canon.Lemmas.Surface.StandardHalfTurnClass

/-!
# The standard surface as a surface filled by a disc

In a gluing with the cap, the cap together with the collar of its circle is an open plane in
which the cap is the closed unit disc: inside, it is the standard model of the disc, outside, it
is the bicollar of the capped circle read in polar coordinates.  The standard closed surface of
genus `g` is therefore a surface with one boundary circle filled by a disc.

## Main results

* `StableMappingClass.exists_plane_glue_cap`: the plane about a cap.
* `StableMappingClass.exists_discFilling_standard`: the filling, with a gluing on of the disc.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open BordismB BordismB.ClosedOrientedManifold PlanarDomain Manifold

/-- The plane is squashed into the complex disc of radius `3 / 2`, the unit disc and the unit
circle going onto themselves. -/
private theorem exists_squash_complex :
    ∃ q : EuclideanSpace ℝ (Fin 2) → ℂ, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ q ∧ Injective q ∧
      (∀ z, Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) q z)) ∧ (∀ z, ‖q z‖ < 3 / 2) ∧
      q '' ball 0 1 = ball 0 1 ∧ q '' sphere 0 1 = sphere 0 1 := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let u := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) (√2)
  have h2 : (0 : ℝ) < √2 := by positivity
  have husrc : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hu : ContDiff ℝ ∞ u := OpenPartialHomeomorph.contDiff_univBall
  have hlt : ∀ z, ‖u z‖ < √2 := fun z => by
    have h := u.map_source (husrc ▸ mem_univ z)
    rwa [OpenPartialHomeomorph.univBall_target _ h2, mem_ball_zero_iff] at h
  have hsurj : ∀ w : ℂ, ‖w‖ ≤ 1 → ∃ z, e (u z) = w := fun w hw => by
    refine ⟨u.symm (e.symm w), ?_⟩
    rw [u.right_inv (OpenPartialHomeomorph.ball_subset_univBall_target 0 (√2) ?_),
      e.apply_symm_apply]
    rw [mem_ball_zero_iff, e.symm.norm_map]
    exact hw.trans_lt (Real.lt_sqrt_of_sq_lt (by norm_num))
  have hkey : ∀ z, (‖u z‖ ^ 2 - 1) * (1 + ‖z‖ ^ 2) = ‖z‖ ^ 2 - 1 := fun z => by
    have hp : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    have h : u z = (√2 * (√(1 + ‖z‖ ^ 2))⁻¹) • z := by
      simp [u, OpenPartialHomeomorph.univBall, h2, OpenPartialHomeomorph.unitBallBall,
        OpenPartialHomeomorph.univUnitBall_apply, smul_smul]
    rw [h, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, inv_pow,
      Real.sq_sqrt hp.le, Real.sq_sqrt zero_le_two]
    field_simp
    ring
  have hball : ∀ z, ‖u z‖ < 1 ↔ ‖z‖ < 1 := fun z => by
    have hp : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    rw [← sq_lt_one_iff₀ (norm_nonneg _), ← sq_lt_one_iff₀ (norm_nonneg z), ← sub_neg,
      ← sub_neg (a := ‖z‖ ^ 2), ← hkey z]
    exact ⟨fun h => mul_neg_of_neg_of_pos h hp, fun h => neg_of_mul_neg_left h hp.le⟩
  have hsphere : ∀ z, ‖u z‖ = 1 ↔ ‖z‖ = 1 := fun z => by
    have hp : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := by positivity
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      ← pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero, ← sub_eq_zero,
      ← sub_eq_zero (a := ‖z‖ ^ 2), ← hkey z]
    simp [hp]
  refine ⟨e ∘ u, (e.toContinuousLinearEquiv.contDiff.comp hu).contMDiff,
    e.injective.comp fun a b h => u.injOn (husrc ▸ mem_univ a) (husrc ▸ mem_univ b) h,
    fun z => ?_, fun z => ?_, ?_, ?_⟩
  · have hv : DifferentiableAt ℝ u.symm (u z) :=
      (OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hlt z)))).differentiableAt
          (n := ∞) (by simp)
    have hid : (fderiv ℝ u.symm (u z)).comp (fderiv ℝ u z) = ContinuousLinearMap.id ℝ _ := by
      rw [← fderiv_comp z hv (hu.differentiable (by simp) z),
        show u.symm ∘ u = id from funext fun a => u.left_inv (husrc ▸ mem_univ a), fderiv_id]
    have hinj : Injective (fderiv ℝ u z) := fun a b hab => by
      have hab' := congrArg (fderiv ℝ u.symm (u z)) hab
      rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hid] at hab'
    rw [mfderiv_eq_fderiv, e.comp_fderiv]
    exact e.bijective.comp ⟨hinj, LinearMap.surjective_of_injective
      (f := (fderiv ℝ u z).toLinearMap) hinj⟩
  · rw [comp_apply, e.norm_map]
    exact (hlt z).trans (Real.sqrt_lt' (by norm_num) |>.2 (by norm_num))
  · ext w
    rw [mem_image, mem_ball_zero_iff]
    refine ⟨fun ⟨z, hz, hzw⟩ => ?_, fun hw => ?_⟩
    · rw [← hzw, comp_apply, e.norm_map]
      exact (hball z).2 (mem_ball_zero_iff.1 hz)
    · obtain ⟨z, rfl⟩ := hsurj w hw.le
      exact ⟨z, mem_ball_zero_iff.2 ((hball z).1 (by rwa [e.norm_map] at hw)), rfl⟩
  · ext w
    rw [mem_image, mem_sphere_zero_iff_norm]
    refine ⟨fun ⟨z, hz, hzw⟩ => ?_, fun hw => ?_⟩
    · rw [← hzw, comp_apply, e.norm_map]
      exact (hsphere z).2 (mem_sphere_zero_iff_norm.1 hz)
    · obtain ⟨z, rfl⟩ := hsurj w hw.le
      exact ⟨z, mem_sphere_zero_iff_norm.2 ((hsphere z).1 (by rwa [e.norm_map] at hw)), rfl⟩

/-- **The plane about a cap.**  In the gluing of a bordism with the cap there is an embedded open
plane in the interior whose open unit disc is what the bordism leaves out and whose unit circle
is the capped circle. -/
theorem exists_plane_glue_cap {M : ClosedOrientedManifold 1} (W : BordismB M circle) :
    ∃ d : EuclideanSpace ℝ (Fin 2) → (glue W disc.reverse).carrier,
      ContMDiff (𝓡 2) (𝓡∂ 2) ∞ d ∧ Injective d ∧
      (∀ z, Bijective (mfderiv (𝓡 2) (𝓡∂ 2) d z)) ∧ (∀ z, (𝓡∂ 2).IsInteriorPoint (d z)) ∧
      d '' ball 0 1 = (range (glueInl W disc.reverse))ᶜ ∧
      d '' sphere 0 1 =
        glueInl W disc.reverse '' (W.outCollar '' {p | p.1.1 0 = 0}) := by
  have : Nonempty disc.carrier := connectedSpace_disc.toNonempty
  obtain ⟨ι, hι⟩ := disc_spec
  have G := isGluing_glue W disc.reverse
  let D : ℂ → (glue W disc.reverse).carrier := fun z =>
    if ‖z‖ ≤ 1 then glueInr W disc.reverse (invFun ι z : disc.carrier)
    else glueInl W disc.reverse (W.outCollar (halfLineMk (polarInv 0 1 z).1, (polarInv 0 1 z).2))
  -- on the annulus the map is the bicollar of the capped circle
  have hann : ∀ z : ℂ, 1 / 2 < ‖z‖ → ‖z‖ < 3 / 2 → D z = bicollar W disc.reverse
      (glueInl W disc.reverse) (glueInr W disc.reverse)
      (-(polarInv 0 1 z).1, (polarInv 0 1 z).2) := fun z h₁ h₂ => by
    have hz := polar_polarInv 0 one_pos (z := z) (by simpa using h₁) (by simpa using h₂)
    refine Eq.trans ?_ (G.bicollar_swap (polarInv 0 1 z))
    by_cases hp : (polarInv 0 1 z).1 ≤ 0
    · refine Eq.trans ?_ (if_pos hp).symm
      refine (if_pos (norm_eq_kappa_polarInv h₁ h₂ ▸ kappa_le_one_iff.2 hp)).trans ?_
      refine congrArg (glueInr W disc.reverse) ?_
      conv_lhs => rw [← hz]
      exact hι.invFun_polar hp _
    · refine Eq.trans ?_ (if_neg hp).symm
      exact if_neg (by rw [norm_eq_kappa_polarInv h₁ h₂, kappa_le_one_iff]; exact hp)
  -- the disc of the model meets the bordism in the unit circle
  have hseam : ∀ {z : ℂ}, ‖z‖ ≤ 1 → ∀ {w : W.carrier}, glueInl W disc.reverse w = D z →
      ∃ y : Circle, w = W.outCollar (halfLineMk 0, y) ∧ z = y := by
    intro z hz w hw
    obtain ⟨y, hy, hyd⟩ := (G.eq_iff _ _).1 (hw.trans (if_pos hz))
    refine ⟨y, hy, ?_⟩
    exact (hι.apply_invFun hz).symm.trans ((congrArg ι (hyd.trans (hι.invFun_coe y).symm)).trans
      (hι.apply_invFun (Circle.norm_coe (y : Circle)).le))
  have hcircle : ∀ y : Circle, D y = glueInl W disc.reverse (W.outCollar (halfLineMk 0, y)) :=
    fun y => by
    refine (if_pos (Circle.norm_coe y).le).trans ?_
    rw [hι.invFun_coe]
    exact ((G.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm
  have hD : ∀ z : ℂ, ‖z‖ < 3 / 2 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ D z := by
    intro z hz
    by_cases h₁ : 1 / 2 < ‖z‖
    · have hpol : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ (polarInv 0 1) z :=
        (polarPartialDiffeomorph 0 one_pos).symm.isLocalDiffeomorphAt _ _ _
          (show 1 / 2 < ‖z - 0‖ ∧ ‖z - 0‖ < 3 * 1 / 2 by
            rw [sub_zero]; exact ⟨h₁, by linarith⟩)
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp (𝓡∂ 2)
        (glue W disc.reverse).carrier hpol
        (isLocalDiffeomorphAt_bicollar_glue_neg W disc.reverse (polarInv 0 1 z))) ?_
      filter_upwards [((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨h₁, hz⟩] with z' hz'
      exact (hann z' hz'.1 hz'.2).symm
    · have hlt : ‖z‖ < 1 := by linarith [not_lt.1 h₁]
      have hinv := hι.1.isSmoothDomain.isLocalDiffeomorphAt_invFun (z := z)
        (hι.2.1 ▸ closedBall_mem_nhds_of_mem (by simpa using hlt))
      have hns : invFun ι z ∉ disc.reverse.inCollar '' {p | p.1.1 0 = 0} := by
        intro hm
        obtain ⟨y, hy⟩ := (IsGluing.mem_inSeam_iff disc.reverse _).1 hm
        have hcoe : ∀ w : Circle, ι (disc.outCollar (halfLineMk 0, w)) = (w : ℂ) := fun w => by
          rw [← hι.invFun_coe, hι.apply_invFun (Circle.norm_coe w).le]
        have h : z = _ :=
          (hι.apply_invFun hlt.le).symm.trans ((congrArg ι hy).trans (hcoe y))
        exact hlt.ne ((congrArg norm h).trans (Circle.norm_coe _))
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp (𝓡∂ 2)
        (glue W disc.reverse).carrier hinv
        (isLocalDiffeomorphAt_glueInr W disc.reverse (invFun ι z : disc.carrier) hns)) ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with z' hz'
      exact (if_pos (le_of_lt hz')).symm
  have hpos : ∀ {z : ℂ}, 1 < ‖z‖ → ‖z‖ < 3 / 2 → 0 < (polarInv 0 1 z).1 := fun h₁ h₂ =>
    one_lt_kappa_iff.1 (norm_eq_kappa_polarInv (by linarith) h₂ ▸ h₁)
  have hne : ∀ a b : ℂ, ‖a‖ ≤ 1 → 1 < ‖b‖ → ‖b‖ < 3 / 2 → D a ≠ D b := by
    intro a b ha hb₁ hb₂ h
    obtain ⟨y, hy, -⟩ := hseam ha
      ((if_neg (not_le.2 hb₁) : D b = _).symm.trans h.symm)
    have h' := congrArg (fun p => halfLineCoord p.1) (W.injective_outCollar hy)
    simp only [halfLineCoord_mk_of_nonneg (hpos hb₁ hb₂).le,
      halfLineCoord_mk_of_nonneg le_rfl] at h'
    exact (hpos hb₁ hb₂).ne' h'
  have hinjD : InjOn D (ball 0 (3 / 2)) := by
    intro a ha b hb h
    rw [mem_ball_zero_iff] at ha hb
    rcases le_or_gt ‖a‖ 1 with h₁ | h₁ <;> rcases le_or_gt ‖b‖ 1 with h₂ | h₂
    · have h' : glueInr W disc.reverse (invFun ι a : disc.carrier) =
          glueInr W disc.reverse (invFun ι b : disc.carrier) :=
        (if_pos h₁).symm.trans (h.trans (if_pos h₂))
      rw [← hι.apply_invFun h₁, ← hι.apply_invFun h₂]
      exact congrArg ι (injective_glueInr W disc.reverse h')
    · exact absurd h (hne a b h₁ h₂ hb)
    · exact absurd h.symm (hne b a h₂ h₁ ha)
    · have h' := W.injective_outCollar (injective_glueInl W disc.reverse
        ((if_neg (not_le.2 h₁) : D a = _).symm.trans (h.trans (if_neg (not_le.2 h₂)))))
      have h'' := congrArg (fun p => halfLineCoord p.1) h'
      simp only [halfLineCoord_mk_of_nonneg (hpos h₁ ha).le,
        halfLineCoord_mk_of_nonneg (hpos h₂ hb).le] at h''
      rw [← polar_polarInv 0 one_pos (z := a) (by simp; linarith) (by simpa using ha),
        Prod.ext h'' (Prod.mk.inj h').2,
        polar_polarInv 0 one_pos (z := b) (by simp; linarith) (by simpa using hb)]
  obtain ⟨q, hq, hqi, hqd, hqR, hqb, hqs⟩ := exists_squash_complex
  refine ⟨D ∘ q, fun z => (hD _ (hqR z)).contMDiffAt.comp z (hq z),
    fun a b h => hqi (hinjD (mem_ball_zero_iff.2 (hqR a)) (mem_ball_zero_iff.2 (hqR b)) h),
    fun z => ?_, fun z => ?_, ?_, ?_⟩
  · rw [mfderiv_comp z ((hD _ (hqR z)).mdifferentiableAt (by simp))
      (hq.mdifferentiable (by simp) z)]
    exact ((hD _ (hqR z)).mfderivToContinuousLinearEquiv (by simp)).bijective.comp (hqd z)
  · exact ((hD _ (hqR z)).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  · rw [image_comp, hqb]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩ ⟨w, hw⟩
      rw [mem_ball_zero_iff] at hz
      obtain ⟨y, -, rfl⟩ := hseam hz.le hw
      exact hz.ne (Circle.norm_coe y)
    · intro hx
      obtain ⟨c, rfl⟩ := ((G.range_union ▸ mem_univ x :
        x ∈ range (glueInl W disc.reverse) ∪ range (glueInr W disc.reverse))).resolve_left hx
      have hc : ‖ι c‖ ≤ 1 := mem_closedBall_zero_iff.1 (hι.2.1 ▸ mem_range_self c)
      have hDc : D (ι c) = glueInr W disc.reverse c := by
        refine (if_pos hc).trans ?_
        rw [leftInverse_invFun hι.1.1 c]
      refine ⟨ι c, mem_ball_zero_iff.2 (hc.lt_of_ne fun h1 => hx ?_), hDc⟩
      obtain ⟨y, hy⟩ := exists_circle_eq h1
      exact ⟨_, (hcircle y).symm.trans ((congrArg D hy).trans hDc)⟩
  · rw [image_comp, hqs]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, rfl⟩ := exists_circle_eq (mem_sphere_zero_iff_norm.1 hz)
      exact ⟨_, ⟨(halfLineMk 0, y), by simp [halfLineMk], rfl⟩, (hcircle y).symm⟩
    · rintro ⟨_, hm, rfl⟩
      obtain ⟨y, rfl⟩ := (IsGluing.mem_outSeam_iff W _).1 hm
      exact ⟨_, mem_sphere_zero_iff_norm.2 (Circle.norm_coe y), hcircle y⟩

/-- **The standard surface is a filling by a disc.**  The standard closed surface of genus `g` is
a surface of genus `g` with one boundary circle filled by a disc, and the filling is a gluing on
of the disc. -/
theorem exists_discFilling_standard (g : ℕ) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S) (X : Type)
      (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X)
      (_ : IsManifold (𝓡∂ 2) ∞ X) (oX : Manifold.Orientation (𝓡∂ 2) X) (Φ : DiscFilling o oX)
      (Ψ : X ≃ₘ^∞⟮𝓡∂ 2, 𝓡 2⟯ Surface.standard g),
      Surface.IsOfType S g 1 0 ∧ (𝓡∂ 2).boundary X = ∅ ∧
        oX.Preserves (Surface.Hyperelliptic.standardClosedOriented g).orientation Ψ ∧
        IsGluingOn o (Surface.Hyperelliptic.standardClosedOriented g).orientation
          (Ψ ∘ Φ.map) 0 1 := by
  obtain ⟨W, hW, ht⟩ := exists_isOfType_one_circle g
  have h := isGluing_glue W disc.reverse
  obtain ⟨d, hd, hdi, hdd, hdint, hdb, hds⟩ := exists_plane_glue_cap W
  have hX : Hom.mk (glue W disc.reverse) = closedSurface g := by
    unfold closedSurface
    rw [← hW]
    exact (Hom.comp_eq_of_isComp ⟨W, cap, _, _, _, rfl, rfl, rfl, h⟩).symm
  have hXc := connectedSpace_of_card_connectedComponents_eq_one (glue W disc.reverse)
    ((Hom.compCount_mk _).symm.trans (hX ▸ compCount_closedSurface g))
  have hXg : ∀ c, genus (glue W disc.reverse) c = g := fun c => by
    have hs := (Hom.genusSum_mk _).symm.trans (hX ▸ genusSum_closedSurface g)
    rw [← hs]
    exact (Fintype.sum_eq_single c fun c' hc' => (hc' (Subsingleton.elim _ _)).elim).symm
  obtain ⟨W₀, e₀, hc₀, hg₀, he₀⟩ := Surface.exists_closedBordism_of_isOfType
    (Surface.Hyperelliptic.standardClosedOriented g).orientation
    (Surface.Hyperelliptic.standardClosedOriented g).isOfType
  obtain ⟨ψ, hψ, -, -⟩ := equiv_of_genus_eq (glue W disc.reverse) W₀
    fun c c' => (hXg c).trans (hg₀ c').symm
  have hcap : Surface.IsOfType disc.reverse.carrier 0 1 0 := by
    have : ConnectedSpace disc.reverse.carrier := connectedSpace_disc
    obtain ⟨c₀⟩ : Nonempty (ConnectedComponents disc.reverse.carrier) :=
      ⟨ConnectedComponents.mk (Classical.arbitrary disc.reverse.carrier)⟩
    have h0 : genus disc.reverse c₀ = 0 := (genus_reverse disc c₀).trans (genus_disc c₀)
    have hc := isOfType_carrier_of_connectedSpace disc.reverse c₀
    rwa [show Fintype.card (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) = 0 from
      card_circles_unit, card_circles_circle, Nat.add_zero, h0] at hc
  have hWb : (𝓡∂ 2).boundary W.carrier = W.outCollar '' {p | p.1.1 0 = 0} := by
    rw [W.boundary_eq, union_eq_right]
    rintro _ ⟨p, -⟩
    exact isEmptyElim p.2
  have hXb : (𝓡∂ 2).boundary (glue W disc.reverse).carrier = ∅ := by
    rw [(glue W disc.reverse).boundary_eq]
    refine eq_empty_of_forall_notMem ?_
    rintro _ (⟨p, -, -⟩ | ⟨p, -, -⟩) <;> exact isEmptyElim p.2
  let Φ : DiscFilling W.orientation (glue W disc.reverse).orientation :=
    { map := glueInl W disc.reverse
      disc := d
      contMDiff_map := h.contMDiff_left
      injective_map := h.injective_left
      preserves := preserves_left_of_isGluing h
      contMDiff_disc := hd
      injective_disc := hdi
      bijective_mfderiv_disc := hdd
      interior_disc := hdint
      range_map := ((congrArg compl hdb).trans (compl_compl _)).symm
      image_boundary := (congrArg _ hWb).trans (hds.symm.trans (by rw [hXb, empty_union])) }
  have hglue : IsGluingOn W.orientation (Surface.Hyperelliptic.standardClosedOriented g).orientation
      ((ψ.trans e₀.symm) ∘ glueInl W disc.reverse ∘ Diffeomorph.refl (𝓡∂ 2) W.carrier ∞) 0 1 :=
    isGluingOn_of_isGluing h (Manifold.Orientation.Preserves.id W.orientation)
      (hψ.diffeomorph_trans he₀.diffeomorph_symm)
      (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]) hcap
      (isConnected_boundary_of_isOfType ht)
  exact ⟨W.carrier, _, _, _, W.orientation, (glue W disc.reverse).carrier, _, _, _,
    (glue W disc.reverse).orientation, Φ, ψ.trans e₀.symm, ht, hXb,
    hψ.diffeomorph_trans he₀.diffeomorph_symm, hglue⟩

end StableMappingClass
