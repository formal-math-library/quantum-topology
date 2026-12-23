/-
A smoothly embedded sphere is the image of the round sphere under a diffeomorphism of a
neighbourhood of the round sphere.
-/
import Canon.Lemmas.Schoenflies.SmoothCollar

/-!
# A smooth collar of a smoothly embedded sphere

Let `g` be a smooth map near the unit sphere of a Euclidean space which is injective on the
sphere, constant along the rays to first order, and whose derivative is injective on the tangent
spaces of the sphere.  The map `Φ y = g y + ((‖y‖² - 1) / 2) • ν y`, with `ν` the cofactor field
of `g`, agrees with `g` on the sphere, is smooth, and is injective with invertible derivative on
a neighbourhood of the sphere (`Schoenflies.exists_collar_of_transverse` proves the topological
part of this).  After a reflection of the source, its Jacobian determinant is positive: the
image of the sphere under `g` is the image of the round sphere under an orientation-preserving
diffeomorphism of a neighbourhood of the round sphere onto an open set.

## Main results

* `Schoenflies.exists_injOn_nhds_sphere_of_transverse`: the map `Φ` for a transverse field `ν`.
* `Schoenflies.exists_det_pos_nhds_sphere`: the orientation-preserving form, for the cofactor
  field.
-/

open Set Metric Topology Filter Matrix Module
open scoped Manifold ContDiff

namespace Schoenflies

section Transverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A smooth collar from a transverse field.**  Let `g` and `ν` be smooth maps on an open
neighbourhood `U` of the unit sphere of a finite-dimensional inner product space `E`, with values
in `E`.  Suppose that `g` is injective on the sphere and that `ν` is transverse to `g` along the
sphere: at each point `x` of the sphere the linear map `w ↦ Dg(x) w + ⟨x, w⟩ ν(x)` is injective.
Then there are an open neighbourhood `V` of the sphere and a map `Φ`, smooth and injective on
`V` with invertible derivative there, which agrees with `g` on the sphere. -/
theorem exists_injOn_nhds_sphere_of_transverse {g ν : E → E} {U : Set E} (hU : IsOpen U)
    (hSU : sphere (0 : E) 1 ⊆ U) (hg : ContDiffOn ℝ ∞ g U) (hν : ContDiffOn ℝ ∞ ν U)
    (hinj : InjOn g (sphere (0 : E) 1))
    (htrans : ∀ x ∈ sphere (0 : E) 1, ∀ w : E, fderiv ℝ g x w + inner ℝ x w • ν x = 0 → w = 0) :
    ∃ (V : Set E) (Φ : E → E), IsOpen V ∧ sphere (0 : E) 1 ⊆ V ∧ ContDiffOn ℝ ∞ Φ V ∧
      InjOn Φ V ∧ (∀ x ∈ V, (fderiv ℝ Φ x).det ≠ 0) ∧ ∀ x ∈ sphere (0 : E) 1, Φ x = g x := by
  classical
  set Φ : E → E := fun y => g y + ((‖y‖ ^ 2 - 1) / 2) • ν y with hΦ
  have hΦS : ∀ x ∈ sphere (0 : E) 1, Φ x = g x := by
    intro x hx
    have hxn : ‖x‖ = 1 := by simpa using hx
    simp [hΦ, hxn]
  have hΦc : ContDiffOn ℝ ∞ Φ U := by
    have h3 : ContDiff ℝ ∞ (fun y : E => (‖y‖ ^ 2 - 1) / 2) :=
      ((contDiff_norm_sq ℝ).sub contDiff_const).div_const 2
    exact hg.add (h3.contDiffOn.smul hν)
  have hΦat : ∀ x ∈ U, ContDiffAt ℝ ∞ Φ x := fun x hx => hΦc.contDiffAt (hU.mem_nhds hx)
  have hΦd : ∀ x ∈ sphere (0 : E) 1,
      HasFDerivAt Φ (fderiv ℝ g x + (innerSL ℝ x).smulRight (ν x)) x := by
    intro x hx
    have hxU := hSU hx
    have hxn : ‖x‖ = 1 := by simpa using hx
    have h1 : HasFDerivAt g (fderiv ℝ g x) x :=
      ((hg.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt ν (fderiv ℝ ν x) x :=
      ((hν.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun y : E => (‖y‖ ^ 2 - 1) / 2) (innerSL ℝ x) x := by
      have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1).const_mul (1 / 2 : ℝ)
      have hfun : (fun y : E => (‖y‖ ^ 2 - 1) / 2) = fun y => 1 / 2 * (‖y‖ ^ 2 - 1) := by
        funext y
        ring
      rw [hfun]
      refine h.congr_fderiv ?_
      ext w
      simp
    have h4 := h1.add (h3.smul h2)
    refine h4.congr_fderiv ?_
    rw [hxn]
    simp
  -- the derivative is invertible along the sphere
  have hdetS : ∀ x ∈ sphere (0 : E) 1, (fderiv ℝ Φ x).det ≠ 0 := by
    intro x hx
    rw [(hΦd x hx).fderiv]
    set L : E →L[ℝ] E := fderiv ℝ g x + (innerSL ℝ x).smulRight (ν x) with hL
    have hLinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      refine htrans x hx w ?_
      simpa [hL] using hw
    intro h0
    rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot] at h0
    exact h0 (LinearMap.ker_eq_bot.2 hLinj)
  -- the set where the derivative is invertible is open
  set G : Set E := {y | y ∈ U ∧ (fderiv ℝ Φ y).det ≠ 0} with hG
  have hdetc : ContinuousOn (fun y => (fderiv ℝ Φ y).det) U := by
    have h1 : ContinuousOn (fderiv ℝ Φ) U :=
      (hΦc.fderiv_of_isOpen hU (m := ∞) (by simp)).continuousOn
    exact ContinuousLinearMap.continuous_det.comp_continuousOn h1
  have hGo : IsOpen G := by
    have h1 : IsOpen (U ∩ (fun y => (fderiv ℝ Φ y).det) ⁻¹' {0}ᶜ) :=
      hdetc.isOpen_inter_preimage hU isOpen_compl_singleton
    exact h1
  have hSG : sphere (0 : E) 1 ⊆ G := fun x hx => ⟨hSU hx, hdetS x hx⟩
  -- injectivity near the sphere
  have hlocal : ∀ x ∈ sphere (0 : E) 1, ∃ e : OpenPartialHomeomorph E E,
      x ∈ e.source ∧ (e : E → E) = Φ := by
    intro x hx
    have hd : HasFDerivAt Φ
        (((fderiv ℝ Φ x).toContinuousLinearEquivOfDetNeZero (hdetS x hx) : E ≃L[ℝ] E) :
          E →L[ℝ] E) x := by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact ((hΦat x (hSU hx)).differentiableAt (by simp)).hasFDerivAt
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    exact ⟨(hΦat x (hSU hx)).toOpenPartialHomeomorph Φ hd hn,
      (hΦat x (hSU hx)).mem_toOpenPartialHomeomorph_source hd hn, rfl⟩
  have hinjS : InjOn Φ (sphere (0 : E) 1) := by
    intro x hx y hy hxy
    rw [hΦS x hx, hΦS y hy] at hxy
    exact hinj hx hy hxy
  obtain ⟨t, hto, hSt, htinj⟩ := hinjS.exists_isOpen_superset (isCompact_sphere 0 1)
    (fun x hx => (hΦat x (hSU hx)).continuousAt) (fun x hx => by
      obtain ⟨e, hxe, he⟩ := hlocal x hx
      refine ⟨e.source, e.open_source.mem_nhds hxe, ?_⟩
      rw [← he]
      exact e.injOn)
  exact ⟨t ∩ G, Φ, hto.inter hGo, fun x hx => ⟨hSt hx, hSG hx⟩,
    hΦc.mono fun x hx => hx.2.1, htinj.mono inter_subset_left, fun x hx => hx.2.2, hΦS⟩

end Transverse

section Cofactor

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The cofactor field of a smooth map is smooth. -/
theorem contDiffOn_cofactorField_top {g : EuclideanSpace ℝ m → EuclideanSpace ℝ m}
    {U : Set (EuclideanSpace ℝ m)} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (cofactorField g) U := by
  have hJ : ∀ i j, ContDiffOn ℝ ∞
      (fun y => (Matrix.of fun i j => fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ)) i) i j)
      U := by
    intro i j
    have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ g y) U :=
      hg.fderiv_of_isOpen hU (by simp)
    have h2 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))) U :=
      h1.clm_apply contDiffOn_const
    exact contDiffOn_euclidean.mp h2 i
  rw [contDiffOn_euclidean]
  intro i
  have : (fun y => cofactorField g y i) = fun y => ∑ j,
      (Matrix.of fun i j => fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ)) i).adjugate j i *
        y j := by
    funext y
    simp [cofactorField, Matrix.mulVec, dotProduct]
  rw [this]
  refine ContDiffOn.sum fun j _ => ?_
  refine (contDiffOn_matrix_adjugate hJ j i).mul ?_
  exact contDiffOn_euclidean.mp contDiffOn_id j

/-- **A smoothly embedded sphere is the image of the round sphere under an
orientation-preserving diffeomorphism of a neighbourhood of the round sphere.**  Let `g` be a
smooth map near the unit sphere of a Euclidean space of dimension at least two which is
injective on the sphere, constant along the rays to first order, and whose derivative is
injective on the tangent spaces of the sphere.  Then there are an open neighbourhood `V` of the
unit sphere and a map `Φ`, smooth and injective on `V` with positive Jacobian determinant there,
which carries the unit sphere onto its image under `g`. -/
theorem exists_det_pos_nhds_sphere [Nontrivial m]
    {g : EuclideanSpace ℝ m → EuclideanSpace ℝ m}
    {U : Set (EuclideanSpace ℝ m)} (hU : IsOpen U)
    (hSU : sphere (0 : EuclideanSpace ℝ m) 1 ⊆ U) (hg : ContDiffOn ℝ ∞ g U)
    (hinj : InjOn g (sphere (0 : EuclideanSpace ℝ m) 1))
    (hrad : ∀ x ∈ sphere (0 : EuclideanSpace ℝ m) 1, fderiv ℝ g x x = 0)
    (hker : ∀ x ∈ sphere (0 : EuclideanSpace ℝ m) 1, ∀ w,
      fderiv ℝ g x w = 0 → inner ℝ x w = 0 → w = 0) :
    ∃ (V : Set (EuclideanSpace ℝ m)) (Φ : EuclideanSpace ℝ m → EuclideanSpace ℝ m),
      IsOpen V ∧ sphere (0 : EuclideanSpace ℝ m) 1 ⊆ V ∧ ContDiffOn ℝ ∞ Φ V ∧ InjOn Φ V ∧
      (∀ x ∈ V, 0 < (fderiv ℝ Φ x).det) ∧
      Φ '' sphere (0 : EuclideanSpace ℝ m) 1 = g '' sphere (0 : EuclideanSpace ℝ m) 1 := by
  obtain ⟨V, Φ, hV, hSV, hΦ, hΦinj, hdet, hΦS⟩ := exists_injOn_nhds_sphere_of_transverse hU hSU
    hg (contDiffOn_cofactorField_top hU hg) hinj fun x hx w hw => by
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp at hx
      exact eq_zero_of_fderiv_add_inner_smul_cofactorField hx0 (hrad x hx) (hker x hx) hw
  have himg : Φ '' sphere (0 : EuclideanSpace ℝ m) 1 = g '' sphere (0 : EuclideanSpace ℝ m) 1 :=
    image_congr hΦS
  have hdetc : ContinuousOn (fun y => (fderiv ℝ Φ y).det) V :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hΦ.fderiv_of_isOpen hV (m := ∞) (by simp)).continuousOn
  have hpos : IsOpen {y | y ∈ V ∧ 0 < (fderiv ℝ Φ y).det} := by
    have h1 : IsOpen (V ∩ (fun y => (fderiv ℝ Φ y).det) ⁻¹' Ioi 0) :=
      hdetc.isOpen_inter_preimage hV isOpen_Ioi
    exact h1
  have hneg : IsOpen {y | y ∈ V ∧ (fderiv ℝ Φ y).det < 0} := by
    have h1 : IsOpen (V ∩ (fun y => (fderiv ℝ Φ y).det) ⁻¹' Iio 0) :=
      hdetc.isOpen_inter_preimage hV isOpen_Iio
    exact h1
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ m) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace]
    exact_mod_cast Fintype.one_lt_card
  have hconn : IsPreconnected (sphere (0 : EuclideanSpace ℝ m) 1) :=
    (isConnected_sphere hrank 0 zero_le_one).isPreconnected
  have hcover : sphere (0 : EuclideanSpace ℝ m) 1 ⊆
      {y | y ∈ V ∧ 0 < (fderiv ℝ Φ y).det} ∪ {y | y ∈ V ∧ (fderiv ℝ Φ y).det < 0} := by
    intro x hx
    rcases lt_or_gt_of_ne (hdet x (hSV hx)) with h | h
    · exact Or.inr ⟨hSV hx, h⟩
    · exact Or.inl ⟨hSV hx, h⟩
  have hdisj : Disjoint {y | y ∈ V ∧ 0 < (fderiv ℝ Φ y).det}
      {y | y ∈ V ∧ (fderiv ℝ Φ y).det < 0} :=
    disjoint_left.2 fun y hy hy' => lt_asymm hy.2 hy'.2
  rcases hconn.subset_or_subset hpos hneg hdisj hcover with h | h
  · exact ⟨_, Φ, hpos, h, hΦ.mono fun x hx => hx.1, hΦinj.mono fun x hx => hx.1,
      fun x hx => hx.2, himg⟩
  · -- compose with a reflection
    obtain ⟨i⟩ : Nonempty m := inferInstance
    set K : Submodule ℝ (EuclideanSpace ℝ m) := (ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ with hK
    set ρ : EuclideanSpace ℝ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ m := K.reflection with hρ
    have hρdet : LinearMap.det (ρ.toLinearEquiv : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m)
        = -1 := by
      have h1 : finrank ℝ Kᗮ = 1 := by
        rw [hK, Submodule.orthogonal_orthogonal]
        exact finrank_span_singleton (by simp)
      have h2 := K.det_reflection
      rw [h1, pow_one] at h2
      exact h2
    have hρn : ∀ x, ‖ρ x‖ = ‖x‖ := ρ.norm_map
    have hρd : ∀ x, HasFDerivAt (ρ : EuclideanSpace ℝ m → EuclideanSpace ℝ m)
        (ρ.toContinuousLinearEquiv : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) x := fun x =>
      ρ.toContinuousLinearEquiv.hasFDerivAt
    have hρc : ContDiff ℝ ∞ (ρ : EuclideanSpace ℝ m → EuclideanSpace ℝ m) :=
      ρ.toContinuousLinearEquiv.contDiff
    set W : Set (EuclideanSpace ℝ m) := {y | y ∈ V ∧ (fderiv ℝ Φ y).det < 0} with hW
    refine ⟨ρ ⁻¹' W, Φ ∘ ρ, hneg.preimage ρ.continuous, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
    · refine h (mem_sphere_zero_iff_norm.2 ?_)
      rw [hρn]
      exact mem_sphere_zero_iff_norm.1 hx
    · exact (hΦ.mono fun x hx => hx.1).comp hρc.contDiffOn fun x hx => hx
    · intro x hx y hy hxy
      exact ρ.injective (hΦinj hx.1 hy.1 hxy)
    · intro x hx
      have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (ρ x)) (ρ x) :=
        ((hΦ.contDiffAt (hV.mem_nhds hx.1)).differentiableAt (by simp)).hasFDerivAt
      rw [(hΦd.comp x (hρd x)).fderiv, ContinuousLinearMap.det,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      have h3 : LinearMap.det ((ρ.toContinuousLinearEquiv : EuclideanSpace ℝ m →L[ℝ]
          EuclideanSpace ℝ m) : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m) = -1 := hρdet
      rw [h3]
      have h4 : (fderiv ℝ Φ (ρ x)).det < 0 := hx.2
      rw [ContinuousLinearMap.det] at h4
      linarith
    · rw [image_comp, ← himg]
      congr 1
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine mem_sphere_zero_iff_norm.2 ?_
        rw [hρn]
        exact mem_sphere_zero_iff_norm.1 hx
      · intro hy
        refine ⟨ρ.symm y, mem_sphere_zero_iff_norm.2 ?_, ρ.apply_symm_apply y⟩
        rw [ρ.symm.norm_map]
        exact mem_sphere_zero_iff_norm.1 hy

end Cofactor

end Schoenflies
