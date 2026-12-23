/-
Frame bands modulo a lattice: thin bands along the cores of a family of bands, turned by angles.
-/
import Canon.Lemmas.Skein.CoverGerm
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Skein.CoverFrame.Core

/-!
# Frame bands modulo a lattice

Let `π : ℝ³ → M` be a cover with fibres the cosets of a subgroup `Γ` (`Skein.IsLatticeCover`)
and `b` a family of germs of bands modulo `Γ` in `ℝ³`.  Along the core of each band the normal
part `Skein.coreNormal b i τ` of the derivative of the band across its core, and its quarter turn
about the core, form a frame of the planes normal to the core.  The *frame band*
`Skein.frameBand b w θ` is the straight band of half-width `w` along the same cores whose
cross-section at the parameter `τ` of the `i`-th core is the normal turned by the angle `θ i τ`.

## Main results

* `Skein.IsLatticeCover.exists_pos_forall_le_norm`: the subgroup of a cover is discrete;
  `Skein.IsLatticeCover.exists_period`: a band is shifted by one element of the subgroup when its
  parameter advances by a period.
* `Skein.IsLatticeCover.isBandFamilyMod_of_isBandFamily`: smooth maps upstairs whose images
  downstairs are a family of bands form a family of bands modulo the subgroup.
* `Skein.IsLatticeCover.isBandGermMod_frameBand`,
  `Skein.IsLatticeCover.exists_pos_forall_isBandFamilyMod_frameBand`: frame bands turned by an
  angle system (`Skein.IsAngleSystem`: smooth angles advancing by full turns over a period) are
  germs of bands, and families of bands for all small widths.
* `Skein.IsLatticeCover.isotopic_frameBand`: angle systems with the same advances give isotopic
  framed links downstairs.
* `Skein.IsLatticeCover.isotopic_link_frameBand_of_inner_pos`,
  `Skein.IsLatticeCover.isotopic_link_frameBand_zero`: a family of bands is isotopic to a frame
  band on the same cores whose turned normal has a positive inner product with its derivative
  across the cores, in particular to its own frame band without turning.
* `Skein.IsLatticeCover.exists_isAngleSystem_inner_pos`: for two families of bands with the same
  cores, the polar angles of the second in the frame of the first.
-/

open Set Filter Topology
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The fibres of a cover are discrete -/

section Discrete

variable [IsManifold I ∞ M]

/-- The subgroup of a cover by a finite-dimensional space is discrete: its nonzero elements have
norm bounded below. -/
theorem IsLatticeCover.exists_pos_forall_le_norm [FiniteDimensional ℝ V] {π : V → M}
    {Γ : AddSubgroup V} (hπ : IsLatticeCover I π Γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ γ ∈ Γ, γ ≠ 0 → r ≤ ‖γ‖ := by
  obtain ⟨U, hU, hinj⟩ := exists_nhds_injOn_of_injective_mfderiv hπ.1 (hπ.2.1 0)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨r, hr, fun γ hγ hne => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have h1 : γ ∈ U := hrU (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
  have h0 : (0 : V) ∈ U := mem_of_mem_nhds hU
  exact hne (hinj h1 h0 ((hπ.2.2.2 γ 0).2 (by simpa using hγ)))

/-- A continuous map from a connected space into a cover space whose differences of values lie
in the subgroup of the cover has constant differences: if `g x - g y ∈ Γ` for all `x`, `y`, then
`g` is constant. -/
theorem IsLatticeCover.eq_of_forall_sub_mem [FiniteDimensional ℝ V] {π : V → M}
    {Γ : AddSubgroup V} (hπ : IsLatticeCover I π Γ) {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {g : X → V} (hg : Continuous g) (hmem : ∀ x, g x ∈ Γ) (x y : X) :
    g x = g y := by
  obtain ⟨r, hr, hΓ⟩ := hπ.exists_pos_forall_le_norm
  have hloc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h1 : ∀ᶠ x' in 𝓝 x, ‖g x' - g x‖ < r :=
      (hg.continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const
        (by simpa using hr)
    filter_upwards [h1] with x' hx'
    by_contra hne
    exact absurd (hΓ _ (Γ.sub_mem (hmem x') (hmem x)) (sub_ne_zero.2 hne)) (not_le.2 hx')
  exact hloc.apply_eq_of_preconnectedSpace x y

end Discrete

/-- A family of smooth maps into the cover space whose images downstairs form a family of bands
is a family of bands modulo the subgroup of the cover. -/
theorem IsLatticeCover.isBandFamilyMod_of_isBandFamily {π : V → M} {Γ : AddSubgroup V}
    (hπ : IsLatticeCover I π Γ) {n : ℕ} {b : Fin n → ℝ × ℝ → V} (hsm : ∀ i, ContDiff ℝ ∞ (b i))
    (h : IsBandFamily I fun i p => π (b i p)) : IsBandFamilyMod Γ b := by
  obtain ⟨-, h2, h3, h4, -⟩ := h
  refine ⟨hsm, fun i s t => (hπ.2.2.2 _ _).1 (h2 i s t), fun i s t ht => ?_,
    fun i j s t s' t' ht ht' hmem => h4 i j s t s' t' ht ht' ((hπ.2.2.2 _ _).2 hmem)⟩
  have hb' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) (b i) (s, t) :=
    (hsm i).contMDiff.mdifferentiableAt (by simp)
  have hπ' : MDifferentiableAt 𝓘(ℝ, V) I π (b i (s, t)) := hπ.1.mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p => π (b i p)) (s, t) =
      (mfderiv 𝓘(ℝ, V) I π (b i (s, t))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) (b i) (s, t)) :=
    mfderiv_comp (s, t) hπ' hb'
  have hinj := h3 i s t ht
  rw [hcomp, ContinuousLinearMap.coe_comp] at hinj
  have := Function.Injective.of_comp hinj
  rwa [mfderiv_eq_fderiv] at this

/-! ### Periods -/

/-- A band of a family of germs of bands modulo the subgroup of a cover is shifted by one element
of the subgroup when the first variable advances by `1`. -/
theorem IsLatticeCover.exists_period [IsManifold I ∞ M] [FiniteDimensional ℝ V] {π : V → M}
    {Γ : AddSubgroup V} (hπ : IsLatticeCover I π Γ) {f : ℝ × ℝ → V} (hf : Continuous f)
    (hmem : ∀ s t, f (s + 1, t) - f (s, t) ∈ Γ) :
    ∃ γ ∈ Γ, ∀ p : ℝ × ℝ, f (p.1 + 1, p.2) = f p + γ := by
  have hg : Continuous fun p : ℝ × ℝ => f (p.1 + 1, p.2) - f p :=
    (hf.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).sub hf
  refine ⟨f (0 + 1, 0) - f (0, 0), hmem 0 0, fun p => ?_⟩
  have h := hπ.eq_of_forall_sub_mem hg (fun p => hmem p.1 p.2) p (0, 0)
  simp only at h
  rw [← h]
  abel

/-- The derivative of a map of the plane which is shifted by a constant when the first variable
advances by `1` has period `1` in the first variable. -/
theorem fderiv_add_one_of_period {f : ℝ × ℝ → V} {γ : V}
    (hper : ∀ p : ℝ × ℝ, f (p.1 + 1, p.2) = f p + γ) (s t : ℝ) :
    fderiv ℝ f (s + 1, t) = fderiv ℝ f (s, t) := by
  have h1 : (fun p : ℝ × ℝ => f (p + (1, 0))) = fun p => f p + γ := by
    funext p
    rw [← hper p]
    congr 1
    ext <;> simp
  have h2 : fderiv ℝ (fun p : ℝ × ℝ => f (p + (1, 0))) (s, t) = fderiv ℝ f ((s, t) + (1, 0)) :=
    fderiv_comp_add_right (1, 0)
  rw [h1, fderiv_add_const] at h2
  rw [h2]
  simp

/-! ### The frame along the cores -/

section Frame

variable {n : ℕ}

/-- The velocity of the core `τ ↦ b i (τ, 0)` of the band `b i` at the parameter `τ`. -/
def coreVel (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (b i) (τ, 0) (1, 0)

/-- The derivative of the band `b i` across its core at the parameter `τ`. -/
def coreField (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (b i) (τ, 0) (0, 1)

/-- The part normal to the core of the derivative of the band `b i` across its core. -/
def coreNormal (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  Knot.normalPart (coreVel b i τ) (coreField b i τ)

/-- The normal `coreNormal b i τ` turned about the core by the angle `θ i τ`. -/
def frameField (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (θ : Fin n → ℝ → ℝ) (i : Fin n)
    (τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Knot.normalRot (coreVel b i τ) (coreNormal b i τ) (θ i τ)

/-- The frame band of half-width `w` along the cores of the family `b`, turned by the angles `θ`:
the straight band `(τ, s) ↦ b i (τ, 0) + (w s) • frameField b θ i τ`. -/
def frameBand (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (w : ℝ) (θ : Fin n → ℝ → ℝ)
    (i : Fin n) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  b i (p.1, 0) + (w * p.2) • frameField b θ i p.1

variable {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n}

/-- The two partial derivatives of a smooth map of the plane are the derivatives of its
restrictions to the coordinate lines. -/
theorem hasDerivAt_fst_of_contDiff {f : ℝ × ℝ → V} (hf : ContDiff ℝ ∞ f) (s t : ℝ) :
    HasDerivAt (fun r : ℝ => f (r, t)) (fderiv ℝ f (s, t) (1, 0)) s := by
  have hline : HasDerivAt (fun r : ℝ => ((r, t) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  exact ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt s hline

/-- The derivative of a smooth map of the plane along the second coordinate line. -/
theorem hasDerivAt_snd_of_contDiff {f : ℝ × ℝ → V} (hf : ContDiff ℝ ∞ f) (s t : ℝ) :
    HasDerivAt (fun r : ℝ => f (s, r)) (fderiv ℝ f (s, t) (0, 1)) t := by
  have hline : HasDerivAt (fun r : ℝ => ((s, r) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  exact ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t hline

/-- The velocity of the core is smooth. -/
theorem contDiff_coreVel (hsm : ContDiff ℝ ∞ (b i)) : ContDiff ℝ ∞ (coreVel b i) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ (b i)) := hsm.fderiv_right (by simp)
  exact (h1.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const

/-- The derivative across the core is smooth. -/
theorem contDiff_coreField (hsm : ContDiff ℝ ∞ (b i)) : ContDiff ℝ ∞ (coreField b i) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ (b i)) := hsm.fderiv_right (by simp)
  exact (h1.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const

/-- The velocity of the core is the derivative of the core. -/
theorem hasDerivAt_core (hsm : ContDiff ℝ ∞ (b i)) (τ : ℝ) :
    HasDerivAt (fun r : ℝ => b i (r, 0)) (coreVel b i τ) τ :=
  hasDerivAt_fst_of_contDiff hsm τ 0

/-- The velocity of the core of a germ of a band does not vanish. -/
theorem coreVel_ne_zero {τ : ℝ} (hinj : Function.Injective (fderiv ℝ (b i) (τ, 0))) :
    coreVel b i τ ≠ 0 := by
  intro h
  have := hinj (a₁ := ((1 : ℝ), (0 : ℝ))) (a₂ := 0) (by rw [map_zero]; exact h)
  simp [Prod.ext_iff] at this

/-- The derivative of a germ of a band across its core is not tangent to the core. -/
theorem coreField_ne_smul {τ : ℝ} (hinj : Function.Injective (fderiv ℝ (b i) (τ, 0))) (c : ℝ) :
    coreField b i τ ≠ c • coreVel b i τ := by
  intro h
  have h1 : fderiv ℝ (b i) (τ, 0) ((0 : ℝ), (1 : ℝ)) =
      fderiv ℝ (b i) (τ, 0) ((c : ℝ), (0 : ℝ)) := by
    have e : ((c, 0) : ℝ × ℝ) = c • ((1 : ℝ), (0 : ℝ)) := by simp
    rw [e, map_smul]
    exact h
  have := hinj h1
  simp [Prod.ext_iff] at this

/-- The normal of the core is normal to the core. -/
theorem inner_coreNormal_coreVel {τ : ℝ} (hinj : Function.Injective (fderiv ℝ (b i) (τ, 0))) :
    ⟪coreNormal b i τ, coreVel b i τ⟫_ℝ = 0 :=
  Knot.inner_normalPart (coreVel_ne_zero hinj) _

/-- The normal of the core of a germ of a band does not vanish. -/
theorem coreNormal_ne_zero {τ : ℝ} (hinj : Function.Injective (fderiv ℝ (b i) (τ, 0))) :
    coreNormal b i τ ≠ 0 :=
  Knot.normalPart_ne_zero fun c => coreField_ne_smul hinj c

/-- The normal of the core is smooth. -/
theorem contDiff_coreNormal (hsm : ContDiff ℝ ∞ (b i))
    (hinj : ∀ τ, Function.Injective (fderiv ℝ (b i) (τ, 0))) : ContDiff ℝ ∞ (coreNormal b i) :=
  Knot.contDiff_normalPart (contDiff_coreVel hsm) (contDiff_coreField hsm)
    fun τ => coreVel_ne_zero (hinj τ)

/-- The turned normal is normal to the core. -/
theorem inner_frameField_coreVel (θ : Fin n → ℝ → ℝ) {τ : ℝ}
    (hinj : Function.Injective (fderiv ℝ (b i) (τ, 0))) :
    ⟪frameField b θ i τ, coreVel b i τ⟫_ℝ = 0 :=
  Knot.inner_normalRot (inner_coreNormal_coreVel hinj) _

/-- The turned normal has the length of the normal. -/
theorem inner_frameField_self (θ : Fin n → ℝ → ℝ) {τ : ℝ}
    (hinj : Function.Injective (fderiv ℝ (b i) (τ, 0))) :
    ⟪frameField b θ i τ, frameField b θ i τ⟫_ℝ = ⟪coreNormal b i τ, coreNormal b i τ⟫_ℝ :=
  Knot.inner_normalRot_self (coreVel_ne_zero hinj) (inner_coreNormal_coreVel hinj) _

/-- The turned normal has positive squared length. -/
theorem inner_frameField_self_pos (θ : Fin n → ℝ → ℝ) {τ : ℝ}
    (hinj : Function.Injective (fderiv ℝ (b i) (τ, 0))) :
    0 < ⟪frameField b θ i τ, frameField b θ i τ⟫_ℝ := by
  rw [inner_frameField_self θ hinj]
  exact real_inner_self_pos.2 (coreNormal_ne_zero hinj)

/-- The turned normal depends smoothly on parameters: for smooth functions `τ` and `ϑ` of a
parameter `x`, the vector `coreNormal b i (τ x)` turned by the angle `ϑ x` is smooth in `x`. -/
theorem contDiff_normalRot_core {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hsm : ContDiff ℝ ∞ (b i)) (hinj : ∀ τ, Function.Injective (fderiv ℝ (b i) (τ, 0)))
    {τ ϑ : X → ℝ} (hτ : ContDiff ℝ ∞ τ) (hϑ : ContDiff ℝ ∞ ϑ) :
    ContDiff ℝ ∞ fun x => Knot.normalRot (coreVel b i (τ x)) (coreNormal b i (τ x)) (ϑ x) :=
  Knot.contDiff_normalRot ((contDiff_coreVel hsm).comp hτ)
    ((contDiff_coreNormal hsm hinj).comp hτ) hϑ fun x => coreVel_ne_zero (hinj (τ x))

/-- The frame band for smooth angles is smooth. -/
theorem contDiff_frameBand (hsm : ContDiff ℝ ∞ (b i))
    (hinj : ∀ τ, Function.Injective (fderiv ℝ (b i) (τ, 0))) (w : ℝ) {θ : Fin n → ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ (θ i)) : ContDiff ℝ ∞ (frameBand b w θ i) := by
  unfold frameBand frameField
  exact (hsm.comp (contDiff_fst.prodMk contDiff_const)).add
    ((contDiff_const.mul contDiff_snd).smul
      (contDiff_normalRot_core hsm hinj contDiff_fst (hθ.comp contDiff_fst)))

/-- The core of a frame band is the core of the band. -/
@[simp]
theorem frameBand_zero_right (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (w : ℝ)
    (θ : Fin n → ℝ → ℝ) (i : Fin n) (τ : ℝ) : frameBand b w θ i (τ, 0) = b i (τ, 0) := by
  simp [frameBand]

/-- The derivative of a frame band along its core. -/
theorem fderiv_frameBand_fst (hsm : ContDiff ℝ ∞ (b i))
    (hinj : ∀ τ, Function.Injective (fderiv ℝ (b i) (τ, 0))) (w : ℝ) {θ : Fin n → ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ (θ i)) (τ : ℝ) :
    fderiv ℝ (frameBand b w θ i) (τ, 0) (1, 0) = coreVel b i τ := by
  have d1 := hasDerivAt_fst_of_contDiff (contDiff_frameBand hsm hinj w hθ) τ 0
  have e : (fun r : ℝ => frameBand b w θ i (r, 0)) = fun r : ℝ => b i (r, 0) :=
    funext fun r => frameBand_zero_right b w θ i r
  rw [e] at d1
  exact d1.unique (hasDerivAt_core hsm τ)

/-- The derivative of a frame band across its core. -/
theorem fderiv_frameBand_snd (hsm : ContDiff ℝ ∞ (b i))
    (hinj : ∀ τ, Function.Injective (fderiv ℝ (b i) (τ, 0))) (w : ℝ) {θ : Fin n → ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ (θ i)) (τ : ℝ) :
    fderiv ℝ (frameBand b w θ i) (τ, 0) (0, 1) = w • frameField b θ i τ := by
  have d1 := hasDerivAt_snd_of_contDiff (contDiff_frameBand hsm hinj w hθ) τ 0
  have d2 : HasDerivAt (fun r : ℝ => frameBand b w θ i (τ, r)) (w • frameField b θ i τ) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => w * r) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul w
    have h2 := (h1.smul_const (frameField b θ i τ)).const_add (b i (τ, 0))
    exact h2
  exact d1.unique d2

/-- The derivative of a frame band of nonzero width is injective along its core. -/
theorem injective_fderiv_frameBand (hsm : ContDiff ℝ ∞ (b i))
    (hinj : ∀ τ, Function.Injective (fderiv ℝ (b i) (τ, 0))) {w : ℝ} (hw : w ≠ 0)
    {θ : Fin n → ℝ → ℝ} (hθ : ContDiff ℝ ∞ (θ i)) (τ : ℝ) :
    Function.Injective (fderiv ℝ (frameBand b w θ i) (τ, 0)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ hxy
  have hxy' : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [hxy', map_add, map_smul, map_smul, fderiv_frameBand_fst hsm hinj w hθ,
    fderiv_frameBand_snd hsm hinj w hθ] at hxy
  have h1 := congrArg (fun v => ⟪v, frameField b θ i τ⟫_ℝ) hxy
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_zero_left] at h1
  rw [real_inner_comm (frameField b θ i τ) (coreVel b i τ), inner_frameField_coreVel θ (hinj τ),
    mul_zero, zero_add] at h1
  have hy : y = 0 := by
    have hpos := inner_frameField_self_pos θ (hinj τ)
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hw
      · exact absurd h hpos.ne'
  rw [hy, zero_smul, add_zero] at hxy
  have hx : x = 0 := by
    rcases smul_eq_zero.1 hxy with h | h
    · exact h
    · exact absurd h (coreVel_ne_zero (hinj τ))
  rw [hx, hy]
  rfl

/-! ### Angle systems and germs of frame bands -/

/-- The functions `θ i` are smooth angles along the cores of `n` bands which advance by `k i`
full turns when the parameter of the `i`-th core advances by one period. -/
def IsAngleSystem (θ : Fin n → ℝ → ℝ) (k : Fin n → ℤ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (θ i)) ∧ ∀ i τ, θ i (τ + 1) = θ i τ + k i * (2 * Real.pi)

/-- The zero angles form an angle system without advance. -/
theorem isAngleSystem_zero : IsAngleSystem (0 : Fin n → ℝ → ℝ) 0 :=
  ⟨fun _ => contDiff_const, fun i τ => by simp⟩

/-- Convex combinations of two angle systems with the same advances are angle systems with
these advances. -/
theorem IsAngleSystem.lerp {θ₀ θ₁ : Fin n → ℝ → ℝ} {k : Fin n → ℤ} (h₀ : IsAngleSystem θ₀ k)
    (h₁ : IsAngleSystem θ₁ k) (u : ℝ) :
    IsAngleSystem (fun i τ => (1 - u) * θ₀ i τ + u * θ₁ i τ) k :=
  ⟨fun i => (contDiff_const.mul (h₀.1 i)).add (contDiff_const.mul (h₁.1 i)), fun i τ => by
    simp only [h₀.2, h₁.2]
    ring⟩

variable [IsManifold I ∞ M] {π : EuclideanSpace ℝ (Fin 3) → M}
  {Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))}

/-- The velocity of the core of a germ of a band modulo the subgroup of a cover has period
`1`. -/
theorem IsLatticeCover.coreVel_add_one (hπ : IsLatticeCover I π Γ) (hb : IsBandGermMod Γ b)
    (i : Fin n) (τ : ℝ) : coreVel b i (τ + 1) = coreVel b i τ := by
  obtain ⟨γ, -, hγ⟩ := hπ.exists_period (hb.1 i).continuous (hb.2.1 i)
  unfold coreVel
  rw [fderiv_add_one_of_period hγ]

/-- The derivative across the core of a germ of a band modulo the subgroup of a cover has period
`1`. -/
theorem IsLatticeCover.coreField_add_one (hπ : IsLatticeCover I π Γ) (hb : IsBandGermMod Γ b)
    (i : Fin n) (τ : ℝ) : coreField b i (τ + 1) = coreField b i τ := by
  obtain ⟨γ, -, hγ⟩ := hπ.exists_period (hb.1 i).continuous (hb.2.1 i)
  unfold coreField
  rw [fderiv_add_one_of_period hγ]

/-- The turned normal of a germ of a band modulo the subgroup of a cover has period `1`, for
angles which advance by full turns. -/
theorem IsLatticeCover.frameField_add_one (hπ : IsLatticeCover I π Γ) (hb : IsBandGermMod Γ b)
    {θ : Fin n → ℝ → ℝ} {k : Fin n → ℤ} (hθ : IsAngleSystem θ k) (i : Fin n) (τ : ℝ) :
    frameField b θ i (τ + 1) = frameField b θ i τ := by
  unfold frameField coreNormal
  rw [hπ.coreVel_add_one hb, hπ.coreField_add_one hb, hθ.2, Knot.normalRot_add_int_mul]

/-- Frame bands of nonzero width along the cores of germs of bands modulo the subgroup of a
cover, turned by an angle system, are germs of bands modulo the subgroup. -/
theorem IsLatticeCover.isBandGermMod_frameBand (hπ : IsLatticeCover I π Γ)
    (hb : IsBandGermMod Γ b) {w : ℝ} (hw : w ≠ 0) {θ : Fin n → ℝ → ℝ} {k : Fin n → ℤ}
    (hθ : IsAngleSystem θ k) : IsBandGermMod Γ (frameBand b w θ) := by
  refine ⟨fun i => contDiff_frameBand (hb.1 i) (hb.2.2.1 i) w (hθ.1 i), fun i s t => ?_,
    fun i s => injective_fderiv_frameBand (hb.1 i) (hb.2.2.1 i) hw (hθ.1 i) s,
    fun i j s s' h => ?_⟩
  · have e : frameBand b w θ i (s + 1, t) - frameBand b w θ i (s, t) =
        b i (s + 1, 0) - b i (s, 0) := by
      simp only [frameBand, hπ.frameField_add_one hb hθ]
      abel
    rw [e]
    exact hb.2.1 i s 0
  · rw [frameBand_zero_right, frameBand_zero_right] at h
    exact hb.2.2.2 i j s s' h

/-- The differences over a period of a frame band are those of the core. -/
theorem IsLatticeCover.frameBand_add_one_sub (hπ : IsLatticeCover I π Γ)
    (hb : IsBandGermMod Γ b) (w : ℝ) {θ : Fin n → ℝ → ℝ} {k : Fin n → ℤ}
    (hθ : IsAngleSystem θ k) (i : Fin n) (s t : ℝ) :
    frameBand b w θ i (s + 1, t) - frameBand b w θ i (s, t) = b i (s + 1, 0) - b i (s, 0) := by
  simp only [frameBand, hπ.frameField_add_one hb hθ]
  abel

variable [T2Space M]

/-- **Thin frame bands are bands.**  Along the cores of germs of bands modulo the subgroup of a
cover, the frame bands turned by an angle system are families of bands modulo the subgroup for
all small enough positive widths. -/
theorem IsLatticeCover.exists_pos_forall_isBandFamilyMod_frameBand (hπ : IsLatticeCover I π Γ)
    (hb : IsBandGermMod Γ b) {θ : Fin n → ℝ → ℝ} {k : Fin n → ℤ} (hθ : IsAngleSystem θ k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε → IsBandFamilyMod Γ (frameBand b w θ) := by
  have hgerm : IsBandGermMod Γ (frameBand b 1 θ) := hπ.isBandGermMod_frameBand hb one_ne_zero hθ
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_isBandFamily_thinBand (I := I)
    (Φ := fun _ i p => π (frameBand b 1 θ i p))
    (fun i => hπ.1.comp ((hgerm.1 i).comp contDiff_snd).contMDiff)
    (fun u _ => hπ.isBandGerm hgerm)
  refine ⟨ε, hε, fun w hw hwε => ?_⟩
  have hw' := h 0 (left_mem_Icc.2 zero_le_one) w hw hwε
  have e : thinBand w (fun i p => π (frameBand b 1 θ i p)) =
      fun i p => π (frameBand b w θ i p) := by
    funext i p
    obtain ⟨s, t⟩ := p
    rw [thinBand_apply]
    simp [frameBand]
  rw [e] at hw'
  exact hπ.isBandFamilyMod_of_isBandFamily
    (fun i => contDiff_frameBand (hb.1 i) (hb.2.2.1 i) w (hθ.1 i)) hw'

/-- **Angle systems with the same advances.**  Two frame bands along the same cores, turned by
angle systems with the same advances, sweep out isotopic framed links downstairs. -/
theorem IsLatticeCover.isotopic_frameBand (hπ : IsLatticeCover I π Γ) (hb : IsBandGermMod Γ b)
    {θ₀ θ₁ : Fin n → ℝ → ℝ} {k : Fin n → ℤ} (hθ₀ : IsAngleSystem θ₀ k)
    (hθ₁ : IsAngleSystem θ₁ k) {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁)
    (h₀ : IsBandFamilyMod Γ (frameBand b w₀ θ₀)) (h₁ : IsBandFamilyMod Γ (frameBand b w₁ θ₁)) :
    (hπ.link h₀).IsotopicB (hπ.link h₁) := by
  set F : ℝ → Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun u =>
    frameBand b ((1 - u) * w₀ + u * w₁) (fun i τ => (1 - u) * θ₀ i τ + u * θ₁ i τ) with hF
  have hsm : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2 := by
    intro i
    simp only [hF, frameBand, frameField]
    have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
    have hτ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
    refine ((hb.1 i).comp (hτ.prodMk contDiff_const)).add ((((contDiff_const.sub hu).mul
      contDiff_const).add (hu.mul contDiff_const)).mul hs |>.smul ?_)
    exact contDiff_normalRot_core (hb.1 i) (hb.2.2.1 i) hτ
      (((contDiff_const.sub hu).mul ((hθ₀.1 i).comp hτ)).add (hu.mul ((hθ₁.1 i).comp hτ)))
  have hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGermMod Γ (F u) := by
    intro u hu
    have hw : (1 - u) * w₀ + u * w₁ ≠ 0 := by
      have h1 : 0 ≤ (1 - u) * w₀ := mul_nonneg (by linarith [hu.2]) hw₀.le
      have h2 : 0 ≤ u * w₁ := mul_nonneg hu.1 hw₁.le
      rcases le_or_gt u (1 / 2) with h | h
      · have : 0 < (1 - u) * w₀ := mul_pos (by linarith) hw₀
        linarith
      · have : 0 < u * w₁ := mul_pos (by linarith) hw₁
        linarith
    exact hπ.isBandGermMod_frameBand hb hw (hθ₀.lerp hθ₁ u)
  have e0 : F 0 = frameBand b w₀ θ₀ := by
    funext i p
    simp [hF, frameBand, frameField]
  have e1 : F 1 = frameBand b w₁ θ₁ := by
    funext i p
    simp [hF, frameBand, frameField]
  refine hπ.isotopic_of_isBandGermMod hsm hgerm ?_ ?_ ?_ ?_
  · rw [e0]
    exact h₀
  · rw [e1]
    exact h₁
  · rw [e0]
    rfl
  · rw [e1]
    rfl

/-- **A band and a frame band on the same side.**  Let `b` and `b'` be families of bands modulo
the subgroup of a cover with the same cores.  If along every core the derivative of `b'` across
the core has a positive inner product with the normal of `b` turned by the angle system `θ`,
then `b'` and the frame band of `b` turned by `θ` sweep out isotopic framed links downstairs. -/
theorem IsLatticeCover.isotopic_link_frameBand_of_inner_pos (hπ : IsLatticeCover I π Γ)
    (hb : IsBandFamilyMod Γ b) {b' : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb' : IsBandFamilyMod Γ b')
    (hcore : ∀ i s, b' i (s, 0) = b i (s, 0)) {θ : Fin n → ℝ → ℝ} {k : Fin n → ℤ}
    (hθ : IsAngleSystem θ k) {w : ℝ} (hw : 0 < w) (h : IsBandFamilyMod Γ (frameBand b w θ))
    (hpos : ∀ i s, 0 < ⟪coreField b' i s, frameField b θ i s⟫_ℝ) :
    (hπ.link hb').IsotopicB (hπ.link h) := by
  have hg := hb.isBandGermMod
  have hvel : ∀ i s, fderiv ℝ (b' i) (s, 0) (1, 0) = coreVel b i s := by
    intro i s
    have d1 := hasDerivAt_core (hb'.1 i) s
    have e : (fun r : ℝ => b' i (r, 0)) = fun r : ℝ => b i (r, 0) := funext fun r => hcore i r
    rw [e] at d1
    exact d1.unique (hasDerivAt_core (hb.1 i) s)
  refine hπ.isotopic_of_core_eq hb' h (fun i s t => ?_) (fun i s => ?_)
    (fun i s u hu x y hxy => ?_) rfl rfl
  · rw [hπ.frameBand_add_one_sub hg w hθ]
    obtain ⟨γ, -, hγ⟩ := hπ.exists_period (hb'.1 i).continuous (hb'.2.1 i)
    have h1 := hγ (s, t)
    have h2 := hγ (s, 0)
    simp only at h1 h2
    rw [h1, ← hcore, ← hcore, h2]
    abel
  · rw [frameBand_zero_right, hcore]
  · rw [hvel, fderiv_frameBand_snd (hb.1 i) (hg.2.2.1 i) w (hθ.1 i)] at hxy
    have h1 := congrArg (fun v => ⟪v, frameField b θ i s⟫_ℝ) hxy
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_zero_left] at h1
    rw [real_inner_comm (frameField b θ i s) (coreVel b i s),
      inner_frameField_coreVel θ (hg.2.2.1 i s), mul_zero, zero_add] at h1
    have ha := hpos i s
    have hR := inner_frameField_self_pos θ (hg.2.2.1 i s)
    have hcoef : 0 < (1 - u) * ⟪fderiv ℝ (b' i) (s, 0) (0, 1), frameField b θ i s⟫_ℝ +
        u * (w * ⟪frameField b θ i s, frameField b θ i s⟫_ℝ) := by
      have e1 : 0 ≤ (1 - u) * ⟪fderiv ℝ (b' i) (s, 0) (0, 1), frameField b θ i s⟫_ℝ :=
        mul_nonneg (by linarith [hu.2]) ha.le
      have e2 : 0 ≤ u * (w * ⟪frameField b θ i s, frameField b θ i s⟫_ℝ) :=
        mul_nonneg hu.1 (mul_pos hw hR).le
      rcases le_or_gt u (1 / 2) with h | h
      · have : 0 < (1 - u) * ⟪fderiv ℝ (b' i) (s, 0) (0, 1), frameField b θ i s⟫_ℝ :=
          mul_pos (by linarith) ha
        linarith
      · have : 0 < u * (w * ⟪frameField b θ i s, frameField b θ i s⟫_ℝ) :=
          mul_pos (by linarith) (mul_pos hw hR)
        linarith
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h hcoef.ne'

/-- **A band is isotopic to its thin frame band.**  A family of bands modulo the subgroup of a
cover and its frame band without turning sweep out isotopic framed links downstairs. -/
theorem IsLatticeCover.isotopic_link_frameBand_zero (hπ : IsLatticeCover I π Γ)
    (hb : IsBandFamilyMod Γ b) {w : ℝ} (hw : 0 < w)
    (h : IsBandFamilyMod Γ (frameBand b w (0 : Fin n → ℝ → ℝ))) :
    (hπ.link hb).IsotopicB (hπ.link h) := by
  refine hπ.isotopic_link_frameBand_of_inner_pos hb hb (fun _ _ => rfl) isAngleSystem_zero hw h
    fun i s => ?_
  have hinj := hb.isBandGermMod.2.2.1 i s
  have e : frameField b (0 : Fin n → ℝ → ℝ) i s = coreNormal b i s := by
    simp [frameField, Knot.normalRot_zero]
  have hT : ⟪coreVel b i s, coreNormal b i s⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_coreNormal_coreVel hinj
  rw [e, ← Knot.inner_normalPart_of_inner_eq_zero hT (coreField b i s)]
  exact real_inner_self_pos.2 (coreNormal_ne_zero hinj)

omit [T2Space M] in
/-- **The polar angles of a second framing.**  For two families of bands modulo the subgroup of
a cover with the same cores there is an angle system `θ` such that along every core the
derivative of the second family across the core has a positive inner product with the normal of
the first turned by `θ`. -/
theorem IsLatticeCover.exists_isAngleSystem_inner_pos (hπ : IsLatticeCover I π Γ)
    (hb : IsBandFamilyMod Γ b) {b' : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb' : IsBandFamilyMod Γ b')
    (hcore : ∀ i s, b' i (s, 0) = b i (s, 0)) :
    ∃ (θ : Fin n → ℝ → ℝ) (k : Fin n → ℤ), IsAngleSystem θ k ∧
      ∀ i s, 0 < ⟪coreField b' i s, frameField b θ i s⟫_ℝ := by
  have hg := hb.isBandGermMod
  have hg' := hb'.isBandGermMod
  have hvel : ∀ i s, coreVel b' i s = coreVel b i s := by
    intro i s
    have d1 := hasDerivAt_core (hb'.1 i) s
    have e : (fun r : ℝ => b' i (r, 0)) = fun r : ℝ => b i (r, 0) := funext fun r => hcore i r
    rw [e] at d1
    exact d1.unique (hasDerivAt_core (hb.1 i) s)
  have hcomp : ∀ i, ∃ (φ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ φ ∧
      (∀ τ, φ (τ + 1) = φ τ + k * (2 * Real.pi)) ∧
      ∀ s, 0 < ⟪coreField b' i s, Knot.normalRot (coreVel b i s) (coreNormal b i s) (φ s)⟫_ℝ := by
    intro i
    set x : ℝ → ℝ := fun τ => ⟪coreField b' i τ, coreNormal b i τ⟫_ℝ with hx
    set y : ℝ → ℝ := fun τ =>
      ⟪coreField b' i τ, Knot.normalQuarter (coreVel b i τ) (coreNormal b i τ)⟫_ℝ with hy
    have hxs : ContDiff ℝ ∞ x :=
      (contDiff_coreField (hb'.1 i)).inner ℝ (contDiff_coreNormal (hb.1 i) (hg.2.2.1 i))
    have hys : ContDiff ℝ ∞ y :=
      (contDiff_coreField (hb'.1 i)).inner ℝ (Knot.contDiff_normalQuarter
        (contDiff_coreVel (hb.1 i)) (contDiff_coreNormal (hb.1 i) (hg.2.2.1 i))
        fun τ => coreVel_ne_zero (hg.2.2.1 i τ))
    have hxp : ∀ τ, x (τ + 1) = x τ := by
      intro τ
      simp only [hx, coreNormal, hπ.coreField_add_one hg', hπ.coreField_add_one hg,
        hπ.coreVel_add_one hg]
    have hyp : ∀ τ, y (τ + 1) = y τ := by
      intro τ
      simp only [hy, coreNormal, hπ.coreField_add_one hg', hπ.coreField_add_one hg,
        hπ.coreVel_add_one hg]
    have hN : ∀ τ, 0 < x τ ^ 2 + y τ ^ 2 := by
      intro τ
      have hinj := hg.2.2.1 i τ
      have hT := coreVel_ne_zero hinj
      have hν' := inner_coreNormal_coreVel hinj
      have hν'T : ⟪coreVel b i τ, coreNormal b i τ⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hν'
      have hJT : ⟪coreVel b i τ, Knot.normalQuarter (coreVel b i τ) (coreNormal b i τ)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Knot.inner_normalQuarter_left _ _
      have hν : ⟪Knot.normalPart (coreVel b i τ) (coreField b' i τ), coreVel b i τ⟫_ℝ = 0 :=
        Knot.inner_normalPart hT _
      have hν0 : Knot.normalPart (coreVel b i τ) (coreField b' i τ) ≠ 0 := by
        refine Knot.normalPart_ne_zero fun c => ?_
        rw [← hvel]
        exact coreField_ne_smul (hg'.2.2.1 i τ) c
      simp only [hx, hy]
      rw [← Knot.inner_normalPart_of_inner_eq_zero hν'T (coreField b' i τ),
        ← Knot.inner_normalPart_of_inner_eq_zero hJT (coreField b' i τ),
        Knot.inner_sq_add_inner_normalQuarter_sq hT hν hν']
      exact mul_pos (real_inner_self_pos.2 hν0) (real_inner_self_pos.2 (coreNormal_ne_zero hinj))
    -- the polar angle, in the parameter of period `2π`
    have hdiv : ContDiff ℝ ∞ fun u : ℝ => u / (2 * Real.pi) := contDiff_id.div_const _
    have hX : ContDiff ℝ ∞ fun u : ℝ => x (u / (2 * Real.pi)) := hxs.comp hdiv
    have hY : ContDiff ℝ ∞ fun u : ℝ => y (u / (2 * Real.pi)) := hys.comp hdiv
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hshift : ∀ u : ℝ, (u + 2 * Real.pi) / (2 * Real.pi) = u / (2 * Real.pi) + 1 := by
      intro u
      field_simp
    have hXp : Function.Periodic (fun u : ℝ => x (u / (2 * Real.pi))) (2 * Real.pi) := by
      intro u
      simp only [hshift, hxp]
    have hYp : Function.Periodic (fun u : ℝ => y (u / (2 * Real.pi))) (2 * Real.pi) := by
      intro u
      simp only [hshift, hyp]
    obtain ⟨Θ, k, hΘ, hΘper, hpolar⟩ := Knot.Link.AngularForm.exists_polar_angle hX hY hXp hYp
      (fun u => hN (u / (2 * Real.pi)))
    refine ⟨fun τ => Θ (2 * Real.pi * τ), k, hΘ.comp (contDiff_const.mul contDiff_id),
      fun τ => ?_, fun s => ?_⟩
    · have e : 2 * Real.pi * (τ + 1) = 2 * Real.pi * τ + 2 * Real.pi := by ring
      change Θ (2 * Real.pi * (τ + 1)) = Θ (2 * Real.pi * τ) + k * (2 * Real.pi)
      rw [e, hΘper]
    · obtain ⟨h1, h2⟩ := hpolar (2 * Real.pi * s)
      have e : 2 * Real.pi * s / (2 * Real.pi) = s := by field_simp
      simp only [e] at h1 h2
      rw [Knot.inner_normalRot_right]
      have hr := Real.sqrt_pos.2 (hN s)
      have hcs := Real.cos_sq_add_sin_sq (Θ (2 * Real.pi * s))
      have key : ∀ X Y c s' r : ℝ, X = r * c → Y = r * s' → c ^ 2 + s' ^ 2 = 1 →
          c * X + s' * Y = r := by
        intro X Y c s' r hX hY hcs
        rw [hX, hY]
        linear_combination r * hcs
      have h3 := key _ _ _ _ _ h1 h2 hcs
      simp only [hx, hy] at h3
      rw [h3]
      exact hr
  choose θ k hθ hθper hpos using hcomp
  exact ⟨θ, k, ⟨hθ, hθper⟩, hpos⟩

end Frame

end Skein
