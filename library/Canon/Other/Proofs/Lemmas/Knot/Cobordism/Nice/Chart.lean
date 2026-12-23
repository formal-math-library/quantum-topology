import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Defs
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Orientation
import Canon.Other.Proofs.Lemmas.Knot.SliceSurface.Morse

/-!
# Parametrisations of the inner points of a cobordism

Near a point off the ends a cobordism is the image of an open set of the plane under a
parametrisation with a smooth inverse on space-time, through which every germ of a map into the
surface factors.

## Main definitions

* `SurfaceChart`: such a parametrisation, and `SurfaceChart.map` its image under a diffeomorphism
  of space-time;
* `LinkCobordism.exists_surfaceCharts`: finitely many of them cover the inner points.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon

/-- A parametrisation of the inner points of a subset of space-time near one of them. -/
structure SurfaceChart (A : Set SpaceTime) where
  /-- The parameters. -/
  dom : Set (ℝ × ℝ)
  /-- The points of space-time that are read. -/
  source : Set SpaceTime
  /-- The parametrisation. -/
  toFun : ℝ × ℝ → SpaceTime
  /-- The parameters of a point. -/
  inv : SpaceTime → ℝ × ℝ
  isOpen_dom : IsOpen dom
  isOpen_source : IsOpen source
  contDiffOn_toFun : ContDiffOn ℝ ∞ toFun dom
  contDiffOn_inv : ContDiffOn ℝ ∞ inv source
  mapsTo : ∀ y ∈ dom, toFun y ∈ source ∧ toFun y ∈ A ∧ (toFun y).2 ∈ Ioo (0 : ℝ) 1
  left_inv : ∀ y ∈ dom, inv (toFun y) = y
  right_inv : ∀ p ∈ source, p ∈ A → inv p ∈ dom ∧ toFun (inv p) = p

namespace SurfaceChart

variable {A : Set SpaceTime} (θ : SurfaceChart A)

/-- A parametrisation is smooth at each parameter. -/
lemma contDiffAt_toFun {y : ℝ × ℝ} (hy : y ∈ θ.dom) : ContDiffAt ℝ ∞ θ.toFun y :=
  θ.contDiffOn_toFun.contDiffAt (θ.isOpen_dom.mem_nhds hy)

/-- The parameters of a point depend smoothly on it. -/
lemma contDiffAt_inv {p : SpaceTime} (hp : p ∈ θ.source) : ContDiffAt ℝ ∞ θ.inv p :=
  θ.contDiffOn_inv.contDiffAt (θ.isOpen_source.mem_nhds hp)

/-- The parametrisation is an immersion. -/
lemma injective_fderiv {y : ℝ × ℝ} (hy : y ∈ θ.dom) : Injective (fderiv ℝ θ.toFun y) := by
  have h₁ := ((θ.contDiffAt_toFun hy).differentiableAt (by simp)).hasFDerivAt
  have h₂ := ((θ.contDiffAt_inv (θ.mapsTo y hy).1).differentiableAt (by simp)).hasFDerivAt
  have h : HasFDerivAt id ((fderiv ℝ θ.inv (θ.toFun y)).comp (fderiv ℝ θ.toFun y)) y :=
    (h₂.comp y h₁).congr_of_eventuallyEq
      (eventually_of_mem (θ.isOpen_dom.mem_nhds hy) fun z hz => (θ.left_inv z hz).symm)
  exact LeftInverse.injective (g := fderiv ℝ θ.inv (θ.toFun y)) fun v =>
    DFunLike.congr_fun (h.unique (hasFDerivAt_id y)) v

/-- A germ of a map into the set factors through the parametrisation. -/
theorem exists_lift {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Z → SpaceTime}
    {z : Z} (hf : ContDiffAt ℝ ∞ f z) (hz : f z ∈ θ.source) (hA : ∀ᶠ w in 𝓝 z, f w ∈ A) :
    ∃ h : Z → ℝ × ℝ, ContDiffAt ℝ ∞ h z ∧ h z = θ.inv (f z) ∧ h z ∈ θ.dom ∧
      f =ᶠ[𝓝 z] θ.toFun ∘ h :=
  ⟨θ.inv ∘ f, (θ.contDiffAt_inv hz).comp z hf, rfl,
    (θ.right_inv _ hz (hA.self_of_nhds)).1,
    ((hf.continuousAt.eventually (θ.isOpen_source.mem_nhds hz)).and hA).mono fun _ hw =>
      (θ.right_inv _ hw.1 hw.2).2.symm⟩

/-- The tangent plane is the image of the derivative. -/
theorem tangentSpan_eq {y : ℝ × ℝ} (hy : y ∈ θ.dom) :
    tangentSpan A (θ.toFun y) = LinearMap.range (fderiv ℝ θ.toFun y).toLinearMap := by
  obtain ⟨hs, hA, -⟩ := θ.mapsTo y hy
  have h₁ := ((θ.contDiffAt_toFun hy).differentiableAt (by simp)).hasFDerivAt
  have h₂ := ((θ.contDiffAt_inv hs).differentiableAt (by simp)).hasFDerivAt
  apply le_antisymm
  · intro v hv
    refine ⟨fderiv ℝ θ.inv (θ.toFun y) v, ?_⟩
    have hcomp : HasFDerivAt (θ.toFun ∘ θ.inv)
        ((fderiv ℝ θ.toFun y).comp (fderiv ℝ θ.inv (θ.toFun y))) (θ.toFun y) :=
      HasFDerivAt.comp _ (by rw [θ.left_inv y hy]; exact h₁) h₂
    have hker := tangentSpan_le_ker (hcomp.sub (hasFDerivAt_id (θ.toFun y)))
      (S := A) ?_ hv
    · simpa [sub_eq_zero] using hker
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (θ.isOpen_source.mem_nhds hs)] with q hq hqs
      simp [(θ.right_inv q hqs hq).2, θ.left_inv y hy]
  · rintro _ ⟨v, rfl⟩
    have hline : HasDerivAt (fun r : ℝ => y + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have h := mem_tangentSpan_of_eventually (S := A)
      (h₁.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))
      ((Continuous.tendsto' (f := fun r : ℝ => y + r • v) (by fun_prop) 0 y (by simp)).eventually
        ((θ.isOpen_dom.mem_nhds hy)) |>.mono fun r hr => (θ.mapsTo _ hr).2.1)
    simpa [tangentSpan] using h

/-- The image of a parametrisation under a diffeomorphism that keeps the inner times. -/
def map (e : SpaceTime ≃ SpaceTime) (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e.symm)
    (hint : ∀ p, (e p).2 ∈ Ioo (0 : ℝ) 1 ↔ p.2 ∈ Ioo (0 : ℝ) 1) : SurfaceChart (e '' A) where
  dom := θ.dom
  source := e.symm ⁻¹' θ.source
  toFun y := e (θ.toFun y)
  inv p := θ.inv (e.symm p)
  isOpen_dom := θ.isOpen_dom
  isOpen_source := θ.isOpen_source.preimage he'.continuous
  contDiffOn_toFun := he.comp_contDiffOn θ.contDiffOn_toFun
  contDiffOn_inv := θ.contDiffOn_inv.comp he'.contDiffOn fun _ h => h
  mapsTo y hy := ⟨by simpa using (θ.mapsTo y hy).1, mem_image_of_mem _ (θ.mapsTo y hy).2.1,
    (hint _).2 (θ.mapsTo y hy).2.2⟩
  left_inv y hy := by simpa using θ.left_inv y hy
  right_inv p hp hpA := by
    obtain ⟨q, hq, rfl⟩ := hpA
    have hs : q ∈ θ.source := by simpa using hp
    simpa using θ.right_inv q hs hq

/-- The image of a parametrisation is it followed by the diffeomorphism. -/
@[simp] lemma map_toFun (e : SpaceTime ≃ SpaceTime) (he : ContDiff ℝ ∞ e)
    (he' : ContDiff ℝ ∞ e.symm) (hint) : (θ.map e he he' hint).toFun = e ∘ θ.toFun := rfl

/-- The image of a parametrisation has the same parameters. -/
@[simp] lemma map_dom (e : SpaceTime ≃ SpaceTime) (he : ContDiff ℝ ∞ e)
    (he' : ContDiff ℝ ∞ e.symm) (hint) : (θ.map e he he' hint).dom = θ.dom := rfl

end SurfaceChart

namespace LinkCobordism

variable {L₀ L₁ : Link} (S : LinkCobordism L₀ L₁)

open SurfaceHeight in
/-- Finitely many parametrisations cover the inner points of a cobordism. -/
theorem exists_surfaceCharts :
    ∃ (n : ℕ) (θ : Fin n → SurfaceChart S.carrier),
      ∀ p ∈ S.carrier, p.2 ∈ Ioo (0 : ℝ) 1 → ∃ i, p ∈ (θ i).source := by
  choose φ hpφ hs hs' hslab hmem using S.exists_chart
  obtain ⟨t, ht⟩ := S.isCompact.elim_finite_subcover
    (fun p : S.carrier => (φ p.1 p.2).source) (fun p => (φ p.1 p.2).open_source)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hpφ x hx⟩
  have hO : IsOpen {p : SpaceTime | p.2 ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage continuous_snd
  let mk : S.carrier → SurfaceChart S.carrier := fun c =>
    { dom := paramDomain (φ c.1 c.2) ∩ param (φ c.1 c.2) ⁻¹' {p | p.2 ∈ Ioo (0 : ℝ) 1}
      source := (φ c.1 c.2).source ∩ {p | p.2 ∈ Ioo (0 : ℝ) 1}
      toFun := param (φ c.1 c.2)
      inv := planeCoord ∘ φ c.1 c.2
      isOpen_dom := ((hs' c.1 c.2).continuousOn.comp planePoint.continuous.continuousOn
        fun _ h => h).isOpen_inter_preimage isOpen_paramDomain hO
      isOpen_source := (φ c.1 c.2).open_source.inter hO
      contDiffOn_toFun := ((hs' c.1 c.2).comp planePoint.contDiff.contDiffOn fun _ h => h).mono
        inter_subset_left
      contDiffOn_inv := (planeCoord.contDiff.comp_contDiffOn (hs c.1 c.2)).mono inter_subset_left
      mapsTo := fun y hy => by
        have hsrc : param (φ c.1 c.2) y ∈ (φ c.1 c.2).source := (φ c.1 c.2).map_target hy.1
        refine ⟨⟨hsrc, hy.2⟩, (hmem c.1 c.2 _ hsrc).2 ?_, hy.2⟩
        have h := (hslab c.1 c.2 _ hsrc).1 (Ioo_subset_Icc_self hy.2)
        simp only [param, (φ c.1 c.2).right_inv hy.1] at h ⊢
        exact ⟨h, (planePoint_apply y).2.2.1, (planePoint_apply y).2.2.2⟩
      left_inv := fun y hy => by
        simp only [Function.comp_apply, param, (φ c.1 c.2).right_inv hy.1, planeCoord_planePoint]
      right_inv := fun p hp hpS => by
        obtain ⟨-, h2, h3⟩ := (hmem c.1 c.2 p hp.1).1 hpS
        have e : param (φ c.1 c.2) ((planeCoord ∘ φ c.1 c.2) p) = p := by
          simp only [param, Function.comp_apply, planePoint_planeCoord h2 h3,
            (φ c.1 c.2).left_inv hp.1]
        refine ⟨⟨?_, by rw [mem_preimage, e]; exact hp.2⟩, e⟩
        simp only [paramDomain, mem_preimage, Function.comp_apply, planePoint_planeCoord h2 h3]
        exact (φ c.1 c.2).map_source hp.1 }
  let e := t.equivFin
  refine ⟨t.card, fun i => mk (e.symm i).1, fun p hp hint => ?_⟩
  obtain ⟨c, hc, hpc⟩ := mem_iUnion₂.1 (ht hp)
  refine ⟨e ⟨c, hc⟩, ?_⟩
  simp only [e.symm_apply_apply]
  exact ⟨hpc, hint⟩

end LinkCobordism

end Canon
