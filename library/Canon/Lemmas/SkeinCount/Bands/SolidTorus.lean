/-
Lemmas only: bands in the solid torus read in its universal cover.
-/
import Canon.Lemmas.Skein.CoverFrame
import Canon.Lemmas.Skein.OrientedBandReparam
import Canon.Lemmas.Surface.TorusLinkLift
import Mathlib.Analysis.Convex.Contractible

/-!
# Bands in the solid torus

Maps of the plane into `Circle × ℂ` lift through `(x, z) ↦ (exp (i x), z)` to `ℝ × ℂ`, where bands
about one core can be interpolated linearly.

* `Skein.SolidTorus.isLatticeCover_cover`: the cover.
* `Skein.SolidTorus.exists_lift`, `Skein.SolidTorus.exists_lift_field`: smooth lifts of maps and of
  vector fields along curves.
* `Skein.SolidTorus.isotopic_of_core_eq`: families of bands with one core, their fields
  joined off the core direction by segments, are isotopic.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Skein

namespace SolidTorus

/-- The universal cover of the solid torus. -/
def cover (p : ℝ × ℂ) : Circle × ℂ := (Circle.exp p.1, p.2)

/-- The deck translations of the cover. -/
def deck : AddSubgroup (ℝ × ℂ) := AddSubgroup.zmultiples ((2 * π, 0) : ℝ × ℂ)

theorem contMDiff_cover : ContMDiff 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ cover :=
  (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff

theorem bijective_mfderiv_cover (p : ℝ × ℂ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover p) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 1) (fun q : ℝ × ℂ => Circle.exp q.1) p
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) :=
    (SmoothCover.mdifferentiableAt_circleExp p.1).hasMFDerivAt.comp p
      hasFDerivAt_fst.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) (fun q : ℝ × ℂ => q.2) p
      (ContinuousLinearMap.snd ℝ ℝ ℂ) := hasFDerivAt_snd.hasMFDerivAt
  have h : mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover p =
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℂ)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℂ) :=
    (h1.prodMk h2).mfderiv
  rw [h]
  refine ⟨fun v w hvw => ?_, fun v => ?_⟩
  · obtain ⟨hx, hy⟩ := Prod.ext_iff.1 hvw
    exact Prod.ext ((SmoothCover.mfderiv_circleExp_bijective p.1).1 hx) hy
  · obtain ⟨x, hx⟩ := (SmoothCover.mfderiv_circleExp_bijective p.1).2 v.1
    exact ⟨(x, v.2), Prod.ext hx rfl⟩

/-- The universal cover of the solid torus is a cover with fibres the cosets of the deck
translations. -/
theorem isLatticeCover_cover : IsLatticeCover ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover deck := by
  refine ⟨contMDiff_cover, fun p => (bijective_mfderiv_cover p).1,
    fun p => BoundarylessManifold.isInteriorPoint, fun p q => ?_⟩
  rw [deck, AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    refine ⟨m, Prod.ext ?_ ?_⟩
    · simp [hm]
    · simp [show p.2 = q.2 from congrArg (fun x : Circle × ℂ => x.2) h]
  · rintro ⟨m, hm⟩
    refine Prod.ext (Circle.exp_eq_exp.2 ⟨m, ?_⟩) ?_
    · have := congrArg Prod.fst hm
      simp only [Prod.smul_fst, Prod.fst_sub] at this
      rw [zsmul_eq_mul] at this
      linarith
    · have := congrArg Prod.snd hm
      simp only [Prod.smul_snd, Prod.snd_sub, smul_zero] at this
      exact sub_eq_zero.1 this.symm

/-- A smooth map of the plane into the solid torus lifts smoothly to the cover. -/
theorem exists_lift {f : ℝ × ℝ → Circle × ℂ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ f) :
    ∃ g : ℝ × ℝ → ℝ × ℂ, ContDiff ℝ ∞ g ∧ ∀ p, cover (g p) = f p := by
  obtain ⟨c, hc⟩ := Circle.exp_surjective (f (0, 0)).1
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun p => (f p).1, continuous_fst.comp hf.continuous⟩ ((0, 0) : ℝ × ℝ) c hc
  have hG' : ∀ p, Circle.exp (G p) = (f p).1 := congrFun hG
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ G :=
    Manifold.contMDiff_of_circleExp_comp G.continuous (by
      simp only [hG']
      exact contMDiff_fst.comp hf)
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ fun p => (f p).2 := contMDiff_snd.comp hf
  exact ⟨fun p => (G p, (f p).2), h1.contDiff.prodMk h2.contDiff,
    fun p => Prod.ext (hG' p) rfl⟩

/-- The inclusion of the circle in the plane is smooth. -/
theorem contMDiff_coe_circle : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun y : Circle => (y : ℂ) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  exact contMDiff_coe_sphere (E := ℂ) (n := 1)

/-- A smooth field along the image of a map upstairs lifts to a smooth field along the map. -/
theorem exists_lift_field {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {c : W → ℝ × ℂ} (hc : ContDiff ℝ ∞ c) (w : W → EuclideanSpace ℝ (Fin 1) × ℂ)
    (hw : ContMDiff 𝓘(ℝ, W) ((𝓡 1).prod 𝓘(ℝ, ℂ)).tangent ∞ fun θ =>
      (⟨cover (c θ), w θ⟩ : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ))) :
    ∃ v : W → ℝ × ℂ, ContDiff ℝ ∞ v ∧ ∀ θ,
      (show (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ from
        mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (c θ)) (v θ) = w θ := by
  choose v hv using fun θ => (bijective_mfderiv_cover (c θ)).2 (w θ)
  refine ⟨v, ?_, hv⟩
  have hι : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun y : Circle × ℂ => ((y.1 : ℂ), y.2)) :=
    (contMDiff_coe_circle.comp contMDiff_fst).prodMk_space contMDiff_snd
  -- the field carried to `ℂ × ℂ`
  have hW : ContDiff ℝ ∞ fun θ => (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ)
      (fun y : Circle × ℂ => ((y.1 : ℂ), y.2))
      (⟨cover (c θ), w θ⟩ : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ))).2 :=
    ((contMDiff_snd_tangentBundle_modelSpace (ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)).comp
      ((hι.contMDiff_tangentMap (m := ∞) (by simp)).comp hw)).contDiff
  set z : W → ℂ := fun θ => Complex.exp ((c θ).1 * Complex.I) * Complex.I with hz
  have hval : ∀ θ, ((tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ)
      (fun y : Circle × ℂ => ((y.1 : ℂ), y.2))
      (⟨cover (c θ), w θ⟩ : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ))).2 : ℂ × ℂ) =
        (((v θ).1 : ℂ) * z θ, (v θ).2) := fun θ => by
    have hd : HasFDerivAt (fun y : ℝ × ℂ => (((cover y).1 : ℂ), (cover y).2))
        (((Complex.exp ((c θ).1 * Complex.I) * Complex.I) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ))).prod
            (ContinuousLinearMap.snd ℝ ℝ ℂ)) (c θ) := by
      have h1 := (((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)).hasFDerivAt
        (x := c θ)).mul_const Complex.I).cexp
      simpa [cover, Circle.coe_exp, smul_smul] using h1.prodMk hasFDerivAt_snd
    have h := mfderiv_comp (c θ) (hι.mdifferentiableAt (by simp))
      (contMDiff_cover.mdifferentiableAt (by simp) (x := c θ))
    rw [Function.comp_def, hd.hasMFDerivAt.mfderiv] at h
    refine (congrArg (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ)
      (fun y : Circle × ℂ => ((y.1 : ℂ), y.2)) (cover (c θ))) (hv θ).symm).trans ?_
    refine (DFunLike.congr_fun h (v θ)).symm.trans ?_
    exact Prod.ext (mul_comm _ _) rfl
  have hzs : ContDiff ℝ ∞ fun θ => (z θ)⁻¹ := by
    refine ContDiff.inv ?_ fun θ => mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero
    exact (((Complex.ofRealCLM.contDiff.comp hc.fst).mul contDiff_const).cexp).mul contDiff_const
  have heq : v = fun θ => ((((tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ)
      (fun y : Circle × ℂ => ((y.1 : ℂ), y.2))
      (⟨cover (c θ), w θ⟩ : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ))).2 : ℂ × ℂ).1 *
        (z θ)⁻¹).re, ((tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ)
      (fun y : Circle × ℂ => ((y.1 : ℂ), y.2))
      (⟨cover (c θ), w θ⟩ : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ))).2 : ℂ × ℂ).2) := by
    funext θ
    rw [hval θ, mul_inv_cancel_right₀ (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero)]
    rfl
  rw [heq]
  exact (Complex.reCLM.contDiff.comp (hW.fst.mul hzs)).prodMk hW.snd

/-- The differential of a map covered by `g`. -/
theorem mfderiv_cover_comp {g : ℝ × ℝ → ℝ × ℂ} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p)
    (v : ℝ × ℝ) :
    (show EuclideanSpace ℝ (Fin 1) × ℂ from
      mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (fun q => cover (g q)) p v) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (g p) (fderiv ℝ g p v) := by
  have h := mfderiv_comp p (contMDiff_cover.mdifferentiableAt (by simp) (x := g p))
    hg.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h v

/-- The straight bands upstairs along the curve `a` in the direction of the field `v`. -/
def fieldLift (a v : ℝ → ℝ × ℂ) (p : ℝ × ℝ) : ℝ × ℂ := a p.1 + p.2 • v p.1

theorem contDiff_fieldLift {a v : ℝ → ℝ × ℂ} (ha : ContDiff ℝ ∞ a) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fieldLift a v) :=
  (ha.comp contDiff_fst).add (contDiff_snd.smul (hv.comp contDiff_fst))

theorem fieldLift_core (a v : ℝ → ℝ × ℂ) (s : ℝ) : fieldLift a v (s, 0) = a s := by
  simp [fieldLift]

/-- The differential of a straight band upstairs at a point of its core. -/
theorem fderiv_fieldLift {a v : ℝ → ℝ × ℂ} (ha : ContDiff ℝ ∞ a) (hv : ContDiff ℝ ∞ v) (s : ℝ)
    (x : ℝ × ℝ) : fderiv ℝ (fieldLift a v) (s, 0) x = x.1 • deriv a s + x.2 • v s := by
  have hfst : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (s, 0) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, 0) :=
    hasFDerivAt_snd
  have h : HasFDerivAt (fieldLift a v) _ (s, 0) :=
    ((ha.differentiable (by simp) s).hasFDerivAt.comp (s, (0 : ℝ)) hfst).add
      (hsnd.smul ((hv.differentiable (by simp) s).hasFDerivAt.comp (s, (0 : ℝ)) hfst))
  rw [h.fderiv]
  simp

/-- The differential of the cover is the same at points of one fibre. -/
theorem mfderiv_cover_eq_of_sub_mem {p q : ℝ × ℂ} (h : p - q ∈ deck) :
    (show (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ from
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover p) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover q := by
  have e : (fun x => cover (x + (p - q))) = cover :=
    funext fun x => (isLatticeCover_cover.2.2.2 _ _).2 (by simpa using h)
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun x : ℝ × ℂ => x + (p - q)) q
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) :=
    ((hasFDerivAt_id q).add_const (p - q)).hasMFDerivAt
  have h2 := (contMDiff_cover.mdifferentiableAt (by simp) (x := q + (p - q))).hasMFDerivAt.comp q h1
  rw [Function.comp_def, e] at h2
  rw [h2.mfderiv, add_sub_cancel]
  rfl

end SolidTorus

/-- Across the core a band reparametrised lengthwise has the derivative of the band. -/
theorem mfderiv_comp_lengthwise_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {b : ℝ × ℝ → M} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {s t : ℝ} :
    (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p => b (φ p.1, p.2)) (s, t) (0, 1)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I b (φ s, t) (0, 1) := by
  have hd : HasFDerivAt (fun p : ℝ × ℝ => (φ p.1, p.2))
      (((ContinuousLinearMap.toSpanSingleton ℝ (deriv φ s)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
    ((hφ.differentiable (by simp) s).hasDerivAt.hasFDerivAt.comp (s, t) hasFDerivAt_fst).prodMk
      hasFDerivAt_snd
  have h := (hb.mdifferentiableAt (by simp) (x := (φ s, t))).hasMFDerivAt.comp (s, t) hd.hasMFDerivAt
  rw [Function.comp_def] at h
  rw [h.mfderiv]
  exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (φ s, t)) (Prod.ext (by simp) (by simp) : (_, _) = ((0 : ℝ), (1 : ℝ)))

namespace SolidTorus

/-- **Bands about one core.**  Two families of bands in the solid torus with the same cores are
isotopic when no convex combination of their derivatives across a core is along the core: in the
cover the straight path between them consists of germs of bands. -/
theorem isotopic_of_core_eq {n : ℕ} {b b' : Fin n → ℝ × ℝ → Circle × ℂ}
    (hb : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b) (hb' : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b')
    (hcore : ∀ i s, b' i (s, 0) = b i (s, 0))
    (hfield : ∀ i s, ∀ u ∈ Icc (0 : ℝ) 1, ∀ q : ℝ,
      (1 - u) • (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b i) (s, 0) (0, 1)) +
        u • (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b' i) (s, 0) (0, 1)) ≠
        q • (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b i) (s, 0) (1, 0))) :
    OrientedFramedLink.Isotopic
      (⟨n, b, hb⟩ : OrientedFramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) ⟨n, b', hb'⟩ := by
  have hπ := isLatticeCover_cover
  choose g hg hgb using fun i => exists_lift (hb.1 i)
  choose g₀ hg₀ hgb₀ using fun i => exists_lift (hb'.1 i)
  -- the lift of `b'` with the same core
  set g' : Fin n → ℝ × ℝ → ℝ × ℂ := fun i p => g₀ i p - (g₀ i (0, 0) - g i (0, 0)) with hg'def
  have hg' : ∀ i, ContDiff ℝ ∞ (g' i) := fun i => (hg₀ i).sub contDiff_const
  have hshift : ∀ i, g₀ i (0, 0) - g i (0, 0) ∈ deck := fun i =>
    (hπ.2.2.2 _ _).1 (by rw [hgb₀, hgb, hcore])
  have hgb' : ∀ i p, cover (g' i p) = b' i p := fun i p => by
    rw [← hgb₀ i p]
    exact (hπ.2.2.2 _ _).2 (by simpa [hg'def] using neg_mem (hshift i))
  have heq : ∀ i s, g' i (s, 0) = g i (s, 0) := fun i s => by
    have h := hπ.eq_of_forall_sub_mem (g := fun s => g' i (s, 0) - g i (s, 0))
      (((hg' i).continuous.comp (continuous_id.prodMk continuous_const)).sub
        ((hg i).continuous.comp (continuous_id.prodMk continuous_const)))
      (fun s => (hπ.2.2.2 _ _).1 (by rw [hgb', hgb, hcore])) s 0
    simpa [hg'def, sub_eq_zero] using h
  have hd : ∀ i p, DifferentiableAt ℝ (g i) p := fun i p => (hg i).differentiable (by simp) p
  have hd' : ∀ i p, DifferentiableAt ℝ (g' i) p := fun i p => (hg' i).differentiable (by simp) p
  -- the derivatives along and across the core
  have hvert : ∀ i s, ∀ u ∈ Icc (0 : ℝ) 1, ∀ q : ℝ,
      (1 - u) • fderiv ℝ (g i) (s, 0) (0, 1) + u • fderiv ℝ (g' i) (s, 0) (0, 1) ≠
        q • fderiv ℝ (g i) (s, 0) (1, 0) := fun i s u hu q h => by
    refine hfield i s u hu q ?_
    have e : b i = fun p => cover (g i p) := funext fun p => (hgb i p).symm
    have e' : b' i = fun p => cover (g' i p) := funext fun p => (hgb' i p).symm
    rw [e, e', mfderiv_cover_comp (hd' i _), mfderiv_cover_comp (hd i _),
      mfderiv_cover_comp (hd i _), heq i s]
    let D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (g i (s, 0))
    show (1 - u) • D _ + u • D _ = q • D _
    exact ((((map_add D _ _).trans (congrArg₂ (· + ·) (map_smul D _ _) (map_smul D _ _))).symm.trans
      (congrArg D h)).trans (map_smul D _ _))
  have hhor : ∀ i s, fderiv ℝ (g' i) (s, 0) (1, 0) = fderiv ℝ (g i) (s, 0) (1, 0) := fun i s => by
    have h1 := hasDerivAt_fst_of_contDiff (hg' i) s 0
    have h2 := hasDerivAt_fst_of_contDiff (hg i) s 0
    simp only [heq i] at h1
    exact h1.unique h2
  have hinj : ∀ i s, Function.Injective (fderiv ℝ (g i) (s, 0)) := fun i s => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    refine (injective_iff_map_eq_zero _).1 (hb.2.2.1 i s 0 (by simp)) v ?_
    have e : b i = fun p => cover (g i p) := funext fun p => (hgb i p).symm
    rw [e]
    have := mfderiv_cover_comp (hd i (s, 0)) v
    rw [hv] at this
    let D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (g i (s, 0))
    exact this.trans (map_zero D)
  have hper : ∀ i, ∃ γ ∈ deck, (∀ p : ℝ × ℝ, g i (p.1 + 1, p.2) = g i p + γ) ∧
      ∀ p : ℝ × ℝ, g' i (p.1 + 1, p.2) = g' i p + γ := fun i => by
    obtain ⟨γ, hγ, h⟩ := hπ.exists_period (hg i).continuous
      (fun s t => (hπ.2.2.2 _ _).1 (by rw [hgb, hgb, hb.2.1]))
    obtain ⟨γ', -, h'⟩ := hπ.exists_period (hg' i).continuous
      (fun s t => (hπ.2.2.2 _ _).1 (by rw [hgb', hgb', hb'.2.1]))
    refine ⟨γ, hγ, h, fun p => ?_⟩
    have e : γ' = γ := by
      have h0 := h (0, 0)
      have h0' := h' (0, 0)
      simp only at h0 h0'
      rw [heq, heq, h0] at h0'
      exact (add_left_cancel h0').symm
    rw [h' p, e]
  -- the straight path between the lifts
  let G : ℝ → Fin n → ℝ × ℝ → ℝ × ℂ := fun u i p => (1 - u) • g i p + u • g' i p
  have hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2 := fun i =>
    ((contDiff_const.sub contDiff_fst).smul ((hg i).comp contDiff_snd)).add
      (contDiff_fst.smul ((hg' i).comp contDiff_snd))
  have hGcore : ∀ u i s, G u i (s, 0) = g i (s, 0) := fun u i s => by
    simp only [G, heq i s, ← add_smul, sub_add_cancel, one_smul]
  have hmod : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGermMod deck (G u) := fun u hu => by
    refine ⟨fun i => ((hg i).const_smul (1 - u)).add ((hg' i).const_smul u),
      fun i s t => ?_, fun i s => ?_, fun i j s s' h => ?_⟩
    · obtain ⟨γ, hγ, h, h'⟩ := hper i
      have e : G u i (s + 1, t) - G u i (s, t) = γ := by
        simp only [G, h (s, t), h' (s, t), smul_add]
        have : (1 - u) • γ + u • γ = γ := by rw [← add_smul, sub_add_cancel, one_smul]
        linear_combination (norm := module) this
      rw [e]
      exact hγ
    · have e : fderiv ℝ (G u i) (s, 0) =
          (1 - u) • fderiv ℝ (g i) (s, 0) + u • fderiv ℝ (g' i) (s, 0) :=
        (((hd i _).hasFDerivAt.const_smul (1 - u)).add
          ((hd' i _).hasFDerivAt.const_smul u)).fderiv
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hv' : v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) = v := by
        ext <;> simp
      rw [e, ← hv'] at hv
      simp only [map_add, map_smul, FunLike.coe_smul, Pi.smul_apply, add_apply, hhor i s] at hv
      by_cases h2 : v.2 = 0
      · refine Prod.ext ?_ h2
        have h1 : v.1 • fderiv ℝ (g i) (s, 0) (1, 0) = 0 := by
          rw [h2] at hv
          linear_combination (norm := module) hv
        refine (smul_eq_zero.1 h1).resolve_right fun h0 => ?_
        exact one_ne_zero (congrArg Prod.fst (hinj i s (h0.trans (map_zero _).symm)))
      · refine absurd ?_ (hvert i s u hu (-(v.1 / v.2)))
        rw [← sub_eq_zero]
        refine (smul_eq_zero.1 (?_ : v.2 • _ = (0 : ℝ × ℂ))).resolve_left h2
        rw [smul_sub, smul_smul v.2 (-(v.1 / v.2)), mul_neg, mul_div_cancel₀ _ h2]
        linear_combination (norm := module) hv
    · rw [hGcore, hGcore] at h
      obtain ⟨hij, -, hk⟩ := hb.2.2.2.1 i j s 0 s' 0 (by simp) (by simp)
        (by rw [← hgb, ← hgb]; exact (hπ.2.2.2 _ _).2 h)
      exact ⟨hij, hk⟩
  have e0 : (fun i p => cover (G 0 i p)) = b := by
    funext i p
    simp [G, hgb]
  have e1 : (fun i p => cover (G 1 i p)) = b' := by
    funext i p
    simp [G, hgb']
  have key := OrientedFramedLink.isotopic_of_isBandGerm_family
    (Φ := fun u i p => cover (G u i p)) (fun i => hπ.1.comp (hG i).contMDiff)
    (fun u hu => hπ.isBandGerm (hmod u hu)) (by simpa [e0] using hb) (by simpa [e1] using hb')
  simp only [e0, e1] at key
  exact key

end SolidTorus

end Skein
