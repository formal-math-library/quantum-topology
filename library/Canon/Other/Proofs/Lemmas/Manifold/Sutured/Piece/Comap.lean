import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Small
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage

/-!
# Sutured pieces pulled back by diffeomorphisms

The pullback of a piece by a diffeomorphism has the composed height and sign and the preimage of
the filled sutures. Everything read in a piece is carried along: sheets, normal rims, children
and tautness.

## Main definitions

* `Canon.Sutured.Piece.comap`

## Main results

* `Canon.Sutured.Piece.IsTaut.comap`
* `Canon.Sutured.Piece.IsChildOfWidth.comap`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon

namespace Sutured

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism pulls bigons back. -/
theorem HasBigon.preimage {U A B : Set Y} (h : HasBigon U A B) (e : X ≃ₜ Y) :
    HasBigon (e ⁻¹' U) (e ⁻¹' A) (e ⁻¹' B) := by
  obtain ⟨g, ⟨⟨hc, hi⟩, hu, hl⟩, hU⟩ := h
  refine ⟨e.symm ∘ g, ⟨⟨e.symm.continuous.comp_continuousOn hc,
    e.symm.injective.comp_injOn hi⟩, ?_, ?_⟩, ?_⟩ <;> intro z hz <;>
    simp only [mem_preimage, comp_apply, e.apply_symm_apply]
  exacts [hu hz, hl hz, hU hz]

/-- A homeomorphism pulls the absence of trivial circles back. -/
theorem NoTrivialCircle.preimage {U A : Set Y} (h : NoTrivialCircle U A) (e : X ≃ₜ Y) :
    NoTrivialCircle (e ⁻¹' U) (e ⁻¹' A) := fun g hg hU hA =>
  h (e ∘ g) ⟨e.continuous.comp_continuousOn hg.continuousOn, e.injective.comp_injOn hg.injOn⟩
    hU hA

end Sutured

variable {N N' : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']

/-! ### Derivatives and components under a diffeomorphism -/

private theorem mfderiv_comp_diffeo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : N' → F} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ g) (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') (x : N) :
    mfderiv (𝓡 3) 𝓘(ℝ, F) (g ∘ e) x =
      (mfderiv (𝓡 3) 𝓘(ℝ, F) g (e x)).comp (mfderiv (𝓡 3) (𝓡 3) e x) :=
  mfderiv_comp x ((hg _).mdifferentiableAt (by simp))
    ((e.contMDiff x).mdifferentiableAt (by simp))

/-- A map that is submersive at the image point is submersive after a diffeomorphism. -/
theorem surjective_mfderiv_comp_diffeo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : N' → F} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ g) (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') {x : N}
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, F) g (e x))) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, F) (g ∘ e) x) := by
  rw [mfderiv_comp_diffeo hg e x]
  exact h.comp (e.mfderivToContinuousLinearEquiv (by simp) x).surjective

/-- A function that is regular at the image point is regular after a diffeomorphism. -/
theorem mfderiv_comp_diffeo_ne_zero {g : N' → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') {x : N} (h : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (e x) ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (g ∘ e) x ≠ 0 := fun h0 => h <| ContinuousLinearMap.ext fun v => by
  obtain ⟨w, hw⟩ := (e.mfderivToContinuousLinearEquiv (by simp) x).surjective v
  have := DFunLike.congr_fun ((mfderiv_comp_diffeo hg e x).symm.trans h0) w
  rw [← hw]
  exact this

/-- A diffeomorphism pulls components back. -/
theorem connectedComponentIn_preimage (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') (s : Set N') (x : N) :
    connectedComponentIn (e ⁻¹' s) x = e ⁻¹' connectedComponentIn s (e x) := by
  by_cases hx : e x ∈ s
  · have h := e.symm.toHomeomorph.image_connectedComponentIn hx
    rw [Diffeomorph.coe_toHomeomorph, e.symm_image_eq_preimage, e.symm_image_eq_preimage,
      e.symm_apply_apply] at h
    exact h.symm
  · rw [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty (show x ∉ e ⁻¹' s from hx),
      preimage_empty]

private theorem comp_comp_symm {α : Type*} (f : N' → α) (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') :
    (f ∘ e) ∘ e.symm = f :=
  funext fun y => congrArg f (e.apply_symm_apply y)

/-- A compact side read through a diffeomorphism is a compact side. -/
theorem Chartwise.IsCompactSide.comp_diffeomorph {h : N' → ℝ} (hh : Chartwise.IsCompactSide h)
    (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') : Chartwise.IsCompactSide (h ∘ e) where
  contMDiff := hh.contMDiff.comp e.contMDiff
  regular _ hx := mfderiv_comp_diffeo_ne_zero hh.contMDiff e (hh.regular _ hx)
  isCompact := e.toHomeomorph.isCompact_preimage.2 hh.isCompact

/-- If spheres in a set bound balls, so do spheres in its preimage by a diffeomorphism. -/
theorem Chartwise.SpheresBoundBalls.preimage {O : Set N'} (hO : Chartwise.SpheresBoundBalls O)
    (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') : Chartwise.SpheresBoundBalls (e ⁻¹' O) := by
  intro U f hU hf hreg hsub ⟨hS⟩
  have hZ : {y | y ∈ e.symm ⁻¹' U ∧ (f ∘ e.symm) y = 0} = e '' {x | x ∈ U ∧ f x = 0} :=
    Set.ext fun y => ⟨fun hy => ⟨_, hy, e.apply_symm_apply y⟩, by rintro ⟨x, hx, rfl⟩; simpa⟩
  have hf' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f ∘ e.symm) (e.symm ⁻¹' U) :=
    hf.comp e.symm.contMDiff.contMDiffOn subset_rfl
  have hreg' : ∀ y ∈ e.symm ⁻¹' U, f (e.symm y) = 0 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ e.symm) y ≠ 0 := fun y hy hy0 h0 => by
    refine hreg _ hy hy0 (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨w, hw⟩ := (e.symm.mfderivToContinuousLinearEquiv (by simp) y).surjective v
    rw [mfderiv_comp y ((hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
      ((e.symm.contMDiff y).mdifferentiableAt (by simp))] at h0
    rw [← hw]
    exact DFunLike.congr_fun h0 w
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := hO _ _ (hU.preimage e.symm.continuous) hf' hreg'
    (hZ ▸ image_subset_iff.2 hsub) ⟨(Homeomorph.setCongr hZ).trans
      ((e.toHomeomorph.image _).symm.trans hS)⟩
  refine ⟨e.toHomeomorph.toOpenPartialHomeomorph.trans Φ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h1.comp e.contMDiff.contMDiffOn fun x hx => hx.2).congr fun x _ => rfl
  · exact (e.symm.contMDiff.comp_contMDiffOn (h2.mono fun y hy => hy.1)).congr fun x _ => rfl
  · ext x; simp [h3]
  · change _ = (e.symm ∘ Φ.symm) '' sphere 0 1
    rw [image_comp, ← h4, hZ]
    simp [← image_comp]
  · change (e.symm ∘ Φ.symm) '' closedBall 0 1 ⊆ _
    rw [image_comp]
    rintro _ ⟨y, hy, rfl⟩
    show e (e.symm y) ∈ O
    rw [e.apply_symm_apply]
    exact h5 hy

namespace Sutured

namespace Piece

/-- The piece pulled back by a diffeomorphism. -/
def comap (P : Piece N') (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') : Piece N where
  height := P.height ∘ e
  sign := P.sign ∘ e
  filled := e ⁻¹' P.filled
  isCompactSide := P.isCompactSide.comp_diffeomorph e
  contMDiff_sign := P.contMDiff_sign.comp e.contMDiff
  transverse x hx hs := surjective_mfderiv_comp_diffeo
    (P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign) e (P.transverse (e x) hx hs)
  isConnected := e.toHomeomorph.isConnected_preimage.2 P.isConnected
  filled_subset := preimage_mono P.filled_subset
  filled_components x hx := (connectedComponentIn_preimage e _ x).trans_subset
    (preimage_mono (P.filled_components _ hx))

variable {P P' : Piece N'} {φ : N' → ℂ} {ε : ℝ} (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N')

@[simp] theorem comap_height : (P.comap e).height = P.height ∘ e := rfl

@[simp] theorem comap_sign : (P.comap e).sign = P.sign ∘ e := rfl

@[simp] theorem comap_filled : (P.comap e).filled = e ⁻¹' P.filled := rfl

@[simp] theorem comap_side : (P.comap e).side = e ⁻¹' P.side := rfl

@[simp] theorem comap_edge : (P.comap e).edge = e ⁻¹' P.edge := rfl

@[simp] theorem comap_rPlus : (P.comap e).rPlus = e ⁻¹' P.rPlus := rfl

@[simp] theorem comap_rMinus : (P.comap e).rMinus = e ⁻¹' P.rMinus := rfl

@[simp] theorem comap_sutures : (P.comap e).sutures = e ⁻¹' P.sutures := rfl

@[simp] theorem comap_sheet : (P.comap e).sheet (φ ∘ e) = e ⁻¹' P.sheet φ := rfl

@[simp] theorem comap_rim : (P.comap e).rim (φ ∘ e) = e ⁻¹' P.rim φ := rfl

/-- Pulling back there and back changes nothing. -/
@[simp] theorem comap_symm_comap (P : Piece N) :
    (P.comap e.symm).comap e = P := by
  cases P
  simp [comap, comp_def, preimage_preimage]

/-- Pulling back there and back changes nothing. -/
theorem comap_comap_symm (P : Piece N') : (P.comap e).comap e.symm = P :=
  comap_symm_comap e.symm P

/-- Pulling back twice is pulling back along the composite. -/
theorem comap_comap {N'' : Type} [TopologicalSpace N'']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N''] (P : Piece N'') (e : N' ≃ₘ⟮𝓡 3, 𝓡 3⟯ N'')
    (f : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') : (P.comap e).comap f = P.comap (f.trans e) :=
  rfl

variable {e}

/-- A sheet is pulled back to a sheet. -/
theorem IsSheet.comap (h : P.IsSheet φ) (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') :
    (P.comap e).IsSheet (φ ∘ e) where
  contMDiff := h.contMDiff.comp e.contMDiff
  norm_eq_one _ hx := h.norm_eq_one _ hx
  regular _ hx hφ := mfderiv_comp_diffeo_ne_zero
    (Complex.imCLM.contMDiff.comp h.contMDiff) e (h.regular _ hx hφ)
  transverse _ hx hφ := surjective_mfderiv_comp_diffeo
    (P.isCompactSide.contMDiff.prodMk_space (Complex.imCLM.contMDiff.comp h.contMDiff)) e
    (h.transverse _ hx hφ)
  transverse_sutures _ hx hs hφ := surjective_mfderiv_comp_diffeo
    (P.isCompactSide.contMDiff.prodMk_space
      (P.contMDiff_sign.prodMk_space (Complex.imCLM.contMDiff.comp h.contMDiff))) e
    (h.transverse_sutures _ hx hs hφ)
  ne_one_of_filled _ hx := h.ne_one_of_filled _ hx

theorem MeetsEdge.comap (h : P.MeetsEdge φ) (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') :
    (P.comap e).MeetsEdge (φ ∘ e) := fun x hx => by
  rw [comap_sheet, connectedComponentIn_preimage e, comap_edge]
  exact (h _ hx).preimage e.toHomeomorph.surjective

theorem IsParallelToFilled.comap {x : N} (h : P.IsParallelToFilled φ (e x)) :
    (P.comap e).IsParallelToFilled (φ ∘ e) x := by
  obtain ⟨hx, c, hc, hi, hm, h0, h1, hs⟩ := h
  refine ⟨hx, e.symm ∘ c, e.symm.continuous.comp_continuousOn hc,
    e.symm.injective.comp_injOn hi, fun p hp => ?_, ?_, fun z => ?_, fun z t ht => ?_⟩
  · simpa using hm hp
  · rw [image_comp, h0, comap_rim, connectedComponentIn_preimage e]
    exact e.symm_image_eq_preimage _
  · simpa using h1 z
  · simpa using hs z t ht

theorem isParallelToFilled_comap {x : N} :
    (P.comap e).IsParallelToFilled (φ ∘ e) x ↔ P.IsParallelToFilled φ (e x) := by
  refine ⟨fun h => ?_, IsParallelToFilled.comap⟩
  have h' := IsParallelToFilled.comap (e := e.symm) (x := e x)
    (by rwa [e.symm_apply_apply] : (P.comap e).IsParallelToFilled (φ ∘ e) (e.symm (e x)))
  simpa [comp_comp_symm, show (P.comap e).comap e.symm = P from comap_symm_comap e.symm P] using h'

theorem IsAdmissibleWidth.comap (h : P.IsAdmissibleWidth φ ε) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') : (P.comap e).IsAdmissibleWidth (φ ∘ e) ε :=
  ⟨h.1, fun δ hδ => ⟨(h.2 δ hδ).1.comp_diffeomorph e, fun x hx hs =>
    surjective_mfderiv_comp_diffeo ((h.2 δ hδ).1.contMDiff.prodMk_space
      (Piece.contMDiff_cutSign (P := P) hφ)) e ((h.2 δ hδ).2 (e x) hx hs)⟩⟩

/-- A child is pulled back to a child of the pulled back piece. -/
theorem IsChildOfWidth.comap (h : P.IsChildOfWidth φ ε P') (hφ : P.IsSheet φ)
    (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') : (P.comap e).IsChildOfWidth (φ ∘ e) ε (P'.comap e) := by
  obtain ⟨ha, ⟨x₀, hx₀, hside⟩, ⟨U, hU, hsU, heq⟩, hsign, hfill⟩ := h
  refine ⟨ha.comap hφ.contMDiff e, ⟨e.symm x₀, ?_, ?_⟩, ⟨e ⁻¹' U, hU.preimage e.continuous,
    preimage_mono hsU, fun x hx => heq hx⟩, fun x hx => hsign _ hx, fun x hx => ?_⟩
  · show 0 ≤ P.cutHeight φ ε (e (e.symm x₀))
    rwa [e.apply_symm_apply]
  · show e ⁻¹' P'.side = connectedComponentIn (e ⁻¹' {y | 0 ≤ P.cutHeight φ ε y}) _
    rw [connectedComponentIn_preimage e, hside]
    simp
  · refine (hfill _ hx).trans ?_
    rw [show (P.comap e).sutureFilm (φ ∘ e) ε = e ⁻¹' P.sutureFilm φ ε from rfl,
      connectedComponentIn_preimage, ← e.coe_toHomeomorph, ← e.toHomeomorph.preimage_closure]
    constructor
    · rintro ⟨y, hy, hy'⟩
      simp only [Diffeomorph.coe_toHomeomorph] at *
      refine ⟨e.symm y, by simpa using hy, ?_⟩
      rwa [isParallelToFilled_comap, e.apply_symm_apply, comap_filled, mem_preimage,
        e.apply_symm_apply]
    · rintro ⟨y, hy, hy'⟩
      exact ⟨e y, hy, hy'.imp_right isParallelToFilled_comap.1⟩

theorem IsChild.comap (h : P.IsChild φ P') (hφ : P.IsSheet φ) (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') :
    (P.comap e).IsChild (φ ∘ e) (P'.comap e) :=
  have ⟨_, h⟩ := h
  ⟨_, h.comap hφ e⟩

theorem IsCompetitor.comap {g : N' → ℝ} (h : P.IsCompetitor g) (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') :
    (P.comap e).IsCompetitor (g ∘ e) where
  contMDiff := h.contMDiff.comp e.contMDiff
  regular _ hx hg := mfderiv_comp_diffeo_ne_zero h.contMDiff e (h.regular _ hx hg)
  transverse _ hx hg := surjective_mfderiv_comp_diffeo
    (P.isCompactSide.contMDiff.prodMk_space h.contMDiff) e (h.transverse _ hx hg)
  zero_iff _ hx := h.zero_iff _ hx
  pos_iff _ hx := h.pos_iff _ hx
  not_sphere x hx := ⟨fun f => (h.not_sphere _ hx).false <| by
    rw [show (P.comap e).side ∩ (g ∘ e) ⁻¹' {0} = e ⁻¹' (P.side ∩ g ⁻¹' {0}) from rfl,
      connectedComponentIn_preimage] at f
    exact (e.toHomeomorph.subtype fun _ => Iff.rfl).symm.trans f⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] in
private theorem eulerCharacteristic_preimage (e : N ≃ₜ N') (s : Set N') :
    eulerCharacteristic ↥(e ⁻¹' s) = eulerCharacteristic ↥s :=
  eulerCharacteristic_eq_of_homotopyEquiv (e.subtype fun _ => Iff.rfl).toHomotopyEquiv

/-- Tautness is pulled back. -/
theorem IsTaut.comap (h : P.IsTaut) (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') : (P.comap e).IsTaut where
  spheresBoundBalls := h.spheresBoundBalls.preimage e
  balanced := ((eulerCharacteristic_preimage e.toHomeomorph P.rPlus).trans h.balanced).trans
    (eulerCharacteristic_preimage e.toHomeomorph P.rMinus).symm
  chi_le g hg := by
    have hc := hg.comap e.symm
    rw [show (P.comap e).comap e.symm = P from comap_symm_comap e.symm P] at hc
    refine (le_of_eq ?_).trans ((h.chi_le _ hc).trans
      (eulerCharacteristic_preimage e.toHomeomorph P.rPlus).ge)
    rw [← eulerCharacteristic_preimage e.toHomeomorph (P.side ∩ (g ∘ e.symm) ⁻¹' {0}),
      preimage_inter, ← preimage_comp, show (g ∘ e.symm) ∘ e.toHomeomorph = g from
        comp_comp_symm g e.symm]
    rfl

theorem HasCoherentRim.comap (h : P.HasCoherentRim φ) (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') :
    (P.comap e).HasCoherentRim (φ ∘ e) := fun x hx => by
  obtain ⟨c, hc, hi, hm, h0, h1, hs, hco⟩ := h _ (isParallelToFilled_comap.1 hx)
  refine ⟨e.symm ∘ c, e.symm.continuous.comp_continuousOn hc, e.symm.injective.comp_injOn hi,
    fun p hp => ?_, ?_, fun z => ?_, fun z t ht => ?_, fun z => (hco z).mono fun t ht => ?_⟩
  · simpa using hm hp
  · rw [image_comp, h0, comap_rim, connectedComponentIn_preimage e]
    exact e.symm_image_eq_preimage _
  · simpa using h1 z
  · simpa using hs z t ht
  · simpa using ht

/-- A normal rim is pulled back to a normal rim. -/
theorem HasNormalRim.comap (h : P.HasNormalRim φ) (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') :
    (P.comap e).HasNormalRim (φ ∘ e) := by
  refine ⟨h.1.preimage e.toHomeomorph, fun hb => h.2.1 ?_, h.2.2.comap e⟩
  simpa [preimage_preimage, preimage_sdiff] using hb.preimage e.toHomeomorph.symm

theorem filledBand_comap (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') (δ : ℝ) :
    (P.comap e).filledBand δ = e ⁻¹' P.filledBand δ := by
  ext y
  constructor
  · rintro ⟨x, hx, hy⟩
    rw [show {z ∈ (P.comap e).edge | |(P.comap e).sign z| ≤ δ} =
      e ⁻¹' {z ∈ P.edge | |P.sign z| ≤ δ} from rfl, connectedComponentIn_preimage e] at hy
    exact ⟨e x, hx, hy⟩
  · rintro ⟨x, hx, hy⟩
    refine ⟨e.symm x, by simpa using hx, ?_⟩
    rw [show {z ∈ (P.comap e).edge | |(P.comap e).sign z| ≤ δ} =
      e ⁻¹' {z ∈ P.edge | |P.sign z| ≤ δ} from rfl, connectedComponentIn_preimage e]
    simpa using hy

/-- A band rim is pulled back to a band rim. -/
theorem HasBandRim.comap (h : P.HasBandRim φ) (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') :
    (P.comap e).HasBandRim (φ ∘ e) := by
  obtain ⟨δ, hδ, hδ1, hband, hpar⟩ := h
  refine ⟨δ, hδ, hδ1, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨θ, hmono, hcont, hl, hr, heq⟩ := hband (e x) hx
    refine ⟨θ, hmono, hcont, hl, hr, fun y hy => ?_⟩
    rw [show {z ∈ (P.comap e).edge | |(P.comap e).sign z| ≤ δ} =
      e ⁻¹' {z ∈ P.edge | |P.sign z| ≤ δ} from rfl, connectedComponentIn_preimage e] at hy
    exact heq (e y) hy
  · rw [filledBand_comap]
    exact hpar _ (isParallelToFilled_comap.1 hx)

end Piece

variable {P P' : Piece N'}

theorem IsDemotion.comap (h : IsDemotion P P') (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') :
    IsDemotion (P.comap e) (P'.comap e) :=
  ⟨by simp [h.1], by simp [h.2.1],
    ⟨preimage_mono h.2.2.1, fun hs =>
      h.2.2.2 ((preimage_subset_preimage_iff (by simp)).1 hs)⟩⟩

end Sutured

end Canon

end
