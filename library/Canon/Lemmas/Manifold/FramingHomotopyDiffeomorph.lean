/-
Framings and homotopies of framings carried by a diffeomorphism.
-/
import Canon.Manifold.FramingHomotopy
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Framings under diffeomorphisms

A diffeomorphism `φ` from `M` onto `M'` carries a frame field `F` of `M` to the frame field `G`
of `M'` with `G (φ p) = dφ_p ∘ F p`. If `φ` preserves orientation, then `G` is a framing when
`F` is one (`Manifold.IsFraming.map_diffeomorph`), and homotopic framings are carried to
homotopic framings (`Manifold.FramingHomotopic.map_diffeomorph`). Every frame field is carried
to exactly one frame field (`Manifold.exists_frame_map_diffeomorph`,
`Manifold.frame_map_diffeomorph_unique`), and the inverse of `φ` carries `G` back to `F`
(`Manifold.frame_map_diffeomorph_symm`).
-/

open scoped Manifold ContDiff Topology
open Set Filter Module

namespace Manifold

variable {n : ℕ} {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) B}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) B'}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace B M]
  [TopologicalSpace M'] [ChartedSpace B' M']

/-- Every frame field is carried by a diffeomorphism to a frame field. -/
theorem exists_frame_map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p) :
    ∃ G : (q : M') → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I' q,
      ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v) := by
  have hex : ∀ q : M', ∃ Gq : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I' q,
      ∀ p, φ p = q → ∀ v, HEq (Gq v) (mfderiv I I' φ p (F p v)) := by
    intro q
    obtain ⟨p, rfl⟩ : ∃ p, φ p = q := ⟨φ.symm q, φ.apply_symm_apply q⟩
    refine ⟨(F p).trans (φ.mfderivToContinuousLinearEquiv (by simp) p).toLinearEquiv,
      fun p' hp' v => ?_⟩
    obtain rfl : p' = p := φ.injective hp'
    exact HEq.rfl
  choose G hG using hex
  exact ⟨G, fun p v => eq_of_heq (hG (φ p) p rfl v)⟩

/-- The frame field to which a diffeomorphism carries a frame field is determined. -/
theorem frame_map_diffeomorph_unique (φ : M ≃ₘ^∞⟮I, I'⟯ M')
    {F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}
    {G G' : (q : M') → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I' q}
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v))
    (hG' : ∀ p v, G' (φ p) v = mfderiv I I' φ p (F p v)) : G = G' := by
  funext q
  obtain ⟨p, rfl⟩ : ∃ p, φ p = q := ⟨φ.symm q, φ.apply_symm_apply q⟩
  exact LinearEquiv.ext fun v => (hG p v).trans (hG' p v).symm

/-- If a diffeomorphism `φ` carries the frame field `F` to the frame field `G`, then its
inverse carries `G` to `F`. -/
theorem frame_map_diffeomorph_symm (φ : M ≃ₘ^∞⟮I, I'⟯ M')
    {F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}
    {G : (q : M') → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I' q}
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) (q : M')
    (v : EuclideanSpace ℝ (Fin n)) :
    F (φ.symm q) v = mfderiv I' I φ.symm q (G q v) := by
  have key : ∀ q' : M', q' = q →
      (mfderiv I' I φ.symm q' (G q' v) : EuclideanSpace ℝ (Fin n)) =
        mfderiv I' I φ.symm q (G q v) := by
    rintro _ rfl
    rfl
  have h1 : mfderiv I' I φ.symm (φ (φ.symm q)) (mfderiv I I' φ (φ.symm q) (F (φ.symm q) v)) =
      F (φ.symm q) v := by
    have h2 := mfderiv_comp (φ.symm q) (φ.symm.contMDiff.mdifferentiableAt (by simp))
      (φ.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt I I' φ (φ.symm q))
    have h3 : (φ.symm ∘ φ : M → M) = id := funext φ.symm_apply_apply
    rw [h3, mfderiv_id] at h2
    exact (congrArg (fun L : TangentSpace I (φ.symm q) →L[ℝ] TangentSpace I (φ.symm q) =>
      L (F (φ.symm q) v)) h2).symm
  rw [← hG] at h1
  exact h1.symm.trans (key _ (φ.apply_symm_apply q))

variable [IsManifold I ∞ M] [IsManifold I' ∞ M']

/-- A diffeomorphism which preserves orientation carries a framing to a framing: if `G` is the
frame field `F` carried by the differential of `φ`, and `F` is a framing for `o`, then `G` is a
framing for `o'`. -/
theorem IsFraming.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') {o : Orientation I M}
    {o' : Orientation I' M'} (hφ : o.Preserves o' φ)
    {F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}
    {G : (q : M') → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I' q}
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) (h : IsFraming o F) :
    IsFraming o' G := by
  refine ⟨?_, fun q => ?_⟩
  · have h1 : Continuous fun q : M' × EuclideanSpace ℝ (Fin n) =>
        tangentMap I I' φ (⟨φ.symm q.1, F (φ.symm q.1) q.2⟩ : TangentBundle I M) :=
      (φ.contMDiff.continuous_tangentMap (by simp)).comp
        (h.1.comp ((φ.symm.continuous.comp continuous_fst).prodMk continuous_snd))
    have key : (fun q : M' × EuclideanSpace ℝ (Fin n) =>
        (⟨q.1, G q.1 q.2⟩ : TangentBundle I' M')) =
        fun q => tangentMap I I' φ (⟨φ.symm q.1, F (φ.symm q.1) q.2⟩ : TangentBundle I M) := by
      funext ⟨q, v⟩
      obtain ⟨p, rfl⟩ := φ.surjective q
      have hp : φ.symm (φ p) = p := φ.symm_apply_apply p
      change (⟨φ p, G (φ p) v⟩ : TangentBundle I' M') =
        tangentMap I I' φ (⟨φ.symm (φ p), F (φ.symm (φ p)) v⟩ : TangentBundle I M)
      rw [hp, tangentMap, hG]
    rw [key]
    exact h1
  · obtain ⟨p, rfl⟩ : ∃ p, φ p = q := ⟨φ.symm q, φ.apply_symm_apply q⟩
    obtain ⟨A, hA, hAo⟩ := hφ p
    have hGA : G (φ p) = (F p).trans A := LinearEquiv.ext fun v => by
      rw [hG, LinearEquiv.trans_apply, hA]
    have h2 := h.2 p
    rw [hGA]
    refine (Orientation.map_trans_apply (F p) A _).trans ?_
    rw [h2]
    exact (Orientation.reindex_finCongr_self _ _).symm.trans hAo

/-- A diffeomorphism which preserves orientation carries homotopic framings to homotopic
framings. -/
theorem FramingHomotopic.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') {o : Orientation I M}
    {o' : Orientation I' M'} (hφ : o.Preserves o' φ)
    {F₀ F₁ : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}
    {G₀ G₁ : (q : M') → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I' q}
    (hG₀ : ∀ p v, G₀ (φ p) v = mfderiv I I' φ p (F₀ p v))
    (hG₁ : ∀ p v, G₁ (φ p) v = mfderiv I I' φ p (F₁ p v)) (h : FramingHomotopic o F₀ F₁) :
    FramingHomotopic o' G₀ G₁ := by
  obtain ⟨K, hK, hKf, rfl, rfl⟩ := h
  choose L hL using fun t => exists_frame_map_diffeomorph φ (K t)
  refine ⟨L, ?_, fun t => (hKf t).map_diffeomorph φ hφ (hL t),
    frame_map_diffeomorph_unique φ (hL 0) hG₀, frame_map_diffeomorph_unique φ (hL 1) hG₁⟩
  have h1 : Continuous fun q : (unitInterval × M') × EuclideanSpace ℝ (Fin n) =>
      tangentMap I I' φ (⟨φ.symm q.1.2, K q.1.1 (φ.symm q.1.2) q.2⟩ : TangentBundle I M) :=
    (φ.contMDiff.continuous_tangentMap (by simp)).comp
      (hK.comp (((continuous_fst.comp continuous_fst).prodMk
        (φ.symm.continuous.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd))
  have key : (fun q : (unitInterval × M') × EuclideanSpace ℝ (Fin n) =>
      (⟨q.1.2, L q.1.1 q.1.2 q.2⟩ : TangentBundle I' M')) =
      fun q => tangentMap I I' φ
        (⟨φ.symm q.1.2, K q.1.1 (φ.symm q.1.2) q.2⟩ : TangentBundle I M) := by
    funext ⟨⟨t, q⟩, v⟩
    obtain ⟨p, rfl⟩ : ∃ p, φ p = q := ⟨φ.symm q, φ.apply_symm_apply q⟩
    have hp : φ.symm (φ p) = p := φ.symm_apply_apply p
    change (⟨φ p, L t (φ p) v⟩ : TangentBundle I' M') =
      tangentMap I I' φ (⟨φ.symm (φ p), K t (φ.symm (φ p)) v⟩ : TangentBundle I M)
    rw [hp, tangentMap, hL]
  rw [key]
  exact h1

end Manifold
