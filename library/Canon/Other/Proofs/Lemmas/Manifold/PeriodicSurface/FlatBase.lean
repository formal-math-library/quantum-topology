import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.PatternRegion
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.PeriodicSurface.PeriodicForm
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.DiscChart
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertLatticeSum.Basic
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleTorus
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Twist
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Flat connections on punctured closed surfaces

Elements of `SU(n)` with prescribed classes whose product is, in positive genus, anything, and in
genus zero one, are the monodromies of a flat form on the standard surface less the centres of
discs, equal to the diagonal angular form near each centre. The periodic form of the plane descends
to the punctured torus of a handle, or to the annulus of a disc, and the disc theorem moves the
punctures to the centres.

## Main results

* `Canon.exists_flat_form_punctured_surface`
-/

noncomputable section

open Matrix Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ}

/-- The coordinates of the Euclidean plane. -/
private abbrev euclideanPlane : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- Complex conjugation in the coordinates of the Euclidean plane. -/
private abbrev euclideanPlaneConj : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (euclideanPlane.symm.trans Complex.conjCLE).trans euclideanPlane

/-- On a connected part of the plane a local diffeomorphism to an oriented surface preserves the
orientations, or does so after conjugation. -/
theorem exists_positive_reparametrisation {S : ClosedOrientedManifold 2} {ψ : ℂ → S.carrier}
    {O : Set ℂ} (hOc : IsPreconnected O) (hOconj : ∀ z ∈ O, starRingEnd ℂ z ∈ O)
    (hψ : ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ z) :
    ∃ κ : ℂ ≃L[ℝ] ℂ, ((∀ z, κ z = z) ∨ ∀ z, κ z = starRingEnd ℂ z) ∧
      ∀ z ∈ O, PreservesOrientationAt (standardOrientation 2) S.orientation
        (fun v ↦ ψ (κ (euclideanPlane.symm v))) (euclideanPlane z) := by
  have hdiff : ∀ v ∈ euclideanPlane '' O, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞
      (ψ ∘ euclideanPlane.symm) v := by
    rintro _ ⟨z, hz, rfl⟩
    exact (euclideanPlane.symm.toDiffeomorph.isLocalDiffeomorph _).comp (K := 𝓡 2) (P := S.carrier)
      (by simpa using hψ z hz)
  have hpre : IsPreconnected (euclideanPlane '' O) :=
    hOc.image _ euclideanPlane.continuous.continuousOn
  by_cases h : ∀ z ∈ O, PreservesOrientationAt (standardOrientation 2) S.orientation
      (ψ ∘ euclideanPlane.symm) (euclideanPlane z)
  · exact ⟨ContinuousLinearEquiv.refl ℝ ℂ, .inl fun z ↦ rfl, h⟩
  push Not at h
  obtain ⟨z₀, hz₀, hne⟩ := h
  have hneg : ∀ v ∈ euclideanPlane '' O, PreservesOrientationAt (standardOrientation 2)
      (-S.orientation)
      (ψ ∘ euclideanPlane.symm) v := fun v hv ↦
    PreservesOrientationAt.of_isPreconnected hpre
      (fun y hy ↦ (hdiff y hy).contMDiffAt.of_le (by simp))
      (fun y hy ↦ bijective_differential (hdiff y hy) (by simp)) ⟨z₀, hz₀, rfl⟩
      ((preservesOrientationAt_or_neg
        (bijective_differential (hdiff _ ⟨z₀, hz₀, rfl⟩) (by simp))).resolve_left hne) hv
  refine ⟨Complex.conjCLE, .inr fun z ↦ rfl, fun z hz ↦ ?_⟩
  have hc : PreservesOrientationAt (standardOrientation 2) (-standardOrientation 2)
      euclideanPlaneConj (euclideanPlane z) := by
    refine (preservesOrientationAt_or_neg (bijective_differential
      (euclideanPlaneConj.toDiffeomorph.isLocalDiffeomorph _) (show (∞ : WithTop ℕ∞) ≠ 0 by simp))
        ).resolve_left
        fun h ↦ ?_
    unfold PreservesOrientationAt differential at h
    rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.coe_toDiffeomorph, euclideanPlaneConj.fderiv] at h
    have hd := (preservesOrientation_self_iff_det_pos _ _).1 h
    have e : LinearMap.det
        (euclideanPlaneConj : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap =
        LinearMap.det Complex.conjAe.toLinearMap :=
      LinearMap.det_conj Complex.conjAe.toLinearMap euclideanPlane.toLinearEquiv
    rw [e, Complex.det_conjAe] at hd
    linarith
  have hmem : euclideanPlaneConj (euclideanPlane z) ∈ euclideanPlane '' O :=
    ⟨starRingEnd ℂ z, hOconj z hz, by simp⟩
  have h2 := PreservesOrientationAt.comp (preservesOrientationAt_neg_left_iff.2 (hneg _ hmem)) hc
    ((hdiff _ hmem).contMDiffAt.mdifferentiableAt (by simp))
    euclideanPlaneConj.differentiableAt.mdifferentiableAt
  exact h2.congr (Eventually.of_forall fun v ↦ by simp)

variable {s : ℕ} {L : ℝ}

/-- A periodic form of the plane descends along a parametrisation of part of a surface to a flat
form standard in given discs. -/
theorem exists_flatForm_of_parametrisation {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]
    {c : Fin s → ℂ → S.carrier} (hc : ∀ i, IsPositiveDiscChart S (c i))
    (hd : Pairwise fun i j ↦ Disjoint (range (c i)) (range (c j)))
    (hL : L = 5 * (s + 4)) {θ : Fin (s + 1) → Fin n → ℝ}
    {F : MatrixOneForm 𝓘(ℝ, ℂ) ℂ n}
    (hFper : ∀ (a b : ℤ) (z : ℂ), F (z + (a * L + b * L * Complex.I)) = F z)
    (hFflat : IsFlatFormOn F
      {z | ∀ (l : Fin s) (a b : ℤ), z ≠ bandCentre l + (a * L + b * L * Complex.I)})
    (hFstd : ∀ (l : Fin s) (z : ℂ), Complex.normSq z < 1 / 4 → ∀ w : ℂ,
      F ((bandCentre l : ℂ) + z) w = diagonal fun j ↦
        ((-(w / z).im / (2 * Real.pi) * θ l.castSucc j : ℝ) : ℂ) * Complex.I)
    {ψ : ℂ → S.carrier} {O V : Set ℂ} (hO : IsOpen O) (hOc : IsPreconnected O)
    (hOconj : ∀ z ∈ O, starRingEnd ℂ z ∈ O) (hOl : ∀ l : Fin s, (bandCentre l : ℂ) ∈ O)
    (hψ : ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ z)
    (hfib : ∀ z ∈ O, ∀ z' ∈ O, ψ z = ψ z' → ∃ a b : ℤ,
      z' = z + (a * L + b * L * Complex.I) ∧ ∀ w, ψ (w + (a * L + b * L * Complex.I)) = ψ w)
    (hψper : ∀ (r : ℝ) (a b : ℤ), (r + (a * L + b * L * Complex.I) : ℂ) ∈ O →
      ψ (r + (a * L + b * L * Complex.I)) = ψ r)
    (hVconj : ∀ z ∈ V, starRingEnd ℂ z ∈ V) (hFV : ∀ z ∈ V, F z = 0)
    {K : Set ℂ} (hK : IsCompact K) (hKO : K ⊆ O) (hKconj : ∀ z ∈ K, starRingEnd ℂ z ∈ K)
    (hKV : ∀ z ∈ O, z ∉ V → ∃ z' ∈ K, ψ z' = ψ z) :
    ∃ (A : MatrixOneForm (𝓡 2) S.carrier n) (ρ : ℝ), 0 < ρ ∧
      (∀ x v, (A x v)ᴴ = -A x v ∧ Matrix.trace (A x v) = 0) ∧
      IsFlatFormOn A (range fun i ↦ c i 0)ᶜ ∧
      ∀ i (z : ℂ), ‖z‖ < ρ → ∀ w : ℂ, A (c i z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (c i) z w) =
        diagonal fun j ↦ ((-(w / z).im / (2 * Real.pi) * θ i.rev.castSucc j : ℝ) : ℂ) *
          Complex.I := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hLpos : 0 < L := by linarith
  obtain ⟨κ, hκ, hκo⟩ := exists_positive_reparametrisation hOc hOconj hψ
  have hκκ : ∀ z, κ (κ z) = z := fun z ↦ by rcases hκ with h | h <;> simp [h]
  have hκO : ∀ z ∈ O, κ z ∈ O := fun z hz ↦ by
    rcases hκ with h | h <;> rw [h]
    exacts [hz, hOconj z hz]
  have hκper : ∀ a b : ℤ, ∃ b' : ℤ, κ ((a : ℂ) * L + b * L * Complex.I) =
      (a : ℂ) * L + b' * L * Complex.I := fun a b ↦ by
    rcases hκ with h | h
    · exact ⟨b, h _⟩
    · exact ⟨-b, by rw [h]; simp⟩
  have hκre : ∀ r : ℝ, κ r = r := fun r ↦ by rcases hκ with h | h <;> simp [h]
  have hψκ : ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (ψ ∘ κ) z := fun z hz ↦
    (κ.toDiffeomorph.isLocalDiffeomorph z).comp (K := 𝓡 2) (P := S.carrier) (hψ _ (hκO z hz))
  -- move the marked points to the centres
  let p : Fin s → ℂ := fun i ↦ (bandCentre (i.rev : ℕ) : ℂ)
  let jt : Fin s → EuclideanSpace ℝ (Fin 2) → S.carrier := fun i v ↦
    ψ (κ (p i + euclideanPlane.symm v))
  let jc : Fin s → EuclideanSpace ℝ (Fin 2) → S.carrier := fun i v ↦ c i (euclideanPlane.symm v)
  have hjt : ∀ i, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (jt i) 0 := fun i ↦ by
    let e : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ ℂ :=
      { toEquiv := euclideanPlane.symm.toEquiv.trans (Equiv.addLeft (p i))
        contMDiff_toFun := (contDiff_const.add euclideanPlane.symm.contDiff).contMDiff
        contMDiff_invFun := (euclideanPlane.contDiff.comp
          (contDiff_const.add contDiff_id)).contMDiff }
    exact (e.isLocalDiffeomorph 0).comp (K := 𝓡 2) (P := S.carrier)
      (hψκ _ (show p i + euclideanPlane.symm 0 ∈ O by rw [map_zero, add_zero]; exact hOl i.rev))
  have hjto : ∀ i, PreservesOrientationAt (standardOrientation 2) S.orientation (jt i) 0 := by
    intro i
    have h := hκo (p i) (hOl i.rev)
    have hτ : PreservesOrientationAt (standardOrientation 2) (standardOrientation 2)
        (fun v ↦ euclideanPlane (p i) + v) 0 := by
      unfold PreservesOrientationAt differential
      rw [mfderiv_eq_fderiv, fderiv_const_add, fderiv_fun_id]
      exact (preservesOrientation_self_iff_det_pos _ _).2 (by simp)
    have hh : PreservesOrientationAt (standardOrientation 2) S.orientation
        (fun v ↦ ψ (κ (euclideanPlane.symm v))) (euclideanPlane (p i) + 0) := by rwa [add_zero]
    have hd : MDifferentiableAt (𝓡 2) (𝓡 2) (fun v ↦ ψ (κ (euclideanPlane.symm v)))
        (euclideanPlane (p i) + 0) := by
      rw [add_zero]
      have hk : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (ψ ∘ κ)
          (euclideanPlane.symm (euclideanPlane (p i))) := by
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact hψκ _ (hOl i.rev)
      exact ((euclideanPlane.symm.toDiffeomorph.isLocalDiffeomorph (euclideanPlane (p i))).comp
        (K := 𝓡 2) (P := S.carrier) hk).mdifferentiableAt (by simp)
    refine (PreservesOrientationAt.comp hh hτ hd
      (differentiableAt_id.const_add _).mdifferentiableAt).congr
      (Eventually.of_forall fun v ↦ ?_)
    simp only [jt, Function.comp_apply, map_add, ContinuousLinearEquiv.symm_apply_apply]
  have hjc : ∀ i, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (jc i) 0 := fun i ↦
    (euclideanPlane.symm.toDiffeomorph.isLocalDiffeomorph 0).comp (K := 𝓡 2) (P := S.carrier)
      ((hc i).isLocalDiffeomorph _)
  have hinj : Injective fun i ↦ jt i 0 := by
    intro i k hik
    simp only [jt, map_zero, add_zero, p, hκre] at hik
    obtain ⟨a, b, hab, -⟩ := hfib _ (hOl i.rev) _ (hOl k.rev) hik
    have hre : bandCentre k.rev = bandCentre i.rev + a * L := by
      simpa using congrArg Complex.re hab
    have hi := bandCentre_mem hL i.rev.castSucc
    have hk := bandCentre_mem hL k.rev.castSucc
    rw [Fin.val_castSucc] at hi hk
    have ha : a = 0 := by
      have h1 : (a : ℝ) < 1 := by nlinarith
      have h2 : (-1 : ℝ) < a := by nlinarith
      have h1' : a < 1 := by exact_mod_cast h1
      have h2' : -1 < a := by exact_mod_cast h2
      omega
    rw [ha, Int.cast_zero, zero_mul, add_zero, bandCentre, bandCentre] at hre
    have he : ((i.rev : ℕ) : ℝ) = (k.rev : ℕ) := by linarith
    exact Fin.rev_injective (Fin.ext (by exact_mod_cast he))
  obtain ⟨g, hg, hgerm⟩ := exists_isCompactlyIsotopicToId_germs (le_refl 2) hjt hjc hjto
    (fun i ↦ (hc i).isOrientationPreserving 0) hinj (fun i k hik ↦ by
      by_contra hne
      exact Set.disjoint_left.1 (hd hne) ⟨_, rfl⟩ ⟨_, hik.symm⟩)
  obtain ⟨φ, rfl⟩ := hg.isIsotopicToIdIn_univ.exists_diffeomorph
  let χ : ℂ → S.carrier := fun z ↦ φ (ψ (κ z))
  have hχ : ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ χ z := fun z hz ↦
    (hψκ z hz).comp (K := 𝓡 2) (P := S.carrier) (φ.isLocalDiffeomorph _)
  have hF0 : ∀ (l : Fin s) (a b : ℤ) (v : ℂ),
      F ((bandCentre l : ℂ) + (a * L + b * L * Complex.I)) v = 0 := by
    intro l a b v
    have e : ∀ y, y = (bandCentre l : ℂ) + 0 → F y v = 0 := by
      rintro y rfl
      rw [hFstd l 0 (by simp) v]
      simp
    have h := hFper a b (bandCentre l : ℂ)
    exact (congrArg (fun L : ℂ →ₗ[ℝ] _ ↦ L v) h).trans (e _ (add_zero _).symm)
  obtain ⟨A, hAval, hAzero, hAflat⟩ := (hFflat.mono (inter_subset_right (s := O))).exists_descended
    (I := 𝓡 2) (M := S.carrier) hO hχ (fun z hz z' hz' he ↦ by
      obtain ⟨a, b, hab, hw⟩ := hfib _ (hκO z hz) _ (hκO z' hz') (φ.injective he)
      obtain ⟨b', hb'⟩ := hκper a b
      refine ⟨a * L + b' * L * Complex.I, ?_, fun w ↦ ?_, hFper a b' z⟩
      · rw [← hκκ z', hab, map_add, hκκ, hb']
      · show φ (ψ (κ (w + _))) = φ (ψ (κ w))
        rw [← hb', map_add, hκκ, hw])
    hK hKO (fun z hz hne ↦ by
      have hzV : κ z ∉ V := fun h ↦ hne <| hFV z <| by
        rw [← hκκ z]
        rcases hκ with hk | hk <;> rw [hk]
        exacts [h, hVconj _ h]
      obtain ⟨z', hz', he⟩ := hKV _ (hκO z hz) hzV
      refine ⟨κ z', ?_, by show φ (ψ (κ (κ z'))) = φ (ψ (κ z)); rw [hκκ, he]⟩
      rcases hκ with hk | hk <;> rw [hk]
      exacts [hz', hKconj z' hz'])
  refine ⟨A, ?_⟩
  have hgerm' : ∀ i, ∀ᶠ z : ℂ in 𝓝 0, χ (p i + z) = c i z ∧ p i + z ∈ O ∧
      Complex.normSq z < 1 / 4 := by
    intro i
    have h1 : ∀ᶠ z : ℂ in 𝓝 0, χ (p i + z) = c i z := by
      have h := (euclideanPlane.continuous.tendsto' 0 0 (map_zero _)).eventually (hgerm i)
      filter_upwards [h] with z hz
      simp only [jt, jc, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at hz
      exact hz
    refine h1.and (((continuous_const.add continuous_id).tendsto' 0 (p i) (add_zero _)).eventually
      (hO.eventually_mem (hOl i.rev)) |>.and ?_)
    exact (isOpen_lt Complex.continuous_normSq continuous_const).eventually_mem
      (show Complex.normSq 0 < 1 / 4 by simp)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hgerm')
  have hpt : ∀ (i : Fin s) (a b : ℤ),
      ((bandCentre (i.rev : ℕ) : ℂ) + (a * L + b * L * Complex.I)) ∈ O →
      χ ((bandCentre (i.rev : ℕ) : ℂ) + (a * L + b * L * Complex.I)) = c i 0 := by
    intro i a b hab
    obtain ⟨b', hb'⟩ := hκper a b
    have hkO := hκO _ hab
    rw [map_add, hb', hκre] at hkO
    show φ (ψ (κ _)) = c i 0
    rw [map_add, hb', hκre, hψper _ a b' hkO, ← hκre (bandCentre (i.rev : ℕ))]
    simpa [χ, p] using (hball (y := 0) (by simpa using hρ) i).1
  refine ⟨ρ, hρ, fun x v ↦ ?_, fun x hx ↦ ?_, fun i z hz w ↦ ?_⟩
  · rcases hAzero x v with h | ⟨z, hz, w, h⟩
    · simp [h]
    rw [h]
    by_cases hzP : ∀ (l : Fin s) (a b : ℤ), z ≠ bandCentre l + (a * L + b * L * Complex.I)
    · exact hFflat.conjTranspose_eq_neg_and_trace_eq_zero hzP w
    · push Not at hzP
      obtain ⟨l, a, b, rfl⟩ := hzP
      rw [show F _ w = 0 from hF0 l a b w]
      simp
  · refine hAflat x ?_
    by_cases hxK : x ∈ χ '' K
    · obtain ⟨z, hz, rfl⟩ := hxK
      refine .inl ⟨z, ⟨hKO hz, fun l a b he ↦ hx ⟨l.rev, ?_⟩⟩, rfl⟩
      have hzO := hKO hz
      rw [he] at hzO ⊢
      have h := hpt l.rev a b (by rwa [Fin.rev_rev])
      rw [Fin.rev_rev] at h
      exact h.symm
    · exact .inr hxK
  · obtain ⟨he, hzO, hsq⟩ := hball (by simpa using hz) i
    have hev : (fun y ↦ χ (p i + y)) =ᶠ[𝓝 z] c i :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball 0 ρ by simpa using hz))
        fun y hy ↦ (hball hy i).1
    have hder : @Eq (EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (c i) z w)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) χ (p i + z) w) := by
      have ht := ((hasFDerivAt_id (𝕜 := ℝ) z).const_add (p i)).hasMFDerivAt
      have h := (((hχ _ hzO).mdifferentiableAt (by simp)).hasMFDerivAt.comp z ht).mfderiv
      exact (congrArg (fun L ↦ L w) (hev.mfderiv_eq.symm.trans h) :)
    have hcast : ∀ x y : S.carrier, x = y → ∀ u u' : EuclideanSpace ℝ (Fin 2), u = u' →
        A x u = A y u' := by
      rintro x y rfl u u' rfl
      rfl
    rw [hcast _ _ he.symm _ _ hder]
    exact (hAval _ hzO w).trans (hFstd i.rev z hsq w)

/-- The closed period cell centred on the axis. -/
def periodCell (L : ℝ) : Set ℂ := {z | z.re ∈ Icc 0 L ∧ z.im ∈ Icc (-(L / 2)) (L / 2)}

/-- The unit collars of the horizontal edges of the period cells. -/
def edgeCollar (L : ℝ) : Set ℂ := {z | ∃ b : ℤ, |z.im + L / 2 - b * L| < 1}

/-- The unit squares about the corners of the period cells. -/
def cornerSquares (L : ℝ) : Set ℂ :=
  {z | ∃ a b : ℤ, |z.re - a * L| < 1 ∧ |z.im + L / 2 - b * L| < 1}

theorem isCompact_periodCell (L : ℝ) : IsCompact (periodCell L) := by
  rw [show periodCell L = (fun p : ℝ × ℝ ↦ Complex.equivRealProdCLM.symm p) ''
      (Icc 0 L ×ˢ Icc (-(L / 2)) (L / 2)) by
    ext z
    refine ⟨fun hz ↦ ⟨(z.re, z.im), hz, Complex.ext (by simp) (by simp)⟩, ?_⟩
    rintro ⟨p, hp, rfl⟩
    exact ⟨by simpa using hp.1, by simpa using hp.2⟩]
  exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

theorem conj_mem_periodCell {z : ℂ} (hz : z ∈ periodCell L) :
    starRingEnd ℂ z ∈ periodCell L := by
  simpa [periodCell, and_comm, neg_le] using hz

theorem exists_sub_mem_periodCell (hL : 0 < L) (z : ℂ) :
    ∃ a b : ℤ, z - (a * L + b * L * Complex.I) ∈ periodCell L := by
  refine ⟨⌊z.re / L⌋, ⌊z.im / L + 1 / 2⌋, ?_⟩
  have a1 := (le_div_iff₀ hL).1 (Int.floor_le (z.re / L))
  have a2 := (div_lt_iff₀ hL).1 (Int.lt_floor_add_one (z.re / L))
  have b1 := Int.floor_le (z.im / L + 1 / 2)
  have b2 := Int.lt_floor_add_one (z.im / L + 1 / 2)
  have hdiv : z.im / L * L = z.im := div_mul_cancel₀ _ hL.ne'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> nlinarith

theorem isOpen_edgeCollar (L : ℝ) : IsOpen (edgeCollar L) := by
  simp only [edgeCollar, Set.ofPred_exists]
  exact isOpen_iUnion fun b ↦ isOpen_lt (((Complex.continuous_im.add continuous_const).sub
    continuous_const).abs) continuous_const

theorem isOpen_cornerSquares (L : ℝ) : IsOpen (cornerSquares L) := by
  simp only [cornerSquares, Set.ofPred_exists, Set.ofPred_and]
  exact isOpen_iUnion fun a ↦ isOpen_iUnion fun b ↦
    (isOpen_lt ((Complex.continuous_re.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt (((Complex.continuous_im.add continuous_const).sub continuous_const).abs)
        continuous_const)

theorem conj_mem_edgeCollar {z : ℂ} (hz : z ∈ edgeCollar L) :
    starRingEnd ℂ z ∈ edgeCollar L := by
  obtain ⟨b, hb⟩ := hz
  refine ⟨1 - b, lt_of_eq_of_lt ?_ hb⟩
  rw [← abs_neg]
  congr 1
  simp
  ring

theorem conj_mem_cornerSquares {z : ℂ} (hz : z ∈ cornerSquares L) :
    starRingEnd ℂ z ∈ cornerSquares L := by
  obtain ⟨a, b, h1, h2⟩ := hz
  refine ⟨a, 1 - b, by simpa using h1, lt_of_eq_of_lt ?_ h2⟩
  rw [← abs_neg]
  congr 1
  simp
  ring

/-- The strip between the edges, wrapped round an annulus of a disc of the surface. -/
theorem exists_annulusParametrisation (S : ClosedOrientedManifold 2) [Nonempty S.carrier]
    (hLpos : 0 < L) :
    ∃ (ψ : ℂ → S.carrier) (O : Set ℂ), IsOpen O ∧ IsPreconnected O ∧
      (∀ z ∈ O, starRingEnd ℂ z ∈ O) ∧ (∀ r : ℝ, (r : ℂ) ∈ O) ∧
      (∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ z) ∧
      (∀ z ∈ O, ∀ z' ∈ O, ψ z = ψ z' → ∃ a b : ℤ,
        z' = z + (a * L + b * L * Complex.I) ∧
          ∀ w, ψ (w + (a * L + b * L * Complex.I)) = ψ w) ∧
      (∀ (r : ℝ) (a b : ℤ), (r + (a * L + b * L * Complex.I) : ℂ) ∈ O →
        ψ (r + (a * L + b * L * Complex.I)) = ψ r) ∧
      periodCell L ∩ (edgeCollar L)ᶜ ⊆ O ∧
      ∀ z ∈ O, z ∉ edgeCollar L → ∃ z' ∈ periodCell L ∩ (edgeCollar L)ᶜ, ψ z' = ψ z := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty S.carrier)
  obtain ⟨c₀, hc₀, -, -⟩ := exists_isPositiveDiscChart _ x₀ univ_mem
  let k : ℂ := 2 * Real.pi * Complex.I / L
  have hk : k ≠ 0 := by simp [k, hLpos.ne', Real.pi_ne_zero]
  have hkL : ∀ a : ℤ, k * (a * L) = a * (2 * Real.pi * Complex.I) := fun a ↦ by
    have : (L : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
    simp only [k]
    field_simp
  let ψ : ℂ → S.carrier := fun z ↦ c₀ (Complex.exp (k * z))
  have hper : ∀ (a : ℤ) (w : ℂ), ψ (w + a * L) = ψ w := fun a w ↦ by
    simp only [ψ]
    rw [mul_add, Complex.exp_add, hkL, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let em : ℂ ≃L[ℝ] ℂ :=
    (ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := ℂ) (Units.mk0 k hk)).restrictScalars ℝ
  refine ⟨ψ, {z | z.im ∈ Ioo (-(L / 2)) (L / 2)}, isOpen_Ioo.preimage Complex.continuous_im,
    ((convex_Ioo _ _).linear_preimage Complex.imLm).isPreconnected, ?_, fun r ↦ ?_,
    fun z _ ↦ ?_, fun z hz z' hz' he ↦ ?_, fun r a b hr ↦ ?_, ?_, ?_⟩
  · rintro z ⟨h1, h2⟩
    exact ⟨by simp; linarith, by simp; linarith⟩
  · exact ⟨by simp; linarith, by simp; linarith⟩
  · exact ((em.toDiffeomorph.isLocalDiffeomorph z).comp (K := 𝓘(ℝ, ℂ)) (P := ℂ)
      (CompanionTorus.isLocalDiffeomorph_cexp _)).comp (K := 𝓡 2)
        (P := S.carrier) (hc₀.isLocalDiffeomorph _)
  · obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hc₀.injective he)
    refine ⟨-m, 0, mul_left_cancel₀ hk ?_, fun w ↦ by simpa using hper (-m) w⟩
    simp only [Int.cast_zero, zero_mul, add_zero, mul_add, hkL]
    rw [hm]
    push_cast
    ring
  · have hb : b = 0 := by
      have h1 := hr.1
      have h2 := hr.2
      simp at h1 h2
      have h1' : (b : ℝ) < 1 := by nlinarith
      have h2' : (-1 : ℝ) < b := by nlinarith
      have h1'' : b < 1 := by exact_mod_cast h1'
      have h2'' : -1 < b := by exact_mod_cast h2'
      omega
    simpa [hb] using hper a r
  · rintro z ⟨⟨-, h1, h2⟩, hz⟩
    simp only [edgeCollar, mem_compl_iff, mem_ofPred_eq, not_exists, not_lt] at hz
    have hm := hz 0
    have hp := hz 1
    push_cast at hm hp
    refine ⟨lt_of_le_of_ne h1 fun h ↦ ?_, lt_of_le_of_ne h2 fun h ↦ ?_⟩
    · norm_num [← h] at hm
    · norm_num [h] at hp
  · intro z hz hzV
    refine ⟨z + (-⌊z.re / L⌋ : ℤ) * L, ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, hper _ z⟩
    · have := (le_div_iff₀ hLpos).1 (Int.floor_le (z.re / L))
      simp; linarith
    · have := (div_lt_iff₀ hLpos).1 (Int.lt_floor_add_one (z.re / L))
      simp; linarith
    · simp; linarith [hz.1]
    · simp; linarith [hz.2]
    · rintro ⟨d, hd⟩
      exact hzV ⟨d, by simpa using hd⟩

/-- The torus less a point, in angles, as the handle of a surface of positive genus. -/
theorem exists_torusParametrisation {g : ℕ} (hg : 0 < g) (hLpos : 0 < L) :
    ∃ (ψ : ℂ → (StandardCollar.surface g).carrier) (O : Set ℂ), IsOpen O ∧ IsPreconnected O ∧
      (∀ z ∈ O, starRingEnd ℂ z ∈ O) ∧ (∀ r : ℝ, (r : ℂ) ∈ O) ∧
      (∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ z) ∧
      (∀ z ∈ O, ∀ z' ∈ O, ψ z = ψ z' → ∃ a b : ℤ,
        z' = z + (a * L + b * L * Complex.I) ∧
          ∀ w, ψ (w + (a * L + b * L * Complex.I)) = ψ w) ∧
      (∀ (r : ℝ) (a b : ℤ), (r + (a * L + b * L * Complex.I) : ℂ) ∈ O →
        ψ (r + (a * L + b * L * Complex.I)) = ψ r) ∧
      periodCell L ∩ (cornerSquares L)ᶜ ⊆ O ∧
      ∀ z ∈ O, z ∉ cornerSquares L →
        ∃ z' ∈ periodCell L ∩ (cornerSquares L)ᶜ, ψ z' = ψ z := by
  classical
  obtain ⟨ι, hι, hi, ho, -⟩ := StandardSurface.exists_handleTorus (R := ℂ) (A := 1) hg
  let k : ℝ := 2 * Real.pi / L
  have hk : k ≠ 0 := div_ne_zero Real.two_pi_pos.ne' hLpos.ne'
  have hkL : k * L = 2 * Real.pi := div_mul_cancel₀ _ hLpos.ne'
  let e : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ ℝ × ℝ :=
    { toFun := fun z ↦ (k * z.re + Real.pi, k * z.im)
      invFun := fun q ↦ Complex.equivRealProdCLM.symm ((q.1 - Real.pi) / k, q.2 / k)
      left_inv := fun z ↦ Complex.ext (by simp; field_simp) (by simp; field_simp)
      right_inv := fun q ↦ by ext <;> simp [mul_div_cancel₀ _ hk]
      contMDiff_toFun := ((contDiff_const.mul Complex.reCLM.contDiff).add
          contDiff_const).contMDiff.prodMk (contDiff_const.mul Complex.imCLM.contDiff).contMDiff
      contMDiff_invFun := Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
        ((((contDiff_id.sub contDiff_const).div_const k).contMDiff.comp
          contMDiff_fst).prodMk_space ((contDiff_id.div_const k).contMDiff.comp contMDiff_snd)) }
  let T : ℂ → Skein.Torus.punctured := fun z ↦
    if h : Prod.map Circle.exp Circle.exp (e z) ∈ Skein.Torus.punctured then ⟨_, h⟩
    else ⟨((1 : Circle), (1 : Circle)), fun h ↦ by
      have := congrArg (fun q ↦ ((q : Circle × Circle).1 : ℂ).re) h
      simp [Skein.Torus.puncture, Circle.coe_exp] at this; norm_num at this⟩
  let O : Set ℂ := (range fun q : ℤ × ℤ ↦ (q.1 : ℂ) * L + ((q.2 : ℂ) + 1 / 2) * L * Complex.I)ᶜ
  have hpunct : ∀ z, z ∈ O ↔ Prod.map Circle.exp Circle.exp (e z) ∈ Skein.Torus.punctured := by
    intro z
    refine not_congr ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨⟨a, b⟩, rfl⟩
      refine Prod.ext (Circle.exp_eq_exp.2 ⟨a, ?_⟩) (Circle.exp_eq_exp.2 ⟨b, ?_⟩)
      · simp; linear_combination (a : ℝ) * hkL
      · simp; linear_combination ((b : ℝ) + 1 / 2) * hkL
    · obtain ⟨a, ha⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
      obtain ⟨b, hb⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
      replace ha : k * z.re + Real.pi = Real.pi + a * (2 * Real.pi) := ha
      replace hb : k * z.im = Real.pi + b * (2 * Real.pi) := hb
      refine ⟨(a, b), Complex.ext ?_ ?_⟩ <;> simp <;> refine mul_left_cancel₀ hk ?_
      · linear_combination (-1 : ℝ) * ha + (a : ℝ) * hkL
      · linear_combination (-1 : ℝ) * hb + ((b : ℝ) + 1 / 2) * hkL
  have hexp : ∀ (a b : ℤ) (w : ℂ), Prod.map Circle.exp Circle.exp
      (e (w + (a * L + b * L * Complex.I))) = Prod.map Circle.exp Circle.exp (e w) := by
    intro a b w
    refine Prod.ext (Circle.exp_eq_exp.2 ⟨a, ?_⟩) (Circle.exp_eq_exp.2 ⟨b, ?_⟩)
    · simp; linear_combination (a : ℝ) * hkL
    · simp; linear_combination (b : ℝ) * hkL
  have hTval : ∀ z ∈ O, ((T z : Skein.Torus.punctured) : Circle × Circle) =
      Prod.map Circle.exp Circle.exp (e z) := fun z hz ↦ by
    simp only [T, dif_pos ((hpunct z).1 hz)]
  have : Nonempty Skein.Torus.punctured := ⟨T 0⟩
  have hper : ∀ (a b : ℤ) (w : ℂ), ι (T (w + (a * L + b * L * Complex.I))) = ι (T w) := by
    intro a b w
    simp only [T, hexp]
  refine ⟨fun z ↦ ι (T z), O, ?_, ?_, ?_, fun r ↦ ?_, fun z hz ↦ ?_,
    fun z hz z' hz' he ↦ ?_, fun r a b _ ↦ hper a b r, ?_, ?_⟩
  · rw [show O = (Prod.map Circle.exp Circle.exp ∘ e) ⁻¹' Skein.Torus.punctured from
      Set.ext hpunct]
    exact Skein.Torus.punctured.isOpen.preimage
      ((Circle.exp.continuous.prodMap Circle.exp.continuous).comp e.continuous)
  · exact ((countable_range _).isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)).isPreconnected
  · rintro z hz ⟨⟨a, b⟩, h⟩
    refine hz ⟨(a, -b - 1), ?_⟩
    have h' := congrArg (starRingEnd ℂ) h
    rw [Complex.conj_conj] at h'
    rw [← h']
    apply Complex.ext
    · simp
    · simp
      ring
  · rintro ⟨⟨a, b⟩, h⟩
    have h' := congrArg Complex.im h
    simp [hLpos.ne'] at h'
    have h2 : 2 * b = -1 := by exact_mod_cast (show (2 * b : ℝ) = -1 by linarith)
    omega
  · have hT : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡 1)) ∞ T z := by
      have hang := (e.isLocalDiffeomorph z).comp (K := (𝓡 1).prod (𝓡 1)) (P := Circle × Circle)
        ((TQFT.isLocalDiffeomorph_circleExp _).prodMap (TQFT.isLocalDiffeomorph_circleExp _))
      obtain ⟨T', hT', -, hval⟩ := Skein.Torus.punctured.exists_isLocalDiffeomorphAt_lift
        (u := ⟨_, (hpunct z).1 hz⟩) hang rfl
      refine hT'.congr_of_eventuallyEq ?_
      filter_upwards [hval, hang.contMDiffAt.continuousAt.preimage_mem_nhds
        (Skein.Torus.punctured.isOpen.mem_nhds ((hpunct z).1 hz))] with y hy hy'
      refine Subtype.ext ?_
      have hy'' : Prod.map Circle.exp Circle.exp (e y) ∈ Skein.Torus.punctured := hy'
      simp only [T, dif_pos hy'']
      exact hy.symm
    exact hT.comp (K := 𝓡 2) (P := (StandardCollar.surface g).carrier)
      (isLocalDiffeomorphAt_of_injOn isOpen_univ hι.contMDiffOn hi.injOn
        (fun y _ ↦ (ho y).bijective) (mem_univ _))
  · have h := congrArg Subtype.val (hi he)
    rw [hTval z hz, hTval z' hz'] at h
    obtain ⟨a, ha⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h).symm
    obtain ⟨b, hb⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h).symm
    replace ha : k * z'.re + Real.pi = k * z.re + Real.pi + a * (2 * Real.pi) := ha
    replace hb : k * z'.im = k * z.im + b * (2 * Real.pi) := hb
    refine ⟨a, b, Complex.ext ?_ ?_, hper a b⟩ <;> simp <;> refine mul_left_cancel₀ hk ?_
    · linear_combination ha - (a : ℝ) * hkL
    · linear_combination hb - (b : ℝ) * hkL
  · rintro z ⟨-, hzV⟩ ⟨⟨a, b⟩, rfl⟩
    exact hzV ⟨a, b + 1, by simp, by simp; ring_nf; simp⟩
  · intro z hz hzV
    obtain ⟨a, b, hab⟩ := exists_sub_mem_periodCell hLpos z
    refine ⟨z - (a * L + b * L * Complex.I), ⟨hab, ?_⟩, ?_⟩
    · rintro ⟨a', b', h1, h2⟩
      refine hzV ⟨a + a', b + b', ?_, ?_⟩
      · simpa [sub_sub, add_mul] using h1
      · simp at h2 ⊢
        convert h2 using 2
        ring
    · have h := hper (-a) (-b) z
      refine Eq.trans ?_ h
      congr 2
      push_cast
      ring


/-- The arc through the inverse of a conjugate of a point of the torus. -/
theorem coe_conj_torus_inv (u : unitaryGroup (Fin n) ℂ) (ξ : Fin n → ℝ) :
    (((u * UnitaryGroup.torus (expTorus ξ) * u⁻¹)⁻¹ : unitaryGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) = unitaryArc (u : Matrix (Fin n) (Fin n) ℂ)
        (fun j ↦ -(2 * Real.pi * ξ j)) 1 := by
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← map_inv, ← mul_assoc, Submonoid.coe_mul,
    Submonoid.coe_mul, UnitaryGroup.coe_torus, UnitaryGroup.inv_val, star_eq_conjTranspose,
    unitaryArc]
  congr 3
  funext j
  rw [Pi.inv_apply, expTorus, ← Circle.exp_neg, Circle.coe_exp, one_mul]

/-- On the standard surface less the centres of disjoint discs, unitary conjugates of points of
the torus which with commutators multiply to one give a flat `SU(n)`-form equal to the diagonal
angular form near each centre. -/
theorem exists_flat_form_punctured_surface {g s n : ℕ}
    (c : Fin s → ℂ → (StandardCollar.surface g).carrier)
    (hc : ∀ i, IsPositiveDiscChart (StandardCollar.surface g) (c i))
    (hd : Pairwise fun i j ↦ Disjoint (range (c i)) (range (c j)))
    (ξ : Fin s → Fin n → ℝ) (hξ : ∀ i, ∑ j, ξ i j = 0)
    (hrel : ∃ (u : Fin s → unitaryGroup (Fin n) ℂ) (a b : Fin g → unitaryGroup (Fin n) ℂ),
      (List.ofFn fun i ↦ u i * UnitaryGroup.torus (expTorus (ξ i)) * (u i)⁻¹).prod *
        (List.ofFn fun k ↦ a k * b k * (a k)⁻¹ * (b k)⁻¹).prod = 1) :
    ∃ (A : MatrixOneForm (𝓡 2) (StandardCollar.surface g).carrier n) (ρ : ℝ), 0 < ρ ∧
      (∀ x v, (A x v)ᴴ = -A x v ∧ Matrix.trace (A x v) = 0) ∧
      (∀ x ∉ range (fun i ↦ c i 0), ∃ (U : Set (StandardCollar.surface g).carrier)
        (h : (StandardCollar.surface g).carrier → Matrix (Fin n) (Fin n) ℂ),
        IsLocalGauge A U h ∧ x ∈ U ∧ ∀ y ∈ U, h y ∈ specialUnitaryGroup (Fin n) ℂ) ∧
      ∀ i (z : ℂ), z ≠ 0 → ‖z‖ < ρ → ∀ w : ℂ,
        A (c i z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (c i) z w) =
          diagonal fun j ↦ (((w / z).im * ξ i j : ℝ) : ℂ) * Complex.I := by
  have : ConnectedSpace (StandardCollar.surface g).carrier :=
    inferInstanceAs (ConnectedSpace (HandlebodyProfile.Surface g))
  obtain ⟨u, a, b, hrel⟩ := hrel
  set L : ℝ := 5 * (s + 4) with hL
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hLpos : 0 < L := by linarith
  let η₀ : Fin s → Fin n → ℝ := fun l j ↦ -(2 * Real.pi * ξ l.rev j)
  have hη₀ : ∀ l, ∑ j, η₀ l j = 0 := fun l ↦ by
    simp [η₀, Finset.sum_neg_distrib, ← Finset.mul_sum, hξ]
  let V₀ : Fin s → Matrix (Fin n) (Fin n) ℂ := fun l ↦ (u l.rev : Matrix (Fin n) (Fin n) ℂ)
  set W := (List.ofFn fun l ↦ unitaryArc (V₀ l) (η₀ l) 1).prod with hW
  have hWm : W ∈ specialUnitaryGroup (Fin n) ℂ := by
    refine list_prod_mem fun x hx ↦ ?_
    rw [List.mem_ofFn] at hx
    obtain ⟨l, rfl⟩ := hx
    exact unitaryArc_mem (u l.rev).2 (hη₀ l) 1
  obtain ⟨V, η, Q, hV, hη, hQ, hVQ, hgenus⟩ :
      ∃ (V : Matrix (Fin n) (Fin n) ℂ) (η : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℂ),
        V ∈ unitaryGroup (Fin n) ℂ ∧ ∑ j, η j = 0 ∧ Q ∈ specialUnitaryGroup (Fin n) ℂ ∧
          W * unitaryArc V η 1 = Q * unitaryArc V η 1 * Qᴴ ∧ (g = 0 → η = 0) := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · subst hg
      rw [List.ofFn_zero, List.prod_nil, mul_one] at hrel
      have hW1 : W = 1 := by
        have hrev : (List.ofFn fun l : Fin s ↦
            (u l.rev * UnitaryGroup.torus (expTorus (ξ l.rev)) * (u l.rev)⁻¹)⁻¹).prod = 1 := by
          rw [← inv_eq_one.2 hrel, List.prod_inv_reverse, List.map_ofFn]
          congr 1
          refine List.ext_getElem (by simp) fun k h1 h2 ↦ ?_
          simp only [List.getElem_reverse, List.getElem_ofFn, Function.comp_apply]
          exact congrArg (fun i ↦ (u i * UnitaryGroup.torus (expTorus (ξ i)) * (u i)⁻¹)⁻¹)
            (Fin.ext (by simp [Fin.val_rev]; omega))
        have h := congrArg (unitaryGroup (Fin n) ℂ).subtype hrev
        rw [map_list_prod, map_one, List.map_ofFn] at h
        rw [hW, ← h]
        congr 2
        funext l
        exact (coe_conj_torus_inv _ _).symm
      refine ⟨1, 0, 1, one_mem _, by simp, one_mem _, ?_, fun _ ↦ rfl⟩
      rw [hW1, conjTranspose_one, mul_one]
    · obtain ⟨V, η, Q, h⟩ := exists_mul_unitaryArc_eq_conj hWm
      exact ⟨V, η, Q, h.1, h.2.1, h.2.2.1, h.2.2.2, fun h0 ↦ absurd h0 hg.ne'⟩
  obtain ⟨F, hFper, hFflat, hFstd, hFcorner, hFedge⟩ := exists_periodicForm hL
    (Fin.snoc V₀ V) (Fin.snoc η₀ η)
    (Fin.lastCases (by simpa using hV) fun l ↦ by simp [V₀, (u l.rev).2])
    (Fin.lastCases (by simpa using hη) fun l ↦ by simpa using hη₀ l) hQ (by
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
      simpa [hW] using hVQ)
  suffices key : ∃ (ψ : ℂ → (StandardCollar.surface g).carrier) (O V' : Set ℂ), IsOpen O ∧
      IsPreconnected O ∧ IsOpen V' ∧
      (∀ z ∈ O, starRingEnd ℂ z ∈ O) ∧ (∀ r : ℝ, (r : ℂ) ∈ O) ∧
      (∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ z) ∧
      (∀ z ∈ O, ∀ z' ∈ O, ψ z = ψ z' → ∃ a b : ℤ,
        z' = z + (a * L + b * L * Complex.I) ∧
          ∀ w, ψ (w + (a * L + b * L * Complex.I)) = ψ w) ∧
      (∀ (r : ℝ) (a b : ℤ), (r + (a * L + b * L * Complex.I) : ℂ) ∈ O →
        ψ (r + (a * L + b * L * Complex.I)) = ψ r) ∧
      (∀ z ∈ V', starRingEnd ℂ z ∈ V') ∧ (∀ z ∈ V', F z = 0) ∧ periodCell L ∩ V'ᶜ ⊆ O ∧
      ∀ z ∈ O, z ∉ V' → ∃ z' ∈ periodCell L ∩ V'ᶜ, ψ z' = ψ z by
    obtain ⟨ψ, O, V', hO, hOc, hV', hOconj, hOr, hψ, hfib, hψper, hVconj, hFV, hKO, hKV⟩ := key
    obtain ⟨A, ρ, hρ, hskew, hflat, hstd⟩ := exists_flatForm_of_parametrisation hc hd hL hFper
      hFflat hFstd hO hOc hOconj (fun l ↦ hOr _) hψ hfib hψper hVconj hFV
      ((isCompact_periodCell L).inter_right hV'.isClosed_compl) hKO
      (fun z hz ↦ ⟨conj_mem_periodCell hz.1, fun h ↦ hz.2 (by simpa using hVconj _ h)⟩) hKV
    refine ⟨A, ρ, hρ, hskew, fun x hx ↦ hflat x hx, fun i z _ hz w ↦ (hstd i z hz w).trans ?_⟩
    congr 1
    funext j
    simp only [Fin.snoc_castSucc, η₀, Fin.rev_rev]
    congr 2
    field_simp
  rcases Nat.eq_zero_or_pos g with hg | hg
  · obtain ⟨ψ, O, hO, hOc, h1, h2, h3, h4, h5, h6, h7⟩ :=
      exists_annulusParametrisation (StandardCollar.surface g) hLpos
    refine ⟨ψ, O, _, hO, hOc, isOpen_edgeCollar L, h1, h2, h3, h4, h5,
      fun z ↦ conj_mem_edgeCollar, ?_, h6, h7⟩
    rintro z ⟨b, hb⟩
    rw [← hFper 0 (-b) z]
    refine hFedge (by simpa using hgenus hg) _ ?_
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hb
  · obtain ⟨ψ, O, hO, hOc, h1, h2, h3, h4, h5, h6, h7⟩ := exists_torusParametrisation hg hLpos
    refine ⟨ψ, O, _, hO, hOc, isOpen_cornerSquares L, h1, h2, h3, h4, h5,
      fun z ↦ conj_mem_cornerSquares, ?_, h6, h7⟩
    rintro z ⟨a, b, h1, h2⟩
    rw [← hFper (-a) (-b) z]
    refine hFcorner _ ?_ ?_
    · simpa [sub_eq_add_neg] using h1
    · simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h2

end Canon

end
