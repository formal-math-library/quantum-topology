import Canon.Bridge.Proofs.Skein.Thicken
import Canon.Lemmas.Skein.CableInvariance
import Canon.Lemmas.Skein.IsotopyExtension.TwistedThin
import Canon.Other.Proofs.Knot.Surface.BandLink
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Annuli and Möbius bands given by their cores and widths

`Skein.IsTwistedBandFamily` parametrises embedded annuli and Möbius bands; `Canon.IsBandFamily`
records only their core curves together with a vector across the band at every point of the core.
Every family of bands gives such vectors, and in the interior of a manifold every family of vectors
comes from a family of bands.

## Main definitions and results

* `Published3.Links.TwistedBands.widthVector`: the vectors across a family of bands.
* `Published3.Links.TwistedBands.isBandFamily_iff`: the families of vectors in the interior are
  exactly those of families of annuli and Möbius bands.
* `Published3.Links.TwistedBands.bandLink`, `Published3.Links.TwistedBands.exists_bandLink_eq_iff`:
  the same for the band links that consist of such vectors.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Published3.Links.TwistedBands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

variable (I) in
/-- The vector across the band `b i` at the point of its core with the parameter `t`, the core being
run through once while `t` grows by one. -/
def widthVector (b : Fin n → ℝ × ℝ → M) (i : Fin n) (t : ℝ) : TangentBundle I M :=
  tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(2 * Real.pi * t, 0), ((0 : ℝ), (1 : ℝ))⟩

/-- If going around a band multiplies the second variable by `e`, it multiplies the vector across
the core by `e`. -/
lemma mfderiv_add_apply {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) {c e : ℝ}
    (h : ∀ s a, f (s + c, a) = f (s, e * a)) (s : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s + c, 0) ((0 : ℝ), (1 : ℝ)) : E) =
      e • (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, 0) ((0 : ℝ), (1 : ℝ)) : E) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => ((p.1 + c, p.2) : ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) :=
    (hasFDerivAt_fst.add_const c).prodMk hasFDerivAt_snd
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => ((p.1, e * p.2) : ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul e)
  have h3 := ((hf.mdifferentiableAt (x := (s + c, 0)) (by simp)).hasMFDerivAt.comp
    (f := fun p : ℝ × ℝ => ((p.1 + c, p.2) : ℝ × ℝ)) (s, (0 : ℝ)) h1.hasMFDerivAt).mfderiv
  have h4 := ((hf.mdifferentiableAt (x := (s, e * 0)) (by simp)).hasMFDerivAt.comp
    (f := fun p : ℝ × ℝ => ((p.1, e * p.2) : ℝ × ℝ)) (s, (0 : ℝ)) h2.hasMFDerivAt).mfderiv
  have h5 : f ∘ (fun p : ℝ × ℝ => ((p.1 + c, p.2) : ℝ × ℝ)) =
      f ∘ fun p : ℝ × ℝ => ((p.1, e * p.2) : ℝ × ℝ) := funext fun p => h p.1 p.2
  rw [h5, h4] at h3
  have h6 : (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, e * 0) ((0 : ℝ), e * 1) : E) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s + c, 0) ((0 : ℝ), (1 : ℝ)) : E) :=
    DFunLike.congr_fun h3 ((0 : ℝ), (1 : ℝ))
  have h7 : ∀ z : ℝ × ℝ, z = (s, 0) → (mfderiv 𝓘(ℝ, ℝ × ℝ) I f z ((0 : ℝ), e * 1) : E) =
      e • (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, 0) ((0 : ℝ), (1 : ℝ)) : E) := by
    rintro _ rfl
    refine Eq.trans ?_ (map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, 0)) e ((0 : ℝ), (1 : ℝ)))
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, 0)) (Prod.ext (mul_zero e).symm rfl)
  exact h6.symm.trans (h7 _ (by rw [mul_zero]))

/-- The velocity of the core of a band, run through once in unit time. -/
lemma curveVelocity_core {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) (t : ℝ) :
    (Canon.curveVelocity I (fun u => f (2 * Real.pi * u, 0)) t : E) =
      (2 * Real.pi) • (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (2 * Real.pi * t, 0) ((1 : ℝ), (0 : ℝ)) : E) := by
  have h1 : HasDerivAt (fun u : ℝ => ((2 * Real.pi * u, 0) : ℝ × ℝ)) (2 * Real.pi, 0) t := by
    have h0 : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    exact HasDerivAt.prodMk h0 (hasDerivAt_const t (0 : ℝ))
  have h2 := ((hf.mdifferentiableAt (x := (2 * Real.pi * t, 0)) (by simp)).hasMFDerivAt.comp
    (f := fun u : ℝ => ((2 * Real.pi * u, 0) : ℝ × ℝ)) t h1.hasFDerivAt.hasMFDerivAt).mfderiv
  refine (DFunLike.congr_fun h2 (1 : ℝ)).trans ?_
  refine Eq.trans ?_ (map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (2 * Real.pi * t, 0)) (2 * Real.pi)
    ((1 : ℝ), (0 : ℝ)))
  refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (2 * Real.pi * t, 0)) (Prod.ext ?_ ?_)
  · show (1 : ℝ) * (2 * Real.pi) = 2 * Real.pi * 1
    ring
  · show (1 : ℝ) * 0 = 2 * Real.pi * 0
    ring

/-- A change of the width with derivative one at the core keeps the vector across the core. -/
lemma mfderiv_comp_width {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) {φ : ℝ → ℝ}
    (hφ : HasDerivAt φ 1 0) (h0 : φ 0 = 0) (s : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => f (p.1, φ p.2)) (s, 0) ((0 : ℝ), (1 : ℝ)) : E) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, 0) ((0 : ℝ), (1 : ℝ)) : E) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => ((p.1, φ p.2) : ℝ × ℝ)) ((ContinuousLinearMap.fst ℝ ℝ
      ℝ).prod ((1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) :=
    hasFDerivAt_fst.prodMk (hφ.comp_hasFDerivAt (s, (0 : ℝ)) hasFDerivAt_snd)
  have key : ∀ z : ℝ × ℝ, z = (s, φ 0) → HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I f z
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I f z) := fun z _ =>
    (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := ((key _ rfl).comp (f := fun p : ℝ × ℝ => ((p.1, φ p.2) : ℝ × ℝ)) (s, (0 : ℝ))
    h1.hasMFDerivAt).mfderiv
  refine (DFunLike.congr_fun h2 ((0 : ℝ), (1 : ℝ))).trans ?_
  show (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, φ 0) ((0 : ℝ), (1 : ℝ) * 1) : E) = _
  rw [h0, mul_one]

variable [IsManifold I ∞ M]

/-- The vectors across a germ of annuli and Möbius bands form a band family. -/
theorem isBandFamily_of_germ {b : Fin n → ℝ × ℝ → M} (hb : Skein.IsTwistedBandGerm I b) :
    Canon.IsBandFamily (widthVector I b) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j s t h => ?_, fun i t => ?_⟩
  · have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun t : ℝ =>
        (⟨(2 * Real.pi * t, 0), ((0 : ℝ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) := by
      have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun p : ℝ × ℝ =>
          (⟨p, ((0 : ℝ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
        contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
      exact h2.comp (f := fun t : ℝ => ((2 * Real.pi * t, 0) : ℝ × ℝ))
        (ContDiff.contMDiff (by fun_prop))
    exact ((hb.1 i).contMDiff_tangentMap (by simp)).comp h1
  · have key : ∀ (e : ℝ), (∀ s u, b i (s + 2 * Real.pi, u) = b i (s, e * u)) → ∀ t,
        widthVector I b i (t + 1) = ⟨(widthVector I b i t).proj, e • (widthVector I b i t).2⟩ := by
      intro e he t
      have h1 : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
      have h2 := mfderiv_add_apply (I := I) (hb.1 i) he (2 * Real.pi * t)
      refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
      · show b i (2 * Real.pi * (t + 1), 0) = b i (2 * Real.pi * t, 0)
        rw [h1, he, mul_zero]
      · show (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (2 * Real.pi * (t + 1), 0) ((0 : ℝ), (1 : ℝ)) : E) =
          e • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (2 * Real.pi * t, 0) ((0 : ℝ), (1 : ℝ)) : E)
        rw [h1, h2]
    refine (hb.2.1 i).imp (fun h t => ?_) fun h t => ?_
    · rw [key 1 (fun s u => by rw [h, one_mul]), one_smul]
    · rw [key (-1) (fun s u => by rw [h, neg_one_mul]), neg_one_smul]
      rfl
  · obtain ⟨hij, m, hm⟩ := hb.eq_of_core_eq (i := i) (j := j) h
    refine ⟨hij, -m, ?_⟩
    have h1 : 2 * Real.pi * s = 2 * Real.pi * (t + m) := by rw [hm]; ring
    have := mul_left_cancel₀ (by positivity) h1
    push_cast
    linarith
  · have h1 := (Skein.OtherBridge.injective_mfderiv_iff_linearIndependent b i (2 * Real.pi * t)).1
      (hb.2.2.1 i _)
    show LinearIndependent ℝ (M := E) ![
      (Canon.curveVelocity I (fun u => b i (2 * Real.pi * u, 0)) t : E),
      Skein.OtherBridge.coreWidth (I := I) b i (2 * Real.pi * t)]
    rw [curveVelocity_core (hb.1 i)]
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    have h2 := LinearIndependent.pair_iff.1 h1 (x * (2 * Real.pi)) y (by rw [mul_smul]; exact hxy)
    exact ⟨(mul_eq_zero.1 h2.1).resolve_right (by positivity), h2.2⟩

/-- Going once around a member of a band family multiplies its vector by a sign. -/
lemma exists_sign {band : Fin n → ℝ → TangentBundle I M} (hband : Canon.IsBandFamily band)
    (i : Fin n) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ t,
      band i (t + 1) = ⟨(band i t).proj, (e • ((band i t).2 : E) : E)⟩ := by
  rcases hband.periodic i with h | h
  · exact ⟨1, Or.inl rfl, fun t => by rw [h, one_smul]⟩
  · exact ⟨-1, Or.inr rfl, fun t => by rw [h, neg_one_smul]; rfl⟩

variable [T2Space M] [FiniteDimensional ℝ E]

/-- Every band family in the interior of a manifold is the family of vectors across a germ of annuli
and Möbius bands. -/
theorem exists_germ {band : Fin n → ℝ → TangentBundle I M} (hband : Canon.IsBandFamily band)
    (hint : ∀ i t, I.IsInteriorPoint (band i t).proj) :
    ∃ b, Skein.IsTwistedBandGerm I b ∧ widthVector I b = band := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun x => x.1.elim0, fun i => i.elim0⟩, funext fun i => i.elim0⟩
  have : Nonempty M := ⟨(band ⟨0, hn⟩ 0).proj⟩
  choose e he hper using exists_sign hband
  have hproj : ∀ i, ContMDiff 𝓘(ℝ) I ∞ fun t => (band i t).proj := fun i =>
    (Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp (hband.smooth i)
  set K : Set M := ⋃ i, (fun t => (band i t).proj) '' Icc (0 : ℝ) 1 with hKdef
  have hK : IsCompact K := isCompact_iUnion fun i => isCompact_Icc.image (hproj i).continuous
  have hKint : ∀ y ∈ K, I.IsInteriorPoint y := by
    intro y hy
    obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hy
    exact hint i t
  have hmemK : ∀ i t, (band i t).proj ∈ K := by
    intro i t
    refine mem_iUnion.2 ⟨i, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    have hp : Periodic (fun t => (band i t).proj) 1 := fun t => by
      show (band i (t + 1)).proj = _
      rw [hper]
    have h := hp.sub_int_mul_eq (x := t) ⌊t⌋
    simpa only [mul_one, Int.self_sub_floor] using h
  obtain ⟨N, j, π, W, U, hj, hU, hKU, hW, hjW, -, -, hπ, hπj⟩ :=
    Skein.OtherBridge.exists_embedding_retraction hK hKint
  let g : Fin n → ℝ → Fin N → E × ℝ := fun i t =>
    (tangentMap I 𝓘(ℝ, Fin N → E × ℝ) j (band i t)).2
  let c : Fin n → ℝ → Fin N → E × ℝ := fun i t => j (band i t).proj
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    ((contMDiff_snd_tangentBundle_modelSpace (Fin N → E × ℝ) 𝓘(ℝ, Fin N → E × ℝ)).comp
      ((hj.contMDiff_tangentMap (by simp)).comp (hband.smooth i))).contDiff
  have hc : ∀ i, ContDiff ℝ ∞ (c i) := fun i => (hj.comp (hproj i)).contDiff
  have hc1 : ∀ i t, c i (t + 1) = c i t := fun i t => by
    show j (band i (t + 1)).proj = _
    rw [hper]
  have hg1 : ∀ i t, g i (t + 1) = e i • g i t := fun i t => by
    refine (congrArg (fun p : TangentBundle I M =>
      ((tangentMap I 𝓘(ℝ, Fin N → E × ℝ) j p).2 : Fin N → E × ℝ)) (hper i t)).trans ?_
    exact map_smul (mfderiv I 𝓘(ℝ, Fin N → E × ℝ) j (band i t).proj) (e i) (band i t).2
  -- two turns around each band have period one
  let G : Fin n → ℝ × ℝ × ℝ → Fin N → E × ℝ := fun i p => c i (2 * p.2.1) + p.2.2 • g i (2 * p.2.1)
  have hGhalf : ∀ i v s a, G i (v, s + 1 / 2, a) = G i (v, s, e i * a) := by
    intro i v s a
    show c i (2 * (s + 1 / 2)) + a • g i (2 * (s + 1 / 2)) = c i (2 * s) + (e i * a) • g i (2 * s)
    rw [show 2 * (s + 1 / 2) = 2 * s + 1 by ring, hc1, hg1, smul_smul, mul_comm a]
  have hee : ∀ i a, e i * (e i * a) = a := fun i a => by rcases he i with h | h <;> simp [h]
  have hGper : ∀ i, ∀ v ∈ Icc (0 : ℝ) 1, ∀ s a, G i (v, s + 1, a) = G i (v, s, a) := by
    intro i v _ s a
    rw [show s + 1 = s + 1 / 2 + 1 / 2 by ring, hGhalf, hGhalf, hee]
  have hGsm : ∀ i, ContDiff ℝ ∞ (G i) := by
    intro i
    have := hc i
    have := hg i
    fun_prop
  obtain ⟨δ, hδ, B, hB, -, hBsm, hBsm1, -, hBcore, hBd⟩ :=
    Skein.OtherBridge.exists_retracted_family hj hU hW hπ hjW hπj G hGsm hGper
      (fun _ i s => (band i (2 * s)).proj) (fun i v _ s => ⟨hKU (hmemK i _), by simp [G, c]⟩)
  -- the differentials along the cores
  let vel : Fin n → ℝ → E := fun i t => Canon.curveVelocity I (fun u => (band i u).proj) t
  let wid : Fin n → ℝ → E := fun i t => (band i t).2
  have hD : ∀ i s x y, (mfderiv 𝓘(ℝ, ℝ × ℝ) I (B 0 i) (s, 0) ((x : ℝ), (y : ℝ)) : E) =
      (x * 2) • vel i (2 * s) + y • wid i (2 * s) := by
    intro i s x y
    let J : E →L[ℝ] (Fin N → E × ℝ) := mfderiv I 𝓘(ℝ, Fin N → E × ℝ) j (band i (2 * s)).proj
    let A : ℝ × ℝ →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((2 : ℝ) • vel i (2 * s)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (wid i (2 * s))
    have hjγ : HasDerivAt (c i) (J (vel i (2 * s))) (2 * s) := by
      let Dγ : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ) I (fun u => (band i u).proj) (2 * s)
      have hm : HasFDerivAt (j ∘ fun u => (band i u).proj) (J.comp Dγ) (2 * s) :=
        ((hj.mdifferentiableAt (x := (band i (2 * s)).proj) (by simp)).hasMFDerivAt.comp (2 * s)
          ((hproj i).mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
      exact hm.hasDerivAt
    have h2s : HasFDerivAt (fun q : ℝ × ℝ => 2 * q.1) ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)
        (s, 0) := hasFDerivAt_fst.const_mul 2
    have hgd : DifferentiableAt ℝ (fun q : ℝ × ℝ => g i (2 * q.1)) (s, 0) := by
      have := hg i
      exact (ContDiff.differentiable (n := ∞) (by fun_prop) (by simp)).differentiableAt
    have hfd : HasFDerivAt (fun q : ℝ × ℝ => G i (Real.smoothTransition 0, q)) (J.comp A)
        (s, 0) := by
      refine ((hjγ.hasFDerivAt.comp ((s, 0) : ℝ × ℝ) h2s).add ((hasFDerivAt_snd (𝕜 := ℝ)
        (p := (s, (0 : ℝ)))).smul hgd.hasFDerivAt)).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨x, y⟩
      show ((2 : ℝ) * x) • J (vel i (2 * s)) +
        ((0 : ℝ) • fderiv ℝ (fun q : ℝ × ℝ => g i (2 * q.1)) (s, 0) (x, y) +
          y • J (wid i (2 * s))) = J (x • (2 : ℝ) • vel i (2 * s) + y • wid i (2 * s))
      rw [map_add, map_smul, map_smul, map_smul, zero_smul, zero_add, smul_smul, mul_comm]
    refine (hBd 0 i s A (J.comp A) (fun _ => rfl) hfd (x, y)).trans ?_
    show x • (2 : ℝ) • vel i (2 * s) + y • wid i (2 * s) = _
    rw [smul_smul]
  let b : Fin n → ℝ × ℝ → M := fun i p => B 0 i (p.1 / (4 * Real.pi), p.2)
  have hhalf : ∀ s : ℝ, 2 * (s / (4 * Real.pi)) = s / (2 * Real.pi) := fun s => by
    field_simp
    ring
  have hbsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i) := fun i =>
    (hBsm1 0 i).comp (f := fun p : ℝ × ℝ => (p.1 / (4 * Real.pi), p.2))
      (ContDiff.contMDiff (by fun_prop))
  have hsq : ∀ i a, Skein.OtherBridge.squash δ (e i * a) = e i * Skein.OtherBridge.squash δ a := by
    intro i a
    rcases he i with h | h <;> simp [h, Skein.OtherBridge.squash, neg_div]
  have hbper : ∀ i s a, b i (s + 2 * Real.pi, a) = b i (s, e i * a) := by
    intro i s a
    show B 0 i ((s + 2 * Real.pi) / (4 * Real.pi), a) = B 0 i (s / (4 * Real.pi), e i * a)
    have h1 : (s + 2 * Real.pi) / (4 * Real.pi) = s / (4 * Real.pi) + 1 / 2 := by
      field_simp
      ring
    rw [hB, hB, h1, hGhalf, hsq]
  have hcore : ∀ i s, b i (s, 0) = (band i (s / (2 * Real.pi))).proj := fun i s => by
    rw [← hhalf]
    exact hBcore 0 i _
  have hbD : ∀ i s x y, (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) ((x : ℝ), (y : ℝ)) : E) =
      (x / (2 * Real.pi)) • vel i (s / (2 * Real.pi)) + y • wid i (s / (2 * Real.pi)) := by
    intro i s x y
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => ((p.1 / (4 * Real.pi), p.2) : ℝ × ℝ))
        (((4 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
        (s, 0) := by
      refine HasFDerivAt.prodMk ?_ hasFDerivAt_snd
      simpa only [div_eq_inv_mul] using (hasFDerivAt_fst (𝕜 := ℝ) (p := (s, (0 : ℝ)))).const_mul
        (4 * Real.pi)⁻¹
    have h2 := (((hBsm1 0 i).mdifferentiableAt (x := (s / (4 * Real.pi), 0))
      (by simp)).hasMFDerivAt.comp (f := fun p : ℝ × ℝ => ((p.1 / (4 * Real.pi), p.2) : ℝ × ℝ))
        (s, (0 : ℝ)) h1.hasMFDerivAt).mfderiv
    refine (DFunLike.congr_fun h2 (x, y)).trans ((hD i _ ((4 * Real.pi)⁻¹ * x) y).trans ?_)
    rw [hhalf, show (4 * Real.pi)⁻¹ * x * 2 = x / (2 * Real.pi) by field_simp; ring]
  refine ⟨b, ⟨hbsm, fun i => ?_, fun i s => ?_, ?_, fun i s => ?_⟩, ?_⟩
  · rcases he i with h | h
    · exact Or.inl fun s a => by rw [hbper, h, one_mul]
    · exact Or.inr fun s a => by rw [hbper, h, neg_one_mul]
  · refine (Skein.OtherBridge.injective_mfderiv_iff_linearIndependent b i s).2 ?_
    have h1 : LinearIndependent ℝ ![vel i (s / (2 * Real.pi)), wid i (s / (2 * Real.pi))] :=
      hband.independent i _
    have h2 : Skein.OtherBridge.coreVel (I := I) b i s =
        (1 / (2 * Real.pi)) • vel i (s / (2 * Real.pi)) := by
      refine (hbD i s 1 0).trans ?_
      rw [zero_smul, add_zero]
    have h3 : Skein.OtherBridge.coreWidth (I := I) b i s = wid i (s / (2 * Real.pi)) := by
      refine (hbD i s 0 1).trans ?_
      rw [zero_div, zero_smul, zero_add, one_smul]
    rw [h2, h3]
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    have h4 := LinearIndependent.pair_iff.1 h1 (x * (1 / (2 * Real.pi))) y
      (by rw [mul_smul]; exact hxy)
    exact ⟨(mul_eq_zero.1 h4.1).resolve_right (by positivity), h4.2⟩
  · rintro ⟨i, s⟩ hs ⟨k, s'⟩ hs' h
    have h1 : b i (s, 0) = b k (s', 0) := h
    rw [hcore, hcore] at h1
    obtain ⟨rfl, m, hm⟩ := hband.injective _ _ _ _ h1
    have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
    have h2 : s / (2 * Real.pi) ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg hs.1 hpi.le, (div_lt_one hpi).2 hs.2⟩
    have h3 : s' / (2 * Real.pi) ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg hs'.1 hpi.le, (div_lt_one hpi).2 hs'.2⟩
    have hm0 : |m| < 1 := by
      have : |(m : ℝ)| < 1 := abs_lt.2 ⟨by linarith [h2.2, h3.1], by linarith [h2.1, h3.2]⟩
      exact_mod_cast this
    rw [Int.abs_lt_one_iff.1 hm0, Int.cast_zero, add_zero] at hm
    exact Prod.ext rfl ((div_left_inj' hpi.ne').1 hm).symm
  · rw [hcore]
    exact hint i _
  · funext i t
    have ht : 2 * Real.pi * t / (2 * Real.pi) = t := by field_simp
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · show b i (2 * Real.pi * t, 0) = _
      rw [hcore, ht]
    · refine (hbD i (2 * Real.pi * t) 0 1).trans ?_
      rw [zero_div, zero_smul, zero_add, one_smul, ht]

omit [FiniteDimensional ℝ E] in
/-- A family of annuli and Möbius bands stays one when the width is reparametrised by an odd
diffeomorphism onto an interval inside `[-1, 1]`. -/
theorem comp_width {b : Fin n → ℝ × ℝ → M} (hb : Skein.IsTwistedBandFamily I b) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hodd : ∀ a, ψ (-a) = -ψ a) (habs : ∀ a, |ψ a| ≤ 1)
    (hd : ∀ a, deriv ψ a ≠ 0) (hinj : Injective ψ) :
    Skein.IsTwistedBandFamily I fun i p => b i (p.1, ψ p.2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  have hmem : ∀ a, ψ a ∈ Icc (-1 : ℝ) 1 := fun a => abs_le.1 (habs a)
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, ψ p.2) := by fun_prop
  refine ⟨fun i => (h1 i).comp hsm.contMDiff, fun i => (h2 i).imp (fun h s u => h s _)
    fun h s u => ?_, fun i s u _ => ?_, ?_, fun i s u _ => h5 i s _ (hmem u)⟩
  · show b i (s + 2 * Real.pi, ψ u) = b i (s, ψ (-u))
    rw [hodd, h]
  · refine Skein.injective_mfderiv_comp_of_injective (h1 i) (s, u)
      (hsm.differentiable (by simp) _) (h3 i s _ (hmem u)) ?_
    have h6 : HasFDerivAt (fun p : ℝ × ℝ => (p.1, ψ p.2)) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv ψ u • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, u) :=
      hasFDerivAt_fst.prodMk (((hψ.differentiable (by simp) u).hasDerivAt.comp_hasFDerivAt
        (s, u) hasFDerivAt_snd))
    rw [h6.fderiv]
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have h7 : ((x, deriv ψ u * y) : ℝ × ℝ) = (x', deriv ψ u * y') := h
    have hx : x = x' := congrArg Prod.fst h7
    have hy : deriv ψ u * y = deriv ψ u * y' := congrArg Prod.snd h7
    exact Prod.ext hx (mul_left_cancel₀ (hd u) hy)
  · rintro ⟨i, s, u⟩ ⟨hs, -⟩ ⟨j, s', u'⟩ ⟨hs', -⟩ h
    have := @h4 (i, s, ψ u) ⟨hs, hmem u⟩ (j, s', ψ u') ⟨hs', hmem u'⟩ h
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.1, this.2.1, hinj this.2.2⟩

/-- **Annuli and Möbius bands by their cores and widths.**  The band families in the interior of a
manifold are exactly the families of vectors across annuli and Möbius bands. -/
theorem isBandFamily_iff {band : Fin n → ℝ → TangentBundle I M} :
    (Canon.IsBandFamily band ∧ ∀ i t, I.IsInteriorPoint (band i t).proj) ↔
      ∃ b, Skein.IsTwistedBandFamily I b ∧ widthVector I b = band := by
  constructor
  · rintro ⟨hband, hint⟩
    obtain ⟨b, hb, rfl⟩ := exists_germ hband hint
    obtain ⟨ε, hε, hthin⟩ := Skein.exists_pos_forall_isTwistedBandFamily_thinBand
      (G := fun _ => b) (fun i => (hb.1 i).comp contDiff_snd.contMDiff) fun _ _ => hb
    have hpi := Real.pi_pos
    let ψ : ℝ → ℝ := fun a => 2 / Real.pi * Real.arctan (Real.pi / (2 * ε) * a)
    have hψd : ∀ a, HasDerivAt ψ
        (2 / Real.pi * (1 / (1 + (Real.pi / (2 * ε) * a) ^ 2) * (Real.pi / (2 * ε)))) a := fun a =>
      (((hasDerivAt_id a).const_mul (Real.pi / (2 * ε))).congr_deriv (mul_one _)).arctan.const_mul _
    have hfam := comp_width (hthin ε ⟨hε, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩) (ψ := ψ)
      (contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id)))
      (fun a => by simp [ψ]) (fun a => ?_) (fun a => ?_) ?_
    · refine ⟨_, hfam, funext fun i => funext fun t => ?_⟩
      have h0 : ψ 0 = 0 := by simp [ψ]
      have h1 : HasDerivAt (fun a => ε * ψ a) 1 0 := by
        refine ((hψd 0).const_mul ε).congr_deriv ?_
        rw [mul_zero]
        field_simp
        norm_num
      refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
      · show b i (2 * Real.pi * t, ε * ψ 0) = b i (2 * Real.pi * t, 0)
        rw [h0, mul_zero]
      · exact mfderiv_comp_width (hb.1 i) h1 (by rw [h0, mul_zero]) _
    · have h1 := Real.arctan_lt_pi_div_two (Real.pi / (2 * ε) * a)
      have h2 := Real.neg_pi_div_two_lt_arctan (Real.pi / (2 * ε) * a)
      rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_one hpi]
      have : |Real.arctan (Real.pi / (2 * ε) * a)| ≤ Real.pi / 2 := abs_le.2 ⟨by linarith, h1.le⟩
      linarith
    · rw [(hψd a).deriv]
      positivity
    · intro a a' h
      have h1 := Real.arctan_injective (mul_left_cancel₀ (by positivity) h)
      exact mul_left_cancel₀ (by positivity) h1
  · rintro ⟨b, hb, rfl⟩
    exact ⟨isBandFamily_of_germ hb.isTwistedBandGerm, fun i t =>
      hb.2.2.2.2 i _ 0 (by norm_num)⟩

omit [FiniteDimensional ℝ E] in
/-- The band link of a family of annuli and Möbius bands: its cores, with the vectors across the
bands. -/
def bandLink {b : Fin n → ℝ × ℝ → M} (hb : Skein.IsTwistedBandFamily I b) : Canon.BandLink I M :=
  ⟨n, widthVector I b, isBandFamily_of_germ hb.isTwistedBandGerm⟩

/-- The band links in the interior of a manifold are exactly those of the families of annuli and
Möbius bands. -/
theorem exists_bandLink_eq_iff (L : Canon.BandLink I M) :
    (∀ i t, I.IsInteriorPoint (L.curve i t)) ↔
      ∃ (b : Fin L.numComponents → ℝ × ℝ → M) (hb : Skein.IsTwistedBandFamily I b),
        bandLink hb = L := by
  constructor
  · intro hint
    obtain ⟨b, hb, h⟩ := isBandFamily_iff.1 ⟨L.isBandFamily, hint⟩
    have key : ∀ (band : Fin L.numComponents → ℝ → TangentBundle I M)
        (hband : Canon.IsBandFamily band), band = L.band →
          (⟨L.numComponents, band, hband⟩ : Canon.BandLink I M) = L := by
      rintro _ _ rfl
      rfl
    exact ⟨b, hb, key _ _ h⟩
  · rintro ⟨b, hb, h⟩ i t
    have key : ∀ L' : Canon.BandLink I M, bandLink hb = L' → ∀ i t, I.IsInteriorPoint
        (L'.curve i t) := by
      rintro _ rfl i t
      exact hb.2.2.2.2 i _ 0 (by norm_num)
    exact key L h i t

end Published3.Links.TwistedBands
