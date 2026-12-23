import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.BandFamilies
import Canon.Other.Proofs.Lemmas.Manifold.Inward.Push
import Canon.Other.Proofs.Lemmas.Manifold.TangentMapFamily
import Canon.Other.Proofs.Skein.IntervalBundle

/-!
# Families of band links in the interior

A family of band links whose ends lie in the interior may be pushed off the boundary at all times
without moving its ends. In an interval bundle the interior points are those over interior points
of the base.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- An injective immersion of a manifold into itself carries a family of bands to one. -/
lemma IsBandFamily.map {n : ℕ} {band : Fin n → ℝ → TangentBundle I M} (hb : IsBandFamily band)
    {f : M → M} (hf : ContMDiff I I ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I I f x)) :
    IsBandFamily fun i t => tangentMap I I f (band i t) := by
  refine ⟨fun i => (hf.contMDiff_tangentMap (by simp)).comp (hb.smooth i), fun i => ?_,
    fun i j a b h => hb.injective i j a b (hinj h), fun i t => ?_⟩
  · refine (hb.periodic i).imp (fun hp t => congrArg (tangentMap I I f) (hp t))
      fun hp t => ?_
    rw [hp t]
    exact congrArg (Bundle.TotalSpace.mk _) ((mfderiv I I f (band i t).proj).map_neg _)
  · set γ : ℝ → M := fun u => (band i u).proj with hγ
    have hv : curveVelocity I (f ∘ γ) t = mfderiv I I f (γ t) (curveVelocity I γ t) := by
      rw [curveVelocity, mfderiv_comp t (hf.mdifferentiableAt (by simp))
        ((hb.contMDiff_proj i).mdifferentiableAt (by simp))]
      rfl
    have hli := (hb.independent i t).map' (mfderiv I I f (γ t)).toLinearMap
      (LinearMap.ker_eq_bot.2 (himm _))
    show LinearIndependent ℝ (M := TangentSpace I (f (γ t)))
      ![curveVelocity I (f ∘ γ) t, mfderiv I I f (γ t) (band i t).2]
    rw [hv]
    have e : (![mfderiv I I f (γ t) (curveVelocity I γ t), mfderiv I I f (γ t) (band i t).2] :
        Fin 2 → TangentSpace I (f (γ t))) =
        (mfderiv I I f (γ t)).toLinearMap ∘ ![curveVelocity I γ t, (band i t).2] := by
      funext j; fin_cases j <;> rfl
    rw [e]
    exact hli

/-- A family of band links, constant before time zero and after time one, whose ends lie in the
interior has the ends of one that lies in the interior at all times. -/
theorem exists_interior_family [FiniteDimensional ℝ E] [T2Space M] {n : ℕ}
    {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hb : ∀ u, IsBandFamily fun i t => Φ i (u, t))
    (h0 : ∀ i, ∀ u ≤ (0 : ℝ), ∀ t, Φ i (u, t) = Φ i (0, t))
    (h1 : ∀ i, ∀ u ≥ (1 : ℝ), ∀ t, Φ i (u, t) = Φ i (1, t))
    (hI0 : ∀ i t, I.IsInteriorPoint (Φ i (0, t)).proj)
    (hI1 : ∀ i t, I.IsInteriorPoint (Φ i (1, t)).proj) :
    ∃ Ψ : Fin n → ℝ × ℝ → TangentBundle I M,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Ψ i)) ∧
      (∀ u, IsBandFamily fun i t => Ψ i (u, t)) ∧
      (∀ i, ∀ u ≤ (0 : ℝ), ∀ t, Ψ i (u, t) = Φ i (0, t)) ∧
      (∀ i, ∀ u ≥ (1 : ℝ), ∀ t, Ψ i (u, t) = Φ i (1, t)) ∧
      ∀ i u t, I.IsInteriorPoint (Ψ i (u, t)).proj := by
  have hcont : ∀ i, Continuous fun p => (Φ i p).proj := fun i =>
    (FiberBundle.continuous_proj E _).comp (hΦ i).continuous
  obtain ⟨g, hg, hgK⟩ := exists_inward_family (I := I) (isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (hcont i))
  let σ : ℝ → ℝ := fun u => Real.smoothTransition u * Real.smoothTransition (1 - u)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hσ0 : ∀ u, u ≤ 0 → σ u = 0 := fun u hu => by
    simp [σ, Real.smoothTransition.zero_of_nonpos hu]
  have hσ1 : ∀ u, 1 ≤ u → σ u = 0 := fun u hu => by
    simp [σ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hu)]
  have hid : ∀ (u : ℝ) (x : TangentBundle I M), σ u = 0 → tangentMap I I (g (σ u)) x = x :=
    fun u x hu => by
      rw [hu, show g 0 = id from funext hg.map_zero, tangentMap_id, id]
  refine ⟨fun i p => tangentMap I I (g (σ p.1)) (Φ i p), fun i => ?_,
    fun u => (hb u).map (hg.contMDiff_apply (σ u)) (hg.injective _) (hg.immersed _),
    fun i u hu t => (hid u _ (hσ0 u hu)).trans (h0 i u hu t),
    fun i u hu t => (hid u _ (hσ1 u hu)).trans (h1 i u hu t), fun i u t => ?_⟩
  · exact (contMDiff_tangentMap_family hg.contMDiff).comp
      ((hσ.comp contDiff_fst).contMDiff.prodMk (hΦ i))
  · show I.IsInteriorPoint (g (σ u) (Φ i (u, t)).proj)
    rcases le_or_gt u 0 with hu | hu
    · rw [h0 i u hu t]; exact hg.isInteriorPoint _ (hI0 i t)
    rcases le_or_gt 1 u with hu1 | hu1
    · rw [h1 i u hu1 t]; exact hg.isInteriorPoint _ (hI1 i t)
    refine hgK _ (mul_ne_zero (Real.smoothTransition.pos_of_pos hu).ne'
      (Real.smoothTransition.pos_of_pos (sub_pos.2 hu1)).ne') _ (mem_iUnion.2 ⟨i,
        (u, Int.fract t), ⟨⟨hu.le, hu1.le⟩, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩)
    have hper : Periodic (fun t => (Φ i (u, t)).proj) 1 := fun t => by
      rcases (hb u).periodic i with hp | hp <;> simp only [hp t, proj_negVector]
    have := hper.sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at this
    exact this

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*}
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H₀ F]

omit [IsManifold I ∞ M] in
/-- In an interval bundle the interior points are those over interior points of the base. -/
theorem IsIntervalBundleWithZeroSection.isInteriorPoint_iff {p : M → F} {s : F → M}
    (h : IsIntervalBundleWithZeroSection I₀ I p s) (y : M) :
    I.IsInteriorPoint y ↔ I₀.IsInteriorPoint (p y) := by
  obtain ⟨hp, -, -, hloc⟩ := h
  obtain ⟨U, e, hU, hep, -⟩ := hloc (p y)
  let V : TopologicalSpace.Opens M := ⟨p ⁻¹' U, U.isOpen.preimage hp.continuous⟩
  let x : V := ⟨y, hU⟩
  rw [← show ((e x).1 : F) = p y from hep x,
    ← ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val (u := U) (x := (e x).1),
    show I.IsInteriorPoint y ↔ I.IsInteriorPoint x from
      (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val (u := V) (x := x)).symm,
    (e.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)]
  have := Set.ext_iff.1 (ModelWithCorners.interior_prod (I := I₀) (J := 𝓘(ℝ)) (M := U)
    (N := openUnitInterval)) (e x)
  simpa [ModelWithCorners.interior, BoundarylessManifold.isInteriorPoint] using this

end Canon
