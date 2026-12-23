/-
Every framed link in the 3-sphere has a value of the invariant of pairs.
-/
import Canon.WRT.Pair
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Skein.CoreTube
import Canon.Lemmas.Skein.IsotopyExtension.Links
import Canon.Lemmas.WRT.LinkValue

/-!
# Values of the pairs of the 3-sphere and a framed link

A family of bands in an oriented 3-manifold, made thin enough, is the family of real strips of tubes
around its cores.  Making the bands thin is an isotopy of bands, and an ambient isotopy carries it
back; so every framed link in the 3-sphere is the image of the strips of tubes under a
diffeomorphism of the sphere which preserves the orientation.  With a diagram of the cores this
presents the pair with no surgery component, so the pair has a value.

## Main results

* `WRT.exists_tube_bandSet_thin`: thin bands are strips of tubes.
* `WRT.exists_isPairValue_sphere`: every framed link in the 3-sphere has a value of the pair.
-/

open scoped Manifold ContDiff
open Set Metric Skein

noncomputable section

namespace WRT

/-- The coordinates `(s, w) ↦ (s / 2π, re w, im w)` of the tubes. -/
def tubeCoords : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![(2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ,
      Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ),
      Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)])

/-- The coordinates of a point of a tube. -/
theorem tubeCoords_apply (p : ℝ × ℂ) :
    tubeCoords p = !₂[p.1 / (2 * Real.pi), p.2.re, p.2.im] := by
  ext j
  fin_cases j <;> simp [tubeCoords, div_eq_inv_mul]

/-- The coordinates of the tubes are injective. -/
theorem injective_tubeCoords : Function.Injective tubeCoords := fun p q h => by
  rw [tubeCoords_apply, tubeCoords_apply] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h0 h1 h2
  exact Prod.ext ((div_left_inj' (by positivity)).1 h0) (Complex.ext h1 h2)

/-- A squeezed periodic map in the coordinates of the tubes has period `2π`. -/
theorem apply_squeeze_add_two_pi {X : Type*} {Ψ : EuclideanSpace ℝ (Fin 3) → X}
    (hΨ : ∀ q, Ψ (q + EuclideanSpace.single 0 1) = Ψ q) (a : ℝ) (s : ℝ) (w : ℂ) :
    Ψ (CoreTube.squeeze a (tubeCoords (s + 2 * Real.pi, w))) =
      Ψ (CoreTube.squeeze a (tubeCoords (s, w))) := by
  rw [← hΨ (CoreTube.squeeze a (tubeCoords (s, w)))]
  congr 1
  ext j
  rw [PiLp.add_apply, CoreTube.squeeze_apply, CoreTube.squeeze_apply]
  fin_cases j <;> simp [tubeCoords_apply, add_div, Real.pi_ne_zero]

/-- Disjoint compact sets, finitely many, have disjoint open neighbourhoods. -/
theorem exists_disjoint_isOpen {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    {C : Fin n → Set X} (hC : ∀ i, IsCompact (C i)) (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    ∃ V : Fin n → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, C i ⊆ V i) ∧
      ∀ i j, i ≠ j → Disjoint (V i) (V j) := by
  have h : ∀ i j, ∃ U W : Set X, IsOpen U ∧ IsOpen W ∧ C i ⊆ U ∧ C j ⊆ W ∧
      (i ≠ j → Disjoint U W) := fun i j => by
    by_cases hij : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun hne => absurd hij hne⟩
    · obtain ⟨U, W, hU, hW, hiU, hjW, hUW⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hC i) (hC j) (hd i j hij)
      exact ⟨U, W, hU, hW, hiU, hjW, fun _ => hUW⟩
  choose U W hU hW hiU hjW hUW using h
  exact ⟨fun i => (⋂ j, U i j) ∩ ⋂ j, W j i,
    fun i => (isOpen_iInter_of_finite fun j => hU i j).inter
      (isOpen_iInter_of_finite fun j => hW j i),
    fun i => subset_inter (subset_iInter fun j => hiU i j) (subset_iInter fun j => hjW j i),
    fun i j hij => (hUW i j hij).mono (fun x hx => mem_iInter.1 hx.1 j)
      fun x hx => mem_iInter.1 hx.2 i⟩

/-- **Thin bands are strips of tubes.**  For every family of bands in an oriented 3-manifold with
cores in an open set `W` there are a link, a tube of it inside `W` and positive numbers `δ i ≤ 1`
such that the strips of the tube sweep out the bands made thin by the factors `δ`. -/
theorem exists_tube_bandSet_thin {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M) {m : ℕ} {b : Fin m → ℝ × ℝ → M}
    (hb : IsBandFamily (𝓡 3) b) {W : Set M} (hW : IsOpen W) (hbW : ∀ i s, b i (s, 0) ∈ W) :
    ∃ (L : Knot.Link (𝓡 3) M m) (T : Knot.Tube L) (δ : Fin m → ℝ),
      (∀ i, 0 < δ i ∧ δ i ≤ 1) ∧ (∀ i p, T i p ∈ W) ∧
      bandSet (fun i (q : ℝ × ℝ) => T i (q.1, (q.2 : ℂ))) =
        bandSet (fun i (q : ℝ × ℝ) => b i (q.1, δ i * q.2)) := by
  obtain ⟨hsm, hper, himm, hinj, hint⟩ := hb
  have h01 : |(0 : ℝ)| ≤ 1 := by simp
  have hcomp : ∀ i, IsCompact ((fun s => b i (s, 0)) '' Icc (0 : ℝ) 1) := fun i =>
    isCompact_Icc.image ((hsm i).continuous.comp (continuous_id.prodMk continuous_const))
  have hfr : ∀ i s, b i (s, 0) ∈ (fun s => b i (s, 0)) '' Icc (0 : ℝ) 1 := fun i s => by
    refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    have hp : Function.Periodic (fun u => b i (u, 0)) 1 := fun u => hper i u 0
    have h1 := hp.sub_int_mul_eq (x := s) ⌊s⌋
    rw [mul_one] at h1
    exact h1
  obtain ⟨V, hVo, hCV, hVd⟩ := exists_disjoint_isOpen hcomp fun i j hij => by
    rw [Set.disjoint_left]
    rintro _ ⟨s, -, rfl⟩ ⟨t, -, ht⟩
    exact hij (hinj j i t 0 s 0 h01 h01 ht).1.symm
  choose Ψ hΨ hΨper hΨb hpres using fun i =>
    CoreTube.exists_preservesAt_axis oM finrank_euclideanSpace_fin
      (hsm i) (hper i) (fun s => himm i s 0 h01) (fun s => hint i s 0 h01)
  have hax : ∀ i (s : ℝ), Ψ i !₂[s, 0, 0] = b i (s, 0) := fun i s => by
    rw [hΨb i _ (by simp)]
    simp
  choose r hr hbox hinjbox using fun i =>
    CoreTube.exists_pos_forall_preservesAt_box (hΨ i) (hΨper i) (hax i) (hpres i)
      (fun s s' h => (hinj i i s 0 s' 0 h01 h01 h).2.2) ((hVo i).inter hW)
      fun s => ⟨hCV i (hfr i s), hbW i s⟩
  set a : Fin m → ℝ := fun i => min (r i / 2) 1 with hadef
  have ha : ∀ i, 0 < a i := fun i => lt_min (half_pos (hr i)) one_pos
  have hsq : ∀ i (q : EuclideanSpace ℝ (Fin 3)) (j : Fin 3), j ≠ 0 →
      |CoreTube.squeeze (a i) q j| ≤ r i := fun i q j hj => by
    have h2 : a i ≤ r i / 2 := min_le_left _ _
    rw [CoreTube.squeeze_apply]
    fin_cases j
    · exact absurd rfl hj
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith [CoreTube.abs_mul_arctan_lt (ha i) (q 1)]
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      linarith [CoreTube.abs_mul_arctan_lt (ha i) (q 2)]
  have hin : ∀ i (q : EuclideanSpace ℝ (Fin 3)),
      (Manifold.Orientation.euclidean 3).PreservesAt oM (Ψ i) (CoreTube.squeeze (a i) q) ∧
        Ψ i (CoreTube.squeeze (a i) q) ∈ V i ∩ W :=
    fun i q => hbox i _ (hsq i q 1 (by decide)) (hsq i q 2 (by decide))
  have hG : ∀ i, ContMDiff (𝓡 3) (𝓡 3) ∞ (Ψ i ∘ CoreTube.squeeze (a i)) := fun i =>
    (hΨ i).comp (CoreTube.contDiff_squeeze (a i)).contMDiff
  have hGo : ∀ i, (Manifold.Orientation.euclidean 3).Preserves oM
      (Ψ i ∘ CoreTube.squeeze (a i)) := fun i q =>
    Manifold.Orientation.PreservesAt.comp (hin i q).1 (CoreTube.preservesAt_squeeze (ha i) q)
      ((hΨ i).mdifferentiableAt (by simp))
      ((CoreTube.contDiff_squeeze (a i)).differentiable (by simp) q).mdifferentiableAt
  -- the tubes
  set τ : Fin m → ℝ × ℂ → M := fun i p => Ψ i (CoreTube.squeeze (a i) (tubeCoords p)) with hτdef
  have hcoords : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ tubeCoords := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact tubeCoords.contDiff.contMDiff
  have hτ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (τ i) := fun i => (hG i).comp hcoords
  have hτd : ∀ i p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (τ i) p) :=
    fun i p => by
      have h := mfderiv_comp (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (I' := 𝓡 3) (I'' := 𝓡 3) p
        ((hG i).mdifferentiableAt (x := tubeCoords p) (by simp))
        (hcoords.mdifferentiableAt (by simp))
      have hl : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) tubeCoords p = tubeCoords := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
        exact tubeCoords.fderiv
      rw [show τ i = (Ψ i ∘ CoreTube.squeeze (a i)) ∘ tubeCoords from rfl, h, hl]
      exact (Skein.injective_mfderiv_of_preserves (hGo i) _).comp injective_tubeCoords
  have hτper : ∀ i (s : ℝ) (w : ℂ), τ i (s + 2 * Real.pi, w) = τ i (s, w) :=
    fun i s w => apply_squeeze_add_two_pi (hΨper i) (a i) s w
  have hτinj : ∀ i j (s t : ℝ) (w w' : ℂ), τ i (s, w) = τ j (t, w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun i j s t w w' h => by
    have hij : i = j := by
      by_contra hne
      have hi : τ i (s, w) ∈ V i := (hin i _).2.1
      have hj : τ j (t, w') ∈ V j := (hin j _).2.1
      rw [← h] at hj
      exact Set.disjoint_left.1 (hVd i j hne) hi hj
    subst hij
    obtain ⟨k, hk⟩ := hinjbox i _ _ (hsq i _ 1 (by decide)) (hsq i _ 2 (by decide))
      (hsq i _ 1 (by decide)) (hsq i _ 2 (by decide)) h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hk
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hk
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hk
    simp only [CoreTube.add_zsmul_single_apply, CoreTube.squeeze_apply, tubeCoords_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, if_true, Fin.reduceEq, if_false, add_zero, one_ne_zero] at h0 h1 h2
    refine ⟨rfl, Complex.ext
      (Real.arctan_injective (mul_left_cancel₀ (ha i).ne' h1)).symm
      (Real.arctan_injective (mul_left_cancel₀ (ha i).ne' h2)).symm, -k, ?_⟩
    field_simp at h0
    push_cast
    linarith
  have hreal : ∀ i (s t : ℝ), τ i (s, (t : ℂ)) = b i (s / (2 * Real.pi), a i * Real.arctan t) :=
    fun i s t => by
      show Ψ i _ = _
      rw [hΨb i _ (by simp [CoreTube.squeeze_apply, tubeCoords_apply])]
      simp [CoreTube.squeeze_apply, tubeCoords_apply]
  have hcd : ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => τ i (t, 0)) t ≠ 0 := fun i t h0 => by
    have hl : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun t : ℝ => (t, (0 : ℂ))) t :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have h := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (I'' := 𝓡 3) t
      ((hτ i).mdifferentiableAt (x := (t, (0 : ℂ))) (by simp)) hl
    have h1 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => τ i (t, 0)) t) (1 : ℝ) =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (τ i) (t, 0) ((1 : ℝ), (0 : ℂ)) := by
      rw [show (fun t => τ i (t, 0)) = τ i ∘ fun t : ℝ => (t, (0 : ℂ)) from rfl, h]
      show mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (τ i) (t, 0) _ = _
      congr 1
      exact DFunLike.congr_fun mfderiv_prod_left (1 : ℝ)
    rw [h0] at h1
    exact one_ne_zero (congrArg Prod.fst (hτd i _ (h1.symm.trans (map_zero _).symm)))
  let L : Knot.Link (𝓡 3) M m :=
    { toFun := fun i t => τ i (t, 0)
      contMDiff' := fun i => (hτ i).comp (contMDiff_id.prodMk contMDiff_const)
      periodic' := fun i t => hτper i t 0
      mfderiv_ne_zero' := hcd
      injective' := fun i j s t h => ⟨(hτinj i j s t 0 0 h).1, (hτinj i j s t 0 0 h).2.2⟩ }
  let T : Knot.Tube L :=
    { toFun := τ
      contMDiff' := hτ
      periodic' := hτper
      mfderiv_injective' := hτd
      injective' := hτinj
      core' := fun i t => rfl }
  have hπ : 0 < Real.pi := Real.pi_pos
  refine ⟨L, T, fun i => a i * (Real.pi / 4), fun i => ⟨by positivity [ha i], ?_⟩,
    fun i p => (hin i _).2.2, ?_⟩
  · calc a i * (Real.pi / 4) ≤ 1 * 1 := mul_le_mul (min_le_right _ _)
          (by linarith [Real.pi_lt_four]) (by positivity) zero_le_one
      _ = 1 := one_mul 1
  · refine Set.ext fun x => exists_congr fun i => ⟨?_, ?_⟩
    · rintro ⟨s, t, ht, rfl⟩
      refine ⟨s / (2 * Real.pi), 4 * Real.arctan t / Real.pi, ?_, ?_⟩
      · rw [abs_le] at ht
        have h1 := Real.arctan_strictMono.monotone ht.1
        have h2 := Real.arctan_strictMono.monotone ht.2
        rw [Real.arctan_neg, Real.arctan_one] at h1
        rw [Real.arctan_one] at h2
        rw [abs_le, le_div_iff₀ hπ, div_le_iff₀ hπ]
        constructor <;> linarith
      · show _ = τ i (s, (t : ℂ))
        rw [hreal]
        field_simp
    · rintro ⟨s, t, ht, rfl⟩
      rw [abs_le] at ht
      have hmem : Real.pi / 4 * t ∈ Icc (Real.arctan (-1)) (Real.arctan 1) := by
        rw [Real.arctan_neg, Real.arctan_one]
        constructor <;> nlinarith [ht.1, ht.2]
      obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
        Real.continuous_arctan.continuousOn hmem
      refine ⟨2 * Real.pi * s, u, abs_le.2 hu, ?_⟩
      show τ i (2 * Real.pi * s, (u : ℂ)) = _
      rw [hreal, hue]
      congr 2
      · field_simp
      · ring

/-- Making the bands of a family thin by factors in `(0, 1]` gives an isotopic family of bands. -/
theorem exists_bandIsotopic_thin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {m : ℕ} {b : Fin m → ℝ × ℝ → M}
    (hb : IsBandFamily I b) {δ : Fin m → ℝ} (hδ : ∀ i, 0 < δ i ∧ δ i ≤ 1) :
    ∃ L L' : Skein.FramedLink I M, (L : Set M) = bandSet b ∧
      (L' : Set M) = bandSet (fun i (q : ℝ × ℝ) => b i (q.1, δ i * q.2)) ∧
      L'.BandIsotopic L := by
  set c : ℝ → Fin m → ℝ := fun u i => δ i + (1 - δ i) * Real.smoothTransition u with hc
  have hc' : ∀ u i, 0 < c u i ∧ c u i ≤ 1 := fun u i => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    obtain ⟨h2, h3⟩ := hδ i
    constructor <;> rw [hc] <;> nlinarith
  have hF : ∀ u, IsBandFamily I fun i (q : ℝ × ℝ) => b i (q.1, c u i * q.2) := fun u => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hb
    have habs : ∀ i (t : ℝ), |t| ≤ 1 → |c u i * t| ≤ 1 := fun i t ht => by
      rw [abs_mul, abs_of_pos (hc' u i).1]
      exact mul_le_one₀ (hc' u i).2 (abs_nonneg _) ht
    refine ⟨fun i => (h1 i).comp (contDiff_fst.prodMk
        (contDiff_const.mul contDiff_snd)).contMDiff,
      fun i s t => h2 i s _, fun i s t ht => ?_, fun i j s t s' t' ht ht' h => ?_,
      fun i s t ht => h5 i s _ (habs i t ht)⟩
    · let A : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c u i • ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hA : ∀ q : ℝ × ℝ, A q = (q.1, c u i * q.2) := fun q => rfl
      have hAinj : Function.Injective A := fun q q' h => by
        rw [hA, hA, Prod.mk.injEq] at h
        exact Prod.ext h.1 (mul_left_cancel₀ (hc' u i).1.ne' h.2)
      have h := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I) ((s, t) : ℝ × ℝ)
        (g := b i) (f := A) ((h1 i).mdifferentiableAt (by simp))
        A.differentiableAt.mdifferentiableAt
      show Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i ∘ A) (s, t))
      rw [h, mfderiv_eq_fderiv, A.fderiv]
      exact (h3 i s _ (habs i t ht)).comp hAinj
    · obtain ⟨rfl, ht2, hk⟩ := h4 i j _ _ _ _ (habs i t ht) (habs j t' ht') h
      exact ⟨rfl, mul_left_cancel₀ (hc' u i).1.ne' ht2, hk⟩
  refine ⟨⟨_, _, _, hb, rfl⟩, ⟨_, _, _, hF 0, rfl⟩, rfl, ?_,
    ⟨m, fun u i q => b i (q.1, c u i * q.2),
    fun i => (hb.1 i).comp (ContDiff.contMDiff ?_), fun u _ => hF u, rfl, ?_⟩⟩
  · show bandSet (fun i (q : ℝ × ℝ) => b i (q.1, c 0 i * q.2)) = _
    simp [hc]
  · exact contDiff_snd.fst.prodMk (((contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp contDiff_fst))).mul contDiff_snd.snd))
  · show bandSet b = bandSet (fun i (q : ℝ × ℝ) => b i (q.1, c 1 i * q.2))
    simp [hc]

/-- **Every framed link in the 3-sphere has a value of the invariant of pairs.** -/
theorem exists_isPairValue_sphere (p : ℕ) (A : ℂˣ)
    (Λ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ z, IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) Λ z := by
  obtain ⟨n, b₀, hb₀, hΛ⟩ := Λ.exists_bands
  let b : Fin (0 + n) → ℝ × ℝ → ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    fun i => b₀ (Fin.cast (Nat.zero_add n) i)
  have hb : IsBandFamily (𝓡 3) b := ⟨fun i => hb₀.1 _, fun i => hb₀.2.1 _, fun i => hb₀.2.2.1 _,
    fun i j s t s' t' ht ht' h => by
      obtain ⟨h1, h2, h3⟩ := hb₀.2.2.2.1 _ _ s t s' t' ht ht' h
      exact ⟨Fin.cast_injective _ h1, h2, h3⟩,
    fun i => hb₀.2.2.2.2 _⟩
  have hsum : ∀ f : Fin (0 + n) → ℝ × ℝ → ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      bandSet (fun j : Fin n => f (Fin.natAdd 0 j)) = bandSet f := fun f => Set.ext fun x =>
    ⟨fun ⟨j, hj⟩ => ⟨_, hj⟩, fun ⟨i, hi⟩ => ⟨Fin.cast (Nat.zero_add n) i, by
      show ∃ s t, |t| ≤ 1 ∧ f (Fin.natAdd 0 (Fin.cast (Nat.zero_add n) i)) (s, t) = x
      rwa [show Fin.natAdd 0 (Fin.cast (Nat.zero_add n) i) = i from Fin.ext (by simp)]⟩⟩
  have hbb : bandSet b = bandSet b₀ := by
    rw [← hsum b]
    congr 1
    funext j
    show b₀ _ = b₀ j
    congr 1
    exact Fin.ext (by simp)
  obtain ⟨L₁, T, δ, hδ, -, hT⟩ :=
    exists_tube_bandSet_thin (Manifold.sphereOrientation 3) hb isOpen_univ fun _ _ => mem_univ _
  obtain ⟨L, L', hL, hL', hiso⟩ := exists_bandIsotopic_thin hb hδ
  obtain ⟨ψ, hψ, hψ0, -, hψ1⟩ :=
    (hiso.ambientIsotopic finrank_euclideanSpace_fin).exists_diffeomorph_family
  have hψo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (ψ 1) :=
    Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1
  let F : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (0 + n) :=
    ⟨L₁, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩
  obtain ⟨D, o, f, K, P, comp, par, e, h1, h2, h3, h4, h5⟩ := exists_isFramedDiagramOfSphere F
  obtain ⟨h, hh⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero
    (attachingMaps fun i : Fin 0 => T (Fin.castAdd n i))
  refine ⟨_, D, o, f, fun _ => false, ⟨0, n, F, T, e, ψ 1, fun i => rfl,
    ⟨e.bijective, K, P, comp, par, h1, h2, h3, h4, h5⟩,
    fun a => ⟨fun hc => Bool.noConfusion hc, fun hi => hi.choose.elim0⟩,
    ⟨(ψ 1).toHomeomorph.symm.trans h, fun x _ => ?_, (ψ 1).contMDiff.contMDiffOn,
      fun x _ => hψo x⟩, ?_⟩, rfl⟩
  · rw [Homeomorph.trans_apply]
    erw [(ψ 1).toHomeomorph.symm_apply_apply]
    exact hh x
  · rw [hsum fun i (q : ℝ × ℝ) => T i (q.1, (q.2 : ℂ)), hT, ← hL', hψ1, hL, hbb]
    exact hΛ

end WRT

end
