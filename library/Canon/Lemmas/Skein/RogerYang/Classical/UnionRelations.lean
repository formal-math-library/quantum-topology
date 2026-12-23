/-
The classical values of unions with a trivial loop and with a loop around a puncture.
-/
import Canon.Skein.RogerYang
import Canon.Lemmas.Skein.FrameSign.TrivialUnion
import Canon.Lemmas.Skein.LinkingSign.DiscTransport
import Canon.Lemmas.Skein.RogerYang.Classical.SpinGroup
import Canon.Lemmas.Teichmuller.Penner.Cusp
import Canon.Lemmas.Teichmuller.Penner.CuspCoordinateLink

/-!
# The relations of a small loop

For a value of links that is the product of the values of the bands, adding a trivial framed knot
in a ball free of the lines over the punctures multiplies the value by `-2`, and adding a small
flat loop around a puncture multiplies it by `2`.  In both cases the loop of frames has the sign
`-1`; the core of the trivial knot lifts to a closed curve, and the core of the loop around a
puncture is moved by minus a shear, whose trace is `-2`.

## Main statements

* `Skein.RogerYang.Classical.linkValue_union_annulus`: a product value of a union with a knot.
* `Skein.RogerYang.Classical.knotValue_trivial`, `knotValue_puncture`: the two values.
* `Skein.RogerYang.Classical.linkValue_trivialLoopUnion`, `linkValue_punctureLoopUnion`: the two
  relations.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Teichmuller Skein.FrameSign

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {o : Manifold.Orientation (𝓡 2) Sbar}
  {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

/-- **A union with an annulus.**  A product of band values on a link with the standard annulus of
an oriented ball added is the value of the annulus times the value of the link. -/
theorem linkValue_union_annulus {V : Set Sbar} {F : Type*} [CommMonoid F]
    {kv av : (ℝ × ℝ → Sbar × ℝ) → F} {W : Link V → F}
    (hW : ∀ (L : Link V) (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
      (a : Fin m → ℝ × ℝ → Sbar × ℝ), IsLinkParam V c a → L.1 = bandSystemSet c a →
        W L = (∏ i, kv (c i)) * ∏ j, av (a j))
    (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hV : ∀ q ∈ standardAnnulus, (φ q).1 ∉ V) {L L' : Link V}
    (hd : Disjoint (φ '' standardBall) L.1) (hL' : L'.1 = L.1 ∪ φ '' standardAnnulus) :
    W L' = kv (fun q => φ (tiltedBand 0 q)) * W L := by
  obtain ⟨n, m, c, a, hca, hset⟩ := L.2
  have hband : bandSet (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) = φ '' standardAnnulus := by
    rw [bandSet_comp φ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  have hsys : bandSystemSet (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q))
      (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ) = φ '' standardAnnulus := by
    rw [bandSystemSet, hband]
    simp [arcBandSet]
  have hsub : standardAnnulus ⊆ standardBall := by
    rw [← bandSet_tiltedBand_zero]
    rintro q ⟨-, s, t, ht, rfl⟩
    exact tiltedBand_mem_standardBall 0 ht
  have hloop : IsLinkParam V (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q))
      (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ) := by
    refine ⟨SkeinModule.isBandFamily_comp_tiltedBand hφ 0, ?_, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_⟩
    · rw [hband]
      rintro _ ⟨q, hq, rfl⟩
      exact hV q hq
    · simp [arcBandSet]
  have hdis : Disjoint (bandSystemSet c a)
      (bandSystemSet (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q))
        (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ)) := by
    rw [hsys, ← hset]
    exact (hd.mono_left (image_mono hsub)).symm
  have hset' : L'.1 = bandSystemSet (Fin.append c fun _ : Fin 1 => fun q => φ (tiltedBand 0 q))
      (Fin.append a (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ)) := by
    rw [TangleStack.bandSystemSet_append, hsys, ← hset, hL']
  rw [hW L' _ _ _ _ (hca.append hloop hdis) hset', hW L n m c a hca hset, Fin.prod_univ_add,
    Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Finset.univ_unique, Finset.prod_singleton,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [mul_comm (∏ i, kv (c i)), mul_assoc]

/-! ### The values of the two loops -/

variable {S : Type*} [TopologicalSpace S] {ι : S → Sbar}
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)}

omit [T2Space Sbar] in
/-- The loop of frames of the standard annulus of an oriented ball has the sign `-1`. -/
theorem bandLoop_annulus
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    (hφ : IsOrientedBall (thickenedOrientation o) φ) :
    bandLoop ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N)
      (fun q => φ (tiltedBand 0 q)) = -1 := by
  obtain ⟨h1, h2, -⟩ := hφ
  refine bandLoop_comp_tiltedBand hτ h1 fun x => ?_
  obtain ⟨B, hB, -⟩ := h2 x
  have : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) φ x) = ⇑B :=
    funext fun v => (hB v).symm
  rw [this]
  exact B.injective

omit [T2Space Sbar] in
/-- A horizontal point of a plane, of norm at most three, lies in the standard ball. -/
theorem horizontal_mem_standardBall {w : ℂ} (hw : ‖w‖ ≤ 3) :
    (!₂[w.re, w.im, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
  intro k
  fin_cases k
  · simpa using (Complex.abs_re_le_norm w).trans hw
  · simpa using (Complex.abs_im_le_norm w).trans hw
  · simp

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- The core of the standard annulus is the horizontal circle of radius `3 / 2`. -/
theorem tiltedBand_zero_eq_horizontal (s : ℝ) :
    tiltedBand 0 (s, 0) = !₂[((3 / 2 : ℝ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)).re,
      ((3 / 2 : ℝ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)).im, 0] := by
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  ext k
  fin_cases k <;> simp [tiltedBand]

omit [T2Space Sbar] in
/-- **The value of a trivial knot.**  The standard annulus of a ball over the punctured surface
has the value `-2`. -/
theorem knotValue_trivial (hΓ : IsSpinGroup ι j N p Γ) (hι : IsEmbedding ι)
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hV : ∀ q ∈ standardBall, (φ q).1 ∈ range ι) :
    knotValue ι j N p Γ (fun q => φ (tiltedBand 0 q)) = -2 := by
  have hu := hΓ.isUniformization
  -- the disc in the ball, as a map of the plane
  let r : ℂ → ℂ := fun w => ((2 / max 1 ‖w‖ : ℝ) : ℂ) * w
  have hr : ∀ w, ‖r w‖ ≤ 2 := fun w => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two
  have hmem : ∀ w, (φ !₂[(r w).re, (r w).im, 0]).1 ∈ range ι := fun w =>
    hV _ (horizontal_mem_standardBall ((hr w).trans (by norm_num)))
  choose ρ hρ using hmem
  have hrc : Continuous r :=
    (Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_const.max continuous_norm) fun w => by positivity)).mul
      continuous_id
  have hρc : Continuous ρ := by
    rw [hι.isInducing.continuous_iff]
    refine (continuous_fst.comp (hφ.1.continuous.comp ?_)).congr fun w => (hρ w).symm
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by fin_cases k <;> fun_prop)
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Γ p hu.2.1 hu.2.2.1 hu.2.2.2
  obtain ⟨u₀, hu₀⟩ := hu.2.1.surjective (ρ 0)
  obtain ⟨Φ, ⟨-, hΦ⟩, -⟩ := cov.existsUnique_continuousMap_lifts ⟨ρ, hρc⟩ 0 u₀ hu₀
  let l : C(ℝ, ℍ) := Φ.comp ⟨fun s : ℝ =>
    (3 / 4 : ℝ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I), by fun_prop⟩
  have hl : ∀ s, ι (p (l s)) = (φ (tiltedBand 0 (s, 0))).1 := fun s => by
    have e : r ((3 / 4 : ℝ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)) =
        (3 / 2 : ℝ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := by
      have hn : ‖((3 / 4 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)‖ = 3 / 4 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
        norm_num
      simp only [r, hn]
      rw [max_eq_left (by norm_num), ← mul_assoc, ← Complex.ofReal_mul]
      norm_num
    rw [tiltedBand_zero_eq_horizontal, ← e, ← hρ]
    exact congrArg ι (congrFun hΦ _)
  have hMl : (1 : SL(2, ℝ)) • l 0 = l 1 := by
    rw [one_smul]
    refine congrArg Φ ?_
    show ((3 / 4 : ℝ) : ℂ) * _ = ((3 / 4 : ℝ) : ℂ) * _
    norm_num [Complex.exp_two_pi_mul_I]
  rw [knotValue_eq hΓ hι.injective hl Γ.one_mem hMl, bandLoop_annulus hτ hφ]
  norm_num

omit [T2Space Sbar] [IsManifold (𝓡 2) ∞ Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [TopologicalSpace Sbar] [TopologicalSpace S] in
/-- Minus a shear has trace `-2`. -/
theorem trace_neg_shear (c : SL(2, ℝ)) (e : ℝ) :
    (c * -Teichmuller.trans e * c⁻¹) 0 0 + (c * -Teichmuller.trans e * c⁻¹) 1 1 = -2 := by
  rw [← Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul c⁻¹, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, one_mul, Matrix.trace_fin_two,
    Matrix.SpecialLinearGroup.coe_neg]
  simp [trans_apply]
  norm_num

variable {g n : ℕ} {q : Puncture ι}

omit [T2Space Sbar] in
/-- **The value of a loop around a puncture.**  The standard annulus of a ball around a puncture
that meets the lines over the punctures in its axis only has the value `2`. -/
theorem knotValue_puncture (hΓ : IsSpinGroup ι j N p Γ)
    (hι : Surface.IsPuncturedSurface ι g n) (hpA : IsFiniteAreaUniformization p)
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    (hφ : IsPunctureBall o (range ι)ᶜ q.1 φ) :
    knotValue ι j N p Γ (fun q => φ (tiltedBand 0 q)) = 2 := by
  obtain ⟨hball, ψ, h, -, hψ0, hψ, hV⟩ := hφ
  have := t2Space_of_isPuncturedSurface hι
  have hu := hΓ.isUniformization
  -- the chart of the disc
  let r : ℂ → ℂ := fun w => ((5 / 2 / √(1 + ‖w‖ ^ 2) : ℝ) : ℂ) * w
  have hr : ∀ w, ‖r w‖ < 5 / 2 := fun w => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left
      (Real.lt_sqrt_of_sq_lt (lt_one_add (‖w‖ ^ 2))) (by norm_num)
  let E : ℂ → Sbar := fun w => ψ ((r w).re, (r w).im)
  have hE' : ∀ w, E w = (φ !₂[(r w).re, (r w).im, 0]).1 := fun w => by simp [E, hψ]
  have hrc : Continuous r :=
    (Complex.continuous_ofReal.comp (continuous_const.div
      (by fun_prop) fun w => by positivity)).mul continuous_id
  have hEc : Continuous E := by
    refine (continuous_fst.comp (hball.1.continuous.comp ?_)).congr fun w => (hE' w).symm
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by fin_cases k <;> fun_prop)
  have hsc : ∀ w : ℂ, ((5 / 2 : ℝ) : ℂ) * (OpenPartialHomeomorph.univUnitBall w) = r w :=
    fun w => by
      simp only [r, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← div_eq_mul_inv]
  have hrinj : Function.Injective r := fun a b e => by
    rw [← hsc, ← hsc] at e
    exact OpenPartialHomeomorph.univUnitBall.injOn (mem_univ a) (mem_univ b)
      (mul_left_cancel₀ (by norm_num) e)
  have hEinj : Function.Injective E := fun a b e => by
    have e' : φ !₂[(r a).re, (r a).im, 0] = φ !₂[(r b).re, (r b).im, 0] := by
      rw [hψ, hψ]
      exact Prod.ext (by simpa [E] using e) (by simp)
    have e'' := hball.2.2 (horizontal_mem_standardBall ((hr a).le.trans (by norm_num)))
      (horizontal_mem_standardBall ((hr b).le.trans (by norm_num))) e'
    refine hrinj (Complex.ext ?_ ?_)
    · simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) e''
    · simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) e''
  have hEo : IsOpenMap E := by
    intro A hA
    have hrA : IsOpen (r '' A) := by
      have h1 : IsOpen (OpenPartialHomeomorph.univUnitBall '' A) :=
        (OpenPartialHomeomorph.univUnitBall (E := ℂ)).isOpen_image_of_subset_source hA
          (subset_univ A)
      have h2 : r '' A = (fun z : ℂ => ((5 / 2 : ℝ) : ℂ) * z) ''
          (OpenPartialHomeomorph.univUnitBall '' A) := by
        rw [image_image]
        exact image_congr fun w _ => (hsc w).symm
      rw [h2]
      exact (Homeomorph.mulLeft₀ (((5 / 2 : ℝ) : ℂ)) (by norm_num)).isOpenMap _ h1
    let B : Set (EuclideanSpace ℝ (Fin 3)) :=
      {z | (⟨z 0, z 1⟩ : ℂ) ∈ r '' A ∧ |z 2| < 1}
    have hB : IsOpen B :=
      (hrA.preimage ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).add
        ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)).mul
          (continuous_const (y := Complex.I))) |>.congr fun z => (Complex.mk_eq_add_mul_I _ _).symm)
        ).inter (isOpen_lt (PiLp.continuous_apply 2 _ 2).abs continuous_const)
    have himg : E '' A = Prod.fst '' (φ '' B) := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨_, ⟨!₂[(r w).re, (r w).im, 0], ⟨by simpa using mem_image_of_mem r hw, by simp⟩,
          rfl⟩, (hE' w).symm⟩
      · rintro ⟨-, ⟨z, ⟨⟨w, hw, e⟩, -⟩, rfl⟩, rfl⟩
        refine ⟨w, hw, ?_⟩
        simp only [E, e, hψ]
    rw [himg]
    exact isOpenMap_fst _ (hball.isOpenMap _ hB)
  have hEe : IsOpenEmbedding E :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hEc hEinj hEo
  have hE0 : E 0 = q.1 := by simp [E, r, hψ0]
  have hmem : ∀ z : ℂ, E (Complex.exp z) ∈ range ι := fun z => by
    by_contra hc
    have h' := (hV _ (horizontal_mem_standardBall
      ((hr (Complex.exp z)).le.trans (by norm_num)))).1 (by rw [← hE']; exact hc)
    have hz : r (Complex.exp z) = r 0 :=
      Complex.ext (by simpa [r] using h'.1) (by simpa [r] using h'.2)
    exact Complex.exp_ne_zero z (hrinj hz)
  choose ρ hρ using hmem
  have hρc : Continuous ρ := by
    rw [hι.2.1.isInducing.continuous_iff]
    exact (hEc.comp Complex.continuous_exp).congr fun z => (hρ z).symm
  have hρo : IsOpenMap ρ := by
    intro A hA
    have e : ρ '' A = ι ⁻¹' ((fun z => E (Complex.exp z)) '' A) := by
      ext x
      refine ⟨?_, fun ⟨z, hz, e⟩ => ⟨z, hz, hι.2.1.injective ((hρ z).trans e)⟩⟩
      rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hρ z).symm⟩
    rw [e]
    exact ((hEo.comp Complex.isOpenMap_exp) A hA).preimage hι.2.1.continuous
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Γ p hu.2.1 hu.2.2.1 hu.2.2.2
  obtain ⟨u₀, hu₀⟩ := hu.2.1.surjective (ρ 0)
  obtain ⟨Φ, ⟨-, hΦ⟩, -⟩ := cov.existsUnique_continuousMap_lifts ⟨ρ, hρc⟩ 0 u₀ hu₀
  have hΦz : ∀ z, p (Φ z) = ρ z := fun z => congrFun hΦ z
  have hper : ∀ z : ℂ, ρ (z + 2 * Real.pi * Complex.I) = ρ z := fun z =>
    hι.2.1.injective (by rw [hρ, hρ, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])
  obtain ⟨γ, hγ, hγu⟩ := (hu.2.2.2 (Φ 0) (Φ (0 + 2 * Real.pi * Complex.I))).1
    (by rw [hΦz, hΦz, hper])
  have hturn : (fun z : ℂ => Φ (z + 2 * Real.pi * Complex.I)) = fun z => γ • Φ z :=
    cov.eq_of_comp_eq (by fun_prop) ((continuous_const_smul γ).comp Φ.continuous)
      (funext fun z => by simp [hΦz, hper, hu.apply_smul hγ]) 0 hγu.symm
  have hΦo : IsOpenMap Φ := by
    refine isOpenMap_iff_nhds_le.2 fun z => ?_
    obtain ⟨W, hW, hzW, hinj⟩ := hu.2.2.1.isLocallyInjective (Φ z)
    intro T hT
    have hT' : Φ ⁻¹' T ∩ Φ ⁻¹' W ∈ 𝓝 z := Filter.inter_mem (Filter.mem_map.1 hT)
      (Φ.continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds hzW))
    have hn : W ∩ p ⁻¹' (ρ '' (Φ ⁻¹' T ∩ Φ ⁻¹' W)) ∈ 𝓝 (Φ z) := by
      refine Filter.inter_mem (hW.mem_nhds hzW)
        (hu.2.1.continuous.continuousAt.preimage_mem_nhds ?_)
      rw [hΦz]
      exact hρo.image_mem_nhds hT'
    refine Filter.mem_of_superset hn ?_
    rintro u ⟨huW, x, ⟨hxT, hxW⟩, hx⟩
    rwa [← hinj hxW huW ((hΦz x).trans hx)]
  have L : IsEndLift Γ p ι q.1 E γ Φ := ⟨hu, hι.2.1.continuous, q.2, hEe, hE0, hγ, Φ.continuous,
    hΦo, fun z => congrFun hturn z, fun z => by rw [hΦz, hρ]⟩
  obtain ⟨D, hDm, hDs, hDf⟩ := hpA.exists_measurableSet
  obtain ⟨c, hc, e, he, hce⟩ := L.exists_isCuspChart_turn hDm hDs hDf
  -- the turn is minus a shear
  have hshear : c * -Teichmuller.trans e * c⁻¹ ∈ Γ := by
    have h1 := hΓ.neg_shear_mem q c (hc.isCuspCoordinate hu)
    rcases he with rfl | rfl
    · exact h1
    · convert Γ.inv_mem h1 using 1
      have h2 : Teichmuller.trans (-1) * Teichmuller.trans 1 = 1 := by
        rw [← trans_add, neg_add_cancel, trans_zero]
      refine (inv_eq_of_mul_eq_one_left ?_).symm
      rw [mul_assoc (c * -Teichmuller.trans (-1)), ← mul_assoc c⁻¹, ← mul_assoc c⁻¹,
        inv_mul_cancel, one_mul, ← mul_assoc, mul_assoc c, neg_mul_neg, h2, mul_one,
        mul_inv_cancel]
  have hγe : γ = c * -Teichmuller.trans e * c⁻¹ := by
    refine hΓ.eq_of_smul_eq hγ hshear (z := c • UpperHalfPlane.I) ?_
    rw [hce, mul_smul, mul_smul, inv_smul_smul,
      neg_smul_eq]
  -- the core
  let l : C(ℝ, ℍ) := Φ.comp ⟨fun s : ℝ =>
    (Real.log (3 / 4) : ℂ) + (2 * Real.pi * s : ℝ) * Complex.I, by fun_prop⟩
  have hl : ∀ s, ι (p (l s)) = (φ (tiltedBand 0 (s, 0))).1 := fun s => by
    have e1 : r (Complex.exp ((Real.log (3 / 4) : ℂ) + (2 * Real.pi * s : ℝ) * Complex.I)) =
        (3 / 2 : ℝ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
      have hn : ‖((3 / 4 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)‖ = 3 / 4 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
        norm_num
      have h54 : √(1 + (3 / 4 : ℝ) ^ 2) = 5 / 4 := by
        rw [show (1 : ℝ) + (3 / 4) ^ 2 = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp only [r, hn, h54]
      rw [← mul_assoc, ← Complex.ofReal_mul]
      norm_num
    rw [tiltedBand_zero_eq_horizontal, ← e1, ← hE']
    exact L.proj_apply _
  have hMl : γ • l 0 = l 1 := by
    show γ • Φ _ = Φ _
    rw [← L.apply_add]
    congr 1
    simp
  rw [knotValue_eq hΓ hι.2.1.injective hl hγ hMl, bandLoop_annulus hτ hball, hγe,
    trace_neg_shear]
  norm_num

/-! ### The two relations -/

variable {W : Link (range ι)ᶜ → ℂ} {av : (ℝ × ℝ → Sbar × ℝ) → ℂ}

/-- **A trivial loop multiplies the value by `-2`.** -/
theorem linkValue_trivialLoopUnion
    (hW : ∀ (L : Link (range ι)ᶜ) (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
      (a : Fin m → ℝ × ℝ → Sbar × ℝ), IsLinkParam (range ι)ᶜ c a → L.1 = bandSystemSet c a →
        W L = (∏ i, knotValue ι j N p Γ (c i)) * ∏ k, av (a k))
    (hΓ : IsSpinGroup ι j N p Γ) (hι : IsEmbedding ι)
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    {L L' : Link (range ι)ᶜ} (h : IsTrivialLoopUnion o L L') : W L' = -2 * W L := by
  obtain ⟨φ, hφ, hV, hd, hL'⟩ := h
  have hsub : standardAnnulus ⊆ standardBall := by
    rw [← bandSet_tiltedBand_zero]
    rintro x ⟨-, s, t, ht, rfl⟩
    exact tiltedBand_mem_standardBall 0 ht
  rw [linkValue_union_annulus hW hφ (fun x hx => hV x (hsub hx)) hd hL',
    knotValue_trivial hΓ hι hτ hφ fun x hx => notMem_compl_iff.1 (hV x hx)]

/-- **A loop around a puncture multiplies the value by `2`.** -/
theorem linkValue_punctureLoopUnion
    (hW : ∀ (L : Link (range ι)ᶜ) (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
      (a : Fin m → ℝ × ℝ → Sbar × ℝ), IsLinkParam (range ι)ᶜ c a → L.1 = bandSystemSet c a →
        W L = (∏ i, knotValue ι j N p Γ (c i)) * ∏ k, av (a k))
    (hΓ : IsSpinGroup ι j N p Γ) (hι : Surface.IsPuncturedSurface ι g n)
    (hpA : IsFiniteAreaUniformization p)
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    {v : ↥(range ι)ᶜ} {L L' : Link (range ι)ᶜ} (h : IsPunctureLoopUnion o v.1 L L') :
    W L' = 2 * W L := by
  obtain ⟨φ, hφ, hd, hL'⟩ := h
  have hV : ∀ x ∈ standardAnnulus, (φ x).1 ∉ (range ι)ᶜ := by
    obtain ⟨-, ψ, f, -, -, -, hax⟩ := hφ
    intro x hx hmem
    have hx' : x ∈ standardBall := by
      rw [← bandSet_tiltedBand_zero] at hx
      obtain ⟨-, s, t, ht, rfl⟩ := hx
      exact tiltedBand_mem_standardBall 0 ht
    obtain ⟨h0, h1⟩ := (hax x hx').1 hmem
    have := hx.2.1
    rw [h0, h1] at this
    norm_num at this
  rw [linkValue_union_annulus hW hφ.1 hV hd hL',
    knotValue_puncture (q := ⟨v.1, v.2⟩) hΓ hι hpA hτ hφ]

end Skein.RogerYang.Classical
