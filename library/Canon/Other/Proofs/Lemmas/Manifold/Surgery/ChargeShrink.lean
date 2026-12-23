import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnimodularSurgery
import Canon.Other.Proofs.Manifold.Surgery.Charge

/-!
# Charges of thinned presentations

Squeezing the tubes and the new solid tori of a surgery gluing by radii at most one keeps every
charge: the adapted field still runs backwards on the thinner tori, and the transverse field
becomes radial there once it is multiplied by a positive function which is one half near its
zeros.

## Main results

* `Canon.tubeSign_squeeze`
* `Canon.Link.IsChargeField.exists_shrink`
* `Canon.Link.HasCharge.shrink`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

/-- Along the radius the derivative of the squeeze at a point is a positive multiple of its
value. -/
theorem hasDerivAt_squeeze_smul {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    HasDerivAt (fun a : ℝ => squeeze δ (a • z)) ((1 + ‖z‖ ^ 2)⁻¹ • squeeze δ z) 1 := by
  have h1 : HasDerivAt (fun a : ℝ => √(1 + a ^ 2 * ‖z‖ ^ 2))
      (2 * ‖z‖ ^ 2 / (2 * √(1 + 1 ^ 2 * ‖z‖ ^ 2))) 1 := by
    refine HasDerivAt.sqrt ?_ (by positivity)
    simpa using (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (‖z‖ ^ 2)).const_add 1
  have h2 := ((h1.inv (by positivity)).const_mul δ).smul ((hasDerivAt_id (1 : ℝ)).smul_const z)
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)).congr_deriv ?_
  · simp [squeeze_eq hδ, mul_pow, mul_comm, mul_assoc]
  · rw [squeeze_eq hδ]
    simp only [Pi.inv_apply, one_pow, one_mul, one_smul, id_eq, smul_smul, ← add_smul]
    congr 1
    have hs : √(1 + ‖z‖ ^ 2) ≠ 0 := by positivity
    have hsq : √(1 + ‖z‖ ^ 2) ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
    field_simp
    rw [hsq]
    ring

/-- The derivative of the squeezed coordinates along the core direction. -/
theorem fderiv_squeezeFibre_fst {δ : ℝ} (p : ℝ × ℂ) :
    fderiv ℝ (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) p (1, 0) = (1, 0) := by
  have hd : Differentiable ℝ (squeeze δ) :=
    (OpenPartialHomeomorph.contDiff_univBall (n := ⊤)).differentiable (by simp)
  have h : HasFDerivAt (fun q : ℝ × ℂ => (q.1, squeeze δ q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((fderiv ℝ (squeeze δ) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
    hasFDerivAt_fst.prodMk ((hd p.2).hasFDerivAt.comp p hasFDerivAt_snd)
  rw [h.fderiv]
  simp

/-- The derivative of the squeezed coordinates in a direction of the fibre. -/
theorem fderiv_squeezeFibre_snd {δ : ℝ} (p : ℝ × ℂ) (v : ℂ) :
    fderiv ℝ (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) p (0, v) =
      (0, fderiv ℝ (squeeze δ) p.2 v) := by
  have hd : Differentiable ℝ (squeeze δ) :=
    (OpenPartialHomeomorph.contDiff_univBall (n := ⊤)).differentiable (by simp)
  have h : HasFDerivAt (fun q : ℝ × ℂ => (q.1, squeeze δ q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((fderiv ℝ (squeeze δ) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
    hasFDerivAt_fst.prodMk ((hd p.2).hasFDerivAt.comp p hasFDerivAt_snd)
  rw [h.fderiv]
  simp

/-- Squeezed tubes respect the orientation of space when the given ones do. -/
theorem tubeSign_squeeze {τ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hτ : DifferentiableAt ℝ τ (0, 0)) {δ : ℝ} (hδ : 0 < δ) :
    tubeSign (fun q => τ (q.1, squeeze δ q.2)) = tubeSign τ := by
  have hd : Differentiable ℝ (squeeze δ) :=
    (OpenPartialHomeomorph.contDiff_univBall (n := ⊤)).differentiable (by simp)
  have hv : ∀ v : ℂ, fderiv ℝ (squeeze δ) 0 v = δ • v := fun v => by
    have h1 : HasDerivAt (fun a : ℝ => δ * (√(1 + a ^ 2 * ‖v‖ ^ 2))⁻¹) 0 0 := by
      have : HasDerivAt (fun a : ℝ => √(1 + a ^ 2 * ‖v‖ ^ 2)) 0 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖v‖ ^ 2)).const_add 1).sqrt
          (by simp)
      simpa using (this.inv (by simp)).const_mul δ
    have h2 : HasDerivAt (fun a : ℝ => squeeze δ (a • v)) (δ • v) 0 := by
      refine ((h1.smul ((hasDerivAt_id (0 : ℝ)).smul_const v)).congr_of_eventuallyEq
        (Eventually.of_forall fun a => ?_)).congr_deriv (by simp)
      simp [squeeze_eq hδ, mul_pow, mul_comm, mul_assoc]
    have h3 : HasDerivAt (fun a : ℝ => squeeze δ (a • v)) (fderiv ℝ (squeeze δ) 0 v) 0 :=
      (hd 0).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v) (by simp)
    exact h3.unique h2
  have hc : fderiv ℝ (fun q : ℝ × ℂ => τ (q.1, squeeze δ q.2)) (0, 0) =
      (fderiv ℝ τ (0, 0)).comp (fderiv ℝ (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) (0, 0)) := by
    have := fderiv_comp ((0 : ℝ), (0 : ℂ)) (g := τ) (f := fun q : ℝ × ℂ => (q.1, squeeze δ q.2))
      (by simpa [squeeze_zero] using hτ) ((differentiable_fst.prodMk (hd.comp differentiable_snd)) _)
    simpa [squeeze_zero, comp_def] using this
  have hlin : ∀ v : ℂ, fderiv ℝ τ (0, 0) (0, δ • v) = δ • fderiv ℝ τ (0, 0) (0, v) := fun v => by
    rw [← map_smul]; simp
  simp only [tubeSign, hc, ContinuousLinearMap.comp_apply, fderiv_squeezeFibre_fst,
    fderiv_squeezeFibre_snd, hv, hlin]
  set a := fderiv ℝ τ (0, 0) (1, 0)
  set b := fderiv ℝ τ (0, 0) (0, 1)
  set c := fderiv ℝ τ (0, 0) (0, Complex.I)
  have ht : tripleProduct a (δ • b) (δ • c) = δ ^ 2 * tripleProduct a b c := by
    simp [tripleProduct, Matrix.det_fin_three]
    ring
  rw [ht]
  rcases lt_trichotomy (tripleProduct a b c) 0 with h | h | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg (by positivity) h)]
  · simp [h]
  · rw [Real.sign_of_pos h, Real.sign_of_pos (by positivity)]

namespace Link

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Link} {o : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
private theorem newSolidTorus_tubeCover (hσ : ∀ i t z, σ i (t + 1, z) = σ i (t, z))
    (i : Fin L.numComponents) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1) :
    newSolidTorus σ i ((tubeCover p).1, ⟨p.2, mem_closedBall_zero_iff.2 hp⟩) = σ i p :=
  onSolidTorus_tubeCover (hσ i) p

/-- There is a positive function, one half near the points off the open tubes of radius one, by
which radial fields of the new tori become radial on the squeezed ones. -/
theorem IsSurgeryGluing.exists_radialScale (g : L.IsSurgeryGluing o τ ψ σ)
    {δ : Fin L.numComponents → ℝ} (hδ : ∀ i, 0 < δ i) (hδ₁ : ∀ i, δ i ≤ 1) :
    ∃ s : M → ℝ, Continuous s ∧ (∀ x, 0 < s x) ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
        s (σ i (p.1, squeeze (δ i) p.2)) = (1 + ‖p.2‖ ^ 2)⁻¹) ∧
      ∀ x, (∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 → σ i p ≠ x) → ∀ᶠ y in 𝓝 x, s y = 1 / 2 := by
  classical
  have := g.t2Space
  obtain ⟨hT, hTd, hTo, -⟩ := g.exists_coresHomeomorph
  let e : Fin L.numComponents → SolidTorus → M := newSolidTorus σ
  let a : Fin L.numComponents → SolidTorus → ℝ := fun i b =>
    max 0 (1 / 2 - ‖(b.2 : ℂ)‖ ^ 2 / δ i ^ 2)
  let c : Fin L.numComponents → M → ℝ := fun i => extend (e i) (a i) 0
  have hin : ∀ i b, c i (e i b) = a i b := fun i b => (hT i).injective.extend_apply _ _ b
  have hout : ∀ i x, x ∉ range (e i) → c i x = 0 := fun i x hx => extend_apply' _ _ x hx
  have hnn : ∀ i x, 0 ≤ c i x := fun i x => by
    by_cases hx : x ∈ range (e i)
    · obtain ⟨b, rfl⟩ := hx
      exact (hin i b).symm ▸ le_max_left _ _
    · exact (hout i x hx).ge
  have hedge : ∀ i (b : SolidTorus), δ i ^ 2 / 2 ≤ ‖(b.2 : ℂ)‖ ^ 2 → a i b = 0 := fun i b hb => by
    refine max_eq_left (sub_nonpos.2 ?_)
    rw [le_div_iff₀ (by have := hδ i; positivity)]
    linarith
  have hδ₂ : ∀ i, δ i ^ 2 / 2 < 1 := fun i => by
    linarith [pow_le_one₀ (n := 2) (hδ i).le (hδ₁ i)]
  have hc : ∀ i, Continuous (c i) := fun i => by
    rw [← continuousOn_univ, ← union_compl_self (e i '' SolidTorus.openPart)]
    have h1 : ContinuousOn (c i) (range (e i)) := by
      let H := (hT i).isEmbedding.toHomeomorph
      have ha : Continuous (a i) := by fun_prop
      rw [continuousOn_iff_continuous_domRestrict]
      refine (ha.comp H.symm.continuous).congr fun x => ?_
      obtain ⟨_, b, rfl⟩ := x
      show a i (H.symm (H b)) = c i (e i b)
      rw [H.symm_apply_apply, hin]
    have h2 : ContinuousOn (c i) (e i '' SolidTorus.openPart)ᶜ := by
      refine continuousOn_const.congr (f := fun _ => (0 : ℝ)) fun x hx => ?_
      by_cases hx' : x ∈ range (e i)
      · obtain ⟨b, rfl⟩ := hx'
        rw [hin]
        exact hedge i b ((hδ₂ i).le.trans
          (one_le_pow₀ (not_lt.1 fun hb => hx ⟨b, hb, rfl⟩)))
      · exact hout i x hx'
    refine (h1.union_of_isClosed h2 (hT i).isClosed_range (hTo i).isClosed_compl).mono ?_
    exact union_subset_union (image_subset_range _ _) Subset.rfl
  refine ⟨fun x => 1 / 2 + ∑ i, c i x, continuous_const.add
      (continuous_finsetSum _ fun i _ => hc i),
    fun x => add_pos_of_pos_of_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hnn i x),
    fun i p hp => ?_, fun x hx => ?_⟩
  · have hpos : 0 < 1 + ‖p.2‖ ^ 2 := by positivity
    have hsq : ‖squeeze (δ i) p.2‖ ^ 2 = δ i ^ 2 * (‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2)) := by
      rw [squeeze_eq (hδ i), norm_smul, mul_pow, norm_mul, mul_pow, norm_inv, inv_pow,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (hδ i).le,
        Real.sq_sqrt hpos.le]
      ring
    have hy : ‖squeeze (δ i) p.2‖ ≤ 1 := by
      refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      rw [hsq]
      exact mul_le_one₀ (pow_le_one₀ (hδ i).le (hδ₁ i)) (by positivity)
        ((div_le_one hpos).2 (by linarith))
    have hval := newSolidTorus_tubeCover g.solid_periodic i (p := (p.1, squeeze (δ i) p.2)) hy
    rw [← hval]
    show 1 / 2 + ∑ j, c j (e i _) = _
    rw [Finset.sum_eq_single i (fun j _ hj => hout j _ fun ⟨b, hb⟩ => hj (hTd j i b _ hb))
      (fun h => absurd (Finset.mem_univ i) h), hin]
    show 1 / 2 + max 0 (1 / 2 - ‖squeeze (δ i) p.2‖ ^ 2 / δ i ^ 2) = _
    rw [hsq, mul_div_cancel_left₀ _ (pow_ne_zero 2 (hδ i).ne'), max_eq_right]
    · field_simp
      ring
    · rw [sub_nonneg, div_le_iff₀ hpos]
      linarith [pow_le_one₀ (n := 2) (norm_nonneg p.2) hp]
  · let K : Set M := ⋃ i, e i '' {b | ‖(b.2 : ℂ)‖ ^ 2 ≤ δ i ^ 2 / 2}
    have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
      (hT i).isClosedMap _ (isClosed_le (by fun_prop) continuous_const)
    have hxK : x ∉ K := fun h => by
      obtain ⟨i, b, hb, hbx⟩ := mem_iUnion.1 h
      have : ‖(b.2 : ℂ)‖ ^ 2 < 1 := lt_of_le_of_lt hb (hδ₂ i)
      exact hx i _ ((pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this) hbx
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
    refine add_eq_left.2 (Finset.sum_eq_zero fun i _ => ?_)
    by_cases hy' : y ∈ range (e i)
    · obtain ⟨b, rfl⟩ := hy'
      rw [hin]
      exact hedge i b (not_le.1 fun h => hy (mem_iUnion.2 ⟨i, b, h, rfl⟩)).le
    · exact hout i y hy'

/-- A charge field gives one for the squeezed tubes, with the same field and locus. -/
theorem IsChargeField.exists_shrink {u : NonsingularVectorField 3 M}
    {w : ∀ x : M, TangentSpace (𝓡 3) x} {C : Link} (g : L.IsSurgeryGluing o τ ψ σ)
    (hc : L.IsChargeField τ ψ σ u w C) {δ : Fin L.numComponents → ℝ} (hδ : ∀ i, 0 < δ i)
    (hδ₁ : ∀ i, δ i ≤ 1) :
    ∃ w' : ∀ x : M, TangentSpace (𝓡 3) x, L.IsChargeField (fun i p => τ i (p.1, squeeze (δ i) p.2))
      ψ (fun i p => σ i (p.1, squeeze (δ i) p.2)) u w' C := by
  obtain ⟨hwc, hu, hw, hoff, hzero, hind, hidx⟩ := hc
  obtain ⟨s, hs, hspos, hsval, hshalf⟩ := g.exists_radialScale hδ hδ₁
  have hlt : ∀ i (z : ℂ), ‖z‖ < 1 → ‖squeeze (δ i) z‖ < 1 := fun i z _ =>
    (norm_squeeze_lt (hδ i) z).trans_le (hδ₁ i)
  have hS : ∀ i, Differentiable ℝ fun q : ℝ × ℂ => (q.1, squeeze (δ i) q.2) := fun i =>
    (contDiff_fst.prodMk ((OpenPartialHomeomorph.contDiff_univBall (n := ⊤)).comp
      contDiff_snd)).differentiable (by simp)
  have hchain : ∀ i (p v : ℝ × ℂ),
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun q => σ i (q.1, squeeze (δ i) q.2)) p v =
        differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (p.1, squeeze (δ i) p.2)
          (fderiv ℝ (fun q : ℝ × ℂ => (q.1, squeeze (δ i) q.2)) p v) := fun i p v => by
    have h := (((g.solid_localDiffeomorph i (p.1, squeeze (δ i) p.2)).contMDiffAt.mdifferentiableAt
      (by simp)).hasMFDerivAt.comp p
        ((hS i p).hasFDerivAt.hasMFDerivAt)).mfderiv
    exact DFunLike.congr_fun h v
  -- the zeros are off the open tubes
  have hC : ∀ j t i (p : ℝ × ℂ), ‖p.2‖ < 1 → σ i p ≠ ψ (toSphereThree (C.curve j t)) :=
    fun j t i p hp e => by
    have h0 : differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (0, p.2) = 0 :=
      (hw i p hp).symm.trans (e ▸ hzero j t)
    have h1 := (bijective_differential (g.solid_localDiffeomorph i p) (by simp)).1
      (h0.trans (map_zero (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p)).symm)
    have h2 : p.2 = 0 := congrArg Prod.snd h1
    refine g.core_notMem i p.1 ⟨toSphereThree (C.curve j t), ?_, ?_⟩
    · exact fun ⟨y, hy, hye⟩ => hoff j t (toSphereThree_injective hye ▸ hy)
    · rw [← e]
      exact congrArg (σ i) (Prod.ext rfl h2)
  refine ⟨fun x => s x • w x, NonsingularVectorField.continuous_smul_family hwc hs,
    fun i p hp => ?_, fun i p hp => ?_, hoff, fun j t => ?_, fun q hq hqC => ?_, fun j t => ?_⟩
  · rw [hu i (p.1, squeeze (δ i) p.2) (hlt i _ hp), hchain, fderiv_squeezeFibre_fst,
      tubeSign_squeeze ((g.tubes.smooth i).differentiable (by simp) _) (hδ i)]
  · have hrad : fderiv ℝ (squeeze (δ i)) p.2 p.2 = (1 + ‖p.2‖ ^ 2)⁻¹ • squeeze (δ i) p.2 :=
      ((((OpenPartialHomeomorph.contDiff_univBall (n := ⊤)).differentiable (by simp))
        p.2).hasFDerivAt.comp_hasDerivAt_of_eq 1
          (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const p.2) (by simp)).unique
        (hasDerivAt_squeeze_smul (hδ i) p.2)
    show (s (σ i (p.1, squeeze (δ i) p.2)) • (w (σ i (p.1, squeeze (δ i) p.2)) :
      EuclideanSpace ℝ (Fin 3))) = _
    rw [hchain, fderiv_squeezeFibre_snd, hrad, hsval i p hp.le, hw i _ (hlt i _ hp)]
    exact ((differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) _).map_smul _ _).symm.trans (by simp)
  · show s _ • w _ = 0
    rw [hzero j t, smul_zero]
  · have h := hind q (fun i t e => hq i t (by simpa [squeeze_zero] using e)) hqC
    rw [LinearIndependent.pair_iff] at h ⊢
    intro a b hab
    obtain ⟨ha, hb⟩ := h a (b * s q) (by rw [mul_smul]; exact hab)
    exact ⟨ha, (mul_eq_zero.1 hb).resolve_right (hspos q).ne'⟩
  · obtain ⟨v, W, h1, h2, h3, h4⟩ := hidx j t
    have hcont : ContinuousAt (ψ ∘ toSphereThree) (C.curve j t) :=
      (g.exterior_localDiffeomorph _ fun ⟨x, hx, hxe⟩ =>
          hoff j t (toSphereThree_injective hxe ▸ hx)).contMDiffAt.continuousAt.comp
        continuous_toSphereThree.continuousAt
    refine ⟨v, fun y => (1 / 2 : ℝ) • W y, h1, ?_, h3.const_smul (1 / 2 : ℝ), fun a b hab => ?_⟩
    · filter_upwards [h2, hcont.eventually (hshalf _ (hC j t))] with y hy hy'
      rw [map_smul, hy]
      show (1 / 2 : ℝ) • (w _ : EuclideanSpace ℝ (Fin 3)) =
        s (ψ (toSphereThree y)) • (w _ : EuclideanSpace ℝ (Fin 3))
      rw [show s (ψ (toSphereThree y)) = 1 / 2 from hy']
    · rw [show fderiv ℝ (fun y => (1 / 2 : ℝ) • W y) (C.curve j t) = (1 / 2 : ℝ) •
        fderiv ℝ W (C.curve j t) from fderiv_fun_const_smul h3 _]
      have := h4 a b hab
      simp only [smul_apply, tripleProduct, Matrix.det_fin_three] at this ⊢
      simp at this ⊢
      linarith

/-- Squeezing the tubes keeps the charges. -/
theorem HasCharge.shrink [ConnectedSpace M] {u : NonsingularVectorField 3 M}
    {k : Fin L.numComponents → ℤ} (hk : L.HasCharge o τ ψ σ u k)
    {δ : Fin L.numComponents → ℝ} (hδ : ∀ i, 0 < δ i) (hδ₁ : ∀ i, δ i ≤ 1) :
    L.HasCharge o (fun i p => τ i (p.1, squeeze (δ i) p.2)) ψ
      (fun i p => σ i (p.1, squeeze (δ i) p.2)) u k := by
  obtain ⟨g, v, w, C, hd, huv, hc, hk⟩ := hk
  obtain ⟨w', hc'⟩ := hc.exists_shrink g hδ hδ₁
  exact ⟨g.shrink hδ, v, w', C, hd, huv, hc', hk⟩

end Link

end Canon
