/-
The walls behind the edges of a holomorphic disc come to rest at the ends.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeEnds

/-!
# The walls behind the edges come to rest

Behind its edges the surface of a holomorphic disc belongs to a wide strip with walls. They come to
rest at the ends of the disc. The limits are the same for all discs with the same field and with the
same limits of their lines.

## Main results

* `SeibergWitten.HeegaardPlug.exists_wallLimit`: the limits of the walls along the lines.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_edgeWall`: **the walls behind an edge come to
  rest**.
-/

open Complex Filter Set Topology
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Lines

variable {σ K κ ℓ η μ d D ς c : ℝ} {ν : ℂ × ℝ → ℂ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ}
  {V : ℝ × ℂ × ℝ → ℂ × ℝ}

/-- The second component of the vector of a guide: `p` consists of the place, of the point and of
the derivative of the curve. -/
private def vectorPart (σ : ℝ) (ν : ℂ × ℝ → ℂ) (p : ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ)) : ℝ :=
  let n := ν (p.2.1, p.1)
  let v : ℂ × ℝ := (p.2.2 (0, 1) + σ * quarterTurn n (p.2.2 (1, 0)),
    1 - σ * (conj (p.2.2 (1, 0)) * p.2.2 (0, 1)).im)
  (√(turnSq n v))⁻¹ * v.2

private theorem contDiffAt_vectorPart (σ : ℝ) {p : ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ)}
    (hν : ContDiffAt ℝ ∞ ν (p.2.1, p.1)) (hν0 : 0 < (ν (p.2.1, p.1)).im) (hp : p.2.2 (1, 0) = 0) :
    ContDiffAt ℝ ∞ (vectorPart σ ν) p ∧ 0 < vectorPart σ ν p := by
  let n (p : ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ)) : ℂ := ν (p.2.1, p.1)
  let v (p : ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ)) : ℂ × ℝ :=
    (p.2.2 (0, 1) + σ * quarterTurn (n p) (p.2.2 (1, 0)),
      1 - σ * (conj (p.2.2 (1, 0)) * p.2.2 (0, 1)).im)
  have h1 : ContDiffAt ℝ ∞ n p := hν.comp p (contDiffAt_snd.fst.prodMk contDiffAt_fst)
  have h2 (y : ℝ × ℝ) : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ) => q.2.2 y) p :=
    contDiffAt_snd.snd.clm_apply contDiffAt_const
  have h3 : ContDiffAt ℝ ∞ v p :=
    ((h2 _).add (contDiffAt_const.mul ((contDiffAt_quarterTurn hν0.ne' _).comp p
      (h1.prodMk (h2 _))))).prodMk (contDiffAt_const.sub (contDiffAt_const.mul
        (imCLM.contDiff.contDiffAt.comp p ((conjCLE.contDiff.contDiffAt.comp p (h2 _)).mul
          (h2 _)))))
  have h4 : v p = (p.2.2 (0, 1), 1) := by simp [v, hp, quarterTurn]
  have h5 : 0 < turnSq (n p) (v p) := by
    have h6 : turnSq (n p) (p.2.2 (0, 1), 1) = (((n p).im * (p.2.2 (0, 1)).re -
        (n p).re * (p.2.2 (0, 1)).im) ^ 2 + (p.2.2 (0, 1)).im ^ 2) / (n p).im + 1 := by
      have h7 : (n p).im ≠ 0 := hν0.ne'
      simp [turnSq, quarterTurn]
      field_simp
      ring
    have h7 : 0 < (n p).im := hν0
    rw [h4, h6]
    positivity
  have h6 : ContDiffAt ℝ ∞ (fun p => turnSq (n p) (v p)) p :=
    .comp (g := fun p : ℂ × ℂ × ℝ => turnSq p.1 p.2) p (contDiffAt_turnSq hν0.ne' _) (h1.prodMk h3)
  refine ⟨((h6.sqrt h5.ne').inv (Real.sqrt_pos.2 h5).ne').mul h3.snd, ?_⟩
  change 0 < (√(turnSq (n p) (v p)))⁻¹ * (v p).2
  have h7 : (v p).2 = 1 := by rw [h4]
  rw [h7]
  positivity

private theorem IsGuide.guideField_eq (hξ : IsGuide σ K κ ℓ η μ d D ν h ξ V) {q : ℝ × ℝ}
    (hq : q.2 ∈ Ioo 0 D) :
    (guideField ξ (fun x => if x.2.2 ≤ 0 then (0, 1) else (√(turnSq (ν x.2) (V x)))⁻¹ • V x) q).2 =
      vectorPart σ ν (q.2, ξ q, fderiv ℝ ξ q) := by
  obtain ⟨k, hk, h1⟩ := hξ.exists_smul_eq q.1 q.2 hq
  have h2 := hξ.turnSq_eq_one q.1 q.2 hq
  simp only [guideField, if_neg (not_le.2 hq.1), vectorPart]
  rw [← h1, turnSq_smul, h2, Real.sqrt_one, mul_one, Real.sqrt_sq hk.le, inv_one, one_smul]
  exact (inv_mul_cancel_left₀ hk.ne' _).symm.trans (congrArg (k⁻¹ * ·) (congrArg Prod.snd h1))

/-- At the end of the lines behind an edge the wall does not depend on the lines. -/
theorem IsGuide.edgeMass_eq (hξ : IsGuide σ K κ ℓ η μ d D ν h ξ V) (hD : μ ≤ D) {z : ℂ}
    (hz : (edgeTime c z).2 ∈ Ioo (D - μ) D) :
    let V₁ (x : ℝ × ℂ × ℝ) : ℂ × ℝ :=
      if x.2.2 ≤ 0 then (0, 1) else (√(turnSq (ν x.2) (V x)))⁻¹ • V x
    edgeMass c d μ D ν ξ V₁ z = -(c / 2) * (stripRate ν (0, (edgeTime c z).2)).im ∧
      edgeShear c ν ξ z = -(c / 2) * (stripRate ν (0, (edgeTime c z).2)).re := by
  intro V₁
  have h1 {q : ℝ × ℝ} (hq : q.2 ∈ Ioo (D - μ) D) : ξ q = 0 :=
    hξ.curve_eq_zero q.1 q.2 (Ioo_subset_Ico_self hq)
  have h2 : (fun z => (guideField ξ V₁ (edgeTime c z)).2) =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [eventually_edgeTime_mem hz] with x hx
    have h3 : fderiv ℝ ξ (edgeTime c x) = 0 := by
      refine ((eventuallyEq_of_mem ((isOpen_Ioo.preimage continuous_snd).mem_nhds hx)
        fun q hq => h1 hq).fderiv_eq (f := fun _ => (0 : ℂ))).trans (fderiv_const_apply 0)
    rw [hξ.guideField_eq ⟨by linarith [hx.1], hx.2⟩, h3]
    simp [vectorPart, quarterTurn, turnSq]
  simp [edgeMass, edgeShear, h1 hz, h2.fderiv_eq]

/-- **The wall behind an edge comes to rest**, and its limit depends on the limits `L` of the lines
only. -/
theorem exists_wallLimit (σ : ℝ) (hμ : 0 < μ) (hD : μ * (d + 1) < D) (hc : 0 < c)
    {O : Set (ℂ × ℝ)} (hO : IsOpen O) (hν : ContDiffOn ℝ ∞ ν O) (hν0 : ∀ p ∈ O, 0 < (ν p).im)
    {L : ℝ → ℂ} (hL : ∀ t ∈ Ioo (-μ) D, (L t, t) ∈ O) :
    ∃ M N : ℝ → ℝ, ∀ {K κ ℓ η ς : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ} {V : ℝ × ℂ × ℝ → ℂ × ℝ}
      (_ : IsGuide σ K κ ℓ η μ d D ν h ξ V) (_ : 0 < κ) (_ : μ ≤ ℓ) (_ : ς = 1 ∨ ς = -1)
      (_ : ∀ t ∈ Ioo (-ℓ) D, Tendsto (fun s => ξ (ς * s, t)) atTop (𝓝 (L t))) {x : ℝ},
      -c * x ∈ Ioo (-μ) D →
      let V₁ (x : ℝ × ℂ × ℝ) : ℂ × ℝ :=
        if x.2.2 ≤ 0 then (0, 1) else (√(turnSq (ν x.2) (V x)))⁻¹ • V x
      let l : Filter ℂ := comap re (𝓝 x) ⊓ comap (fun z => ς * z.im) atTop
      Tendsto (edgeMass c d μ D ν ξ V₁) l (𝓝 (M x)) ∧ Tendsto (edgeShear c ν ξ) l (𝓝 (N x)) := by
  let L₁ (x : ℝ × ℝ) : ℂ := L x.2
  let p₀ (t : ℝ) : ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ) := (t, L t, fderiv ℝ L₁ (0, t))
  let r₀ (t : ℝ) : ℝ := fderiv ℝ (vectorPart σ ν) (p₀ t)
    (-c, fderiv ℝ L₁ (0, t) (0, -c), fderiv ℝ (fderiv ℝ L₁) (0, t) (0, -c))
  refine ⟨fun x => -(c / 2) * (stripRate ν (L (-c * x), -c * x)).im +
    Real.smoothTransition ((-c * x - D) / μ + d + 1) * (r₀ (-c * x) / vectorPart σ ν (p₀ (-c * x))),
    fun x => -(c / 2) * (stripRate ν (L (-c * x), -c * x)).re, ?_⟩
  intro K κ ℓ η ς h ξ V hξ hκ hμℓ hς hξL x hx V₁ l
  beta_reduce
  set t := -c * x with ht
  let l' : Filter (ℝ × ℝ) := comap Prod.snd (𝓝 t) ⊓ comap (fun q => ς * q.1) atTop
  have hre : Tendsto re l (𝓝 x) := tendsto_comap.mono_left inf_le_left
  have him : Tendsto (fun z => ς * z.im) l atTop := tendsto_comap.mono_left inf_le_right
  have hy2 : Tendsto (fun z => (edgeTime c z).2) l (𝓝 t) := hre.const_mul (-c)
  have hy : Tendsto (edgeTime c) l l' := tendsto_inf.2 ⟨tendsto_comap_iff.2 hy2,
    tendsto_comap_iff.2 ((him.const_mul_atTop hc).congr fun z => mul_left_comm _ _ _)⟩
  -- the lines and their derivatives
  have ht' : t ∈ Ioo (-ℓ) D := ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨L', hL'⟩ := hξ.exists_hasExpLimit hκ hς
  replace hL' := hL' _ subset_rfl
  have h1 (s : ℝ) (hs : s ∈ Ioo (-ℓ) D) : L' s = L s :=
    tendsto_nhds_unique (hL'.tendsto hκ hς hs) (hξL s hs)
  have h2 : (fun x : ℝ × ℝ => L' x.2) =ᶠ[𝓝 (0, t)] L₁ :=
    (continuousAt_snd.eventually (isOpen_Ioo.mem_nhds ht')).mono fun x hx => h1 _ hx
  have h3 : Tendsto ξ l' (𝓝 (L t)) := by
    rw [← h1 t ht']
    exact hL'.tendsto_nhds hκ hς isOpen_Ioo subset_rfl (isOpen_Ioo.mem_nhds ht')
  have h4 : Tendsto (fderiv ℝ ξ) l' (𝓝 (fderiv ℝ L₁ (0, t))) := by
    rw [← h2.fderiv_eq]
    exact (hL'.fderiv isOpen_Ioo subset_rfl).tendsto_nhds hκ hς isOpen_Ioo subset_rfl
      (isOpen_Ioo.mem_nhds ht')
  have h5 : Tendsto (fderiv ℝ (fderiv ℝ ξ)) l' (𝓝 (fderiv ℝ (fderiv ℝ L₁) (0, t))) := by
    rw [← h2.fderiv.fderiv_eq]
    exact ((hL'.fderiv isOpen_Ioo subset_rfl).fderiv isOpen_Ioo subset_rfl).tendsto_nhds hκ hς
      isOpen_Ioo subset_rfl (isOpen_Ioo.mem_nhds ht')
  have h6 : Tendsto (fun z => (ξ (edgeTime c z), (edgeTime c z).2)) l (𝓝 (L t, t)) :=
    (h3.comp hy).prodMk_nhds hy2
  have h7 : Tendsto (fun z => stripRate ν (ξ (edgeTime c z), (edgeTime c z).2)) l
      (𝓝 (stripRate ν (L t, t))) :=
    ((contDiffOn_stripRate hO hν hν0).continuousOn.continuousAt
      (hO.mem_nhds (hL t hx))).tendsto.comp h6
  refine ⟨(((continuous_im.tendsto _).comp h7).const_mul _).add ?_,
    ((continuous_re.tendsto _).comp h7).const_mul _⟩
  have h8 : Tendsto (fun z => Real.smoothTransition (((edgeTime c z).2 - D) / μ + d + 1)) l
      (𝓝 (Real.smoothTransition ((t - D) / μ + d + 1))) :=
    (Real.smoothTransition.continuous.tendsto _).comp
      ((((hy2.sub_const D).div_const μ).add_const d).add_const 1)
  -- where the second term is zero
  rcases lt_or_ge t (D - μ * (d + 1)) with h0 | h0
  · have h9 {s : ℝ} (hs : s < D - μ * (d + 1)) :
        Real.smoothTransition ((s - D) / μ + d + 1) = 0 := by
      refine Real.smoothTransition.zero_of_nonpos ?_
      rw [add_assoc, ← le_neg_iff_add_nonpos_right, div_le_iff₀ hμ]
      linarith
    rw [h9 h0, zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hy2.eventually (isOpen_Iio.mem_nhds h0)] with z hz
    rw [h9 hz, zero_mul]
  have ht0 : 0 < t := by linarith
  -- the vector of the guide
  let p (q : ℝ × ℝ) : ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ) := (q.2, ξ q, fderiv ℝ ξ q)
  have hL0 : fderiv ℝ L₁ (0, t) (1, 0) = 0 := by
    have h9 : HasFDerivAt L₁ (fderiv ℝ L₁ (0, t)) (0, t) := by
      refine (ContDiffAt.differentiableAt (n := ∞) ?_ (by simp)).hasFDerivAt
      exact (hL'.contDiffOn_limit.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨mem_univ _, ht'⟩)).congr_of_eventuallyEq h2.symm
    have h10 := h9.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 t))
    exact h10.unique (hasDerivAt_const 0 (L t))
  obtain ⟨h9, h10⟩ := contDiffAt_vectorPart σ (p := p₀ t) (hν.contDiffAt (hO.mem_nhds (hL t hx)))
    (hν0 _ (hL t hx)) hL0
  have h11 : Tendsto (fun z => p (edgeTime c z)) l (𝓝 (p₀ t)) :=
    hy2.prodMk_nhds ((h3.comp hy).prodMk_nhds (h4.comp hy))
  have h12 (q : ℝ × ℝ) (hq : q.2 ∈ Ioo 0 D) : (guideField ξ V₁ q).2 = vectorPart σ ν (p q) :=
    hξ.guideField_eq hq
  -- its derivative
  have h13 : ∀ᶠ z in l, (guideField ξ V₁ (edgeTime c z)).2 = vectorPart σ ν (p (edgeTime c z)) ∧
      fderiv ℝ (fun z => (guideField ξ V₁ (edgeTime c z)).2) z 1 =
        fderiv ℝ (vectorPart σ ν) (p (edgeTime c z)) (-c, fderiv ℝ ξ (edgeTime c z) (0, -c),
          fderiv ℝ (fderiv ℝ ξ) (edgeTime c z) (0, -c)) := by
    filter_upwards [hy2.eventually (isOpen_Ioo.mem_nhds ⟨ht0, hx.2⟩),
      h11.eventually ((h9.of_le (m := 1) (mod_cast le_top)).eventually (by decide))] with z hz hz'
    refine ⟨h12 _ hz, ?_⟩
    have h13 : (fun z => (guideField ξ V₁ (edgeTime c z)).2) =ᶠ[𝓝 z]
        fun z => vectorPart σ ν (p (edgeTime c z)) :=
      (eventually_edgeTime_mem hz).mono fun w hw => h12 _ hw
    have h14 : ContDiffAt ℝ ∞ ξ (edgeTime c z) := hξ.contDiffOn_curve.contDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, by linarith [hz.1], hz.2⟩)
    have h15 := (h14.differentiableAt (by simp)).hasFDerivAt
    have h16 := ((h14.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have h17 := (hz'.differentiableAt (by simp)).hasFDerivAt.comp (edgeTime c z)
      (hasFDerivAt_snd.prodMk (h15.prodMk h16))
    rw [h13.fderiv_eq]
    have h18 := fderiv_comp_edgeTime (f := fun q => vectorPart σ ν (p q)) h17.differentiableAt 1
    rw [show edgeTime c 1 = (0, -c) by simp [edgeTime]] at h18
    exact h18.trans (congrArg (fun f => f (0, -c)) h17.fderiv)
  have h14 : Tendsto (fun z => fderiv ℝ (vectorPart σ ν) (p (edgeTime c z))
      (-c, fderiv ℝ ξ (edgeTime c z) (0, -c), fderiv ℝ (fderiv ℝ ξ) (edgeTime c z) (0, -c))) l
      (𝓝 (r₀ t)) := by
    have h15 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
        [NormedSpace ℝ F] {f : ℂ → E →L[ℝ] F} {f₀ : E →L[ℝ] F} {g : ℂ → E} {g₀ : E}
        (hf : Tendsto f l (𝓝 f₀)) (hg : Tendsto g l (𝓝 g₀)) :
        Tendsto (fun z => f z (g z)) l (𝓝 (f₀ g₀)) :=
      (isBoundedBilinearMap_apply.continuous.tendsto (f₀, g₀)).comp (hf.prodMk_nhds hg)
    exact h15 ((h9.fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp h11)
      (tendsto_const_nhds.prodMk_nhds ((h15 (h4.comp hy) tendsto_const_nhds).prodMk_nhds
        (h15 (h5.comp hy) tendsto_const_nhds)))
  refine h8.mul ((h14.div (h9.continuousAt.tendsto.comp h11) h10.ne').congr' ?_)
  filter_upwards [h13] with z hz
  rw [hz.1, hz.2]
  rfl

end Lines

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H H' : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t μ B : ℝ} {A : Set M}
  {q : ℂ → SymmetricProductSpace S g} {X : Fin g ⊕ Fin g → ℂ → ℂ}
  [RiemannSurface S] [Nonempty S] [MeasurableSpace M] [BorelSpace M]

/-- **The wall behind an edge comes to rest** at the ends of a disc. Its limit is the same for all
discs with the field `N` and the limits `Λ` of the lines. -/
theorem AlignedField.exists_edgeWall (N : AlignedField F A H' P ν ε δ μ B) (hμ : 0 < μ)
    (hε : ε < 1 / 2) {j : Fin g ⊕ Fin g} (hν : IsSqueeze w δ (P j) (ν j)) (Γ : EdgeAxis w d)
    (Λ : ℝ → ℂ) :
    ∃ m₀ s₀ : ℝ → ℝ, ∀ {H : Handle w d} {K κ ℓ l a₀ a₁ b₁ t : ℝ}
      {q : ℂ → SymmetricProductSpace S g} {X : Fin g ⊕ Fin g → ℂ → ℂ}
      (_ : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
      {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t} (_ : D.IsOver N) (_ : 8 * μ ≤ ℓ)
      {C x₀ x₁ : ℝ} {F₁ : ℂ → ℝ × M} {E k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : ℂ → ℂ}
      {S₀ : ℂ → ℂ →L[ℝ] ℂ} {B' : Set ℝ} {m c' : ℂ → ℝ}
      (_ : D.IsEdgeSheet Γ j C x₀ x₁ F₁ E k' n n' S₀ B' m c') {ς : ℝ} (_ : ς = 1 ∨ ς = -1)
      (_ : ∀ r ∈ Ioo (-ℓ) (N.delay j), Tendsto (fun s => D.curve j (ς * s, r)) atTop (𝓝 (Λ r)))
      {x : ℝ}, (edgeCoord (zeroSign j) x).re ∈ Ioo (x₁ - 8 * μ) (μ / (1 - 2 * ε)) →
      let f : Filter ℂ := comap re (𝓝 x) ⊓ comap (fun z => ς * z.im) atTop
      Tendsto m f (𝓝 (m₀ x)) ∧ Tendsto c' f (𝓝 (s₀ x)) := by
  have hc : 0 < 1 - 2 * ε := by linarith
  by_cases hΛ : ∀ r ∈ Ioo (-μ) (N.delay j), (Λ r, r) ∈ lineDomain δ μ (-δ) (N.delay j)
  swap
  · refine ⟨0, 0, fun {H K κ ℓ l a₀ a₁ b₁ t q X} h {D} hD hμℓ {C x₀ x₁ F₁ E k' n n' S₀ B' m c'} hS
      {ς} hς hL => absurd (fun r hr => ?_) hΛ⟩
    obtain ⟨rfl, rfl, rfl, rfl, hN⟩ := hD
    obtain rfl := eq_of_heq hN
    exact DiscSetting.limit_mem_lineDomain h _ hμℓ hr (hL r ⟨by linarith [hr.1], hr.2⟩)
  obtain ⟨hν, hν0⟩ := N.contDiffOn_turn hμ hν
  have hO : IsOpen ({z : ℂ | |z.im| < δ} ×ˢ (univ : Set ℝ)) :=
    (isOpen_lt (continuous_abs.comp continuous_im) continuous_const).prod isOpen_univ
  have him (r : ℝ) (hr : r ∈ Ioo (-μ) (N.delay j)) : |(Λ r).im| < δ := by
    have h1 := (hΛ r hr).2
    refine h1.trans_le (mul_exp_max_le ?_ hμ _)
    exact ((mul_pos_iff_of_pos_right (Real.exp_pos _)).1 ((abs_nonneg _).trans_lt h1)).le
  obtain ⟨m₀, s₀, key⟩ := exists_wallLimit (zeroSign j) (d := d) hμ
    (by linarith [N.lt_delay j] : μ * (d + 1) < N.delay j) hc hO hν (fun p hp => hν0 p hp.1)
    (L := Λ) fun r hr => ⟨him r hr, mem_univ _⟩
  let e (x : ℝ) : ℝ := (edgeCoord (zeroSign j) x).re
  let τ (x : ℝ) : ℝ := (N.delay j + (1 - 2 * ε) * e x) / μ
  refine ⟨fun x => if -(1 - 2 * ε) * e x < N.delay j then m₀ (e x) else
      (1 - 2 * ε) / μ * Γ.mass H' (τ x),
    fun x => if -(1 - 2 * ε) * e x < N.delay j then -zeroSign j * s₀ (e x) else
      -zeroSign j * ((1 - 2 * ε) / μ * Γ.shear H' (τ x)),
    fun {H K κ ℓ l a₀ a₁ b₁ t q X} h {D} hD hμℓ {C x₀ x₁ F₁ E k' n n' S₀ B' m c'} hS
    {ς} hς hL {x} hx => ?_⟩
  obtain ⟨rfl, rfl, rfl, rfl, hN⟩ := hD
  obtain rfl := eq_of_heq hN
  have hG := D.isDiscSection.isGuided.isGuide j
  intro f
  have hre : Tendsto re f (𝓝 x) := tendsto_comap.mono_left inf_le_left
  have he : Continuous e := by
    simp only [e, edgeCoord, ofReal_re]
    fun_prop
  have hre' : Tendsto (fun z : ℂ => e z.re) f (𝓝 (e x)) := (he.tendsto x).comp hre
  have hx' : e x ∈ Ioo (x₁ - 8 * D.μ) (ℓ / 4) := ⟨hx.1, hx.2.trans_le ((div_le_iff₀ hc).2 (by
      have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - 2 * ε by linarith [h.mem_Ioc.2])
        (show 0 ≤ ℓ / 4 by linarith [h.edge_mem_Ioc.1])
      linarith))⟩
  have hD (y : ℝ) : -(1 - 2 * ε) * y < D.field.delay j ↔ -D.field.delay j / (1 - 2 * ε) < y := by
    rw [neg_mul, neg_lt, div_lt_iff₀' hc]
  beta_reduce
  split_ifs with h1
  · -- the lines
    have h2 : Tendsto (edgeCoord (zeroSign j)) f
        (comap re (𝓝 (e x)) ⊓ comap (fun z => ς * z.im) atTop) :=
      tendsto_inf.2 ⟨tendsto_comap_iff.2 hre', tendsto_comap_iff.2
        (tendsto_comap.mono_left inf_le_right)⟩
    obtain ⟨h3, h4⟩ := key hG h.exponent_pos (by linarith) hς hL (x := e x) ⟨by
      have h5 := (lt_div_iff₀' hc).1 hx.2
      simp only [e]
      linarith, h1⟩
    have h5 : ∀ᶠ z in f, (edgeCoord (zeroSign j) z).re ∈
        Ioo (-D.field.delay j / (1 - 2 * ε)) (ℓ / 4) :=
      hre'.eventually (isOpen_Ioo.mem_nhds ⟨(hD _).1 h1, hx'.2⟩)
    exact ⟨(h3.comp h2).congr' (h5.mono fun z hz => (hS.line z hz).2.1.symm),
      ((h4.comp h2).const_mul _).congr' (h5.mono fun z hz => (hS.line z hz).2.2.1.symm)⟩
  · -- the axis
    rw [hD, not_lt] at h1
    have h2 : ∀ᶠ z in f, m z = m z.re ∧ c' z = c' z.re := by
      have h3 : Ioo (x₁ - 8 * D.μ) ((D.μ - D.field.delay j) / (1 - 2 * ε)) ∈ 𝓝 (e x) :=
        isOpen_Ioo.mem_nhds ⟨hx'.1, h1.trans_lt (by gcongr; linarith)⟩
      filter_upwards [hre'.eventually h3, hre'.eventually (isOpen_Ioo.mem_nhds hx')] with z hz hz'
      rcases le_or_gt (e z.re) (-D.field.delay j / (1 - 2 * ε)) with h4 | h4
      · obtain ⟨-, h5, h6, -⟩ := hS.axis z ⟨hz.1, h4⟩
        obtain ⟨-, h7, h8, -⟩ := hS.axis z.re ⟨hz.1, h4⟩
        exact ⟨h5.trans h7.symm, h6.trans h8.symm⟩
      · obtain ⟨-, h5, h6, -⟩ := hS.line z ⟨h4, hz'.2⟩
        obtain ⟨-, h7, h8, -⟩ := hS.line z.re ⟨h4, hz'.2⟩
        have h9 : -(1 - 2 * ε) * e z.re ∈ Ioo (D.field.delay j - D.μ) (D.field.delay j) :=
          ⟨by linarith [(lt_div_iff₀' hc).1 hz.2], (hD _).2 h4⟩
        have h10 : D.μ ≤ D.field.delay j := by
          linarith [D.field.lt_delay j, mul_pos D.pos (by linarith [h.two_lt] : 0 < d + 1)]
        obtain ⟨g1, g2⟩ := hG.edgeMass_eq (c := 1 - 2 * ε) h10 (z := edgeCoord (zeroSign j) z) h9
        obtain ⟨g3, g4⟩ := hG.edgeMass_eq (c := 1 - 2 * ε) h10
          (z := edgeCoord (zeroSign j) z.re) h9
        exact ⟨h5.trans (g1.trans (g3.symm.trans h7.symm)), h6.trans
          ((congrArg _ (g2.trans g4.symm)).trans h8.symm)⟩
    obtain ⟨-, h3, h4, -⟩ := hS.axis x ⟨hx'.1, h1⟩
    have h5 {m : ℂ → ℝ} (hm : ContDiffOn ℝ ∞ m (edgePart j (x₁ - 8 * D.μ) (ℓ / 4))) :
        Tendsto (fun z : ℂ => m z.re) f (𝓝 (m x)) := by
      have h6 : edgePart j (x₁ - 8 * D.μ) (ℓ / 4) ∈ 𝓝 (x : ℂ) :=
        (isOpen_Ioo.preimage (he.comp continuous_re)).mem_nhds hx'
      exact (hm.continuousOn.continuousAt h6).tendsto.comp
        ((continuous_ofReal.tendsto x).comp hre)
    rw [← h3, ← h4]
    exact ⟨(h5 hS.isWalled.contDiffOn_mass).congr' (h2.mono fun z hz => hz.1.symm),
      (h5 hS.isWalled.contDiffOn_shear).congr' (h2.mono fun z hz => hz.2.symm)⟩

end SeibergWitten.HeegaardPlug
