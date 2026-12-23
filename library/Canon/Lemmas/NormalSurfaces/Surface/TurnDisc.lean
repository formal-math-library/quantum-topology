/-
Maps of a disc from a time and a turning.
-/
import Canon.Lemmas.NormalSurfaces.Surface.Corner

/-!
# Discs from turnings

A map of a time and a turning of period `k` that is constant at time zero gives a map of a disc.
Where such a map is injective it gives a chart at the centre, and where it identifies conjugate
points only, the centre is a boundary point.

## Main definitions

* `NormalSurfaces.turnDisc`: the map of the disc.

## Main results

* `NormalSurfaces.continuousOn_turnDisc`, `NormalSurfaces.exists_chart_of_injOn_closedBall`,
  `NormalSurfaces.mem_boundary_of_foldedDisc`.
-/

open Set Metric Topology Surface Complex
open scoped Real ComplexConjugate

namespace NormalSurfaces

variable {Y : Type} {k : ℕ} {Φ : ℝ → ℝ → Y}

/-- The map of a disc whose value at a point is that at its norm and at its angle in `k`-ths of a
turn. -/
noncomputable def turnDisc (k : ℕ) (Φ : ℝ → ℝ → Y) (z : ℂ) : Y :=
  Φ ‖z‖ (k * z.arg / (2 * π))

/-- A point of a disc in polar form. -/
theorem norm_mul_rim_arg (hk : 0 < k) (x : ℂ) :
    (‖x‖ : ℂ) * rim k (k * x.arg / (2 * π)) = x := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [rim, show 2 * π * (k * x.arg / (2 * π)) / (k : ℝ) = x.arg by field_simp,
    Circle.coe_exp, norm_mul_exp_arg_mul_I]

/-- The value in polar form. -/
theorem turnDisc_smul_rim (hk : 0 < k) (hper : ∀ r φ, ∀ m : ℤ, Φ r (φ + m * k) = Φ r φ)
    (h0 : ∀ φ φ', Φ 0 φ = Φ 0 φ') {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) :
    turnDisc k Φ (r • rim k φ) = Φ r φ := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rcases hr.eq_or_lt with rfl | hr0
  · rw [zero_smul, turnDisc, norm_zero]
    exact h0 _ _
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, ((r : ℂ) * rim k φ).arg = 2 * π * φ / k + m * (2 * π) := by
      rw [arg_real_mul _ hr0]
      refine Circle.exp_eq_exp.1 ?_
      rw [rim, Circle.exp_arg]
    have hnorm : ‖r • rim k φ‖ = r := by
      rw [norm_smul, norm_rim, mul_one, Real.norm_of_nonneg hr]
    rw [turnDisc, hnorm, real_smul, hm,
      show (k : ℝ) * (2 * π * φ / k + m * (2 * π)) / (2 * π) = φ + m * k by field_simp, hper]

/-- A map symmetric in the turning is symmetric in the disc. -/
theorem turnDisc_conj (hper : ∀ r φ, ∀ m : ℤ, Φ r (φ + m * k) = Φ r φ) {z : ℂ}
    (hsym : ∀ φ, Φ ‖z‖ (-φ) = Φ ‖z‖ φ) : turnDisc k Φ (conj z) = turnDisc k Φ z := by
  simp only [turnDisc, Complex.norm_conj, Complex.arg_conj]
  split_ifs with h
  · rw [show (k : ℝ) * π / (2 * π) = -(k * z.arg / (2 * π)) + (1 : ℤ) * k by
      rw [h]; push_cast; field_simp; ring, hper, hsym]
  · rw [show (k : ℝ) * -z.arg / (2 * π) = -(k * z.arg / (2 * π)) by ring, hsym]

variable [TopologicalSpace Y]

/-- The map of the disc is continuous. -/
theorem continuousOn_turnDisc {ρ : ℝ} (hk : 0 < k)
    (hper : ∀ r φ, ∀ m : ℤ, Φ r (φ + m * k) = Φ r φ) (h0 : ∀ φ φ', Φ 0 φ = Φ 0 φ')
    (hc : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2) (Icc 0 ρ ×ˢ Icc (0 : ℝ) k)) :
    ContinuousOn (turnDisc k Φ) (closedBall 0 ρ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [continuousOn_iff_isClosed]
  intro C hC
  have hD : IsCompact (Icc (0 : ℝ) ρ ×ˢ Icc (0 : ℝ) k) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C', hC', he⟩ := (continuousOn_iff_isClosed.1 hc) C hC
  refine ⟨(fun p : ℝ × ℝ => p.1 • rim k p.2) '' (C' ∩ Icc (0 : ℝ) ρ ×ˢ Icc (0 : ℝ) k),
    ((hD.inter_left hC').image
      (continuous_fst.smul ((continuous_rim k).comp continuous_snd))).isClosed, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hzb⟩
    refine ⟨?_, hzb⟩
    obtain ⟨φ, hφ, hφz⟩ : ∃ φ ∈ Icc (0 : ℝ) k, ‖z‖ • rim k φ = z := by
      by_cases h0 : z = 0
      · exact ⟨0, ⟨le_rfl, hkR.le⟩, by simp [h0]⟩
      · obtain ⟨φ, hφ, hφz⟩ := exists_rim_eq hk.ne' (z := z / (‖z‖ : ℂ)) (by simp [h0])
        exact ⟨φ, ⟨hφ.1, hφ.2.le⟩, by rw [hφz, real_smul]; field_simp [norm_ne_zero_iff.2 h0]⟩
    have hp : (‖z‖, φ) ∈ Icc (0 : ℝ) ρ ×ˢ Icc (0 : ℝ) k :=
      ⟨⟨norm_nonneg z, mem_closedBall_zero_iff.1 hzb⟩, hφ⟩
    refine ⟨(‖z‖, φ), ⟨(he.subset ⟨?_, hp⟩).1, hp⟩, hφz⟩
    change Φ ‖z‖ φ ∈ C
    rw [← turnDisc_smul_rim hk hper h0 (norm_nonneg z) φ, hφz]
    exact hz
  · rintro ⟨⟨p, ⟨hpC, hp⟩, rfl⟩, hzb⟩
    refine ⟨?_, hzb⟩
    rw [mem_preimage, turnDisc_smul_rim hk hper h0 hp.1.1]
    exact (he.superset ⟨hpC, hp⟩).1

/-- Points of a disc with equal times and equal or opposite turnings are equal or conjugate. -/
theorem eq_or_eq_conj_of_turn_eq (hk : 0 < k) {z z' : ℂ} (hr : ‖z'‖ = ‖z‖) {m : ℤ} {b : Prop}
    (hm : k * z'.arg / (2 * π) = k * z.arg / (2 * π) + m * k ∨
      (b ∧ k * z'.arg / (2 * π) = -(k * z.arg / (2 * π)) + m * k)) :
    z' = z ∨ (b ∧ z' = conj z) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rcases hm with hm | ⟨hb, hm⟩
  · refine Or.inl ?_
    rw [← norm_mul_rim_arg hk z', hr, hm, rim_add_int_mul hk.ne', norm_mul_rim_arg hk]
  · refine Or.inr ⟨hb, ?_⟩
    rw [← norm_mul_rim_arg hk z', hr, hm, rim_add_int_mul hk.ne']
    conv_rhs => rw [← norm_mul_rim_arg hk z, map_mul, conj_ofReal]
    congr 1
    rw [rim, rim, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, mul_neg, neg_div]

omit [TopologicalSpace Y] in
/-- The image of a compact set, injective on it, of an open subset is open as soon as that of the
part inside an open ball is. -/
theorem isOpen_image_inter {Y : Type*} [TopologicalSpace Y] [T2Space Y] {F : ℂ → Y} {K W V : Set ℂ}
    (hK : IsCompact K) (hc : ContinuousOn F K) (hi : InjOn F K) (hW : IsOpen (F '' (K ∩ W)))
    (hV : IsOpen V) : IsOpen (F '' (K ∩ W ∩ V)) := by
  have h : F '' (K ∩ W ∩ V) = F '' (K ∩ W) \ F '' (K \ V) := by
    ext y
    constructor
    · rintro ⟨z, ⟨hz, hzV⟩, rfl⟩
      refine ⟨mem_image_of_mem _ hz, fun ⟨z', hz', he⟩ => hz'.2 ?_⟩
      rwa [hi hz'.1 hz.1 he]
    · rintro ⟨⟨z, hz, rfl⟩, hn⟩
      exact ⟨z, ⟨hz, by_contra fun hzV => hn ⟨z, ⟨hz.1, hzV⟩, rfl⟩⟩, rfl⟩
  rw [h]
  exact hW.sdiff (((hK.diff hV).image_of_continuousOn (hc.mono sdiff_subset)).isClosed)

/-- An injective map of a disc with open image of the inside is a chart at the centre. -/
theorem exists_chart_of_injOn_closedBall [T2Space Y] {F : ℂ → Y} {ρ : ℝ}
    (hFc : ContinuousOn F (closedBall 0 ρ))
    (hi : InjOn F (closedBall 0 ρ)) (hN : IsOpen (F '' ball 0 ρ)) :
    ∃ Φ : OpenPartialHomeomorph ℂ Y, Φ.source = ball 0 ρ ∧ Φ 0 = F 0 := by
  have hmap : IsOpenMap ((ball (0 : ℂ) ρ).domRestrict F) := fun U hU => by
    rw [domRestrict_eq, image_comp]
    have hV := isOpen_ball.isOpenMap_subtype_val _ hU
    have h := isOpen_image_inter (W := ball 0 ρ) (isCompact_closedBall 0 ρ) hFc hi
      (by rwa [inter_eq_right.2 ball_subset_closedBall]) hV
    rwa [inter_eq_right.2 ball_subset_closedBall,
      inter_eq_right.2 (Subtype.coe_image_subset _ _)] at h
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hi.mono ball_subset_closedBall).toPartialEquiv (hFc.mono ball_subset_closedBall) hmap
    isOpen_ball, rfl, rfl⟩

/-- **The centre of a folded disc is a boundary point**: the map identifies conjugate points and
no others. -/
theorem mem_boundary_of_foldedDisc [T2Space Y] {F : ℂ → Y} {ρ : ℝ} (hρ : 0 < ρ)
    (hFc : ContinuousOn F (closedBall 0 ρ))
    (hinj : ∀ z ∈ closedBall (0 : ℂ) ρ, ∀ z' ∈ closedBall (0 : ℂ) ρ, F z' = F z →
      z' = z ∨ z' = conj z)
    (hsym : ∀ z ∈ closedBall (0 : ℂ) ρ, F (conj z) = F z) (hN : IsOpen (F '' ball 0 ρ)) :
    F 0 ∈ TopManifold.boundary 2 Y := by
  set K : Set ℂ := closedBall 0 ρ ∩ {z | 0 ≤ z.im}
  have hK : IsCompact K :=
    (isCompact_closedBall 0 ρ).inter_right (isClosed_le continuous_const continuous_im)
  have hKi : InjOn F K := fun z hz z' hz' h => by
    rcases hinj z' hz'.1 z hz.1 h with h' | h'
    · exact h'
    · have h1 : (0 : ℝ) ≤ z.im := hz.2
      have h2 : (0 : ℝ) ≤ z'.im := hz'.2
      have h3 : z.im = -z'.im := by rw [h', conj_im]
      refine h'.trans (Complex.ext (by simp) ?_)
      rw [conj_im]
      linarith
  have hKW : IsOpen (F '' (K ∩ ball 0 ρ)) := by
    convert hN using 1
    refine Subset.antisymm (image_mono inter_subset_right) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz' := ball_subset_closedBall hz
    rcases le_total 0 z.im with h | h
    · exact ⟨z, ⟨⟨hz', h⟩, hz⟩, rfl⟩
    · refine ⟨conj z, ⟨⟨?_, by simpa using h⟩, ?_⟩, hsym z hz'⟩
      · simpa using hz'
      · simpa using hz
  let c : EuclideanHalfSpace 2 → ℂ := fun y => Complex.equivRealProdCLM.symm (y.1 1, y.1 0)
  have hcc : Continuous c := Complex.equivRealProdCLM.symm.continuous.comp
    (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).prodMk
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val))
  have hci : Function.Injective c := fun y y' h => by
    refine EuclideanHalfSpace.ext y y' ?_
    ext j
    fin_cases j
    · exact congrArg Complex.im h
    · exact congrArg Complex.re h
  have hcK : ∀ y, c y ∈ ball (0 : ℂ) ρ → c y ∈ K := fun y hy => ⟨ball_subset_closedBall hy, y.2⟩
  set W : Set (EuclideanHalfSpace 2) := c ⁻¹' ball 0 ρ
  have hWo : IsOpen W := isOpen_ball.preimage hcc
  have hcinj : InjOn (F ∘ c) W := fun y hy y' hy' h => hci (hKi (hcK y hy) (hcK y' hy') h)
  have hmap : IsOpenMap (W.domRestrict (F ∘ c)) := fun U hU => by
    obtain ⟨V₀, hV₀, hV⟩ := isOpen_induced_iff.1 (hWo.isOpenMap_subtype_val _ hU)
    let d : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => !₂[z.im, z.re]
    have hd : ∀ y, d (c y) = y.1 := fun y => by
      ext j
      fin_cases j <;> rfl
    have hdc : Continuous d := (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop)
    have himg : W.domRestrict (F ∘ c) '' U = F '' (K ∩ ball 0 ρ ∩ d ⁻¹' V₀) := by
      rw [domRestrict_eq, image_comp, image_comp, ← hV]
      ext y
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        have huW : u ∈ W := by
          obtain ⟨u', -, rfl⟩ := hV.subset hu
          exact u'.2
        exact ⟨c u, ⟨⟨hcK u huW, huW⟩, by rw [mem_preimage, hd]; exact hu⟩, rfl⟩
      · rintro ⟨z, ⟨⟨hzK, -⟩, hzV⟩, rfl⟩
        exact ⟨_, ⟨⟨d z, by simpa [d] using hzK.2⟩, hzV, rfl⟩,
          congrArg F (Complex.ext rfl rfl)⟩
    rw [himg]
    exact isOpen_image_inter hK (hFc.mono inter_subset_left) hKi hKW (hV₀.preimage hdc)
  let Ψ := OpenPartialHomeomorph.ofContinuousOpenRestrict hcinj.toPartialEquiv
    (hFc.comp hcc.continuousOn fun y hy => ball_subset_closedBall hy) hmap hWo
  have hc0 : c 0 = 0 := Complex.ext rfl rfl
  have h0W : (0 : EuclideanHalfSpace 2) ∈ W := by simp [W, hc0, hρ]
  have hΨ0 : Ψ 0 = F 0 := congrArg F hc0
  refine ⟨Ψ.symm, ?_, ?_⟩
  · exact ⟨0, h0W, hΨ0⟩
  · rw [← hΨ0, Ψ.left_inv h0W]
    rfl

end NormalSurfaces
