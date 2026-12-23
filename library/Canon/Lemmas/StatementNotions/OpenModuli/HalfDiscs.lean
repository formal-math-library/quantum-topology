/-
Squeezing half discs at the boundary of a surface.
-/
import Canon.Lemmas.Manifold.DiscreteCopies
import Canon.Lemmas.Manifold.HalfSpaceModelMap
import Canon.Lemmas.StatementNotions.OpenModuli.BijectiveFamily
import Canon.Lemmas.StatementNotions.OpenModuli.LoopsRelative

/-!
# Squeezing half discs

The half discs of a given radius in disjoint half plane charts of a surface can be squeezed, inside
themselves, into every neighbourhood of their centres.

## Main results

* `StatementNotions.OpenModuli.isSqueezable_halfDiscs`.
-/

open Set Filter Topology Function Manifold
open StableMappingClass.EarleEells
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace StatementNotions.OpenModuli

section Plane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The vectors of norm at most `r` are multiplied by a given small number, along their rays. -/
theorem exists_radial_move (r : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ f : Move 𝓘(ℝ, E) ℝ E, (∀ x, f.toFun (0, x) = x) ∧
      (∀ t x, ∃ m ∈ Ioc (0 : ℝ) 1, f.toFun (t, x) = m • x) ∧
      ∀ x, ‖x‖ ≤ r → f.toFun (1, x) = ε • x := by
  set a : ℝ → ℝ := fun t => Real.smoothTransition t * (1 - ε)
  set χ : ℝ → ℝ := fun s => Real.smoothTransition (r ^ 2 + 1 - s)
  have ha : ∀ t, 0 ≤ a t ∧ a t < 1 := fun t => by
    have h1 := Real.smoothTransition.nonneg t
    have h2 := Real.smoothTransition.le_one t
    constructor <;> simp only [a] <;> nlinarith
  have hχ : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχm : Antitone χ := fun s s' h =>
    Real.smoothTransition.monotone (by linarith)
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hm : ∀ t s, 0 < 1 - a t * χ s := fun t s => by
    nlinarith [(ha t).1, (ha t).2, (hχ s).1, (hχ s).2]
  have hnorm : ∀ t (x : E), ‖(1 - a t * χ (‖x‖ ^ 2)) • x‖ = (1 - a t * χ (‖x‖ ^ 2)) * ‖x‖ :=
    fun t x => by rw [norm_smul, Real.norm_of_nonneg (hm t _).le]
  have hmono : ∀ t, StrictMonoOn (fun ρ : ℝ => (1 - a t * χ (ρ ^ 2)) * ρ) (Ici 0) := by
    intro t ρ hρ ρ' hρ' h
    have h1 : χ (ρ' ^ 2) ≤ χ (ρ ^ 2) := hχm (pow_le_pow_left₀ hρ h.le 2)
    have h2 := mul_le_mul_of_nonneg_left h1 (ha t).1
    have h3 := hm t (ρ' ^ 2)
    simp only
    nlinarith [mul_lt_mul_of_pos_left h h3, show (0 : ℝ) ≤ ρ from hρ]
  have hks : ContDiff ℝ ∞ fun q : ℝ × E => (1 - a q.1 * χ (‖q.2‖ ^ 2)) • q.2 :=
    (contDiff_const.sub (((Real.smoothTransition.contDiff.mul contDiff_const).comp
      contDiff_fst).mul (hχs.comp (contDiff_snd.norm_sq ℝ)))).smul contDiff_snd
  have hout : ∀ t (x : E), x ∉ Metric.closedBall (0 : E) (|r| + 1) →
      (1 - a t * χ (‖x‖ ^ 2)) • x = x := fun t x hx => by
    have h1 : |r| + 1 < ‖x‖ := by simpa using hx
    have h2 : χ (‖x‖ ^ 2) = 0 := Real.smoothTransition.zero_of_nonpos (by
      nlinarith [abs_nonneg r, sq_abs r])
    simp [h2]
  have hbij : ∀ t, Bijective fun x : E => (1 - a t * χ (‖x‖ ^ 2)) • x := fun t => by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · have h1 : ‖x‖ = ‖y‖ := (hmono t).injOn (norm_nonneg x) (norm_nonneg y) (by
        simpa only [hnorm] using congrArg norm h)
      simp only [h1] at h
      exact smul_right_injective E (hm t _).ne' h
    · rcases eq_or_ne y 0 with rfl | hy
      · exact ⟨0, smul_zero _⟩
      have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
      have hc : Continuous fun ρ : ℝ => (1 - a t * χ (ρ ^ 2)) * ρ :=
        (continuous_const.sub (continuous_const.mul
          (hχs.continuous.comp (continuous_pow 2)))).mul continuous_id
      have h1 : 0 < 1 - a t := by linarith [(ha t).2]
      obtain ⟨ρ, hρ, h⟩ : ‖y‖ ∈ (fun ρ : ℝ => (1 - a t * χ (ρ ^ 2)) * ρ) ''
          Icc 0 (‖y‖ / (1 - a t)) := by
        refine intermediate_value_Icc (by positivity) hc.continuousOn ⟨by simp, ?_⟩
        have h2 : 1 - a t ≤ 1 - a t * χ ((‖y‖ / (1 - a t)) ^ 2) := by
          nlinarith [(ha t).1, (hχ ((‖y‖ / (1 - a t)) ^ 2)).2]
        calc ‖y‖ = (1 - a t) * (‖y‖ / (1 - a t)) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
      refine ⟨(ρ / ‖y‖) • y, ?_⟩
      have h3 : ‖(ρ / ‖y‖) • y‖ = ρ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ.1 hy0.le), div_mul_cancel₀ _ hy0.ne']
      simp only [h3, smul_smul]
      rw [← mul_div_assoc]
      simp only at h
      rw [h, div_self hy0.ne', one_smul]
  have hder : ∀ t (x : E), Injective (fderiv ℝ (fun y : E => (1 - a t * χ (‖y‖ ^ 2)) • y) x) :=
    fun t x => by
    have h1 : HasFDerivAt (fun y : E => χ (‖y‖ ^ 2))
        (deriv χ (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
      (hχs.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have h2 : HasFDerivAt (fun y : E => (1 - a t * χ (‖y‖ ^ 2)) • y) _ x :=
      ((h1.const_mul (a t)).const_sub 1).smul (hasFDerivAt_id x)
    rw [h2.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h3 := congrArg (fun w => ⟪w, v⟫_ℝ) hv
    simp [inner_add_left, real_inner_smul_left] at h3
    have h4 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (ha t).1
      (hχm.deriv_nonpos (x := ‖x‖ ^ 2))) (sq_nonneg ⟪x, v⟫_ℝ)
    by_contra hv0
    nlinarith [mul_pos (hm t (‖x‖ ^ 2)) (pow_pos (norm_pos_iff.2 hv0) 2)]
  obtain ⟨f, hf⟩ := exists_move_of_bijective (I := 𝓘(ℝ, E)) (M := E) (Q := ℝ) (by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hks.contMDiff) (isCompact_closedBall _ _) hout hbij fun t x => by
      rw [mfderiv_eq_fderiv]
      exact hder t x
  refine ⟨f, fun x => ?_, fun t x => ⟨_, ⟨hm t (‖x‖ ^ 2), ?_⟩, congrFun hf (t, x)⟩, fun x hx => ?_⟩
  · rw [hf]
    simp [a, Real.smoothTransition.zero_of_nonpos]
  · nlinarith [(ha t).1, (hχ (‖x‖ ^ 2)).1, mul_nonneg (ha t).1 (hχ (‖x‖ ^ 2)).1]
  · rw [hf]
    have h1 : χ (‖x‖ ^ 2) = 1 := Real.smoothTransition.one_of_one_le (by
      nlinarith [norm_nonneg x, pow_le_pow_left₀ (norm_nonneg x) hx 2])
    simp [h1, a, Real.smoothTransition.one_of_one_le]

end Plane

/-- A move of the plane along the rays of the origin restricts to the half plane. -/
theorem exists_halfPlane_move {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : Move 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) P (EuclideanSpace ℝ (Fin 2)))
    (hf : ∀ p x, ∃ m : ℝ, 0 < m ∧ f.toFun (p, x) = m • x) :
    ∃ g : Move (𝓡∂ 2) P (EuclideanHalfSpace 2), ∀ p y, (g.toFun (p, y)).1 = f.toFun (p, y.1) := by
  have hf' : ∀ p x, ∃ m : ℝ, 0 < m ∧ f.invFun (p, x) = m • x := fun p x => by
    obtain ⟨m, hm, h⟩ := hf p (f.invFun (p, x))
    rw [f.right_inv] at h
    exact ⟨m⁻¹, inv_pos.2 hm, by rw [eq_inv_smul_iff₀ hm.ne', ← h]⟩
  have hk : ∀ k : P × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ p x, ∃ m : ℝ, 0 < m ∧ k (p, x) = m • x) → ∀ q : P × EuclideanHalfSpace 2,
      0 ≤ k (q.1, q.2.1) 0 := fun k hk q => by
    obtain ⟨m, hm, h⟩ := hk q.1 q.2.1
    rw [h]
    exact mul_nonneg hm.le q.2.2
  have hs : ∀ (k : P × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (h : ∀ q : P × EuclideanHalfSpace 2, 0 ≤ k (q.1, q.2.1) 0),
      ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ k →
      ContMDiff (M' := EuclideanHalfSpace 2) (𝓘(ℝ, P).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
        fun q : P × EuclideanHalfSpace 2 => ⟨k (q.1, q.2.1), h q⟩ := fun k h hks =>
    (HalfSpace.contMDiff_symm_comp (hks.comp (contMDiff_fst.prodMk
      ((𝓡∂ 2).contMDiff.comp contMDiff_snd))) h).congr
        fun q => Subtype.ext (HalfSpace.val_symm (h q)).symm
  obtain ⟨K, hK, hfK⟩ := f.exists_support
  have hemb : IsClosedEmbedding (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).isClosedEmbedding_subtypeVal
  exact ⟨
    { toFun := fun q => ⟨f.toFun (q.1, q.2.1), hk _ hf q⟩
      invFun := fun q => ⟨f.invFun (q.1, q.2.1), hk _ hf' q⟩
      contMDiff_toFun := hs _ _ f.contMDiff_toFun
      contMDiff_invFun := hs _ _ f.contMDiff_invFun
      left_inv := fun p x => Subtype.ext (f.left_inv p x.1)
      right_inv := fun p x => Subtype.ext (f.right_inv p x.1)
      exists_support := ⟨Subtype.val ⁻¹' K, hemb.isCompact_preimage hK,
        fun p x hx => Subtype.ext (hfK p x.1 hx)⟩ }, fun _ _ => rfl⟩

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {ι : Type} [Finite ι] {c : ι → EuclideanHalfSpace 2 → S}

/-- **Half discs can be squeezed into every neighbourhood of their centres.** -/
theorem isSqueezable_halfDiscs (hc : ∀ i, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (c i))
    (hinj : ∀ i, Injective (c i)) (hdisj : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    {r : ℝ} (hr : 0 < r) :
    IsSqueezable (⋃ i, c i '' {y | ‖y.1‖ < r}) (range fun i => c i ((𝓡∂ 2).symm 0)) where
  mem_nhds := by
    rintro _ ⟨i, rfl⟩
    refine mem_of_superset ?_ (subset_iUnion _ i)
    refine (hc i).isLocalHomeomorph.isOpenMap.image_mem_nhds
      ((isOpen_lt continuous_subtype_val.norm continuous_const).mem_nhds ?_)
    show ‖((𝓡∂ 2).symm 0).1‖ < r
    rwa [HalfSpace.val_symm (by simp), norm_zero]
  exists_move U hU hXU := by
    let _ : TopologicalSpace ι := ⊥
    have : DiscreteTopology ι := ⟨rfl⟩
    let _ := copiesChartedSpace ι (EuclideanHalfSpace 2) (EuclideanHalfSpace 2)
    obtain ⟨δ, hδ, hδU⟩ : ∃ δ > 0, ∀ i (y : EuclideanHalfSpace 2), ‖y.1‖ < δ → c i y ∈ U := by
      have h : ∀ i, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ y : EuclideanHalfSpace 2, ‖y.1‖ < δ → c i y ∈ U := by
        intro i
        obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1
          (((hc i).contMDiff.continuous.comp (𝓡∂ 2).continuous_symm).continuousAt.preimage_mem_nhds
            (hU.mem_nhds (hXU (mem_range_self i))))
        filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds hδ)] with δ' hδ' y hy
        have h1 := hb (mem_ball_zero_iff.2 (hy.trans_le hδ'))
        rwa [mem_preimage, comp_apply, show (𝓡∂ 2).symm y.1 = y from (𝓡∂ 2).left_inv y] at h1
      obtain ⟨δ, h1, h2⟩ := ((eventually_all.2 h).and self_mem_nhdsWithin).exists
      exact ⟨δ, h2, h1⟩
    obtain ⟨f, hf0, hf, hf1⟩ := exists_radial_move (E := EuclideanSpace ℝ (Fin 2)) r
      (ε := min 1 (δ / r)) (lt_min one_pos (by positivity)) (min_le_left _ _)
    obtain ⟨g, hg⟩ := exists_halfPlane_move f fun p x =>
      let ⟨m, hm, h⟩ := hf p x
      ⟨m, hm.1, h⟩
    obtain ⟨K, hK, hgK⟩ := g.exists_support
    have hev : ∀ p : ι × EuclideanHalfSpace 2, ∀ᶠ q : ι × EuclideanHalfSpace 2 in 𝓝 p,
        q.1 = p.1 := fun p =>
      continuous_fst.continuousAt.eventually_mem ((isOpen_discrete {p.1}).mem_nhds rfl)
    have hs : ∀ k : ℝ × EuclideanHalfSpace 2 → EuclideanHalfSpace 2,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ k → ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
          fun q : ℝ × (ι × EuclideanHalfSpace 2) => (q.2.1, k (q.1, q.2.2)) := fun k hk q =>
      (((contMDiff_copy q.2.1).comp (hk.comp (contMDiff_fst.prodMk
        (contMDiff_snd_copies.comp contMDiff_snd)))) q).congr_of_eventuallyEq
          ((continuous_snd.continuousAt.eventually (hev q.2)).mono fun q' hq' => Prod.ext hq' rfl)
    let h : Move (𝓡∂ 2) ℝ (ι × EuclideanHalfSpace 2) :=
      { toFun := fun q => (q.2.1, g.toFun (q.1, q.2.2))
        invFun := fun q => (q.2.1, g.invFun (q.1, q.2.2))
        contMDiff_toFun := hs _ g.contMDiff_toFun
        contMDiff_invFun := hs _ g.contMDiff_invFun
        left_inv := fun p x => Prod.ext rfl (g.left_inv p x.2)
        right_inv := fun p x => Prod.ext rfl (g.right_inv p x.2)
        exists_support := ⟨univ ×ˢ K, isCompact_univ.prod hK, fun p x hx =>
          Prod.ext rfl (hgK p x.2 fun h => hx ⟨mem_univ _, h⟩)⟩ }
    have hci : Injective fun p : ι × EuclideanHalfSpace 2 => c p.1 p.2 := by
      rintro ⟨i, y⟩ ⟨j, z⟩ h
      obtain rfl | hij := eq_or_ne i j
      · exact congrArg _ (hinj i h)
      · exact absurd ⟨z, h.symm⟩ (disjoint_left.1 (hdisj hij) ⟨y, rfl⟩)
    have hcl : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun p : ι × EuclideanHalfSpace 2 => c p.1 p.2 :=
      fun p => isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_snd_copies p) (hc p.1 p.2))
        ((hev p).mono fun q hq => by simp [hq])
    obtain ⟨ψ, hψ, hψ', -⟩ := Move.exists_implant (I := 𝓡∂ 2) hci hcl h
    have hψc : ∀ t i y, ψ.toFun (t, c i y) = c i (g.toFun (t, y)) := fun t i y => hψ t (i, y)
    refine ⟨ψ, fun x => ?_, ?_, ?_⟩
    · by_cases hx : x ∈ range fun p : ι × EuclideanHalfSpace 2 => c p.1 p.2
      · obtain ⟨⟨i, y⟩, rfl⟩ := hx
        rw [hψc, show g.toFun (0, y) = y from Subtype.ext ((hg 0 y).trans (hf0 _))]
      · exact hψ' 0 x hx
    · intro t ht x hx
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨m, hm, h⟩ := hf t y.1
      refine mem_iUnion.2 ⟨i, g.toFun (t, y), ?_, (hψc t i y).symm⟩
      show ‖(g.toFun (t, y)).1‖ < r
      rw [hg, h, norm_smul, Real.norm_of_nonneg hm.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hm.2).trans_lt hy
    · intro x hx
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
      rw [hψc]
      refine hδU i _ ?_
      rw [hg, hf1 _ (le_of_lt hy), norm_smul, Real.norm_of_nonneg (by positivity)]
      calc min 1 (δ / r) * ‖y.1‖ ≤ δ / r * ‖y.1‖ := by gcongr; exact min_le_right _ _
        _ < δ / r * r := by gcongr; exact hy
        _ = δ := by field_simp

end StatementNotions.OpenModuli
