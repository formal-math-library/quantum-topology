/-
Relations of the degrees of fields from relations of their transition classes.
-/
import Canon.Lemmas.SeibergWitten.HalfClassFibre.SmoothLift
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# Transition classes

Let a closed three-manifold be the union of two closed sets, and let fields without zeros have
smooth lifts of length one near both.  The factors of the lifts are maps of the common part to
the circle.  If a combination of their classes is the sum of classes which extend over either
side, then, after smoothing the extensions and cutting off a logarithm, the monomial in the
factors is a product of functions of modulus one smooth near the two sides, so the same
combination of the degrees vanishes.

## Main results

* `SeibergWitten.spinorFactor_of_isSmoothLift`: the factor of two lifts.
* `SeibergWitten.exists_transition`: lifts and the map of the common part to the circle.
* `SeibergWitten.sum_zsmul_degree_eq_zero_of_mem`: the relation of the degrees.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Bruschlinsky PoleDegree EulerVect Matrix Manifold

noncomputable section

namespace SeibergWitten

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The factor of two smooth lifts of length one is smooth, of modulus one and carries the first
lift to the second. -/
theorem spinorFactor_of_isSmoothLift {N : M → Fin 3 → ℝ} (hN1 : ∀ x, N x ⬝ᵥ N x = 1)
    {U₁ U₂ : Set M} (hU₁ : IsOpen U₁) {s₁ s₂ : M → ℂ × ℂ}
    (h₁ : IsSmoothLift I U₁ N s₁) (h₂ : IsSmoothLift I U₂ N s₂)
    (l₁ : ∀ x ∈ U₁, IsSpinor (coordPair (N x)) (s₁ x) ∧ s₁ x ≠ 0)
    (l₂ : ∀ x ∈ U₂, IsSpinor (coordPair (N x)) (s₂ x) ∧ s₂ x ≠ 0) {x : M} (hx : x ∈ U₁ ∩ U₂) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => spinorFactor (s₁ y) (s₂ y)) x ∧
      Complex.normSq (spinorFactor (s₁ x) (s₂ x)) = 1 ∧
      s₂ x = (spinorFactor (s₁ x) (s₂ x) * (s₁ x).1, spinorFactor (s₁ x) (s₂ x) * (s₁ x).2) := by
  have hv : coordPair (N x) ≠ 0 := fun h => by
    have := len_coordPair (hN1 x)
    simp [h, len] at this
  have he := eq_spinorFactor hv (l₁ x hx.1).1 (l₁ x hx.1).2 (l₂ x hx.2).1
  refine ⟨?_, ?_, he⟩
  · have hev : (fun y => spinorFactor (s₁ y) (s₂ y)) =ᶠ[𝓝 x]
        fun y => conj (s₁ y).1 * (s₂ y).1 + conj (s₁ y).2 * (s₂ y).2 := by
      filter_upwards [hU₁.mem_nhds hx.1] with y hy
      rw [spinorFactor, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, (h₁ y hy).2.1,
        Complex.ofReal_one, div_one]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have hc : ContDiff ℝ ∞ fun q : (ℂ × ℂ) × (ℂ × ℂ) =>
        conj q.1.1 * q.2.1 + conj q.1.2 * q.2.2 :=
      ((Complex.conjCLE.contDiff.comp (contDiff_fst.comp contDiff_fst)).mul
        (contDiff_fst.comp contDiff_snd)).add
        ((Complex.conjCLE.contDiff.comp (contDiff_snd.comp contDiff_fst)).mul
          (contDiff_snd.comp contDiff_snd))
    exact hc.contDiffAt.comp_contMDiffAt ((h₁ x hx.1).1.prodMk_space (h₂ x hx.2).1)
  · have h := (h₂ x hx.2).2.1
    rwa [he, map_mul, map_mul, ← mul_add, (h₁ x hx.1).2.1, mul_one] at h

/-- The classes of monomials. -/
theorem cls_prod_zpow {X : Type*} [TopologicalSpace X] {ι : Type*} (J : Finset ι) (k : ι → ℤ)
    (c : ι → C(X, Circle)) :
    cls (∏ i ∈ J, c i ^ k i) = ∑ i ∈ J, k i • cls (c i) := by
  classical
  induction J using Finset.induction with
  | empty => simp
  | insert a J ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, cls_mul, cls_zsmul, ih]

variable [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- **Lifts near the two sides and the map of the common part to the circle.** -/
theorem exists_transition {H₁ H₂ : Set M} (h₁ : IsClosed H₁) (h₂ : IsClosed H₂)
    (hlift : ∀ n : M → ℝ × ℂ, Continuous n → (∀ q, n q ≠ 0) → ∀ K ∈ ({H₁, H₂} : Set (Set M)),
      ∃ s : M → ℂ × ℂ, ContinuousOn s K ∧ ∀ q ∈ K, IsSpinor (n q) (s q) ∧ s q ≠ 0)
    {N : M → Fin 3 → ℝ} (hN : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ N) (hN1 : ∀ x, N x ⬝ᵥ N x = 1) :
    ∃ (U₁ U₂ : Set M) (s₁ s₂ : M → ℂ × ℂ) (c : C(↥(H₁ ∩ H₂), Circle)),
      IsOpen U₁ ∧ IsOpen U₂ ∧ H₁ ⊆ U₁ ∧ H₂ ⊆ U₂ ∧ IsSmoothLift I U₁ N s₁ ∧
      IsSmoothLift I U₂ N s₂ ∧ (∀ x ∈ U₁, IsSpinor (coordPair (N x)) (s₁ x) ∧ s₁ x ≠ 0) ∧
      (∀ x ∈ U₂, IsSpinor (coordPair (N x)) (s₂ x) ∧ s₂ x ≠ 0) ∧
      ∀ x : ↥(H₁ ∩ H₂), (c x : ℂ) = spinorFactor (s₁ x) (s₂ x) := by
  have hn : Continuous fun x => coordPair (N x) := by
    have hc : ∀ i, Continuous fun x => N x i := fun i => (continuous_apply i).comp hN.continuous
    exact (hc 0).prodMk ((Complex.equivRealProdCLM.symm.continuous.comp
      ((hc 1).prodMk (hc 2))).congr fun x => by simp [Complex.equivRealProdCLM_symm_apply,
        Complex.ext_iff])
  have hn0 : ∀ x, coordPair (N x) ≠ 0 := fun x h => by
    have := len_coordPair (hN1 x)
    simp [h, len] at this
  obtain ⟨t₁, ht₁, ht₁'⟩ := hlift _ hn hn0 H₁ (Or.inl rfl)
  obtain ⟨t₂, ht₂, ht₂'⟩ := hlift _ hn hn0 H₂ (Or.inr rfl)
  obtain ⟨U₁, s₁, hU₁, hH₁, hs₁, l₁⟩ := exists_isSmoothLift hN hN1 h₁ ht₁ ht₁'
  obtain ⟨U₂, s₂, hU₂, hH₂, hs₂, l₂⟩ := exists_isSmoothLift hN hN1 h₂ ht₂ ht₂'
  have hg := fun x : ↥(H₁ ∩ H₂) =>
    spinorFactor_of_isSmoothLift hN1 hU₁ hs₁ hs₂ l₁ l₂ ⟨hH₁ x.2.1, hH₂ x.2.2⟩
  refine ⟨U₁, U₂, s₁, s₂, ⟨fun x => ⟨spinorFactor (s₁ x) (s₂ x), mem_sphere_zero_iff_norm.2 ?_⟩,
    ?_⟩, hU₁, hU₂, hH₁, hH₂, hs₁, hs₂, l₁, l₂, fun x => rfl⟩
  · rw [Complex.norm_def, (hg x).2.1, Real.sqrt_one]
  · exact (continuous_iff_continuousAt.2 fun x =>
      ((hg x).1.continuousAt.comp continuousAt_subtype_val : ContinuousAt
        ((fun y => spinorFactor (s₁ y) (s₂ y)) ∘ Subtype.val) x)).subtype_mk _

variable [BoundarylessManifold I M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **Relations of transition classes give relations of degrees.** -/
theorem sum_zsmul_degree_eq_zero_of_mem (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    {ι : Type*} (J : Finset ι) (k : ι → ℤ) {u : ι → (x : M) → TangentSpace I x}
    (hu : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u i x⟩ : TangentBundle I M)))
    (hu0 : ∀ i x, u i x ≠ 0) {H₁ H₂ : Set M} (h₁ : IsClosed H₁) (h₂ : IsClosed H₂)
    (hH : H₁ ∪ H₂ = univ) {U₁ U₂ : ι → Set M} {s₁ s₂ : ι → M → ℂ × ℂ}
    {c : ι → C(↥(H₁ ∩ H₂), Circle)}
    (hU : ∀ i, IsOpen (U₁ i) ∧ IsOpen (U₂ i) ∧ H₁ ⊆ U₁ i ∧ H₂ ⊆ U₂ i)
    (hs : ∀ i, IsSmoothLift I (U₁ i) (direction he (u i)) (s₁ i) ∧
      IsSmoothLift I (U₂ i) (direction he (u i)) (s₂ i))
    (hl : ∀ i, (∀ x ∈ U₁ i, IsSpinor (coordPair (direction he (u i) x)) (s₁ i x) ∧ s₁ i x ≠ 0) ∧
      ∀ x ∈ U₂ i, IsSpinor (coordPair (direction he (u i) x)) (s₂ i x) ∧ s₂ i x ≠ 0)
    (hc : ∀ i (x : ↥(H₁ ∩ H₂)), (c i x : ℂ) = spinorFactor (s₁ i x) (s₂ i x))
    (hrel : ∑ i ∈ J, k i • cls (c i) ∈
      LinearMap.range (pullback (ContinuousMap.inclusion (inter_subset_left (t := H₂) (s := H₁))))
      ⊔ LinearMap.range
        (pullback (ContinuousMap.inclusion (inter_subset_right (t := H₂) (s := H₁))))) :
    ∑ i ∈ J, (k i : ℝ) * IsTuraevClass.degree o he θ (u i) = 0 := by
  classical
  -- the extensions
  obtain ⟨_, ⟨a', rfl⟩, _, ⟨b', rfl⟩, hab⟩ := Submodule.mem_sup.1 hrel
  obtain ⟨a, rfl⟩ := cls_surjective a'
  obtain ⟨b, rfl⟩ := cls_surjective b'
  rw [pullback_cls, pullback_cls, ← cls_mul, ← cls_prod_zpow, eq_comm, cls_eq_cls_iff] at hab
  obtain ⟨f, hf⟩ := hab
  obtain ⟨UA, A, ha, hUA, hHA, hA, hAa⟩ := exists_smooth_extension_circle (I := I) h₁ a
  obtain ⟨UB, B, hb, hUB, hHB, hB, hBb⟩ := exists_smooth_extension_circle (I := I) h₂ b
  let O₁ : Set M := (⋂ i ∈ J, U₁ i) ∩ UA
  let O₂ : Set M := (⋂ i ∈ J, U₂ i) ∩ UB
  have hO₁ : IsOpen O₁ := (isOpen_biInter_finset fun i _ => (hU i).1).inter hUA
  have hO₂ : IsOpen O₂ := (isOpen_biInter_finset fun i _ => (hU i).2.1).inter hUB
  have hH₁ : H₁ ⊆ O₁ := fun x hx => ⟨mem_iInter₂.2 fun i _ => (hU i).2.2.1 hx, hHA hx⟩
  have hH₂ : H₂ ⊆ O₂ := fun x hx => ⟨mem_iInter₂.2 fun i _ => (hU i).2.2.2 hx, hHB hx⟩
  -- the factors
  let g : ι → M → ℂ := fun i x => spinorFactor (s₁ i x) (s₂ i x)
  have hN1 : ∀ i x, direction he (u i) x ⬝ᵥ direction he (u i) x = 1 := fun i x =>
    dotProduct_direction_self he (u i) (hu0 i x)
  have hg : ∀ i ∈ J, ∀ x ∈ O₁ ∩ O₂, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (g i) x ∧
      Complex.normSq (g i x) = 1 ∧ s₂ i x = (g i x * (s₁ i x).1, g i x * (s₁ i x).2) :=
    fun i hi x hx => spinorFactor_of_isSmoothLift (hN1 i) (hU i).1 (hs i).1 (hs i).2
      (hl i).1 (hl i).2 ⟨mem_iInter₂.1 hx.1.1 i hi, mem_iInter₂.1 hx.2.1 i hi⟩
  have hmul : ∀ {p q : M → ℂ} {x : M}, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ p x →
      ContMDiffAt I 𝓘(ℝ, ℂ) ∞ q x → ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => p y * q y) x :=
    fun hp hq => (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.comp_contMDiffAt (hp.prodMk_space hq)
  let P : M → ℂ := fun x => ∏ i ∈ J, g i x ^ k i
  have hP : ∀ x ∈ O₁ ∩ O₂, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ P x ∧ Complex.normSq (P x) = 1 := by
    intro x hx
    refine ⟨Finset.induction_on J (fun _ => by simpa using contMDiffAt_const)
      (fun i K hi ih hK => ?_) (fun i hi => hi) (motive := fun K => (∀ i ∈ K, i ∈ J) →
        ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => ∏ i ∈ K, g i y ^ k i) x), ?_⟩
    · have hiJ := hK i (Finset.mem_insert_self i K)
      simp only [Finset.prod_insert hi]
      have hpow : ContDiffAt ℝ ∞ (fun z : ℂ => z ^ k i) (g i x) :=
        ((analyticAt_id (𝕜 := ℂ)).fun_zpow (n := k i)
          (ne_zero_of_normSq_eq_one (hg i hiJ x hx).2.1)).contDiffAt.restrict_scalars ℝ
      exact hmul (hpow.comp_contMDiffAt (hg i hiJ x hx).1)
        (ih fun j hj => hK j (Finset.mem_insert_of_mem hj))
    · rw [map_prod]
      exact Finset.prod_eq_one fun i hi => by rw [map_zpow₀, (hg i hi x hx).2.1, one_zpow]
  let Q : M → ℂ := fun x => P x * conj (A x * B x)
  have hQ : ∀ x ∈ O₁ ∩ O₂, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ Q x ∧ Complex.normSq (Q x) = 1 := fun x hx =>
    ⟨hmul (hP x hx).1 (Complex.conjCLE.contDiff.contDiffAt.comp_contMDiffAt
      (hmul (hA x hx.1.2).1 (hB x hx.2.2).1)), by
      rw [map_mul, Complex.normSq_conj, map_mul, (hP x hx).2, (hA x hx.1.2).2, (hB x hx.2.2).2]
      norm_num⟩
  -- the logarithm
  let r₁ : C(↥(H₁ ∩ H₂), ↥H₁) := ContinuousMap.inclusion inter_subset_left
  let r₂ : C(↥(H₁ ∩ H₂), ↥H₂) := ContinuousMap.inclusion inter_subset_right
  have hQh : ∀ x : ↥(H₁ ∩ H₂),
      Q x = Complex.exp ((f - ha.comp r₁ - hb.comp r₂) x * Complex.I) := by
    intro x
    have hfx : (∏ i ∈ J, c i ^ k i) x = a (r₁ x) * b (r₂ x) * Circle.exp (f x) := by
      rw [← hf x]
      simp [r₁, r₂]
    have hPx : P x = (((∏ i ∈ J, c i ^ k i) x : Circle) : ℂ) := by
      show P x = Circle.coeHom _
      rw [ContinuousMap.prod_apply, map_prod]
      exact Finset.prod_congr rfl fun i _ => by
        show _ = ((c i x ^ k i : Circle) : ℂ)
        simp only [g, ← hc i x, Circle.coe_zpow]
    have hn : ∀ z : Circle, (z : ℂ) * conj (z : ℂ) = 1 := fun z => by
      rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    have hA' : A x = (a (r₁ x) : ℂ) * Complex.exp (ha (r₁ x) * Complex.I) := hAa (r₁ x)
    have hB' : B x = (b (r₂ x) : ℂ) * Complex.exp (hb (r₂ x) * Complex.I) := hBb (r₂ x)
    simp only [Q]
    rw [hPx, hfx, hA', hB']
    show _ = Complex.exp (((f x - ha (r₁ x) - hb (r₂ x) : ℝ) : ℂ) * Complex.I)
    simp only [Circle.coe_mul, Circle.coe_exp, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
      Complex.conj_I, sub_eq_add_neg, Complex.exp_add, add_mul,
      neg_mul, mul_neg, Complex.ofReal_add, Complex.ofReal_neg]
    linear_combination (Complex.exp (f x * Complex.I)
      * Complex.exp (-(ha (r₁ x) * Complex.I)) * Complex.exp (-(hb (r₂ x) * Complex.I))
      * (b (r₂ x) : ℂ) * conj (b (r₂ x) : ℂ)) * hn (a (r₁ x))
      + (Complex.exp (f x * Complex.I) * Complex.exp (-(ha (r₁ x) * Complex.I))
        * Complex.exp (-(hb (r₂ x) * Complex.I))) * hn (b (r₂ x))
  obtain ⟨W, l, hW, hSW, -, hl'⟩ := exists_smooth_log (hO₁.inter hO₂) (h₁.inter h₂)
    (fun x hx => ⟨hH₁ hx.1, hH₂ hx.2⟩) hQ _ hQh
  -- cutting off
  let V₁ : Set M := O₁ ∩ (H₂ᶜ ∪ W)
  let V₂ : Set M := O₂ ∩ (H₁ᶜ ∪ W)
  have hV₁ : IsOpen V₁ := hO₁.inter (h₂.isOpen_compl.union hW)
  have hV₂ : IsOpen V₂ := hO₂.inter (h₁.isOpen_compl.union hW)
  have hV : V₁ ∪ V₂ = univ := eq_univ_of_forall fun x => by
    by_cases hx₁ : x ∈ H₁
    · exact Or.inl ⟨hH₁ hx₁, or_iff_not_imp_left.2 fun hx₂ => hSW ⟨hx₁, not_not.1 hx₂⟩⟩
    · exact Or.inr ⟨hH₂ ((hH.ge (mem_univ x)).resolve_left hx₁), Or.inl hx₁⟩
  have hVW : V₁ ∩ V₂ ⊆ W := fun x hx => by
    rcases hH.ge (mem_univ x) with hx₁ | hx₂
    · exact hx.2.2.resolve_left (not_not.2 hx₁)
    · exact hx.1.2.resolve_left (not_not.2 hx₂)
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := ⊤)
    hV₁.isClosed_compl hV₂.isClosed_compl
    (Set.disjoint_iff.2 fun x hx => (hV.ge (mem_univ x)).elim hx.1 hx.2)
  let A' : M → ℂ := fun x => A x * Complex.exp (((1 - ρ x) * l x : ℝ) * Complex.I)
  let B' : M → ℂ := fun x => B x * Complex.exp ((ρ x * l x : ℝ) * Complex.I)
  have hexp : ∀ {q : M → ℝ} {x : M}, ContMDiffAt I 𝓘(ℝ) ∞ q x →
      ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => Complex.exp (q y * Complex.I)) x := fun hq =>
    (Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).contDiffAt.comp_contMDiffAt
      (((Complex.ofRealCLM.contDiff (n := ∞)).mul contDiff_const).contDiffAt.comp_contMDiffAt hq)
  have hnorm : ∀ (z : ℂ) (t : ℝ), Complex.normSq z = 1 →
      Complex.normSq (z * Complex.exp (t * Complex.I)) = 1 := fun z t hz => by
    rw [map_mul, hz, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  refine sum_zsmul_degree_eq_zero o he ho hθ hθ1 J k hu hu0 hV₁ hV₂ hV
    (fun i hi x hx => (hs i).1 x (mem_iInter₂.1 hx.1.1 i hi))
    (fun i hi x hx => (hs i).2 x (mem_iInter₂.1 hx.1.1 i hi))
    (fun i hi x hx => hg i hi x ⟨hx.1.1, hx.2.1⟩) (A := A') (B := B')
    (fun x hx => ⟨?_, hnorm _ _ (hA x hx.1.2).2⟩) (fun x hx => ⟨?_, hnorm _ _ (hB x hx.1.2).2⟩)
    fun x hx => ?_
  · by_cases hxW : x ∈ W
    · exact hmul (hA x hx.1.2).1
        (hexp ((contMDiffAt_const.sub ρ.contMDiff.contMDiffAt).mul (hl' x hxW).1))
    · refine (hA x hx.1.2).1.congr_of_eventuallyEq ?_
      filter_upwards [hρ1.filter_mono (nhds_le_nhdsSet (s := V₂ᶜ) fun h => hxW (hVW ⟨hx, h⟩))]
        with y hy
      simp [A', hy]
  · by_cases hxW : x ∈ W
    · exact hmul (hB x hx.1.2).1 (hexp (ρ.contMDiff.contMDiffAt.mul (hl' x hxW).1))
    · refine (hB x hx.1.2).1.congr_of_eventuallyEq ?_
      filter_upwards [hρ0.filter_mono (nhds_le_nhdsSet (s := V₁ᶜ) fun h => hxW (hVW ⟨h, hx⟩))]
        with y hy
      simp [B', hy]
  · have hxQ := (hl' x (hVW hx)).2
    have hm : Complex.exp (((1 - ρ x) * l x : ℝ) * Complex.I) *
        Complex.exp ((ρ x * l x : ℝ) * Complex.I) = Q x := by
      rw [hxQ, ← Complex.exp_add]
      push_cast
      ring_nf
    have hAB : A x * B x * conj (A x * B x) = 1 := by
      rw [Complex.mul_conj, map_mul, (hA x hx.1.1.2).2, (hB x hx.2.1.2).2]
      norm_num
    simp only [A', B']
    linear_combination -(A x * B x) * hm - P x * hAB

end SeibergWitten
