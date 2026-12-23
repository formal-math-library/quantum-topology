/-
Lemmas only: the parity of the flow of a path of regular operators with finite borders.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.Parity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.CompletionInverse
import Canon.Lemmas.SpectralFlow.StretchedFamily
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Borders of paths of regular operators

For a path of solvable operators `T' t` of an inner product space that differ from an injective one
by bounded terms moving continuously, borders given on the space itself pass to the completion: a
bordering without kernel on the space has none there, as weak solutions with a right hand side in
the space lie in it.  So the parity of the flow is read from Schur complements on the space.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_pos_forall_injective_shift`: small shifts keep a
  bordering without kernel along a compact interval.
* `FarTopology.InstantonClosed.Casson.flow_parity_of_regular_path`: the parity.
-/

open Module Filter Topology Set UniformSpace
open SpectralFlow (SolvableOperator)
open SpectralFlow.CompactResolvent (toPMap)
open scoped RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {S W : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Shifts of solvable operators are solvable. -/
theorem solvableOperator_sub_smul {T : End ℝ S} {c : ℝ} (hT : SolvableOperator T)
    (hT' : SpectralFlow.RegularOperator (T - c • LinearMap.id : End ℝ S)) :
    SolvableOperator (T - c • LinearMap.id : End ℝ S) :=
  ⟨hT', fun μ f u hu hw => hT.exists_tendsto_source (μ + c) f u hu fun v => by
    simpa [add_smul, sub_sub, add_comm] using hw v⟩

omit [FiniteDimensional ℝ W] in
/-- **Weak solutions with a right hand side in the space lie in it.** -/
theorem exists_coe_eq_of_add_comp_eq {T T' : End ℝ S} (hT' : SolvableOperator T')
    {D K : Completion S →L[ℝ] Completion S} (hs : (D : End ℝ (Completion S)).IsSymmetric)
    (hDi : Function.Injective D) (hDT : ∀ u, D (T u : Completion S) = (u : Completion S))
    (hKs : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫)
    (hK : ∀ u : S, K (u : Completion S) = (T' u : Completion S) - (T u : Completion S))
    {f : S} {x : Completion S} (hx : x + K (D x) = (f : Completion S)) :
    ∃ a : S, x = (T a : Completion S) ∧ T' a = f := by
  have hw : ∀ v : S, ⟪D x, (T' v : Completion S)⟫ = ⟪f, v⟫ := fun v => by
    rw [show (T' v : Completion S) = (T v : Completion S) + K v by rw [hK]; abel,
      inner_add_right, ← hKs, show ⟪D x, (T v : Completion S)⟫ = ⟪x, D (T v : Completion S)⟫ from
        hs x _, hDT, ← inner_add_left, hx, Completion.inner_coe]
  obtain ⟨z, hz, hzx⟩ := mem_closure_iff_seq_limit.mp (Completion.denseRange_coe (α := S) (D x))
  choose u hu using hz
  have hux : Tendsto (fun n => (u n : Completion S)) atTop (𝓝 (D x)) := by simpa only [hu]
  have hCau : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hux.cauchySeq ε hε
    exact ⟨N, fun i hi j hj => by simpa only [Completion.dist_eq] using hN i hi j hj⟩
  obtain ⟨a, ha⟩ := hT'.exists_tendsto_source 0 f u hCau fun v => by
    have h := hux.inner (𝕜 := ℝ) (tendsto_const_nhds (x := (T' v : Completion S)))
    rw [hw v] at h
    exact h.congr fun n => by rw [zero_smul, sub_zero, Completion.inner_coe]
  have hax : (a : Completion S) = D x :=
    tendsto_nhds_unique (((Completion.continuous_coe S).tendsto a).comp ha) hux
  refine ⟨a, hDi (hax.symm.trans (hDT a).symm), ext_inner_right ℝ fun v => ?_⟩
  rw [hT'.isSymmetric, ← Completion.inner_coe, hax, hw]

omit [FiniteDimensional ℝ W] in
/-- A bounded map to a complete space extends to the completion, linearly and isometrically. -/
theorem exists_continuous_extension [CompleteSpace W] {Y : Type*} [TopologicalSpace Y]
    {V : Y → S →L[ℝ] W} (hV : Continuous V) :
    ∃ V' : Y → Completion S →L[ℝ] W, Continuous V' ∧
      ∀ y (u : S), V' y (u : Completion S) = V y u := by
  set e : S →L[ℝ] Completion S := Completion.toComplL
  have hd : DenseRange e := Completion.denseRange_coe
  have hu : IsUniformInducing e := Completion.isUniformInducing_coe S
  have heq : ∀ (f : S →L[ℝ] W) (u : S), f.extend e (e u) = f u := fun f u => f.extend_eq hd hu u
  have hLip : LipschitzWith 1 fun f : S →L[ℝ] W => f.extend e := by
    refine LipschitzWith.of_dist_le_mul fun f g => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, show f.extend e - g.extend e =
      (f - g).extend e from (ContinuousLinearMap.extend_unique _ hd hu _
        (ContinuousLinearMap.ext fun u => by simp [heq])).symm]
    refine (ContinuousLinearMap.opNorm_extend_le (N := 1) _ hd fun u => ?_).trans_eq ?_
    · simp [e]
    · simp
  exact ⟨fun y => (V y).extend e, hLip.continuous.comp hV, fun y u => heq (V y) u⟩

/-- A bordering without kernel on the space is invertible on the completion. -/
theorem isInvertible_bordering_completion {T T' : End ℝ S}
    {D K : Completion S →L[ℝ] Completion S} (hDc : IsCompactOperator D)
    (hDs : (D : End ℝ (Completion S)).IsSymmetric) (hDi : Function.Injective D)
    (hDT : ∀ u, D (T u : Completion S) = (u : Completion S)) (hT' : SolvableOperator T')
    (hKs : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫)
    (hKT : ∀ u : S, K (u : Completion S) = (T' u : Completion S) - (T u : Completion S))
    {U : W →ₗ[ℝ] S} {U' : W →L[ℝ] Completion S} (hU' : ∀ w, U' w = (U w : Completion S))
    {V : S →L[ℝ] W} {V' : Completion S →L[ℝ] W} (hV' : ∀ u : S, V' (u : Completion S) = V u)
    {N : W →L[ℝ] W} (hinj : ∀ u w, T' u + U w = 0 → V u + N w = 0 → u = 0 ∧ w = 0) :
    (bordering D (ContinuousLinearMap.id ℝ (Completion S) + K ∘L D) U' (V' ∘L D) N
      0).IsInvertible := by
  refine isInvertible_bordering_of_injective (Cylinder.compactResolvent_add_comp hDc hDs hDi hKs)
    _ _ _ ((injective_iff_map_eq_zero _).2 ?_)
  rintro ⟨x, w⟩ h
  rw [bordering_apply, zero_smul, sub_zero, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a, rfl, ha⟩ := exists_coe_eq_of_add_comp_eq hT' hDs hDi hDT hKs hKT
    (f := -U w) (x := x) (by
      rw [Completion.coe_neg, ← hU']
      exact eq_neg_of_add_eq_zero_left h1)
  rw [ContinuousLinearMap.comp_apply, hDT, hV'] at h2
  obtain ⟨rfl, rfl⟩ := hinj a w (by rw [ha, neg_add_cancel]) h2
  simp

/-- **Small shifts keep a bordering without kernel**, uniformly along a compact interval. -/
theorem exists_pos_forall_injective_shift {T : End ℝ S} {D : Completion S →L[ℝ] Completion S}
    (hDc : IsCompactOperator D) (hDs : (D : End ℝ (Completion S)).IsSymmetric)
    (hDi : Function.Injective D) (hDT : ∀ u, D (T u : Completion S) = (u : Completion S))
    {T' : ℝ → End ℝ S} (hT' : ∀ t, SolvableOperator (T' t))
    {L : ℝ → Completion S →L[ℝ] Completion S} (hLc : Continuous L)
    (hLs : ∀ t x y, ⟪L t x, y⟫ = ⟪x, L t y⟫)
    (hLT : ∀ t (u : S), L t (u : Completion S) = (T' t u : Completion S) - (T u : Completion S))
    {U : ℝ → W →ₗ[ℝ] S} (hU : ∀ w, Continuous fun t => U t w)
    {V : ℝ → S →L[ℝ] W} (hV : Continuous V) {N : ℝ → W →L[ℝ] W} (hN : Continuous N) {α β : ℝ}
    (hinj : ∀ t ∈ Icc α β, ∀ u w, T' t u + U t w = 0 → V t u + N t w = 0 → u = 0 ∧ w = 0) :
    ∃ ε > (0 : ℝ), ∀ t ∈ Icc α β, ∀ s : ℝ, |s| ≤ ε → ∀ u w,
      T' t u - s • u + U t w = 0 → V t u + N t w = 0 → u = 0 ∧ w = 0 := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨V', hV'c, hV'⟩ := exists_continuous_extension hV
  set U' : ℝ → W →L[ℝ] Completion S := fun t =>
    LinearMap.toContinuousLinearMap ((Completion.toComplₗᵢ (𝕜 := ℝ)).toLinearMap ∘ₗ U t)
  have hU'c : Continuous U' :=
    continuous_clm_apply.2 fun w => (Completion.continuous_coe S).comp (hU w)
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_isInvertible (j := D) (V := fun t => V' t ∘L D)
    (L := fun t => ContinuousLinearMap.id ℝ (Completion S) + L t ∘L D) (α := α) (β := β)
    (continuous_const.add (hLc.clm_comp continuous_const)).continuousOn hU'c.continuousOn
    (hV'c.clm_comp continuous_const).continuousOn hN.continuousOn fun t ht =>
      isInvertible_bordering_completion (U := U t) (U' := U' t) hDc hDs hDi hDT (hT' t) (hLs t)
        (hLT t) (fun w => rfl) (hV' t) (hinj t ht)
  refine ⟨ε, hε, fun t ht s hs u w h1 h2 => ?_⟩
  have e := (h t ht s hs).injective (a₁ := ((T u : Completion S), w)) (a₂ := 0) (by
    rw [map_zero, bordering_apply, Prod.mk_eq_zero]
    refine ⟨?_, ?_⟩
    · simp only [sub_apply, add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, smul_apply, hDT, hLT, add_sub_cancel]
      change (T' t u : Completion S) - s • (u : Completion S) + (U t w : Completion S) = 0
      rw [← Completion.coe_smul, ← Completion.coe_sub, ← Completion.coe_add, h1,
        Completion.coe_zero]
    · rw [ContinuousLinearMap.comp_apply, hDT, hV']
      exact h2)
  rw [Prod.mk_eq_zero] at e
  exact ⟨Completion.coe_injective _ (by
    rw [← hDT u, e.1, map_zero, Completion.coe_zero]), e.2⟩

/-- **The parity of the flow of a bordered path of regular operators.** -/
theorem flow_parity_of_regular_path {T : End ℝ S} {D : Completion S →L[ℝ] Completion S}
    (hDc : IsCompactOperator D) (hDs : (D : End ℝ (Completion S)).IsSymmetric)
    (hDi : Function.Injective D) (hDT : ∀ u, D (T u : Completion S) = (u : Completion S))
    {T' : ℝ → End ℝ S} (hT' : ∀ t, SolvableOperator (T' t))
    {L : ℝ → Completion S →L[ℝ] Completion S} (hLc : Continuous L)
    (hLs : ∀ t x y, ⟪L t x, y⟫ = ⟪x, L t y⟫)
    (hLT : ∀ t (u : S), L t (u : Completion S) = (T' t u : Completion S) - (T u : Completion S))
    {U : ℝ → W →ₗ[ℝ] S} (hU : ∀ w, Continuous fun t => U t w)
    {V : ℝ → S →L[ℝ] W} (hV : Continuous V) {N : ℝ → W →L[ℝ] W} (hN : Continuous N)
    {α β : ℝ} (hαβ : α ≤ β)
    (hinj : ∀ t ∈ Icc α β, ∀ u w, T' t u + U t w = 0 → V t u + N t w = 0 → u = 0 ∧ w = 0)
    (hα : Function.Injective (T' α)) (hβ : Function.Injective (T' β))
    {Gα Gβ : W →ₗ[ℝ] S} (hGα : ∀ w, T' α (Gα w) = U α w) (hGβ : ∀ w, T' β (Gβ w) = U β w)
    {n : ℤ} (hn : SpectralFlow.IsSpectralFlow (fun t => (T' t).toPMap ⊤) α β n) :
    0 < (-1 : ℝ) ^ n * (LinearMap.det ((N α : W →ₗ[ℝ] W) - (V α : S →ₗ[ℝ] W) ∘ₗ Gα) *
      LinearMap.det ((N β : W →ₗ[ℝ] W) - (V β : S →ₗ[ℝ] W) ∘ₗ Gβ)) := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨V', hV'c, hV'⟩ := exists_continuous_extension hV
  set G : ℝ → Completion S →L[ℝ] Completion S := fun t =>
    ContinuousLinearMap.id ℝ (Completion S) + L t ∘L D
  set U' : ℝ → W →L[ℝ] Completion S := fun t =>
    LinearMap.toContinuousLinearMap ((Completion.toComplₗᵢ (𝕜 := ℝ)).toLinearMap ∘ₗ U t)
  have hU'c : Continuous U' := by
    refine continuous_clm_apply.2 fun w => ?_
    exact (Completion.continuous_coe S).comp (hU w)
  have hcr : ∀ t, SpectralFlow.CompactResolvent D (G t) := fun t =>
    Cylinder.compactResolvent_add_comp hDc hDs hDi (hLs t)
  have hU' : ∀ t w, U' t w = (U t w : Completion S) := fun t w => rfl
  have hbor : ∀ t ∈ Icc α β, (bordering D (G t) (U' t) (V' t ∘L D) (N t) 0).IsInvertible :=
    fun t ht => isInvertible_bordering_completion (U := U t) (U' := U' t) hDc hDs hDi hDT (hT' t)
      (hLs t) (hLT t) (hU' t) (hV' t) (hinj t ht)
  have hends : ∀ t, Function.Injective (T' t) → Function.Injective (G t) := fun t hi =>
    (injective_iff_map_eq_zero _).2 fun x hx => by
      obtain ⟨a, rfl, ha⟩ := exists_coe_eq_of_add_comp_eq (hT' t) hDs hDi hDT (hLs t) (hLT t)
        (f := 0) (x := x) (by rw [Completion.coe_zero]; exact hx)
      rw [hi (ha.trans (map_zero _).symm), map_zero, Completion.coe_zero]
  have hG : ∀ {t : ℝ} {Gt : W →ₗ[ℝ] S}, (∀ w, T' t (Gt w) = U t w) →
      ∀ w, G t ((T (Gt w) : Completion S)) = U' t w := fun {t Gt} h w => by
    change (T (Gt w) : Completion S) + L t (D (T (Gt w) : Completion S)) = _
    rw [hDT, hLT, add_sub_cancel, h, hU']
  set J : (W →ₗ[ℝ] S) → (W →L[ℝ] Completion S) := fun Gt =>
    LinearMap.toContinuousLinearMap ((Completion.toComplₗᵢ (𝕜 := ℝ)).toLinearMap ∘ₗ T ∘ₗ Gt)
  have hn' : SpectralFlow.IsSpectralFlow (fun t => toPMap D (G t)) α β n :=
    hn.map_of_eigenspace_eq (Completion.toComplₗᵢ (𝕜 := ℝ) (E := S)).toLinearMap
      (Completion.coe_injective _) fun t μ => Cylinder.eigenspace_toPMap_completion hDs hDi hDT
        (hLs t) (hT' t).toRegularOperator (hLT t) μ
  have h := flow_parity_of_schur (U := U') (V := fun t => V' t ∘L D) (N := N) hαβ one_pos
    (fun t _ => (hcr t).gapResolvent 1)
    (continuous_const.add (hLc.clm_comp continuous_const)).continuousOn hU'c.continuousOn
    (hV'c.clm_comp continuous_const).continuousOn hN.continuousOn hbor (hends α hα) (hends β hβ)
    (Gα := J Gα) (Gβ := J Gβ) (hG hGα) (hG hGβ) LinearMap.id Function.injective_id
    (D := fun t => toPMap D (G t)) (fun t _ μ => (Submodule.map_id _).symm) hn'
  have hS : ∀ t (Gt : W →ₗ[ℝ] S),
      (N t - (V' t ∘L D) ∘L J Gt).det =
        LinearMap.det ((N t : W →ₗ[ℝ] W) - (V t : S →ₗ[ℝ] W) ∘ₗ Gt) := fun t Gt =>
    congrArg LinearMap.det (LinearMap.ext fun w => by
      change N t w - V' t (D (T (Gt w) : Completion S)) = N t w - V t (Gt w)
      rw [hDT, hV'])
  rwa [hS α Gα, hS β Gβ] at h

end FarTopology.InstantonClosed.Casson
