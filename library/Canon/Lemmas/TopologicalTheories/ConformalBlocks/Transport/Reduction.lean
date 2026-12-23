/-
Stable families of relations in a vector space, reduced to finitely many generators.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Frames
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Parallel forms on moving quotients

Relations `R t` in a vector space move with families of relations `𝒲`, which are stable for a
connection `A` when `w' + A w` is again one for each of them.  If finitely many vectors span the
quotients with coefficients that depend on `t` as the families do, the quotients have constant
dimension along a line for analytic coefficients, and where the dimension is constant a form on one
quotient extends to one and only one parallel family of forms.

## Main definitions

* `FarTopology.ConformalBlocks.IsRelationFamilies`: families which fill the relations.
* `FarTopology.ConformalBlocks.IsStableAlong`: stability for a connection.
* `FarTopology.ConformalBlocks.IsReduction`: coordinates modulo the relations.

## Main results

* `FarTopology.ConformalBlocks.IsReduction.finrank_quotient_eq`: constant dimension.
* `FarTopology.ConformalBlocks.IsReduction.exists_parallel`: existence of parallel forms.
* `FarTopology.ConformalBlocks.IsReduction.parallel_unique`: uniqueness of parallel forms.
-/

noncomputable section

open Set Submodule
open scoped ContDiff

namespace FarTopology.ConformalBlocks

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {ι : Type*} [Fintype ι]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : WithTop ℕ∞} {J : Set P}
  {R : P → Submodule ℂ H} {𝒲 : Submodule ℂ (P → H)}

/-- The families in `𝒲` are of finite type, lie in the relations on `J`, take every value there,
and are closed under multiples by functions. -/
structure IsRelationFamilies (n : WithTop ℕ∞) (J : Set P) (R : P → Submodule ℂ H)
    (𝒲 : Submodule ℂ (P → H)) : Prop where
  le_finiteFamilies : 𝒲 ≤ finiteFamilies H n J
  mem : ∀ w ∈ 𝒲, ∀ t ∈ J, w t ∈ R t
  exists_eq : ∀ t ∈ J, ∀ r ∈ R t, ∃ w ∈ 𝒲, w t = r
  funSmul : ∀ g : P → ℂ, ContDiffOn ℝ n g J → ∀ w ∈ 𝒲, (fun t => g t • w t) ∈ 𝒲

/-- The families in `𝒲` are stable for the connection `A` along `e`. -/
structure IsStableAlong (n : WithTop ℕ∞) (J : Set P) (e : P) (A : P → Module.End ℂ H)
    (𝒲 : Submodule ℂ (P → H)) : Prop where
  operator : ∀ v, (fun t => A t v) ∈ finiteFamilies H n J
  stable : ∀ w ∈ 𝒲, ∃ w' ∈ finiteFamilies H n J, (∀ t ∈ J, HasWeakLineDerivAt w (w' t) t e) ∧
    (fun t => w' t + A t (w t)) ∈ 𝒲

/-- The coordinates `π` along the vectors `U` modulo the relations: they depend on the point as
the families do, take `U` to the standard vectors, and leave families of relations over. -/
structure IsReduction (n : WithTop ℕ∞) (J : Set P) (𝒲 : Submodule ℂ (P → H)) (U : ι → H)
    (π : P → H →ₗ[ℂ] ι → ℂ) : Prop where
  contDiffOn : ∀ u, ContDiffOn ℝ n (fun t => π t u) J
  apply_vector : ∀ t a, π t (Fintype.linearCombination ℂ U a) = a
  residual : ∀ u, (fun t => u - Fintype.linearCombination ℂ U (π t u)) ∈ 𝒲

/-- Vectors which span the quotients with such coefficients have a reduction, after independent
ones are chosen in their span. -/
theorem exists_isReduction (U : ι → H) (h : ∀ u, ∃ a : P → ι → ℂ, ContDiffOn ℝ n a J ∧
      (fun t => u - Fintype.linearCombination ℂ U (a t)) ∈ 𝒲) :
    ∃ (r : ℕ) (V : Fin r → H) (π : P → H →ₗ[ℂ] Fin r → ℂ), IsReduction n J 𝒲 V π := by
  classical
  set W := span ℂ (Set.range U)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range U)
  let B := Module.finBasis ℂ W
  obtain ⟨L, hL⟩ : ∃ L : H →ₗ[ℂ] Fin (Module.finrank ℂ W) → ℂ,
      ∀ w : W, L w = B.equivFun w := by
    obtain ⟨g, hg⟩ := (B.equivFun.toLinearMap).exists_extend
    exact ⟨g, fun w => LinearMap.congr_fun hg w⟩
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl W
  let C := Module.Basis.ofVectorSpace ℂ Q
  choose a ha hres using fun i => h (C i : H)
  let Ψ := Fintype.linearCombination ℂ U
  have hΨ : ∀ v, Ψ v ∈ W := fun v => by
    rw [Fintype.linearCombination_apply]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
  let V : Fin (Module.finrank ℂ W) → H := fun j => (B j : H)
  have hV : ∀ w ∈ W, Fintype.linearCombination ℂ V (L w) = w := fun w hw => by
    rw [hL ⟨w, hw⟩, Fintype.linearCombination_apply]
    have h' := congrArg Subtype.val (B.sum_equivFun ⟨w, hw⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h'
    exact h'
  let prW := W.projectionOnto Q hQ
  let prQ := Q.projectionOnto W hQ.symm
  let coord : P → Q →ₗ[ℂ] ι → ℂ := fun t => C.constr ℂ fun i => a i t
  let π : P → H →ₗ[ℂ] Fin (Module.finrank ℂ W) → ℂ := fun t =>
    L.comp (W.subtype.comp prW) + L.comp (Ψ.comp ((coord t).comp prQ))
  refine ⟨_, V, π, fun u => ?_, fun t x => ?_, fun u => ?_⟩
  · refine contDiffOn_const.add ?_
    have hc : ContDiffOn ℝ n (fun t => coord t (prQ u)) J := by
      simp only [coord, Module.Basis.constr_apply, Finsupp.sum]
      exact ContDiffOn.sum fun i _ => (ha i).const_smul _
    exact ((L.comp Ψ).restrictScalars ℝ).toContinuousLinearMap.contDiff.comp_contDiffOn hc
  · have hx : Fintype.linearCombination ℂ V x ∈ W := by
      rw [Fintype.linearCombination_apply]
      exact sum_mem fun j _ => smul_mem _ _ (B j).2
    have h1 : prW (Fintype.linearCombination ℂ V x) = ⟨_, hx⟩ :=
      Submodule.projectionOnto_apply_left hQ ⟨_, hx⟩
    have h2 : prQ (Fintype.linearCombination ℂ V x) = 0 :=
      Submodule.projectionOnto_apply_right hQ.symm ⟨_, hx⟩
    simp only [π, LinearMap.add_apply, LinearMap.comp_apply, h1, h2, map_zero, add_zero,
      Submodule.subtype_apply]
    rw [show L (Fintype.linearCombination ℂ V x) = B.equivFun ⟨_, hx⟩ from hL ⟨_, hx⟩]
    have e : (⟨Fintype.linearCombination ℂ V x, hx⟩ : W) = ∑ j, x j • B j := Subtype.ext (by
      simp [V, Fintype.linearCombination_apply])
    rw [e, ← B.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
  · have hsplit : (prW u : H) + (prQ u : H) = u :=
      Submodule.projection_add_projection_eq_self hQ u
    have e : (fun t => u - Fintype.linearCombination ℂ V (π t u)) =
        ∑ i ∈ (C.repr (prQ u)).support,
          C.repr (prQ u) i • fun t => (C i : H) - Fintype.linearCombination ℂ U (a i t) := by
      funext t
      simp only [π, LinearMap.add_apply, LinearMap.comp_apply, map_add,
        Submodule.subtype_apply, hV _ (prW u).2, hV _ (hΨ _), Finset.sum_apply, Pi.smul_apply,
        smul_sub, Finset.sum_sub_distrib]
      have hc : Ψ (coord t (prQ u)) =
          ∑ i ∈ (C.repr (prQ u)).support, C.repr (prQ u) i • Ψ (a i t) := by
        simp [coord, Module.Basis.constr_apply, Finsupp.sum, map_sum]
      have hq : ∑ i ∈ (C.repr (prQ u)).support, C.repr (prQ u) i • (C i : H) = (prQ u : H) := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
          congrArg Subtype.val (C.linearCombination_repr (prQ u))
      rw [hc, hq]
      nth_rewrite 1 [← hsplit]
      abel
    rw [e]
    exact sum_mem fun i _ => smul_mem _ _ (hres i)

namespace IsReduction

variable {U : ι → H} {π : P → H →ₗ[ℂ] ι → ℂ}

/-- A family of finite type is a combination of `U` up to a family of relations. -/
theorem residual_family (h : IsReduction n J 𝒲 U π) (hR : IsRelationFamilies n J R 𝒲) {w : P → H}
    (hw : w ∈ finiteFamilies H n J) :
    (fun t => w t - Fintype.linearCombination ℂ U (π t (w t))) ∈ 𝒲 := by
  induction hw using span_induction with
  | mem w hw =>
    obtain ⟨a, v, ha, rfl⟩ := hw
    simpa only [map_smul, ← smul_sub] using hR.funSmul a ha _ (h.residual v)
  | zero => simpa only [Pi.zero_apply, map_zero, sub_zero, ← Pi.zero_def] using! zero_mem _
  | add x y _ _ hx hy =>
    simpa only [Pi.add_apply, map_add, add_sub_add_comm] using! add_mem hx hy
  | smul r x _ hx => simpa only [Pi.smul_apply, map_smul, ← smul_sub] using! smul_mem _ r hx

variable (U) in
/-- The relations among the vectors `U`, as families of class `C^n`. -/
def coefficientRelations (n : WithTop ℕ∞) (J : Set P) (𝒲 : Submodule ℂ (P → H)) :
    Submodule ℂ (P → ι → ℂ) where
  carrier := {a | ContDiffOn ℝ n a J ∧ (fun t => Fintype.linearCombination ℂ U (a t)) ∈ 𝒲}
  zero_mem' := ⟨contDiffOn_const, by
    simpa only [Pi.zero_apply, map_zero, ← Pi.zero_def] using! zero_mem _⟩
  add_mem' {a b} ha hb := ⟨ha.1.add hb.1, by
    simpa only [Pi.add_apply, map_add] using! add_mem ha.2 hb.2⟩
  smul_mem' r a ha := ⟨ha.1.const_smul r, by
    simpa only [Pi.smul_apply, map_smul] using! smul_mem _ r ha.2⟩

/-- The values of the relations among `U` at a point of `J`. -/
theorem valueSpace_coefficientRelations (h : IsReduction n J 𝒲 U π)
    (hR : IsRelationFamilies n J R 𝒲) {t : P} (ht : t ∈ J) :
    valueSpace (coefficientRelations U n J 𝒲) t =
      (R t).comap (Fintype.linearCombination ℂ U) := by
  ext v
  refine ⟨?_, fun hv => ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact hR.mem _ ha.2 t ht
  · obtain ⟨w, hw, hwt⟩ := hR.exists_eq t ht _ hv
    refine ⟨fun s => π s (w s), ⟨contDiffOn_apply_family h.contDiffOn
      (hR.le_finiteFamilies hw), ?_⟩, ?_⟩
    · have := sub_mem hw (h.residual_family hR (hR.le_finiteFamilies hw))
      simpa only [Pi.sub_def, sub_sub_cancel] using! this
    · show π t (w t) = v
      rw [hwt, h.apply_vector]

/-- The vectors `U` span the quotients on `J`. -/
theorem sub_mem (h : IsReduction n J 𝒲 U π) (hR : IsRelationFamilies n J R 𝒲) {t : P}
    (ht : t ∈ J) (u : H) : u - Fintype.linearCombination ℂ U (π t u) ∈ R t :=
  hR.mem _ (h.residual u) t ht

/-- A form which kills the relations is read off its values on `U`. -/
theorem apply_eq (h : IsReduction n J 𝒲 U π) (hR : IsRelationFamilies n J R 𝒲) {t : P}
    (ht : t ∈ J) {Φ : Module.Dual ℂ H} (hΦ : Φ ∈ (R t).dualAnnihilator) (u : H) :
    Φ u = Φ (Fintype.linearCombination ℂ U (π t u)) := by
  have h' := (Submodule.mem_dualAnnihilator Φ).1 hΦ _ (h.sub_mem hR ht u)
  rwa [map_sub, sub_eq_zero] at h'

/-- The dimension of a quotient, by the relations among `U`. -/
theorem finrank_quotient_add (h : IsReduction n J 𝒲 U π) (hR : IsRelationFamilies n J R 𝒲)
    {t : P} (ht : t ∈ J) : Module.finrank ℂ (H ⧸ R t) +
      Module.finrank ℂ (valueSpace (coefficientRelations U n J 𝒲) t) = Fintype.card ι := by
  set f := (R t).mkQ.comp (Fintype.linearCombination ℂ U)
  have hf : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 fun x => by
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ x
    exact ⟨π t u, ((Submodule.Quotient.eq (R t)).2 (h.sub_mem hR ht u)).symm⟩
  have hk : LinearMap.ker f = valueSpace (coefficientRelations U n J 𝒲) t := by
    rw [h.valueSpace_coefficientRelations hR ht, LinearMap.ker_comp, Submodule.ker_mkQ]
  rw [← hk, ← (LinearEquiv.ofTop _ hf).finrank_eq, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card]

/-- The coefficient relations are stable for the reduced connection. -/
theorem isStableSpace (h : IsReduction n J 𝒲 U π) (hR : IsRelationFamilies n J R 𝒲)
    (hJ : IsOpen J) (hn : n + 1 ≤ n) {e : P} {A : P → Module.End ℂ H}
    (hA : IsStableAlong n J e A 𝒲) :
    IsStableSpace n J e (fun t => (π t).comp ((A t).comp (Fintype.linearCombination ℂ U)))
      (coefficientRelations U n J 𝒲) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  set Ψ := Fintype.linearCombination ℂ U
  have hG : ∀ v, ContDiffOn ℝ n (fun t => π t (A t (Ψ v))) J := fun v =>
    contDiffOn_apply_family h.contDiffOn (hA.operator _)
  have hΨfam : ∀ {a : P → ι → ℂ}, ContDiffOn ℝ n a J →
      (fun t => Ψ (a t)) ∈ finiteFamilies H n J := fun ha =>
    operator_mem_finiteFamilies (T := fun _ => Ψ) (fun v => const_mem_finiteFamilies _)
      (pi_mem_finiteFamilies ha)
  refine ⟨fun a ha => ha.1, fun g hg a ha => ⟨hg.smul ha.1, ?_⟩, hG, fun a ha => ?_⟩
  · simpa only [map_smul] using hR.funSmul g hg _ ha.2
  obtain ⟨w', hw', hd, hw⟩ := hA.stable _ ha.2
  obtain ⟨a', ha', had⟩ := exists_hasWeakLineDerivAt hJ hn e (pi_mem_finiteFamilies ha.1)
  have hsrc : ∀ {F : P → ι → ℂ}, F ∈ finiteFamilies (ι → ℂ) n J → ContDiffOn ℝ n F J :=
    fun hF => contDiffOn_apply_family (φ := fun _ => LinearMap.id) (fun _ => contDiffOn_const) hF
  have hAa : (fun t => A t (Ψ (a t))) ∈ finiteFamilies H n J :=
    operator_mem_finiteFamilies hA.operator (hΨfam ha.1)
  refine ⟨fun t => π t (w' t + A t (Ψ (a t))), ⟨contDiffOn_apply_family h.contDiffOn
    (add_mem hw' hAa), ?_⟩, fun t ht => ?_⟩
  · have := Submodule.sub_mem _ hw (h.residual_family hR (add_mem hw' hAa))
    simpa only [Pi.sub_def, Pi.add_apply, Ψ, sub_sub_cancel] using! this
  · have hde : HasLineDerivAt ℝ a (a' t) t e := hasDerivAt_pi.2 fun i =>
      (had t ht (LinearMap.proj i) :)
    have hw'e : w' t = Ψ (a' t) := (hd t ht).unique fun φ =>
      ((had t ht) (φ.comp Ψ) :)
    show HasLineDerivAt ℝ a (π t (w' t + A t (Ψ (a t))) - π t (A t (Ψ (a t)))) t e
    rwa [map_add, add_sub_cancel_right, hw'e, h.apply_vector]

end IsReduction

variable {R : ℝ → Submodule ℂ H} {J : Set ℝ} {𝒲 : Submodule ℂ (ℝ → H)} {U : ι → H}
  {π : ℝ → H →ₗ[ℂ] ι → ℂ} {A : ℝ → Module.End ℂ H}

namespace IsReduction

/-- **The quotients have constant dimension** for analytic coefficients. -/
theorem finrank_quotient_eq (h : IsReduction ω J 𝒲 U π) (hR : IsRelationFamilies ω J R 𝒲)
    (hA : IsStableAlong ω J 1 A 𝒲) (hJ : IsOpen J) (hJc : IsPreconnected J) {s t : ℝ}
    (hs : s ∈ J) (ht : t ∈ J) :
    Module.finrank ℂ (H ⧸ R s) = Module.finrank ℂ (H ⧸ R t) := by
  have h1 := h.finrank_quotient_add hR hs
  have h2 := h.finrank_quotient_add hR ht
  have h3 := FarTopology.ConformalBlocks.finrank_valueSpace_eq hJ hJc
    (h.isStableSpace hR hJ (by simp) hA) hs ht
  omega

/-- **Parallel forms are unique**, on every interval inside the set of parameters. -/
theorem parallel_unique (h : IsReduction n J 𝒲 U π) (hR : IsRelationFamilies n J R 𝒲)
    (hA : IsStableAlong n J 1 A 𝒲) {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    (hIJ : I ⊆ J)
    {Φ Ψ : ℝ → Module.Dual ℂ H} (hΦ : ∀ t ∈ I, Φ t ∈ (R t).dualAnnihilator)
    (hΦd : ∀ t ∈ I, ∀ u, HasDerivAt (fun s => Φ s u) (Φ t (A t u)) t)
    (hΨ : ∀ t ∈ I, Ψ t ∈ (R t).dualAnnihilator)
    (hΨd : ∀ t ∈ I, ∀ u, HasDerivAt (fun s => Ψ s u) (Ψ t (A t u)) t) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (h₀ : Φ t₀ = Ψ t₀) : ∀ t ∈ I, Φ t = Ψ t := by
  classical
  let M : ℝ → (ι → ℂ) →L[ℝ] ι → ℂ := fun t => ((Matrix.toLin' (Matrix.of fun i k =>
    π t (A t (U i)) k)).restrictScalars ℝ).toContinuousLinearMap
  have hM : ContinuousOn M I := by
    refine ContinuousOn.mono ?_ hIJ
    refine continuousOn_clm_apply.2 fun x => continuousOn_pi.2 fun i => ?_
    simp only [M, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact continuousOn_finsetSum _ fun k _ => ContinuousOn.mul (continuousOn_pi.1
      (contDiffOn_apply_family h.contDiffOn (hA.operator (U i))).continuousOn k) continuousOn_const
  have hd : ∀ Θ : ℝ → Module.Dual ℂ H, (∀ t ∈ I, Θ t ∈ (R t).dualAnnihilator) →
      (∀ t ∈ I, ∀ u, HasDerivAt (fun s => Θ s u) (Θ t (A t u)) t) → ∀ t ∈ I,
      HasDerivAt (fun s i => Θ s (U i)) (M t (fun i => Θ t (U i)) + (0 : ℝ → ι → ℂ) t) t :=
    fun Θ hΘ hΘd t ht => hasDerivAt_pi.2 fun i => (hΘd t ht (U i)).congr_deriv (by
      rw [h.apply_eq hR (hIJ ht) (hΘ t ht)]
      simp [M, Matrix.mulVec, dotProduct, Fintype.linearCombination_apply, map_sum])
  have hU := eqOn_linearODE hI hIc.ordConnected hM (hd Φ hΦ hΦd) (hd Ψ hΨ hΨd) ht₀
    (funext fun i => LinearMap.congr_fun h₀ (U i))
  intro t ht
  refine LinearMap.ext fun u => ?_
  rw [h.apply_eq hR (hIJ ht) (hΦ t ht), h.apply_eq hR (hIJ ht) (hΨ t ht)]
  simp only [Fintype.linearCombination_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (congrFun (hU ht) i)

/-- **Parallel forms exist** where the quotients have constant dimension. -/
theorem exists_parallel (h : IsReduction n J 𝒲 U π) (hR : IsRelationFamilies n J R 𝒲)
    (hA : IsStableAlong n J 1 A 𝒲) (hJ : IsOpen J) (hJc : IsPreconnected J) (hn : n + 1 ≤ n)
    (hdim : ∀ s ∈ J, ∀ t ∈ J, Module.finrank ℂ (H ⧸ R s) = Module.finrank ℂ (H ⧸ R t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) {Φ₀ : Module.Dual ℂ H} (hΦ₀ : Φ₀ ∈ (R t₀).dualAnnihilator) :
    ∃ Φ : ℝ → Module.Dual ℂ H, Φ t₀ = Φ₀ ∧ (∀ t ∈ J, Φ t ∈ (R t).dualAnnihilator) ∧
      ∀ t ∈ J, ∀ u, HasDerivAt (fun s => Φ s u) (Φ t (A t u)) t := by
  classical
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  set Ψ := Fintype.linearCombination ℂ U
  set G := fun t => (π t).comp ((A t).comp Ψ) with hGdef
  have hS := h.isStableSpace hR hJ hn hA
  let M : ℝ → (ι → ℂ) →L[ℝ] ι → ℂ := fun t => ((Matrix.toLin' (Matrix.of fun i k =>
    G t (Pi.single i 1) k)).restrictScalars ℝ).toContinuousLinearMap
  have hM : ContinuousOn M J := by
    refine continuousOn_clm_apply.2 fun x => continuousOn_pi.2 fun i => ?_
    simp only [M, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact continuousOn_finsetSum _ fun k _ => ContinuousOn.mul
      (continuousOn_pi.1 (hS.connection _).continuousOn k) continuousOn_const
  obtain ⟨f, hf₀, hf⟩ := exists_linearODE hJ hJc.ordConnected hM
    (continuousOn_const (c := (0 : ι → ℂ))) ht₀ (fun i => Φ₀ (Ψ (Pi.single i 1)))
  let F : ℝ → (ι → ℂ) →ₗ[ℂ] ℂ := fun t => (Pi.basisFun ℂ ι).constr ℂ (f t)
  have hFapply : ∀ t v, F t v = ∑ i, v i * f t i := fun t v => by
    simp [F, Module.Basis.constr_apply_fintype]
  have hF : ∀ v, ∀ t ∈ J, HasDerivAt (fun s => F s v) (F t (G t v)) t := fun v t ht => by
    simp only [hFapply]
    refine (HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 (hf t ht) i).const_mul (v i)
      ).congr_deriv ?_
    have e : G t v = ∑ i, v i • G t (Pi.single i 1) := by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp only [map_sum, map_smul]
    simp only [e, M, add_zero, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have hF₀ : ∀ v, F t₀ v = Φ₀ (Ψ v) := fun v => by
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [hFapply, hf₀, map_sum]
  have hkill : ∀ t ∈ J, ∀ v, Ψ v ∈ R t → F t v = 0 := fun t ht v hv =>
    apply_eq_zero_of_parallel hJ hJc hn0 hS (fun a ha b hb => by
      have h1 := h.finrank_quotient_add hR ha
      have h2 := h.finrank_quotient_add hR hb
      have h3 := hdim a ha b hb
      omega) hF ht₀ (fun w hw => by
      rw [h.valueSpace_coefficientRelations hR ht₀] at hw
      rw [hF₀]
      exact (Submodule.mem_dualAnnihilator Φ₀).1 hΦ₀ _ hw) t ht v
      (by rwa [h.valueSpace_coefficientRelations hR ht])
  have hker : ∀ t ∈ J, ∀ r ∈ R t, F t (π t r) = 0 := fun t ht r hr => hkill t ht _ (by
    have := (R t).sub_mem hr (h.sub_mem hR ht r)
    rwa [sub_sub_cancel] at this)
  refine ⟨fun t => (F t).comp (π t), ?_, fun t ht => (Submodule.mem_dualAnnihilator _).2
    fun r hr => hker t ht r hr, fun t ht u => ?_⟩
  · exact LinearMap.ext fun u => by
      rw [LinearMap.comp_apply, hF₀, ← h.apply_eq hR ht₀ hΦ₀]
  obtain ⟨a', ha', had⟩ := exists_hasWeakLineDerivAt hJ hn (1 : ℝ)
    (pi_mem_finiteFamilies (h.contDiffOn u))
  have h1 := hasLineDerivAt_one_iff.1 (hasLineDerivAt_apply_family (φ := F)
    (φ' := fun v => F t (G t v)) hJ hn0 ht (fun v => hasLineDerivAt_one_iff.2 (hF v t ht))
    (pi_mem_finiteFamilies (h.contDiffOn u)) (had t ht))
  refine h1.congr_deriv ?_
  obtain ⟨w', -, hd, hw⟩ := hA.stable _ (h.residual u)
  have hw'e : w' t = -Ψ (a' t) := (hd t ht).unique fun φ => by
    have h2 : HasDerivAt (fun s : ℝ => φ (Ψ (π (t + s • 1) u))) (φ (Ψ (a' t))) 0 :=
      (had t ht (φ.comp Ψ) :)
    simpa only [HasLineDerivAt, map_sub, map_neg] using! h2.const_sub (φ u)
  have hz := hker t ht _ (hR.mem _ hw t ht)
  rw [hw'e] at hz
  rw [map_add, map_neg, h.apply_vector] at hz
  simp only [map_add, map_sub, map_neg] at hz
  simp only [LinearMap.comp_apply, hGdef]
  linear_combination (-1 : ℂ) * hz

end IsReduction

end FarTopology.ConformalBlocks

end
