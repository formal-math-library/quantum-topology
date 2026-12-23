/-
Charts of the orbits in a representation space.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Orbit.OrbitCohomology
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CochainSheaf.LocallyContractible

/-!
# Charts of the orbits

When the reducible representations are diagonalisable an orbit is `SL₂(ℂ)/±1`, a level set of the
trace with two different eigenvalues, or a point, so it has charts in a real normed space. With a
countable group the space of representations is metrizable. So on an orbit sheaf cohomology is
singular cohomology.

## Main results

* `FarTopology.SkeinFloer.metrizableSpace_repTopology`
* `FarTopology.SkeinFloer.isLocalHomeomorph_orbitMap`
* `FarTopology.SkeinFloer.exists_contractible_opens_le_conjOrbit`
-/

open Matrix CharacterVariety TopologicalSpace Topology
open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

/-- The space of representations of a countable group is metrizable. -/
theorem metrizableSpace_repTopology {G : Type*} [Group G] [Countable G] :
    @MetrizableSpace (G →* SL(2, ℂ)) (repTopology G) := by
  let _ := repTopology G
  have : MetrizableSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (MetrizableSpace (Fin 2 → Fin 2 → ℂ))
  have := CochainSheaf.metrizableSpace_pi_of_countable (A := fun _ : G => Matrix (Fin 2) (Fin 2) ℂ)
  refine IsEmbedding.metrizableSpace
    (f := fun (η : G →* SL(2, ℂ)) (g : G) => (η g).1) ⟨⟨rfl⟩, fun η τ h => ?_⟩
  exact MonoidHom.ext fun g => Subtype.ext (congrFun h g)

/-- `SL₂(ℂ)` has charts in `ℂ³`. -/
theorem exists_chart_sl (x : SL(2, ℂ)) :
    ∃ e : OpenPartialHomeomorph SL(2, ℂ) (ℂ × ℂ × ℂ), x ∈ e.source := by
  let e : OpenPartialHomeomorph SL(2, ℂ) (ℂ × ℂ × ℂ) :=
    { toFun := fun g => (g.1 0 0, g.1 0 1, g.1 1 0)
      invFun := fun v => if h : v.1 = 0 then 1 else
        ⟨!![v.1, v.2.1; v.2.2, (1 + v.2.1 * v.2.2) / v.1], by
          rw [det_fin_two_of]; field_simp; ring⟩
      source := {g | g.1 0 0 ≠ 0}
      target := {v | v.1 ≠ 0}
      map_source' := fun g hg => hg
      map_target' := fun v (hv : v.1 ≠ 0) h0 =>
        hv ((congrArg (fun g : SL(2, ℂ) => g.1 0 0) (dif_neg hv)).symm.trans h0)
      left_inv' := fun g (hg : g.1 0 0 ≠ 0) => by
        have hdet := g.det_coe
        rw [det_fin_two] at hdet
        refine (dif_neg hg).trans (Subtype.ext (Matrix.ext fun i j => ?_))
        fin_cases i <;> fin_cases j
        · rfl
        · rfl
        · rfl
        · change (1 + g.1 0 1 * g.1 1 0) / g.1 0 0 = g.1 1 1
          rw [div_eq_iff hg]
          linear_combination -hdet
      right_inv' := fun v (hv : v.1 ≠ 0) => by simp [hv]
      open_source := isOpen_ne_fun (continuous_entry 0 0) continuous_const
      open_target := isOpen_ne_fun continuous_fst continuous_const
      continuousOn_toFun :=
        ((continuous_entry 0 0).prodMk
          ((continuous_entry 0 1).prodMk (continuous_entry 1 0))).continuousOn
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine (IsInducing.subtypeVal : IsInducing (Subtype.val :
          SL(2, ℂ) → Matrix (Fin 2) (Fin 2) ℂ)).continuous_iff.2 ?_
        have h : Continuous fun v : {v : ℂ × ℂ × ℂ | v.1 ≠ 0} =>
            !![v.1.1, v.1.2.1; v.1.2.2, (1 + v.1.2.1 * v.1.2.2) / v.1.1] :=
          continuous_matrix fun i j => by
            fin_cases i <;> fin_cases j <;> first
              | exact continuous_fst.comp continuous_subtype_val
              | exact continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
              | exact continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
              | exact Continuous.div (by fun_prop) (by fun_prop) fun v => v.2
        refine h.congr fun v => Eq.symm ?_
        exact congrArg Subtype.val (dif_neg v.2) }
  refine ⟨(Homeomorph.mulLeft x⁻¹).transOpenPartialHomeomorph e, ?_⟩
  change (x⁻¹ * x).1 0 0 ≠ 0
  simp [inv_mul_cancel]

/-- A regular level set of the trace in `SL₂(ℂ)` has charts in `ℂ²`. -/
theorem exists_chart_traceLevel {t : ℂ} (ht : t ^ 2 ≠ 4)
    (x : {A : SL(2, ℂ) | Matrix.trace A.1 = t}) :
    ∃ e : OpenPartialHomeomorph {A : SL(2, ℂ) | Matrix.trace A.1 = t} (ℂ × ℂ),
      x ∈ e.source := by
  have ha : ∀ g : {A : SL(2, ℂ) | Matrix.trace A.1 = t}, g.1.1 1 1 = t - g.1.1 0 0 := fun g => by
    rw [eq_sub_iff_add_eq', ← Matrix.trace_fin_two]
    exact g.2
  let one : {A : SL(2, ℂ) | Matrix.trace A.1 = t} :=
    ⟨⟨!![0, -1; 1, t], by simp⟩, by
      change Matrix.trace (!![0, -1; 1, t] : Matrix (Fin 2) (Fin 2) ℂ) = t
      simp [Matrix.trace_fin_two]⟩
  let e : OpenPartialHomeomorph {A : SL(2, ℂ) | Matrix.trace A.1 = t} (ℂ × ℂ) :=
    { toFun := fun g => (g.1.1 0 0, g.1.1 1 0)
      invFun := fun v => if h : v.2 = 0 then one else
        ⟨⟨!![v.1, (v.1 * (t - v.1) - 1) / v.2; v.2, t - v.1], by
          rw [det_fin_two_of]; field_simp; ring⟩, by
          change Matrix.trace (!![v.1, _; v.2, t - v.1] : Matrix (Fin 2) (Fin 2) ℂ) = t
          simp [Matrix.trace_fin_two]⟩
      source := {g | g.1.1 1 0 ≠ 0}
      target := {v | v.2 ≠ 0}
      map_source' := fun g hg => hg
      map_target' := fun v (hv : v.2 ≠ 0) h0 =>
        hv ((congrArg (fun g : {A : SL(2, ℂ) | Matrix.trace A.1 = t} => g.1.1 1 0)
          (dif_neg hv)).symm.trans h0)
      left_inv' := fun g (hg : g.1.1 1 0 ≠ 0) => by
        have hdet := g.1.det_coe
        rw [det_fin_two, ha g] at hdet
        refine (dif_neg hg).trans (Subtype.ext (Subtype.ext (Matrix.ext fun i j => ?_)))
        fin_cases i <;> fin_cases j
        · rfl
        · change (g.1.1 0 0 * (t - g.1.1 0 0) - 1) / g.1.1 1 0 = g.1.1 0 1
          rw [div_eq_iff hg]
          linear_combination hdet
        · rfl
        · exact (ha g).symm
      right_inv' := fun v (hv : v.2 ≠ 0) => by simp [hv]
      open_source := isOpen_ne_fun ((continuous_entry 1 0).comp continuous_subtype_val)
        continuous_const
      open_target := isOpen_ne_fun continuous_snd continuous_const
      continuousOn_toFun := (((continuous_entry 0 0).comp continuous_subtype_val).prodMk
          ((continuous_entry 1 0).comp continuous_subtype_val)).continuousOn
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine ((IsInducing.subtypeVal : IsInducing (Subtype.val :
          SL(2, ℂ) → Matrix (Fin 2) (Fin 2) ℂ)).comp (IsInducing.subtypeVal :
          IsInducing (Subtype.val : {A : SL(2, ℂ) | Matrix.trace A.1 = t} → SL(2, ℂ)))
            ).continuous_iff.2 ?_
        have h : Continuous fun v : {v : ℂ × ℂ | v.2 ≠ 0} =>
            !![v.1.1, (v.1.1 * (t - v.1.1) - 1) / v.1.2; v.1.2, t - v.1.1] :=
          continuous_matrix fun i j => by
            fin_cases i <;> fin_cases j <;> first
              | exact continuous_fst.comp continuous_subtype_val
              | exact continuous_snd.comp continuous_subtype_val
              | exact continuous_const.sub (continuous_fst.comp continuous_subtype_val)
              | exact Continuous.div (by fun_prop) (by fun_prop) fun v => v.2
        refine h.congr fun v => Eq.symm ?_
        exact congrArg (Subtype.val ∘ Subtype.val) (dif_neg v.2) }
  obtain ⟨P, hP⟩ := exists_conj_eq_companion (show Matrix.trace x.1.1 ^ 2 ≠ 4 by rwa [x.2])
  let f : {A : SL(2, ℂ) | Matrix.trace A.1 = t} ≃ₜ {A : SL(2, ℂ) | Matrix.trace A.1 = t} :=
    ((Homeomorph.mulLeft P⁻¹).trans (Homeomorph.mulRight P)).subtype fun A => by
      change Matrix.trace A.1 = t ↔ Matrix.trace (P⁻¹ * A * P).1 = t
      rw [SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← SpecialLinearGroup.coe_mul,
        ← mul_assoc, mul_inv_cancel, one_mul]
  refine ⟨f.transOpenPartialHomeomorph e, ?_⟩
  have hval : (f x).1.1 = !![0, -1; 1, t] := by
    change (P⁻¹ * x.1 * P).1 = _
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, mul_assoc, hP, ← mul_assoc,
      ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one, one_mul,
      show Matrix.trace x.1.1 = t from x.2]
  change (f x).1.1 1 0 ≠ 0
  rw [hval]
  simp

variable {G : Type} [Group G]

/-- The orbit map of an irreducible representation is a local homeomorphism. -/
theorem isLocalHomeomorph_orbitMap {ρ : G →* SL(2, ℂ)}
    (hρ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v) :
    @IsLocalHomeomorph _ _ _ (TopologicalSpace.induced Subtype.val (repTopology G))
      (orbitMap ρ) := by
  let _ := repTopology G
  have hq := isQuotientMap_orbitMap hρ
  have hneg : Continuous fun A : SL(2, ℂ) => -A :=
    (IsInducing.subtypeVal : IsInducing (Subtype.val :
      SL(2, ℂ) → Matrix (Fin 2) (Fin 2) ℂ)).continuous_iff.2
      (continuous_subtype_val.neg.congr fun A => (SpecialLinearGroup.coe_neg A).symm)
  have hfib : ∀ A B, orbitMap ρ A = orbitMap ρ B ↔ A = B ∨ A = -B := fun A B =>
    Subtype.ext_iff.trans (conjRep_eq_conjRep_iff hρ A B)
  have hopen : IsOpenMap (orbitMap ρ) := fun U hU => by
    rw [← hq.isOpen_preimage]
    have h : orbitMap ρ ⁻¹' (orbitMap ρ '' U) = U ∪ (fun A : SL(2, ℂ) => -A) ⁻¹' U := by
      ext A
      constructor
      · rintro ⟨B, hB, hBA⟩
        rcases (hfib B A).1 hBA with rfl | rfl
        · exact Or.inl hB
        · exact Or.inr hB
      · rintro (h | h)
        · exact ⟨A, h, rfl⟩
        · exact ⟨-A, h, (hfib _ _).2 (Or.inr rfl)⟩
    rw [h]
    exact hU.union (hU.preimage hneg)
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun A => ?_
  have hne : A ≠ -A := by
    intro h
    have hz : A.1 = -A.1 := by
      conv_lhs => rw [h]
      simp
    have hdet := A.det_coe
    have h0 : A.1 = 0 := Matrix.ext fun i j => by
      have hij := congrFun (congrFun hz i) j
      simp only [Matrix.neg_apply] at hij
      simp only [Matrix.zero_apply]
      linear_combination hij / 2
    rw [h0] at hdet
    simp at hdet
  obtain ⟨U, W, hUo, hWo, hAU, hAW, hUW⟩ := t2_separation hne
  have hopenV : IsOpen (U ∩ (fun B : SL(2, ℂ) => -B) ⁻¹' W) := hUo.inter (hWo.preimage hneg)
  refine ⟨_, hopenV.mem_nhds ⟨hAU, hAW⟩, ?_⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hq.continuous.comp continuous_subtype_val) (fun B C h => ?_)
    (hopen.comp hopenV.isOpenMap_subtype_val)
  rcases (hfib _ _).1 h with h | h
  · exact Subtype.ext h
  · refine absurd ?_ (Set.disjoint_left.1 hUW B.2.1)
    rw [h]
    exact C.2.2

variable (hd : ∀ τ : G →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
    ∀ g, ∃ k : ℂ, (τ g).1 *ᵥ v = k • v) →
    ∃ P : SL(2, ℂ), ∀ g, (P * τ g * P⁻¹).1 0 1 = 0 ∧ (P * τ g * P⁻¹).1 1 0 = 0)

include hd in
/-- **A space homeomorphic to an orbit has a basis of contractible open sets.** -/
theorem exists_contractible_opens_le_conjOrbit (ρ : G →* SL(2, ℂ)) {Z : Type*}
    [TopologicalSpace Z]
    (e : @Homeomorph Z (conjOrbit ρ) _ (TopologicalSpace.induced Subtype.val (repTopology G)))
    (x : Z) (U : Opens Z) (hx : x ∈ U) :
    ∃ W : Opens Z, W ≤ U ∧ x ∈ W ∧ ContractibleSpace W := by
  let _ := repTopology G
  rcases irreducible_or_regular_value_or_central hd ρ with h | ⟨g₀, h₀, hc⟩ | ⟨-, hsingle⟩
  · exact CochainSheaf.exists_contractible_opens_le
      (CochainSheaf.exists_chart_of_isLocalHomeomorph
        (e.symm.isLocalHomeomorph.comp (isLocalHomeomorph_orbitMap h))
        (e.symm.surjective.comp fun η => by
          obtain ⟨_, A, rfl⟩ := η
          exact ⟨A, rfl⟩)
        exists_chart_sl) x U hx
  · obtain ⟨e₁⟩ := nonempty_homeomorph_pointwiseOrbit ρ
    obtain ⟨e₂⟩ := nonempty_homeomorph_orbit_traceLevel ρ g₀ h₀ hc
    exact CochainSheaf.exists_contractible_opens_le
      (CochainSheaf.exists_chart_of_isLocalHomeomorph
        ((e.trans (e₁.trans e₂)).symm.isLocalHomeomorph)
        (e.trans (e₁.trans e₂)).symm.surjective (exists_chart_traceLevel h₀)) x U hx
  · have : Subsingleton (conjOrbit ρ) := by rw [hsingle]; infer_instance
    have : Subsingleton Z := e.toEquiv.subsingleton
    have : Unique (⊤ : Opens Z) := uniqueOfSubsingleton ⟨x, trivial⟩
    exact ⟨⊤, fun y _ => by rwa [Subsingleton.elim y x], trivial, inferInstance⟩

end FarTopology.SkeinFloer

end
