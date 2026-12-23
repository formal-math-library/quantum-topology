/-
Test cycles at the sections.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Counts
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Discs
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Families

/-!
# Test cycles at the sections

Small discs in the coordinate of the colliding points cross the sections once.  Where the families
count points the push forwards of the unit class have the value `1` on them, and a cocycle
vanishing off the first section has one value on all small discs, over all moduli.

## Main results

* `dense_torusClass_one`, `dense_torusClass_two`: the centres of the discs are dense.
* `exists_value_collision_eq`: the common value.
* `eventually_value_collision₂`, `exists_value_collision₃`: the discs and the value `1`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Filter Topology Set Metric Function
open ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Moduli

variable {B : StableNodalCurve 0 3}

/-- **One value on all small discs** of two moduli. -/
theorem exists_value_collision_eq {τA τB : ℂ} (hA : 0 < τA.im) (hB : 0 < τB.im)
    {α : Fin 3 → ℂ} (hαp : IsPositiveTriangle α) (hα : ∀ i, ‖α i‖ < 1) :
    ∃ ρ > (0 : ℝ), ∀ cA ∈ Ioo 0 ρ, ∀ cB ∈ Ioo 0 ρ,
      ∀ σA σB, IsDisc (fun z => collision₂ B ![(cA : ℝ) * z, τA]) α σA →
        IsDisc (fun z => collision₂ B ![(cB : ℝ) * z, τB]) α σB →
          ∀ T : singularCochain (StableNodalCurve.Moduli 1 2) ℂ 2,
            IsRelCocycleOn (range (sectionFst B)) univ T → T σA = T σB := by
  set path : unitInterval → ℂ := fun s => (1 - (s : ℝ) : ℂ) * τA + (s : ℝ) * τB
  have hpath : ∀ s, 0 < (path s).im := fun s => by
    have h := (convex_halfSpace_im_gt 0) (show τA ∈ {z | 0 < Complex.im z} from hA)
      (show τB ∈ {z | 0 < Complex.im z} from hB) (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)
    simpa [path, Complex.real_smul] using h
  have hev : ∀ᶠ ζ in 𝓝 (0 : ℂ), ∀ s ∈ (univ : Set unitInterval), IsGood₂ B ![ζ, path s] :=
    isCompact_univ.eventually_forall_of_forall_eventually fun s _ =>
      ((by fun_prop : Continuous fun z : ℂ × unitInterval => (![z.1, path z.2] : Fin 2 → ℂ)).tendsto
        ((0 : ℂ), s)).eventually (eventually_isGood₂ (hpath s))
  obtain ⟨ρ, hρ, hgood⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨ρ, hρ, fun cA hcA cB hcB σA σB hσA hσB T hT => ?_⟩
  set r : unitInterval → ℝ := fun s => (1 - (s : ℝ)) * cA + (s : ℝ) * cB
  have hr : ∀ s, 0 < r s ∧ r s < ρ := fun s =>
    (convex_Ioo 0 ρ) hcA hcB (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)
  have hz : ∀ s, ∀ z : ℂ, ‖z‖ < 1 → IsGood₂ B ![(r s : ℂ) * z, path s] := fun s z hz =>
    hgood _ (mem_ball_zero_iff.2 (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr s).1.le]
      exact (mul_lt_of_lt_one_right (hr s).1 hz).trans (hr s).2)) s (mem_univ _)
  refine hσA.value_eq_of_family hσB hαp hα hT
    (F := fun s z => collision₂ B ![(r s : ℂ) * z, path s]) ?_ (fun s z hz' h => ?_)
    (fun z _ => by simp [r, path]) fun z _ => by simp [r, path]
  · rintro ⟨s, z⟩ ⟨-, hz'⟩
    exact ((hz s z (mem_ball_zero_iff.1 hz')).1.comp_of_eq
      (f := fun p : unitInterval × ℂ => (![(r p.1 : ℂ) * p.2, path p.1] : Fin 2 → ℂ))
      (Continuous.continuousAt (by fun_prop)) rfl).continuousWithinAt
  · simpa [(hr s).1.ne'] using (hz s z hz').mem_range_iff.1 h

/-- The classes of one-pointed tori with generic moduli are dense. -/
theorem dense_torusClass_one :
    Dense (X := StableNodalCurve.Moduli 1 1) {x |
      ∃ τ : ℂ, 0 < τ.im ∧ IsGenericModulus τ ∧ torusClass τ ![0] = x} := by
  refine fun x => closure_minimal ?_ isClosed_closure
    (dense_smooth (g := 1) (n := 1) exists_modelFamily x)
  rintro _ ⟨C, hC, rfl⟩
  obtain ⟨τ, hτ, a, ha, hCt⟩ := exists_isPointedTorus_of_smooth C hC 0
  obtain rfl : a = ![0] := funext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0, ha]; rfl
  rw [← torusClass_eq hCt]
  refine mem_closure_iff.2 fun O hO hmem => ?_
  obtain ⟨t, hgen, ht⟩ := dense_isGenericModulus.exists_mem_open
    ((isOpen_interior).inter (isOpen_lt continuous_const Complex.continuous_im))
    ⟨τ, mem_interior_iff_mem_nhds.2 ((continuousAt_torusClass_one hτ).preimage_mem_nhds
      (hO.mem_nhds hmem)), hτ⟩
  exact ⟨_, (interior_subset ht.1 : t ∈ (fun τ => torusClass τ ![0]) ⁻¹' O), t, ht.2, hgen, rfl⟩

/-- The classes of two-pointed tori with generic moduli and rigid points are dense. -/
theorem dense_torusClass_two :
    Dense (X := StableNodalCurve.Moduli 1 2) {y | ∃ τ u : ℂ, 0 < τ.im ∧ IsGenericModulus τ ∧
      IsRigidPoint τ u ∧ torusClass τ ![u, 0] = y} := by
  refine fun x => closure_minimal ?_ isClosed_closure
    (dense_smooth (g := 1) (n := 2) exists_modelFamily x)
  rintro _ ⟨C, hC, rfl⟩
  obtain ⟨τ, hτ, a, ha, hCt⟩ := exists_isPointedTorus_of_smooth C hC 1
  have hadm := hCt.isAdmissibleTorus hτ
  have ha' : a = ![a 0, 0] := funext fun i => by fin_cases i <;> simp [ha]
  rw [← torusClass_eq hCt, ha']
  have hu : ¬IsPeriod τ (a 0) := fun h => absurd (hadm.2 1 0 (by simpa [ha] using h)) (by decide)
  refine mem_closure_iff.2 fun O hO hmem => ?_
  obtain ⟨U, V, hU, hτU, hV, huV, hsub⟩ := mem_nhds_prod_iff'.1
    ((continuousAt_torusClass_two hτ hu).preimage_mem_nhds (hO.mem_nhds hmem))
  obtain ⟨t, hgen, ht⟩ := dense_isGenericModulus.exists_mem_open
    (hU.inter (isOpen_lt continuous_const Complex.continuous_im)) ⟨τ, hτU, hτ⟩
  obtain ⟨w, hwr, hw⟩ := (dense_isRigidPoint t).exists_mem_open hV ⟨_, huV⟩
  exact ⟨_, hsub (mk_mem_prod ht.1 hw), t, w, ht.2, hgen, hwr, rfl⟩

section Values

variable {wX : StableNodalCurve.Moduli 1 1 → ℕ}
  {cX : StableNodalCurve.Moduli 1 1 → OrbifoldChart 1 (StableNodalCurve.Moduli 1 1)}
  {wY : StableNodalCurve.Moduli 1 2 → ℕ}
  {cY : StableNodalCurve.Moduli 1 2 → OrbifoldChart 2 (StableNodalCurve.Moduli 1 2)}
  [T2Space (StableNodalCurve.Moduli 1 1)] [CompactSpace (StableNodalCurve.Moduli 1 1)]
  [T2Space (StableNodalCurve.Moduli 1 2)] [CompactSpace (StableNodalCurve.Moduli 1 2)]

/-- **Small discs across the first section**, with the value `1` of its class. -/
theorem eventually_value_collision₂ (hX : IsOrbifoldAtlas wX cX) (hY : IsOrbifoldAtlas wY cY)
    {c : singularCohomologyB ℂ (StableNodalCurve.Moduli 1 2) ℂ 2}
    (hc : IsPushforward (sectionFst B) hX.integral hY.integral 1 (ComplexCohomology.of 2 c))
    {τ₀ : ℂ} (h₀ : 0 < τ₀.im)
    (hψ : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), IsOpenEmbedding (fun b : ball (0 : Fin 1 → ℂ) 1 =>
        torusClass (τ₀ + r * b.1 0) ![0]) ∧
      CountsPoint (fun b : ball (0 : Fin 1 → ℂ) 1 => torusClass (τ₀ + r * b.1 0) ![0]) 2
        hX.integral)
    (hφ : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), CountsPoint (fun b : ball (0 : Fin 2 → ℂ) 1 =>
      collision₂ B ![r * b.1 0, τ₀ + r * b.1 1]) 2 hY.integral)
    {α : Fin 3 → ℂ} (hαp : IsPositiveTriangle α) (hα : ∀ i, ‖α i‖ < 1)
    {O : Set (StableNodalCurve.Moduli 1 2)} (hO : IsOpen O)
    (hmem : collision₂ B ![0, τ₀] ∈ O) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∃ σ, IsDisc (fun z => collision₂ B ![(r : ℝ) * z, τ₀]) α σ ∧
      Finsupp.single σ 1 ∈ singularChainsIn _ O 2 ∧
      singularChainBoundary _ 2 (Finsupp.single σ 1) ∈
        singularChainsIn _ (O \ range (sectionFst B)) 1 ∧
      ∀ T : singularCocyclesB ℂ (StableNodalCurve.Moduli 1 2) ℂ 2, Submodule.Quotient.mk T = c →
        IsRelCocycleOn (range (sectionFst B)) univ T.1 → T.1 σ = 1 := by
  have hev : ∀ᶠ v in 𝓝 (![0, τ₀] : Fin 2 → ℂ), IsGood₂ B v ∧ collision₂ B v ∈ O :=
    (eventually_isGood₂ h₀).and
      (((eventually_isGood₂ (B := B) h₀).self_of_nhds.1).eventually_mem (hO.mem_nhds hmem))
  filter_upwards [eventually_forall_ball hev, hψ, hφ, self_mem_nhdsWithin]
    with r hr ⟨hψe, hψc⟩ hφc (hrpos : 0 < r)
  have hb : ∀ b : Fin 2 → ℂ, ‖b‖ < 1 →
      IsGood₂ B ![r * b 0, τ₀ + r * b 1] ∧
        collision₂ B ![r * b 0, τ₀ + r * b 1] ∈ O := fun b hb => by
    convert hr b (mem_ball_zero_iff.2 hb) using 3 <;> (funext i; fin_cases i <;> simp)
  have hz : ∀ z : ℂ, ‖z‖ < 1 →
      IsGood₂ B ![r * z, τ₀] ∧ collision₂ B ![r * z, τ₀] ∈ O := fun z hz => by
    simpa using hb ![z, 0] ((pi_norm_lt_iff one_pos).2 fun i => by fin_cases i <;> simp [hz])
  obtain ⟨σ, hσ⟩ := exists_isDisc hα (f := fun z => collision₂ B ![(r : ℝ) * z, τ₀]) fun z hz' =>
    ((hz z (mem_ball_zero_iff.1 hz')).1.1.comp_of_eq
      (f := fun z : ℂ => (![(r : ℂ) * z, τ₀] : Fin 2 → ℂ))
      (Continuous.continuousAt (by fun_prop)) rfl).continuousWithinAt
  obtain ⟨h₁, h₂⟩ := hσ.mem_singularChainsIn hαp hα (fun z hz' => (hz z hz').2)
    fun z hz' h => by simpa [hrpos.ne'] using (hz z hz').1.mem_range_iff.1 h
  refine ⟨σ, hσ, h₁, h₂, fun T hT hTrel => hσ.value_eq_one hX one_ne_zero
    (q := forgetFst) (ContinuousMap.ext forgetFst_sectionFst) (hT ▸ hc) hTrel
    (φ := fun b : ball (0 : Fin 2 → ℂ) 1 => collision₂ B ![r * b.1 0, τ₀ + r * b.1 1])
    ?_ hψe (fun b => ?_) (fun b => ?_) two_ne_zero hφc hψc hαp hα fun b hb0 => ?_⟩
  · exact continuous_iff_continuousAt.2 fun b => (hb b.1 (mem_ball_zero_iff.1 b.2)).1.1.comp_of_eq
      (f := fun b : ball (0 : Fin 2 → ℂ) 1 => (![r * b.1 0, τ₀ + r * b.1 1] : Fin 2 → ℂ))
      (Continuous.continuousAt ((by fun_prop : Continuous fun x : Fin 2 → ℂ =>
        (![r * x 0, τ₀ + r * x 1] : Fin 2 → ℂ)).comp continuous_subtype_val)) rfl
  · exact (hb b.1 (mem_ball_zero_iff.1 b.2)).1.forgetFst_collision
  · exact (hb b.1 (mem_ball_zero_iff.1 b.2)).1.mem_range_iff.trans
      (by simp [hrpos.ne'])
  · have : b.1 1 = 0 := congrFun hb0 0
    simp [this]

variable {wW : StableNodalCurve.Moduli 1 3 → ℕ}
  {cW : StableNodalCurve.Moduli 1 3 → OrbifoldChart 3 (StableNodalCurve.Moduli 1 3)}
  [T2Space (StableNodalCurve.Moduli 1 3)] [CompactSpace (StableNodalCurve.Moduli 1 3)]

/-- **Small discs across the second section**, with the value `1` of its class and of the
pull-back of the class of the first section along forgetting the first point. -/
theorem exists_value_collision₃ (hX : IsOrbifoldAtlas wX cX) (hY : IsOrbifoldAtlas wY cY)
    (hW : IsOrbifoldAtlas wW cW) {c : singularCohomologyB ℂ (StableNodalCurve.Moduli 1 2) ℂ 2}
    (hc : IsPushforward (sectionFst B) hX.integral hY.integral 1 (ComplexCohomology.of 2 c))
    {c₂ : singularCohomologyB ℂ (StableNodalCurve.Moduli 1 3) ℂ 2}
    (hc₂ : IsPushforward (sectionSnd B) hY.integral hW.integral 1 (ComplexCohomology.of 2 c₂))
    {τ₀ u₀ : ℂ} (h₀ : 0 < τ₀.im) (hu : IsRigidPoint τ₀ u₀)
    (hψ₁ : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), IsOpenEmbedding (fun b : ball (0 : Fin 1 → ℂ) 1 =>
        torusClass (τ₀ + r * b.1 0) ![0]) ∧
      CountsPoint (fun b : ball (0 : Fin 1 → ℂ) 1 => torusClass (τ₀ + r * b.1 0) ![0]) 2
        hX.integral)
    (hφ₂ : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), CountsPoint (fun b : ball (0 : Fin 2 → ℂ) 1 =>
      collision₂ B ![r * b.1 0, τ₀ + r * b.1 1]) 2 hY.integral)
    (hψ₂ : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), IsOpenEmbedding (fun b : ball (0 : Fin 2 → ℂ) 1 =>
        torusClass (τ₀ + r * b.1 0) ![u₀ + r * b.1 1, 0]) ∧
      CountsPoint (fun b : ball (0 : Fin 2 → ℂ) 1 =>
        torusClass (τ₀ + r * b.1 0) ![u₀ + r * b.1 1, 0]) 1 hY.integral)
    (hφ₃ : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), CountsPoint (fun b : ball (0 : Fin 3 → ℂ) 1 =>
      collision₃ B ![r * b.1 0, τ₀ + r * b.1 1, u₀ + r * b.1 2]) 1 hW.integral)
    {α : Fin 3 → ℂ} (hαp : IsPositiveTriangle α) (hα : ∀ i, ‖α i‖ < 1)
    {O : Set (StableNodalCurve.Moduli 1 3)} (hO : IsOpen O)
    (hmem : collision₃ B ![0, τ₀, u₀] ∈ O) :
    ∃ σ,
      Finsupp.single σ 1 ∈ singularChainsIn _ O 2 ∧
      singularChainBoundary _ 2 (Finsupp.single σ 1) ∈
        singularChainsIn _ (O \ range (sectionSnd B)) 1 ∧
      (∀ T : singularCocyclesB ℂ (StableNodalCurve.Moduli 1 2) ℂ 2, Submodule.Quotient.mk T = c →
        IsRelCocycleOn (range (sectionFst B)) univ T.1 →
          Finsupp.linearCombination ℤ T.1
            (singularChainPush 2 forgetFstThree (Finsupp.single σ 1)) = 1) ∧
      ∀ T : singularCocyclesB ℂ (StableNodalCurve.Moduli 1 3) ℂ 2, Submodule.Quotient.mk T = c₂ →
        IsRelCocycleOn (range (sectionSnd B)) univ T.1 →
          Finsupp.linearCombination ℤ T.1 (Finsupp.single σ 1) = 1 := by
  have hev : ∀ᶠ v in 𝓝 (![0, τ₀, u₀] : Fin 3 → ℂ), IsGood₃ B v ∧ collision₃ B v ∈ O :=
    (eventually_isGood₃ h₀ hu).and
      (((eventually_isGood₃ (B := B) h₀ hu).self_of_nhds.1).eventually_mem (hO.mem_nhds hmem))
  refine (Filter.eventually_const (f := 𝓝[>] (0 : ℝ))).1 ?_
  filter_upwards [eventually_forall_ball hev,
    eventually_value_collision₂ hX hY hc h₀ hψ₁ hφ₂ hαp hα isOpen_univ (mem_univ _),
    hψ₂, hφ₃, self_mem_nhdsWithin] with r hr ⟨σ₂, hσ₂, _, _, hval₂⟩ ⟨hψe, hψc⟩ hφc (hrpos : 0 < r)
  have hb : ∀ b : Fin 3 → ℂ, ‖b‖ < 1 →
      IsGood₃ B ![r * b 0, τ₀ + r * b 1, u₀ + r * b 2] ∧
        collision₃ B ![r * b 0, τ₀ + r * b 1, u₀ + r * b 2] ∈ O := fun b hb => by
    convert hr b (mem_ball_zero_iff.2 hb) using 3 <;> (funext i; fin_cases i <;> simp)
  have hz : ∀ z : ℂ, ‖z‖ < 1 →
      IsGood₃ B ![r * z, τ₀, u₀] ∧ collision₃ B ![r * z, τ₀, u₀] ∈ O := fun z hz => by
    simpa using hb ![z, 0, 0]
      ((pi_norm_lt_iff one_pos).2 fun i => by fin_cases i <;> simp [hz])
  obtain ⟨σ, hσ⟩ := exists_isDisc hα (f := fun z => collision₃ B ![(r : ℝ) * z, τ₀, u₀])
    fun z hz' => ((hz z (mem_ball_zero_iff.1 hz')).1.1.comp_of_eq
      (f := fun z : ℂ => (![(r : ℂ) * z, τ₀, u₀] : Fin 3 → ℂ))
      (Continuous.continuousAt (by fun_prop)) rfl).continuousWithinAt
  obtain ⟨h₁, h₂⟩ := hσ.mem_singularChainsIn hαp hα (fun z hz' => (hz z hz').2)
    fun z hz' h => by simpa [hrpos.ne'] using (hz z hz').1.mem_range_iff.1 h
  refine ⟨σ, h₁, h₂, fun T hT hTrel => ?_, fun T hT hTrel => ?_⟩
  · obtain ⟨σ', hpush, hσ'⟩ := hσ.push forgetFstThree
    rw [hpush, Finsupp.linearCombination_single, one_smul]
    refine Eq.trans (congrArg T.1 (SingularSimplex.ext_toMap fun t => ?_)) (hval₂ T hT hTrel)
    rw [hσ', hσ₂]
    exact (hz _ (norm_affine_triangle_lt_one hα t)).1.forgetFst_collision
  rw [Finsupp.linearCombination_single, one_smul]
  refine hσ.value_eq_one hY two_ne_zero (q := forgetLastThree)
    (ContinuousMap.ext forgetLastThree_sectionSnd)
    (hT ▸ hc₂) hTrel
    (φ := fun b : ball (0 : Fin 3 → ℂ) 1 =>
      collision₃ B ![r * b.1 0, τ₀ + r * b.1 1, u₀ + r * b.1 2])
    ?_ hψe (fun b => ?_) (fun b => ?_) one_ne_zero hφc hψc hαp hα fun b hb0 => ?_
  · exact continuous_iff_continuousAt.2 fun b => (hb b.1 (mem_ball_zero_iff.1 b.2)).1.1.comp_of_eq
      (f := fun b : ball (0 : Fin 3 → ℂ) 1 =>
        (![r * b.1 0, τ₀ + r * b.1 1, u₀ + r * b.1 2] : Fin 3 → ℂ))
      (Continuous.continuousAt ((by fun_prop : Continuous fun x : Fin 3 → ℂ =>
        (![r * x 0, τ₀ + r * x 1, u₀ + r * x 2] : Fin 3 → ℂ)).comp continuous_subtype_val)) rfl
  · exact (hb b.1 (mem_ball_zero_iff.1 b.2)).1.forgetLast_collision
  · exact (hb b.1 (mem_ball_zero_iff.1 b.2)).1.mem_range_iff.trans (by simp [hrpos.ne'])
  · have h1 : b.1 1 = 0 := congrFun hb0 0
    have h2 : b.1 2 = 0 := congrFun hb0 1
    simp [h1, h2]

end Values

end StableMappingClass.Moduli
