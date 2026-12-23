/-
The eigen signature of the classes supported in an invariant open set.
-/
import Canon.Lemmas.CassonGordon.Signature.ClassRepresentation
import Canon.Lemmas.CassonGordon.SliceBound.FixedWeight
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.TopologicalTheories.CG.Piece.EigenSignature
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The piece lemma

Let a finite commutative group act on a closed oriented 4-manifold, keep an open set `U`, and let
`χ` be a character with nontrivial square.  Let `n` cycles in `U` detect, with their translates,
the part of the pair `χ`, `χ⁻¹` of the real cohomology of `U`.  Then a weight negative on this
pair sees on the classes supported in `U` the signature of a nonsingular twisted Gram matrix of
`n` of them, and nothing if `n / 2` of them are isotropic and independent on the cycles of `U`.

## Main results

* `FarTopology.CG.signatureOn_weighted_classesIn_eq_gram`: the signature of a Gram matrix.
* `FarTopology.CG.signatureOn_weighted_classesIn_eq_self`: an isotropic half.
-/

open AlgebraicTopology MonoidAlgebra TensorProduct
open Knot.IsCassonGordonSignature (hermitianSignature)
open scoped ComplexConjugate

noncomputable section

namespace FarTopology.CG

/-- A functional which kills the common kernel of a family of functionals is in their span. -/
theorem mem_span_of_forall_eq_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {S : Set (Module.Dual K V)} {f : Module.Dual K V}
    (h : ∀ x, (∀ g ∈ S, g x = 0) → f x = 0) : f ∈ Submodule.span K S := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span K S),
    Submodule.mem_dualAnnihilator]
  intro x hx
  exact h x fun g hg => (Submodule.mem_dualCoannihilator x).1 hx g (Submodule.subset_span hg)

section Values

variable {Y : Type} [TopologicalSpace Y] {k : ℕ}

/-- The value of cochains on a chain, as a linear map. -/
def chainValue (R : Type) [CommRing R] (z : singularChain Y k) :
    singularCochain Y R k →ₗ[R] R :=
  z.sum fun σ n => (n : R) • LinearMap.proj σ

/-- The value of a cochain on a chain. -/
theorem chainValue_apply {R : Type} [CommRing R] (z : singularChain Y k)
    (φ : singularCochain Y R k) : chainValue R z φ = Finsupp.linearCombination ℤ φ z := by
  simp [chainValue, Finsupp.linearCombination_apply, Finsupp.sum]

/-- The value of the classes on a cycle. -/
def cycleValue (z : singularChain Y k) (hz : singularChainBoundary Y k z = 0) :
    singularCohomologyB ℚ Y ℚ k →ₗ[ℚ] ℚ :=
  Submodule.liftQ _ (chainValue ℚ z ∘ₗ (singularCocyclesB ℚ Y ℚ k).subtype) fun φ hφ => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, chainValue_apply]
    refine linearCombination_eq_zero_of_mem_coboundariesOn (W := Set.univ) ?_
      ((mem_singularChainsIn_iff z).2 fun _ _ _ => Set.mem_univ _) hz
    rw [coboundariesOn_univ]
    exact hφ

/-- The value of the class of a cocycle. -/
theorem cycleValue_cocycleClass {z : singularChain Y k} (hz : singularChainBoundary Y k z = 0)
    {φ : singularCochain Y ℚ k} (hφ : φ ∈ singularCocyclesB ℚ Y ℚ k) :
    cycleValue z hz (cocycleClass hφ) = Finsupp.linearCombination ℤ φ z :=
  chainValue_apply z φ

variable {G : Type} [CommGroup G] [MulAction G Y] [ContinuousConstSMul G Y]

/-- The image of a chain under an element of the group. -/
abbrev translate (g : G) (k : ℕ) : singularChain Y k →ₗ[ℤ] singularChain Y k :=
  singularChainPush k ((Homeomorph.smul g : Y ≃ₜ Y) : C(Y, Y))

/-- The translate of a cycle is a cycle. -/
theorem singularChainBoundary_translate (g : G) {z : singularChain Y (k + 1)}
    (hz : singularChainBoundary Y (k + 1) z = 0) :
    singularChainBoundary Y (k + 1) (translate g (k + 1) z) = 0 := by
  rw [singularChainBoundary_singularChainPush, hz, map_zero]

/-- The value of a translated class on a cycle. -/
theorem cycleValue_cohomologyRep {z : singularChain Y (k + 1)}
    (hz : singularChainBoundary Y (k + 1) z = 0) (g : G)
    (x : singularCohomologyB ℚ Y ℚ (k + 1)) :
    cycleValue z hz (cohomologyRep G Y (k + 1) g x) =
      cycleValue (translate g⁻¹ (k + 1) z) (singularChainBoundary_translate g⁻¹ hz) x := by
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq x
  rw [cohomologyRep_cocycleClass, cycleValue_cocycleClass, cycleValue_cocycleClass]
  exact linearCombination_singularCochainMap_eq (R := ℚ) _ _ φ z

end Values

section Piece

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  {O : singularChain Y 4 → Y → Prop} {G : Type} [CommGroup G] [Fintype G] [MulAction G Y]
  [ContinuousConstSMul G Y] {U : Set Y} {χ : G →* Circle} {g₀ : G} {ι : Type*} [Fintype ι]

/-- The real extension of a functional of a rational space. -/
abbrev realExtension {V : Type*} [AddCommGroup V] [Module ℚ V] (f : Module.Dual ℚ V) :
    ℝ ⊗[ℚ] V →ₗ[ℝ] ℝ :=
  LinearMap.liftBaseChange ℝ (Algebra.linearMap ℚ ℝ ∘ₗ f)

omit [Fintype ι] in
/-- **The realification of the classes supported in `U`.**  There are the isometries and the
signature of a weight at the pair, and detecting cycles detect the radical. -/
theorem exists_eigen_realification (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : Y ≃ₜ Y) : C(Y, Y)) O O) (hU : IsOpen U)
    (hinv : ∀ g : G, ∀ x ∈ U, g • x ∈ U) (χ : G →* Circle) (j : ℕ)
    (c : ι → singularChain Y 2) (hc : ∀ l, singularChainBoundary Y 2 (c l) = 0)
    (hgen : ∀ a : singularCochain Y ℝ 2, IsVanishingOn (singularCoboundary ℝ Y ℝ 2 a) U →
      (∀ l g, Finsupp.linearCombination ℤ a (translate (G := G) g 2 (c l)) = 0) →
      ∀ z ∈ singularChainsIn Y U 2, singularChainBoundary Y 2 z = 0 →
        ∑ g, ((χ g : ℂ) ^ j).re * Finsupp.linearCombination ℤ a (translate g 2 z) = 0)
    {q₁ : MonoidAlgebra ℚ G} (he₁ : q₁.mapDomain (·⁻¹) = q₁)
    (hq₁ : ∀ (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
      (C : LinearMap.BilinForm ℝ W) (τ : Representation ℝ G W), C.IsSymm →
      (∀ g x y, C (τ g x) (τ g y) = C x y) →
        LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
            (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q₁))) ⊤ =
          C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart χ τ j)) :
    let B := Oriented.selfPairing hO (k := 2) rfl
    let ρ := cohomologyRep G Y 2
    ∃ (σ : Representation ℝ G (ℝ ⊗[ℚ] ↥(classesIn U 2)))
      (C : LinearMap.BilinForm ℝ (ℝ ⊗[ℚ] ↥(classesIn U 2))) (L : ι → _ →ₗ[ℝ] ℝ),
      FiniteDimensional ℝ (ℝ ⊗[ℚ] ↥(classesIn U 2)) ∧ C.IsSymm ∧
      (∀ g x y, C (σ g x) (σ g y) = C x y) ∧
      (B.weighted ρ q₁).signatureOn (classesIn U 2) = B.signatureOn (classesIn U 2) -
        2 * C.signatureOn (LinearMap.BilinForm.eigenPart χ σ j) ∧
      (∀ v ∈ LinearMap.BilinForm.eigenPart χ σ j, (∀ l g, L l (σ g v) = 0) →
        v ∈ LinearMap.ker C) ∧
      (∀ g (x y : ↥(classesIn U 2)), C (1 ⊗ₜ x) (σ g (1 ⊗ₜ y)) = (B x (ρ g y) : ℝ)) ∧
      ∀ z ∈ singularChainsIn Y U 2, ∀ hz : singularChainBoundary Y 2 z = 0,
        ∃ w, ∀ g (x : ↥(classesIn U 2)),
          C (σ g (1 ⊗ₜ x)) w = (cycleValue z hz (ρ g x) : ℝ) := by
  intro B ρ
  classical
  have hn : (4 : ℕ) ≠ 0 := four_ne_zero
  have hfinH : FiniteDimensional ℚ (singularCohomologyB ℚ Y ℚ 2) :=
    Oriented.finiteDimensional_middle hO hn rfl
  have hB : B.IsSymm := Oriented.selfPairing_isSymm hO rfl even_two
  have hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y := Oriented.selfPairing_cohomologyRep hO hg rfl
  set A := classesIn U 2
  have hA : ∀ g, A ≤ A.comap (ρ g) := fun g x hx => by
    refine classesIn_mono ?_ 2 (cohomologyRep_mem_classesIn g hx)
    rintro _ ⟨u, hu, rfl⟩
    exact hinv g u hu
  obtain ⟨σ, hCs, hCi, hσt, hsig⟩ :=
    LinearMap.BilinForm.exists_realification (B := B.restrict A) (ρ := ρ.subrepresentation A hA)
      ⟨fun x y => hB.eq (x : singularCohomologyB ℚ Y ℚ 2) y⟩ fun g x y => hρ g x y
  set C := (B.restrict A).baseChange ℝ
  have hsig' : (B.weighted ρ q₁).signatureOn A =
      B.signatureOn A - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart χ σ j) := by
    have hone : (1 : ℚ[G]).mapDomain (·⁻¹) = 1 := by simp [MonoidAlgebra.one_def]
    conv_rhs => rw [← LinearMap.BilinForm.weighted_one (B := B) (ρ := ρ)]
    rw [LinearMap.BilinForm.signatureOn_weighted_subrepresentation hA,
      LinearMap.BilinForm.signatureOn_weighted_subrepresentation hA, hsig q₁ he₁, hsig 1 hone,
      hq₁ _ C σ hCs hCi, map_one, map_one,
      show C.compl₂ (1 : Module.End ℝ _) = C from LinearMap.ext₂ fun x y => rfl]
  have hCval : ∀ (r : ℝ) (x y : A), C (r ⊗ₜ x) (1 ⊗ₜ y) =
      r * (B (x : singularCohomologyB ℚ Y ℚ 2) y : ℝ) := fun r x y => by
    rw [LinearMap.BilinForm.baseChange_tmul, Rat.smul_def, mul_one, mul_comm]
    rfl
  -- real cocycles representing the extended classes
  obtain ⟨sec, hsec⟩ := LinearMap.exists_rightInverse_of_surjective
    ((singularCoboundariesB ℚ Y ℚ 2).submoduleOf (singularCocyclesB ℚ Y ℚ 2)).mkQ
    (Submodule.range_mkQ _)
  have hclass : ∀ x, cocycleClass (sec x).2 = x := fun x => LinearMap.congr_fun hsec x
  let toReal : ℝ ⊗[ℚ] A →ₗ[ℝ] singularCochain Y ℝ 2 := LinearMap.liftBaseChange ℝ
    ((Algebra.linearMap ℚ ℝ).compLeft _ ∘ₗ (singularCocyclesB ℚ Y ℚ 2).subtype ∘ₗ sec ∘ₗ
      A.subtype)
  have hco : ∀ v, singularCoboundary ℝ Y ℝ 2 (toReal v) = 0 := fun v => by
    induction v using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add u w hu hw => rw [map_add, map_add, hu, hw, add_zero]
    | tmul r x =>
      rw [LinearMap.liftBaseChange_tmul, map_smul]
      refine smul_eq_zero_of_right r ?_
      show singularCoboundary ℝ Y ℝ 2 (⇑(Rat.castHom ℝ).toAddMonoidHom ∘ (sec x.1).1) = 0
      rw [singularCoboundary_comp_addMonoidHom_ringChange ℚ ℝ,
        LinearMap.mem_ker.1 (sec x.1).2]
      exact funext fun _ => map_zero _
  let valueAt (z : singularChain Y 2) : ℝ ⊗[ℚ] A →ₗ[ℝ] ℝ := chainValue ℝ z ∘ₗ toReal
  have hvalue : ∀ (z : singularChain Y 2) (hz : singularChainBoundary Y 2 z = 0) (r : ℝ) (x : A),
      valueAt z (r ⊗ₜ x) = r * (cycleValue z hz x.1 : ℝ) := fun z hz r x => by
    conv_rhs => rw [← hclass x.1, cycleValue_cocycleClass]
    simp only [valueAt, LinearMap.comp_apply, toReal, LinearMap.liftBaseChange_tmul, map_smul,
      smul_eq_mul, chainValue_apply]
    refine congrArg _ ?_
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
    rfl
  have hmove : ∀ (z : singularChain Y 2) (hz : singularChainBoundary Y 2 z = 0) g v,
      valueAt z (σ g v) = valueAt (translate g⁻¹ 2 z) v := fun z hz g v => by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp [map_add, hu, hw]
    | tmul r x =>
      rw [hσt, hvalue z hz, hvalue _ (singularChainBoundary_translate g⁻¹ hz)]
      exact congrArg (fun q : ℚ => r * (q : ℝ)) (cycleValue_cohomologyRep hz g x.1)
  -- the radical from the values on the cycles
  have hrad : ∀ v, (∀ z ∈ singularChainsIn Y U 2, singularChainBoundary Y 2 z = 0 →
      valueAt z v = 0) → v ∈ LinearMap.ker C := by
    intro v hv
    refine LinearMap.mem_ker.2 <| LinearMap.ext fun w => ?_
    rw [LinearMap.zero_apply]
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero]
    | add u w hu hw => rw [map_add, hu, hw, add_zero]
    | tmul r y =>
      rw [show r ⊗ₜ[ℚ] y = r • ((1 : ℝ) ⊗ₜ[ℚ] y) by rw [TensorProduct.smul_tmul', smul_eq_mul,
        mul_one], map_smul]
      refine smul_eq_zero_of_right r ?_
      let f : Module.Dual ℚ A :=
        (B.flip (y : singularCohomologyB ℚ Y ℚ 2)) ∘ₗ A.subtype
      have hf : C v (1 ⊗ₜ y) = realExtension f v := by
        suffices h : C.flip (1 ⊗ₜ y) = realExtension f from LinearMap.congr_fun h v
        ext x
        simp [hCval, f]
      rw [hf]
      have hspan := mem_span_of_forall_eq_zero (f := f)
        (S := {g | ∃ (z : singularChain Y 2) (hz : singularChainBoundary Y 2 z = 0),
          z ∈ singularChainsIn Y U 2 ∧ g = cycleValue z hz ∘ₗ A.subtype}) fun x hx => by
          obtain ⟨φ, hφ, hy⟩ := exists_mk_eq_of_mem_classesIn y.2
          obtain ⟨a, ha, hxa⟩ := exists_cocycleClass_eq (x : singularCohomologyB ℚ Y ℚ 2)
          have haU : a ∈ coboundariesOn U 2 :=
            mem_coboundariesOn_of_forall_linearCombination_eq_zero fun z hzU hz => by
              rw [← cycleValue_cocycleClass hz ha, ← hxa]
              exact hx _ ⟨z, hz, hzU, rfl⟩
          show B (x : singularCohomologyB ℚ Y ℚ 2) y = 0
          rw [hy, hxa, Oriented.selfPairing_mk, ← Oriented.cupPairing_eq_of_subset hO rfl hU
              isOpen_univ
            (Set.subset_univ U) (by rw [cocyclesOn_univ]; exact ha) hφ]
          exact Oriented.cupPairing_eq_zero_of_mem_coboundariesOn hO hU rfl haU hφ
      clear_value f
      clear hf
      induction hspan using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨z, hz, hzU, rfl⟩ := hg
        have h : realExtension (cycleValue z hz ∘ₗ A.subtype) = valueAt z := by
          ext x
          simp [hvalue z hz]
        rw [h]
        exact hv z hzU hz
      | zero => simp [realExtension]
      | add g g' _ _ ihg ihg' =>
        have h : realExtension (g + g') = realExtension g + realExtension g' := by
          ext x
          simp
        rw [h, LinearMap.add_apply, ihg, ihg', add_zero]
      | smul q g _ ih =>
        have h : realExtension (q • g) = (q : ℝ) • realExtension g := by
          ext x
          simp
        rw [h, LinearMap.smul_apply, ih, smul_zero]
  refine ⟨σ, C, fun l => valueAt (c l), inferInstance, hCs, hCi, hsig', fun v hv hl => ?_,
    fun g x y => ?_, fun z hzU hz => ?_⟩
  · refine hrad v fun z hzU hz => ?_
    have h := hgen (toReal v) (fun s _ => congrFun (hco v) s) (fun l g => by
      have := hl l g⁻¹
      rw [hmove _ (hc l), inv_inv] at this
      rwa [← chainValue_apply]) z hzU hz
    rw [← asAlgebraHom_of_mem_eigenPart hv, asAlgebraHom_eigenIdempotent_apply, map_sum]
    calc ∑ g, valueAt z (((eigenMultiplicity χ j : ℝ) / (Fintype.card G : ℝ) *
          ((χ g : ℂ) ^ j).re) • σ g v)
        = (eigenMultiplicity χ j : ℝ) / (Fintype.card G : ℝ) *
            ∑ g, ((χ g : ℂ) ^ j).re *
              Finsupp.linearCombination ℤ (toReal v) (translate g 2 z) := by
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
          rw [map_smul, hmove z hz, Equiv.inv_apply, map_inv, Circle.coe_inv_eq_conj, ← map_pow,
            Complex.conj_re, smul_eq_mul, mul_assoc]
          exact congrArg _ (congrArg _ (chainValue_apply _ _))
      _ = 0 := by rw [h, mul_zero]
  · rw [hσt, hCval, one_mul]
    rfl
  · -- the value on a cycle is represented
    let f : Module.Dual ℚ A := cycleValue z hz ∘ₗ A.subtype
    have hspan := mem_span_of_forall_eq_zero (f := f)
      (S := Set.range fun w : A => (B w.1) ∘ₗ A.subtype) fun x hx => by
        obtain ⟨a, ha, hxa⟩ := exists_cocycleClass_eq (x : singularCohomologyB ℚ Y ℚ 2)
        have haU := Oriented.mem_coboundariesOn_of_orthogonal hO hn rfl hU ha fun y hy => by
          rw [← hxa, ← hB.eq y]
          exact hx _ ⟨⟨y, hy⟩, rfl⟩
        show cycleValue z hz x.1 = 0
        rw [hxa, cycleValue_cocycleClass]
        exact linearCombination_eq_zero_of_mem_coboundariesOn haU hzU hz
    have hrange : f ∈ LinearMap.range (B.restrict A) := by
      refine (Submodule.span_le.2 ?_) hspan
      rintro _ ⟨w, rfl⟩
      exact ⟨w, rfl⟩
    obtain ⟨w, hw⟩ := hrange
    refine ⟨1 ⊗ₜ w, fun g x => ?_⟩
    rw [hσt, hCs.eq, hCval, one_mul]
    exact congrArg (fun q : ℚ => (q : ℝ)) (LinearMap.congr_fun hw ⟨ρ g x.1, hA g x.2⟩)

variable {n : ℕ}

/-- **The piece lemma.**  A weight at the pair sees the signature of a nonsingular Gram matrix of
as many classes as there are detecting cycles. -/
theorem signatureOn_weighted_classesIn_eq_gram (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : Y ≃ₜ Y) : C(Y, Y)) O O) (hU : IsOpen U)
    (hinv : ∀ g : G, ∀ x ∈ U, g • x ∈ U) (hχ : (χ g₀ : ℂ) ^ 2 ≠ 1)
    (c : ι → singularChain Y 2) (hc : ∀ l, singularChainBoundary Y 2 (c l) = 0)
    (hgen : ∀ a : singularCochain Y ℝ 2, IsVanishingOn (singularCoboundary ℝ Y ℝ 2 a) U →
      (∀ l g, Finsupp.linearCombination ℤ a (translate (G := G) g 2 (c l)) = 0) →
      ∀ z ∈ singularChainsIn Y U 2, singularChainBoundary Y 2 z = 0 →
        ∑ g, (χ g : ℂ).re * Finsupp.linearCombination ℤ a (translate g 2 z) = 0)
    (hcard : Fintype.card ι ≤ n) {φ : Fin n → singularCochain Y ℚ 2}
    (hφ : ∀ i, φ i ∈ compactSupportCocycles U 2) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, A i j = ∑ g, conj (χ g : ℂ) *
      (Oriented.selfPairing hO (k := 2) rfl (cocycleClass (hφ i).2)
        (cohomologyRep G Y 2 g (cocycleClass (hφ j).2)) : ℂ))
    (hdet : A.det ≠ 0) {q₁ : MonoidAlgebra ℚ G} (he₁ : q₁.mapDomain (·⁻¹) = q₁)
    (hq₁ : ∀ (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
      (C : LinearMap.BilinForm ℝ W) (τ : Representation ℝ G W), C.IsSymm →
      (∀ g x y, C (τ g x) (τ g y) = C x y) →
        LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
            (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q₁))) ⊤ =
          C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart χ τ 1)) :
    let B := Oriented.selfPairing hO (k := 2) rfl
    (B.weighted (cohomologyRep G Y 2) q₁).signatureOn (classesIn U 2) =
      B.signatureOn (classesIn U 2) - 4 * hermitianSignature A := by
  intro B
  obtain ⟨σ, C, L, hfin, hCs, hCi, hsig, hker, hCB, -⟩ := exists_eigen_realification hO hg hU hinv
    χ 1 c hc (fun a ha hl z hzU hz => by simpa only [pow_one] using hgen a ha hl z hzU hz) he₁ hq₁
  rw [hsig, signatureOn_eigenPart_eq_gram hχ hCs hCi L hker
    (fun i => 1 ⊗ₜ ⟨_, mk_mem_classesIn (hφ i)⟩) hcard (A := A) (fun i j => ?_) hdet]
  · ring
  · rw [hA]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hCB]
    norm_cast

/-- **An isotropic half.**  If half as many classes as there are detecting cycles are orthogonal
to all translates of each other and independent at `χ` on the cycles of `U`, the weight sees
nothing. -/
theorem signatureOn_weighted_classesIn_eq_self (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : Y ≃ₜ Y) : C(Y, Y)) O O) (hU : IsOpen U)
    (hinv : ∀ g : G, ∀ x ∈ U, g • x ∈ U) (hχ : (χ g₀ : ℂ) ^ 2 ≠ 1)
    (c : ι → singularChain Y 2) (hc : ∀ l, singularChainBoundary Y 2 (c l) = 0)
    (hgen : ∀ a : singularCochain Y ℝ 2, IsVanishingOn (singularCoboundary ℝ Y ℝ 2 a) U →
      (∀ l g, Finsupp.linearCombination ℤ a (translate (G := G) g 2 (c l)) = 0) →
      ∀ z ∈ singularChainsIn Y U 2, singularChainBoundary Y 2 z = 0 →
        ∑ g, (χ g : ℂ).re * Finsupp.linearCombination ℤ a (translate g 2 z) = 0)
    (hcard : Fintype.card ι ≤ 2 * n) {φ : Fin n → singularCochain Y ℚ 2}
    (hφ : ∀ i, φ i ∈ compactSupportCocycles U 2)
    (hiso : ∀ i j g, Oriented.selfPairing hO (k := 2) rfl (cocycleClass (hφ i).2)
      (cohomologyRep G Y 2 g (cocycleClass (hφ j).2)) = 0)
    (hind : ∀ e : Fin n → ℂ, e ≠ 0 → ∃ z ∈ singularChainsIn Y U 2,
      singularChainBoundary Y 2 z = 0 ∧ (∑ i, e i * ∑ g, (χ g : ℂ) *
        (Finsupp.linearCombination ℤ (φ i) (translate g⁻¹ 2 z) : ℂ)).re ≠ 0)
    {q₁ : MonoidAlgebra ℚ G} (he₁ : q₁.mapDomain (·⁻¹) = q₁)
    (hq₁ : ∀ (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
      (C : LinearMap.BilinForm ℝ W) (τ : Representation ℝ G W), C.IsSymm →
      (∀ g x y, C (τ g x) (τ g y) = C x y) →
        LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
            (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q₁))) ⊤ =
          C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart χ τ 1)) :
    let B := Oriented.selfPairing hO (k := 2) rfl
    (B.weighted (cohomologyRep G Y 2) q₁).signatureOn (classesIn U 2) =
      B.signatureOn (classesIn U 2) := by
  intro B
  obtain ⟨σ, C, L, hfin, hCs, hCi, hsig, hker, hCB, hrep⟩ := exists_eigen_realification hO hg hU
    hinv χ 1 c hc (fun a ha hl z hzU hz => by simpa only [pow_one] using hgen a ha hl z hzU hz) he₁
    hq₁
  rw [hsig, signatureOn_eigenPart_eq_zero hχ hCs hCi L hker
    (fun i => 1 ⊗ₜ ⟨_, mk_mem_classesIn (hφ i)⟩) hcard (fun i j g => ?_) fun e he => ?_]
  · ring
  · rw [hCB, hiso, Rat.cast_zero]
  · by_contra hne
    obtain ⟨z, hzU, hz, hre⟩ := hind e hne
    obtain ⟨w, hw⟩ := hrep z hzU hz
    have h0 := LinearMap.congr_fun (LinearMap.mem_ker.1 he) w
    simp only [eigenCombination_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, hw, LinearMap.zero_apply, smul_eq_mul] at h0
    refine hre (Eq.trans ?_ h0)
    simp only [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
    rw [cycleValue_cohomologyRep hz, cycleValue_cocycleClass, ← mul_assoc,
      ← Complex.ofReal_ratCast, Complex.re_mul_ofReal]

end Piece

end FarTopology.CG
