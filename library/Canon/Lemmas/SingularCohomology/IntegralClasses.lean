/-
Real cohomology classes of integral classes.
-/
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.Manifold.UnitCap.Core
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Real classes of integral classes

Reading an integral cochain with real values gives a semilinear map from integral to real
cohomology.  When the homology of a positive degree is finitely generated its image spans the
real cohomology of that degree: the functional of a real cocycle on homology is a real combination
of integral functionals, each the evaluation of an integral cocycle.

## Main results

* `AlgebraicTopology.intClassMap`: the map, with `intClassMap_mk`.
* `AlgebraicTopology.span_range_intClassMap`: its image spans.
-/

open Module Set CategoryTheory

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {q : ℕ}

/-- The real cochain of an integral cochain. -/
abbrev intCochain (φ : singularCochain X ℤ q) : singularCochain X ℝ q :=
  (Int.castRingHom ℝ).toAddMonoidHom ∘ φ

/-- The real cochain of an integral cocycle is a cocycle. -/
theorem intCochain_mem_singularCocycles {φ : singularCochain X ℤ q}
    (hφ : φ ∈ singularCocyclesB ℤ X ℤ q) : intCochain φ ∈ singularCocyclesB ℝ X ℝ q := by
  rw [singularCocyclesB, LinearMap.mem_ker] at hφ ⊢
  rw [intCochain, singularCoboundary_comp_addMonoidHom_ringChange ℤ ℝ, hφ]
  funext τ
  simp

/-- The value on a chain of the real cochain of an integral cochain. -/
theorem linearCombination_intCochain (φ : singularCochain X ℤ q) (c : singularChain X q) :
    Finsupp.linearCombination ℤ (intCochain φ) c = (Finsupp.linearCombination ℤ φ c : ℝ) :=
  linearCombination_comp_addMonoidHom _ φ c

/-- The cup product of real cochains of integral cochains. -/
theorem cochainCup_intCochain {p r : ℕ} (φ : singularCochain X ℤ p) (ψ : singularCochain X ℤ r) :
    cochainCup (LinearMap.mul ℝ ℝ) p r (intCochain φ) (intCochain ψ) =
      intCochain (cochainCup (LinearMap.mul ℤ ℤ) p r φ ψ) := by
  funext σ
  simp [intCochain, cochainCup_apply]

/-- The real cocycle of an integral cocycle, as a semilinear map. -/
def intCocycleMap (X : Type) [TopologicalSpace X] (q : ℕ) :
    singularCocyclesB ℤ X ℤ q →ₛₗ[Int.castRingHom ℝ] singularCocyclesB ℝ X ℝ q where
  toFun φ := ⟨intCochain φ.1, intCochain_mem_singularCocycles φ.2⟩
  map_add' φ ψ := Subtype.ext (funext fun σ => by simp)
  map_smul' r φ := Subtype.ext (funext fun σ => by simp)

/-- The real cocycle of an integral coboundary is a coboundary. -/
theorem submoduleOf_le_comap_intCocycleMap (X : Type) [TopologicalSpace X] (q : ℕ) :
    (singularCoboundariesB ℤ X ℤ q).submoduleOf (singularCocyclesB ℤ X ℤ q) ≤
      ((singularCoboundariesB ℝ X ℝ q).submoduleOf (singularCocyclesB ℝ X ℝ q)).comap
        (intCocycleMap X q) := by
  rintro ⟨φ, hφ⟩ hb
  show intCochain φ ∈ singularCoboundariesB ℝ X ℝ q
  cases q with
  | zero =>
    have h0 : φ = 0 := (Submodule.mem_bot ℤ).1 hb
    exact (Submodule.mem_bot ℝ).2 (funext fun σ => by simp [intCochain, h0])
  | succ i =>
    obtain ⟨η, rfl⟩ : φ ∈ LinearMap.range (singularCoboundary ℤ X ℤ i) := hb
    exact ⟨intCochain η, singularCoboundary_comp_addMonoidHom_ringChange ℤ ℝ _ η⟩

/-- The real class of an integral class, as a semilinear map. -/
def intClassMap (X : Type) [TopologicalSpace X] (q : ℕ) :
    singularCohomologyB ℤ X ℤ q →ₛₗ[Int.castRingHom ℝ] singularCohomologyB ℝ X ℝ q :=
  Submodule.mapQ _ _ (intCocycleMap X q) (submoduleOf_le_comap_intCocycleMap X q)

/-- The real class of the class of a cocycle. -/
theorem intClassMap_mk (φ : singularCocyclesB ℤ X ℤ q) :
    intClassMap X q (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk ⟨intCochain φ.1, intCochain_mem_singularCocycles φ.2⟩ :=
  rfl

/-- A homomorphism of a finitely generated abelian group to `ℝ` is a real combination of
homomorphisms to `ℤ`. -/
theorem exists_sum_mul_eq_of_finite {H : Type*} [AddCommGroup H] [Module.Finite ℤ H]
    (F : H →+ ℝ) :
    ∃ (n : ℕ) (r : Fin n → ℝ) (g : Fin n → H →+ ℤ), ∀ y, F y = ∑ i, r i * (g i y : ℝ) := by
  set T := Submodule.torsion ℤ H
  have hF : T ≤ LinearMap.ker F.toIntLinearMap := by
    intro a ha
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff a).1 ha
    have h0 : (r : ℤ) • F a = 0 := by
      rw [← map_zsmul, show (r : ℤ) • a = 0 from hr, map_zero]
    exact (smul_eq_zero.1 h0).resolve_left (nonZeroDivisors.ne_zero r.2)
  let b := Module.finBasis ℤ (H ⧸ T)
  refine ⟨_, fun i => T.liftQ F.toIntLinearMap hF (b i),
    fun i => ((b.coord i).comp T.mkQ).toAddMonoidHom, fun y => ?_⟩
  have h : T.liftQ F.toIntLinearMap hF (T.mkQ y) = F y := rfl
  rw [← h]
  conv_lhs => rw [← b.sum_repr (T.mkQ y), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, zsmul_eq_mul, mul_comm]
  rfl

/-- Integral classes span the real cohomology of a positive degree in which the integral homology
is finitely generated. -/
theorem span_range_intClassMap {m : ℕ}
    (hfin : Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))) :
    Submodule.span ℝ (range (intClassMap X (m + 1))) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  have hφℤ : (φ : singularCochain X ℝ (m + 1)) ∈ singularCocyclesB ℤ X ℝ (m + 1) := by
    refine mem_singularCocycles_iff.2 (Eq.trans (funext fun σ => ?_) φ.2)
    simp only [singularCoboundary_apply_eq_sum]
  set H := ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) with hH
  set F : H →ₗ[ℤ] ℝ := singularCocycleEval ℤ (m + 1) ⟨φ.1, hφℤ⟩
  have hfin' : @Module.Finite ℤ H _ _ (AddCommGroup.toIntModule H) := by
    convert hfin
    exact Subsingleton.elim _ _
  obtain ⟨n, r, g, hg⟩ := @exists_sum_mul_eq_of_finite H _ hfin' F.toAddMonoidHom
  choose ψ hψ using fun i =>
    exists_singularCocycleEval_eq
      ({ toFun := g i
         map_add' := map_add (g i)
         map_smul' := fun k a =>
          (congrArg (g i) (int_smul_eq_zsmul _ k a)).trans (map_zsmul (g i) k a) } : H →ₗ[ℤ] ℤ)
  have heval : ∀ z : singularChain X (m + 1), singularChainBoundary X (m + 1) z = 0 →
      Finsupp.linearCombination ℤ (φ : singularCochain X ℝ (m + 1)) z =
        ∑ i, r i * (Finsupp.linearCombination ℤ (ψ i).1 z : ℝ) := by
    intro z hz
    have hc := isCycle_singularChainLinearEquivFinsupp_symm z hz
    set y : H := cycleClass ℤ (singularChainComplexB ℤ X) (m + 1)
      ((singularChainLinearEquivFinsupp ℤ X (m + 1)).symm z)
    have h1 : F y = Finsupp.linearCombination ℤ (φ : singularCochain X ℝ (m + 1)) z :=
      (singularCohomologyB.kronecker_mk_cycleClass ℤ ⟨φ.1, hφℤ⟩ _ hc).trans
        (singularChainEval_symm_apply _ _)
    have h2 : ∀ i, g i y = Finsupp.linearCombination ℤ (ψ i).1 z :=
      fun i => (LinearMap.congr_fun (hψ i) y).symm.trans
        ((singularCohomologyB.kronecker_mk_cycleClass ℤ (ψ i) _ hc).trans
          (singularChainEval_symm_apply _ _))
    rw [← h1]
    exact (hg y).trans (Finset.sum_congr rfl fun i _ => by rw [h2 i])
  set θ : singularCocyclesB ℝ X ℝ (m + 1) := φ - ∑ i, r i • intCocycleMap X (m + 1) (ψ i)
  have hθ : ∀ z ∈ relativeCycles X (∅ : Set X) (m + 1),
      Finsupp.linearCombination ℤ (θ : singularCochain X ℝ (m + 1)) z = 0 := by
    intro z hz
    have hz0 : singularChainBoundary X (m + 1) z = 0 :=
      eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set X))) hz hz
    let ev : singularCochain X ℝ (m + 1) →+ ℝ :=
      AddMonoidHom.mk' (fun f => Finsupp.linearCombination ℤ f z) fun f g => by
        simp only [Finsupp.linearCombination_apply, Pi.add_apply, smul_add, Finsupp.sum_add]
    show ev θ.1 = 0
    rw [show (θ : singularCochain X ℝ (m + 1)) =
      (φ : singularCochain X ℝ (m + 1)) - ∑ i, r i • intCochain (ψ i).1 by
        simp [θ, intCocycleMap], map_sub, map_sum]
    show Finsupp.linearCombination ℤ (φ : singularCochain X ℝ (m + 1)) z - _ = 0
    rw [heval z hz0, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = Finsupp.linearCombination ℤ (r i • intCochain (ψ i).1) z
    rw [linearCombination_smul_cochain, linearCombination_intCochain, smul_eq_mul]
  obtain ⟨χ, -, hχ⟩ := exists_isVanishingOn_coboundary_eq (R := ℝ) (Module.Baer.of_divisible ℝ) hθ
  have hmk : (Submodule.Quotient.mk φ : singularCohomologyB ℝ X ℝ (m + 1)) =
      ∑ i, r i • intClassMap X (m + 1) (Submodule.Quotient.mk (ψ i)) := by
    refine Eq.trans ((Submodule.Quotient.eq _).2 ⟨χ, hχ⟩) ?_
    exact map_sum (Submodule.mkQ _) _ _
  rw [hmk]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end AlgebraicTopology

end
