/-
The real class of an integral relative class.
-/
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.RelativeCohomology.Triple

/-!
# Real classes of integral relative classes

The change of coefficients from the integers to the reals in relative singular cohomology keeps
the values on chains (`AlgebraicTopology.evalChain_realClass`) and commutes with the maps induced
by maps of pairs and with the connecting homomorphism of a triple
(`AlgebraicTopology.realClass_map`, `AlgebraicTopology.realClass_connecting`).

## Main definitions

* `AlgebraicTopology.realClass`: the real class of an integral relative class.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable (X : Type) [TopologicalSpace X] (S : Set X)

/-- The cocycle with real values of an integral relative cocycle. -/
def realCocycle (q : ℕ) : relativeCocycles ℤ X ℤ S q →ₗ[ℤ] relativeCocycles ℝ X ℝ S q :=
  AddMonoidHom.toIntLinearMap <| AddMonoidHom.mk'
    (fun φ => ⟨fun σ => (φ.1 σ : ℝ), mem_relativeCochains_iff_forall.2 fun σ hσ => by
      rw [mem_relativeCochains_iff_forall.1 φ.2.1 σ hσ, Int.cast_zero], LinearMap.mem_ker.2 (by
        funext σ
        have h := congrFun (LinearMap.mem_ker.1 φ.2.2) σ
        rw [singularCoboundary_apply_eq_sum] at h ⊢
        have h' := congrArg (Int.cast : ℤ → ℝ) h
        simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_sum, Int.cast_mul, Pi.zero_apply,
          Int.cast_zero] at h' ⊢
        exact h')⟩)
    fun φ ψ => Subtype.ext (funext fun σ => Int.cast_add (φ.1 σ) (ψ.1 σ))

/-- The real class of an integral relative class. -/
def realClass (q : ℕ) :
    relativeCohomology ℤ X ℤ S q →ₗ[ℤ] relativeCohomology ℝ X ℝ S q :=
  Submodule.liftQ _
    ((Submodule.mkQ _).toAddMonoidHom.toIntLinearMap ∘ₗ realCocycle X S q) fun φ hφ => by
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      cases q with
      | zero =>
        refine (Submodule.mem_bot ℝ).2 (funext fun σ => ?_)
        have h : φ.1 σ = 0 := congrFun ((Submodule.mem_bot ℤ).1
          (show φ.1 ∈ (⊥ : Submodule ℤ _) from hφ)) σ
        exact (congrArg (Int.cast : ℤ → ℝ) h).trans Int.cast_zero
      | succ q =>
        obtain ⟨η, hη, e⟩ := (show φ.1 ∈ Submodule.map _ _ from hφ)
        refine ⟨fun σ => (η σ : ℝ), mem_relativeCochains_iff_forall.2 fun σ hσ => by
          rw [mem_relativeCochains_iff_forall.1 hη σ hσ, Int.cast_zero], funext fun σ => ?_⟩
        have h := congrFun e σ
        simp only [singularCoboundary_apply_eq_sum, zsmul_eq_mul] at h ⊢
        refine Eq.trans ?_ (congrArg (Int.cast : ℤ → ℝ) h)
        push_cast
        rfl

variable {X S}

/-- The real class takes the values of the integral one. -/
theorem evalChain_realClass {q : ℕ} {z : singularChain X q} (hz : z ∈ relativeCycles X S q)
    (φ : relativeCocycles ℤ X ℤ S q) :
    relativeCohomology.evalChain ℝ ℝ z hz (realClass X S q (Submodule.Quotient.mk φ)) =
      ((Finsupp.linearCombination ℤ φ.1 z : ℤ) : ℝ) := by
  refine (relativeCohomology.evalChain_mk z hz (realCocycle X S q φ)).trans ?_
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
    Int.cast_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [zsmul_eq_mul, smul_eq_mul, Int.cast_mul]
  rfl

/-- The real class is natural in the pair. -/
theorem realClass_map {Y : Type} [TopologicalSpace Y] {T : Set Y} {q : ℕ} (f : C(X, Y))
    (hf : Set.MapsTo f S T) (x : relativeCohomology ℤ Y ℤ T q) :
    realClass X S q (relativeCohomology.map ℤ ℤ q f hf x) =
      relativeCohomology.map ℝ ℝ q f hf (realClass Y T q x) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- The real class commutes with the connecting homomorphism. -/
theorem realClass_connecting (T' : Set ↥S) (q : ℕ) (x : relativeCohomology ℤ ↥S ℤ T' q) :
    realClass X S (q + 1) (relativeCohomology.connecting ℤ ℤ S T' q x) =
      relativeCohomology.connecting ℝ ℝ S T' q (realClass ↥S T' q x) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))
  change ((singularCoboundary ℤ X ℤ q (singularCochainExtend ℤ ℤ q _ φ.1) σ : ℤ) : ℝ) =
    singularCoboundary ℝ X ℝ q (singularCochainExtend ℝ ℝ q _ fun τ => (φ.1 τ : ℝ)) σ
  rw [singularCoboundary_apply_eq_sum, singularCoboundary_apply_eq_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_id]
  refine congrArg _ ?_
  simp only [singularCochainExtend, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  exacts [rfl, Int.cast_zero]

end AlgebraicTopology
