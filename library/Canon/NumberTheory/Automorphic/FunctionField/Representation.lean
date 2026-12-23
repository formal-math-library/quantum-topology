import Canon.NumberTheory.Automorphic.LGroup.Unramified
import Canon.NumberTheory.FunctionField.Adele
import Canon.NumberTheory.Automorphic.FunctionField.Unramified

open Matrix Matrix.GeneralLinearGroup Polynomial
open scoped ContDiff

noncomputable section

universe u

namespace FunctionField

variable {k F : Type u} [Field k] [Field F] [Algebra k F] {E : Type*} [Field E] {n : ℕ}

variable (k F E n) in
def unramifiedAutomorphicForms : Set (GL (Fin n) (AdeleRing k F) → E) :=
  {f | f ≠ 0 ∧
    f ∈ Submodule.leftEquivariant ((↑) : rationalAdelicGL k F n → GL (Fin n) (AdeleRing k F)) 1 ∧
    (∀ κ ∈ integralAdelicGL k F n, ∀ g, f (g * κ) = f g) ∧
    ∀ (x : Place k F) (i : ℕ), 1 ≤ i → i ≤ n →
      (heckeCosets k F n x i).Finite ∧ (heckeCosets k F n x i).Nonempty ∧
      ∃ c : E, heckeOperator k F E n x i f = c • f}

/-- An automorphic representation `ρ` of `GL_n(A)`, `A` the adèles of the function field `F`: an
irreducible subquotient of the space of automorphic forms. That is, an irreducible quotient of a
space `W` of smooth functions on `GL_n(F)\GL_n(A)` that is stable under right translation and
admissible: for every open subgroup `H`, the right `H`-invariant functions in `W` have finite
dimension. -/
def IsAutomorphicRepresentation {V : Type*} [AddCommGroup V] [Module E V]
    (ρ : Representation E (GL (Fin n) (AdeleRing k F)) V) : Prop :=
  ρ.IsIrreducible ∧ ∃ W ≤ Submodule.leftEquivariant
      ((↑) : rationalAdelicGL k F n → GL (Fin n) (AdeleRing k F)) 1 ⊓ smoothFunctions k F E n,
    W.IsRightTranslationStable ∧
    (∀ H : Subgroup (GL (Fin n) (AdeleRing k F)), IsOpen (H : Set (GL (Fin n) (AdeleRing k F))) →
      ∃ T : Set (GL (Fin n) (AdeleRing k F) → E), T.Finite ∧
        ∀ f ∈ W, (∀ h ∈ H, ∀ g, f (g * h) = f g) → f ∈ Submodule.span E T) ∧
    ∃ φ : W →ₗ[E] V, Function.Surjective φ ∧
      ∀ (h : GL (Fin n) (AdeleRing k F)) (f f' : W), (∀ g, f'.1 g = f.1 (g * h)) →
        φ f' = ρ h (φ f)

open Classical in
variable (n) in
def Place.singleGL (x : Place k F) : GL (Fin n) x.Completion →* GL (Fin n) (AdeleRing k F) :=
  Units.map
    { toFun := fun g => of fun a b => ⟨Function.update
        (fun y : Place k F => (1 : Matrix (Fin n) (Fin n) y.Completion) a b) x (g a b), by
          refine Filter.eventually_cofinite.2 ((Set.finite_singleton x).subset fun y hy => ?_)
          by_contra hne
          refine hy ?_
          rw [Function.update_of_ne hne]
          rcases eq_or_ne a b with rfl | hab
          · rw [Matrix.one_apply_eq]; exact one_mem _
          · rw [Matrix.one_apply_ne hab]; exact zero_mem _⟩
      map_one' := by
        ext a b y
        change Function.update (fun y : Place k F => (1 : Matrix (Fin n) (Fin n) y.Completion) a b)
          x ((1 : Matrix (Fin n) (Fin n) x.Completion) a b) y =
            ((1 : Matrix (Fin n) (Fin n) (AdeleRing k F)) a b) y
        rw [Function.update_eq_self, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> rfl
      map_mul' := fun g h => by
        ext a b y
        change Function.update (fun y : Place k F => (1 : Matrix (Fin n) (Fin n) y.Completion) a b)
          x ((g * h) a b) y = RestrictedProduct.evalRingHom _ y (∑ c, _ * _)
        rw [map_sum]
        change _ = ∑ c, Function.update
          (fun y : Place k F => (1 : Matrix (Fin n) (Fin n) y.Completion) a c) x (g a c) y *
            Function.update
              (fun y : Place k F => (1 : Matrix (Fin n) (Fin n) y.Completion) c b) x (h c b) y
        by_cases hy : y = x
        · subst hy
          simp only [Function.update_self]
          rfl
        · simp only [Function.update_of_ne hy]
          rw [← Matrix.mul_apply, one_mul] }

variable (E n) in
def Place.rightTranslation (x : Place k F) :
    Representation E (GL (Fin n) x.Completion) (GL (Fin n) (AdeleRing k F) → E) where
  toFun g := LinearMap.funLeft E E (· * x.singleGL n g)
  map_one' := by
    ext f h
    simp only [map_one, mul_one, LinearMap.funLeft_apply, Module.End.one_apply]
  map_mul' g g' := by
    ext f h
    simp only [map_mul, LinearMap.funLeft_apply, Module.End.mul_apply, mul_assoc]

def IsUnramifiedAt (π : Submodule E (GL (Fin n) (AdeleRing k F) → E)) (x : Place k F) : Prop :=
  ∃ f ∈ π, f ≠ 0 ∧
    f ∈ (x.rightTranslation E n).sphericalVectors (x.integers.generalLinearGroup (Fin n))

open Classical in
def heckeEigenvalue (π : Submodule E (GL (Fin n) (AdeleRing k F) → E)) (x : Place k F)
    (i : ℕ) : E :=
  if h : ∃ c : E, ∃ ϖ : x.Completionˣ, ∃ f ∈ π, f ≠ 0 ∧
      (∃ p : x.integers, x.IsUniformizer p ∧ (p : x.Completion) = ϖ) ∧
      ∃ hf : f ∈ (x.rightTranslation E n).sphericalVectors (x.integers.generalLinearGroup (Fin n)),
        (x.rightTranslation E n).heckeOperatorGL x.integers ϖ i ⟨f, hf⟩ = c • f then
    h.choose else 0

def heckePolynomial (N : PlaceNormalization E k F)
    (π : Submodule E (GL (Fin n) (AdeleRing k F) → E)) (x : Place k F) : E[X] :=
  X ^ n + ∑ i ∈ Finset.Icc 1 n,
    C ((-1) ^ i * (((N.sqrtq x)⁻¹ ^ (i * (n - i)) : Eˣ) : E) * heckeEigenvalue π x i) * X ^ (n - i)

def heckeEigenvalues (N : PlaceNormalization E k F)
    (π : Submodule E (GL (Fin n) (AdeleRing k F) → E)) :
    {x : Place k F // IsUnramifiedAt π x} → Multiset E :=
  fun x => (heckePolynomial N π x.1).roots

open Classical in
def satakeHeckeParameters [IsAlgClosed E] (N : PlaceNormalization E k F)
    (π : Submodule E (GL (Fin n) (AdeleRing k F) → E)) :
    {x : Place k F // IsUnramifiedAt π x} → ConjClasses (GL (Fin n) E) :=
  fun x => if h : ∃ u : Fin n → Eˣ, ∏ j, (X - C (u j : E)) = heckePolynomial N π x.1 then
    ConjClasses.mk (Units.map (diagonalRingHom (Fin n) E).toMonoidHom
      (MulEquiv.piUnits.symm h.choose)) else 1

end FunctionField

namespace Rat.AdelicGL2

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ
local notation "𝐆" => GL (Fin 2) ℝ × GL (Fin 2) 𝔸f

def IsLieDerivative (X : Matrix (Fin 2) (Fin 2) ℝ) (f f' : 𝐆 → ℂ) : Prop :=
  ∀ b (φ : (Fin 2 → Fin 2 → ℝ) → ℂ), ContDiffOn ℝ ∞ φ {m | (of m).det ≠ 0} →
    (∀ a : GL (Fin 2) ℝ, f (a, b) = φ (of.symm a.1)) → ∀ a : GL (Fin 2) ℝ,
      f' (a, b) = fderivWithin ℝ φ {m | (of m).det ≠ 0} (of.symm a.1) (of.symm (a.1 * X))

def IsSubrepresentation (W : Submodule ℂ (𝐆 → ℂ)) : Prop :=
  (∀ h : GL (Fin 2) 𝔸f, ∀ f ∈ W, (fun g : 𝐆 => f (g.1, g.2 * h)) ∈ W) ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℝ, ∀ f ∈ W, ∃ f' ∈ W, IsLieDerivative X f f') ∧
    ∀ r : GL (Fin 2) ℝ, (r : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthogonalGroup (Fin 2) ℝ →
      ∀ f ∈ W, (fun g : 𝐆 => f (g.1 * r, g.2)) ∈ W

def IsCuspidalAutomorphicRepresentation (W : Submodule ℂ (𝐆 → ℂ)) : Prop :=
  (∃ χ ρ, W ≤ cuspForms χ ρ) ∧ IsSubrepresentation W ∧ W ≠ ⊥ ∧
    ∀ U ≤ W, IsSubrepresentation U → U = ⊥ ∨ U = W

end Rat.AdelicGL2
