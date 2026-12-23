/-
The coinduced modules and dual Weyl modules of the restricted quantum group: reciprocity.
-/
import Canon.QuantumGroup.RestrictedDualWeyl
import Canon.Lemmas.QuantumGroup.RestrictedWeightCharacter
import Canon.Lemmas.QuantumGroup.RestrictedTypeOneSubmodule
import Canon.Lemmas.QuantumGroup.RestrictedWeightIndependence

/-!
# Lemmas on coinduced modules and dual Weyl modules

Let `U` be the restricted quantum group at a unit `ζ` of a commutative ring `B`, let
`I(x) = RestrictedUq.DualWeylModule.CoinducedModule C B ζ x` be the module coinduced from the
character `x` of the negative quantum Borel subalgebra, and
`∇(x) = RestrictedUq.DualWeylModule C B ζ x` the dual Weyl module inside it.

* `CoinducedModule.eval`: the evaluation `f ↦ f 1` on `I(x)`; it transforms through the
  character `x` under the generators of the negative Borel subalgebra, and `f u` is the
  evaluation of `u • f`.
* `CoinducedModule.liftRep`, `CoinducedModule.lift`: reciprocity: a `B`-linear form `l` on a
  `U`-module `V` that transforms through the character `x` under the generators of the negative
  Borel subalgebra gives the homomorphism `v ↦ (u ↦ l (u • v))` from `V` to `I(x)`; a
  homomorphism to `I(x)` is determined by its composite with the evaluation
  (`CoinducedModule.hom_ext`).
* `isInternal_weightSpace_iff`: a module is the direct sum of its weight spaces exactly when it
  is their sum.
* `le_dualWeylModule`, `dualWeylModule_le`, `range_le_dualWeylModule`: the submodules
  of `I(x)` that are finitely generated over `B` and of type 1 lie in `∇(x)`, and so does the
  image of every homomorphism from such a module.
* `CoinducedModule.counit`: the counit of `U` is an element of `I(0)`, on which `U` acts through
  the counit; it lies in `∇(0)`.
-/

namespace QuantumGroup

namespace RestrictedUq

open DualWeylModule

open scoped Classical in
/-- A representation of the restricted quantum group is the direct sum of its weight spaces
exactly when it is the sum of its weight spaces: the weight spaces are always independent. -/
theorem isInternal_weightSpace_iff {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B]
    {ζ : Bˣ} {V : Type*} [AddCommGroup V] [Module B V]
    (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V) :
    DirectSum.IsInternal (fun y : I → ℤ => weightSpace ρ y) ↔ IsTypeOne ρ := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  exact ⟨fun h => h.2, fun h => ⟨weightSpace_iSupIndep ρ, h⟩⟩

namespace DualWeylModule.CoinducedModule

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ) (x : I → ℤ)

variable {C B ζ x}

/-- An element `u` of the restricted quantum group acts on a function `f` of the coinduced module by
right translation: `(u • f) y = f (y * u)`. -/
theorem smul_apply (u : RestrictedUq (RootDatum.rootLattice C) B ζ)
    (f : CoinducedModule C B ζ x) (y : RestrictedUq (RootDatum.rootLattice C) B ζ) :
    (u • f).1 y = f.1 (y * u) :=
  rfl

/-- A scalar `b` of the base ring acts on the coinduced module value by value: `(b • f) y = b * f
y`. -/
theorem base_smul_apply (b : B) (f : CoinducedModule C B ζ x)
    (y : RestrictedUq (RootDatum.rootLattice C) B ζ) : (b • f).1 y = b * f.1 y :=
  rfl

/-- The sum of two elements of the coinduced module is their sum value by value. -/
theorem add_apply (f g : CoinducedModule C B ζ x)
    (y : RestrictedUq (RootDatum.rootLattice C) B ζ) : (f + g).1 y = f.1 y + g.1 y :=
  rfl

/-- An element of the coinduced module vanishes on the products `F_i^(r) * y` with `r ≠ 0`. -/
theorem apply_F_mul (f : CoinducedModule C B ζ x) (i : I) {r : ℕ} (hr : r ≠ 0)
    (y : RestrictedUq (RootDatum.rootLattice C) B ζ) :
    f.1 (F (RootDatum.rootLattice C) B ζ i r * y) = 0 :=
  f.2.1 i r hr y

/-- An element `f` of the coinduced module transforms through the character `x` under the elements
`K_μ`: the value of `f` at `K_μ * y` is `ζ ^ C.weight x μ` times its value at `y`. -/
theorem apply_K_mul (f : CoinducedModule C B ζ x) (μ : I →₀ ℤ)
    (y : RestrictedUq (RootDatum.rootLattice C) B ζ) :
    f.1 (K (RootDatum.rootLattice C) B ζ μ * y) = ((ζ ^ C.weight x μ : Bˣ) : B) * f.1 y :=
  f.2.2.1 μ y

/-- An element `f` of the coinduced module transforms through the character `x` under the binomial
elements: its value at `kBinomial i c t * y` is the Gaussian binomial coefficient `qBinomialInt (ζ ^
C.d i) (x i + c) t` times its value at `y`. -/
theorem apply_kBinomial_mul (f : CoinducedModule C B ζ x) (i : I) (c : ℤ) (t : ℕ)
    (y : RestrictedUq (RootDatum.rootLattice C) B ζ) :
    f.1 (kBinomial (RootDatum.rootLattice C) B ζ i c t * y) =
      qBinomialInt (ζ ^ C.d i) (x i + c) t * f.1 y :=
  f.2.2.2 i c t y

variable (C B ζ x)

/-- The evaluation `f ↦ f 1` on the coinduced module. -/
noncomputable def eval : CoinducedModule C B ζ x →ₗ[B] B where
  toFun f := f.1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {C B ζ x}

/-- The evaluation `eval C B ζ x` sends `f` to its value at `1`. -/
theorem eval_apply (f : CoinducedModule C B ζ x) : eval C B ζ x f = f.1 1 :=
  rfl

/-- The value of `f` at `u` is the evaluation of `u • f`. -/
theorem eval_smul (u : RestrictedUq (RootDatum.rootLattice C) B ζ)
    (f : CoinducedModule C B ζ x) : eval C B ζ x (u • f) = f.1 u := by
  rw [eval_apply, smul_apply, one_mul]

/-- The evaluation kills the images of the divided powers `F_i^(r)`, `r ≠ 0`. -/
theorem eval_F_smul (i : I) {r : ℕ} (hr : r ≠ 0) (f : CoinducedModule C B ζ x) :
    eval C B ζ x (F (RootDatum.rootLattice C) B ζ i r • f) = 0 := by
  rw [eval_smul, ← mul_one (F (RootDatum.rootLattice C) B ζ i r), apply_F_mul f i hr]

/-- The evaluation of `K_μ • f` is `ζ ^ C.weight x μ` times the evaluation of `f`. -/
theorem eval_K_smul (μ : I →₀ ℤ) (f : CoinducedModule C B ζ x) :
    eval C B ζ x (K (RootDatum.rootLattice C) B ζ μ • f) =
      ((ζ ^ C.weight x μ : Bˣ) : B) * eval C B ζ x f := by
  rw [eval_smul, ← mul_one (K (RootDatum.rootLattice C) B ζ μ), apply_K_mul, eval_apply]

/-- The evaluation of a binomial element `kBinomial i c t` applied to `f` is the Gaussian binomial
coefficient `qBinomialInt (ζ ^ C.d i) (x i + c) t` times the evaluation of `f`. -/
theorem eval_kBinomial_smul (i : I) (c : ℤ) (t : ℕ) (f : CoinducedModule C B ζ x) :
    eval C B ζ x (kBinomial (RootDatum.rootLattice C) B ζ i c t • f) =
      qBinomialInt (ζ ^ C.d i) (x i + c) t * eval C B ζ x f := by
  rw [eval_smul, ← mul_one (kBinomial (RootDatum.rootLattice C) B ζ i c t), apply_kBinomial_mul,
    eval_apply]

/-- An element of the coinduced module is zero when the evaluation kills all its images. -/
theorem eq_zero_of_forall_eval_smul {f : CoinducedModule C B ζ x}
    (h : ∀ u : RestrictedUq (RootDatum.rootLattice C) B ζ, eval C B ζ x (u • f) = 0) : f = 0 :=
  Subtype.ext (LinearMap.ext fun u => by
    rw [← eval_smul, h]
    rfl)

section Lift

variable {V : Type*} [AddCommGroup V] [Module B V]

/-- Reciprocity for a representation `ρ` of the restricted quantum group on `V`: a linear form
`l` on `V` that transforms through the character `x` under the generators of the negative Borel
subalgebra gives the map `v ↦ (u ↦ l (ρ u v))` from `V` to the coinduced module. -/
noncomputable def liftRep (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V)
    (l : V →ₗ[B] B)
    (hF : ∀ (i : I) (r : ℕ), r ≠ 0 → ∀ v, l (ρ (F (RootDatum.rootLattice C) B ζ i r) v) = 0)
    (hK : ∀ (μ : I →₀ ℤ) (v), l (ρ (K (RootDatum.rootLattice C) B ζ μ) v) =
      ((ζ ^ C.weight x μ : Bˣ) : B) * l v)
    (hb : ∀ (i : I) (c : ℤ) (t : ℕ) (v), l (ρ (kBinomial (RootDatum.rootLattice C) B ζ i c t) v) =
      qBinomialInt (ζ ^ C.d i) (x i + c) t * l v) :
    V →ₗ[B] CoinducedModule C B ζ x where
  toFun v := ⟨
    { toFun := fun u => l (ρ u v)
      map_add' := fun u u' => by rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun b u => by
        rw [map_smul, LinearMap.smul_apply, map_smul, RingHom.id_apply] },
    fun i r hr u => by
      change l (ρ (F (RootDatum.rootLattice C) B ζ i r * u) v) = 0
      rw [map_mul]
      exact hF i r hr _,
    fun μ u => by
      change l (ρ (K (RootDatum.rootLattice C) B ζ μ * u) v) = _ * l (ρ u v)
      rw [map_mul]
      exact hK μ _,
    fun i c t u => by
      change l (ρ (kBinomial (RootDatum.rootLattice C) B ζ i c t * u) v) = _ * l (ρ u v)
      rw [map_mul]
      exact hb i c t _⟩
  map_add' v w := Subtype.ext (LinearMap.ext fun u => by
    change l (ρ u (v + w)) = l (ρ u v) + l (ρ u w)
    rw [map_add, map_add])
  map_smul' b v := Subtype.ext (LinearMap.ext fun u => by
    change l (ρ u (b • v)) = b * l (ρ u v)
    rw [map_smul, map_smul, smul_eq_mul])

variable (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V) (l : V →ₗ[B] B)
  (hF : ∀ (i : I) (r : ℕ), r ≠ 0 → ∀ v, l (ρ (F (RootDatum.rootLattice C) B ζ i r) v) = 0)
  (hK : ∀ (μ : I →₀ ℤ) (v), l (ρ (K (RootDatum.rootLattice C) B ζ μ) v) =
    ((ζ ^ C.weight x μ : Bˣ) : B) * l v)
  (hb : ∀ (i : I) (c : ℤ) (t : ℕ) (v), l (ρ (kBinomial (RootDatum.rootLattice C) B ζ i c t) v) =
    qBinomialInt (ζ ^ C.d i) (x i + c) t * l v)

/-- The function `liftRep ρ l hF hK hb v` of the coinduced module sends `u` to `l (ρ u v)`. -/
theorem liftRep_apply_apply (v : V) (u : RestrictedUq (RootDatum.rootLattice C) B ζ) :
    (liftRep ρ l hF hK hb v).1 u = l (ρ u v) :=
  rfl

/-- The evaluation of `liftRep ρ l hF hK hb v` is `l v`. -/
theorem eval_liftRep (v : V) : eval C B ζ x (liftRep ρ l hF hK hb v) = l v := by
  rw [eval_apply, liftRep_apply_apply, map_one, Module.End.one_apply]

/-- The map given by reciprocity is a homomorphism of representations. -/
theorem isRepHom_liftRep :
    Hopf.IsRepHom ρ (Algebra.lsmul B B (CoinducedModule C B ζ x) :
      RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B (CoinducedModule C B ζ x))
      (liftRep ρ l hF hK hb) := fun a => LinearMap.ext fun v =>
  Subtype.ext (LinearMap.ext fun u => by
    change l (ρ u (ρ a v)) = l (ρ (u * a) v)
    rw [map_mul, Module.End.mul_apply])

end Lift

section Module

variable {V : Type*} [AddCommGroup V] [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]

/-- A homomorphism to the coinduced module is determined by its composite with the
evaluation. -/
theorem hom_ext {φ ψ : V →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] CoinducedModule C B ζ x}
    (h : ∀ v, eval C B ζ x (φ v) = eval C B ζ x (ψ v)) : φ = ψ :=
  LinearMap.ext fun v => Subtype.ext (LinearMap.ext fun u => by
    rw [← eval_smul, ← eval_smul, ← map_smul, ← map_smul, h])

variable [Module B V] [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) V]

/-- Reciprocity: a linear form `l` on a module `V` over the restricted quantum group that
transforms through the character `x` under the generators of the negative Borel subalgebra
gives the homomorphism `v ↦ (u ↦ l (u • v))` from `V` to the coinduced module. -/
noncomputable def lift (l : V →ₗ[B] B)
    (hF : ∀ (i : I) (r : ℕ), r ≠ 0 → ∀ v : V, l (F (RootDatum.rootLattice C) B ζ i r • v) = 0)
    (hK : ∀ (μ : I →₀ ℤ) (v : V), l (K (RootDatum.rootLattice C) B ζ μ • v) =
      ((ζ ^ C.weight x μ : Bˣ) : B) * l v)
    (hb : ∀ (i : I) (c : ℤ) (t : ℕ) (v : V),
      l (kBinomial (RootDatum.rootLattice C) B ζ i c t • v) =
        qBinomialInt (ζ ^ C.d i) (x i + c) t * l v) :
    V →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] CoinducedModule C B ζ x :=
  { liftRep (Algebra.lsmul B B V) l hF hK hb with
    map_smul' := fun a v =>
      LinearMap.congr_fun (isRepHom_liftRep (Algebra.lsmul B B V) l hF hK hb a) v }

/-- The evaluation of `lift l hF hK hb v` is `l v`: the lift followed by the evaluation is the
linear form `l`. -/
theorem eval_lift (l : V →ₗ[B] B)
    (hF : ∀ (i : I) (r : ℕ), r ≠ 0 → ∀ v : V, l (F (RootDatum.rootLattice C) B ζ i r • v) = 0)
    (hK : ∀ (μ : I →₀ ℤ) (v : V), l (K (RootDatum.rootLattice C) B ζ μ • v) =
      ((ζ ^ C.weight x μ : Bˣ) : B) * l v)
    (hb : ∀ (i : I) (c : ℤ) (t : ℕ) (v : V),
      l (kBinomial (RootDatum.rootLattice C) B ζ i c t • v) =
        qBinomialInt (ζ ^ C.d i) (x i + c) t * l v) (v : V) :
    eval C B ζ x (lift l hF hK hb v) = l v :=
  eval_liftRep (Algebra.lsmul B B V) l hF hK hb v

end Module

end DualWeylModule.CoinducedModule

section DualWeyl

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ} {x : I → ℤ}

/-- A submodule of the coinduced module that is finitely generated over the base ring and of
type 1 lies in the dual Weyl module. -/
theorem le_dualWeylModule
    {N : Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) (CoinducedModule C B ζ x)}
    (hfin : Module.Finite B N)
    (h1 : IsTypeOne (Algebra.lsmul B B N :
      RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B N)) :
    N ≤ DualWeylModule C B ζ x :=
  le_sSup ⟨hfin, (isInternal_weightSpace_iff _).2 h1⟩

/-- The dual Weyl module lies in every submodule of the coinduced module that contains the
submodules that are finitely generated over the base ring and of type 1. -/
theorem dualWeylModule_le
    {P : Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) (CoinducedModule C B ζ x)}
    (h : ∀ N : Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) (CoinducedModule C B ζ x),
      Module.Finite B N → IsTypeOne (Algebra.lsmul B B N :
        RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B N) → N ≤ P) :
    DualWeylModule C B ζ x ≤ P :=
  sSup_le fun N hN => h N hN.1 ((isInternal_weightSpace_iff _).1 hN.2)

/-- A homomorphism to the coinduced module from a module that is finitely generated over the
base ring and of type 1 has its image in the dual Weyl module. -/
theorem range_le_dualWeylModule {V : Type*} [AddCommGroup V] [Module B V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) V] [Module.Finite B V]
    (hV : IsTypeOne (Algebra.lsmul B B V :
      RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V))
    (φ : V →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] CoinducedModule C B ζ x) :
    LinearMap.range φ ≤ DualWeylModule C B ζ x :=
  le_dualWeylModule (finite_range φ) (isTypeOne_range hV φ)

end DualWeyl

end RestrictedUq

end QuantumGroup
