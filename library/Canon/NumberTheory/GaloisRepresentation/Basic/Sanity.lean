import Canon.NumberTheory.GaloisRepresentation.Basic
import Canon.RepresentationTheory.Compact.PeterWeyl
import Canon.RepresentationTheory.FiniteGroup.Constructions
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.Algebra.Constructions

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace GaloisRepresentation.BasicSanity

/-- The group `ℤˣ = {±1}` with the indiscrete topology (a helper test group). -/
def IndiscreteSign : Type := ℤˣ

instance : CommGroup IndiscreteSign := inferInstanceAs (CommGroup ℤˣ)

instance : TopologicalSpace IndiscreteSign := ⊤

/-- The element `-1` of `IndiscreteSign`. -/
def IndiscreteSign.neg : IndiscreteSign := (-1 : ℤˣ)

/-- A continuous map out of the indiscrete group into a T0 space is constant. -/
theorem IndiscreteSign.eq_of_continuous {X : Type*} [TopologicalSpace X] [T0Space X]
    {f : IndiscreteSign → X} (hf : Continuous f) (a b : IndiscreteSign) : f a = f b :=
  (Inseparable.map (show Inseparable a b from nhds_top.trans nhds_top.symm) hf).eq

/-- The sign character of `IndiscreteSign` on a `k`-module `V`: `±1` acts by `±1`. -/
def indiscreteSignRep (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] :
    Representation k IndiscreteSign V :=
  (Units.coeHom (Module.End k V)).comp (Units.map (Int.castRingHom (Module.End k V)).toMonoidHom)

/-- `-1` acts by `-1` in the sign character. -/
theorem indiscreteSignRep_neg (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (v : V) :
    indiscreteSignRep k V IndiscreteSign.neg v = -v := by
  show ((((-1 : ℤˣ) : ℤ) : Module.End k V)) v = -v
  simp only [Units.val_neg, Units.val_one, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    LinearMap.neg_apply, Module.End.one_apply]

/-- The tautological character of `Fˣ` on `F`: `u • x = u * x`. -/
def unitsRep (F : Type*) [Field F] : Representation F Fˣ F :=
  (Units.coeHom (Module.End F F)).comp (Units.map (Algebra.lsmul F F F).toRingHom.toMonoidHom)

/-- `unitsRep F u x = u * x`. -/
theorem unitsRep_apply (F : Type*) [Field F] (u : Fˣ) (x : F) : unitsRep F u x = u * x := by
  show (Algebra.lsmul F F F (u : F)) x = u * x
  simp only [Algebra.lsmul_coe, smul_eq_mul]

/-- Sanity: `g ↦ 1` on the one-dimensional `E`-vector space `E` is a linear
representation of any group `G`. Catches a carrier that is not `FDRep` (dimension, action).
Catalogue: nt-def-linear-representation. -/
theorem fdRep_exists_finrank_one_trivial (E G : Type) [Field E] [Group G] :
    ∃ V : FDRep E G, Module.finrank E V = 1 ∧ ∀ g, V.ρ g = 1 :=
  ⟨FDRep.of (Representation.trivial E G E), Module.finrank_self E, fun _ => rfl⟩

/-- Sanity (characterisation): `ρ` lands in `Aut_E(V)`: every `ρ g` is invertible. Catches a
reading by arbitrary endomorphisms of a monoid action.
Catalogue: nt-def-linear-representation. -/
theorem fdRep_isUnit_apply {E G : Type} [Field E] [Group G] (V : FDRep E G) (g : G) :
    IsUnit (V.ρ g) :=
  (Group.isUnit g).map V.ρ

/-- Sanity (degenerate): the trivial representation is continuous for any topologies.
Catalogue: nt-def-continuous-representation. -/
theorem isJointlyContinuous_trivial (k G V : Type*) [CommRing k] [Monoid G] [AddCommGroup V]
    [Module k V] [TopologicalSpace G] [TopologicalSpace V] :
    (Representation.trivial k G V).IsJointlyContinuous :=
  continuous_snd

/-- Non-example: the sign character of the indiscrete group `{±1}` on `ℚ_2` is not a
continuous representation, though each `ρ g = ±1` is a continuous map `ℚ_2 → ℚ_2`. Catches
separate continuity (Mathlib's `ContRepresentation`) in place of joint continuity.
Catalogue: nt-def-continuous-representation. -/
theorem not_isJointlyContinuous_signRep :
    ¬ (indiscreteSignRep ℚ_[2] ℚ_[2]).IsJointlyContinuous := by
  intro h
  have hf : Continuous fun g : IndiscreteSign => indiscreteSignRep ℚ_[2] ℚ_[2] g 1 :=
    h.comp (continuous_id.prodMk continuous_const)
  have h1 := IndiscreteSign.eq_of_continuous hf IndiscreteSign.neg 1
  simp only [indiscreteSignRep_neg, map_one, Module.End.one_apply] at h1
  norm_num at h1

/-- Sanity: the tautological character of `ℚ_2ˣ` on `ℚ_2` (with the
`2`-adic topologies) is a continuous representation. Catches a definition no nontrivial action
satisfies.
Catalogue: nt-def-continuous-representation. -/
theorem isJointlyContinuous_unitsRep : (unitsRep ℚ_[2]).IsJointlyContinuous := by
  show Continuous fun p : ℚ_[2]ˣ × ℚ_[2] => unitsRep ℚ_[2] p.1 p.2
  simp only [unitsRep_apply]
  exact (Units.continuous_val.comp continuous_fst).mul continuous_snd

/-- Sanity (agreement): for a group `G`, `Representation.IsJointlyContinuous` is the library's
`Representation.IsContinuous` (`Canon.RepresentationTheory.Compact.PeterWeyl`), by definition.
Catalogue: nt-def-continuous-representation. -/
theorem isJointlyContinuous_iff_isContinuous {k G V : Type*} [CommSemiring k] [Group G]
    [AddCommMonoid V] [Module k V] [TopologicalSpace G] [TopologicalSpace V]
    (ρ : Representation k G V) : ρ.IsJointlyContinuous ↔ ρ.IsContinuous :=
  Iff.rfl

/-- Sanity (agreement): for `V = ℚ_2` the topology induced from the coefficients is the `2`-adic
one, so the tautological character of `ℚ_2ˣ` is a continuous `ℚ_2`-linear representation.
Catches a topology on `V` other than the one induced from `E` (e.g. the discrete one).
Catalogue: nt-def-continuous-e-linear-representation. -/
theorem isContinuousLinear_unitsRep : (unitsRep ℚ_[2]).IsContinuousLinear := by
  unfold Representation.IsContinuousLinear
  rw [← eq_moduleTopology ℚ_[2] ℚ_[2]]
  exact isJointlyContinuous_unitsRep

/-- Sanity (characterisation): a continuous `R`-linear representation of the indiscrete group
`{±1}` on a free `R`-module, `R` a T0 topological ring, is trivial (matrix coefficients are
continuous). Catches a topology on `V` coarser than the one induced from `R`.
Catalogue: nt-def-continuous-e-linear-representation. -/
theorem apply_eq_of_isContinuousLinear_indiscrete {R V : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [T0Space R] [AddCommGroup V] [Module R V]
    [Module.Free R V] {ρ : Representation R IndiscreteSign V} (h : ρ.IsContinuousLinear)
    (g : IndiscreteSign) (v : V) : ρ g v = v := by
  let := moduleTopology R V
  have : IsModuleTopology R V := ⟨rfl⟩
  let b := Module.Free.chooseBasis R V
  refine b.ext_elem fun i => ?_
  have hf : Continuous fun g : IndiscreteSign => b.coord i (ρ g v) :=
    (IsModuleTopology.continuous_of_linearMap (b.coord i)).comp
      (h.comp (continuous_id.prodMk continuous_const))
  simpa using IndiscreteSign.eq_of_continuous hf g 1

/-- Sanity (degenerate): the trivial representation is continuous `k`-linear.
Catalogue: nt-def-continuous-e-linear-representation. -/
theorem isContinuousLinear_trivial (k G V : Type*) [CommRing k] [TopologicalSpace k] [Monoid G]
    [AddCommGroup V] [Module k V] [TopologicalSpace G] :
    (Representation.trivial k G V).IsContinuousLinear :=
  letI := moduleTopology k V
  isJointlyContinuous_trivial k G V

/-- For `2 ∈ ℚˣ` acting on `ℚ` by multiplication, `(2 · id)(1) = id(2⁻¹ · 1)`
is `1/2`, not `2`. Catches the action `φ ∘ ρ g` without the inverse.
Catalogue: nt-con-dual-representation. -/
theorem dual_unitsRep_two :
    (unitsRep ℚ).dual (Units.mk0 2 two_ne_zero) LinearMap.id 1 = 1 / 2 := by
  rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    unitsRep_apply]
  norm_num

/-- Sanity (degenerate): the dual of the trivial representation is trivial.
Catalogue: nt-con-dual-representation. -/
theorem dual_trivial (k G V : Type*) [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (g : G) : (Representation.trivial k G V).dual g = 1 := by
  ext φ v
  simp only [Representation.dual_apply, Representation.trivial_apply, Module.Dual.transpose_apply,
    LinearMap.comp_apply, Module.End.one_apply]

/-- Sanity (characterisation): if `g` acts on `V` by a scalar `c`, it acts on `⋀^r V` by `c ^ r`
(so `-1` acts on `⋀^2 V` by `1`). Catches an action that ignores `ρ`.
Catalogue: nt-con-exterior-power-representation. -/
theorem exteriorPower_apply_of_eq_smul {k G V : Type*} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} {g : G} {c : k} (h : ρ g = c • 1)
    (r : ℕ) : ρ.monoidExteriorPower r g = c ^ r • 1 := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun m => ?_)
  show exteriorPower.map r (ρ g) (exteriorPower.ιMulti k r m) = _
  rw [exteriorPower.map_apply_ιMulti, h]
  simp only [LinearMap.coe_smul, Function.comp_def, Pi.smul_apply, Module.End.one_apply,
    AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    LinearMap.smul_compAlternatingMap, AlternatingMap.smul_apply,
    LinearMap.compAlternatingMap_apply]

/-- Sanity (degenerate): `⋀^0 V = k` carries the trivial action.
Catalogue: nt-con-exterior-power-representation. -/
theorem exteriorPower_zero {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) (g : G) : ρ.monoidExteriorPower 0 g = 1 := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun m => ?_)
  show exteriorPower.map 0 (ρ g) (exteriorPower.ιMulti k 0 m) = _
  rw [exteriorPower.map_apply_ιMulti, LinearMap.compAlternatingMap_apply, Module.End.one_apply]
  congr 1
  exact funext fun i => i.elim0

/-- Agreement: for a group `G`, `ρ.monoidExteriorPower r` is the library's
`Representation.exteriorPower r ρ` (`Canon.RepresentationTheory.FiniteGroup.Constructions`), by
definition.
Catalogue: nt-con-exterior-power-representation. -/
theorem monoidExteriorPower_eq_exteriorPower {k G V : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (r : ℕ) :
    ρ.monoidExteriorPower r = Representation.exteriorPower r ρ :=
  rfl

/-- `Sym(f)` sends `v₁ ⋯ v_r` to `f v₁ ⋯ f v_r`. Catches a map that is
not `⨂ f` on generators.
Catalogue: nt-con-symmetric-power-representation. -/
theorem symmetricPowerMap_tprod {R ι : Type} [CommSemiring R] {M N : Type*} [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) (m : ι → M) :
    SymmetricPower.map f (⨂ₛ[R] i, m i) = ⨂ₛ[R] i, f (m i) := by
  show SymmetricPower.mk R ι N (PiTensorProduct.map (fun _ => f) (PiTensorProduct.tprod R m)) = _
  rw [PiTensorProduct.map_tprod]
  rfl

/-- Sanity (characterisation): if `g` acts on `V` by a scalar `c`, it acts on `Sym^r V` by
`c ^ r`. Catches an action that ignores `ρ`.
Catalogue: nt-con-symmetric-power-representation. -/
theorem symmetricPower_apply_of_eq_smul {k : Type} {G V : Type*} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} {g : G} {c : k} (h : ρ g = c • 1)
    (r : ℕ) : ρ.symmetricPower r g = c ^ r • 1 := by
  refine LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top k (Fin r) V) fun m => ?_
  show SymmetricPower.mk k (Fin r) V _ = c ^ r • SymmetricPower.mk k (Fin r) V _
  simp only [LinearMap.toAddMonoidHom_coe, PiTensorProduct.map_tprod, h, LinearMap.smul_apply,
    Module.End.one_apply, MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, map_smul]

/-- Degenerate case: `Sym^0 V = k` carries the trivial action.
Catalogue: nt-con-symmetric-power-representation. -/
theorem symmetricPower_zero {k : Type} {G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) (g : G) : ρ.symmetricPower 0 g = 1 := by
  refine LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top k (Fin 0) V) fun m => ?_
  show SymmetricPower.mk k (Fin 0) V _ = SymmetricPower.mk k (Fin 0) V _
  simp only [LinearMap.toAddMonoidHom_coe, PiTensorProduct.map_tprod]
  exact congrArg _ (congrArg _ (funext fun i => i.elim0))

section Coind

variable {E C M G : Type*} [CommRing E] [CommRing C] [Algebra E C] [AddCommGroup M] [Module C M]
  [Module E M] [Group G] {H : Subgroup G} {ρC : Representation E H C} {ρM : Representation E H M}

/-- Sanity (characterisation): `B = Ind_H^G C` acts on `Ind_H^G M` pointwise,
`(f · m)(x) = f(x) • m(x)`. Catches an action that ignores `f` or `m`.
Catalogue: nt-con-induced-representation. -/
theorem coindSMul_apply (hρ : ∀ (h : H) (c : C) (m : M), ρM h (c • m) = ρC h c • ρM h m)
    (f : Representation.coindV H.subtype ρC) (m : Representation.coindV H.subtype ρM) (x : G) :
    (Representation.coindSMul hρ f m : G → M) x = (f : G → C) x • (m : G → M) x :=
  rfl

/-- Sanity (characterisation): the action of `G` on `Ind_H^G M` is semilinear over its action on
`B = Ind_H^G C`, `g • (f · m) = (g • f) · (g • m)`.
Catalogue: nt-con-induced-representation. -/
theorem coind_coindSMul (hρ : ∀ (h : H) (c : C) (m : M), ρM h (c • m) = ρC h c • ρM h m)
    (g : G) (f : Representation.coindV H.subtype ρC) (m : Representation.coindV H.subtype ρM) :
    Representation.coind H.subtype ρM g (Representation.coindSMul hρ f m) =
      Representation.coindSMul hρ (Representation.coind H.subtype ρC g f)
        (Representation.coind H.subtype ρM g m) :=
  rfl

/-- When `H` fixes `1 ∈ C`, the constant function `1 ∈ B = Ind_H^G C`
acts on `Ind_H^G M` as the identity. Catches a B-action without a unit.
Catalogue: nt-con-induced-representation. -/
theorem coindSMul_one (hρ : ∀ (h : H) (c : C) (m : M), ρM h (c • m) = ρC h c • ρM h m)
    (h1 : ∀ h, ρC h 1 = 1) (n : Representation.coindV H.subtype ρM) :
    Representation.coindSMul hρ ⟨fun _ => 1, (Representation.mem_coindV _ _ _).2
      fun h _ => (h1 h).symm⟩ n = n := by
  ext x
  exact one_smul C _

/-- Fontaine's `Ind_H^G M` has `G` acting by right translation,
`(g • f) x = f (x * g)`. Pins Mathlib's `coind` (not the tensor induction `Representation.ind`).
Catalogue: nt-con-induced-representation. -/
theorem coind_subtype_apply (ρ : Representation E H M) (g x : G)
    (f : Representation.coindV H.subtype ρ) :
    (Representation.coind H.subtype ρ g f : G → M) x = (f : G → M) (x * g) :=
  rfl

end Coind

/-- `g ∈ Ker(ρ mod I)` iff `ρ g v - v ∈ I V` for every `v`, i.e. `g`
acts trivially on `V / I V`. Catches a quotient by the wrong submodule.
Catalogue: nt-con-fixed-field-tower-associated-to-a-representation. -/
theorem mem_reductionKer_iff {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) (I : Ideal k) (g : G) :
    g ∈ ρ.reductionKer I ↔ ∀ v, ρ g v - v ∈ I • (⊤ : Submodule k V) := by
  simp only [Representation.reductionKer, MonoidHom.mem_ker, LinearMap.ext_iff,
    Module.End.one_apply]
  constructor
  · intro h v
    simpa [Submodule.Quotient.eq] using h (Submodule.Quotient.mk v)
  · intro h x
    induction x using Submodule.Quotient.induction_on with
    | H v => simpa [Submodule.Quotient.eq] using h v

/-- Example: for the sign character of `{±1}` on `ℤ`, `-1` acts trivially mod `2` but not
mod `3`. Catches `reductionKer` being all of `G` (or the kernel of `ρ` itself).
Catalogue: nt-con-fixed-field-tower-associated-to-a-representation. -/
theorem neg_mem_reductionKer_signRep :
    IndiscreteSign.neg ∈ (indiscreteSignRep ℤ ℤ).reductionKer (Ideal.span {2}) ∧
      IndiscreteSign.neg ∉ (indiscreteSignRep ℤ ℤ).reductionKer (Ideal.span {3}) := by
  simp only [mem_reductionKer_iff, indiscreteSignRep_neg, Ideal.smul_top_eq_map,
    Algebra.algebraMap_self, Ideal.map_id, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
  refine ⟨fun v => ⟨-v, by ring⟩, fun h => ?_⟩
  have := h 1
  omega

end GaloisRepresentation.BasicSanity

namespace GaloisRepresentation.BasicSanity

/-- Sanity (characterisation): every `ℓ`-adic representation of the indiscrete group `{±1}` is
trivial (the sign character on `ℚ_ℓ` is a representation but not an `ℓ`-adic one). Catches the
continuity condition being dropped.
Catalogue: nt-def-adic-representation. -/
theorem lAdicRep_apply_eq_of_indiscrete {ℓ : ℕ} [Fact ℓ.Prime] (V : LAdicRep ℓ IndiscreteSign)
    (g : IndiscreteSign) (v : V.obj) : V.obj.ρ g v = v :=
  apply_eq_of_isContinuousLinear_indiscrete V.property g v

/-- The tautological character of `ℚ_2ˣ` on `ℚ_2` is a `2`-adic representation
on which `2` acts nontrivially. Catches a definition only trivial actions satisfy.
Catalogue: nt-def-adic-representation. -/
theorem lAdicRep_exists_apply_ne :
    ∃ (V : LAdicRep 2 ℚ_[2]ˣ) (g : ℚ_[2]ˣ) (v : V.obj), V.obj.ρ g v ≠ v := by
  refine ⟨⟨FDRep.of (unitsRep ℚ_[2]), isContinuousLinear_unitsRep⟩,
    Units.mk0 2 two_ne_zero, (1 : ℚ_[2]), ?_⟩
  show unitsRep ℚ_[2] _ 1 ≠ 1
  rw [unitsRep_apply]
  norm_num

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- A `ℤ_ℓ`-representation has no `ℓ`-torsion (it is free). Catches
the freeness condition being dropped (`ℤ/ℓ` would qualify).
Catalogue: nt-def-representation. -/
theorem padicIntRep_eq_zero_of_smul_eq_zero {G : Type*} [Group G] [TopologicalSpace G]
    (T : PadicIntRep ℓ G) (v : T.obj) (h : (ℓ : ℤ_[ℓ]) • v = 0) : v = 0 := by
  have := T.property.1
  exact (smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)).1 h

/-- Every `ℤ_ℓ`-representation of the indiscrete group `{±1}` is
trivial. Catches the continuity condition being dropped.
Catalogue: nt-def-representation. -/
theorem padicIntRep_apply_eq_of_indiscrete (T : PadicIntRep ℓ IndiscreteSign)
    (g : IndiscreteSign) (v : T.obj) : T.obj.ρ g v = v :=
  haveI := T.property.1
  apply_eq_of_isContinuousLinear_indiscrete T.property.2 g v

/-- Degenerate case: `ℤ_ℓ` with the trivial action is a `ℤ_ℓ`-representation of rank one.
Catalogue: nt-def-representation. -/
theorem padicIntRep_exists_trivial (G : Type) [Group G] [TopologicalSpace G] :
    ∃ T : PadicIntRep ℓ G, Module.finrank ℤ_[ℓ] T.obj = 1 ∧ ∀ g, T.obj.ρ g = 1 :=
  ⟨⟨FDRep.of (Representation.trivial ℤ_[ℓ] G ℤ_[ℓ]), Module.Free.self ℤ_[ℓ],
    isContinuousLinear_trivial ℤ_[ℓ] G ℤ_[ℓ]⟩, Module.finrank_self ℤ_[ℓ], fun _ => rfl⟩

variable {K Ks : Type*} [Field K] [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]

/-- Sanity (degenerate): `K_0 = K`, since `T / ℓ^0 T = 0`. Catches an off-by-one index.
Catalogue: nt-con-fixed-field-tower-associated-to-a-representation. -/
theorem fixedFieldTower_zero (T : PadicIntRep ℓ (Field.absoluteGaloisGroupOf K Ks)) :
    T.fixedFieldTower 0 = ⊥ := by
  have hH : Representation.reductionKer T.obj.ρ (Ideal.span {(ℓ : ℤ_[ℓ]) ^ 0}) = ⊤ := by
    refine eq_top_iff.2 fun g _ => (mem_reductionKer_iff _ _ g).2 fun v => ?_
    rw [pow_zero, Ideal.span_singleton_one, Submodule.top_smul]
    exact Submodule.mem_top
  rw [PadicIntRep.fixedFieldTower, hH]
  exact InfiniteGalois.fixedField_bot

/-- Sanity (characterisation): the tower increases, `K_n ⊆ K_{n+1}`. Catches a decreasing index.
Catalogue: nt-con-fixed-field-tower-associated-to-a-representation. -/
theorem fixedFieldTower_mono (T : PadicIntRep ℓ (Field.absoluteGaloisGroupOf K Ks)) (n : ℕ) :
    T.fixedFieldTower n ≤ T.fixedFieldTower (n + 1) :=
  IntermediateField.fixedField_antitone fun g hg =>
    (mem_reductionKer_iff _ _ g).2 fun v =>
      Submodule.smul_mono_left
        (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ n.le_succ))
        ((mem_reductionKer_iff _ _ g).1 hg v)

/-- Sanity (characterisation): every `K_n` lies in `K_∞`.
Catalogue: nt-con-fixed-field-tower-associated-to-a-representation. -/
theorem fixedFieldTower_le_limit (T : PadicIntRep ℓ (Field.absoluteGaloisGroupOf K Ks))
    (n : ℕ) : T.fixedFieldTower n ≤ T.fixedFieldTowerLimit :=
  IntermediateField.fixedField_antitone fun g hg =>
    (mem_reductionKer_iff _ _ g).2 fun v => by
      rw [MonoidHom.mem_ker.1 hg, Module.End.one_apply, sub_self]
      exact zero_mem _

/-- Sanity (degenerate, upper bound): for the trivial action `Ker ρ = G_K`, so `K_∞ = K`.
Catches `K_∞ = K^s` (or any field not cut out by `Ker ρ`).
Catalogue: nt-con-fixed-field-tower-associated-to-a-representation. -/
theorem fixedFieldTowerLimit_eq_bot_of_trivial
    (T : PadicIntRep ℓ (Field.absoluteGaloisGroupOf K Ks)) (hT : ∀ g, T.obj.ρ g = 1) :
    T.fixedFieldTowerLimit = ⊥ := by
  have hH : MonoidHom.ker T.obj.ρ = ⊤ := eq_top_iff.2 fun g _ => MonoidHom.mem_ker.2 (hT g)
  rw [PadicIntRep.fixedFieldTowerLimit, hH]
  exact InfiniteGalois.fixedField_bot

end GaloisRepresentation.BasicSanity

end
