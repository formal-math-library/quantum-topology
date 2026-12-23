import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalAction
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.WeightShift
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Deformation.Enveloping

/-!
# Weight representations over formal power series at parameter one and at `exp (c ℏ / 2)`

In finite type an isomorphism `U_ℏ ≅ U(g)⟦ℏ⟧` that fixes the `H i` identifies the weight
representations over `k⟦ℏ⟧` at parameter one with those at a parameter `q` with `q ^ d i = q i`,
for every root datum: the space, the weight spaces and the linear maps stay, and the operators
`E i`, `F i` are replaced by the action of their images.

## Main definitions

* `Canon.FormalQuantumGroup.EnvelopingTrivialisation`: such an isomorphism.
* `Canon.FormalQuantumGroup.EnvelopingTrivialisation.deformEquivalence`: the equivalence of
  categories.
-/

noncomputable section

open CategoryTheory
open PowerSeries (X)
open CartanMatrix (Generators)

namespace Canon

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] WeightRepresentation.endAlgebra
  WeightRepresentation.endAlgebra_isScalarTower

namespace WeightRepresentation

open FormalQuantumGroup FormalQuantumGroup.Classical

variable {k : Type u} [Field k] {I : Type w} {D : CartanDatum I} {Y : Type v} [AddCommGroup Y]
  {R : RootDatum D Y} {q : (PowerSeries k)ˣ}

/-- The `E i` and `F i` commute with what is constant on the cosets of the root lattice. -/
theorem commute_weightScalar_operators (W : WeightRepresentation R q) {f : Y → PowerSeries k}
    (hf : ∀ μ i, f (μ + R.root i) = f μ) (i : I) :
    Commute (W.weightScalar f) (W.E i) ∧ Commute (W.weightScalar f) (W.F i) := by
  refine ⟨W.ext_weight fun μ v hv => ?_, W.ext_weight fun μ v hv => ?_⟩
  · simp [W.weightScalar_apply _ hv, W.weightScalar_apply _ (W.E_mem i μ v hv), hf]
  · have h : f (μ - R.root i) = f μ := by simpa using (hf (μ - R.root i) i).symm
    simp [W.weightScalar_apply _ hv, W.weightScalar_apply _ (W.F_mem i μ v hv), h]

variable [Algebra ℚ k]

/-- The action of the symbols of `U_ℏ` on a weight representation: `H i` is the value of the
coroot on the weights. -/
def symbolAction (W : WeightRepresentation R q) :
    Free I k →ₐ[k] Module.End (PowerSeries k) W.space :=
  FreeAlgebra.lift k (Sum.elim (fun i => W.weightScalar fun μ => (R.coroot i μ : PowerSeries k))
    (Sum.elim W.E W.F))

omit [Algebra ℚ k] in
/-- The value at the symbol `H i`. -/
@[simp]
theorem symbolAction_H (W : WeightRepresentation R q) (i : I) :
    W.symbolAction (freeH i) = W.weightScalar fun μ => (R.coroot i μ : PowerSeries k) := by
  simp [symbolAction, freeH]

omit [Algebra ℚ k] in
/-- The value at the symbol `E i`. -/
@[simp]
theorem symbolAction_E (W : WeightRepresentation R q) (i : I) :
    W.symbolAction (freeE i) = W.E i := by
  simp [symbolAction, freeE]

omit [Algebra ℚ k] in
/-- The value at the symbol `F i`. -/
@[simp]
theorem symbolAction_F (W : WeightRepresentation R q) (i : I) :
    W.symbolAction (freeF i) = W.F i := by
  simp [symbolAction, freeF]

variable {d : I → kˣ}

/-- At a parameter with `q ^ d i = q i` the relators of `U_ℏ` act as zero. -/
theorem adicEval_symbolAction_rel (W : WeightRepresentation R q)
    (hq : ∀ i, q ^ D.d i = FormalQuantumGroup.q d i) {r : PowerSeries (Free I k)}
    (h : Rel d D.a r) : adicEval W.symbolAction r = 0 := by
  cases h with
  | H_H i j =>
    rw [adicEval_C]
    refine W.ext_weight fun μ v hv => ?_
    simp [W.weightScalar_apply _ hv, smul_smul, mul_comm]
  | H_E i j =>
    rw [adicEval_C]
    refine W.ext_weight fun μ v hv => ?_
    simp [W.weightScalar_apply _ hv, W.weightScalar_apply _ (W.E_mem j μ v hv), R.coroot_root,
      endAlgebra_smul, add_smul]
  | H_F i j =>
    rw [adicEval_C]
    refine W.ext_weight fun μ v hv => ?_
    simp [W.weightScalar_apply _ hv, W.weightScalar_apply _ (W.F_mem j μ v hv), R.coroot_root,
      endAlgebra_smul, sub_smul]
  | E_F i j =>
    rw [map_sub, adicEval_C]
    refine W.ext_weight fun μ v hv => ?_
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, LinearMap.sub_apply,
        adicEval_kRatio W.symbolAction i
          (show W.symbolAction (freeH i) v = (R.coroot i μ : PowerSeries k) • v by
            rw [symbolAction_H, W.weightScalar_apply _ hv]),
        ← hq, ← W.E_F_self i μ v hv]
      simp
    · simp [hij, W.E_F_ne i j hij]
  | serre_E i j hij =>
    rw [adicEval_serre _ hq]
    simpa using W.serre_E i j hij
  | serre_F i j hij =>
    rw [adicEval_serre _ hq]
    simpa using W.serre_F i j hij

omit [Algebra ℚ k] in
/-- The symbols act by operators that commute with what is constant on cosets of the root
lattice. -/
theorem commute_weightScalar_symbolAction (W : WeightRepresentation R q) {f : Y → PowerSeries k}
    (hf : ∀ μ i, f (μ + R.root i) = f μ) (x : Free I k) :
    Commute (W.weightScalar f) (W.symbolAction x) := by
  have h : Set.range (FreeAlgebra.ι k) ⊆
      (intertwiner (W.weightScalar f) W.symbolAction W.symbolAction : Set (Free I k)) := by
    rintro _ ⟨i | i | i, rfl⟩
    · exact W.ext_weight fun μ v hv => by
        change W.weightScalar f (W.symbolAction (freeH i) v) = W.symbolAction (freeH i) _
        simp [W.weightScalar_apply _ hv, smul_smul, mul_comm]
    · change W.weightScalar f * W.symbolAction (freeE i) = W.symbolAction (freeE i) * W.weightScalar
          f
      rw [symbolAction_E]
      exact (W.commute_weightScalar_operators hf i).1.eq
    · change W.weightScalar f * W.symbolAction (freeF i) = W.symbolAction (freeF i) * W.weightScalar
          f
      rw [symbolAction_F]
      exact (W.commute_weightScalar_operators hf i).2.eq
  exact Algebra.adjoin_le h ((FreeAlgebra.adjoin_range_ι k (I ⊕ I ⊕ I)).symm ▸ Algebra.mem_top)

omit [Algebra ℚ k] in
/-- A morphism commutes with the action of the symbols. -/
theorem symbolAction_natural {W W' : WeightRepresentation R q} (f : W ⟶ W') (x : Free I k) :
    f.toLinearMap ∘ₗ W.symbolAction x = W'.symbolAction x ∘ₗ f.toLinearMap := by
  have h : Set.range (FreeAlgebra.ι k) ⊆
      (intertwiner f.toLinearMap W.symbolAction W'.symbolAction : Set (Free I k)) := by
    rintro _ ⟨i | i | i, rfl⟩
    · change f.toLinearMap ∘ₗ W.symbolAction (freeH i) = W'.symbolAction (freeH i) ∘ₗ f.toLinearMap
      rw [symbolAction_H, symbolAction_H]
      exact W.ext_weight fun μ v hv => by
        simp [W.weightScalar_apply _ hv, W'.weightScalar_apply _ (f.map_mem μ v hv)]
    · change f.toLinearMap ∘ₗ W.symbolAction (freeE i) = W'.symbolAction (freeE i) ∘ₗ f.toLinearMap
      rw [symbolAction_E, symbolAction_E]
      exact LinearMap.ext fun v => f.comm_E i v
    · change f.toLinearMap ∘ₗ W.symbolAction (freeF i) = W'.symbolAction (freeF i) ∘ₗ f.toLinearMap
      rw [symbolAction_F, symbolAction_F]
      exact LinearMap.ext fun v => f.comm_F i v
  exact Algebra.adjoin_le h ((FreeAlgebra.adjoin_range_ι k (I ⊕ I ⊕ I)).symm ▸ Algebra.mem_top)

variable [DecidableEq I]

/-- The action of the enveloping algebra on a weight representation at parameter one. -/
def envelopingAction (V : WeightRepresentation R (1 : (PowerSeries k)ˣ)) :
    UniversalEnvelopingAlgebra k (D.lieAlgebra k) →ₐ[k]
      Module.End (PowerSeries k) V.space :=
  UniversalEnvelopingAlgebra.lift k (lieAction V)

omit [Algebra ℚ k] in
/-- The values at the generators. -/
theorem envelopingAction_gen (V : WeightRepresentation R (1 : (PowerSeries k)ˣ)) (i : I) :
    V.envelopingAction (UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i))) =
        V.weightScalar (fun μ => (R.coroot i μ : PowerSeries k)) ∧
      V.envelopingAction (UniversalEnvelopingAlgebra.ι k (serreGen D k (.E i))) = V.E i ∧
      V.envelopingAction (UniversalEnvelopingAlgebra.ι k (serreGen D k (.F i))) = V.F i := by
  simp only [envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply]
  exact lieAction_gen V i

omit [Algebra ℚ k] in
/-- The enveloping algebra acts by operators that commute with what is constant on cosets of the
root lattice. -/
theorem commute_weightScalar_envelopingAction (V : WeightRepresentation R (1 : (PowerSeries k)ˣ))
    {f : Y → PowerSeries k} (hf : ∀ μ i, f (μ + R.root i) = f μ)
    (x : UniversalEnvelopingAlgebra k (D.lieAlgebra k)) :
    Commute (V.weightScalar f) (V.envelopingAction x) := by
  have h : intertwiner (V.weightScalar f) V.envelopingAction V.envelopingAction = ⊤ :=
    enveloping_eq_top _
      (fun i => mem_intertwiner.2 <| by
        rw [(V.envelopingAction_gen i).2.1]
        exact (V.commute_weightScalar_operators hf i).1.eq)
      fun i => mem_intertwiner.2 <| by
        rw [(V.envelopingAction_gen i).2.2]
        exact (V.commute_weightScalar_operators hf i).2.eq
  exact mem_intertwiner.1 (h ▸ Algebra.mem_top : x ∈ _)

omit [Algebra ℚ k] in
/-- A morphism commutes with the action of the enveloping algebra. -/
theorem envelopingAction_natural {V W : WeightRepresentation R (1 : (PowerSeries k)ˣ)}
    (f : V ⟶ W) (x : UniversalEnvelopingAlgebra k (D.lieAlgebra k)) :
    f.toLinearMap ∘ₗ V.envelopingAction x = W.envelopingAction x ∘ₗ f.toLinearMap := by
  have h : intertwiner f.toLinearMap V.envelopingAction W.envelopingAction = ⊤ :=
    enveloping_eq_top _
      (fun i => mem_intertwiner.2 <| by
        rw [(V.envelopingAction_gen i).2.1, (W.envelopingAction_gen i).2.1]
        exact LinearMap.ext fun v => f.comm_E i v)
      fun i => mem_intertwiner.2 <| by
        rw [(V.envelopingAction_gen i).2.2, (W.envelopingAction_gen i).2.2]
        exact LinearMap.ext fun v => f.comm_F i v
  exact mem_intertwiner.1 (h ▸ Algebra.mem_top : x ∈ _)

end WeightRepresentation

namespace FormalQuantumGroup

open _root_.Canon.FormalQuantumGroup.Classical WeightRepresentation

variable {k : Type u} [Field k] [Algebra ℚ k] {I : Type w} [DecidableEq I]

/-- An isomorphism of `U_ℏ` with the series over the enveloping algebra of Serre's Lie algebra
that is continuous, given on constants by `series`, and fixes the `H i`. -/
structure EnvelopingTrivialisation (D : CartanDatum I) (d : I → kˣ) where
  /-- The images of the symbols. -/
  series : Free I k →ₐ[k] PowerSeries (UniversalEnvelopingAlgebra k (D.lieAlgebra k))
  /-- The isomorphism. -/
  equiv : FormalQuantumGroup D.a d ≃ₐ[k]
    PowerSeries (UniversalEnvelopingAlgebra k (D.lieAlgebra k))
  equiv_mk : ∀ u, equiv (FormalQuantumGroup.mk D.a d u) = HAdic.extend series u
  series_H : ∀ i, series (freeH i) =
    PowerSeries.C (UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)))

variable {D : CartanDatum I} {d : I → kˣ}

/-- In finite type there is such an isomorphism for every symmetrisation. -/
theorem nonempty_envelopingTrivialisation (hD : D.IsFiniteType)
    (hd : ∀ i j, (d i : k) * (D.a i j : k) = d j * (D.a j i : k)) :
    Nonempty (EnvelopingTrivialisation D d) :=
  let ⟨s, e, he, _, hH, _, _⟩ := exists_envelopingEquiv hD hd
  ⟨⟨s, e, he, hH⟩⟩

omit [DecidableEq I] in
/-- For scalings `d i = c * D.d i` the parameter `exp (c ℏ / 2)` has the powers `q i`. -/
theorem formalExp_pow_eq_q {c : k} (hd : ∀ i, (d i : k) = c * D.d i) (i : I) :
    QuantumGroup.formalExp (algebraMap ℚ k (1 / 2) * c) ^ D.d i = q d i :=
  (q_eq_pow (hd i)).symm

namespace EnvelopingTrivialisation

variable (τ : EnvelopingTrivialisation D d) {Y : Type v} [AddCommGroup Y] {R : RootDatum D Y}

/-- The class of `ℏ` goes to `ℏ`. -/
theorem symm_X : τ.equiv.symm X = FormalQuantumGroup.mk D.a d X :=
  τ.equiv.symm_apply_eq.2 (by rw [τ.equiv_mk, HAdic.extend_X])

/-- The series of a symbol is the image of its class. -/
theorem symm_series (x : Free I k) : τ.equiv.symm (τ.series x) = FormalQuantumGroup.mk D.a d
    (PowerSeries.C x) :=
  τ.equiv.symm_apply_eq.2 (by rw [τ.equiv_mk, HAdic.extend_apply_C])

section Deform

variable (V : WeightRepresentation R (1 : (PowerSeries k)ˣ))

/-- The action of the symbols on a weight representation at parameter one, through `series`. -/
def symbols : Free I k →ₐ[k] Module.End (PowerSeries k) V.space :=
  (adicEval V.envelopingAction).comp τ.series

/-- The extension of the action of the symbols factors through `series`. -/
theorem adicEval_symbols (u : PowerSeries (Free I k)) :
    adicEval (τ.symbols V) u = adicEval V.envelopingAction (HAdic.extend τ.series u) :=
  (AlgHom.congr_fun (adicEval_eq (τ.symbols V)
    ((adicEval V.envelopingAction).comp (HAdic.extend τ.series))
    (fun x => by rw [AlgHom.comp_apply, HAdic.extend_apply_C]; rfl)
    (by rw [AlgHom.comp_apply, HAdic.extend_X, adicEval_X])) u).symm

/-- The relators act as zero. -/
theorem adicEval_symbols_rel {r : PowerSeries (Free I k)} (h : Rel d D.a r) :
    adicEval (τ.symbols V) r = 0 := by
  rw [adicEval_symbols, ← τ.equiv_mk,
    show FormalQuantumGroup.mk D.a d r = FormalQuantumGroup.mk D.a d 0 from mk_eq_mk_iff.2 (by
      rw [sub_zero]; exact HAdic.subset_closedSpan _ h), map_zero, map_zero, map_zero]

/-- The symbol `H i` acts by the coroot. -/
theorem symbols_H (i : I) :
    τ.symbols V (freeH i) = V.weightScalar fun μ => (R.coroot i μ : PowerSeries k) := by
  rw [symbols, AlgHom.comp_apply, τ.series_H, adicEval_C, (V.envelopingAction_gen i).1]

/-- The bracket of the symbols `H i` and `E j` acting. -/
theorem symbols_H_E (i j : I) :
    τ.symbols V (freeH i) * τ.symbols V (freeE j) -
        τ.symbols V (freeE j) * τ.symbols V (freeH i) =
      (D.a i j : PowerSeries k) • τ.symbols V (freeE j) := by
  have h := τ.adicEval_symbols_rel V (.H_E i j)
  rw [adicEval_C, map_sub, map_sub, map_mul, map_mul, map_smul, endAlgebra_smul, map_intCast,
    sub_eq_zero] at h
  exact h

/-- The bracket of the symbols `H i` and `F j` acting. -/
theorem symbols_H_F (i j : I) :
    τ.symbols V (freeH i) * τ.symbols V (freeF j) -
        τ.symbols V (freeF j) * τ.symbols V (freeH i) =
      -((D.a i j : PowerSeries k) • τ.symbols V (freeF j)) := by
  have h := τ.adicEval_symbols_rel V (.H_F i j)
  rw [adicEval_C, map_add, map_sub, map_mul, map_mul, map_smul, endAlgebra_smul, map_intCast,
    add_eq_zero_iff_eq_neg] at h
  exact h

/-- The symbols act by operators that commute with what is constant on cosets of the root
lattice. -/
theorem commute_weightScalar_symbols {f : Y → PowerSeries k}
    (hf : ∀ μ i, f (μ + R.root i) = f μ) (x : Free I k) :
    Commute (V.weightScalar f) (τ.symbols V x) :=
  adicEval_intertwine V.envelopingAction V.envelopingAction (V.weightScalar f)
    (fun a => (V.commute_weightScalar_envelopingAction hf a).eq) (τ.series x)

variable (hD : D.IsFiniteType) {q' : (PowerSeries k)ˣ}
  (hq : ∀ i, q' ^ D.d i = FormalQuantumGroup.q d i)

/-- The weight representation at `q` with the operators the images of `E i` and `F i`. -/
def deform : WeightRepresentation R q' where
  space := V.space
  weightSpace := V.weightSpace
  weightSpace_indep := V.weightSpace_indep
  iSup_weightSpace := V.iSup_weightSpace
  E i := τ.symbols V (freeE i)
  F i := τ.symbols V (freeF i)
  E_mem i μ v hv := by
    have := algebraRat.charZero k
    have h := V.mem_weightSpace_of_commute_of_lie hD (Finsupp.single i 1)
      (fun f hf => τ.commute_weightScalar_symbols V hf (freeE i))
      (fun j => by
        rw [← τ.symbols_H, τ.symbols_H_E]
        congr 2
        simp [CartanDatum.rootLattice]) hv
    rwa [RootDatum.rootHom_single, one_smul] at h
  F_mem i μ v hv := by
    have := algebraRat.charZero k
    have h := V.mem_weightSpace_of_commute_of_lie hD (-Finsupp.single i 1)
      (fun f hf => τ.commute_weightScalar_symbols V hf (freeF i))
      (fun j => by
        rw [← τ.symbols_H, τ.symbols_H_F, ← neg_smul]
        congr 1
        simp [CartanDatum.rootLattice]) hv
    rwa [map_neg, RootDatum.rootHom_single, one_smul, ← sub_eq_add_neg] at h
  E_F_self i μ v hv := by
    have h := LinearMap.congr_fun (τ.adicEval_symbols_rel V (.E_F i i)) v
    rw [map_sub, adicEval_C, if_pos rfl, LinearMap.sub_apply,
      adicEval_kRatio (τ.symbols V) i
        (show τ.symbols V (freeH i) v = (R.coroot i μ : PowerSeries k) • v by
          rw [τ.symbols_H, V.weightScalar_apply _ hv]),
      ← hq, LinearMap.zero_apply, sub_eq_zero] at h
    simpa using h
  E_F_ne i j hij := by
    have h := τ.adicEval_symbols_rel V (.E_F i j)
    rw [if_neg hij, sub_zero, adicEval_C, map_sub, sub_eq_zero] at h
    simpa using h
  serre_E i j hij := by
    have h := τ.adicEval_symbols_rel V (.serre_E i j hij)
    rwa [adicEval_serre _ hq] at h
  serre_F i j hij := by
    have h := τ.adicEval_symbols_rel V (.serre_F i j hij)
    rwa [adicEval_serre _ hq] at h

/-- The weight spaces are unchanged. -/
@[simp]
theorem deform_weightSpace : (τ.deform V hD hq).weightSpace = V.weightSpace := rfl

/-- The operator `E i` is the action of the image of the symbol. -/
theorem deform_E (i : I) :
    (τ.deform V hD hq).E i = adicEval V.envelopingAction (τ.series (freeE i)) := rfl

/-- The operator `F i` is the action of the image of the symbol. -/
theorem deform_F (i : I) :
    (τ.deform V hD hq).F i = adicEval V.envelopingAction (τ.series (freeF i)) := rfl

/-- On the deformed representation the symbols act through `series`. -/
theorem symbolAction_deform : (τ.deform V hD hq).symbolAction = τ.symbols V := by
  refine FreeAlgebra.hom_ext (funext fun x => ?_)
  rcases x with i | i | i
  · exact ((τ.deform V hD hq).symbolAction_H i).trans (τ.symbols_H V i).symm
  · exact (τ.deform V hD hq).symbolAction_E i
  · exact (τ.deform V hD hq).symbolAction_F i

end Deform

section Restore

variable {q' : (PowerSeries k)ˣ} (hq : ∀ i, q' ^ D.d i = FormalQuantumGroup.q d i)
  (W : WeightRepresentation R q')

/-- The action of `U_ℏ` on a weight representation at `q`. -/
def formalAction : FormalQuantumGroup D.a d →ₐ[k] Module.End (PowerSeries k) W.space :=
  liftEval W.symbolAction fun _ h => W.adicEval_symbolAction_rel hq h

/-- The action of the enveloping algebra on a weight representation at `q`, through the
isomorphism. -/
def restoredAction : UniversalEnvelopingAlgebra k (D.lieAlgebra k) →ₐ[k]
    Module.End (PowerSeries k) W.space :=
  (formalAction hq W).comp (τ.equiv.symm.toAlgHom.comp (constSeries k _))

/-- The extension of `restoredAction` to series is the action of `U_ℏ` through the isomorphism. -/
theorem adicEval_restoredAction (u : PowerSeries (UniversalEnvelopingAlgebra k
    (D.lieAlgebra k))) :
    adicEval (τ.restoredAction hq W) u = formalAction hq W (τ.equiv.symm u) :=
  (AlgHom.congr_fun (adicEval_eq (τ.restoredAction hq W)
    ((formalAction hq W).comp τ.equiv.symm.toAlgHom) (fun _ => rfl) (by
      change formalAction hq W (τ.equiv.symm X) = _
      rw [τ.symm_X, formalAction, liftEval_mk, adicEval_X])) u).symm

/-- The generator `h i` acts by the coroot. -/
theorem restoredAction_H (i : I) :
    τ.restoredAction hq W (UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i))) =
      W.weightScalar fun μ => (R.coroot i μ : PowerSeries k) := by
  change formalAction hq W (τ.equiv.symm (PowerSeries.C _)) = _
  rw [← τ.series_H, τ.symm_series, formalAction, liftEval_mk, adicEval_C, symbolAction_H]

/-- The restored action commutes with what is constant on cosets of the root lattice. -/
theorem commute_weightScalar_restoredAction {f : Y → PowerSeries k}
    (hf : ∀ μ i, f (μ + R.root i) = f μ)
    (x : UniversalEnvelopingAlgebra k (D.lieAlgebra k)) :
    Commute (W.weightScalar f) (τ.restoredAction hq W x) := by
  obtain ⟨u, hu⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon)
    (τ.equiv.symm (PowerSeries.C x))
  change Commute _ (formalAction hq W (τ.equiv.symm (PowerSeries.C x)))
  rw [show τ.equiv.symm (PowerSeries.C x) = FormalQuantumGroup.mk D.a d u from hu.symm,
      formalAction, liftEval_mk]
  exact adicEval_intertwine W.symbolAction W.symbolAction (W.weightScalar f)
    (fun a => (W.commute_weightScalar_symbolAction hf a).eq) u

/-- The restored action of a bracket is the commutator. -/
theorem restoredAction_lie (x y : D.lieAlgebra k) :
    τ.restoredAction hq W (UniversalEnvelopingAlgebra.ι k ⁅x, y⁆) =
      τ.restoredAction hq W (UniversalEnvelopingAlgebra.ι k x) *
          τ.restoredAction hq W (UniversalEnvelopingAlgebra.ι k y) -
        τ.restoredAction hq W (UniversalEnvelopingAlgebra.ι k y) *
          τ.restoredAction hq W (UniversalEnvelopingAlgebra.ι k x) := by
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul]

variable (hD : D.IsFiniteType)

/-- The weight representation at parameter one with the operators the actions of `e i` and
`f i`. -/
def restore : WeightRepresentation R (1 : (PowerSeries k)ˣ) where
  space := W.space
  weightSpace := W.weightSpace
  weightSpace_indep := W.weightSpace_indep
  iSup_weightSpace := W.iSup_weightSpace
  E i := τ.restoredAction hq W (UniversalEnvelopingAlgebra.ι k (serreGen D k (.E i)))
  F i := τ.restoredAction hq W (UniversalEnvelopingAlgebra.ι k (serreGen D k (.F i)))
  E_mem i μ v hv := by
    have := algebraRat.charZero k
    have h := W.mem_weightSpace_of_commute_of_lie hD (Finsupp.single i 1)
      (fun f hf => τ.commute_weightScalar_restoredAction hq W hf
        (UniversalEnvelopingAlgebra.ι k (serreGen D k (.E i))))
      (fun j => by
        rw [← τ.restoredAction_H hq W, ← τ.restoredAction_lie hq W, lie_H_E, map_smul, map_smul,
          endAlgebra_smul, map_intCast]
        congr 2
        simp [CartanDatum.rootLattice]) hv
    rwa [RootDatum.rootHom_single, one_smul] at h
  F_mem i μ v hv := by
    have := algebraRat.charZero k
    have h := W.mem_weightSpace_of_commute_of_lie hD (-Finsupp.single i 1)
      (fun f hf => τ.commute_weightScalar_restoredAction hq W hf
        (UniversalEnvelopingAlgebra.ι k (serreGen D k (.F i))))
      (fun j => by
        rw [← τ.restoredAction_H hq W, ← τ.restoredAction_lie hq W, lie_H_F, map_smul, map_smul,
          endAlgebra_smul, map_neg, map_intCast]
        congr 1
        simp [CartanDatum.rootLattice]) hv
    rwa [map_neg, RootDatum.rootHom_single, one_smul, ← sub_eq_add_neg] at h
  E_F_self i μ v hv := by
    have h := LinearMap.congr_fun
      (τ.restoredAction_lie hq W (serreGen D k (.E i)) (serreGen D k (.F i))) v
    rw [lie_E_F_self, τ.restoredAction_H hq W, W.weightScalar_apply _ hv] at h
    simpa [qInt_unit_one] using h.symm
  E_F_ne i j hij := by
    have h := τ.restoredAction_lie hq W (serreGen D k (.E i)) (serreGen D k (.F j))
    rw [lie_E_F_ne hij, map_zero, map_zero] at h
    exact sub_eq_zero.1 h.symm
  serre_E i j hij := by
    have h := congrArg ((τ.restoredAction hq W).comp (envelopingEquiv D k).toAlgHom)
      (Classical.serre_E (a := D.a) (k := k) hij)
    rw [ExpAdjoint.map_adjoint_pow, map_zero, ExpAdjoint.adjoint_pow_apply] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [qBinom_unit_one, endAlgebra_smul]
  serre_F i j hij := by
    have h := congrArg ((τ.restoredAction hq W).comp (envelopingEquiv D k).toAlgHom)
      (Classical.serre_F (a := D.a) (k := k) hij)
    rw [ExpAdjoint.map_adjoint_pow, map_zero, ExpAdjoint.adjoint_pow_apply] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [qBinom_unit_one, endAlgebra_smul]

/-- The weight spaces are unchanged. -/
@[simp]
theorem restore_weightSpace : (τ.restore hq W hD).weightSpace = W.weightSpace := rfl

/-- The operator `E i` is the restored action of `e i`. -/
theorem restore_E (i : I) : (τ.restore hq W hD).E i =
    τ.restoredAction hq W (UniversalEnvelopingAlgebra.ι k (serreGen D k (.E i))) := rfl

/-- The operator `F i` is the restored action of `f i`. -/
theorem restore_F (i : I) : (τ.restore hq W hD).F i =
    τ.restoredAction hq W (UniversalEnvelopingAlgebra.ι k (serreGen D k (.F i))) := rfl

/-- The enveloping algebra acts on the restored representation by the restored action. -/
theorem envelopingAction_restore :
    (τ.restore hq W hD).envelopingAction = τ.restoredAction hq W := by
  have h : AlgHom.equalizer (τ.restore hq W hD).envelopingAction (τ.restoredAction hq W) = ⊤ :=
    enveloping_eq_top _ (fun i => ((τ.restore hq W hD).envelopingAction_gen i).2.1)
      fun i => ((τ.restore hq W hD).envelopingAction_gen i).2.2
  exact AlgHom.ext fun x => (h ▸ Algebra.mem_top : x ∈ _)

/-- Deforming the restored representation gives back the operators. -/
theorem deform_restore (i : I) :
    (τ.deform (τ.restore hq W hD) hD hq).E i = W.E i ∧
      (τ.deform (τ.restore hq W hD) hD hq).F i = W.F i := by
  simp only [deform_E, deform_F, envelopingAction_restore]
  constructor <;>
    · erw [τ.adicEval_restoredAction hq W, τ.symm_series, liftEval_mk, adicEval_C]
      simp only [symbolAction_E, symbolAction_F]
      rfl

end Restore

variable (hD : D.IsFiniteType) {q' : (PowerSeries k)ˣ}
  (hq : ∀ i, q' ^ D.d i = FormalQuantumGroup.q d i)

/-- Restoring the deformed representation gives back the action of the enveloping algebra. -/
theorem restoredAction_deform (V : WeightRepresentation R (1 : (PowerSeries k)ˣ)) :
    τ.restoredAction hq (τ.deform V hD hq) = V.envelopingAction := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨u, hu⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon)
    (τ.equiv.symm (PowerSeries.C x))
  have hu' : FormalQuantumGroup.mk D.a d u = τ.equiv.symm (PowerSeries.C x) := hu
  change formalAction hq (τ.deform V hD hq) (τ.equiv.symm (PowerSeries.C x)) = _
  rw [← hu', formalAction, liftEval_mk, symbolAction_deform]
  erw [τ.adicEval_symbols V u]
  rw [← τ.equiv_mk, hu', AlgEquiv.apply_symm_apply, adicEval_C]
  rfl

/-- Restoring the deformed representation gives back the operators. -/
theorem restore_deform (V : WeightRepresentation R (1 : (PowerSeries k)ˣ)) (i : I) :
    (τ.restore hq (τ.deform V hD hq) hD).E i = V.E i ∧
      (τ.restore hq (τ.deform V hD hq) hD).F i = V.F i := by
  simp only [restore_E, restore_F, restoredAction_deform]
  exact (V.envelopingAction_gen i).2

/-- Deformation as a functor. -/
@[simps obj]
def deformFunctor : WeightRepresentation R (1 : (PowerSeries k)ˣ) ⥤ WeightRepresentation R q' where
  obj V := τ.deform V hD hq
  map {V V'} f :=
    { toLinearMap := f.toLinearMap
      map_mem := f.map_mem
      comm_E := fun i v => LinearMap.congr_fun (adicEval_intertwine V.envelopingAction
        V'.envelopingAction f.toLinearMap (envelopingAction_natural f) (τ.series (freeE i))) v
      comm_F := fun i v => LinearMap.congr_fun (adicEval_intertwine V.envelopingAction
        V'.envelopingAction f.toLinearMap (envelopingAction_natural f) (τ.series (freeF i))) v }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A morphism at `q` commutes with the restored action. -/
theorem restoredAction_natural {W W' : WeightRepresentation R q'} (f : W ⟶ W')
    (x : UniversalEnvelopingAlgebra k (D.lieAlgebra k)) :
    f.toLinearMap ∘ₗ τ.restoredAction hq W x = τ.restoredAction hq W' x ∘ₗ f.toLinearMap := by
  obtain ⟨u, hu⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon)
    (τ.equiv.symm (PowerSeries.C x))
  change f.toLinearMap ∘ₗ formalAction hq W (τ.equiv.symm (PowerSeries.C x)) =
    formalAction hq W' (τ.equiv.symm (PowerSeries.C x)) ∘ₗ f.toLinearMap
  rw [show τ.equiv.symm (PowerSeries.C x) = FormalQuantumGroup.mk D.a d u from hu.symm,
      formalAction, formalAction,
    liftEval_mk, liftEval_mk]
  exact adicEval_intertwine W.symbolAction W'.symbolAction f.toLinearMap (symbolAction_natural f) u

/-- Restoration as a functor. -/
@[simps obj]
def restoreFunctor : WeightRepresentation R q' ⥤ WeightRepresentation R (1 : (PowerSeries k)ˣ) where
  obj W := τ.restore hq W hD
  map f :=
    { toLinearMap := f.toLinearMap
      map_mem := f.map_mem
      comm_E := fun _ v => LinearMap.congr_fun (τ.restoredAction_natural hq f _) v
      comm_F := fun _ v => LinearMap.congr_fun (τ.restoredAction_natural hq f _) v }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Deformation keeps the linear map. -/
@[simp]
theorem deformFunctor_map {V V' : WeightRepresentation R (1 : (PowerSeries k)ˣ)} (f : V ⟶ V') :
    ((τ.deformFunctor hD hq).map f).toLinearMap = f.toLinearMap := rfl

/-- Restoration keeps the linear map. -/
@[simp]
theorem restoreFunctor_map {W W' : WeightRepresentation R q'} (f : W ⟶ W') :
    ((τ.restoreFunctor hD hq).map f).toLinearMap = f.toLinearMap := rfl

/-- Deformation is an equivalence of categories, with inverse restoration; the isomorphisms are
identities of the underlying modules. -/
def deformEquivalence :
    WeightRepresentation R (1 : (PowerSeries k)ˣ) ≌ WeightRepresentation R q' where
  functor := τ.deformFunctor hD hq
  inverse := τ.restoreFunctor hD hq
  unitIso := NatIso.ofComponents
    (fun V => isoOfLinearEquiv (W := τ.restore hq (τ.deform V hD hq) hD)
      (LinearEquiv.refl _ V.space) (fun _ _ h => h) (fun _ _ h => h)
      (fun i v => (LinearMap.congr_fun (τ.restore_deform hD hq V i).1 v).symm)
      (fun i v => (LinearMap.congr_fun (τ.restore_deform hD hq V i).2 v).symm))
    fun _ => rfl
  counitIso := NatIso.ofComponents
    (fun W => isoOfLinearEquiv (V := τ.deform (τ.restore hq W hD) hD hq)
      (LinearEquiv.refl _ W.space) (fun _ _ h => h) (fun _ _ h => h)
      (fun i v => LinearMap.congr_fun (τ.deform_restore hq W hD i).1 v)
      (fun i v => LinearMap.congr_fun (τ.deform_restore hq W hD i).2 v))
    fun _ => rfl
  functor_unitIso_comp _ := rfl

end EnvelopingTrivialisation

end FormalQuantumGroup

end Canon

end
