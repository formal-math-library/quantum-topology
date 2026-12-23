import Canon.Lemmas.Supergeometry.Classify
import Canon.Lemmas.Supergeometry.OddTangentEval

/-!
# `ΠTX` is the mapping supermanifold of the odd line

Every map `S × ℝ^{0|1} → X` is the base change of `ΠTX × ℝ^{0|1} → X` along exactly one morphism
`S → ΠTX`, so that `ΠTX` is a universal family.

## Main definitions

* `Supermanifold.OddTangent.classifyMap`: the classifying morphism of a map.

## Main results

* `Supermanifold.OddTangent.existsUnique_classify`: the universal property.
-/

open TopologicalSpace Set Filter Manifold.SuperPoint
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Supermanifold.Hom

/-- Morphisms with equal maps of spaces and equal pullbacks are equal. -/
theorem ext_pullback {M N : Supermanifold.{u}} {f g : Supermanifold.Hom M N}
    (hc : f.toContinuousMap = g.toContinuousMap) (hp : HEq f.pullback g.pullback) : f = g := by
  obtain ⟨c, p, hr⟩ := f
  obtain ⟨c', p', hr'⟩ := g
  cases hc
  cases hp
  rfl

end Supermanifold.Hom

namespace Supermanifold.OddPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ X] {S : Supermanifold.{u}}

/-- Maps with equal maps of spaces and equal pullbacks are equal. -/
theorem ext_pullback {P Q : OddPath I X S} (hc : P.toContinuousMap = Q.toContinuousMap)
    (hp : HEq P.pullback Q.pullback) : P = Q := by
  obtain ⟨c, p, hP, hr⟩ := P
  obtain ⟨c', p', hQ, hr'⟩ := Q
  cases hc
  cases hp
  rfl

end Supermanifold.OddPath

namespace Supermanifold.OddTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X]

/-- `Supermanifold.OddTangent.unflatten` as a homomorphism of algebras. -/
def unflattenHom (V : Opens X) : flatSections I V →ₐ[ℝ] oddTangentSections I V where
  toFun := unflatten
  map_one' := Subtype.ext (funext fun _ => map_one (modelExterior E).symm)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul (modelExterior E).symm _ _)
  map_zero' := Subtype.ext (funext fun _ => map_zero (modelExterior E).symm)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add (modelExterior E).symm _ _)
  commutes' _ := Subtype.ext (funext fun _ => (modelExterior E).symm.commutes _)

/-- `Supermanifold.OddTangent.flatten` as a homomorphism of algebras. -/
def flattenHom (V : Opens X) : oddTangentSections I V →ₐ[ℝ] flatSections I V where
  toFun := flatten
  map_one' := Subtype.ext (funext fun _ => map_one (modelExterior E))
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul (modelExterior E) _ _)
  map_zero' := Subtype.ext (funext fun _ => map_zero (modelExterior E))
  map_add' _ _ := Subtype.ext (funext fun _ => map_add (modelExterior E) _ _)
  commutes' _ := Subtype.ext (funext fun _ => (modelExterior E).commutes _)

variable [IsManifold I ∞ X] [I.Boundaryless] [T2Space X] [SecondCountableTopology X]
  {S : Supermanifold.{u}}

/-- The classifying morphism of a map `S × ℝ^{0|1} → X`. -/
def classifyMap (P : OddPath I X S) : Supermanifold.Hom S (base I X) where
  toContinuousMap := (P.toContinuousMap : C(S.space, X))
  pullback := fun (V : Opens X) =>
    { toAlgHom := (P.classify V).comp (unflattenHom (I := I) (X := X) V)
      map_parity := fun a => by
        refine (congrArg (P.classify V) ?_).trans (P.classify_parity (unflattenHom V a))
        exact Subtype.ext (funext fun _ => modelExterior_symm_involute _) }
  pullback_restrict := fun {V V' : Opens X} h a =>
    P.classify_restrict h (unflattenHom (I := I) (X := X) V' a)

/-- The universal family pulls back along the classifying morphism to the map. -/
theorem eval_comp_classifyMap (P : OddPath I X S) : (eval I X).comp (classifyMap P) = P := by
  refine OddPath.ext_pullback rfl (heq_of_eq (funext fun V => AlgHom.ext fun g => ?_))
  refine SuperCommAlgebra.ThetaPair.ext ?_ ?_
  · refine P.classify_eq_const g (unflatten (constSection g)) fun y => ?_
    obtain ⟨G, hG⟩ := exists_contMDiffMap_eventuallyEq_of_opens g y
    refine ⟨G, hG.mono fun z hz => ⟨hz, ?_⟩⟩
    rw [show unflatten (constSection g) = ⟨_, scalarFamily_mem_sections g⟩ from
      unflatten_flatten _]
    exact congrArg (algebraMap ℝ _) hz
  · refine P.classify_eq_coeff g (unflatten (coeffSection g)) fun y => ?_
    obtain ⟨G, hG⟩ := exists_contMDiffMap_eventuallyEq_of_opens g y
    refine ⟨G, hG.eventually_nhds.mono fun z hz => ⟨hz.self_of_nhds, ?_⟩⟩
    rw [show unflatten (coeffSection g) = ⟨_, covectorFamily_mem_sections g⟩ from
      unflatten_flatten _]
    exact congrArg (ExteriorAlgebra.ι ℝ) ((covector_congr hz).trans
      (covector_comp_val V (G.contMDiff.mdifferentiableAt (by simp))))

/-- A morphism to `ΠTX` is the classifying morphism of the map it induces. -/
theorem eq_classifyMap (f : Supermanifold.Hom S (base I X)) :
    f = classifyMap ((eval I X).comp f) := by
  obtain ⟨c, p, hr, hc⟩ := f
  refine Supermanifold.Hom.ext_pullback rfl (heq_of_eq (funext fun (V : Opens X) => ?_))
  refine SuperCommAlgebra.Hom.ext (funext fun (a : flatSections I V) => ?_)
  let P := (eval I X).comp (⟨c, p, hr, hc⟩ : Supermanifold.Hom S (base I X))
  let T : ∀ W : Opens X, oddTangentSections I W →ₐ[ℝ]
      S.functions (Opens.comap P.toContinuousMap W) := fun W =>
    (p W).toAlgHom.comp (flattenHom (I := I) (X := X) W)
  have key := P.eq_classify T (fun {U W} h s => hr h (flatten s))
    (fun W F => ?_) (fun W F => ?_) V (unflatten (I := I) (X := X) (V := V) a)
  · refine Eq.trans ?_ key
    exact (congrArg (p V).toAlgHom (flatten_unflatten (I := I) (X := X) (V := V) a)).symm
  · have e : (flattenHom W) ⟨_, comp_val_mem_oddTangentSections W (scalarFamily_mem (I := I) F)⟩ =
        flatRestrict (I := I) (le_top : W ≤ ⊤) (constSection (OddPath.toTop F)) :=
      Subtype.ext (funext fun _ => rfl)
    refine (congrArg (p W).toAlgHom e).trans ((hr le_top _).trans ?_)
    exact (S.restrict_restrict _ _ _).symm
  · have e : (flattenHom W) ⟨_, comp_val_mem_oddTangentSections W (covectorFamily_mem (I := I) F)⟩ =
        flatRestrict (I := I) (le_top : W ≤ ⊤) (coeffSection (OddPath.toTop F)) :=
      Subtype.ext (funext fun z => congrArg (fun φ => modelExterior E (ExteriorAlgebra.ι ℝ φ))
        (covector_comp_val ⊤ (y := ⟨z.1, trivial⟩) (F.contMDiff.mdifferentiableAt (by simp))).symm)
    refine (congrArg (p W).toAlgHom e).trans ((hr le_top _).trans ?_)
    exact (S.restrict_restrict _ _ _).symm

/-- **`ΠTX` is the mapping supermanifold**: every map `S × ℝ^{0|1} → X` is the base change of the
universal family along exactly one morphism. -/
theorem existsUnique_classify (P : OddPath I X S) :
    ∃! f : Supermanifold.Hom S (base I X), (eval I X).comp f = P :=
  ⟨classifyMap P, eval_comp_classifyMap P, fun f hf => hf ▸ eq_classifyMap f⟩

end Supermanifold.OddTangent
