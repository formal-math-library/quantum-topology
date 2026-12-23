import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroHomologyMap
import Canon.Lemmas.LanglandsTheory.UnitAssociative.EdgeScalars
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.UnaryBaseChange

/-!
# Edges of the family of modules are semilinear on classes

At a position with one input an edge of the family of modules over a map of algebras is semilinear
on homology over the map on homology in degree zero.  If the edge is coCartesian and the map flat it
is the base change.

## Main results

* `SatakeTheory.exists_semilinear_unaryClass`: edges are semilinear;
* `SatakeTheory.isSemilinearBaseChange_unaryClass`: coCartesian edges are base changes.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial DerivedGeometry DerivedGeometry.Koszul InfinityCat
  LanglandsTheory CommDGAlgCat

namespace SatakeTheory

/-- A semilinear map after a semilinear one factors through a bijective one. -/
theorem exists_semilinear_eq {R S R' S' M N M' N' : Type*} [CommRing R] [CommRing S] [CommRing R']
    [CommRing S'] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [AddCommGroup M']
    [Module R' M'] [AddCommGroup N'] [Module S' N'] {ρ : R →+* R'} {σ : S →+* S'} {φ : R →+* S}
    {φ' : R' → S'} (p : M →ₛₗ[ρ] M') {q : N →ₛₗ[σ] N'} (hq : Function.Bijective q) (u : M' →+ N')
    (hu : ∀ r x, u (r • x) = φ' r • u x) (h : ∀ r, φ' (ρ r) = σ (φ r)) :
    ∃ g : M →ₛₗ[φ] N, ∀ m, u (p m) = q (g m) := by
  let e := AddEquiv.ofBijective q.toAddMonoidHom hq
  refine ⟨{ e.symm.toAddMonoidHom.comp (u.comp p.toAddMonoidHom) with
    map_smul' := fun r m => e.symm_apply_eq.2 ?_ }, fun m => (e.apply_symm_apply _).symm⟩
  refine Eq.trans ?_ (q.map_smulₛₗ _ _).symm
  refine Eq.trans ?_ (congrArg (σ (φ r) • ·) (e.apply_symm_apply (u (p m))).symm)
  exact (congrArg u (p.map_smulₛₗ r m)).trans ((hu _ _).trans (congrArg (· • _) (h r)))

variable {k : Type u} [CommRing k]

/-- Transport along equalities keeps the map of algebras. -/
theorem algHom_conj_heq {A B A' B' : ModuleTuple.{u} k} (p : A = A') (q : B' = B) (M : A' ⟶ B') :
    (eqToHom p ≫ M ≫ eqToHom q).algHom ≍ M.algHom := by
  subst p q
  simp

/-- The edge of an identity is degenerate. -/
theorem algebraEdge_one (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (algebraEdge (𝟙 R.1)).edge = (DGAlgebra k).σ 0 (algebraVertex R) :=
  (moduleFamilyToAlgebra_baseChangeEdge (R := R) (S := R) (𝟙 R.1) 0 finZeroElim).symm.trans
    ((congrArg ((moduleFamilyToAlgebra k).app _)
      (SemifreeTuples.edge_toBaseChange (R := R) (S := R) (𝟙 R.1) finZeroElim).symm).trans
        (moduleFamilyToAlgebra_edge_of_algHom (SemifreeTuples.toBaseChange (𝟙 R.1) _) rfl))

variable {X Y : SemifreeTuple k} {φ : SSet.Edge (tupleVertex X) (tupleVertex Y)}
  {ψ : X.alg.1 ⟶ Y.alg.1} (hψ : (moduleFamilyToAlgebra k).app _ φ.edge = (algebraEdge ψ).edge)

include hψ

/-- The map of algebras of an edge over a map of algebras. -/
theorem algHom_levelEdgeMap : (levelEdgeMap φ).algHom = formsMap ψ (op ⦋0⦌) := by
  let Q (S : (DGAlgebra k) _⦋1⦌) := (CoherentNerve.underlying
    (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      (semifreeAlgebras k).Obj from S)).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  have hQ : Q (algebraEdge ψ).edge = algebraMapHom ψ :=
    CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _
  refine eq_of_heq ((algHom_conj_heq _ _ _).trans
    ((congr_arg_heq (fun S => (Q S).1.app (op ⦋0⦌)) hψ).trans (heq_of_eq ?_)))
  exact congrArg (fun g : (show (semifreeAlgebras k).Obj from X.alg) ⟶
    (show (semifreeAlgebras k).Obj from Y.alg) => g.1.app (op ⦋0⦌)) hQ

/-- **An edge over a map of algebras is semilinear on classes** at a position with one input. -/
theorem exists_semilinear_unaryClass {i : Fin X.index.card} {j : Fin Y.index.card}
    (hi : fibre (levelEdgeMap φ).indexHom j = {i}) (n : ℤ) :
    ∃ g : (X.obj i).toDGModule.homology n →ₛₗ[(zeroHomologyMap ψ).toRingHom]
        (Y.obj j).toDGModule.homology n,
      ∀ c, unaryClass (levelEdgeMap φ) j hi n (levelZeroClass X i n c) =
        levelZeroClass Y j n (g c) := by
  refine exists_semilinear_eq (levelZeroClass X i n)
    (SemifreePair.homologyMapAlong_toLevel_bijective (Y.obj j) n)
    (unaryClass (levelEdgeMap φ) j hi n) (unaryClass_smul (levelEdgeMap φ) hi) fun r => ?_
  rw [algHom_levelEdgeMap hψ]
  exact DFunLike.congr_fun ((zeroHomologyMap_comp _ _).symm.trans
    ((congrArg zeroHomologyMap (constIncl_formsMap ψ (op ⦋0⦌))).trans (zeroHomologyMap_comp _ _))) r

variable [Algebra ℚ k]

/-- **A coCartesian edge over a flat map of algebras is a base change on classes** at a position
with one input. -/
theorem isSemilinearBaseChange_unaryClass (hφ : IsCoCartesianEdge (moduleFamilyProj k) φ.edge)
    (hf : IsFlatMap ψ) {i : Fin X.index.card} {j : Fin Y.index.card}
    (hi : fibre (levelEdgeMap φ).indexHom j = {i}) {n : ℤ}
    {g : (X.obj i).toDGModule.homology n →ₛₗ[(zeroHomologyMap ψ).toRingHom]
      (Y.obj j).toDGModule.homology n}
    (hg : ∀ c, unaryClass (levelEdgeMap φ) j hi n (levelZeroClass X i n c) =
      levelZeroClass Y j n (g c)) : g.IsSemilinearBaseChange := by
  obtain ⟨Q, hQ, hQA, h⟩ := exists_unaryClass_baseChange φ hφ (S := Y.alg) ψ hψ hi
  obtain ⟨q, hq⟩ := exists_semilinear_unaryClass (hQA.trans (algebraEdge_one Y.alg).symm) hQ n
  have hY := SemifreePair.homologyMapAlong_toLevel_bijective (Y.obj j) n
  refine (SemifreeModule.isSemilinearBaseChange_baseChangeHomology hf (X.obj i) n).of_equiv g
    (RingHom.id _) (RingHom.id _) (AddMonoidHom.id _) q.toAddMonoidHom Function.surjective_id
    Function.surjective_id ((Function.Bijective.of_comp_iff' hY q).1 ?_) (fun _ => rfl)
    (fun _ _ => rfl) (fun s x => ?_) fun m => ?_
  · rw [show levelZeroClass Y j n ∘ q = _ from funext fun c => (hq c).symm]
    exact (h n).1.comp (SemifreePair.homologyMapAlong_toLevel_bijective _ n)
  · exact (q.map_smulₛₗ s x).trans (congrArg (· • q x) (DFunLike.congr_fun zeroHomologyMap_id s))
  · exact hY.1 ((hq _).symm.trans (((h n).2 m).symm.trans (hg m)))

end SatakeTheory

end
