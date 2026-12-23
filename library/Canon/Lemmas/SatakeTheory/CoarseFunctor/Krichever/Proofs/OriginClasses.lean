import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.LinearPairs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SheafValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.UnderlyingComplexes

/-!
# Classes of vectors at the trivial torsor over the field

The vectors of a representation are the elements of the homology in degree zero of its value at the
trivial torsor over the field, and linear maps of representations act on these values.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.valueVertex`: the value of a representation.
* `SatakeTheory.CoarseFunctor.valueElement`: the class of a vector.
* `SatakeTheory.CoarseFunctor.exists_linearClass`: linear maps.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.ComoduleTuple DerivedGeometry.PerfectStacks
  DerivedGeometry.TrivialTorsors SatakeTheory.RepValue
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Equal arrows of modules over algebras have the same values. -/
theorem map_eqToHom_of_arrowMk {k : Type u} [CommRing k] {M N M' N' : RingModule k} {f : M ⟶ N}
    {g : M' ⟶ N'} (h : Arrow.mk f = Arrow.mk g) (a : M' = M) (b : N' = N) (x : M'.module) :
    f.map ((eqToHom a).map x) = (eqToHom b).map (g.map x) := by
  subst a b
  rw [Arrow.mk_injective _ _ h]
  rfl

/-- Identifications of modules over algebras are unique. -/
theorem eqToHom_map_eqToHom_map {k : Type u} [CommRing k] {M M' N N' : RingModule k} (a : M = M')
    (b : M' = N) (a' : M = N') (b' : N' = N) (m : M.module) :
    (eqToHom b).map ((eqToHom a).map m) = (eqToHom b').map ((eqToHom a').map m) := by
  subst a b a'
  rfl

/-- Equal arrows of modules over algebras have the same values, up to identifications. -/
theorem map_eq_of_arrowMk {k : Type u} [CommRing k] {M N M' N' : RingModule k} {f : M ⟶ N}
    {g : M' ⟶ N'} (h : Arrow.mk f = Arrow.mk g) {A A' B : RingModule k} {a : A = A'} {a' : A' = M}
    {c : A = M'} {x : A.module} {b : B = N'} {b' : N = B} {y : B.module}
    (hx : g.map ((eqToHom c).map x) = (eqToHom b).map y) :
    (eqToHom b').map (f.map ((eqToHom a').map ((eqToHom a).map x))) = y := by
  subst a a' c b' b
  rw [Arrow.mk_injective _ _ h]
  exact hx

/-- Identifications of modules over algebras are bijective. -/
theorem bijective_eqToHom_map {k : Type u} [CommRing k] {M N : RingModule k} (h : M = N) :
    Function.Bijective (RingModule.Hom.map (eqToHom h)) := by
  subst h
  exact Function.bijective_id

/-- Vertical maps lie over identities. -/
theorem isHomLift_id_of_map {C D : Type*} [Category* C] [Category* D] {p : C ⥤ D} {a b : C}
    {φ : a ⟶ b} {S : D} (hφ : ∃ h, p.map φ = eqToHom h) (hb : p.obj b = S) :
    p.IsHomLift (𝟙 S) φ := by
  obtain ⟨h, hφ⟩ := hφ
  exact IsHomLift.of_fac' p _ φ (h.trans hb) hb (by simp [hφ])

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The homology in degree zero of modules over an algebra. -/
abbrev moduleHomology (A : (DGAlgebra k) _⦋0⦌) :
    ((truncation 2).obj (underlying (modProj A) : SSet.{u + 1})).HomotopyCategory ⥤ RingModule k :=
  mapHomotopyCategory ((truncation 2).map (toSingleModules A)) ⋙ singleHomologyIn k 0

/-- The value of a representation at the trivial torsor over the field. -/
def valueVertex (V : FDComod.{u, u} k H) :
    (underlying (groundModules k).proj : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(constantForms (resolvedGround k)).app _
    (nerveEquiv.symm ((originOperators k H).obj (single (degreeZero V)))),
      (mem_fibre_iff (groundModules k) _).2 (Functor.congr_obj complexModules_comp_homotopyIndex
        ((originOperators k H).obj (single (degreeZero V))))⟩

/-- The module of the value. -/
theorem ofVertex_valueVertex (V : FDComod.{u, u} k H) :
    SemifreePair.ofVertex ((toSingleModules (algebraVertex (resolvedGround k))).app _
      (valueVertex V)) = valuePair V (origin k H) := by
  refine Eq.trans (congrArg SemifreePair.ofVertex (Subtype.ext ?_))
    (SemifreePair.ofVertex_toSingle (valuePair V (origin k H)))
  have h := SemifreeOperators.constantForms_ι (resolvedGround k)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _).trans ?_
  exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- The class of a vector in the homology of the value. -/
def valueElement (V : FDComod.{u, u} k H) :
    V.carrier →+ ((moduleHomology (algebraVertex (resolvedGround k))).obj
      (HomotopyCategory.mk (valueVertex V))).module :=
  (eqToHom (congrArg (SemifreePair.ringHomologyIn 0) (ofVertex_valueVertex V).symm)).map.comp
    (vectorClass V (origin k H))

/-- The vectors are the elements of the homology of the value. -/
theorem bijective_valueElement (V : FDComod.{u, u} k H) : Function.Bijective (valueElement V) := by
  have h₀ : Function.Bijective ((degreeZero V).toExtension (origin k H).base) := by
    have h : Finsupp.mapRange.linearMap (α := Σ n, (degreeZero V).IndexIn n)
        (Algebra.linearMap k (origin k H).base) = LinearMap.id :=
      LinearMap.ext fun x => Finsupp.ext fun i => rfl
    rw [ComoduleComplex.toExtension, h]
    exact (degreeZero V).toModel.bijective
  exact (bijective_eqToHom_map _).comp ((AddEquiv.ofBijective (valueClass V (origin k H))
    (bijective_valueClass V (origin k H))).symm.bijective.comp h₀)

/-- **Linear maps of representations** act on the values and on the classes of vectors. -/
theorem exists_linearClass {V W : FDComod.{u, u} k H}
    (m : (single (degreeZero V)).toModuleTuple ⟶ (single (degreeZero W)).toModuleTuple)
    (hm : m.indexHom = 𝟙 _) {μ : V.carrier → W.carrier}
    (hμ : ∀ v, (m.maps (0 : Fin 1)).toFun (zeroElems (V := fun _ : Fin 1 => V) fun _ => v) = μ v) :
    ∃ l : (HomotopyCategory.mk (valueVertex V) : ((truncation 2).obj
        (underlying (groundModules k).proj : SSet.{u + 1})).HomotopyCategory) ⟶
          HomotopyCategory.mk (valueVertex W),
      ((underlyingToColours (groundModules k)).map l).1 = (complexModules k).map (linearValue m) ∧
        ∀ v, ((moduleHomology (algebraVertex (resolvedGround k))).map l).map (valueElement V v) =
          valueElement W (μ v) := by
  let e : SSet.Edge (valueVertex V).1 (valueVertex W).1 :=
    (nerve.edgeMk (linearValue m)).map (constantForms (resolvedGround k))
  have hc := complexModules_comp_homotopyIndex (k := k)
  have h₁ : (SemifreeOperators.toFinPtd (resolvedGround k).1).map (linearValue m) =
      𝟙 ((SemifreeOperators.toFinPtd (resolvedGround k).1).obj
        ((originOperators k H).obj (single (degreeZero V)))) := hm
  have : (indexFunctor (projNerve (groundModules k))).IsHomLift
      (𝟙 (nerveEquiv (NFin.pt.{u + 1} 1))) (HomotopyCategory.homMk e.toTruncated) := by
    refine isHomLift_id_of_map ⟨(Functor.congr_obj hc _).trans (Functor.congr_obj hc
      ((originOperators k H).obj (single (degreeZero V)))).symm,
        (Functor.congr_hom hc (linearValue m)).trans ?_⟩ (Functor.congr_obj hc _)
    rw [h₁]
    exact (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)
  obtain ⟨e', he'⟩ := InfinityCat.exists_fibre_edge (projNerve (groundModules k)) (NFin.pt 1) e
  refine ⟨HomotopyCategory.homMk e'.toTruncated, ?_, fun v => ?_⟩
  · exact congrArg (fun e => HomotopyCategory.homMk (SSet.Edge.toTruncated e)) he'
  · obtain ⟨t, ht, ht'⟩ := exists_linearPair m hm hμ
    let E := e'.map (toSingleModules (algebraVertex (resolvedGround k)))
    have h₀ : (moduleHomology (algebraVertex (resolvedGround k))).map
        (HomotopyCategory.homMk e'.toTruncated) =
          SemifreePair.ringHomologyMapIn 0 (SemifreePair.edgeMap E) :=
      HomotopyCategory.lift_map_homMk (V := (truncation 2).obj (singleModules k : SSet.{u + 1}))
        (fun v => (SemifreePair.ofVertex v).ringHomologyIn 0)
        (fun e => SemifreePair.ringHomologyMapIn 0 (SemifreePair.edgeMap (SSet.Edge.ofTruncated e)))
        (fun v => SemifreePair.ringHomologyMap_edgeMap_id v)
        (fun h => ringHomologyMap_edgeMap_comp (SSet.Edge.CompStruct.ofTruncated h)) E.toTruncated
    have h₂ := SemifreePair.arrowMk_ringHomologyMap (n := 0) (SemifreePair.arrowMk_edgeMap E t
      (ht.trans (congrArg (fun e => ((DerivedGeometry.Mod (algebraVertex (resolvedGround k))).ι.app
        (op ⦋1⦌)) (SSet.Edge.edge e)) he').symm))
    rw [h₀]
    exact (map_eqToHom_of_arrowMk h₂ _ _ _).trans (congrArg _ (ht' v))

end SatakeTheory.CoarseFunctor

end
