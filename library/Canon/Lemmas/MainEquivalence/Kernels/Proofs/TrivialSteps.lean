import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.ChangedRoots
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.ModifiedChains
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.NaturalOver
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.StepTransport

/-!
# Chains all whose bundles are equal

A chain by which no colour acts is one bundle with a root.  It gives a chain over every map of
tuples with the same labels, all whose bundles are this one.  These chains are natural in the bundle
and in the map of tuples.

## Main definitions and results

* `SatakeTheory.MainEquivalence.unchangedChains`: the chains.
* `SatakeTheory.MainEquivalence.natOver_unchangedChains`: they are natural.
* `SatakeTheory.MainEquivalence.natOver_modifiedFunctor`: over the Hecke map they are the trivial
  modifications.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry SatakeTheory.ModuleFibre
  LanglandsStatement.HeckeActionOperad

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {L : StackLine (bunStack X (hopfGroup k H))} {Y₀ Y Z : HeckeActionOperad.{u + 1}}
  {P₀ : FactorisationOperad.{u + 1}} {v₀ : MarkedFin.{u + 1} Unit} {f₀ : Y₀ ⟶ ⟨P₀, v₀, Z.size⟩}

/-- A map to a tuple with the labels of an operation, read at an equal operation. -/
abbrev readHom {ρ : ModuleOperation.{u + 1}} (e : ρ = mapOperation f₀) (f : Y ⟶ Z) :
    Y ⟶ ⟨Z.points, Z.scalars, ρ.tgt.size⟩ :=
  f ≫ eqToHom (congrArg (fun σ : ModuleOperation.{u + 1} =>
    (⟨Z.points, Z.scalars, σ.tgt.size⟩ : HeckeActionOperad.{u + 1})) e.symm)

/-- Its operation is that of the map. -/
theorem mapOperation_readHom {ρ : ModuleOperation.{u + 1}} (e : ρ = mapOperation f₀) (f : Y ⟶ Z) :
    (⟨Y, ⟨Z.points, Z.scalars, ρ.tgt.size⟩, readHom e f⟩ : ModuleOperation.{u + 1}) =
      mapOperation f := by
  subst e
  exact congrArg (ModuleOperation.mk _ _) (Category.comp_id f)

variable (h₀ : IsIdle (mapOperation f₀)) (f : Y ⟶ Z)

/-- The chain over `f` all whose bundles are that of a chain by which no colour acts. -/
abbrev unchangedChain (a : (rootedCurveFibre L (mapOperation f₀)).obj) :
    RootedGlobalChain.{u, u + 1} L :=
  changedChain a.1 (NodeReading.idle ((congrArg IsIdle a.2).mpr h₀) (readHom a.2 f))

/-- It is a chain over `f`. -/
theorem operation_unchangedChain (a : (rootedCurveFibre L (mapOperation f₀)).obj) :
    (unchangedChain h₀ f a).chain.operation = mapOperation f :=
  mapOperation_readHom a.2 f

/-- The identifications of the operations keep the labels along a map of chains. -/
theorem labelMap_unchangedChain {a b : (rootedCurveFibre L (mapOperation f₀)).obj} (φ : a ⟶ b)
    (e : (unchangedChain h₀ f a).chain.operation = (unchangedChain h₀ f b).chain.operation)
    (j : Fin b.1.chain.operation.tgt.size) :
    ModuleOperation.labelMap (eqToHom e) j =
      ModuleOperation.labelMap (GlobalChain.Hom.operation φ.1.chain) j := by
  have h := hom_operation ((forgetCurveRoots L _).map φ)
  refine Fin.ext ((labelMap_eqToHom e j).trans ?_)
  exact (labelMap_eqToHom (a.2.trans b.2.symm) j).symm.trans
    (congrArg (fun g => (ModuleOperation.labelMap g j : ℕ)) h.symm)

variable (L) in
/-- **The chains all whose bundles are equal**, over a map of tuples. -/
def unchangedChains : (rootedCurveFibre L (mapOperation f₀)).toBasedCategory ⥤ᵇ
    (rootedCurveFibre L (mapOperation f)).toBasedCategory where
  obj a := ⟨unchangedChain h₀ f a, operation_unchangedChain h₀ f a⟩
  map {a b} φ := ⟨changedMap φ.1 (eqToHom ((operation_unchangedChain h₀ f a).trans
      (operation_unchangedChain h₀ f b).symm)) (labelMap_unchangedChain h₀ f φ _)
      (NodeReading.idle_lift _ _ _ _ (labelMap_unchangedChain h₀ f φ _)),
    IsHomLift.of_fac' _ _ _ (operation_unchangedChain h₀ f a) (operation_unchangedChain h₀ f b)
      ((eqToHom_trans (operation_unchangedChain h₀ f a)
        (operation_unchangedChain h₀ f b).symm).symm.trans
          (eqToHom (operation_unchangedChain h₀ f a) ≫= (Category.id_comp _).symm))⟩
  map_id _ := Subtype.ext (changedMap_id _ (eqToHom_refl _ _) _ _)
  map_comp φ ψ := Subtype.ext (changedMap_comp φ.1 ψ.1 _ _ _ (eqToHom_trans _ _).symm _ _ _ _ _ _)
  w := rfl

/-- Labels along a morphism between equal operations. -/
theorem labelMap_conj {ρ ρ' σ σ' : ModuleOperation.{u + 1}} (e : ρ' = ρ) (e' : σ = σ') (o : ρ ⟶ σ)
    {j : Fin σ'.tgt.size} {i : Fin σ.tgt.size} (h : (j : ℕ) = i) :
    (ModuleOperation.labelMap (eqToHom e ≫ o ≫ eqToHom e') j : ℕ) =
      ModuleOperation.labelMap o i := by
  subst e e'
  obtain rfl := Fin.ext h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- A morphism between equal pairs of objects commutes with the identifications. -/
theorem eqToHom_comp_square {C : Type*} [Category* C] {a a₁ a₂ b b₁ b₂ : C} (m : a₂ ⟶ b)
    (e : a = a₁) (e₁ : a₁ = a₂) (e₂ : b = b₂) (e₃ : a = a₂) (e₄ : b = b₁) (e₅ : b₁ = b₂) :
    eqToHom e ≫ eqToHom e₁ ≫ m ≫ eqToHom e₂ = (eqToHom e₃ ≫ m ≫ eqToHom e₄) ≫ eqToHom e₅ := by
  subst e e₁ e₄ e₅
  simp

/-- Squares of chains by which no colour acts are squares of chains all whose bundles are equal. -/
theorem changedMap_square {A B B' C : RootedGlobalChain.{u, u + 1} L}
    {sA sB sB' sC : HeckeActionOperad.{u + 1}} {tA tB tB' tC : FactorisationOperad.{u + 1}}
    {vA vB vB' vC : MarkedFin.{u + 1} Unit} {mA : sA ⟶ ⟨tA, vA, A.chain.operation.tgt.size⟩}
    {mB : sB ⟶ ⟨tB, vB, B.chain.operation.tgt.size⟩}
    {mB' : sB' ⟶ ⟨tB', vB', B'.chain.operation.tgt.size⟩}
    {mC : sC ⟶ ⟨tC, vC, C.chain.operation.tgt.size⟩} {hA hB hB' hC} {g : A ⟶ B} {g' : A ⟶ B'}
    {l : B ⟶ C} {l' : B' ⟶ C} (e : g ≫ l = g' ≫ l')
    {f : (changedChain A (NodeReading.idle hA mA)).chain.operation ⟶
      (changedChain B (NodeReading.idle hB mB)).chain.operation}
    {f' : (changedChain A (NodeReading.idle hA mA)).chain.operation ⟶
      (changedChain B' (NodeReading.idle hB' mB')).chain.operation}
    {o : (changedChain B (NodeReading.idle hB mB)).chain.operation ⟶
      (changedChain C (NodeReading.idle hC mC)).chain.operation}
    {o' : (changedChain B' (NodeReading.idle hB' mB')).chain.operation ⟶
      (changedChain C (NodeReading.idle hC mC)).chain.operation} (e' : f ≫ o = f' ≫ o') {hf nf ho no
      hf' nf' ho' no'} :
    changedMap (rA := .idle hA mA) (rB := .idle hB mB) g f hf nf ≫
        changedMap (rA := .idle hB mB) (rB := .idle hC mC) l o ho no =
      changedMap (rA := .idle hA mA) (rB := .idle hB' mB') g' f' hf' nf' ≫
        changedMap (rA := .idle hB' mB') (rB := .idle hC mC) l' o' ho' no' := by
  have key {r : A ⟶ C} {q : (changedChain A (NodeReading.idle hA mA)).chain.operation ⟶
      (changedChain C (NodeReading.idle hC mC)).chain.operation} (hr : g ≫ l = r) (hq : f ≫ o = q)
      (h n h' n') : changedMap (rA := .idle hA mA) (rB := .idle hC mC) (g ≫ l) (f ≫ o) h n =
        changedMap r q h' n' := by
    subst hr hq
    rfl
  have h₁ (j) := (congrArg (ModuleOperation.labelMap f) (ho j)).trans (hf _)
  have h₂ (j) := (congrArg (ModuleOperation.labelMap f') (ho' j)).trans (hf' _)
  exact (changedMap_comp g l f o _ rfl hf ho h₁ nf no (NodeReading.idle_lift _ _ _ _ h₁)).symm.trans
    ((key e e' _ _ h₂ (NodeReading.idle_lift _ _ _ _ h₂)).trans
      (changedMap_comp g' l' f' o' _ rfl hf' ho' _ nf' no' _))

variable {Y₀' Y' Z' : HeckeActionOperad.{u + 1}} {P₀' : FactorisationOperad.{u + 1}}
  {v₀' : MarkedFin.{u + 1} Unit} {f₀' : Y₀' ⟶ ⟨P₀', v₀', Z'.size⟩} (h₀' : IsIdle (mapOperation f₀'))
  {f} {f' : Y' ⟶ Z'} (g : mapOperation f₀ ⟶ mapOperation f₀') (o : mapOperation f ⟶ mapOperation f')

/-- **The chains are natural** in the bundle and in the map of tuples. -/
theorem natOver_unchangedChains
    (h : ∀ j, ModuleOperation.labelMap o j = ModuleOperation.labelMap g j) :
    NatOver (hfac := rootedCurveBase_existsUnique_factor L) o (unchangedChains L h₀ f)
      ((rootedCurveTransport L g).comp (unchangedChains L h₀' f')) := by
  let t (a : (rootedCurveFibre L (mapOperation f₀)).obj) := CoarseFunctor.toTransport L g a
  have ht (a) := map_transportHom (rootedCurveBase L) (rootedCurveBase_exists_lift L) g a
  let o' (a : (rootedCurveFibre L (mapOperation f₀)).obj) :=
    eqToHom (operation_unchangedChain h₀ f a) ≫ o ≫
      eqToHom (operation_unchangedChain h₀' f' ((rootedCurveTransport L g).obj a)).symm
  have hl (a : (rootedCurveFibre L (mapOperation f₀)).obj)
      (j : Fin ((rootedCurveTransport L g).obj a).1.chain.operation.tgt.size) :
      ModuleOperation.labelMap (o' a) j = ModuleOperation.labelMap (t a).chain.operation j := by
    let i : Fin Z'.size := Fin.cast (congrArg (fun ρ : ModuleOperation.{u + 1} => ρ.tgt.size)
      ((rootedCurveTransport L g).obj a).2) j
    refine Fin.ext ((labelMap_conj (operation_unchangedChain h₀ f a)
      (operation_unchangedChain h₀' f' _).symm o (i := i) rfl).trans ?_)
    refine (congrArg Fin.val (h i)).trans ((labelMap_conj a.2
      ((rootedCurveTransport L g).obj a).2.symm g (i := i) rfl).symm.trans ?_)
    exact congrArg (fun f => (ModuleOperation.labelMap f j : ℕ)) (congrArg Prod.fst (ht a)).symm
  refine ⟨fun a => changedMap (t a) (o' a) (hl a) (NodeReading.idle_lift _ _ _ _ (hl a)),
    fun a => ⟨operation_unchangedChain h₀ f a, operation_unchangedChain h₀' f' _, ?_, ?_⟩,
    fun a b φ => ?_⟩
  · exact transportObj_snd (rootedCurveBase L) (rootedCurveBase_exists_lift L) g a
  · have e := congrArg Prod.snd (ht a)
    exact Prod.ext rfl e
  · exact changedMap_square (CoarseFunctor.toTransport_naturality L (o := g) φ)
      (eqToHom_comp_square o _ _ _ _ _ _)

/-- No colour acts in a projection. -/
theorem isIdle_projectionMap (n : ℕ) : IsIdle (mapOperation.{u + 1} (projectionMap n)) :=
  Set.eq_empty_of_forall_notMem fun _ h => nomatch h.1

/-- Over the Hecke map these are the trivial modifications. -/
theorem natOver_modifiedFunctor (n : ℕ) :
    NatOver (hfac := rootedCurveBase_existsUnique_factor L) (𝟙 (mapOperation (heckeMap n)))
      (unchangedChains L (isIdle_projectionMap n) (heckeMap n)) (modifiedFunctor L n) := by
  let o (a : (rootedCurveFibre L (mapOperation (projectionMap.{u + 1} n))).obj) :=
    eqToHom ((operation_unchangedChain (isIdle_projectionMap n) (heckeMap n) a).trans
      (operation_modified a).symm)
  have hl (a : (rootedCurveFibre L (mapOperation (projectionMap.{u + 1} n))).obj)
      (j : Fin a.1.chain.operation.tgt.size) :
      ModuleOperation.labelMap (o a) j =
        ModuleOperation.labelMap (GlobalChain.Hom.operation (𝟙 a.1 : a.1 ⟶ a.1).chain) j :=
    Fin.ext ((labelMap_eqToHom ((operation_unchangedChain (isIdle_projectionMap n) (heckeMap n)
      a).trans (operation_modified a).symm) j).trans rfl)
  refine ⟨fun a => changedMap (𝟙 a.1) (o a) (hl a) (NodeReading.idle_lift _ _ _ _ (hl a)),
    fun a => ⟨operation_unchangedChain (isIdle_projectionMap n) (heckeMap n) a,
      operation_modified a, rfl, Prod.ext ?_ rfl⟩, fun a b φ => ?_⟩
  · exact (eqToHom_trans (operation_unchangedChain (isIdle_projectionMap n) (heckeMap n) a)
      (operation_modified a).symm).symm.trans
        (eqToHom (operation_unchangedChain (isIdle_projectionMap n) (heckeMap n) a) ≫=
          (Category.id_comp _).symm)
  · refine changedMap_square ((Category.comp_id φ.1).trans (Category.id_comp φ.1).symm) ?_
    exact (eqToHom_trans _ _).trans ((eqToHom_trans _ _).symm.trans
      (o a ≫= (modifiedOperation_id a b).symm))

end SatakeTheory.MainEquivalence

end
