import Canon.Lemmas.DerivedGeometry.SimplicialModules.TransportPair
import Canon.Lemmas.RefinedNotions.ModuleComparison.LevelTensor

/-!
# Tensor products of pairs over a map of simplicial algebras

Let a map of tuples over any map of simplicial algebras be bijective on homology at every level
at one position and take a basis to a basis at another.  Then the map it induces on the tensor
products of the modules at the two positions is bijective on the homology of totalizations.

## Main results

* `RefinedNotions.isHomologyEquiv_of_fibre_pair_of_basis`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory InfinityCat DerivedGeometry
  DerivedGeometry.Koszul DerivedGeometry.SimplicialModuleTuple SimplicialDifferential TensorProduct

namespace RefinedNotions

/-- Tensoring a module with two modules over two rings gives the same when they have bases with
the same indices. -/
theorem bijective_of_tmul_basis {R S M N N' T ι : Type u} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [Module S M] [AddCommGroup N] [Module R N] [AddCommGroup N']
    [Module S N'] [AddCommGroup T] (e : Module.Basis ι R N) (b : Module.Basis ι S N')
    (F : M ⊗[R] N →+ T) (G : M ⊗[S] N' →+ T) (hG : Function.Bijective G)
    (h : ∀ m i, F (m ⊗ₜ e i) = G (m ⊗ₜ b i)) : Function.Bijective F := by
  classical
  let E : M ⊗[R] N ≃+ (ι →₀ M) := (TensorProduct.equivFinsuppOfBasisRight e).toAddEquiv
  let E' : M ⊗[S] N' ≃+ (ι →₀ M) := (TensorProduct.equivFinsuppOfBasisRight b).toAddEquiv
  have key : F.comp E.symm.toAddMonoidHom = G.comp E'.symm.toAddMonoidHom := by
    refine Finsupp.addHom_ext fun i m => ?_
    simpa [E, E'] using h m i
  have hF : ⇑F = (G ∘ E'.symm) ∘ E := funext fun x =>
    (congrArg F (E.symm_apply_apply x)).symm.trans (DFunLike.congr_fun key (E x))
  rw [hF]
  exact (hG.comp E'.symm.bijective).comp E.bijective

variable {k : Type u} [CommRing k] {X X' Y Y' : SimplicialModuleTuple k} {φ : X ⟶ X'}
  (φ' : Y ⟶ Y') (w : X ⟶ Y) {w' : X' ⟶ Y'} {j : Fin (X'.obj.obj (op ⦋0⦌)).index.card}
  {j' : Fin (Y'.obj.obj (op ⦋0⦌)).index.card} {a₁ a₂ : Fin (X.obj.obj (op ⦋0⦌)).index.card}
  {a₁' a₂' : Fin (Y.obj.obj (op ⦋0⦌)).index.card}
  (ha₂ : fibre (w.hom.app (op ⦋0⦌)).indexHom a₂' = {a₂}) (hlt' : a₁' < a₂')
  (h' : fibre (φ'.hom.app (op ⦋0⦌)).indexHom j' = {a₁', a₂'})

/-- The pairing of a module over the target with one over the source, over the rings of the
source. -/
noncomputable def pairHomOver :
    restrictAt w a₁' ⊗ X.moduleAt a₂ ⟶ restrictAt (w ≫ φ') j' :=
  (restrictAt w a₁' ◁ homAt w ha₂) ≫ pairHomRestrict φ' h' hlt' w

/-- The pairing takes the differential of the tensor product to that of the image. -/
theorem differential_comp_pairHomOver :
    (restrictDifferential w a₁' ▷ X.moduleAt a₂ + restrictSign w a₁' ⊗ₘ X.differentialAt a₂) ≫
        pairHomOver φ' w ha₂ hlt' h' =
      pairHomOver φ' w ha₂ hlt' h' ≫ restrictDifferential (w ≫ φ') j' := by
  rw [pairHomOver, Category.assoc, ← differential_comp_pairHomRestrict φ' h' hlt' w,
    ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Preadditive.add_comp, Preadditive.comp_add, ← whisker_exchange, ← id_tensorHom,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, differentialAt_comp_homAt w ha₂,
    Category.id_comp, Category.comp_id]

variable {φ' w}

/-- The pairing over a lift is bijective at a level where a basis goes to a basis. -/
theorem pairHomOver_bijective (hφ' : ∀ n, ModuleTuple.IsLevelLift (φ'.hom.app n))
    (hφ'r : ∀ n, Function.Bijective ((ringMap φ').app n)) {n : SimplexCategoryᵒᵖ} {ι : Type u}
    (e : Module.Basis ι (X.simplicialRing.obj n) ((X.moduleAt a₂).obj n))
    (b : Module.Basis ι (Y.simplicialRing.obj n) ((Y.moduleAt a₂').obj n))
    (hb : ∀ i, levelHom w ha₂ n (e i) = b i) :
    Function.Bijective ((pairHomOver φ' w ha₂ hlt' h').app n) := by
  let moduleLevel : Module (X.simplicialRing.obj n) ((Y.moduleAt a₁').obj n) :=
    Module.compHom ((Y.moduleAt a₁').obj n) ((ringMap w).app n).hom
  exact bijective_of_tmul_basis (R := X.simplicialRing.obj n) (M := (Y.moduleAt a₁').obj n) e b
    ((pairHomOver φ' w ha₂ hlt' h').app n).hom.toAddMonoidHom
    ((pairHom φ' h' hlt').app n).hom.toAddMonoidHom (pairHom_bijective h' hlt' hφ' hφ'r n)
    fun m i => congrArg (pairValue φ' h' hlt' n m) (hb i)

include hlt' h' in
/-- **Tensor products of a levelwise quasi-isomorphism and a base change.** -/
theorem isHomologyEquiv_of_fibre_pair_of_basis
    (hφ : ∀ n, ModuleTuple.IsLevelLift (φ.hom.app n))
    (hφr : ∀ n, Function.Bijective ((ringMap φ).app n))
    (hφ' : ∀ n, ModuleTuple.IsLevelLift (φ'.hom.app n))
    (hφ'r : ∀ n, Function.Bijective ((ringMap φ').app n)) (hcomm : φ ≫ w' = w ≫ φ')
    (hj : fibre (w'.hom.app (op ⦋0⦌)).indexHom j' = {j}) (hlt : a₁ < a₂)
    (ha₁ : fibre (w.hom.app (op ⦋0⦌)).indexHom a₁' = {a₁})
    (h : fibre (φ.hom.app (op ⦋0⦌)).indexHom j = {a₁, a₂})
    (hq : ∀ n, IsHomologyEquiv ((X.differentialAt a₁).app n).hom.toAddMonoidHom
      ((restrictDifferential w a₁').app n).hom.toAddMonoidHom
      ((homAt w ha₁).app n).hom.toAddMonoidHom)
    (hb : ∀ n, ∃ (ι : Type u)
      (e : Module.Basis ι (X.simplicialRing.obj n) ((X.moduleAt a₂).obj n))
      (b : Module.Basis ι (Y.simplicialRing.obj n) ((Y.moduleAt a₂').obj n)),
      ∀ i, levelHom w ha₂ n (e i) = b i) :
    IsHomologyEquiv (X'.totalDifferential j) (Y'.totalDifferential j') (totalHomAt w' hj) := by
  have hr := isTotalEquiv_whiskerRight_of_levels (X.differentialAt_comp_self a₁)
    (X.signAt_comp_self a₁) (X.signAt_comp_differentialAt a₁)
    (show restrictDifferential w a₁' ≫ restrictDifferential w a₁' = 0 by
      rw [← Functor.map_comp, Y.differentialAt_comp_self a₁', Functor.map_zero])
    (show restrictSign w a₁' ≫ restrictSign w a₁' = 𝟙 _ by
      rw [← Functor.map_comp, Y.signAt_comp_self a₁', CategoryTheory.Functor.map_id])
    (by
      rw [← Functor.map_comp, ← Functor.map_comp, Y.signAt_comp_differentialAt a₁',
        Functor.map_neg])
    (X.isLevelwiseSemifree_moduleAt a₂) (X.evenAt_comp_self a₂) (X.evenAt_comp_differentialAt a₂)
    (X.evenAt_sub a₂) (differentialAt_comp_homAt w ha₁) (signAt_comp_homAt w ha₁) hq
  have hΨ : ∀ n, Function.Bijective ((pairHomOver φ' w ha₂ hlt' h').app n) := fun n => by
    obtain ⟨ι, e, b, hb⟩ := hb n
    exact pairHomOver_bijective ha₂ hlt' h' hφ' hφ'r e b hb
  have hF := totalHom_totalMap _ _ _ _ (differential_comp_pairHom φ h hlt)
  have hF' := totalHom_totalMap _ _ _ _ (differential_comp_pairHomOver φ' w ha₂ hlt' h')
  have hc := totalHom_bijective _ (pairHom_bijective h hlt hφ hφr)
  have hc' := totalHom_bijective _ hΨ
  refine IsHomologyEquiv.of_square hc hc' hF hF' (fun x => DFinsupp.ext fun p => ?_) hr
  let P : (X.moduleAt a₁ ⊗ X.moduleAt a₂).obj (op ⦋p⦌) →+
      ((Y'.obj.obj (op ⦋p⦌)).obj (Y'.positionAt j' (op ⦋p⦌))).carrier :=
    (levelHom w' hj (op ⦋p⦌)).comp ((pairHom φ h hlt).app (op ⦋p⦌)).hom.toAddMonoidHom
  let Q : (X.moduleAt a₁ ⊗ X.moduleAt a₂).obj (op ⦋p⦌) →+
      ((Y'.obj.obj (op ⦋p⦌)).obj (Y'.positionAt j' (op ⦋p⦌))).carrier :=
    ((pairHomOver φ' w ha₂ hlt' h').app (op ⦋p⦌)).hom.toAddMonoidHom.comp
      ((homAt w ha₁ ▷ X.moduleAt a₂).app (op ⦋p⦌)).hom.toAddMonoidHom
  have e : ∀ z, P z = Q z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero P).trans (map_zero Q).symm
    | add u v hu hv =>
      exact (map_add P u v).trans ((congrArg₂ (· + ·) hu hv).trans (map_add Q u v).symm)
    | tmul u v => exact levelHom_pairValue hcomm hj hlt hlt' ha₁ ha₂ h h' (op ⦋p⦌) u v
  refine (totalHom_apply (X'.moduleAt j) (homAt w' hj) _ p).trans
    ((congrArg (levelHom w' hj (op ⦋p⦌)) (totalHom_apply _ (pairHom φ h hlt) x p)).trans
      ((e (x p)).trans ?_))
  exact (congrArg ((pairHomOver φ' w ha₂ hlt' h').app (op ⦋p⦌))
    (totalHom_apply _ (homAt w ha₁ ▷ X.moduleAt a₂) x p)).symm.trans
      (totalHom_apply _ (pairHomOver φ' w ha₂ hlt' h') _ p).symm

end RefinedNotions
