import Canon.Models.SingularExcision
import Canon.AlgebraicTopology.SingularHomology.Coefficients
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Excision for cochains and under additive functors

Let the coefficients be projective. For an injective map of simplicial sets, the relative chains in
a given degree are a retract of the chains of the target, and are therefore projective. Two things
follow for an additive functor `F`. First, short exact sequences with such a quotient remain exact
under `F`. Second, the inclusion of the small chains remains a quasi-isomorphism under `F`, since
its cokernel is a bounded acyclic complex of projectives, that is, a contractible one. Combining
these through the five lemma yields excision after `F`
(`SingularExcision.quasiIso_map_relMap_pairIncl`).

Taking `Hom(-, M)` for the functor gives the case of cohomology: the singular cochains of pairs are
packaged as `SingularExcision.cochainFunctor`, and their excision statement is
`SingularExcision.quasiIso_cochainFunctor_map_pairIncl_compl`.
-/

universe u

noncomputable section

open CategoryTheory
open Limits AlgebraicTopology Simplicial Opposite ZeroObject

namespace SingularExcision

section Algebra

variable {V : Type*} [Category V] [Abelian V]

/-- The homology of a complex vanishes if a zero complex maps to it by a quasi-isomorphism. -/
theorem isZero_homology_of_quasiIso {P Q : ChainComplex V ℕ}
    (φ : P ⟶ Q) [QuasiIso φ] (zP : IsZero P) (i : ℕ) :
    IsZero (Q.homology i) := by
  have zi : IsZero (P.homology i) :=
    (HomologicalComplex.acyclic_of_isZero _ zP i).isZero_homology
  exact zi.of_iso (isoOfQuasiIsoAt φ i).symm

/-- If an injective map is a quasi-isomorphism, the homology of its cokernel vanishes. -/
theorem isZero_homology_cokernel {P Q : ChainComplex V ℕ}
    (φ : P ⟶ Q) [Mono φ] [QuasiIso φ] (i : ℕ) :
    IsZero ((cokernel φ).homology i) := by
  have exi := (shortExact_cokernel φ).acyclic_X₃ inferInstance i
  exact exi.isZero_homology

/-- A null-homotopy of the identity, for a bounded-below complex of projectives without homology.
Such a complex is a projective resolution of the zero object. -/
def contraction (P : ChainComplex V ℕ)
    [∀ i, Projective (P.X i)] (van : ∀ i, IsZero (P.homology i)) :
    Homotopy (𝟙 P) 0 :=
  haveI zs : IsZero ((ChainComplex.single₀ V).obj (0 : V)) :=
    Functor.map_isZero _ (isZero_zero V)
  let ρ : ProjectiveResolution (0 : V) :=
    { complex := P
      π := 0
      quasiIso := ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap _ i).2
        ⟨0, (van i).eq_of_src _ _,
          (HomologicalComplex.acyclic_of_isZero _ zs i).isZero_homology.eq_of_src _ _⟩⟩ }
  ProjectiveResolution.liftHomotopyZero (P := ρ) (Q := ρ) (𝟙 P) (zs.eq_of_tgt _ _)

/-- In a short exact sequence whose quotient has no homology, the first map is a
quasi-isomorphism. -/
theorem quasiIso_f_of_isZero_homology {T : ShortComplex (ChainComplex V ℕ)}
    (exT : T.ShortExact) (van : ∀ i, IsZero (T.X₃.homology i)) :
    QuasiIso T.f := by
  refine ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap _ i).mpr ?_⟩
  have epi_i : Epi (HomologicalComplex.homologyMap T.f i) :=
    (exT.homology_exact₂ i).epi_f ((van i).eq_of_tgt _ _)
  have mono_i : Mono (HomologicalComplex.homologyMap T.f i) :=
    (exT.homology_exact₁ _ i (show i + 1 = i + 1 from rfl)).mono_g
      ((van (i + 1)).eq_of_src _ _)
  exact isIso_of_mono_of_epi _

variable {W : Type*} [Category W] [Abelian W]
variable (Φ : V ⥤ W) [Φ.Additive]

/-- Short exact sequences of complexes with degreewise projective quotient are preserved by
additive functors, because they split in each degree. -/
theorem shortExact_map_of_projective
    {T : ShortComplex (ChainComplex V ℕ)} (exT : T.ShortExact)
    [projT : ∀ i, Projective (T.X₃.X i)] :
    (T.map (Φ.mapHomologicalComplex (ComplexShape.down ℕ))).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i => ?_
  have exi := exT.map_of_exact (HomologicalComplex.eval V (ComplexShape.down ℕ) i)
  have proj_i : Projective (T.map (HomologicalComplex.eval V (ComplexShape.down ℕ) i)).X₃ :=
    projT i
  exact (exi.splittingOfProjective.map Φ).shortExact

/-- Additive functors preserve those injective quasi-isomorphisms whose cokernel is projective in
each degree. -/
theorem quasiIso_map_of_mono {P Q : ChainComplex V ℕ} (φ : P ⟶ Q)
    [Mono φ] [QuasiIso φ] [∀ i, Projective ((cokernel φ).X i)] :
    QuasiIso ((Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map φ) := by
  have exΦ := shortExact_map_of_projective Φ (shortExact_cokernel φ)
  refine quasiIso_f_of_isZero_homology exΦ fun i => (IsZero.iff_id_eq_zero _).2 ?_
  have null :=
    (Φ.mapHomotopy (contraction (cokernel φ) (isZero_homology_cokernel φ))).homologyMap_eq i
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] at null
  rw [Functor.map_zero, HomologicalComplex.homologyMap_zero] at null
  exact null

/-- A form of the five lemma after an additive functor. Suppose `f` factors as `f' ≫ q`, and both
`f` and `f'` have degreewise projective cokernels. If the functor sends `q` to a quasi-isomorphism,
it does the same to the induced map between the cokernels. -/
theorem quasiIso_map_cokernel_map {P Q Q' : ChainComplex V ℕ}
    (j : P ⟶ Q) (j' : P ⟶ Q') [Mono j] [Mono j']
    [∀ i, Projective ((cokernel j).X i)] [∀ i, Projective ((cokernel j').X i)]
    (p : Q' ⟶ Q) (fac : j' ≫ p = j)
    (qp : QuasiIso ((Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map p)) :
    QuasiIso ((Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (cokernel.map j' j (𝟙 P) p (by rw [Category.id_comp, fac]))) := by
  have ex := shortExact_map_of_projective Φ (shortExact_cokernel j)
  have ex' := shortExact_map_of_projective Φ (shortExact_cokernel j')
  have qid : QuasiIso ((Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map (𝟙 P)) :=
    inferInstance
  let ψ : ShortComplex.mk j' (cokernel.π j') (cokernel.condition j') ⟶
      ShortComplex.mk j (cokernel.π j) (cokernel.condition j) :=
    ShortComplex.homMk (𝟙 P) p
      (cokernel.map j' j (𝟙 P) p (by rw [Category.id_comp, fac]))
      ((Category.id_comp j).trans fac.symm)
      (cokernel.π_desc j' _ _).symm
  refine HomologicalComplex.HomologySequence.quasiIso_τ₃
    ((Φ.mapHomologicalComplex (ComplexShape.down ℕ)).mapShortComplex.map ψ) ex' ex qid qp

end Algebra

section Chains

variable {V : Type*} [Category V] [Abelian V]
variable [HasCoproducts.{u} V] (N : V)

/-- If the coefficient object is projective, so are the chains in every degree. -/
theorem projective_chainComplex_X [Projective N] (Z : SSet.{u}) (k : ℕ) :
    Projective ((Z.chainComplex N).X k) := by
  refine ⟨fun b e _ =>
    ⟨Sigma.desc fun x => Projective.factorThru (Sigma.ι (fun _ : Z _⦋k⦌ => N) x ≫ b) e, ?_⟩⟩
  exact SSet.chainComplex_hom_ext fun x =>
    (Sigma.ι_desc_assoc _ x e).trans (Projective.factorThru_comp _ e)

/-- The relative chains of an injective map are projective in every degree. Sending the simplices
of the image to zero defines an endomorphism of the chains of the target, and this endomorphism
factors through the quotient and splits the projection onto it. -/
theorem projective_cokernel_chainComplexMap_X [Projective N] {Y Z : SSet.{u}}
    (j : Y ⟶ Z) (inj : ∀ m, Function.Injective (j.app m)) (k : ℕ) :
    Projective ((cokernel (SSet.chainComplexMap j N)).X k) := by
  classical
  have projZ := projective_chainComplex_X N Z k
  have monoj := mono_chainComplexMap N j inj
  -- the endomorphism that discards the simplices in the image of the map
  let e : (Z.chainComplex N).X k ⟶ (Z.chainComplex N).X k :=
    Cofan.IsColimit.desc (Z.isColimitChainComplexXCofan N k) fun x =>
      if x ∈ Set.range (j.app _) then 0 else Z.ιChainComplex x
  have he (x) : Z.ιChainComplex x ≫ e =
      if x ∈ Set.range (j.app _) then 0 else Z.ιChainComplex x :=
    Cofan.IsColimit.fac _ _ x
  -- it vanishes on the chains of the source, so it descends to the quotient
  have je : (SSet.chainComplexMap j N).f k ≫ e = 0 := SSet.chainComplex_hom_ext fun y => by
    rw [SSet.ι_chainComplexMap_f_assoc, he, if_pos ⟨y, rfl⟩, comp_zero]
  -- it does not change classes in the quotient
  have eπ : e ≫ (cokernel.π (SSet.chainComplexMap j N)).f k =
      (cokernel.π (SSet.chainComplexMap j N)).f k := SSet.chainComplex_hom_ext fun x => by
    by_cases mem : x ∈ Set.range (j.app _)
    · obtain ⟨y, rfl⟩ := mem
      rw [← Category.assoc, he, if_pos ⟨y, rfl⟩, zero_comp,
        ← SSet.ι_chainComplexMap_f_assoc, ← HomologicalComplex.comp_f,
        cokernel.condition, HomologicalComplex.zero_f, comp_zero]
    · rw [← Category.assoc, he, if_neg mem]
  have exk := (shortExact_cokernel (SSet.chainComplexMap j N)).map_of_exact
    (HomologicalComplex.eval V (ComplexShape.down ℕ) k)
  have epik := exk.epi_g
  obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' exk.gIsCokernel e je
  refine Retract.projective (Y := (Z.chainComplex N).X k)
    ⟨l, (cokernel.π (SSet.chainComplexMap j N)).f k,
      (cancel_epi ((cokernel.π (SSet.chainComplexMap j N)).f k)).1 ?_⟩
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hl)).trans ?_
  exact eπ.trans (Category.comp_id _).symm

variable {W : Type*} [Category W] [Abelian W]
variable (Φ : V ⥤ W) [Φ.Additive]
variable (T : TopCat.{u}) (P Q : Set T)

/-- The map `smallRel` is still a quasi-isomorphism after an additive functor. -/
theorem quasiIso_map_smallRel [Projective N]
    (qs : QuasiIso (smallChainsι N T P Q)) :
    QuasiIso ((Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map (smallRel N T P Q)) := by
  -- the chains of the first set inside all chains
  have mono₁ := mono_chainsIncl N T P
  have proj₁ : ∀ i, Projective ((cokernel (chainsIncl N T P)).X i) :=
    projective_cokernel_chainComplexMap_X N _
      (toSSet_map_app_injective _ Subtype.val_injective)
  -- the chains of the first set inside the small chains
  have mono₂ := mono_chainsInl N T P Q
  have proj₂ : ∀ i, Projective ((cokernel (chainsInl N T P Q)).X i) :=
    projective_cokernel_chainComplexMap_X N _ fun m _ _ eq =>
      toSSet_map_app_injective _ Subtype.val_injective m (congrArg Subtype.val eq)
  -- the small chains inside all chains
  have mono₃ : Mono (smallChainsι N T P Q) :=
    mono_chainComplexMap N _ fun _ => Subtype.val_injective
  have proj₃ : ∀ i, Projective ((cokernel (smallChainsι N T P Q)).X i) :=
    projective_cokernel_chainComplexMap_X N _ fun _ => Subtype.val_injective
  exact quasiIso_map_cokernel_map Φ _ _ _ (chainsInl_comp_smallChainsι N T P Q)
    (quasiIso_map_of_mono Φ _)

/-- Whenever the small chains compute the homology, the excision map is a quasi-isomorphism also
after an additive functor. -/
theorem quasiIso_map_cokernel_map_of_small
    [Projective N] (qs : QuasiIso (smallChainsι N T P Q)) :
    QuasiIso ((Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (cokernel.map _ _ (chainsInter N T P Q) (chainsIncl N T Q)
        (chainsInter_comp_chainsIncl N T P Q))) := by
  have isoRel := isIso_relToSmallRel N T P Q
  have qRel := quasiIso_map_smallRel N Φ T P Q qs
  rw [cokernel_map_eq]
  rw [Functor.map_comp]
  infer_instance

end Chains

section Contravariant

variable {V : Type*} [Category V] [Abelian V]
variable {W : Type*} [Category W] [Abelian W]
variable (H : Vᵒᵖ ⥤ W) [H.Additive]

/-- To see that a contravariant functor sends `f` to a quasi-isomorphism, it is enough to check
this for the covariant functor `rightOp` into the opposite category. -/
theorem quasiIso_map_op {P Q : ChainComplex V ℕ} (φ : P ⟶ Q)
    (qφ : QuasiIso ((H.rightOp.mapHomologicalComplex (ComplexShape.down ℕ)).map φ)) :
    QuasiIso ((H.mapHomologicalComplex (ComplexShape.down ℕ).symm).map
      ((HomologicalComplex.opFunctor V (ComplexShape.down ℕ)).map φ.op)) := by
  have key := HomologicalComplex.quasiIso_unopFunctor_map_iff
    ((H.rightOp.mapHomologicalComplex (ComplexShape.down ℕ)).map φ)
  exact key.2 qφ

end Contravariant

section ModuleCat

variable (S : Type u) [CommRing S]
variable (T : TopCat.{u}) (P Q : Set T)

/-- As a module over itself, a ring is projective. -/
theorem projective_of_self : Projective (ModuleCat.of S S) :=
  (IsProjective.iff_projective S).1 Module.Projective.of_free

attribute [local instance]
  projective_of_self

variable {W : Type*} [Category W] [Abelian W]
variable (Φ : ModuleCat.{u} S ⥤ W) [Φ.Additive]

/-- If the interiors of two sets cover the space, excision holds after any additive functor. -/
theorem quasiIso_map_relMap_pairIncl
    (cov : interior P ∪ interior Q = Set.univ) :
    QuasiIso ((Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (relMap S (pairIncl T P Q))) := by
  have qs :=
    SmallChains.quasiIso_smallChainComplexι S T ![P, Q] (iUnion_interior_pair T P Q cov)
  exact quasiIso_map_cokernel_map_of_small (ModuleCat.of S S) Φ T P Q qs

/-- After any additive functor, a set `U` with closure in the interior of `A` can be excised. -/
theorem quasiIso_map_relMap_pairIncl_compl
    (Z : Set T) (sub : closure Z ⊆ interior P) :
    QuasiIso ((Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (relMap S (pairIncl T P Zᶜ))) :=
  quasiIso_map_relMap_pairIncl S T P Zᶜ Φ (interior_union_interior_compl T P Z sub)

variable {D : Type*} [Category D] [Abelian D]
variable (H : (ModuleCat.{u} S)ᵒᵖ ⥤ D) [H.Additive]

/-- The contravariant version: `U` can be excised after any additive functor on the opposite
category. -/
theorem quasiIso_map_op_relMap_pairIncl_compl
    (Z : Set T) (sub : closure Z ⊆ interior P) :
    QuasiIso ((H.mapHomologicalComplex (ComplexShape.down ℕ).symm).map
      ((HomologicalComplex.opFunctor _ _).map (relMap S (pairIncl T P Zᶜ)).op)) := by
  have qr := quasiIso_map_relMap_pairIncl_compl S T P H.rightOp Z sub
  exact quasiIso_map_op H _ qr

/-- Excision for the complex of homomorphisms from chains to `N`, seen as additive groups. -/
theorem cochain_excision (L : ModuleCat.{u} S)
    (Z : Set T) (sub : closure Z ⊆ interior P) :
    QuasiIso (((preadditiveYoneda.obj L).mapHomologicalComplex (ComplexShape.down ℕ).symm).map
      ((HomologicalComplex.opFunctor _ _).map (relMap S (pairIncl T P Zᶜ)).op)) :=
  quasiIso_map_op_relMap_pairIncl_compl S T P (preadditiveYoneda.obj L) Z sub

end ModuleCat

section Functor

variable (R : Type u) [CommRing R]
variable (M : ModuleCat.{u} R)

/-- The functor taking a pair of spaces to its relative singular chains. -/
def chainFunctor :
    TopPair.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  MorphismProperty.Comma.forget _ _ _ _ _ ⋙
    (TopCat.singularChainComplex R).mapArrow ⋙ Limits.coker _

/-- The value of `chainFunctor` at a pair is its relative singular chain complex. -/
theorem chainFunctor_obj (Z : TopPair.{u}) :
    (chainFunctor R).obj Z = TopPair.singularChainComplex R Z :=
  rfl

/-- The value of `chainFunctor` at a map of pairs is the induced map `relMap`. -/
theorem chainFunctor_map {Y Z : TopPair.{u}} (φ : Y ⟶ Z) :
    (chainFunctor R).map φ = relMap R φ :=
  rfl

/-- The contravariant functor taking a pair of spaces to its relative singular cochains with
values in `M`. -/
def cochainFunctor : TopPair.{u}ᵒᵖ ⥤
    HomologicalComplex (ModuleCat.{u} R) (ComplexShape.down ℕ).symm :=
  (chainFunctor R).op ⋙ HomologicalComplex.opFunctor _ _ ⋙
    Functor.mapHomologicalComplex ((linearYoneda R (ModuleCat.{u} R)).obj M) _

/-- The value of `cochainFunctor` at a pair is its relative singular cochain complex. -/
theorem cochainFunctor_obj (Z : TopPair.{u}) :
    (cochainFunctor R M).obj (op Z) = TopPair.singularCochainComplex R M Z :=
  rfl

/-- Excision for singular cochains of pairs with values in `M`: restriction to the complement of a
set `Z` is a quasi-isomorphism as soon as the interior of `P` contains the closure of `Z`. -/
theorem quasiIso_cochainFunctor_map_pairIncl_compl
    (T : TopCat.{u}) (P Z : Set T) (sub : closure Z ⊆ interior P) :
    QuasiIso ((cochainFunctor R M).map (pairIncl T P Zᶜ).op) :=
  quasiIso_map_op_relMap_pairIncl_compl R T P
    ((linearYoneda R (ModuleCat.{u} R)).obj M) Z sub

end Functor

end SingularExcision
