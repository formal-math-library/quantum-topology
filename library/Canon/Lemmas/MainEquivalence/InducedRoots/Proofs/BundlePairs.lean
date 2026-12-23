import Canon.Lemmas.MainEquivalence.Families.GivenImages
import Canon.Lemmas.MainEquivalence.Families.Proofs.ChainReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.ModuleSlots
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedReadings

/-!
# Bundles with points as chains with chosen images

A bundle for one group with points of the curve is a chain over every operation by which no Hecke
colour acts, and nothing is modified there.  So these chains, with those induced for another group,
are the images of one chain with chosen images.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IdleUnder`: the operations by which no Hecke colour acts under one.
* `SatakeTheory.MainEquivalence.pairsOfBundles`: the chains of bundles with points.
* `SatakeTheory.MainEquivalence.exists_pairsOfBundles`: they are chosen images.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsTheory
  LanglandsTheory.Hecke LanglandsStatement SSet SatakeTheory.ModuleFibre
open SatakeTheory.Tori (bunHopfMap)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The same operations with equal labels. -/
theorem IdleLabels.mk_congr {I : Type*} [Category* I] {n : ℕ} {F : I ⥤ ModuleOperation.{u + 1}}
    {hF : ∀ i, IsIdle (F.obj i)} {l l' : ∀ i, Fin (F.obj i).tgt.size → Fin n} (e : l = l')
    (h : ∀ {i j : I} (f : i ⟶ j) (a), l j a = l i (ModuleOperation.labelMap (F.map f) a))
    (h' : ∀ {i j : I} (f : i ⟶ j) (a), l' j a = l' i (ModuleOperation.labelMap (F.map f) a)) :
    (⟨F, hF, l, h⟩ : IdleLabels.{u} I n) = ⟨F, hF, l', h'⟩ := by
  subst e
  rfl

/-- The operations under `μ` by which no Hecke colour acts. -/
abbrev IdleUnder (μ : ModuleOperation.{u + 1}) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun ν : Under μ => IsIdle ν.right

namespace IdleUnder

variable {μ : ModuleOperation.{u + 1}}

variable (μ) in
/-- They are operations under that of `μ`. -/
def toUnder : IdleUnder μ ⥤ Under (ModuleOperation.toOperation.obj μ) :=
  ObjectProperty.ι _ ⋙ Under.post ModuleOperation.toOperation

theorem toUnder_injective : Function.Injective (toUnder μ).obj := fun _ _ e =>
  ObjectProperty.FullSubcategory.ext (congrArg (Under.post moduleOf).obj e)

/-- The operation `μ` comes first. -/
def isInitial (h : IsIdle μ) : IsInitial (⟨Under.mk (𝟙 μ), h⟩ : IdleUnder μ) :=
  IsInitial.ofUniqueHom (fun ν => ObjectProperty.homMk (Under.homMk ν.1.hom (Category.id_comp _)))
    fun _ f => ObjectProperty.hom_ext _ (Under.UnderMorphism.ext
      ((Category.id_comp _).symm.trans (Under.w f.hom)))

/-- The labels of `μ` label all of them. -/
def labels {n : ℕ} (m : Fin μ.tgt.size → Fin n) : IdleLabels.{u} (IdleUnder μ) n where
  operation := ObjectProperty.ι _ ⋙ Under.forget μ
  isIdle ν := ν.2
  label ν a := m (ModuleOperation.labelMap ν.1.hom a)
  label_map {_ ν} f a := congrArg (fun h : μ ⟶ ν.1.right => m (ModuleOperation.labelMap h a))
    (Under.w f.hom).symm

end IdleUnder

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H'] {π : H →ₐc[k] H'}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  {E : Type (u + 1)} [Category.{0} E] {n : ℕ} (s : E ⥤ ModuleSlots.{u} (Fin n)) {e₀ e₁ : E}
  (h₀ : IsInitial e₀) (h₁ : IsTerminal e₁)

/-- The chains of bundles with points at the module, with the induced chains. -/
abbrev pairsOfBundles : KeptOperation ((ModuleSlots.position (Fin n)).along s) ×
    (rootedTuples L' n).obj ⥤ InducedPair i hχ hχ' :=
  ((ModuleSlots.labels n).along (KeptOperation.along (ModuleSlots.position (Fin n)) s)).tuples L' ⋙
    IdleTuple.chains L' ⋙ Collage.inclLeft

/-- **Bundles with points** are chains with chosen images. -/
theorem exists_pairsOfBundles : ∃ t : (rootedTuples L' n).toBasedCategory ⥤ᵇ (imagedPrestack _
      (InducedPair.exists_isHomLift (i := i) hG hM) (InducedPair.existsUnique_factor (i := i) hG hM)
        (endsOperation (Ψ := s ⋙ ModuleSlots.forget (Fin n)) h₀
          (ModuleOperation.modulePosition _))).toBasedCategory,
    (RootTuple.underEnds ((ModuleSlots.position (Fin n)).along s) h₀ h₁ fun _ _ =>
        ModuleOperation.positionsMap_modulePosition _).prod t.toFunctor ⋙
      ImagedObject.imageFunctor _ _ (isStronglyCocartesian_of_factors _
        (InducedPair.existsUnique_factor (i := i) hG hM)) = pairsOfBundles i s := by
  let μ : ModuleOperation.{u + 1} := mapOperation (s.map (h₀.to e₁)).1
  let Λ : IdleLabels.{u} (IdleUnder μ) n := IdleUnder.labels (s.obj e₁).mark
  let K : IdleUnder μ × (rootedTuples L' n).obj ⥤ InducedPair i hχ hχ' :=
    Λ.tuples L' ⋙ IdleTuple.chains L' ⋙ Collage.inclLeft
  have hK : K ⋙ InducedPair.toBase i hχ hχ' =
      (IdleUnder.toUnder μ ⋙ Under.forget _).prod (rootedTuples L' n).p :=
    congrArg (Λ.tuples L' ⋙ · ⋙ ModuleOperation.toOperation.prod (𝟭 _))
      (IdleTuple.chains_comp_base (L := L'))
  obtain ⟨t, ht⟩ := exists_imagedLift (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) IdleUnder.toUnder_injective
    (IdleUnder.isInitial (ModuleSlots.isIdle (s.map (h₀.to e₁)))) rfl hK
  -- the operations between the tuples are among them, with the same labels
  let ι := (ModuleSlots.position (Fin n)).along s
  let T : KeptOperation ι ⥤ IdleUnder μ := ObjectProperty.lift _
    (RootTuple.underEnds ι h₀ h₁ (fun _ _ => ModuleOperation.positionsMap_modulePosition _) ⋙
      Under.post moduleOf) fun τ => ModuleSlots.isIdle (s.map τ.hom)
  let Λ' := (ModuleSlots.labels n).along (KeptOperation.along (ModuleSlots.position (Fin n)) s)
  have hl : (fun (τ : KeptOperation ι) (a : Fin (s.obj τ.tgt).operator.size) =>
      (s.obj e₁).mark ((s.map (h₁.from τ.tgt)).1.label a)) =
        fun (τ : KeptOperation ι) => (s.obj τ.tgt).mark :=
    funext₂ fun τ a => (s.map (h₁.from τ.tgt)).2.2 a
  have e : Λ.along T = Λ' := IdleLabels.mk_congr hl (Λ.along T).label_map Λ'.label_map
  exact ⟨t, (congrArg (T.prod (𝟭 _) ⋙ ·) ht).trans
    (congrArg (fun Λ => Λ.tuples L' ⋙ IdleTuple.chains L' ⋙ Collage.inclLeft) e)⟩

end SatakeTheory.MainEquivalence

end
