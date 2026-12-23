/-
A module category is determined by its transport.
-/
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Uniqueness
import Canon.Lemmas.TensorCat.Picard.CentreExtension

/-!
# A module category is determined by its transport

* `TensorCat.SemisimpleModuleCat.isEquivalent_of_transportIso`: over a non-degenerate braided
  fusion category, module categories whose alpha-inductions are equivalences and whose
  transports are isomorphic are equivalent.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite

universe w v u

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]

variable (M N : SemisimpleModuleCat k C) in
/-- An equivalence of the underlying module categories is an equivalence of module categories. -/
theorem isEquivalent_of_isModuleEquivalent
    (h : IsModuleEquivalent k C.carrier M.carrier N.carrier) : M.IsEquivalent N := by
  obtain ⟨F, _, _, _, _⟩ := h
  exact ⟨moduleFunctor F ⟨inferInstance, inferInstance, inferInstance⟩,
    isModuleFunctor_moduleFunctor F _, ‹F.IsEquivalence›⟩

variable {M : SemisimpleModuleCat k C}

/-- The first action is an equivalence when the alpha-induction by the braiding is one. -/
theorem isEquivalence_centrePlus [M.alphaPlus.IsEquivalence] : M.centrePlus.IsEquivalence := by
  have : (unmopFunctor (ModuleEnd k C.carrier M.carrier)).IsEquivalence :=
    (mopEquiv _).isEquivalence_inverse
  have : (M.centrePlus ⋙ unmopFunctor _).IsEquivalence :=
    Functor.isEquivalence_of_iso M.alphaPlusIsoCentrePlus
  exact Functor.isEquivalence_of_comp_right M.centrePlus (unmopFunctor _)

/-- A transport of `L` is one of any monoidally isomorphic functor. -/
theorem TransportIso.nonempty_of_iso {L L' : C.carrier ⥤ C.carrier} [L.Monoidal] [L'.Monoidal]
    (e : M.TransportIso L) (τ : L ≅ L') [NatTrans.IsMonoidal τ.hom] :
    Nonempty (M.TransportIso L') :=
  have := e.isMonoidal
  ⟨⟨e.iso ≪≫ Functor.isoWhiskerRight τ M.alphaMinus,
    (inferInstance : NatTrans.IsMonoidal (e.iso.hom ≫ Functor.whiskerRight τ.hom M.alphaMinus))⟩⟩

variable {N : SemisimpleModuleCat k C} [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier]

/-- **A module category is determined by its transport.** -/
theorem isEquivalent_of_transportIso (hC : HasTrivialMugerCenter C.carrier)
    {L L' : C.carrier ⥤ C.carrier} [L.Braided] [L'.Braided] [L.Additive] [L.Linear k]
    [L.IsEquivalence] [M.alphaPlus.IsEquivalence] [N.alphaPlus.IsEquivalence]
    (e : M.TransportIso L) (e' : N.TransportIso L') (τ : L ≅ L') [NatTrans.IsMonoidal τ.hom] :
    M.IsEquivalent N := by
  let _ : RigidCategory C.carrier := IsMultitensor.rigidCategory k C.carrier
  have : NatTrans.IsMonoidal τ.symm.hom := inferInstanceAs (NatTrans.IsMonoidal τ.inv)
  obtain ⟨e''⟩ := e'.nonempty_of_iso τ.symm
  obtain ⟨κ, _⟩ := e.nonempty_actIso
  obtain ⟨κ', _⟩ := e''.nonempty_actIso
  let ℓ := monodromyTwist C.carrier ⋙ L
  obtain ⟨Ψ, _, η, -, -, hφ, _, _, -, _, -, -⟩ :=
    DrinfeldCenter.exists_twist_autoequivalence k hC ℓ
  have := isEquivalence_centrePlus (M := M)
  have := isEquivalence_centrePlus (M := N)
  obtain ⟨θ⟩ := exists_realization k (M := M) hφ η κ
  obtain ⟨θ'⟩ := exists_realization k (M := N) hφ η κ'
  have := M.additive_centreAct
  have := N.additive_centreAct
  have := DrinfeldCenter.additive_ofReverseBraided (C := C.carrier)
  have : M.centrePlus.Additive := inferInstanceAs
    (DrinfeldCenter.ofReverseBraided C.carrier ⋙
      KongZheng.centreAct k C.carrier M.carrier).Additive
  have : N.centrePlus.Additive := inferInstanceAs
    (DrinfeldCenter.ofReverseBraided C.carrier ⋙
      KongZheng.centreAct k C.carrier N.carrier).Additive
  have : IsFiniteAbelian k M.carrier := M.isFiniteAbelian
  have : IsFiniteAbelian k N.carrier := N.isFiniteAbelian
  exact isEquivalent_of_isModuleEquivalent M N (θ.isModuleEquivalent k θ')

end SemisimpleModuleCat

end TensorCat
