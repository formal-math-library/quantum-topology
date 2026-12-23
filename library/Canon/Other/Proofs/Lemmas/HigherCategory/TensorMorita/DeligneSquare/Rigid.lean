import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.SimpleRetract
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MopExactPairing
import Canon.Other.Proofs.Lemmas.Category.RightExactBifunctor.Rigid
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.DeligneSquare.Monoidal

/-!
# The Deligne product of finite tensor categories over a perfect field

Over a perfect field, two finite tensor categories, the second with reversed tensor product, have a
Deligne product which is a finite tensor category and whose functor of pairs is monoidal: the
tensor product of pairs extends, every simple object is a summand of a pair of simple objects, so
the tensor product is exact and every object has duals.

See more: Deligne, *Catégories tannakiennes*, Propositions 5.13 and 5.17; Douglas, Schommer-Pries,
Snyder, *Dualizable tensor categories*, Theorem 2.2.17.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite

namespace Canon

universe w

variable {k : Type w} [Field k] [PerfectField k] (C D : FiniteTensorCat.{w, w, w + 1} k)

/-- Two finite tensor categories over a perfect field have a Deligne product which is a finite
tensor category, with a monoidal functor of pairs which is an extension base. -/
theorem exists_deligneSquare :
    ∃ (P : FiniteTensorCat.{w, w, w + 1} k) (box : C.carrier × D.carrierᴹᵒᵖ ⥤ P.carrier)
      (_ : box.Monoidal),
      IsDeligneProduct k (Functor.curry.obj ((𝟭 C.carrier).prod (mopFunctor D.carrier) ⋙ box)) ∧
        IsExtensionBase k box := by
  obtain ⟨U, _, hU⟩ := exists_projective_generator k C.carrier
  obtain ⟨V, _, hV⟩ := exists_projective_generator k D.carrier
  have hd : IsDeligneProduct k
      (Functor.curry.obj ((𝟭 C.carrier).prod (mopFunctor D.carrier) ⋙ pairBox k U V)) :=
    isDeligneProduct_homTensor k U V hU hV
  have hb : IsExtensionBase k (pairBox k U V) := isExtensionBase_of_isDeligneProduct hd fun Z ↦ by
    obtain ⟨X, π, hπ⟩ := exists_epi_homTensor Z
    exact ⟨(X, mop V), π, hπ⟩
  have hf : IsFiniteCategory k (FGModuleCat.{w} (PairAlgebra k U V)) :=
    FiniteAlgebraModules.isFiniteCategory k _
  obtain ⟨T⟩ := nonempty_baseTensor_pairs hd hb
  have hB := hb.isTensorBase
  let := T.monoidalCategory hB T.respects_none
  have := T.monoidalPreadditive hB T.respects_none fun _ h ↦ h.additive
  have := T.monoidalLinear hB T.respects_none (fun _ h ↦ h.additive) fun _ h ↦ h.linear
  have := fun Y ↦ (T.preservesFiniteColimits_tensor hB Y).1
  have := fun Y ↦ (T.preservesFiniteColimits_tensor hB Y).2
  let := T.monoidalFunctor hB T.respects_none
  let : RigidCategory D.carrierᴹᵒᵖ := mopRigidCategory
  let : RigidCategory (C.carrier × D.carrierᴹᵒᵖ) := prodRigidCategory
  obtain ⟨hrigid⟩ := nonempty_rigidCategory_of_monoidal (pairBox k U V)
    (fun Z ↦ hf.hasFiniteLength Z) hb.presentation fun Z _ ↦ by
      obtain ⟨S, -, S', -, i, p, h⟩ := exists_retract_pairBox Z
      exact ⟨(S, mop S'), i, p, h⟩
  exact ⟨{ carrier := FGModuleCat.{w} (PairAlgebra k U V) }, pairBox k U V,
    T.monoidalFunctor hB T.respects_none, hd, hb⟩

end Canon
