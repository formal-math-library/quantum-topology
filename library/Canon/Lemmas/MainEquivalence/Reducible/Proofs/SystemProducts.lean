import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SystemColours
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemOperations

/-!
# Colours of words beside sheaves at the first point

Let `M` be a sheaf on local systems with one point. The colour of a word `a` of labels, multiplied
with `M` at the first point, is a sheaf on local systems with points. This file shows that its
pullback to the local systems with the tuples of points that begin with `x` is the product of the
values of the labels of `a` with the fibre of `M` at `x`.

## Main definitions

* `MainEquivalence.LabelWord.systemProduct`: this comparison, natural in `M`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral LanglandsSpectral.RankOne MonoidalCategory Opposite SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence
open CategoryTheory.Functor.OplaxMonoidal (δ)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryPoint)

namespace MainEquivalence.LabelWord

attribute [local instance] quasicategory_dgAlgebra

/-- Monoidal functors compare products naturally. -/
private theorem map_whiskerLeft_comp {𝒜 𝒞 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜]
    [Category* 𝒞] [MonoidalCategory 𝒞] (F : 𝒜 ⥤ 𝒞) [F.Monoidal] {L a a' : 𝒜} {g : a ⟶ a'}
    {c y y' : 𝒞} {i : F.obj L ⟶ c} {e : F.obj a ⟶ y} {e' : F.obj a' ⟶ y'} {h : y ⟶ y'}
    (w : F.map g ≫ e' = e ≫ h) :
    F.map (L ◁ g) ≫ δ F L a' ≫ (i ⊗ₘ e') = (δ F L a ≫ (i ⊗ₘ e)) ≫ c ◁ h := by
  rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, ← id_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.assoc, tensorHom_comp_tensorHom, w, Category.id_comp,
    Category.comp_id]

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}
  {x : point k ⟶ schemeDeRham X} {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)}
  (hz : ∀ j, z ≫ entryPoint X j = x)
  {s : localSystems X B ⟶ localSystemsWithTuples X B (Labels.{u} 0)}
  (hs : s ≫ forgetTuple X B _ = 𝟙 _) (hs' : s ≫ prod.snd _ _ = toPoint _ ≫ z)

include hz hs hs' in
/-- Sheaves at the first point of a tuple that begins with `x` are pulled back from their fibres. -/
theorem atPoint_systemRelabel_obj (n : ℕ)
    (A : sheafColours (localSystemsWithTuples X B (Labels.{u} 0))) :
    (colourPullback ((splitSystems X B).atPoint x n)).obj
        ((systemRelabel (hm := isCoCartesianFamily_moduleFamilyProj k) (X := X) (W := B)
          fun _ : Fin 1 => (0 : Fin (n + 1))).obj A) =
      (colourPullback (prod.fst _ (pointTuples X n))).obj ((colourPullback s).obj A) :=
  colourPullback_obj_comm (atPoint_comp_relabel hz hs hs' n) A

variable {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] (V : 𝒱ᵒᵖ ⥤ sheafColours B)

/-- **The colour of a word beside a sheaf at its first point** is the product of the values of its
labels beside the fibre of the sheaf at `x`. -/
def systemProduct (a : LabelWord x 𝒱) :
    systemRelabel (hm := isCoCartesianFamily_moduleFamilyProj k) (X := X) (W := B)
          (fun _ : Fin 1 => (0 : Fin (a.length + 1))) ⋙
        tensorLeft ((systemRestrict _ X B a.length).obj (a.colour V)) ⋙
          colourPullback ((splitSystems X B).atPoint x a.length) ≅
      colourPullback s ⋙ colourPullback (prod.fst _ (pointTuples X a.length)) ⋙
        tensorLeft (a.dualValues V) :=
  NatIso.ofComponents (fun A =>
    (Functor.Monoidal.μIso (colourPullback ((splitSystems X B).atPoint x a.length)) _ _).symm ≪≫
      ((eqToIso (colourPullback_obj_of_comp rfl (a.colour V)).symm ≪≫ a.systemColour V) ⊗ᵢ
        eqToIso (atPoint_systemRelabel_obj hz hs hs' a.length A))) fun f => by
    have w : (colourPullback ((splitSystems X B).atPoint x a.length)).map
        ((systemRelabel (hm := isCoCartesianFamily_moduleFamilyProj k) (X := X) (W := B)
          fun _ : Fin 1 => (0 : Fin (a.length + 1))).map f) ≫
          eqToHom (atPoint_systemRelabel_obj hz hs hs' a.length _) =
        eqToHom (atPoint_systemRelabel_obj hz hs hs' a.length _) ≫
          (colourPullback (prod.fst _ (pointTuples X a.length))).map ((colourPullback s).map f) :=
      colourPullback_map_comp_eqToHom (atPoint_comp_relabel hz hs hs' a.length) f
    exact map_whiskerLeft_comp (colourPullback ((splitSystems X B).atPoint x a.length)) w

end MainEquivalence.LabelWord

end
