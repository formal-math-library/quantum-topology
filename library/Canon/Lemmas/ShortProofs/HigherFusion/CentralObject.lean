/-
Compatible equivalences out of an object that consists of transparent objects only.
-/
import Canon.Lemmas.ShortProofs.HigherFusion.CompatibleIso

/-!
# The space of equivalences at super vector spaces

When the identification with the Müger centre is essentially surjective, as for super vector
spaces themselves, compatible equivalences out of the object are unique up to a compatible
isomorphism and that isomorphism is unique.  So the loops of `BMF1C^ndeg(sVect)` at such an
object are trivial in every groupoid, the loop of the parity among them, and it has no non-trivial
cell from an equivalence to itself.

## Main results

* `HigherFusion.SVectNondegenerate.isIsomorphicCompatibly_of_essSurj`: uniqueness of equivalences.
* `HigherFusion.SVectNondegenerate.natTrans_eq_of_essSurj`: uniqueness of the isomorphisms.
* `HigherFusion.SVectNondegenerate.map_eq_id_of_essSurj`: loops die in every groupoid.
-/

namespace HigherFusion.SVectNondegenerate

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal

universe u

variable {v : Type u} [Field v] {A B : SVectNondegenerate v}

/-- A transformation of monoidal functors is monoidal if it is so after restriction along an
essentially surjective monoidal functor. -/
theorem isMonoidal_of_whiskerLeft_essSurj {C D E : Type*} [Category C] [Category D] [Category E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] (K : C ⥤ D) [K.Monoidal]
    [K.EssSurj] {F G : D ⥤ E} [F.Monoidal] [G.Monoidal] (θ : F ⟶ G)
    (h : NatTrans.IsMonoidal (Functor.whiskerLeft K θ)) : NatTrans.IsMonoidal θ := by
  constructor
  · have h0 : (ε F ≫ F.map (ε K)) ≫ θ.app (K.obj (𝟙_ C)) = ε G ≫ G.map (ε K) := h.unit
    rw [Category.assoc, θ.naturality, ← Category.assoc] at h0
    exact (cancel_mono _).1 h0
  · intro X Y
    have key : ∀ x y : C, μ F (K.obj x) (K.obj y) ≫ θ.app (K.obj x ⊗ K.obj y) =
        (θ.app (K.obj x) ⊗ₘ θ.app (K.obj y)) ≫ μ G (K.obj x) (K.obj y) := fun x y => by
      have h0 : (μ F (K.obj x) (K.obj y) ≫ F.map (μ K x y)) ≫ θ.app (K.obj (x ⊗ y)) =
          (θ.app (K.obj x) ⊗ₘ θ.app (K.obj y)) ≫
            μ G (K.obj x) (K.obj y) ≫ G.map (μ K x y) := h.tensor x y
      rw [Category.assoc, θ.naturality, ← Category.assoc, ← Category.assoc] at h0
      exact (cancel_mono _).1 h0
    refine (cancel_epi (F.map (K.objObjPreimageIso X).hom ⊗ₘ
      F.map (K.objObjPreimageIso Y).hom)).1 ?_
    rw [μ_natural_assoc, θ.naturality, reassoc_of% key, tensorHom_comp_tensorHom_assoc,
      θ.naturality, θ.naturality, ← tensorHom_comp_tensorHom_assoc, μ_natural]

/-- **Uniqueness of equivalences.** Out of an object whose identification is essentially
surjective, any two compatible equivalences are isomorphic compatibly. -/
theorem isIsomorphicCompatibly_of_essSurj [A.embedding.EssSurj] (f g : A ⟶ B) :
    IsIsomorphicCompatibly f g := by
  have := A.embedding_linear.2.2.1
  have := A.embedding_linear.2.2.2
  have : A.embedding.IsEquivalence := { }
  let θ := ((Functor.whiskeringLeft _ _ B.carrier).obj A.embedding).preimageIso
    (X := Hom.functor f) (Y := Hom.functor g) (Hom.iso f ≪≫ (Hom.iso g).symm)
  have hθ : Functor.whiskerLeft A.embedding θ.hom = (Hom.iso f).hom ≫ (Hom.iso g).inv :=
    ((Functor.whiskeringLeft _ _ B.carrier).obj A.embedding).map_preimage _
  refine ⟨θ, isMonoidal_of_whiskerLeft_essSurj A.embedding θ.hom ?_, fun e => ?_⟩
  · have := Hom.isMonoidal f
    have := Hom.isMonoidal g
    exact hθ ▸ inferInstanceAs (NatTrans.IsMonoidal ((Hom.iso f).hom ≫ (Hom.iso g).inv))
  · exact (congrArg (· ≫ _) (congr_app hθ e)).trans (by simp)

/-- A transformation that commutes with two compatibilities is determined, when the identification
is essentially surjective: there is at most one cell between two equivalences. -/
theorem natTrans_eq_of_essSurj [A.embedding.EssSurj] {f g : A ⟶ B}
    {θ θ' : Hom.functor f ⟶ Hom.functor g}
    (h : ∀ e, θ.app (A.embedding.obj e) ≫ (Hom.iso g).hom.app e = (Hom.iso f).hom.app e)
    (h' : ∀ e, θ'.app (A.embedding.obj e) ≫ (Hom.iso g).hom.app e = (Hom.iso f).hom.app e) :
    θ = θ' := by
  ext X
  refine (cancel_epi ((Hom.functor f).map (A.embedding.objObjPreimageIso X).hom)).1 ?_
  rw [θ.naturality, θ'.naturality]
  exact congrArg (· ≫ _) ((cancel_mono _).1 ((h _).trans (h' _).symm))

/-- Loops at such an object, the twist by the parity among them, have trivial image in every
groupoid. -/
theorem map_eq_id_of_essSurj [A.embedding.EssSurj] (f : A ⟶ A) {H : Type*} [Groupoid H]
    (G : SVectNondegenerate v ⥤ H) : G.map f = 𝟙 (G.obj A) :=
  ((isIsomorphicCompatibly_of_essSurj f (𝟙 A)).map_eq G).trans (G.map_id A)

end HigherFusion.SVectNondegenerate
