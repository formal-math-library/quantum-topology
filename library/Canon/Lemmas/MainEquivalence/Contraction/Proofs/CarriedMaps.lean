import Canon.Lemmas.MainEquivalence.Contraction.Proofs.TwistedExtension
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.CarriedCrystals

/-!
# Maps from carried crystals

Let a half-twisted crystal be carried by an open part of a prestack in groupoids: it has no maps to
the half-twisted crystals that vanish there.  Then its maps to any half-twisted crystal are those
between the restrictions to the open part.

## Main result

* `MainEquivalence.IsCarriedOver.bijective_map`
-/

universe u

open CategoryTheory Limits Pretriangulated DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsStatement SatakeTheory SatakeTheory.MainEquivalence
open SatakeTheory.OneLabel (ZeroOver)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {B : ClassicalPrestack k} {L : StackLine B}
  {T : ObjectProperty B.obj}

/-- A half-twisted crystal vanishes over a part if its inverse image to this part is zero. -/
theorem zeroOver_of_isZero_pullHalfTwisted (hT : ∀ {a b : B.obj}, (a ⟶ b) → T a → T b)
    {C : StableHomotopy (isStableCategory_halfTwisted L)}
    (hC : IsZero ((pullHalfTwisted (restrictPointsι B T hT)
      (.refl (L.pullback (restrictPointsι B T hT)))).obj C)) :
    ZeroOver {y | T (SquareRootPoint.point y)} ((ofHalfTwisted L).obj C) := by
  let ι := restrictPointsι B T hT
  have h : IsZero ((pullbackCrystals (squareRootGerbeMap ι (.refl (L.pullback ι)))).obj
      ((ofHalfTwisted L).obj C)) := ((ofHalfTwisted (L.pullback ι)).map_isZero hC).of_iso
    (eqToIso (Functor.congr_obj (pullHalfTwisted_comp_ofHalfTwisted ι (.refl _)) C)).symm
  exact fun y hy => (zeroOver_pullback_iff (O := Set.univ)).1 (isZero_iff_zeroOver_univ.1 h) y
    ⟨trivial, ({ classicalPointAt y with point := ⟨_, hy⟩ } : SquareRootPoint (L.pullback ι)), rfl⟩

/-- **Maps from a carried crystal** are seen on the open part that carries it. -/
theorem IsCarriedOver.bijective_map {A : StableHomotopy (isStableCategory_halfTwisted L)}
    (hA : IsCarriedOver T A) (hT : B.IsOpenPart T)
    (hB : ∀ a : (squareRootGerbe L).obj, IsReduced ((squareRootGerbe L).p.obj a) →
      ∃ x : (squareRootGerbe L).obj,
        Algebra.FiniteType k ((squareRootGerbe L).p.obj x) ∧ Nonempty (x ⟶ a))
    (Z : StableHomotopy (isStableCategory_halfTwisted L)) :
    Function.Bijective ((pullHalfTwisted (restrictPointsι B T hT.of_hom)
      (.refl (L.pullback (restrictPointsι B T hT.of_hom)))).map : (A ⟶ Z) → _) := by
  let ι := restrictPointsι B T hT.of_hom
  let F := pullHalfTwisted ι (.refl (L.pullback ι))
  have h₀ : B.IsOpenPart fun a => Subsingleton (B.p.obj a) :=
    { of_hom := fun f _ => (B.p.map f).hom.toRingHom.codomain_trivial
      exists_ideal := fun x => ⟨⊥, fun y f => by
        rw [Ideal.map_bot]
        exact (Submodule.subsingleton_iff _).symm.trans subsingleton_iff_bot_eq_top.symm⟩ }
  obtain ⟨S, -, ⟨i⟩, hS⟩ := exists_pullHalfTwisted_iso h₀ hT hB (K := F.obj Z)
    zeroOver_subsingleton
  -- the map to the direct image
  obtain ⟨g, hg⟩ := (hS Z).2 i.inv
  obtain ⟨C, q, d, hC⟩ := distinguished_cocone_triangle g
  have hF : IsZero (F.obj C) := (Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished _ hC)).2
    (show IsIso (F.map g) from hg.symm ▸ inferInstanceAs (IsIso i.inv))
  have := Triangulated.isTriangulated_kernel F
  have h : F.kernel.trW.isColocal A := by
    rw [ObjectProperty.isColocal_trW]
    exact fun C f hC => hA C (zeroOver_of_isZero_pullHalfTwisted hT.of_hom hC) f
  have h₁ : (fun f => f ≫ i.inv) ∘ (F.map : (A ⟶ Z) → _) = F.map ∘ fun f : A ⟶ Z => f ≫ g :=
    funext fun f => (congrArg (F.map f ≫ ·) hg.symm).trans (F.map_comp f g).symm
  refine (i.symm.homToEquiv.comp_bijective _).1 ?_
  exact h₁ ▸ (hS A).comp (h g (.mk _ hC hF))

end MainEquivalence
