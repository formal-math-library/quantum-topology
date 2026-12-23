import Canon.Tangle.FramedRibbon
import Canon.Lemmas.Tangle.Ribbon.Unique
import Canon.Lemmas.Tangle.Ribbon.Eval
import Canon.Lemmas.Tangle.Ribbon.Functor

/-!
# The category of framed tangles is the universal ribbon category

The class functor from the presented ribbon category `TangleB.RibbonCat` to the category
`TangleB.FT` of framed tangles and its inverse are braided and carry the twists to each other.
Hence the twist `TangleB.FT.twist` is a ribbon structure (`TangleB.FT.isRibbon_twist`), and the
universal property of the presented ribbon category is carried over to the category of framed
tangles: a ribbon category with a chosen object receives a braided monoidal functor that
preserves the twist (`TangleB.FT.exists_isRibbonFunctor`), and two such functors are isomorphic
by exactly one monoidal natural isomorphism that is the identity at the generating object
(`TangleB.FT.existsUnique_monoidal_iso`).
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TangleB

namespace FT

open RibbonCat

/-- The component of the twist at a word is the twisted ribbon on its strands. -/
theorem twist_hom_app (v : List Bool) : FT.twist.hom.app (of v) = twistHom v := rfl

/-! ### The class functor and its inverse are braided and preserve the twist -/

/-- The class functor is braided. -/
noncomputable instance classFunctor_braided : classFunctor.Braided where
  braided v w := (Category.id_comp _).trans
    ((classFunctor_map_braiding_hom v w).trans (Category.comp_id _).symm)

/-- The inverse of the class functor is braided. -/
noncomputable instance wordFunctor_braided : wordFunctor.Braided where
  braided v w := mapsToBraiding_braid_true v w

/-- The class functor carries the twist of the presented ribbon category to the twist of the
category of framed tangles. -/
theorem preservesTwist_classFunctor :
    TensorCat.PreservesTwist classFunctor RibbonCat.twist FT.twist :=
  fun w => classFunctor_map_twistApp w

/-- The inverse of the class functor carries the twist of the category of framed tangles to the
twist of the presented ribbon category. -/
theorem preservesTwist_wordFunctor :
    TensorCat.PreservesTwist wordFunctor FT.twist RibbonCat.twist :=
  fun v => (wordFunctor_map_eq_iff _ _).2 (classFunctor_map_twistApp v)

/-! ### The twist is a ribbon structure -/

/-- The twist of the category of framed tangles is balanced with its braiding. -/
theorem isTwist_twist : TensorCat.IsTwist FT.twist :=
  isTwist_twistIso

/-- The class functor carries the mate of an endomorphism of a strand, with respect to the cup
and the cap, to the mate of its class. -/
theorem classFunctor_map_rightMate (s : Bool) (f : pt s ⟶ pt s) :
    classFunctor.map (@Pivotal.rightMate _ _ _ (pt s) (pt (!s)) (pt s) (pt (!s))
      (RibbonCat.pairing s) (RibbonCat.pairing s) f) =
      @Pivotal.rightMate FT _ _ (of [s]) (of [!s]) (of [s]) (of [!s]) (strandPairing s)
        (strandPairing s) (classFunctor.map f) := by
  unfold Pivotal.rightMate
  simp only [Functor.map_comp]
  erw [classFunctor_map_rightUnitor_inv, classFunctor_map_whiskerLeft,
    classFunctor_map_whiskerLeft, classFunctor_map_whiskerRight,
    classFunctor_map_associator_inv, classFunctor_map_whiskerRight,
    classFunctor_map_cup, classFunctor_map_cap]
  rfl

/-- The mate of the twisted ribbon on a strand is the twisted ribbon on the strand of the
opposite sign. -/
theorem rightMate_strandTwist (s : Bool) :
    @Pivotal.rightMate FT _ _ (of [s]) (of [!s]) (of [s]) (of [!s]) (strandPairing s)
      (strandPairing s) (strandTwist s) = strandTwist (!s) := by
  refine (congrArg (@Pivotal.rightMate FT _ _ (of [s]) (of [!s]) (of [s]) (of [!s])
    (strandPairing s) (strandPairing s)) (classFunctor_map_twistPt s).symm).trans ?_
  refine (classFunctor_map_rightMate s (twistPt s).hom).symm.trans ?_
  exact (congrArg classFunctor.map (RibbonCat.rightMate_twistPt s)).trans
    (classFunctor_map_twistPt (!s))

/-- The twist of the category of framed tangles is compatible with the duals: the dual of the
twisted ribbon on a word is the twisted ribbon on the dual word. -/
theorem rightAdjointMate_twistHom :
    ∀ v : List Bool, rightAdjointMate (twistHom v) = FT.twist.hom.app ((of v)ᘁ)
  | [] => rightAdjointMate_id
  | s :: v => by
    let _ := strandPairing s
    have h := Pivotal.rightMate_monodromy_comp_tensorHom (of [s]) (of [!s]) (of v) ((of v)ᘁ)
      (strandTwist s) (twistHom v)
    rw [rightMate_strandTwist s] at h
    have ih : Pivotal.rightMate (of v) ((of v)ᘁ) (of v) ((of v)ᘁ) (twistHom v) =
        FT.twist.hom.app ((of v)ᘁ) := rightAdjointMate_twistHom v
    rw [ih] at h
    have h2 := isTwist_twist ((of v)ᘁ) (of [!s])
    rw [twist_hom_app [!s], twistHom_singleton] at h2
    have hcons : twistHom (s :: v) = (show of (s :: v) ⟶ of (s :: v) from
        Pivotal.monodromy (of [s]) (of v) ≫ (strandTwist s ⊗ₘ twistHom v)) :=
      (Category.assoc _ _ _).symm
    refine Eq.trans (congrArg rightAdjointMate hcons) (Eq.trans ?_ (h.trans ?_))
    · rfl
    · exact ((Category.assoc _ _ _).trans h2.symm)

/-- The twist of the category of framed tangles is a ribbon structure. -/
theorem isRibbon_twist : TensorCat.IsRibbon FT.twist :=
  ⟨isTwist_twist, fun v => rightAdjointMate_twistHom v⟩

/-! ### The universal property -/

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C]

/-- A ribbon category with a chosen object `X` receives a braided monoidal functor from the
category of framed tangles that preserves the twist and sends the generating object to `X`. -/
theorem exists_isRibbonFunctor (θC : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θC) (X : C) :
    ∃ (F : FT ⥤ C) (_ : F.Braided),
      TensorCat.IsRibbonFunctor F FT.twist θC ∧ F.obj ([true] : List Bool) = X := by
  obtain ⟨F₀, iF₀, hF₀, hX⟩ := RibbonCat.exists_braided_of_monoidal hθ.1 (eval hθ X) (ρ_ X)
    (μ_comp_eval_map_X hθ X) (eval_map_curlR hθ X)
  refine ⟨wordFunctor ⋙ F₀, inferInstance, ⟨isRibbon_twist, hθ, fun v => ?_⟩, hX⟩
  exact (congrArg F₀.map (preservesTwist_wordFunctor v)).trans (hF₀ (wordFunctor.obj v))

/-- A natural isomorphism between the composites of two functors on the category of framed
tangles with the class functor comes from one natural isomorphism between the two functors, with
the same components. -/
noncomputable def descIso {F G : FT ⥤ C} (α : classFunctor ⋙ F ≅ classFunctor ⋙ G) : F ≅ G :=
  NatIso.ofComponents (fun v => α.app (ofList v)) (fun {v w} f => by
    have h := α.hom.naturality (wordFunctor.map f)
    have e : classFunctor.map (wordFunctor.map f) = f := classFunctor_map_wordFunctor_map f
    have hF : (classFunctor ⋙ F).map (wordFunctor.map f) = F.map f := congrArg F.map e
    have hG : (classFunctor ⋙ G).map (wordFunctor.map f) = G.map f := congrArg G.map e
    rw [hF, hG] at h
    exact h)

/-- Two braided monoidal functors from the category of framed tangles to a ribbon category which
preserve the twist and send the generating object to the same object `X` are isomorphic by
exactly one monoidal natural isomorphism whose component at the generating object is the
identity of `X`. -/
theorem existsUnique_monoidal_iso (θC : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θC) {X : C}
    (F G : FT ⥤ C) [F.Braided] [G.Braided] (hF : F.obj ([true] : List Bool) = X)
    (hG : G.obj ([true] : List Bool) = X) (rF : TensorCat.PreservesTwist F FT.twist θC)
    (rG : TensorCat.PreservesTwist G FT.twist θC) :
    ∃! α : F ≅ G, NatTrans.IsMonoidal α.hom ∧
      α.hom.app ([true] : List Bool) = eqToHom (hF.trans hG.symm) := by
  have rF' : TensorCat.PreservesTwist (classFunctor ⋙ F) RibbonCat.twist θC := fun w =>
    (congrArg F.map (preservesTwist_classFunctor w)).trans (rF _)
  have rG' : TensorCat.PreservesTwist (classFunctor ⋙ G) RibbonCat.twist θC := fun w =>
    (congrArg G.map (preservesTwist_classFunctor w)).trans (rG _)
  obtain ⟨α, ⟨hαm, hα1⟩, hαu⟩ := RibbonCat.existsUnique_monoidal_iso θC hθ
    (classFunctor ⋙ F) (classFunctor ⋙ G) hF hG rF' rG'
  have hεF : ε (classFunctor ⋙ F) = ε F := by
    rw [Functor.LaxMonoidal.comp_ε]
    exact (congrArg (ε F ≫ ·) (F.map_id _)).trans (Category.comp_id _)
  have hεG : ε (classFunctor ⋙ G) = ε G := by
    rw [Functor.LaxMonoidal.comp_ε]
    exact (congrArg (ε G ≫ ·) (G.map_id _)).trans (Category.comp_id _)
  have hμF : ∀ u v : RibbonCat, μ (classFunctor ⋙ F) u v =
      μ F (classFunctor.obj u) (classFunctor.obj v) := fun u v => by
    rw [Functor.LaxMonoidal.comp_μ]
    exact (congrArg (μ F _ _ ≫ ·) (F.map_id _)).trans (Category.comp_id _)
  have hμG : ∀ u v : RibbonCat, μ (classFunctor ⋙ G) u v =
      μ G (classFunctor.obj u) (classFunctor.obj v) := fun u v => by
    rw [Functor.LaxMonoidal.comp_μ]
    exact (congrArg (μ G _ _ ≫ ·) (G.map_id _)).trans (Category.comp_id _)
  refine ⟨descIso α, ⟨⟨?_, fun u v => ?_⟩, hα1⟩, fun β hβ => ?_⟩
  · have h := hαm.unit
    rw [hεF, hεG] at h
    exact h
  · have h := hαm.tensor (ofList u) (ofList v)
    rw [hμF, hμG] at h
    exact h
  · obtain ⟨hβm, hβ1⟩ := hβ
    have hβ' : Functor.isoWhiskerLeft classFunctor β = α := by
      refine hαu _ ⟨?_, hβ1⟩
      exact inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft classFunctor β.hom))
    ext v
    exact congrArg (fun γ : classFunctor ⋙ F ≅ classFunctor ⋙ G => γ.hom.app (ofList v)) hβ'

end FT

end TangleB
