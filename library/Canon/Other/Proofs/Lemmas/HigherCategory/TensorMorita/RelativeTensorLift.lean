import Canon.Other.Proofs.HigherCategory.TensorMorita.RelativeTensor
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.UniverseLift
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear

/-!
# Relative tensor products and smaller test categories

The test categories in the universal property of a relative tensor product lie in the universes
that hold the three categories involved. The property descends to test categories that can be
lifted there, in particular to those in the universes of the product itself.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe a b w v v' v₁ v₂ v₃ u u' u₁ u₂ u₃

variable {k : Type w} [CommRing k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {P : Type u} [Category.{v} P]

/-- Composition with a balanced functor is an equivalence onto the balanced functors into `L` if
it is one for a lift of `L` to larger universes. -/
theorem BalancedFunctor.postcomp_isEquivalence_of_universeLift [Preadditive P] [Linear k P]
    (B : BalancedFunctor k C M N P) (L : Type u') [Category.{v'} L] [Abelian L] [Linear k L]
    (h : (B.postcomp (UniverseLift.{a, b} L)).IsEquivalence) :
    (B.postcomp L).IsEquivalence := by
  let up := UniverseLift.up.{a, b} L
  let down := UniverseLift.downFunctor.{a, b} L
  have hup : IsRightExactLinear k up := UniverseLift.isRightExactLinear_up L k
  have : down.Linear k := ⟨fun _ _ ↦ rfl⟩
  have hdown : IsRightExactLinear k down := ⟨inferInstance, inferInstance, inferInstance⟩
  let lift (G : RightExactLinearFunctor k P L) :
      RightExactLinearFunctor k P (UniverseLift.{a, b} L) :=
    ⟨G.obj ⋙ up, G.property.comp hup⟩
  exact
  { faithful :=
      { map_injective := fun {G H} η θ hηθ ↦ by
          let η' : lift G ⟶ lift H := ObjectProperty.homMk (Functor.whiskerRight η.hom up)
          let θ' : lift G ⟶ lift H := ObjectProperty.homMk (Functor.whiskerRight θ.hom up)
          have e : η' = θ' := (B.postcomp (UniverseLift.{a, b} L)).map_injective (by
            ext m n
            exact congrArg up.map (congrArg (fun t ↦ (t.toNatTrans.app m).app n) hηθ))
          refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ?_))
          exact congrArg ULift.down (congrArg (fun t ↦ t.hom.app p) e) }
    full :=
      { map_surjective := fun {G H} τ ↦ by
          let τ' : (B.postcomp (UniverseLift.{a, b} L)).obj (lift G) ⟶
              (B.postcomp (UniverseLift.{a, b} L)).obj (lift H) :=
            { toNatTrans := Functor.whiskerRight τ.toNatTrans
                ((Functor.whiskeringRight N L (UniverseLift.{a, b} L)).obj up)
              comm := fun m c n ↦ ULift.ext _ _ (τ.comm m c n) }
          obtain ⟨α, hα⟩ := Functor.map_surjective (B.postcomp (UniverseLift.{a, b} L)) τ'
          refine ⟨ObjectProperty.homMk
            { app := fun p ↦ (α.hom.app p).down
              naturality := fun {p p'} f ↦ congrArg ULift.down (α.hom.naturality f) }, ?_⟩
          ext m n
          exact congrArg ULift.down (congrArg (fun t ↦ (t.toNatTrans.app m).app n) hα) }
    essSurj :=
      { mem_essImage := fun F ↦ by
          obtain ⟨G, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
            (F := B.postcomp (UniverseLift.{a, b} L)) (F.postcompObj ⟨up, hup⟩)
          refine ⟨⟨G.obj ⋙ down, G.property.comp hdown⟩, ⟨⟨⟨Functor.whiskerRight e.hom.toNatTrans
            ((Functor.whiskeringRight N _ L).obj down), fun m c n ↦ ?_⟩,
            ⟨Functor.whiskerRight e.inv.toNatTrans
              ((Functor.whiskeringRight N _ L).obj down), fun m c n ↦ ?_⟩, ?_, ?_⟩⟩⟩
          · exact congrArg ULift.down (e.hom.comm m c n)
          · exact congrArg ULift.down (e.inv.comm m c n)
          · ext m n
            exact congrArg (fun t ↦ ((t.toNatTrans.app m).app n).down) e.hom_inv_id
          · ext m n
            exact congrArg (fun t ↦ ((t.toNatTrans.app m).app n).down) e.inv_hom_id } }

/-- A relative tensor product has its universal property for test categories in its own
universes. -/
theorem BalancedFunctor.IsRelativeTensor.postcomp_isEquivalence [Abelian P] [Linear k P]
    {B : BalancedFunctor k C M N P} (hB : B.IsRelativeTensor) (L : Type u) [Category.{v} L]
    [Abelian L] [Linear k L] : (B.postcomp L).IsEquivalence :=
  B.postcomp_isEquivalence_of_universeLift L
    (hB (UniverseLift.{max u₂ u₃ v, max v₂ v₃} L))

end Canon
