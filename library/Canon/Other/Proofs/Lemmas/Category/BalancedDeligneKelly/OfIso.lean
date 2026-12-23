import Canon.Other.Proofs.Category.DeligneKellyProduct

/-!
# Balanced Deligne–Kelly products and isomorphisms of balanced functors

A balanced functor isomorphic to a balanced Deligne–Kelly product, and cocontinuous in each
variable, is one.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u u₁ u₂ u₃

namespace BalancedFunctor

variable {k : Type w} [CommRing k] {B : Type u₁} [Category.{v} B] [MonoidalCategory B]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A balanced Deligne–Kelly product is one up to isomorphism of balanced functors. -/
theorem IsBalancedDeligneKellyProduct.of_iso {F F' : BalancedFunctor k B M N P}
    (h : F.IsBalancedDeligneKellyProduct) (e : F ≅ F')
    (h' : IsCocontinuousBilinear k F'.toFunctor) : F'.IsBalancedDeligneKellyProduct where
  isLocallyPresentable := h.isLocallyPresentable
  isCocontinuousBilinear := h'
  isEquivalence L _ _ _ _ := by
    let t {A A' : BalancedFunctor k B M N P} (f : A ⟶ A') (G : CocontinuousLinearFunctor k P L) :
        A.postcompObj ⟨G.obj, G.property.isRightExactLinear⟩ ⟶
          A'.postcompObj ⟨G.obj, G.property.isRightExactLinear⟩ :=
      { toNatTrans := Functor.whiskerRight f.toNatTrans ((Functor.whiskeringRight N P L).obj G.obj)
        comm := fun m c n => by
          change G.obj.map _ ≫ G.obj.map _ = G.obj.map _ ≫ G.obj.map _
          rw [← Functor.map_comp, ← Functor.map_comp, f.comm] }
    have := h.isEquivalence L
    refine Functor.isEquivalence_of_iso (F := cocontinuousPostcomp h.isCocontinuousBilinear L)
      (NatIso.ofComponents (fun G => ObjectProperty.isoMk _
        { hom := t e.hom G
          inv := t e.inv G
          hom_inv_id := ?_
          inv_hom_id := ?_ }) fun {G G'} f => ?_)
    · ext m n
      exact (G.obj.map_comp _ _).symm.trans
        ((congrArg G.obj.map congr((($(e.hom_inv_id)).toNatTrans.app m).app n)).trans
          (G.obj.map_id _))
    · ext m n
      exact (G.obj.map_comp _ _).symm.trans
        ((congrArg G.obj.map congr((($(e.inv_hom_id)).toNatTrans.app m).app n)).trans
          (G.obj.map_id _))
    · apply ObjectProperty.hom_ext
      ext m n
      exact (f.hom.naturality _).symm

end BalancedFunctor

end Canon
