import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Extension
import Canon.Other.Proofs.Lemmas.Category.BalancedVectorSpaces
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Extension
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.VectBalanced

/-!
# Products balanced over vector spaces

For cocontinuous actions of vector spaces every bifunctor cocontinuous in each variable has a
balancing, and every transformation respects it. So a balanced Deligne–Kelly product over vector
spaces is a Deligne–Kelly product.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.2.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction

namespace Canon

universe u u₁ u₂ u₃

variable {k : Type u} [Field k]
  {M : Type u₁} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction (ModuleCat.{u} k) M]
  {N : Type u₂} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (ModuleCat.{u} k) N]
  (hM : ∀ m : M, IsCocontinuousLinear k (MonoidalRightAction.actionLeft (ModuleCat.{u} k) m))
  (hN : ∀ n : N, IsCocontinuousLinear k (MonoidalLeftAction.actionRight (ModuleCat.{u} k) n))

include hM hN

/-- Over vector spaces every bifunctor cocontinuous in each variable has a balancing. -/
theorem BalancedFunctor.exists_of_moduleCat {L : Type u₃} [Category.{u} L] [Preadditive L]
    [Linear k L] (B : M ⥤ N ⥤ L) (hB : IsCocontinuousBilinear k B) :
    ∃ F : BalancedFunctor k (ModuleCat.{u} k) M N L, F.toFunctor = B := by
  let S : M → N → ModuleCat.{u} k ⥤ L := fun m n ↦
    MonoidalRightAction.actionLeft (ModuleCat.{u} k) m ⋙ B.flip.obj n
  let T : M → N → ModuleCat.{u} k ⥤ L := fun m n ↦
    MonoidalLeftAction.actionRight (ModuleCat.{u} k) n ⋙ B.obj m
  have hS : ∀ m n, IsCocontinuousLinear k (S m n) := fun m n ↦
    (hM m).comp (hB.cocontinuousLinear_right n)
  have hT : ∀ m n, IsCocontinuousLinear k (T m n) := fun m n ↦
    (hN n).comp (hB.cocontinuousLinear_left m)
  let f : ∀ m n, (S m n).obj (ModuleCat.of k k) ≅ (T m n).obj (ModuleCat.of k k) := fun m n ↦
    (B.mapIso (ρᵣ m)).app n ≪≫ (B.obj m).mapIso (λₗ n).symm
  let bal : ∀ m n, S m n ≅ T m n := fun m n ↦
    CocontinuousModule.extendIso (hS m n) (hT m n) (f m n)
  have det : ∀ {G : ModuleCat.{u} k ⥤ L}, IsCocontinuousLinear k G → ∀ {c : ModuleCat.{u} k}
      {Y : L} {p q : G.obj c ⟶ Y},
      (∀ t : 𝟙_ (ModuleCat.{u} k) ⟶ c, G.map t ≫ p = G.map t ≫ q) → p = q :=
    fun {G} hG {c Y p q} h ↦ Cofan.IsColimit.hom_ext
      (CocontinuousModule.isColimitMapPoint hG c (Module.Basis.ofVectorSpace k c)) _ _
        fun i ↦ h _
  exact exists_of_detecting B (fun m ↦ (hB.cocontinuousLinear_left m).isRightExactLinear)
    (fun n ↦ (hB.cocontinuousLinear_right n).isRightExactLinear)
    (fun m n c ↦ (bal m n).app c) (fun m n _ _ g ↦ (bal m n).hom.naturality g)
    (fun m n ↦ CocontinuousModule.extend_app_line (hS m n) (hT m n) (f m n).hom)
    (fun {m n c Y p q} h ↦ det (hS m n) h)
    fun {m n c c' Y p q} h ↦ det
      (G := tensorRight c' ⋙ S m n)
      (((CocontinuousModule.isCocontinuousBilinear_tensor k).cocontinuousLinear_right c').comp
        (hS m n)) h

/-- A balanced Deligne–Kelly product over vector spaces is a Deligne–Kelly product. -/
theorem BalancedFunctor.IsBalancedDeligneKellyProduct.isDeligneKellyProduct {P : Type u₃}
    [Category.{u} P] [Preadditive P] [Linear k P]
    {B : BalancedFunctor k (ModuleCat.{u} k) M N P} (hB : B.IsBalancedDeligneKellyProduct) :
    IsDeligneKellyProduct k B.toFunctor where
  isLocallyPresentable := hB.isLocallyPresentable
  isCocontinuousBilinear := hB.isCocontinuousBilinear
  isEquivalence L _ _ _ _ := by
    let Q := (hB.isCocontinuousBilinear.postcomp k L)
    refine
      { faithful := ⟨fun {G G'} a b h ↦ ?_⟩
        full := ⟨fun {G G'} τ ↦ ?_⟩
        essSurj := ⟨fun F ↦ ?_⟩ }
    · exact CoreHom.ext (Iso.ext (ObjectProperty.hom_ext _ (hB.natTrans_ext G.of.property
        G'.of.property fun m n ↦ congr_app (congr_app
          (congrArg (fun z ↦ z.iso.hom.hom) h) m) n)))
    · obtain ⟨η, hη⟩ := hB.exists_natIso G.of.property G'.of.property
        (fun m n ↦ (τ.iso.hom.hom.app m).app n)
        (fun f n ↦ congr_app (τ.iso.hom.hom.naturality f) n)
        (fun m _ _ g ↦ (τ.iso.hom.hom.app m).naturality g)
        (fun m a n ↦ comm_moduleCat hM
          (F := B.postcompObj ⟨G.of.obj, G.of.property.isRightExactLinear⟩)
          (G := B.postcompObj ⟨G'.of.obj, G'.of.property.isRightExactLinear⟩)
          (hB.isCocontinuousBilinear.comp k G.of.property) τ.iso.hom.hom m a n)
        fun m n ↦ ((((ObjectProperty.ι _).mapIso τ.iso).app m).app n).isIso_hom
      exact ⟨⟨ObjectProperty.isoMk _ η⟩, CoreHom.ext (Iso.ext (ObjectProperty.hom_ext _
        (NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun n ↦ hη m n)))))⟩
    · obtain ⟨T, hT⟩ := exists_of_moduleCat hM hN F.of.obj F.of.property
      obtain ⟨H, hH, i, h₁, h₂, -⟩ := hB.exists_extension T (hT ▸ F.of.property)
      let G : CocontinuousLinearFunctor k P L := ⟨H, hH⟩
      let e : (Q.obj G).obj ≅ T.toFunctor :=
        NatIso.ofComponents (fun m ↦ NatIso.ofComponents (fun n ↦ i m n) fun g ↦ h₂ m g)
          fun f ↦ NatTrans.ext (funext fun n ↦ h₁ f n)
      exact ⟨⟨G⟩, ⟨Groupoid.isoEquivHom _ _ |>.symm
        ⟨ObjectProperty.isoMk _ (e ≪≫ eqToIso hT)⟩⟩⟩

end Canon
