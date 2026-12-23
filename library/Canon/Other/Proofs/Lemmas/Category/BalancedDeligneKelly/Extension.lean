import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.TestCategories

/-!
# Functors out of a balanced Deligne–Kelly product

A balanced Deligne–Kelly product `P` of `M` and `N` is handled through its universal property:
natural transformations between cocontinuous linear functors out of `P` are determined by, and can
be prescribed on, the pure tensors, and a balanced functor cocontinuous in each variable extends
to a cocontinuous linear functor on `P`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u₁ u₂ u₃ u u'

namespace BalancedFunctor.IsBalancedDeligneKellyProduct

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u'} [Category.{v} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{v} L]
  [Small.{max u (v + 1)} L]
  {B : BalancedFunctor k A M N P} (hB : B.IsBalancedDeligneKellyProduct)

include hB

/-- Natural transformations of cocontinuous linear functors out of a balanced Deligne–Kelly
product agree as soon as they agree on the pure tensors. -/
theorem natTrans_ext {F G : P ⥤ L} (hF : IsCocontinuousLinear k F) (hG : IsCocontinuousLinear k G)
    {α β : F ⟶ G} (h : ∀ m n, α.app ((B.toFunctor.obj m).obj n) =
      β.app ((B.toFunctor.obj m).obj n)) : α = β := by
  have := hB.isEquivalence_small L
  let a : (⟨F, hF⟩ : CocontinuousLinearFunctor k P L) ⟶ ⟨G, hG⟩ := ObjectProperty.homMk α
  let b : (⟨F, hF⟩ : CocontinuousLinearFunctor k P L) ⟶ ⟨G, hG⟩ := ObjectProperty.homMk β
  have hab : a = b :=
    (cocontinuousPostcomp hB.isCocontinuousBilinear L).map_injective (by ext m n; exact h m n)
  exact congrArg (fun t => t.hom) hab

/-- Natural families on a balanced Deligne–Kelly product agree as soon as they agree on the pure
tensors. -/
theorem hom_ext {F G : P ⥤ L} (hF : IsCocontinuousLinear k F) (hG : IsCocontinuousLinear k G)
    (f g : ∀ p, F.obj p ⟶ G.obj p)
    (hf : ∀ {p p'} (u : p ⟶ p'), F.map u ≫ f p' = f p ≫ G.map u)
    (hg : ∀ {p p'} (u : p ⟶ p'), F.map u ≫ g p' = g p ≫ G.map u)
    (h : ∀ m n, f ((B.toFunctor.obj m).obj n) = g ((B.toFunctor.obj m).obj n)) (p : P) :
    f p = g p :=
  congr_app (hB.natTrans_ext hF hG (α := { app := f, naturality := fun _ _ u => hf u })
    (β := { app := g, naturality := fun _ _ u => hg u }) h) p

variable {F G : P ⥤ L} (hF : IsCocontinuousLinear k F) (hG : IsCocontinuousLinear k G)
  (φ : ∀ m n, F.obj ((B.toFunctor.obj m).obj n) ⟶ G.obj ((B.toFunctor.obj m).obj n))
  (h₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N), F.map ((B.toFunctor.map f).app n) ≫ φ m' n =
    φ m n ≫ G.map ((B.toFunctor.map f).app n))
  (h₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n'), F.map ((B.toFunctor.obj m).map g) ≫ φ m n' =
    φ m n ≫ G.map ((B.toFunctor.obj m).map g))
  (h₃ : ∀ m a n, F.map (B.balance m a n).hom ≫ φ m (a ⊙ₗ n) =
    φ (m ⊙ᵣ a) n ≫ G.map (B.balance m a n).hom)

include hF hG h₁ h₂ h₃

/-- A natural family on the pure tensors that commutes with the balancing extends to a natural
transformation of cocontinuous linear functors out of a balanced Deligne–Kelly product. -/
theorem exists_natTrans :
    ∃ α : F ⟶ G, ∀ m n, α.app ((B.toFunctor.obj m).obj n) = φ m n := by
  have := hB.isEquivalence_small L
  let Q := cocontinuousPostcomp hB.isCocontinuousBilinear L
  let t : Q.obj ⟨F, hF⟩ ⟶ Q.obj ⟨G, hG⟩ := ObjectProperty.homMk
    { toNatTrans :=
        { app := fun m => { app := φ m, naturality := fun _ _ g => h₂ m g }
          naturality := fun _ _ f => NatTrans.ext (funext fun n => h₁ f n) }
      comm := h₃ }
  refine ⟨(Q.preimage t).hom, fun m n => ?_⟩
  exact congrArg (fun s => (BalancedTransformation.toNatTrans s.hom).app m |>.app n)
    (Q.map_preimage t)

/-- A natural family of isomorphisms on the pure tensors that commutes with the balancing extends
to a natural isomorphism of cocontinuous linear functors out of a balanced Deligne–Kelly
product. -/
theorem exists_natIso (hφ : ∀ m n, IsIso (φ m n)) :
    ∃ α : F ≅ G, ∀ m n, α.hom.app ((B.toFunctor.obj m).obj n) = φ m n := by
  obtain ⟨α, hα⟩ := hB.exists_natTrans hF hG φ h₁ h₂ h₃
  obtain ⟨β, hβ⟩ := hB.exists_natTrans hG hF (fun m n => inv (φ m n))
    (fun {m m'} f n => by
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]; exact (h₁ f n).symm)
    (fun m {n n'} g => by
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]; exact (h₂ m g).symm)
    (fun m a n => by
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]; exact (h₃ m a n).symm)
  refine ⟨⟨α, β, hB.natTrans_ext hF hF fun m n => ?_, hB.natTrans_ext hG hG fun m n => ?_⟩, hα⟩
  · simp [hα, hβ]
  · simp [hα, hβ]

omit h₁ h₂ h₃ hF hG

/-- A balanced functor cocontinuous in each variable extends to a cocontinuous linear functor on a
balanced Deligne–Kelly product, with an isomorphism on the pure tensors that is natural and
commutes with the balancings. -/
theorem exists_extension (T : BalancedFunctor k A M N L)
    (hT : IsCocontinuousBilinear k T.toFunctor) :
    ∃ (H : P ⥤ L) (_ : IsCocontinuousLinear k H)
      (i : ∀ m n, H.obj ((B.toFunctor.obj m).obj n) ≅ (T.toFunctor.obj m).obj n),
      (∀ {m m' : M} (f : m ⟶ m') (n : N), H.map ((B.toFunctor.map f).app n) ≫ (i m' n).hom =
        (i m n).hom ≫ (T.toFunctor.map f).app n) ∧
      (∀ (m : M) {n n' : N} (g : n ⟶ n'), H.map ((B.toFunctor.obj m).map g) ≫ (i m n').hom =
        (i m n).hom ≫ (T.toFunctor.obj m).map g) ∧
      ∀ m a n, H.map (B.balance m a n).hom ≫ (i m (a ⊙ₗ n)).hom =
        (i (m ⊙ᵣ a) n).hom ≫ (T.balance m a n).hom := by
  have := hB.isEquivalence_small L
  let Q := cocontinuousPostcomp hB.isCocontinuousBilinear L
  let ι := (ObjectProperty.ι _).mapIso (Q.objObjPreimageIso ⟨T, hT⟩)
  exact ⟨(Q.objPreimage ⟨T, hT⟩).obj, (Q.objPreimage ⟨T, hT⟩).property,
    fun m n =>
      { hom := ((BalancedTransformation.toNatTrans ι.hom).app m).app n
        inv := ((BalancedTransformation.toNatTrans ι.inv).app m).app n
        hom_inv_id :=
          congrArg (fun t => ((BalancedTransformation.toNatTrans t).app m).app n) ι.hom_inv_id
        inv_hom_id :=
          congrArg (fun t => ((BalancedTransformation.toNatTrans t).app m).app n) ι.inv_hom_id },
    fun f n => congr_app ((BalancedTransformation.toNatTrans ι.hom).naturality f) n,
    fun m _ _ g => ((BalancedTransformation.toNatTrans ι.hom).app m).naturality g,
    ι.hom.comm⟩

end BalancedFunctor.IsBalancedDeligneKellyProduct

end Canon
