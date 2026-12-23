import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.TestCategories
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Extension
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.BalancedUnique

/-!
# Equivalences from pure tensors

A cocontinuous linear functor between balanced Deligne–Kelly products of the same module
categories that matches pure tensors and balancings is an equivalence.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u₁ u₂ u₃ u

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N]
  {P L : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [Category.{v} L] [Preadditive L] [Linear k L]

/-- A cocontinuous linear functor carrying one balanced Deligne–Kelly product to another,
compatibly with the balancings, is an equivalence; the two left actions may be given differently. -/
theorem BalancedFunctor.isEquivalence_of_pureIso {i₂ : MonoidalLeftAction A N}
    [i₁ : MonoidalLeftAction A N] (e : i₁ = i₂)
    {B₁ : BalancedFunctor k A M N P}
    {B₂ : @BalancedFunctor k _ A _ _ M _ _ _ _ N _ _ _ i₂ L _ _ _}
    (h₁ : B₁.IsBalancedDeligneKellyProduct)
    (h₂ : @BalancedFunctor.IsBalancedDeligneKellyProduct k _ A _ _ M _ _ _ _ N _ _ _ i₂ L
      _ _ _ B₂)
    (K : P ⥤ L) (hK : IsCocontinuousLinear k K)
    {F : M ⥤ N ⥤ L}
    (hF : (@BalancedFunctor.toFunctor k _ A _ _ M _ _ _ _ N _ _ _ i₂ L _ _ _ B₂) = F)
    (φ : ∀ m n, K.obj ((B₁.toFunctor.obj m).obj n) ≅ (F.obj m).obj n)
    (hφ₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N), K.map ((B₁.toFunctor.map f).app n) ≫ (φ m' n).hom =
      (φ m n).hom ≫ (F.map f).app n)
    (hφ₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n'), K.map ((B₁.toFunctor.obj m).map g) ≫ (φ m n').hom =
      (φ m n).hom ≫ (F.obj m).map g)
    (b : ∀ m a n, (F.obj (m ⊙ᵣ a)).obj n ⟶ (F.obj m).obj (a ⊙ₗ n))
    (hb : ∀ m a n, HEq (b m a n) (@BalancedFunctor.balance k _ A _ _ M _ _ _ _ N _ _ _ i₂ L _ _ _ B₂
      m a n).hom)
    (hbal : ∀ m a n,
      K.map (B₁.balance m a n).hom ≫ (φ m (a ⊙ₗ n)).hom = (φ (m ⊙ᵣ a) n).hom ≫ b m a n) :
    K.IsEquivalence := by
  subst e hF
  obtain ⟨E, hE, ⟨j⟩⟩ := h₁.exists_equivalence h₂
  have := h₂.isLocallyPresentable
  have := h₂.isEquivalence_small (L := L)
  let j' (m : M) (n : N) : E.functor.obj ((B₁.toFunctor.obj m).obj n) ≅
      (B₂.toFunctor.obj m).obj n :=
    { hom := (j.hom.toNatTrans.app m).app n
      inv := (j.inv.toNatTrans.app m).app n
      hom_inv_id := congrArg (fun t ↦ (BalancedTransformation.toNatTrans t |>.app m).app n)
        j.hom_inv_id
      inv_hom_id := congrArg (fun t ↦ (BalancedTransformation.toNatTrans t |>.app m).app n)
        j.inv_hom_id }
  obtain ⟨η, -⟩ := h₁.exists_natIso hK hE (fun m n ↦ (φ m n ≪≫ (j' m n).symm).hom)
    (fun {m m'} f n ↦ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hφ₁ f n))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (congr_app (j.inv.toNatTrans.naturality f) n)).trans (Category.assoc _ _ _).symm)))
    (fun m {n n'} g ↦ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hφ₂ m g))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        ((j.inv.toNatTrans.app m).naturality g)).trans (Category.assoc _ _ _).symm)))
    (fun m a n ↦ ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) ((hbal m a n).trans (congrArg (_ ≫ ·) (eq_of_heq (hb m a n)))))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (j.inv.comm m a n)).trans
        (Category.assoc _ _ _).symm)))
    fun m n ↦ inferInstance
  exact Functor.isEquivalence_of_iso η.symm

end Canon
