import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Extension

/-!
# Bifunctors out of a balanced Deligne–Kelly product

Natural transformations of bifunctors on `P` and `Q` that are cocontinuous linear in the variable
of a balanced Deligne–Kelly product `P` are determined by, and can be prescribed on, the pure
tensors in that variable. Applied twice, this handles bifunctors out of two balanced products.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u₁ u₂ u₃ u₄ u

namespace BalancedFunctor.IsBalancedDeligneKellyProduct

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {Q : Type u₄} [Category.{v} Q]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{v} L]
  {B : BalancedFunctor k A M N P} (hB : B.IsBalancedDeligneKellyProduct)
  {Φ Ψ : P ⥤ Q ⥤ L} (hΦ : ∀ q, IsCocontinuousLinear k (Φ.flip.obj q))
  (hΨ : ∀ q, IsCocontinuousLinear k (Ψ.flip.obj q))

include hB hΦ hΨ

/-- Transformations of bifunctors agree as soon as they agree on the pure tensors in the variable
of the balanced Deligne–Kelly product. -/
theorem natTrans_ext₂ {α β : Φ ⟶ Ψ}
    (h : ∀ m n, α.app ((B.toFunctor.obj m).obj n) = β.app ((B.toFunctor.obj m).obj n)) : α = β := by
  ext p q
  exact congr_app (hB.natTrans_ext (hΦ q) (hΨ q) (α := ((flipFunctor P Q L).map α).app q)
    (β := ((flipFunctor P Q L).map β).app q) fun m n ↦ congr_app (h m n) q) p

/-- Families of morphisms natural in both variables agree as soon as they agree on the pure
tensors in the variable of the balanced Deligne–Kelly product. -/
theorem hom_ext₂ (f g : ∀ p q, (Φ.obj p).obj q ⟶ (Ψ.obj p).obj q)
    (hf : ∀ {p p'} (u : p ⟶ p') q, (Φ.map u).app q ≫ f p' q = f p q ≫ (Ψ.map u).app q)
    (hg : ∀ {p p'} (u : p ⟶ p') q, (Φ.map u).app q ≫ g p' q = g p q ≫ (Ψ.map u).app q)
    (h : ∀ m n q, f ((B.toFunctor.obj m).obj n) q = g ((B.toFunctor.obj m).obj n) q) (p : P)
    (q : Q) : f p q = g p q :=
  hB.hom_ext (hΦ q) (hΨ q) (fun p ↦ f p q) (fun p ↦ g p q) (fun u ↦ hf u q) (fun u ↦ hg u q)
    (fun m n ↦ h m n q) p

variable (φ : ∀ m n, Φ.obj ((B.toFunctor.obj m).obj n) ⟶ Ψ.obj ((B.toFunctor.obj m).obj n))
  (h₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N), Φ.map ((B.toFunctor.map f).app n) ≫ φ m' n =
    φ m n ≫ Ψ.map ((B.toFunctor.map f).app n))
  (h₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n'), Φ.map ((B.toFunctor.obj m).map g) ≫ φ m n' =
    φ m n ≫ Ψ.map ((B.toFunctor.obj m).map g))
  (h₃ : ∀ m a n, Φ.map (B.balance m a n).hom ≫ φ m (a ⊙ₗ n) =
    φ (m ⊙ᵣ a) n ≫ Ψ.map (B.balance m a n).hom)

include h₁ h₂ h₃

/-- A natural family of transformations on the pure tensors that commutes with the balancing
extends to a transformation of bifunctors. -/
theorem exists_natTrans₂ :
    ∃ α : Φ ⟶ Ψ, ∀ m n, α.app ((B.toFunctor.obj m).obj n) = φ m n := by
  choose α hα using fun q ↦ hB.exists_natTrans (hΦ q) (hΨ q) (fun m n ↦ (φ m n).app q)
    (fun f n ↦ congr_app (h₁ f n) q) (fun m _ _ g ↦ congr_app (h₂ m g) q)
    (fun m a n ↦ congr_app (h₃ m a n) q)
  have hα' : ∀ {q q' : Q} (u : q ⟶ q') p,
      (Φ.obj p).map u ≫ (α q').app p = (α q).app p ≫ (Ψ.obj p).map u := fun {q q'} u ↦
    congr_app (hB.natTrans_ext (hΦ q) (hΨ q') (α := Φ.flip.map u ≫ α q')
      (β := α q ≫ Ψ.flip.map u) fun m n ↦ by simp [hα])
  exact ⟨{ app := fun p ↦ { app := fun q ↦ (α q).app p, naturality := fun _ _ u ↦ hα' u p }
           naturality := fun _ _ f ↦ NatTrans.ext (funext fun q ↦ (α q).naturality f) },
    fun m n ↦ NatTrans.ext (funext fun q ↦ hα q m n)⟩

/-- A natural family of isomorphisms on the pure tensors that commutes with the balancing extends
to an isomorphism of bifunctors. -/
theorem exists_natIso₂ (hφ : ∀ m n, IsIso (φ m n)) :
    ∃ α : Φ ≅ Ψ, ∀ m n, α.hom.app ((B.toFunctor.obj m).obj n) = φ m n := by
  obtain ⟨α, hα⟩ := hB.exists_natTrans₂ hΦ hΨ φ h₁ h₂ h₃
  obtain ⟨β, hβ⟩ := hB.exists_natTrans₂ hΨ hΦ (fun m n ↦ inv (φ m n))
    (fun {m m'} f n ↦ by
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]; exact (h₁ f n).symm)
    (fun m {n n'} g ↦ by
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]; exact (h₂ m g).symm)
    (fun m a n ↦ by
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]; exact (h₃ m a n).symm)
  exact ⟨⟨α, β, hB.natTrans_ext₂ hΦ hΦ fun m n ↦ by simp [hα, hβ],
    hB.natTrans_ext₂ hΨ hΨ fun m n ↦ by simp [hα, hβ]⟩, hα⟩

end BalancedFunctor.IsBalancedDeligneKellyProduct

end Canon
