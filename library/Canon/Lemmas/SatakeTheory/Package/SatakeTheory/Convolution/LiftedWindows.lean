import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphClassCategory
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothAssociatorSystem
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Convolution.ProductComposites

/-!
# Universal classes of lifted windows

Let windows be lifted to quasi-coherent modules on smooth varieties with associative
multiplications, such that the images of the products of two lifts are bounded, those of the
cohomology along two multiplications too, and every pair of windows has a universal family among
those graded by codimension. Then the pairing of the windows by these families has universal
classes.

## Main results

* `SatakeTheory.nonempty_universal_of_bounds`
-/

noncomputable section

universe u v'' u''

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsSatake SatakePackage.LanglandsSatake
  LanglandsSatake.PullbackSystem

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k]

/-- The associativity of products of spaces is invertible. -/
theorem isIso_assocV_left (P Q R : SmoothSpace k) :
    IsIso ((smoothAssociatorSystem k).assocV P Q R).map.left :=
  inferInstanceAs (IsIso (Limits.prod.associator P.toOver Q.toOver R.toOver).hom.left)

variable {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] {O : ℕ → ℕ → SmoothSpace k}
  {L : ∀ a b, S a b ⥤ (O a b).Modules}
  {μ : ∀ a b c, ((smoothExternalSystem k).tensor.obj (O b c)).obj (O a b) ⟶ O a c} {d : ℕ → ℕ}
  [IsAlgClosed k] [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  [∀ T : Over (Spec (CommRingCat.of k)),
    (DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf T))).IsLeftAdjoint]

/-- **Universal classes of lifted windows from bounds.** -/
theorem nonempty_universal_of_bounds [∀ a b, HasZeroObject (S a b)]
    [∀ a b, HasZeroMorphisms (S a b)] [∀ a b, (L a b).PreservesZeroMorphisms]
    (hpent : (smoothAssociatorSystem k).IsPentagon)
    (hO : ∀ a b, smoothSeparated k (O a b).toOver)
    (hL : ∀ a b X, isQuasicoherentDModule (O a b).toOver ((L a b).obj X))
    (hS : ∀ a b, ¬a ≤ b → ∀ X : S a b, IsZero ((L a b).obj X))
    (heven : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → ∀ (Z : S a c) (X : S b c) (Y : S a b),
      AreEvenAlong (μ a b c) (d b) ((L a c).obj Z)
        ((((smoothExternalSystem k).ext (O b c) (O a b)).obj ((L b c).obj X)).obj
          ((L a b).obj Y)))
    (heven₃ : ∀ {a b c e : ℕ}, a ≤ b → b ≤ c → c ≤ e → ∀ (Z : S a e) (A : S c e) (B : S b c)
      (C : S a b), AreEvenAlong
        ((smoothExternalSystem k).tmap (μ b c e) (𝟙 (O a b)) ≫ μ a b e) (d c + d b)
        ((L a e).obj Z) ((((smoothExternalSystem k).ext _ (O a b)).obj
          ((((smoothExternalSystem k).ext (O c e) (O b c)).obj ((L c e).obj A)).obj
            ((L b c).obj B))).obj ((L a b).obj C)))
    (hμ : ∀ a b c e, (smoothAssociatorSystem k).assocV (O c e) (O b c) (O a b) ≫
        (smoothExternalSystem k).tmap (𝟙 (O c e)) (μ a b c) ≫ μ a c e =
      (smoothExternalSystem k).tmap (μ b c e) (𝟙 (O a b)) ≫ μ a b e)
    (huniv : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → ∀ (X : S b c) (Y : S a b),
      ∃ T ψ, IsUniversalFamily L μ (codimensionKinds O L μ d) X Y T ψ)
    (hrep : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → ∀ (X : S b c) (Y : S a b) (T : S a c) (ψ),
      IsUniversalFamily L μ (codimensionKinds O L μ d) X Y T ψ → IsUniversalAlong (μ a b c) (d b) ψ)
    (hb : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → ∀ (X : S b c) (Y : S a b), IsBoundedImage (μ a b c)
      ((((smoothExternalSystem k).ext (O b c) (O a b)).obj ((L b c).obj X)).obj ((L a b).obj Y))
      (d b))
    (hr : ∀ {a b c e : ℕ}, a ≤ b → b ≤ c → c ≤ e → ∀ (A : S c e) (B : S b c) (C : S a b),
      IsBoundedComposite ((smoothExternalSystem k).tmap (μ b c e) (𝟙 (O a b))) (μ a b e)
        ((((smoothExternalSystem k).ext _ (O a b)).obj
          ((((smoothExternalSystem k).ext (O c e) (O b c)).obj ((L c e).obj A)).obj
            ((L b c).obj B))).obj ((L a b).obj C)) (d b))
    (hl : ∀ {a b c e : ℕ}, a ≤ b → b ≤ c → c ≤ e → ∀ (A : S c e) (B : S b c) (C : S a b),
      IsBoundedComposite ((smoothExternalSystem k).tmap (𝟙 (O c e)) (μ a b c)) (μ a c e)
        ((((smoothExternalSystem k).ext (O c e) _).obj ((L c e).obj A)).obj
          ((((smoothExternalSystem k).ext (O b c) (O a b)).obj ((L b c).obj B)).obj
            ((L a b).obj C))) (d c))
    (ht : ∀ {a b c e e' : ℕ}, a ≤ b → b ≤ c → c ≤ e → e ≤ e' → ∀ (A : S e e') (B : S c e)
      (C : S b c) (D : S a b),
      IsBoundedComposite ((smoothExternalSystem k).tmap
          (𝟙 (((smoothExternalSystem k).tensor.obj (O e e')).obj (O c e))) (μ a b c))
        ((smoothExternalSystem k).tmap (μ c e e') (𝟙 (O a c)) ≫ μ a c e')
        ((((smoothExternalSystem k).ext _ _).obj
          ((((smoothExternalSystem k).ext (O e e') (O c e)).obj ((L e e').obj A)).obj
            ((L c e).obj B))).obj
          ((((smoothExternalSystem k).ext (O b c) (O a b)).obj ((L b c).obj C)).obj
            ((L a b).obj D))) (d e + d c)) :
    Nonempty
      (codimensionClassCategory O L μ d (smoothAssociatorSystem k) hpent).pairing.Universal := by
  have hLL : ∀ {a b a' b'} (X : S a b) (Y : S a' b'), isQuasicoherentDModule
      (((smoothExternalSystem k).tensor.obj (O a b)).obj (O a' b')).toOver
        ((((smoothExternalSystem k).ext (O a b) (O a' b')).obj ((L a b).obj X)).obj
          ((L a' b').obj Y)) :=
    fun {a b a' b'} X Y => isQuasicoherentDModule_externalProduct (O a b).toOver (O a' b').toOver
      (hL a b X) (hL a' b' Y)
  refine nonempty_universal_of_squares (N := smoothAssociatorSystem k) (O := O) (L := L) (μ := μ)
    (K := codimensionKinds O L μ d) (hpent := hpent)
    (hpre := gradedPre_mem_codimensionKinds O L μ d)
    (hpost := gradedPost_mem_codimensionKinds O L μ d)
    (K' := fun {a b c} Z X Y => codimensionFamilies (μ a b c) (d b) ((L a c).obj Z)
      ((((smoothExternalSystem k).ext (O b c) (O a b)).obj ((L b c).obj X)).obj
        ((L a b).obj Y))) (fun Z X Y => rfl) hS
    (fun {a b c} Z X Y => exists_mem_codimensionFamilies (μ a b c) (d b) _ _) heven huniv hμ
    (fun {a b c e} Z A B C => codimensionFamilies
      ((smoothExternalSystem k).tmap (μ b c e) (𝟙 (O a b)) ≫ μ a b e) (d c + d b) ((L a e).obj Z)
      ((((smoothExternalSystem k).ext _ (O a b)).obj
        ((((smoothExternalSystem k).ext (O c e) (O b c)).obj ((L c e).obj A)).obj
          ((L b c).obj B))).obj ((L a b).obj C))) ?_ ?_ ?_
  · intro a b c e hab hbc hce A B C T ψ hψ hu Z
    exact bijOn_comp_productHomRight (smoothSeparated_tensor (hO c e) (hO b c)) (hO b e) (hO a b)
      (μ b c e) (hLL A B) (hb hbc hce A B) hψ (hrep hbc hce A B T ψ hu) (μ a b e) (hL a b C)
      (hr hab hbc hce A B C) (heven hab (hbc.trans hce) Z T C)
  · intro a b c e hab hbc hce A B C T ψ hψ hu Z
    have := isIso_assocV_left (O c e) (O b c) (O a b)
    have := isIso_assocM ((L c e).obj A) ((L b c).obj B) ((L a b).obj C)
    exact bijOn_comp_productHomLeft (smoothSeparated_tensor (hO b c) (hO a b)) (hO a c)
      (hO c e) (μ a b c) (hLL B C) (hb hab hbc B C) hψ (hrep hab hbc B C T ψ hu) (μ a c e)
      ((smoothAssociatorSystem k).assocV (O c e) (O b c) (O a b)) (hμ a b c e) (hL c e A)
      ((smoothAssociatorSystem k).assocM ((L c e).obj A) ((L b c).obj B) ((L a b).obj C))
      (hl hab hbc hce A B C) (heven (hab.trans hbc) hce Z A T) (Nat.add_comm _ _)
  · intro a b c e e' hab hbc hce hee A B C D T ψ hψ hu Z
    have := isIso_assocV_left (((smoothExternalSystem k).tensor.obj (O e e')).obj (O c e))
      (O b c) (O a b)
    have := isIso_assocM ((((smoothExternalSystem k).ext (O e e') (O c e)).obj
      ((L e e').obj A)).obj ((L c e).obj B)) ((L b c).obj C) ((L a b).obj D)
    exact (bijOn_comp_productHomLeft (smoothSeparated_tensor (hO b c) (hO a b)) (hO a c)
      (smoothSeparated_tensor (hO e e') (hO c e)) (μ a b c) (hLL C D) (hb hab hbc C D) hψ
      (hrep hab hbc C D T ψ hu) ((smoothExternalSystem k).tmap (μ c e e') (𝟙 (O a c)) ≫ μ a c e')
      ((smoothAssociatorSystem k).assocV
        (((smoothExternalSystem k).tensor.obj (O e e')).obj (O c e)) (O b c) (O a b))
      rfl (hLL A B) ((smoothAssociatorSystem k).assocM _ ((L b c).obj C) ((L a b).obj D))
      (ht hab hbc hce hee A B C D) (heven₃ (hab.trans hbc) hce hee Z A B T) rfl).injOn

end SatakePackage.SatakeTheory

end
