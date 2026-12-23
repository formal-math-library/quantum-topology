import Canon.Lemmas.AlgebraicGeometry.SmoothCriterion
import Canon.Lemmas.AlgebraicGeometry.SmoothLifting
import Canon.Lemmas.StatementNotions.WebsterWilliamson.AlgebraicAction

/-!
# Smooth maps to the quotient of a variety by an algebraic group

Let a group scheme `G` act on a scheme `X` over a field, and let `x` be a point of `X` with values
in an algebra `A` of finite type. The base change of the map from the spectrum of `A` to the
quotient stack along the map from `X` takes `(t, g)` to `g • x t`. The point is smooth over the
quotient stack if and only if this morphism of schemes is smooth.

## Main results

* `WebsterWilliamson.smooth_left_iff`: smooth morphisms, by their points with values in algebras.
* `WebsterWilliamson.QuotientStack.isSmooth_iff_smooth`: smooth maps to a quotient stack.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

open scoped MonObj

noncomputable section

namespace WebsterWilliamson

section Points

variable {k : CommRingCat.{0}} {P X : Over (Spec k)} (f : P ⟶ X)

/-- The infinitesimal criterion for a morphism of schemes over a ring, in terms of their points with
values in algebras. -/
theorem smooth_left_iff [LocallyOfFinitePresentation f.left] [IsSeparated P.hom] :
    Smooth f.left ↔ ∀ (B : CommAlgCat.{0} k) (I : Ideal B), I ^ 2 = ⊥ →
      ∀ (g : (algSpec k).obj (op (.of k (B ⧸ I))) ⟶ P) (h : (algSpec k).obj (op B) ⟶ X),
        g ≫ f = (algSpec k).map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)).op ≫ h →
          ∃ l : (algSpec k).obj (op B) ⟶ P,
            (algSpec k).map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)).op ≫ l = g ∧ l ≫ f = h := by
  have : IsSeparated f.left := by
    have : IsSeparated (f.left ≫ X.hom) := by rwa [Over.w]
    exact .of_comp f.left X.hom
  constructor
  · intro hf B I hI g h hg
    obtain ⟨l, hl, hl'⟩ := Smooth.exists_lift_of_isNilpotent f.left I ⟨2, hI⟩ g.left h.left
      congr(($hg).left)
    have e : l ≫ P.hom = Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
      rw [← Over.w f, ← Category.assoc, hl']
      exact Over.w h
    exact ⟨Over.homMk l e, Over.OverMorphism.ext hl, Over.OverMorphism.ext hl'⟩
  · intro hf
    refine .of_exists_lift f.left fun B _ I hI g h hg ↦ ?_
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (h ≫ X.hom)
    let : Algebra k B := φ.hom.toAlgebra
    have e : g ≫ P.hom = Spec.map (CommRingCat.ofHom (algebraMap k (B ⧸ I))) := by
      rw [← Over.w f, ← Category.assoc, hg, Category.assoc, ← hφ, ← Spec.map_comp]
      rfl
    obtain ⟨l, hl, hl'⟩ := hf (.of k B) I hI (Over.homMk g e) (Over.homMk h hφ.symm)
      (Over.OverMorphism.ext hg)
    exact ⟨l.left, congr(($hl).left), congr(($hl').left)⟩

end Points

namespace QuotientStack

variable {k : Type} [Field k] {S : QuotientStack k} {G X : Over (Spec (.of k))} [GrpObj G]
  [ModObj G X]

/-- **Smooth maps to a quotient stack.** Let `G` and `X` represent the group and the space of a
quotient stack. A point `x` of the space with values in an algebra of finite type is smooth over the
quotient stack if and only if the morphism of schemes that takes `(t, g)` to `g • x t` is smooth. -/
theorem isSmooth_iff_smooth
    (j : ∀ (A : Type) [CommRing A] [Algebra k A],
      S.Group A ≃* ((algSpec (.of k)).obj (op (.of k A)) ⟶ G))
    (i : ∀ (A : Type) [CommRing A] [Algebra k A],
      S.Points A ≃ ((algSpec (.of k)).obj (op (.of k A)) ⟶ X))
    (hj : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
      (g : S.Group A), j B (mapGroup f g) = (algSpec (.of k)).map (CommAlgCat.ofHom f).op ≫ j A g)
    (hi : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
      (x : S.Points A), i B (mapPoint f x) =
        (algSpec (.of k)).map (CommAlgCat.ofHom f).op ≫ i A x)
    (hij : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A) (x : S.Points A),
      i A (g • x) = j A g • i A x)
    [IsSeparated G.hom] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom] {A : Type}
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (x : S.Points A) :
    IsSmooth x ↔ Smooth (snd ((algSpec (.of k)).obj (op (.of k A))) G •
      (fst ((algSpec (.of k)).obj (op (.of k A))) G ≫ i A x)).left := by
  let T := (algSpec (.of k)).obj (op (.of k A))
  let f : T ⊗ G ⟶ X := snd T G • (fst T G ≫ i A x)
  have hA : LocallyOfFiniteType T.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (algebraMap k A))).2 (RingHom.finiteType_algebraMap.2 ‹_›)
  have hT : (T ⊗ G).hom = Limits.pullback.fst T.hom G.hom ≫ T.hom := rfl
  have : LocallyOfFiniteType (T ⊗ G).hom := by
    rw [hT]
    infer_instance
  have : IsSeparated (T ⊗ G).hom := by
    have : IsSeparated T.hom := inferInstanceAs (IsSeparated (Spec.map _))
    rw [hT]
    infer_instance
  have : LocallyOfFiniteType f.left := by
    have : LocallyOfFiniteType (f.left ≫ X.hom) := by rwa [Over.w]
    exact locallyOfFiniteType_of_comp f.left X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have key {B : Type} [CommRing B] [Algebra k B] (a : A →ₐ[k] B) (b : S.Group B) :
      lift ((algSpec (.of k)).map (CommAlgCat.ofHom a).op) (j B b) ≫ f =
        i B (b • mapPoint a x) := by
    rw [hij, hi, ModObj.comp_smul, lift_snd, lift_fst_assoc]
  have key' {B : Type} [CommRing B] [Algebra k B]
      (l : (algSpec (.of k)).obj (op (.of k B)) ⟶ T ⊗ G) : ∃ (a : A →ₐ[k] B) (b : S.Group B),
        l = lift ((algSpec (.of k)).map (CommAlgCat.ofHom a).op) (j B b) := by
    obtain ⟨a, ha⟩ := (algSpec.instFull (R := .of k)).map_surjective (l ≫ fst T G)
    refine ⟨a.unop.hom, (j B).symm (l ≫ snd T G), ?_⟩
    ext1
    · rw [lift_fst]
      exact ha.symm
    · rw [lift_snd, MulEquiv.apply_symm_apply]
  refine Iff.trans ?_ (smooth_left_iff f).symm
  constructor
  · intro h B I hI g y hg
    obtain ⟨a, b, rfl⟩ := key' (B := B ⧸ I) g
    obtain ⟨y, rfl⟩ := (i B).surjective y
    obtain ⟨a', b', rfl, rfl, rfl⟩ := h B I hI y a b ((i (B ⧸ I)).injective
      ((key a b).symm.trans (hg.trans (hi _ y).symm)))
    refine ⟨lift ((algSpec (.of k)).map (CommAlgCat.ofHom a').op) (j B b'), ?_, key a' b'⟩
    rw [comp_lift, hj]
    congr 1
    exact ((algSpec (.of k)).map_comp _ _).symm
  · intro h B _ _ I hI y a b hg
    obtain ⟨l, hl, hl'⟩ := h (.of k B) I hI _ (i B y) ((key a b).trans
      ((congrArg _ hg).trans (hi _ y)))
    obtain ⟨a', b', rfl⟩ := key' (B := B) l
    rw [comp_lift, ← hj, ← Functor.map_comp] at hl
    refine ⟨a', b', ?_, (j (B ⧸ I)).injective ?_, (i B).injective ((key a' b').symm.trans hl')⟩
    · have := (algSpec.instFaithful (R := .of k)).map_injective ((lift_fst _ _).symm.trans
        ((congrArg (· ≫ fst T G) hl).trans (lift_fst _ _)))
      exact congr(($this).unop.hom)
    · exact (lift_snd _ _).symm.trans ((congrArg (· ≫ snd T G) hl).trans (lift_snd _ _))

end QuotientStack

end WebsterWilliamson
