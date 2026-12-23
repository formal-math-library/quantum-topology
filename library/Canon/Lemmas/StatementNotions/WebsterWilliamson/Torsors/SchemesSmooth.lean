import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torsors.SmoothAction
import Mathlib.RingTheory.Etale.Field

/-!
# Smooth maps to the base change of a quotient stack

Let a group scheme `G` act on a scheme `X` over a field `k`, and let `F` be a separable algebraic
extension of `k`. A point `x` of `X` with values in an algebra `A` of finite type over `F` gives a
morphism from the spectrum of `A` to the base change of the quotient stack to `F`. Its base change
to `X` takes `(t, g)` to `g • x t`. The point is smooth over the quotient stack if and only if this
morphism is smooth over the product of `X` with the spectrum of `F`.

## Main definitions

* `WebsterWilliamson.QuotientStack.SchemeAction S G X`: the quotient stack `S` is the quotient of
  the scheme `X` by the group scheme `G`.

## Main results

* `WebsterWilliamson.QuotientStack.isAlgebraic_iff_exists_schemeAction`: a quotient stack is
  algebraic, if it is the quotient of a variety by an affine algebraic group.
* `WebsterWilliamson.QuotientStack.SchemeAction.isSmooth_iff`: smooth maps to the base change.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

open scoped MonObj

noncomputable section

namespace WebsterWilliamson

theorem lift_inj {C : Type*} [Category* C] [CartesianMonoidalCategory C] {T X Y : C} {a a' : T ⟶ X}
    {b b' : T ⟶ Y} : lift a b = lift a' b' ↔ a = a' ∧ b = b' := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h, h'⟩ ↦ by rw [h, h']⟩
  · rw [← lift_fst a b, h, lift_fst]
  · rw [← lift_snd a b, h, lift_snd]

variable {k : Type} [Field k]

variable (k) in
/-- The spectrum of an algebra over a field. -/
abbrev spec (A : Type) [CommRing A] [Algebra k A] : Over (Spec (.of k)) :=
  (algSpec (.of k)).obj (op (.of k A))

section

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra k A] [Algebra k B]
  [Algebra k C]

/-- The morphism of spectra that a map of algebras gives. -/
abbrev specMap (f : A →ₐ[k] B) : spec k B ⟶ spec k A :=
  (algSpec (.of k)).map (CommAlgCat.ofHom f).op

theorem specMap_comp (f : A →ₐ[k] B) (g : B →ₐ[k] C) :
    specMap (g.comp f) = specMap g ≫ specMap f :=
  (algSpec (.of k)).map_comp (CommAlgCat.ofHom g).op (CommAlgCat.ofHom f).op

theorem specMap_injective : Function.Injective (specMap : (A →ₐ[k] B) → (spec k B ⟶ spec k A)) :=
  fun _ _ h ↦ congr(($((algSpec.instFaithful (R := .of k)).map_injective h)).unop.hom)

theorem specMap_surjective :
    Function.Surjective (specMap : (A →ₐ[k] B) → (spec k B ⟶ spec k A)) := fun f ↦ by
  obtain ⟨g, rfl⟩ := (algSpec.instFull (R := .of k)).map_surjective f
  exact ⟨g.unop.hom, rfl⟩

end

namespace QuotientStack

/-- A quotient stack is the quotient of a scheme `X` by a group scheme `G`, if its group and its
space are the functors of points of `G` and `X`, with the action. -/
structure SchemeAction (S : QuotientStack k) (G X : Over (Spec (.of k))) [GrpObj G]
    [ModObj G X] where
  /-- The elements of the group are the points of `G`. -/
  groupEquiv (A : Type) [CommRing A] [Algebra k A] : S.Group A ≃* (spec k A ⟶ G)
  /-- The points of the space are the points of `X`. -/
  pointEquiv (A : Type) [CommRing A] [Algebra k A] : S.Points A ≃ (spec k A ⟶ X)
  groupEquiv_mapGroup {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (g : S.Group A) : groupEquiv B (mapGroup f g) = specMap f ≫ groupEquiv A g
  pointEquiv_mapPoint {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (x : S.Points A) : pointEquiv B (mapPoint f x) = specMap f ≫ pointEquiv A x
  pointEquiv_smul (A : Type) [CommRing A] [Algebra k A] (g : S.Group A) (x : S.Points A) :
    pointEquiv A (g • x) = groupEquiv A g • pointEquiv A x

/-- A quotient stack is algebraic if and only if it is the quotient of a separated scheme of finite
type by a smooth affine group scheme. -/
theorem isAlgebraic_iff_exists_schemeAction (S : QuotientStack k) : S.IsAlgebraic ↔
    ∃ (G X : Over (Spec (.of k))) (_ : GrpObj G) (_ : ModObj G X),
      (IsAffine G.left ∧ Smooth G.hom) ∧
      (LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom ∧ IsSeparated X.hom) ∧
      Nonempty (S.SchemeAction G X) := by
  rw [isAlgebraic_iff_exists_modObj]
  constructor
  · rintro ⟨G, X, h₁, h₂, j, i, hG, hX, h₃, h₄, h₅⟩
    exact ⟨G, X, h₁, h₂, hG, hX, ⟨⟨j, i, h₃, h₄, h₅⟩⟩⟩
  · rintro ⟨G, X, h₁, h₂, hG, hX, ⟨⟨j, i, h₃, h₄, h₅⟩⟩⟩
    exact ⟨G, X, h₁, h₂, j, i, hG, hX, h₃, h₄, h₅⟩

namespace SchemeAction

variable {S : QuotientStack k} {G X : Over (Spec (.of k))} [GrpObj G] [ModObj G X]
  (P : S.SchemeAction G X) {F : Type} [Field F] [Algebra k F] [Algebra.IsSeparable k F] {A : Type}
  [CommRing A] [Algebra k A]

/-- **Smooth maps to the base change of a quotient stack.** A point `x` of the space with values in
an algebra of finite type over `F` is smooth over the quotient stack if and only if the morphism of
schemes over `F` that takes `(t, g)` to `g • x t` is smooth. -/
theorem isSmooth_iff [IsSeparated G.hom] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom]
    (s : F →ₐ[k] A) (hs : s.toRingHom.FiniteType) (x : S.Points A) :
    IsSmooth x ↔ Smooth (lift (snd (spec k A) G • (fst (spec k A) G ≫ P.pointEquiv A x))
      (fst (spec k A) G ≫ specMap s)).left := by
  let T := spec k A
  let Z := spec k F
  let f : T ⊗ G ⟶ X ⊗ Z := lift (snd T G • (fst T G ≫ P.pointEquiv A x)) (fst T G ≫ specMap s)
  have : IsSeparated (T ⊗ G).hom := by
    have : IsSeparated T.hom := inferInstanceAs (IsSeparated (Spec.map _))
    exact inferInstanceAs (IsSeparated (Limits.pullback.fst T.hom G.hom ≫ T.hom))
  have : LocallyOfFiniteType (snd X Z).left :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd X.hom Z.hom))
  have : LocallyOfFiniteType f.left := by
    have h₁ : LocallyOfFiniteType (specMap s).left :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
        (φ := CommRingCat.ofHom s.toRingHom)).2 hs
    have h₂ : LocallyOfFiniteType (fst T G).left :=
      inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst T.hom G.hom))
    have h₃ : f.left ≫ (snd X Z).left = (fst T G).left ≫ (specMap s).left :=
      congr(($(lift_snd (snd T G • (fst T G ≫ P.pointEquiv A x)) (fst T G ≫ specMap s))).left)
    have : LocallyOfFiniteType (f.left ≫ (snd X Z).left) := by
      rw [h₃]
      infer_instance
    exact locallyOfFiniteType_of_comp f.left (snd X Z).left
  have : IsLocallyNoetherian Z.left := inferInstanceAs (IsLocallyNoetherian (Spec (.of F)))
  have : IsLocallyNoetherian (X ⊗ Z).left := LocallyOfFiniteType.isLocallyNoetherian (snd X Z).left
  have key {B : Type} [CommRing B] [Algebra k B] (a : A →ₐ[k] B) (b : S.Group B) :
      lift (specMap a) (P.groupEquiv B b) ≫ f =
        lift (P.pointEquiv B (b • mapPoint a x)) (specMap (a.comp s)) := by
    rw [P.pointEquiv_smul, P.pointEquiv_mapPoint, specMap_comp, comp_lift, ModObj.comp_smul,
      lift_snd, lift_fst_assoc, lift_fst_assoc]
  have key' {B : Type} [CommRing B] [Algebra k B] (l : spec k B ⟶ T ⊗ G) :
      ∃ (a : A →ₐ[k] B) (b : S.Group B), l = lift (specMap a) (P.groupEquiv B b) := by
    obtain ⟨a, ha⟩ := specMap_surjective (l ≫ fst T G)
    refine ⟨a, (P.groupEquiv B).symm (l ≫ snd T G), ?_⟩
    ext1
    · rw [lift_fst, ha]
    · rw [lift_snd, MulEquiv.apply_symm_apply]
  have : Algebra.FormallyEtale k F := .of_isSeparable k F
  refine Iff.trans ?_ (smooth_left_iff f).symm
  constructor
  · intro h B I hI g y hg
    obtain ⟨a, b, rfl⟩ := key' (B := B ⧸ I) g
    obtain ⟨y', hy⟩ := (P.pointEquiv B).surjective (y ≫ fst X Z)
    obtain ⟨c, hc⟩ := specMap_surjective (B := B) (y ≫ snd X Z)
    obtain rfl : y = lift (P.pointEquiv B y') (specMap c) := by
      ext1
      · rw [lift_fst, hy]
      · rw [lift_snd, hc]
    obtain ⟨h₁, h₂⟩ := lift_inj.1 ((key a b).symm.trans (hg.trans (comp_lift _ _ _)))
    rw [← P.pointEquiv_mapPoint, (P.pointEquiv _).apply_eq_iff_eq] at h₁
    rw [← specMap_comp, specMap_injective.eq_iff] at h₂
    obtain ⟨a', b', rfl, rfl, rfl⟩ := h B I hI y' a b h₁
    refine ⟨lift (specMap a') (P.groupEquiv B b'), ?_, (key a' b').trans ?_⟩
    · rw [comp_lift, ← specMap_comp, ← P.groupEquiv_mapGroup]
    · congr 2
      exact (Algebra.FormallyEtale.comp_bijective (R := k) (A := F) I hI).1 h₂
  · intro h B _ _ I hI y a b hg
    obtain ⟨c, hc⟩ := (Algebra.FormallyEtale.comp_bijective (R := k) (A := F) I hI).2 (a.comp s)
    obtain ⟨l, hl, hl'⟩ := h (.of k B) I hI (lift (specMap a) (P.groupEquiv _ b))
      (lift (P.pointEquiv B y) (specMap c)) (by
        rw [key, hg, P.pointEquiv_mapPoint, ← hc, comp_lift, specMap_comp])
    obtain ⟨a', b', rfl⟩ := key' (B := B) l
    rw [comp_lift, ← specMap_comp, ← P.groupEquiv_mapGroup, lift_inj] at hl
    exact ⟨a', b', specMap_injective hl.1, (P.groupEquiv _).injective hl.2,
      (P.pointEquiv B).injective (lift_inj.1 ((key a' b').symm.trans hl')).1⟩

end SchemeAction

end QuotientStack

end WebsterWilliamson
