import Canon.Lemmas.TensorCat.GradedExtension.CompositeFamily

/-!
# Associativity isomorphisms fill the associativity square

In the 3-category of finite tensor categories let a bimodule category `X` be presented as
`(M₁ ⊠ M₂) ⊠ M₃` and as `M₁ ⊠ (M₂ ⊠ M₃)`.  The associativity equivalence is then a 2-morphism from
`X` to itself, and the associativity isomorphisms of the two presentations are the invertible
3-morphisms from it to the identity.

## Main results

* `TensorCat.BimodClass.AssocIso.exists_equiv_iso`
-/

noncomputable section

namespace TensorCat.BimodClass

open CategoryTheory FinBimodCat

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C} {cP : Composite M₁ M₂ M₁₂} {cX : Composite M₁₂ M₃ X}
  {cQ : Composite M₂ M₃ M₂₃} {cY : Composite M₁ M₂₃ X}

/-- **An associativity isomorphism is an invertible 3-morphism that fills the associativity
square**: let the isomorphisms `e` show that the 2-morphism `f` is the associativity equivalence of
the composition.  Then the associativity isomorphisms `a` are the isomorphisms from `f` to the
identity, the composite of the latter with `a` being `e`. -/
theorem AssocIso.exists_equiv_iso {f : X ⟶ X} {e}
    (he : IsAssociatorIso cP.functor cX.functor cQ.functor cY.functor f e) :
    ∃ Φ : AssocIso cP cX cQ cY ≃ (f ≅ 𝟙 X), ∀ a m n x,
      (Φ a).hom.1.app ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x) ≫
        (a.iso m n x).hom = (e m n x).hom := by
  have ext {F G : BimoduleFunctor k C.carrier C.carrier X.carrier X.carrier} {η η' : F ⟶ G}
      (h : ∀ m n x,
        η.1.app ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x) =
          η'.1.app ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x)) :
      η = η' :=
    Subtype.ext (cP.isRelativeDeligneProduct.natTrans_ext_triple cX.isRelativeDeligneProduct
      X.isFiniteAbelian.abelian F.isRightExactLinear G.isRightExactLinear h)
  have hom {F G : BimoduleFunctor k C.carrier C.carrier X.carrier X.carrier} {d d'}
      (h : IsAssociatorIso cP.functor cX.functor cQ.functor cY.functor F d)
      (h' : IsAssociatorIso cP.functor cX.functor cQ.functor cY.functor G d') :=
    h.exists_hom cP.isRelativeDeligneProduct cX.isRelativeDeligneProduct X.isFiniteAbelian.abelian
      (fun γ => M₁₂.rightAction_bilinear.1 γ) (fun α => X.leftAction_bilinear.1 α)
      (fun d => X.rightAction_bilinear.1 d) (fun α => X.leftAction_bilinear.1 α)
      (fun d => X.rightAction_bilinear.1 d) h'
  have key (a : AssocIso cP cX cQ cY) : ∃ η : f ≅ 𝟙 X, ∀ m n x,
      η.hom.1.app ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x) ≫
        (a.iso m n x).hom = (e m n x).hom := by
    obtain ⟨η, hη⟩ := hom he a.isAssociatorIso
    obtain ⟨η', hη'⟩ := hom a.isAssociatorIso he
    exact ⟨⟨η, η', ext fun m n x => (congrArg₂ (· ≫ ·) (hη m n x) (hη' m n x)).trans (by simp),
      ext fun m n x => (congrArg₂ (· ≫ ·) (hη' m n x) (hη m n x)).trans (by simp; rfl)⟩,
      fun m n x => (congrArg (· ≫ _) (hη m n x)).trans (by simp)⟩
  choose Φ hΦ using key
  refine ⟨Equiv.ofBijective Φ ⟨fun a a' h => ?_, fun η => ?_⟩, hΦ⟩
  · refine AssocIso.ext' fun m n x => ?_
    have h' := hΦ a' m n x
    rw [← h] at h'
    exact (cancel_epi (BimoduleFunctor.isoApp (Φ a) _).hom).1 ((hΦ a m n x).trans h'.symm)
  · obtain ⟨a, ha⟩ := exists_assocIso he η
    refine ⟨a, Iso.ext (ext fun m n x => ?_)⟩
    have h := hΦ a m n x
    rw [ha, ← Category.assoc] at h
    exact (BimoduleFunctor.isoApp η _).comp_inv_eq_id.1
      ((cancel_mono (e m n x).hom).1 (h.trans (Category.id_comp _).symm))

end TensorCat.BimodClass

end
