import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SystemLimits
import Canon.StatementNotions.WebsterWilliamson.WeilSheaf

/-!
# The later members of a projective system

The members of a Weil system from the `r`-th one on form a Weil system with a map to the given one.

## Main definitions

* `WebsterWilliamson.laterMembers S F R r`: the members from the `r`-th one on.
* `WebsterWilliamson.transitionMap S F R r`: the map to the given system.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson

/-- If the `m`-th object of a projective system is the quotient by `ℓ ^ m` of the next one, then the
transition map from the `r`-th next object is surjective, and `ℓ ^ r` kills its kernel. -/
theorem epi_map_and_smul_eq_zero {A : Type*} [Category* A] [Abelian A] {ℓ : ℕ} {H : ℕᵒᵖ ⥤ A}
    (h : ∀ m : ℕ, ∃ w : (ℓ ^ m • 𝟙 (H.obj (op (m + 1)))) ≫ H.map (homOfLE m.le_succ).op = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ _ w))) (m r : ℕ) :
    Epi (H.map (homOfLE (m.le_add_right r)).op) ∧ ∀ {X : A} (x : X ⟶ H.obj (op (m + r))),
      x ≫ H.map (homOfLE (m.le_add_right r)).op = 0 → ℓ ^ r • x = 0 := by
  choose w hw using h
  have hπ (m : ℕ) : Epi (H.map (homOfLE m.le_succ).op) := epi_of_isColimit_cofork (hw m).some
  have h₀ (m : ℕ) : ℓ ^ m • 𝟙 (H.obj (op m)) = 0 := by
    rw [← cancel_epi (H.map (homOfLE m.le_succ).op), Preadditive.comp_nsmul, Category.comp_id,
      comp_zero, ← w m, Preadditive.nsmul_comp, Category.id_comp]
  induction r with
  | zero =>
    have h : H.map (homOfLE (m.le_add_right 0)).op = 𝟙 _ := H.map_id _
    rw [h]
    exact ⟨inferInstance, fun x hx ↦ by simpa using hx⟩
  | succ r ih =>
    have h : H.map (homOfLE (m.le_add_right (r + 1))).op =
        H.map (homOfLE (m + r).le_succ).op ≫ H.map (homOfLE (m.le_add_right r)).op :=
      H.map_comp (homOfLE (m + r).le_succ).op (homOfLE (m.le_add_right r)).op
    rw [h]
    have := ih.1
    refine ⟨inferInstance, fun x hx ↦ ?_⟩
    have hx' : (ℓ ^ r • x) ≫ H.map (homOfLE (m + r).le_succ).op = 0 :=
      (Preadditive.nsmul_comp ..).trans (ih.2 _ ((Category.assoc _ _ _).trans hx))
    have hν : (ℓ ^ (m + r) • 𝟙 _) ≫ (ℓ • 𝟙 (H.obj (op (m + r + 1)))) = 0 := by
      rw [Preadditive.nsmul_comp, Category.id_comp, smul_smul, ← pow_succ, h₀]
    have := (ShortComplex.exact_of_g_is_cokernel (.mk _ _ (w (m + r)))
      (hw (m + r)).some).comp_eq_zero hx' hν
    rwa [Preadditive.comp_nsmul, Category.comp_id, smul_smul, ← pow_succ'] at this

/-- The indices from `r` on. -/
def laterIndex (r : ℕ) : ℕᵒᵖ ⥤ ℕᵒᵖ where
  obj m := op (m.unop + r)
  map f := (homOfLE (Nat.add_le_add_right (leOfHom f.unop) r)).op

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (r : ℕ)

/-- The projective system of the members from the `r`-th one on. -/
def laterMembers : WeilSystem S F R ⥤ WeilSystem S F R where
  obj V := ⟨⟨laterIndex r ⋙ V.obj.a, Functor.whiskerLeft (laterIndex r) V.obj.str⟩,
    have := V.property
    inferInstanceAs (IsIso (Functor.whiskerLeft _ _))⟩
  map f := ObjectProperty.homMk
    ⟨Functor.whiskerLeft _ f.hom.f, congrArg (Functor.whiskerLeft (laterIndex r)) f.hom.h⟩

instance : (laterMembers S F R r).Additive where

instance : (forgetSystem S F R).Faithful :=
  Functor.Faithful.comp (ObjectProperty.ι _) (Endofunctor.Algebra.forget _)

instance : (forgetSystem S F R).ReflectsIsomorphisms :=
  have := (ObjectProperty.fullyFaithfulι
    fun V : Endofunctor.Algebra (frobeniusPullback S F R) ↦ IsIso V.str).reflectsIsomorphisms
  reflectsIsomorphisms_comp (ObjectProperty.ι _) (Endofunctor.Algebra.forget _)

instance : PreservesFiniteLimits (laterMembers S F R r) where
  preservesFiniteLimits J _ _ :=
    have : PreservesLimitsOfShape J (laterMembers S F R r ⋙ forgetSystem S F R) :=
      inferInstanceAs (PreservesLimitsOfShape J (forgetSystem S F R ⋙
        (Functor.whiskeringLeft _ _ _).obj (laterIndex r)))
    have : ReflectsLimitsOfShape J (forgetSystem S F R) :=
      reflectsLimitsOfShape_of_reflectsIsomorphisms
    preservesLimitsOfShape_of_reflects_of_preserves _ (forgetSystem S F R)

instance : PreservesFiniteColimits (laterMembers S F R r) where
  preservesFiniteColimits J _ _ :=
    have : PreservesColimitsOfShape J (laterMembers S F R r ⋙ forgetSystem S F R) :=
      inferInstanceAs (PreservesColimitsOfShape J (forgetSystem S F R ⋙
        (Functor.whiskeringLeft _ _ _).obj (laterIndex r)))
    have : ReflectsColimitsOfShape J (forgetSystem S F R) :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    preservesColimitsOfShape_of_reflects_of_preserves _ (forgetSystem S F R)

/-- The map from the later members of a projective system to the system. -/
def transitionMap : laterMembers S F R r ⟶ 𝟭 _ where
  app V := ObjectProperty.homMk
    { f := { app m := V.obj.a.map (homOfLE (m.unop.le_add_right r)).op
             naturality _ _ f := (V.obj.a.map_comp _ _).symm.trans
               (V.obj.a.map_comp (homOfLE (Nat.le_add_right _ r)).op f) }
      h := NatTrans.ext (funext fun m ↦ V.obj.str.naturality (homOfLE (m.unop.le_add_right r)).op) }
  naturality _ _ f := ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext
    (funext fun m ↦ (f.hom.f.naturality (homOfLE (m.unop.le_add_right r)).op).symm)))

end WebsterWilliamson
