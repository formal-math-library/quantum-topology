/-
Scalars measuring how chosen associativity isomorphisms of composites fail the pentagon.
-/
import Canon.Lemmas.TensorCat.Dual.AssociatorIsoTransport
import Canon.Lemmas.TensorCat.Dual.AssociatorPentagon
import Canon.Lemmas.TensorCat.Dual.InducedAdjoint
import Canon.Lemmas.TensorCat.InducedFunctorCongr
import Canon.Lemmas.TensorCat.Picard.ScalarAutomorphisms
import Canon.TensorCat.Picard.BimodClass
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# The pentagon of chosen associativity isomorphisms

* `TensorCat.BimodClass.nonempty_assocIso`: an associator isomorphic to the identity gives an
  associativity isomorphism.
* `TensorCat.BimodClass.AssocIso.exists_pentagon_scalar`: five associativity isomorphisms with
  an invertible target fail the pentagon by a scalar.
* `TensorCat.FinBimodCat.Composite.epi_map_app`: `- ⊠ n` preserves epimorphisms.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

namespace FinBimodCat

/-- `- ⊠ n` preserves epimorphisms. -/
theorem Composite.epi_map_app {M N P : FinBimodCat k C C} (c : Composite M N P) {m m' : M.carrier}
    (f : m ⟶ m') [Epi f] (n : N.carrier) : Epi ((c.functor.functor.map f).app n) := by
  obtain ⟨-, -, hn⟩ := c.functor.isRightExactBilinear.2 n
  exact (c.functor.functor.flip.obj n).map_epi f

/-- Every object of a composite is a quotient of an object `m ⊠ n`. -/
theorem Composite.exists_epi_pure {M N P : FinBimodCat k C C} (c : Composite M N P)
    (p : P.carrier) :
    ∃ (m : M.carrier) (n : N.carrier) (π : (c.functor.functor.obj m).obj n ⟶ p), Epi π :=
  c.isRelativeDeligneProduct.exists_epi C.rigid M.rightAction_bilinear N.leftAction_bilinear p

/-- Bimodule transformations between two copies of the identity of an invertible bimodule
category with inverse components are given by an element of `k^×`. -/
theorem IsInvertible.exists_unit_smul [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    {X : FinBimodCat k C C} (hX : X.IsInvertible) {F F' : X ⟶ X} (u : F ≅ 𝟙 X) (u' : F' ≅ 𝟙 X)
    (η : F ⟶ F') (η' : F' ⟶ F) (hη : η ≫ η' = 𝟙 F) :
    ∃ c : kˣ, ∀ x, u.inv.1.app x ≫ η.1.app x ≫ u'.hom.1.app x = (c : k) • 𝟙 x := by
  obtain ⟨a, ha⟩ := hX.exists_eq_smul_id (u.inv ≫ η ≫ u'.hom)
  obtain ⟨b, hb⟩ := hX.exists_eq_smul_id (u'.inv ≫ η' ≫ u.hom)
  obtain ⟨x, hx⟩ := hX.exists_not_isZero
  have hab : a * b = 1 := by
    refine smul_left_injective k (fun h => hx ((IsZero.iff_id_eq_zero x).2 h)) ?_
    have h : (u.inv ≫ η ≫ u'.hom) ≫ u'.inv ≫ η' ≫ u.hom = 𝟙 (𝟙 X) := by
      simp [reassoc_of% hη]
    have h' : (u.inv ≫ η ≫ u'.hom).1.app x ≫ (u'.inv ≫ η' ≫ u.hom).1.app x = 𝟙 x :=
      congrArg (fun t => t.1.app x) h
    rw [ha, hb] at h'
    have h'' : (a • (𝟙 x : x ⟶ x)) ≫ (b • (𝟙 x : x ⟶ x)) = 𝟙 x := h'
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] at h''
    simpa using h''
  exact ⟨Units.mkOfMulEqOne a b hab, fun y => ha y⟩

end FinBimodCat

namespace BimodClass

open FinBimodCat

variable {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C} {cP : Composite M₁ M₂ M₁₂}
  {cX : Composite M₁₂ M₃ X} {cQ : Composite M₂ M₃ M₂₃} {cY : Composite M₁ M₂₃ X}

/-- Associativity isomorphisms with the same morphisms are equal. -/
theorem AssocIso.ext' {a a' : AssocIso cP cX cQ cY}
    (h : ∀ u v x, (a.iso u v x).hom = (a'.iso u v x).hom) : a = a' := by
  obtain ⟨i, _, _, _, _, _⟩ := a
  obtain ⟨i', _, _, _, _, _⟩ := a'
  obtain rfl : i = i' := funext fun u => funext fun v => funext fun x => Iso.ext (h u v x)
  rfl

/-- An associativity isomorphism exhibits the identity as an associator. -/
theorem AssocIso.isAssociatorIso (a : AssocIso cP cX cQ cY) :
    IsAssociatorIso cP.functor cX.functor cQ.functor cY.functor
      (BimoduleFunctor.id k C.carrier C.carrier X.carrier) a.iso :=
  ⟨fun f g h => (Category.assoc _ _ _).trans (a.iso_naturality f g h),
    a.iso_balancing_left,
    fun m n γ x => (Category.assoc _ _ _).trans (a.iso_balancing_right m n γ x),
    fun α m n x => by
      have h := a.iso_left α m n x
      rw [BimoduleFunctor.δₗ_id]
      simpa using h,
    fun m n x d => by
      have h := a.iso_right m n x d
      rw [BimoduleFunctor.δᵣ_id]
      simpa using h⟩

/-- An isomorphism from an associator to the identity gives an associativity isomorphism. -/
theorem exists_assocIso {f : X ⟶ X} {e}
    (he : IsAssociatorIso cP.functor cX.functor cQ.functor cY.functor f e) (η : f ≅ 𝟙 X) :
    ∃ a : AssocIso cP cX cQ cY, ∀ m n x, (a.iso m n x).hom =
      η.inv.1.app ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x) ≫
        (e m n x).hom := by
  let I : BimoduleFunctor k C.carrier C.carrier X.carrier X.carrier :=
    BimoduleFunctor.id k C.carrier C.carrier X.carrier
  let η' : I ≅ f := η.symm
  obtain ⟨hnat, hB, hC, hl, hr⟩ := IsAssociatorIso.of_hom_inv he η'
    (e' := fun m n x => (BimoduleFunctor.isoApp η' _) ≪≫ e m n x) (fun _ _ _ => rfl)
  refine ⟨{ iso := fun m n x => (BimoduleFunctor.isoApp η' _) ≪≫ e m n x
            iso_naturality := fun f g h => ((Category.assoc _ _ _).symm.trans (hnat f g h))
            iso_balancing_left := hB
            iso_balancing_right := fun m n γ x => (Category.assoc _ _ _).symm.trans (hC m n γ x)
            iso_left := fun α m n x => ?_
            iso_right := fun m n x d => ?_ }, fun _ _ _ => rfl⟩
  · simpa [I] using hl α m n x
  · simpa [I] using hr m n x d

/-- An associator isomorphic to the identity gives an associativity isomorphism. -/
theorem nonempty_assocIso {f : X ⟶ X} (h : Composite.IsAssociator cP cX cQ cY f)
    (η : f ≅ 𝟙 X) : Nonempty (AssocIso cP cX cQ cY) := by
  obtain ⟨e, he⟩ := TensorCat.IsAssociator.exists_isAssociatorIso h
  exact (exists_assocIso he η).nonempty

variable {M₄ M₃₄ M₂₃₄ M₁₂₃ : FinBimodCat k C C} {c₁₂ : Composite M₁ M₂ M₁₂}
  {c₂₃ : Composite M₂ M₃ M₂₃} {c₃₄ : Composite M₃ M₄ M₃₄} {cA : Composite M₁₂ M₃ M₁₂₃}
  {cB : Composite M₁ M₂₃ M₁₂₃} {cC : Composite M₂₃ M₄ M₂₃₄} {cD : Composite M₂ M₃₄ M₂₃₄}
  {cW : Composite M₁₂₃ M₄ X} {cO : Composite M₁₂ M₃₄ X} {cZ : Composite M₁ M₂₃₄ X}

/-- Associativity isomorphisms with an invertible target fail the pentagon by a scalar. -/
theorem AssocIso.exists_pentagon_scalar [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    (hX : X.IsInvertible) (e₁ : AssocIso cA cW c₃₄ cO) (e₂ : AssocIso c₁₂ cO cD cZ)
    (e₃ : AssocIso c₁₂ cA c₂₃ cB) (e₄ : AssocIso cB cW cC cZ) (e₅ : AssocIso c₂₃ cC c₃₄ cD) :
    ∃ z : kˣ, ∀ (u : M₁.carrier) (v : M₂.carrier) (r : M₃.carrier) (s : M₄.carrier),
      (e₁.iso ((c₁₂.functor.functor.obj u).obj v) r s).hom ≫
          (e₂.iso u v ((c₃₄.functor.functor.obj r).obj s)).hom =
        (z : k) • ((cW.functor.functor.map (e₃.iso u v r).hom).app s ≫
          (e₄.iso u ((c₂₃.functor.functor.obj v).obj r) s).hom ≫
            (cZ.functor.functor.obj u).map (e₅.iso v r s).hom) := by
  have hs := IsAssociatorIso.isQuadBracketingIso_comp e₁.isAssociatorIso e₂.isAssociatorIso
  have ht := IsAssociatorIso.isQuadBracketingIso_whisker cW.isBimoduleBalanced
    cZ.isBimoduleBalanced e₃.isAssociatorIso cW.isInducedIso_refl e₄.isAssociatorIso
    e₅.isAssociatorIso cZ.isInducedIso_refl
  have hl := fun α => X.leftAction_bilinear.1 α
  have hr := fun d => X.rightAction_bilinear.1 d
  obtain ⟨η, hη⟩ := IsQuadBracketingIso.exists_hom c₁₂.isRelativeDeligneProduct
    cA.isRelativeDeligneProduct cW.isRelativeDeligneProduct X.isFiniteAbelian.abelian
    (fun γ => M₁₂.rightAction_bilinear.1 γ) (fun d => M₁₂₃.rightAction_bilinear.1 d)
    hl hr hl hr hs ht
  obtain ⟨η', hη'⟩ := IsQuadBracketingIso.exists_hom c₁₂.isRelativeDeligneProduct
    cA.isRelativeDeligneProduct cW.isRelativeDeligneProduct X.isFiniteAbelian.abelian
    (fun γ => M₁₂.rightAction_bilinear.1 γ) (fun d => M₁₂₃.rightAction_bilinear.1 d)
    hl hr hl hr ht hs
  have hcomp : η ≫ η' = 𝟙 _ := BimoduleFunctor.hom_ext
    (c₁₂.isRelativeDeligneProduct.natTrans_ext_quad cA.isRelativeDeligneProduct
      cW.isRelativeDeligneProduct X.isFiniteAbelian.abelian
      (BimoduleFunctor.isRightExactLinear _) (BimoduleFunctor.isRightExactLinear _)
      fun u v r s => by simp [hη, hη'])
  obtain ⟨z, hz⟩ := hX.exists_unit_smul
    (F := 𝟙 X ≫ 𝟙 X) (F' := 𝟙 X ≫ 𝟙 X ≫ 𝟙 X) (Bicategory.leftUnitor _)
    (Bicategory.leftUnitor _ ≪≫ Bicategory.leftUnitor _) η η' hcomp
  refine ⟨z, fun u v r s => ?_⟩
  let R := (cW.functor.functor.mapIso (e₃.iso u v r)).app s ≪≫
    e₄.iso u ((c₂₃.functor.functor.obj v).obj r) s ≪≫
      (cZ.functor.functor.obj u).mapIso (e₅.iso v r s)
  have h := hz ((cW.functor.functor.obj ((cA.functor.functor.obj
    ((c₁₂.functor.functor.obj u).obj v)).obj r)).obj s)
  rw [hη u v r s] at h
  change ((e₁.iso ((c₁₂.functor.functor.obj u).obj v) r s).hom ≫
      (e₂.iso u v ((c₃₄.functor.functor.obj r).obj s)).hom) = (z : k) • R.hom
  rw [← cancel_mono R.inv, Linear.smul_comp, Iso.hom_inv_id, ← h]
  change _ = 𝟙 _ ≫ ((_ ≫ _) ≫ ((_ ≫ (𝟙 _ ≫ (e₄.iso _ _ _).inv)) ≫
    (((cW.functor.functor.mapIso (e₃.iso u v r)).app s).inv ≫ 𝟙 _))) ≫ 𝟙 _ ≫ 𝟙 _
  simp [R]

end BimodClass

end TensorCat
