import Canon.Other.Proofs.HigherCategory.BraidedMorita.Fusion
import Canon.Other.Proofs.HigherCategory.BraidedMorita.HigherProduct
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.CompactHom
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductMultifusion
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.CentralAlgebra
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.Existence

/-!
# Products of braided fusion categories and of multifusion algebras

Over a field of characteristic zero every product of two braided fusion categories is braided
fusion and every product of two multifusion central algebras is multifusion: the product is
semisimple, its simple objects are summands of pure tensors of objects with duals, and the
endomorphisms of a pure tensor of units with scalar endomorphisms are scalars.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Proposition 5.17 and Theorem 5.21.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u

variable {k : Type w} [Field k]

/-- A nonzero object with scalar endomorphisms only, in the ind-completion of a finite semisimple
category, is simple. -/
theorem IsIndFiniteSemisimple.simple_of_scalarEnd {C : Type u} [Category.{v} C] [Abelian C]
    [Linear k C] [IsIndFiniteSemisimple k C] {X : C} (h0 : ¬ IsZero X)
    (hEnd : ∀ f : X ⟶ X, ∃ c : k, c • 𝟙 X = f) : Simple X := by
  obtain ⟨ι, S, c, hS, ⟨hc⟩, ⟨a⟩⟩ := exists_simple_cofan (k := k) X
  have : Nonempty ι := by
    by_contra hne
    exact h0 ((IsZero.iff_id_eq_zero X).2 <| (cancel_epi a.hom).1 <|
      Cofan.IsColimit.hom_ext hc _ _ fun i ↦ (hne ⟨i⟩).elim)
  obtain ⟨i⟩ := this
  let s : S i ⟶ X := c.inj i ≫ a.hom
  let r : X ⟶ S i := a.inv ≫ cofanProj hc i
  have hsr : s ≫ r = 𝟙 (S i) := by simp [s, r]
  obtain ⟨q, hq⟩ := hEnd (r ≫ s)
  have hq1 : q = 1 := by
    have h1 : s ≫ (r ≫ s) ≫ r = 𝟙 (S i) := by simp [hsr]
    rw [← hq, Linear.smul_comp, Category.id_comp, Linear.comp_smul, hsr] at h1
    by_contra hne
    have h2 : (q - 1) • 𝟙 (S i) = 0 := by rw [sub_smul, one_smul, h1, sub_self]
    exact Simple.not_isZero (S i) ((IsZero.iff_id_eq_zero _).2
      ((smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)))
  rw [hq1, one_smul] at hq
  exact Simple.of_iso ({ hom := r, inv := s, hom_inv_id := hq.symm, inv_hom_id := hsr } : X ≅ S i)

namespace TensorCatProduct

variable [CharZero k] {C D P : TensorCat.{w, w, w + 1} k}

/-- In characteristic zero a product of the ind-completions of fusion categories is again one. -/
theorem exists_isIndFusionCategory (X : TensorCatProduct C D P)
    (hC : ∃ h : IsAbelianCategory C.carrier, letI := h.abelian; IsIndFusionCategory k C.carrier)
    (hD : ∃ h : IsAbelianCategory D.carrier, letI := h.abelian; IsIndFusionCategory k D.carrier) :
    ∃ h : IsAbelianCategory P.carrier, letI := h.abelian; IsIndFusionCategory k P.carrier := by
  obtain ⟨iC, hC⟩ := hC
  obtain ⟨iD, hD⟩ := hD
  obtain ⟨iP, hP⟩ := X.exists_isIndMultifusionCategory
    ⟨iC, hC.toIsIndMultifusionCategory⟩ ⟨iD, hD.toIsIndMultifusionCategory⟩
  refine ⟨iP, ?_⟩
  let _ := iC.abelian
  let _ := iD.abelian
  let _ := iP.abelian
  have := C.isLocallyPresentable
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := C.carrier)
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := D.carrier)
  have : IsFinitelyPresentable.{w} (𝟙_ D.carrier) :=
    IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _
      (IsIndFusionCategory.simple_unit (k := k))
  have hF := X.isDeligneKellyProduct.isCocontinuousBilinear
  have := (hF.cocontinuousLinear_left (𝟙_ C.carrier)).linear
  have := (hF.cocontinuousLinear_right (𝟙_ D.carrier)).linear
  let e : 𝟙_ P.carrier ≅ X.box.obj (𝟙_ C.carrier, 𝟙_ D.carrier) := Functor.Monoidal.εIso X.box
  have hEnd : ∀ f : 𝟙_ P.carrier ⟶ 𝟙_ P.carrier, ∃ c : k, c • 𝟙 _ = f := fun f ↦ by
    obtain ⟨r, a, b, hab⟩ := X.isDeligneKellyProduct.exists_eq_sum (m := 𝟙_ C.carrier)
      (n := 𝟙_ D.carrier) (m' := 𝟙_ C.carrier) (n' := 𝟙_ D.carrier) (e.inv ≫ f ≫ e.hom)
    choose s hs using fun i ↦ IsIndFusionCategory.end_unit (k := k) (a i)
    choose t ht using fun i ↦ IsIndFusionCategory.end_unit (k := k) (b i)
    refine ⟨∑ i, s i * t i, ?_⟩
    have hF' : e.inv ≫ f ≫ e.hom = (∑ i, s i * t i) • 𝟙 _ := by
      rw [hab, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hs i, ← ht i]
      change ((Functor.curry.obj X.box).flip.obj (𝟙_ D.carrier)).map (s i • 𝟙 _) ≫
        ((Functor.curry.obj X.box).obj (𝟙_ C.carrier)).map (t i • 𝟙 _) = _
      rw [Functor.map_smul, Functor.map_smul, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id]
      change (s i • 𝟙 (X.box.obj (𝟙_ C.carrier, 𝟙_ D.carrier))) ≫
        (t i • 𝟙 (X.box.obj (𝟙_ C.carrier, 𝟙_ D.carrier))) = _
      rw [Linear.smul_comp, Category.id_comp, smul_smul]
    rw [← cancel_epi e.inv, ← cancel_mono e.hom]
    simp only [Category.assoc]
    rw [hF']
    simp
  have hne : ¬ IsZero (𝟙_ P.carrier) := fun hz ↦
    X.isDeligneKellyProduct.not_isZero_obj
      (fun h ↦ @Simple.not_isZero _ _ _ _ (IsIndFusionCategory.simple_unit (k := k)) h)
      (fun h ↦ @Simple.not_isZero _ _ _ _ (IsIndFusionCategory.simple_unit (k := k)) h)
      (hz.of_iso e.symm)
  exact { hP with
    simple_unit := IsIndFiniteSemisimple.simple_of_scalarEnd hne hEnd
    end_unit := hEnd }

end TensorCatProduct

namespace BraidedTensorCat

variable [CharZero k] {A B P : BraidedTensorCat.{w, w, w + 1} k}

/-- In characteristic zero every product of two braided fusion categories is braided fusion. -/
theorem IsBraidedFusion.of_product (π : BraidedTensorCatProduct A B P) (hA : A.IsBraidedFusion)
    (hB : B.IsBraidedFusion) : P.IsBraidedFusion :=
  π.toTensorCatProduct.exists_isIndFusionCategory hA hB

/-- In characteristic zero two braided fusion categories have a product, and every one is braided
fusion. -/
theorem IsBraidedFusion.exists_product (hA : A.IsBraidedFusion) (hB : B.IsBraidedFusion) :
    (∃ P, Nonempty (BraidedTensorCatProduct A B P) ∧ P.IsBraidedFusion) ∧
      ∀ P, Nonempty (BraidedTensorCatProduct A B P) → P.IsBraidedFusion := by
  obtain ⟨P, ⟨π⟩⟩ := BraidedTensorCat.exists_product A B
  exact ⟨⟨P, ⟨π⟩, .of_product π hA hB⟩, fun P ⟨π⟩ ↦ .of_product π hA hB⟩

end BraidedTensorCat

namespace CentralAlgebra

variable [CharZero k] {A A' B B' PA PB : BraidedTensorCat.{w, w, w + 1} k}
  {πA : BraidedTensorCatProduct A A' PA} {πB : BraidedTensorCatProduct B B' PB}
  {C : CentralAlgebra A B} {D : CentralAlgebra A' B'}

variable (πA πB) in
/-- In characteristic zero two multifusion central algebras have a product, and every one is
multifusion. -/
theorem IsMultifusion.exists_product (hC : C.IsMultifusion) (hD : D.IsMultifusion) :
    (∃ E, Nonempty (CentralAlgebraProduct πA πB C D E) ∧ E.IsMultifusion) ∧
      ∀ E, Nonempty (CentralAlgebraProduct πA πB C D E) → E.IsMultifusion := by
  obtain ⟨P, box, h⟩ :=
    C.toPresentableLinearCategory.exists_deligneKellyProduct D.toPresentableLinearCategory
  obtain ⟨E, -, ⟨π⟩⟩ := h.exists_centralAlgebraProduct πA πB C D
  exact ⟨⟨E, ⟨π⟩, π.isMultifusion hC hD⟩, fun E ⟨π⟩ ↦ π.isMultifusion hC hD⟩

end CentralAlgebra

end Canon
