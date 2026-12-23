import Canon.Other.Proofs.Category.Center.QuantumDouble
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Duality
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Fusion
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Identity
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Nondegenerate
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.SimpleTensor
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Factorizable

/-!
# The evaluation of a non-degenerate braided fusion category is an equivalence onto the centre

For a braided fusion category `A` in characteristic zero over an algebraically closed field, whose
only compact transparent objects are sums of units, the functor from a product of `A` and its
braiding reverse to the centre of `A` given on pure tensors by the two braidings is fully faithful
on compact objects, and every object of the centre with a compact carrier is a direct summand of
a value at a compact object.

See more: Müger, *From subfactors to categories and topology II*, Theorem 7.10; Brochier,
Jordan, Safronov, Snyder, *Invertible braided tensor categories*.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

namespace BraidedTensorCatProduct

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {A P : BraidedTensorCat.{w, w, w + 1} k} (π : BraidedTensorCatProduct A A.rev P)
  (hA : A.IsBraidedFusion) {H : P.carrier ⥤ DrinfeldCenter A.carrier}
  (θ : π.box ⋙ H ≅ (CentralAlgebra.id A).pairFunctor)
  (hH : IsCocontinuousLinear k (H ⋙ DrinfeldCenter.forget A.carrier))

include hA in
/-- The identity of a compact object of the product is a finite sum of composites through pure
tensors of simple objects. -/
theorem exists_pure_decomposition (p : P.carrier) [IsFinitelyPresentable.{w} p] :
    ∃ (ι : Type w) (_ : Fintype ι) (s t : ι → A.carrier)
      (_ : ∀ i, Simple (s i) ∧ Simple (t i))
      (a : ∀ i, p ⟶ π.box.obj (s i, t i)) (b : ∀ i, π.box.obj (s i, t i) ⟶ p),
      ∑ i, a i ≫ b i = 𝟙 p := by
  obtain ⟨iP, hP⟩ := BraidedTensorCat.IsBraidedFusion.of_product π hA hA
  obtain ⟨iA, hfA⟩ := hA
  let _ := iA.abelian
  let _ := iP.abelian
  obtain ⟨ι, _, S, hS, a, b, hab⟩ := IsIndFiniteSemisimple.exists_simple_decomposition k p
  choose s t hs ht e using fun i ↦
    have := hS i
    π.isDeligneKellyProduct.exists_iso_simple_obj (S i)
  refine ⟨ι, inferInstance, s, t, fun i ↦ ⟨hs i, ht i⟩, fun i ↦ a i ≫ (e i).some.hom,
    fun i ↦ (e i).some.inv ≫ b i, ?_⟩
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hab
  exact (Category.assoc _ _ _).trans (congrArg (a i ≫ ·) ((e i).some.hom_inv_id_assoc (b i)))

include θ hA in
/-- A functor that is the functor of pairs on pure tensors is injective on morphisms of compact
objects of the product. -/
theorem eq_zero_of_map_eq_zero {p q : P.carrier} [IsFinitelyPresentable.{w} p]
    [IsFinitelyPresentable.{w} q] (f : p ⟶ q) (hf : (H.map f).f = 0) : f = 0 := by
  obtain ⟨iP, hP⟩ := BraidedTensorCat.IsBraidedFusion.of_product π hA hA
  obtain ⟨ι, _, s, t, hst, a, b, hab⟩ := π.exists_pure_decomposition hA p
  obtain ⟨κ, _, s', t', hst', a', b', hab'⟩ := π.exists_pure_decomposition hA q
  obtain ⟨iA, hfA⟩ := hA
  let _ := iA.abelian
  let _ := iP.abelian
  rw [← Category.id_comp f, ← Category.comp_id f, ← hab, ← hab']
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  suffices h : b i ≫ f ≫ a' j = 0 by
    rw [reassoc_of% h, zero_comp, comp_zero]
  by_contra hne
  have := (hst i).1
  have := (hst i).2
  have := (hst' j).1
  have := (hst' j).2
  have : Simple (π.box.obj (s i, t i)) := π.isDeligneKellyProduct.simple_obj (s i) (t i)
  have : Simple (π.box.obj (s' j, t' j)) := π.isDeligneKellyProduct.simple_obj (s' j) (t' j)
  have := isIso_of_hom_simple hne
  have h1 : (H.map (b i ≫ f ≫ a' j)).f = 0 := by
    simp only [Functor.map_comp, DrinfeldCenter.comp_f, hf, zero_comp, comp_zero]
  have h2 : IsIso (H.map (b i ≫ f ≫ a' j)).f :=
    inferInstanceAs (IsIso ((H ⋙ DrinfeldCenter.forget A.carrier).map (b i ≫ f ≫ a' j)))
  have hz : IsZero (H.obj (π.box.obj (s i, t i))).1 := by
    refine (IsZero.iff_id_eq_zero _).2 ((@cancel_mono _ _ _ _ _ (H.map (b i ≫ f ≫ a' j)).f
      inferInstance _ _).1 ?_)
    rw [Category.id_comp, zero_comp, h1]
  have := IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) (s i) ‹_›
  exact IsIndFusionCategory.not_isZero_tensor k (Simple.not_isZero (s i))
    (Simple.not_isZero (t i))
    (hz.of_iso ((DrinfeldCenter.forget A.carrier).mapIso (θ.app (s i, t i))).symm)

variable (hN : A.IsNondegenerate)

include θ hA hH hN in
/-- For a non-degenerate `A` a functor that is the functor of pairs on pure tensors is bijective on
morphisms of compact objects of the product. -/
theorem bijective_map (p q : P.carrier) [IsFinitelyPresentable.{w} p]
    [IsFinitelyPresentable.{w} q] :
    Function.Bijective fun f : p ⟶ q ↦ H.map f := by
  have := hH.additive
  have := hH.linear
  refine ⟨fun f g e ↦ sub_eq_zero.1 (π.eq_zero_of_map_eq_zero hA θ _ ?_), fun g ↦ ?_⟩
  · exact ((H ⋙ DrinfeldCenter.forget A.carrier).map_sub).trans
      (sub_eq_zero.2 (congrArg (fun m ↦ m.f) e))
  obtain ⟨ι, _, s, t, hst, a, b, hab⟩ := π.exists_pure_decomposition hA p
  obtain ⟨κ, _, s', t', hst', a', b', hab'⟩ := π.exists_pure_decomposition hA q
  obtain ⟨iA, hfA⟩ := hA
  let _ := iA.abelian
  have hT : ∀ i j, ∃ φ : π.box.obj (s i, t i) ⟶ π.box.obj (s' j, t' j),
      (H.map φ).f = (H.map (b i) ≫ g ≫ H.map (a' j)).f := fun i j ↦ by
    let T := H ⋙ DrinfeldCenter.forget A.carrier
    let θ₁ := (DrinfeldCenter.forget A.carrier).mapIso (θ.app (s i, t i))
    let θ₂ := (DrinfeldCenter.forget A.carrier).mapIso (θ.app (s' j, t' j))
    let L : (π.box.obj (s i, t i) ⟶ π.box.obj (s' j, t' j)) →ₗ[k]
        (s i ⊗ t i ⟶ s' j ⊗ t' j) :=
      (Linear.homCongr k θ₁ θ₂).toLinearMap ∘ₗ T.mapLinearMap k
    have hp := fun x hx ↦ IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k)
      (M := A.carrier) x hx
    have hmem := IsIndFusionCategory.mem_span_tensorHom_of_compact k hN (hp _ (hst i).1)
      (hp _ (hst i).2) (hp _ (hst' j).1) (hp _ (hst' j).2)
      ((θ.app (s i, t i)).inv ≫ (H.map (b i) ≫ g ≫ H.map (a' j)) ≫ (θ.app (s' j, t' j)).hom)
    obtain ⟨φ, hφ⟩ : _ ∈ LinearMap.range L := by
      refine Submodule.span_le.2 ?_ hmem
      rintro _ ⟨ψ, ψ', rfl⟩
      refine ⟨π.box.map (Prod.mkHom ψ ψ'), ?_⟩
      have h := congrArg (fun m ↦ m.f) (θ.hom.naturality (Prod.mkHom ψ ψ'))
      change (θ₁.inv ≫ T.map (π.box.map (Prod.mkHom ψ ψ'))) ≫ θ₂.hom = ψ ⊗ₘ ψ'
      rw [Category.assoc]
      exact θ₁.inv_comp_eq.2 h
    exact ⟨φ, (Linear.homCongr k θ₁ θ₂).injective (hφ.trans (Category.assoc _ _ _).symm)⟩
  choose φ hφ using hT
  refine ⟨∑ i, ∑ j, a i ≫ φ i j ≫ b' j, DrinfeldCenter.hom_ext ?_⟩
  have hsum : ∀ {x y : P.carrier} {γ : Type w} [Fintype γ] (z : γ → (x ⟶ y)),
      (H.map (∑ c, z c)).f = ∑ c, (H.map (z c)).f :=
    fun z ↦ (H ⋙ DrinfeldCenter.forget A.carrier).map_sum _ _
  have h1 : ∑ i, (H.map (a i)).f ≫ (H.map (b i)).f = 𝟙 _ := by
    refine Eq.trans ?_ ((hsum fun i ↦ a i ≫ b i).symm.trans
      ((congrArg (fun m ↦ (H.map m).f) hab).trans (by simp)))
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  have h2 : ∑ j, (H.map (a' j)).f ≫ (H.map (b' j)).f = 𝟙 _ := by
    refine Eq.trans ?_ ((hsum fun j ↦ a' j ≫ b' j).symm.trans
      ((congrArg (fun m ↦ (H.map m).f) hab').trans (by simp)))
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  change (H.map (∑ i, ∑ j, a i ≫ φ i j ≫ b' j)).f = g.f
  simp only [hsum, Functor.map_comp, DrinfeldCenter.comp_f, hφ]
  refine Eq.trans ?_ ((congrArg₂ (fun x y ↦ x ≫ g.f ≫ y) h1 h2).trans (by simp))
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  exact Finset.sum_comm

include θ hA hH hN in
/-- For a non-degenerate `A` each object of the centre with a compact carrier is a direct summand
of the value of such a functor at a compact object. -/
theorem exists_retract_map (Z : DrinfeldCenter A.carrier) [hZ : IsFinitelyPresentable.{w} Z.1] :
    ∃ p : P.carrier, IsFinitelyPresentable.{w} p ∧ Nonempty (Retract Z (H.obj p)) := by
  obtain ⟨iP, hP⟩ := BraidedTensorCat.IsBraidedFusion.of_product π hA hA
  obtain ⟨iA, hfA⟩ := hA
  let _ := iA.abelian
  let _ := iP.abelian
  obtain ⟨ι, _, x, y, hxy, i, r, hir⟩ := IsIndFusionCategory.exists_sum_pairs_of_compact k hN Z hZ
  have := Abelian.hasFiniteBiproducts (C := P.carrier)
  let e := Fintype.equivFin ι
  let f : ULift.{w} (Fin (Fintype.card ι)) → P.carrier := fun n ↦
    π.box.obj (x (e.symm n.down), y (e.symm n.down))
  have hf : IsFinitelyPresentable.{w} (⨁ f) :=
    isFinitelyPresentable_of_cofan (biproduct.isColimit f) fun n ↦
      have := (hxy (e.symm n.down)).1
      have := (hxy (e.symm n.down)).2
      π.isDeligneKellyProduct.isFinitelyPresentable_obj _ _
  have := hH.additive
  let T := H ⋙ DrinfeldCenter.forget A.carrier
  let u : ∀ n, Z ⟶ H.obj (⨁ f) := fun n ↦
    i (e.symm n.down) ≫ θ.inv.app (x (e.symm n.down), y (e.symm n.down)) ≫
      H.map (biproduct.ι f n)
  let v : ∀ n, H.obj (⨁ f) ⟶ Z := fun n ↦
    H.map (biproduct.π f n) ≫ θ.hom.app (x (e.symm n.down), y (e.symm n.down)) ≫
      r (e.symm n.down)
  refine ⟨⨁ f, hf, ⟨⟨∑ n, u n, ∑ n, v n, ?_⟩⟩⟩
  have huv : ∀ n m, u n ≫ v m = if n = m then i (e.symm n.down) ≫ r (e.symm n.down) else 0 := by
    intro n m
    refine DrinfeldCenter.hom_ext ?_
    have gen : ∀ {X₁ X₂ X₃ X₄ X₅ X₆ : A.carrier} (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) (c : X₃ ⟶ X₄)
        (d : X₄ ⟶ X₅) (g : X₅ ⟶ X₆) (t : X₆ ⟶ X₁),
        (a ≫ b ≫ c) ≫ d ≫ g ≫ t = (a ≫ b) ≫ (c ≫ d) ≫ g ≫ t := fun a b c d g t ↦ by simp
    refine (gen (i (e.symm n.down)).f
      (θ.inv.app (x (e.symm n.down), y (e.symm n.down))).f (H.map (biproduct.ι f n)).f
      (H.map (biproduct.π f m)).f (θ.hom.app (x (e.symm m.down), y (e.symm m.down))).f
      (r (e.symm m.down)).f).trans ?_
    have hT : (H.map (biproduct.ι f n)).f ≫ (H.map (biproduct.π f m)).f =
        T.map (biproduct.ι f n ≫ biproduct.π f m) := (T.map_comp _ _).symm
    split
    · subst m
      have h1 := (hT.trans (congrArg T.map (biproduct.ι_π_self f n))).trans (T.map_id _)
      have h2 := congrArg (fun m ↦ m.f)
        (θ.inv_hom_id_app (x (e.symm n.down), y (e.symm n.down)))
      refine (congrArg (fun q ↦ _ ≫ q ≫ _) h1).trans ?_
      refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ((Category.assoc _ _ _).trans ?_)
      exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h2).trans (Category.id_comp _)))
    · rename_i hnm
      have h1 := (hT.trans (congrArg T.map (biproduct.ι_π_ne f hnm))).trans (T.map_zero _ _)
      exact (congrArg (fun q ↦ _ ≫ q ≫ _) h1).trans
        ((congrArg (_ ≫ ·) zero_comp).trans comp_zero)
  rw [Preadditive.sum_comp, ← hir]
  refine Fintype.sum_equiv (Equiv.ulift.trans e.symm) _ _ fun n ↦ ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single n (fun m _ hm ↦ by
    rw [huv, if_neg (Ne.symm hm)]) (by simp), huv, if_pos rfl]
  rfl

end BraidedTensorCatProduct

end Canon
