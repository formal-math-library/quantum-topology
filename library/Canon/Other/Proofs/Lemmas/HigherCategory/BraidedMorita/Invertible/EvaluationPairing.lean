import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.EvaluationCentreMop

/-!
# The pairing of a non-degenerate braided fusion category through the evaluation

Let `H` be a functor from a product of a non-degenerate braided fusion category `A` and its
braiding reverse to the centre of `A` which is the functor of pairs on pure tensors. If `K`
represents the morphisms from values of `H` to the unit, the transformations from multiplication
by a compact object to the identity are exactly the crossings past the value at `K`. Moved to the
monoidal opposite, these are multiplications from the right.

See more: Brochier, Jordan, Safronov, Snyder, *Invertible braided tensor categories*; Müger,
*From subfactors to categories and topology II*, Theorem 7.10.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite

namespace Canon.BraidedTensorCatProduct

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {A P : BraidedTensorCat.{w, w, w + 1} k} (π : BraidedTensorCatProduct A A.rev P)
  (hA : A.IsBraidedFusion) (hN : A.IsNondegenerate) {H : P.carrier ⥤ DrinfeldCenter A.carrier}
  (θ : π.box ⋙ H ≅ (CentralAlgebra.id A).pairFunctor)
  (hH : IsCocontinuousLinear k (H ⋙ DrinfeldCenter.forget A.carrier))

attribute [local instance] Cardinal.fact_isRegular_aleph0 Abelian.hasFiniteBiproducts

include π θ hA hH hN

omit hN in
/-- The values at compact objects of a functor which is the functor of pairs on pure tensors have
compact carriers. -/
theorem isFinitelyPresentable_obj_fst (p : P.carrier)
    [IsFinitelyPresentable.{w} p] : IsFinitelyPresentable.{w} (H.obj p).1 := by
  obtain ⟨ι, _, s, t, hst, a, b, hab⟩ := π.exists_pure_decomposition hA p
  obtain ⟨iA, hfA⟩ := hA
  let _ := iA.abelian
  have := IsIndMultifusionCategory.isMonoidal_compact k (C := A.carrier)
  let T := H ⋙ DrinfeldCenter.forget A.carrier
  have := hH.additive
  let e := Fintype.equivFin ι
  let f : ULift.{w} (Fin (Fintype.card ι)) → A.carrier := fun n ↦
    s (e.symm n.down) ⊗ t (e.symm n.down)
  have hsimple : ∀ x : A.carrier, Simple x →
      isCardinalPresentable A.carrier Cardinal.aleph0.{w} x :=
    fun x hx ↦ IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) x hx
  have hf : IsFinitelyPresentable.{w} (⨁ f) :=
    isFinitelyPresentable_of_cofan (biproduct.isColimit f) fun n ↦
      show isCardinalPresentable A.carrier Cardinal.aleph0.{w} (f n) from
        ObjectProperty.prop_tensor (hsimple _ (hst _).1) (hsimple _ (hst _).2)
  let φ : ∀ n : ULift.{w} (Fin (Fintype.card ι)),
      T.obj (π.box.obj (s (e.symm n.down), t (e.symm n.down))) ≅ f n := fun n ↦
    (DrinfeldCenter.forget A.carrier).mapIso (θ.app (s (e.symm n.down), t (e.symm n.down)))
  refine (isCardinalPresentable A.carrier Cardinal.aleph0.{w}).prop_of_retract
    (X := T.obj p) ⟨biproduct.lift fun n ↦ T.map (a (e.symm n.down)) ≫ (φ n).hom,
      biproduct.desc fun n ↦ (φ n).inv ≫ T.map (b (e.symm n.down)), ?_⟩ hf
  have ht : ∑ n, biproduct.π f n ≫ biproduct.ι f n = 𝟙 (⨁ f) :=
    IsBilimit.total (biproduct.isBilimit f)
  rw [← Category.comp_id (biproduct.lift _), ← ht, Preadditive.comp_sum, Preadditive.sum_comp,
    ← T.map_id p, ← hab, T.map_sum]
  exact Fintype.sum_equiv (Equiv.ulift.trans e.symm) _ _ fun n ↦ by
    simp [Equiv.ulift]

/-- Crossing past the value at an object representing morphisms of values to the unit gives all
transformations from multiplication by a compact object to the identity, each once. -/
theorem bijective_crossing (K : P.carrier) (eps : (H.obj K).1 ⟶ 𝟙_ A.carrier)
    [IsFinitelyPresentable.{w} K]
    (huniv : ∀ b, Function.Bijective fun g : b ⟶ K ↦ (H.map g).f ≫ eps)
    (m : A.carrier) [hm : IsFinitelyPresentable.{w} m] :
    Function.Bijective fun f : m ⟶ (H.obj K).1 ↦
      (tensoringLeft A.carrier).map f ≫ DrinfeldCenter.crossing (H.obj K) eps := by
  have hKc := π.isFinitelyPresentable_obj_fst hA θ hH K
  have hmap := π.bijective_map hA θ hH hN
  have hret := fun Z hZ ↦ @π.exists_retract_map k _ _ _ A P hA H θ hH hN Z hZ
  obtain ⟨iA, hfA⟩ := hA
  let _ := iA.abelian
  obtain ⟨I, ε₀, hI, hIb, hIu⟩ := IsIndFusionCategory.exists_pairing_of_compact k hN
  obtain ⟨q, hq, ⟨r⟩⟩ := hret I hI
  obtain ⟨c, hc, -⟩ := hIu (H.obj K) hKc eps
  obtain ⟨g₀, hg₀⟩ := (huniv q).2 (r.r.f ≫ ε₀)
  let c' := r.i ≫ H.map g₀
  have hc' : c'.f ≫ eps = ε₀ := by
    rw [DrinfeldCenter.comp_f, Category.assoc, show (H.map g₀).f ≫ eps = _ from hg₀,
      ← Category.assoc, ← DrinfeldCenter.comp_f, r.retract, DrinfeldCenter.id_f, Category.id_comp]
  have h₁ : c ≫ c' = 𝟙 (H.obj K) := by
    obtain ⟨u, hu⟩ := (hmap K K).2 (c ≫ c')
    change H.map u = _ at hu
    rw [← hu, ← H.map_id]
    refine congrArg H.map ((huniv K).1 ?_)
    change (H.map u).f ≫ eps = (H.map (𝟙 K)).f ≫ eps
    rw [hu, DrinfeldCenter.comp_f, Category.assoc, hc', hc, H.map_id, DrinfeldCenter.id_f,
      Category.id_comp]
  have h₂ : c' ≫ c = 𝟙 I :=
    (hIu I hI ε₀).unique ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc).trans hc'))
      (Category.id_comp _)
  let e : (H.obj K).1 ≅ I.1 := (DrinfeldCenter.forget A.carrier).mapIso ⟨c, c', h₁, h₂⟩
  refine Eq.mp (congrArg Function.Bijective (funext fun f ↦ ?_))
    ((hIb m hm).comp ((Iso.homCongr (Iso.refl m) e).bijective))
  refine NatTrans.ext (funext fun x ↦ ?_)
  change (𝟙 m ≫ f ≫ e.hom) ▷ x ≫ (DrinfeldCenter.crossing I ε₀).app x =
    f ▷ x ≫ (DrinfeldCenter.crossing (H.obj K) eps).app x
  simp [e, DrinfeldCenter.crossing_app, reassoc_of% (c.comm x),
      ← MonoidalCategory.whiskerLeft_comp_assoc, hc]

/-- In the monoidal opposite, a transformation from multiplication by a compact object on the right
to the identity is, for exactly one morphism, a crossing past the value at an object representing
morphisms of values to the unit. -/
theorem existsUnique_crossing_mopFunctor (K : P.carrier)
    (e : mop (H.obj K).1 ⟶ 𝟙_ A.carrierᴹᵒᵖ) [IsFinitelyPresentable.{w} K]
    (huniv : ∀ b, Function.Bijective fun g : b ⟶ K ↦ (H.map g).f.mop ≫ e)
    (m : A.carrierᴹᵒᵖ) [IsFinitelyPresentable.{w} m] (η : tensorRight m ⟶ 𝟭 A.carrierᴹᵒᵖ) :
    ∃! f : m ⟶ mop (H.obj K).1, ∀ x, η.app x =
      x ◁ f ≫ (((H ⋙ DrinfeldCenter.mopFunctor).obj K).2.β x).inv ≫ e ▷ x ≫ (λ_ x).hom := by
  have : IsFinitelyPresentable.{w} m.unmop :=
    isCardinalPresentable_of_equivalence m _ (mopEquiv A.carrier).symm
  let η' : tensorLeft m.unmop ⟶ 𝟭 A.carrier :=
    { app := fun x ↦ (η.app (mop x)).unmop
      naturality := fun x y g ↦ congrArg Quiver.Hom.unmop (η.naturality g.mop) }
  obtain ⟨hi, hs⟩ := π.bijective_crossing hA hN θ hH K e.unmop
    (fun b ↦ ⟨fun g g' hg ↦ (huniv b).1 (MonoidalOpposite.hom_ext hg), fun u ↦
      ((huniv b).2 u.mop).imp fun g hg ↦
        show ((H.map g).f.mop ≫ e).unmop = u.mop.unmop from congrArg Quiver.Hom.unmop hg⟩) m.unmop
  obtain ⟨f, hf⟩ := hs η'
  refine ⟨f.mop, fun x ↦ MonoidalOpposite.hom_ext (congr_app hf x.unmop).symm, fun f' hf' ↦
    MonoidalOpposite.hom_ext (hi (Eq.trans ?_ hf.symm))⟩
  exact NatTrans.ext (funext fun x ↦ (congrArg Quiver.Hom.unmop (hf' (mop x))).symm)

omit [IsAlgClosed k] [CharZero k] hN hH in
/-- Each compact object of the opposite is a direct summand of the carrier of a value at a compact
object. -/
theorem exists_retract_mopFunctor_fst (x : A.carrierᴹᵒᵖ) [IsFinitelyPresentable.{w} x] :
    ∃ b : P.carrier, IsFinitelyPresentable.{w} b ∧
      Nonempty (Retract x ((H ⋙ DrinfeldCenter.mopFunctor).obj b).1) := by
  have : IsFinitelyPresentable.{w} x.unmop :=
    isCardinalPresentable_of_equivalence x _ (mopEquiv A.carrier).symm
  obtain ⟨iA, hfA⟩ := hA
  let _ := iA.abelian
  have := IsIndFiniteSemisimple.isFinitelyPresentable_unit k (C := A.carrier)
    (IsIndMultifusionCategory.preservesColimits_tensorLeft k)
    fun X hX ↦ (IsIndMultifusionCategory.hasDuals_of_compact (k := k) X hX).2
  exact ⟨π.box.obj (x.unmop, 𝟙_ A.carrier),
    π.isDeligneKellyProduct.isFinitelyPresentable_obj x.unmop (𝟙_ A.carrier),
    ⟨Retract.ofIso (CategoryTheory.mopFunctor A.carrier |>.mapIso
      ((DrinfeldCenter.forget A.carrier).mapIso (θ.app (x.unmop, 𝟙_ A.carrier)) ≪≫
        ρ_ x.unmop).symm)⟩⟩

end Canon.BraidedTensorCatProduct
