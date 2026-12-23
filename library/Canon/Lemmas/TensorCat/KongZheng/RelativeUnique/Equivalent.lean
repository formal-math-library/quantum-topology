/-
The relative product of monoidal bimodules is unique up to equivalence.
-/
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.KongZheng.RelativeUnique.Descent
import Canon.Lemmas.TensorCat.KongZheng.RelativeUnique.Exact
import Canon.Lemmas.TensorCat.KongZheng.RelativeUnique.HalfBraiding
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.TensorCat.CentralBimoduleProduct

/-!
# Uniqueness of the relative product of monoidal bimodules

* `TensorCat.CentralBimodule.RelativeProduct.isEquivalent_of_isRightExactBilinear`: two relative
  products of the same monoidal bimodules are equivalent when the tensor products of their carriers
  are right exact.
* `TensorCat.CentralBimodule.RelativeProduct.isEquivalent`: so they are when the carrier of the
  second is locally finite and semisimple.
-/

noncomputable section

namespace TensorCat.CentralBimodule

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

attribute [local instance] sectLUnitMonoidal sectRUnitMonoidal endofunctorMonoidalCategory
  leftAction rightAction

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] {B : Type u} [Category.{v} B] [Preadditive B]
  [Linear k B] [MonoidalCategory B] [BraidedCategory B] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  {P : CentralBimodule.{w, v, u} k A B} {Q : CentralBimodule.{w, v, u} k B C}
  {R R' : CentralBimodule.{w, v, u} k A C}

/-- **Uniqueness of relative products.** Two relative products of the monoidal bimodules `P`
and `Q` whose tensor products are right exact in each variable are equivalent monoidal
bimodules. -/
theorem RelativeProduct.isEquivalent_of_isRightExactBilinear
    (hR : IsRightExactBilinear k (curriedTensor R.carrier))
    (hR' : IsRightExactBilinear k (curriedTensor R'.carrier))
    (h : RelativeProduct P Q R) (h' : RelativeProduct P Q R') : R.IsEquivalent R' := by
  obtain ⟨e, he, ⟨φ⟩⟩ :=
    h.isRelativeDeligneProduct.exists_equivalence h'.isRelativeDeligneProduct
  let := h.monoidal
  let := h'.monoidal
  let G : R.carrier ⥤ R'.carrier := e.functor
  have : e.functor.Additive := he.1
  have : e.functor.Linear k := he.2.1
  have hL := h'.isRelativeDeligneProduct.abelian
  let U := Functor.uncurry.obj h.balanced.functor
  let U' := Functor.uncurry.obj h'.balanced.functor
  let E : U ⋙ G ≅ U' :=
    NatIso.ofComponents (fun p => ((BalancedFunctor.functorIso φ).app p.1).app p.2)
      fun {p p'} f => by
        have h1 := congrArg (fun t => t.app p.2)
          ((BalancedFunctor.functorIso φ).hom.naturality f.1)
        have h2 := ((BalancedFunctor.functorIso φ).hom.app p'.1).naturality f.2
        change e.functor.map ((h.balanced.functor.map f.1).app p.2 ≫
            (h.balanced.functor.obj p'.1).map f.2) ≫ _ =
          _ ≫ (h'.balanced.functor.map f.1).app p.2 ≫ (h'.balanced.functor.obj p'.1).map f.2
        rw [Functor.map_comp, Category.assoc]
        exact ((congrArg (_ ≫ ·) h2).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) h1).trans (Category.assoc _ _ _))))
  -- functors out of `R` and into `R'` built from the tensor products are right exact linear
  let good : (R.carrier ⥤ R'.carrier) → Prop := IsRightExactLinear k
  have hr : ∀ {H : R.carrier ⥤ R'.carrier}, good H → ∀ z, good (H ⋙ tensorRight z) :=
    fun hH z => hH.comp (hR'.2 z)
  have hl : ∀ {H : R.carrier ⥤ R'.carrier}, good H → ∀ z, good (H ⋙ tensorLeft z) :=
    fun hH z => hH.comp (hR'.1 z)
  have hr' : ∀ {H : R.carrier ⥤ R'.carrier}, good H → ∀ z, good (tensorRight z ⋙ H) :=
    fun hH z => (hR.2 z).comp hH
  have hl' : ∀ {H : R.carrier ⥤ R'.carrier}, good H → ∀ z, good (tensorLeft z ⋙ H) :=
    fun hH z => (hR.1 z).comp hH
  have hnat : ∀ {p p' : P.carrier × Q.carrier} (f : p ⟶ p'),
      G.map (U.map f) ≫ E.hom.app p' = E.hom.app p ≫ U'.map f := fun f => E.hom.naturality f
  have hbal : ∀ (x : P.carrier) (b : B) (y : Q.carrier),
      G.map (h.balanced.balancing x b y).hom ≫ E.hom.app (x, b ⊙ₗ y) =
        E.hom.app (x ⊙ᵣ b, y) ≫ (h'.balanced.balancing x b y).hom := fun x b y => φ.hom.comm x b y
  have hresp : ∀ (x : P.carrier) (b : B) (y : Q.carrier),
      MonoidalDescent.IsRespected E (a := (x ⊙ᵣ b, y)) (a' := (x, b ⊙ₗ y))
        (h.balanced.balancing x b y).hom := by
    intro x b y a
    refine ⟨MonoidalDescent.whiskerRight_tensorIso E (a := (x ⊙ᵣ b, y)) (a' := (x, b ⊙ₗ y))
        (hbal x b y) a ?_
        (h.balancing_tensor_left x a.1 b y a.2) (h'.balancing_tensor_left x a.1 b y a.2),
      MonoidalDescent.whiskerLeft_tensorIso E (a := (x ⊙ᵣ b, y)) (a' := (x, b ⊙ₗ y))
        (hbal x b y) a ?_
        (h.balancing_tensor_right a.1 x b a.2 y) (h'.balancing_tensor_right a.1 x b a.2 y)⟩
    · exact MonoidalDescent.map_comp₃ E (hnat (Prod.mkHom _ _)) (hbal (x ⊗ a.1) b (y ⊗ a.2))
        (hnat (Prod.mkHom _ _))
    · exact MonoidalDescent.map_comp₃ E (hnat (Prod.mkHom _ _)) (hbal (a.1 ⊗ x) b (a.2 ⊗ y))
        (hnat (Prod.mkHom _ _))
  have hext : ∀ {H H' : R.carrier ⥤ R'.carrier}, good H → good H' → ∀ (α β : H ⟶ H'),
      (∀ a, α.app (U.obj a) = β.app (U.obj a)) → α = β := fun hH hH' _ _ heq =>
    h.isRelativeDeligneProduct.natTrans_ext hL hH hH' fun x y => heq (x, y)
  obtain ⟨hG, hE⟩ := MonoidalDescent.exists_monoidal E good he hr hl hr' hl' hext
    fun {H H'} hH hH' θ hθ => by
      obtain ⟨ψ, hψ⟩ := h.isRelativeDeligneProduct.exists_iso hL hH hH' (fun x y => θ (x, y))
        (fun {x x' y y'} f g => hθ (a := (x, y)) (a' := (x', y')) (U.map (Prod.mkHom f g))
          (MonoidalDescent.isRespected_map E _))
        (fun x b y => hθ (a := (x ⊙ᵣ b, y)) (a' := (x, b ⊙ₗ y)) _ (hresp x b y))
      exact ⟨ψ, fun a => hψ a.1 a.2⟩
  have : G.IsEquivalence := inferInstanceAs e.functor.IsEquivalence
  refine ⟨G, hG, ⟨he.1, he.2.1, inferInstance,
    PreservesFiniteLimits.mk fun J _ _ => inferInstance, he.2.2⟩, inferInstance, ?_⟩
  let q := (P.left ⋙ DrinfeldCenter.forget P.carrier).prod
    (Q.right ⋙ DrinfeldCenter.forget Q.carrier)
  let ε' : R.functor ⋙ DrinfeldCenter.forget R.carrier ⋙ G ≅
      R'.functor ⋙ DrinfeldCenter.forget R'.carrier :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight h.centralIso.symm G ≪≫
      Functor.associator q U G ≪≫ Functor.isoWhiskerLeft q E ≪≫ h'.centralIso
  have := h.centralIso_isMonoidal
  have := h'.centralIso_isMonoidal
  have hε' : NatTrans.IsMonoidal ε'.hom := by
    dsimp only [ε', Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom]
    infer_instance
  refine ⟨ε', hε', fun p z => ?_⟩
  let α : G ⋙ tensorLeft (G.obj ((DrinfeldCenter.forget R.carrier).obj (R.functor.obj p))) ⟶
      G ⋙ tensorRight ((DrinfeldCenter.forget R'.carrier).obj (R'.functor.obj p)) :=
    { app := fun z => ε'.hom.app p ▷ G.obj z ≫
        (DrinfeldCenter.halfBraiding (R'.functor.obj p) (G.obj z)).hom
      naturality := fun z z' g => by
        dsimp
        rw [whisker_exchange_assoc, Category.assoc]
        exact congrArg (_ ≫ ·) ((R'.functor.obj p).snd.naturality (G.map g)) }
  let β : G ⋙ tensorLeft (G.obj ((DrinfeldCenter.forget R.carrier).obj (R.functor.obj p))) ⟶
      G ⋙ tensorRight ((DrinfeldCenter.forget R'.carrier).obj (R'.functor.obj p)) :=
    { app := fun z => μ G ((DrinfeldCenter.forget R.carrier).obj (R.functor.obj p)) z ≫
        G.map (DrinfeldCenter.halfBraiding (R.functor.obj p) z).hom ≫
          δ G z ((DrinfeldCenter.forget R.carrier).obj (R.functor.obj p)) ≫
            G.obj z ◁ ε'.hom.app p
      naturality := fun z z' g => by
        dsimp
        rw [μ_natural_right_assoc, ← Functor.map_comp_assoc]
        erw [(R.functor.obj p).snd.naturality g]
        erw [Functor.map_comp_assoc, ← δ_natural_left_assoc]
        rw [Category.assoc, Category.assoc, Category.assoc]
        exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
          (whisker_exchange _ _).symm)) }
  refine congrArg (fun t => t.app z) (hext (hl he _) (hr he _) α β fun a => ?_)
  let cp : U.obj (q.obj p) ≅ (DrinfeldCenter.forget R.carrier).obj (R.functor.obj p) :=
    h.centralIso.app p
  have hε : ε'.hom.app p = G.map cp.inv ≫ E.hom.app (q.obj p) ≫ h'.centralIso.hom.app p := by
    simp [ε', cp]
    erw [Category.id_comp]
  change ε'.hom.app p ▷ G.obj (U.obj a) ≫ _ = _ ≫ _ ≫ _ ≫ G.obj (U.obj a) ◁ ε'.hom.app p
  rw [hε]
  exact MonoidalDescent.map_halfBraiding E cp (h'.centralIso.hom.app p) _ _ _ _
    (h.centralIso_halfBraiding p a.1 a.2) (h'.centralIso_halfBraiding p a.1 a.2)
    ((R'.functor.obj p).snd.naturality (E.hom.app a))

/-- Two relative products of the monoidal bimodules `P` and `Q` are equivalent monoidal bimodules,
when the carrier of the second is locally finite and semisimple. -/
theorem RelativeProduct.isEquivalent [IsLocallyFinite k R'.carrier] [IsSemisimple R'.carrier]
    (h : RelativeProduct P Q R) (h' : RelativeProduct P Q R') : R.IsEquivalent R' := by
  obtain ⟨e, he, -⟩ := h.isRelativeDeligneProduct.exists_equivalence h'.isRelativeDeligneProduct
  have : e.functor.Additive := he.1
  have : (CategoryTheory.Equivalence.refl (C := R'.carrier)).functor.Additive :=
    inferInstanceAs (𝟭 R'.carrier).Additive
  have hM := h.isRelativeDeligneProduct.abelian
  have hL := h'.isRelativeDeligneProduct.abelian
  exact isEquivalent_of_isRightExactBilinear
    ⟨fun z => isRightExactLinear_of_equivalence_isSemisimple e hM (tensorLeft z),
      fun z => isRightExactLinear_of_equivalence_isSemisimple e hM (tensorRight z)⟩
    ⟨fun z => isRightExactLinear_of_equivalence_isSemisimple .refl hL (tensorLeft z),
      fun z => isRightExactLinear_of_equivalence_isSemisimple .refl hL (tensorRight z)⟩ h h'

end TensorCat.CentralBimodule
