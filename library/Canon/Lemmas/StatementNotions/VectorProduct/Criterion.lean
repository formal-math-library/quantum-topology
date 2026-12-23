import Canon.Lemmas.PrOperad.ModuleCat
import Canon.Lemmas.StatementNotions.VectorProduct.Factorisation
import Canon.PrTensor.Bimodule

/-!
# A criterion for relative tensor products with the category of vector spaces

Let a monoidal category `A` act on the vector spaces over `k` from the right and on `N` from the
left. A cocontinuous balanced functor `B` with values in the modules over a `k`-algebra `H` exhibits
these modules as the relative tensor product of the vector spaces and `N` over `A` if it satisfies
`StatementNotions.VectorProduct.IsGenerating`: `N` has enough objects `m` for which `B (k, m)` is a
finitely generated projective module and the maps `B (k, m) ⟶ B (k, n)` are the vectors of an object
of `A` that represents the maps `a ⊙ₗ m ⟶ n`.

* `StatementNotions.VectorProduct.IsGenerating.isRelativeDeligneKellyProduct`
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open ComplementaryLemmas.ModuleFunctors

open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace StatementNotions.VectorProduct

variable {k : Type u} [Field k]
  {N : Type (u + 1)} [Category.{u} N] {L : Type (u + 1)} [Category.{u} L] [Preadditive L]
  [Linear k L]

section OneVariable

variable {T T' : ModuleCat.{u} k ⥤ N ⥤ L}

/-- Transformations out of a functor that is cocontinuous in the vector space agree as soon as they
agree at the ground field. -/
theorem natTrans_ext_of_app_field (hT : ∀ n, IsCocontinuousLinear k (T.flip.obj n)) {α β : T ⟶ T'}
    (h : α.app (ModuleCat.of k k) = β.app (ModuleCat.of k k)) : α = β := by
  ext V n
  have := (hT n).2.2
  have h' : ((flipFunctor _ _ _).map α).app n = ((flipFunctor _ _ _).map β).app n :=
    natTrans_ext_of_app_ring (G := T.flip.obj n) (G' := T'.flip.obj n)
      (congrArg (fun θ => θ.app n) h)
  exact congrArg (fun θ => θ.app V) h'

variable [HasColimitsOfSize.{u, u} L]

/-- Every transformation at the ground field extends. -/
theorem exists_natTrans_app_field (hT : ∀ n, IsCocontinuousLinear k (T.flip.obj n))
    (hT' : ∀ n, IsCocontinuousLinear k (T'.flip.obj n))
    (f : T.obj (ModuleCat.of k k) ⟶ T'.obj (ModuleCat.of k k)) :
    ∃ α : T ⟶ T', α.app (ModuleCat.of k k) = f := by
  choose α hα using fun n =>
    ComplementaryLemmas.TwoVariables.exists_natTrans_app_field (hT n) (hT' n) (f.app n)
  refine ⟨(flipFunctor _ _ _).map (X := T.flip) (Y := T'.flip)
    { app := α, naturality := fun n n' g => ?_ }, NatTrans.ext (funext hα)⟩
  have := (hT n).2.2
  refine natTrans_ext_of_app_ring ?_
  change (T.obj (ModuleCat.of k k)).map g ≫ (α n').app (ModuleCat.of k k) =
    (α n).app (ModuleCat.of k k) ≫ (T'.obj (ModuleCat.of k k)).map g
  rw [hα, hα, f.naturality]

/-- Every isomorphism at the ground field extends. -/
theorem exists_natIso_app_field (hT : ∀ n, IsCocontinuousLinear k (T.flip.obj n))
    (hT' : ∀ n, IsCocontinuousLinear k (T'.flip.obj n))
    (i : T.obj (ModuleCat.of k k) ≅ T'.obj (ModuleCat.of k k)) :
    ∃ φ : T ≅ T', φ.hom.app (ModuleCat.of k k) = i.hom := by
  obtain ⟨α, hα⟩ := exists_natTrans_app_field hT hT' i.hom
  obtain ⟨β, hβ⟩ := exists_natTrans_app_field hT' hT i.inv
  exact ⟨⟨α, β, natTrans_ext_of_app_field hT ((congrArg₂ (· ≫ ·) hα hβ).trans i.hom_inv_id),
    natTrans_ext_of_app_field hT' ((congrArg₂ (· ≫ ·) hβ hα).trans i.inv_hom_id)⟩, hα⟩

end OneVariable

variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  [MonoidalRightAction A (ModuleCat.{u} k)] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]

/-- A transformation that commutes with the insertions is balanced. -/
theorem balancing_hom_comp_app {F F' : TensorCat.BalancedFunctor k A (ModuleCat.{u} k) N L}
    (hF : IsCocontinuousBilinear k F.functor)
    (hA : ∀ a : A, IsCocontinuousLinear k
      ((MonoidalRightAction.curriedAction A (ModuleCat.{u} k)).obj a))
    (φ : F.functor ⟶ F'.functor)
    (hφ : ∀ {a : A} (x : ModuleCat.of k k ⟶ ModuleCat.of k k ⊙ᵣ a) (n : N),
      insertion F x n ≫ (φ.app (ModuleCat.of k k)).app (a ⊙ₗ n) =
        (φ.app (ModuleCat.of k k)).app n ≫ insertion F' x n)
    (V : ModuleCat.{u} k) (a : A) (n : N) :
    (F.balancing V a n).hom ≫ (φ.app V).app (a ⊙ₗ n) =
      (φ.app (V ⊙ᵣ a)).app n ≫ (F'.balancing V a n).hom := by
  have := ((hA a).comp k (hF.2 n)).2.2
  have h₁ {V V' : ModuleCat.{u} k} (f : V ⟶ V') : (F.functor.map (f ⊵ᵣ a)).app n ≫
      (F.balancing V' a n).hom ≫ (φ.app V').app (a ⊙ₗ n) =
        ((F.balancing V a n).hom ≫ (φ.app V).app (a ⊙ₗ n)) ≫ (F'.functor.map f).app (a ⊙ₗ n) := by
    have h := congrArg (fun t => t.app (a ⊙ₗ n)) (φ.naturality f)
    simp only [NatTrans.comp_app] at h
    rw [map_actionHomLeft_balancing_assoc, h, Category.assoc]
  have h₂ {V V' : ModuleCat.{u} k} (f : V ⟶ V') : (F.functor.map (f ⊵ᵣ a)).app n ≫
      (φ.app (V' ⊙ᵣ a)).app n ≫ (F'.balancing V' a n).hom =
        ((φ.app (V ⊙ᵣ a)).app n ≫ (F'.balancing V a n).hom) ≫ (F'.functor.map f).app (a ⊙ₗ n) := by
    have h := congrArg (fun t => t.app n) (φ.naturality (f ⊵ᵣ a))
    simp only [NatTrans.comp_app] at h
    rw [reassoc_of% h, map_actionHomLeft_balancing, Category.assoc]
  have h₃ (x : ModuleCat.of k k ⟶ ModuleCat.of k k ⊙ᵣ a) : (F.functor.map x).app n ≫
      (F.balancing _ a n).hom ≫ (φ.app (ModuleCat.of k k)).app (a ⊙ₗ n) =
        (F.functor.map x).app n ≫ (φ.app _).app n ≫ (F'.balancing _ a n).hom := by
    have h := congrArg (fun t => t.app n) (φ.naturality x)
    simp only [NatTrans.comp_app] at h
    have h' := hφ x n
    rw [insertion, insertion, Category.assoc] at h'
    rw [h', reassoc_of% h]
  let S : ModuleCat.{u} k ⥤ L :=
    (MonoidalRightAction.curriedAction A (ModuleCat.{u} k)).obj a ⋙ F.functor.flip.obj n
  have h : (⟨fun V => (F.balancing V a n).hom ≫ (φ.app V).app (a ⊙ₗ n), fun _ _ f => h₁ f⟩ :
      S ⟶ F'.functor.flip.obj (a ⊙ₗ n)) =
        ⟨fun V => (φ.app (V ⊙ᵣ a)).app n ≫ (F'.balancing V a n).hom, fun _ _ f => h₂ f⟩ :=
    natTrans_ext_of_app_ring (G := S) <|
      ComplementaryLemmas.TwoVariables.hom_ext_of_element (hF.2 n) fun x => h₃ (element x)
  exact congrArg (fun t => t.app V) h

variable {H : Type u} [Ring H] [Algebra k H]
  {B : TensorCat.BalancedFunctor k A (ModuleCat.{u} k) N (ModuleCat.{u} H)}
  {P : ObjectProperty N}

/-- The insertions of the composite of a balanced functor and a functor are the images of its
insertions. -/
theorem map_insertion_eq (hB : IsCocontinuousBilinear k B.functor)
    (G : (cocontinuousLinear k (ModuleCat.{u} H) L).FullSubcategory) {a : A}
    (x : ModuleCat.of k k ⟶ ModuleCat.of k k ⊙ᵣ a) (n : N) :
    G.obj.map (insertion B x n) = insertion ((postcompBalanced k L B hB).obj G).obj x n :=
  G.obj.map_comp _ _

/-- **The criterion**: a balanced functor with enough objects that have inner Homs and projective
values exhibits the modules as the relative tensor product. -/
theorem IsGenerating.isRelativeDeligneKellyProduct (h : IsGenerating B P)
    (hB : IsCocontinuousBilinear k B.functor)
    (hA : ∀ a : A, IsCocontinuousLinear k
      ((MonoidalRightAction.curriedAction A (ModuleCat.{u} k)).obj a)) :
    IsRelativeDeligneKellyProduct k B := by
  refine ⟨isLocallyPresentable_moduleCat H, hB, fun L _ _ _ hL => ?_⟩
  have : HasColimitsOfSize.{u, u} L := by
    obtain ⟨κ, hκ, h⟩ := hL.exists_cardinal
    infer_instance
  obtain ⟨t, ht, s, r, hsr⟩ := h.exists_retract
  exact
    { faithful := ⟨fun {G G'} θ θ' e => by
        have := G.property.2.2
        have h₀ : θ.hom.app ((atField B).obj t) = θ'.hom.app ((atField B).obj t) :=
          congrArg (fun η => (η.hom.natTrans.app (ModuleCat.of k k)).app t) e
        have h₁ (η : G.obj ⟶ G'.obj) : η.app (ModuleCat.of H H) =
            G.obj.map s ≫ η.app ((atField B).obj t) ≫ G'.obj.map r := by
          rw [η.naturality_assoc, ← G'.obj.map_comp, hsr, G'.obj.map_id, Category.comp_id]
        refine ObjectProperty.hom_ext _ (natTrans_ext_of_app_ring ?_)
        rw [h₁, h₁, h₀]⟩
      full := ⟨fun {G G'} τ => by
        have := G.property.2.2
        let σ (n : N) : G.obj.obj ((atField B).obj n) ⟶ G'.obj.obj ((atField B).obj n) :=
          (τ.hom.natTrans.app (ModuleCat.of k k)).app n
        have hσ {m n : N} (hm : P m) (f : (atField B).obj m ⟶ (atField B).obj n) :
            G.obj.map f ≫ σ n = σ m ≫ G'.obj.map f := by
          obtain ⟨b, y, p, rfl⟩ := (h.hasInnerHom hm n).exists_eq f
          have h₁ : G.obj.map (insertion B y m) ≫ σ (b ⊙ₗ m) =
              σ m ≫ G'.obj.map (insertion B y m) := by
            rw [map_insertion_eq hB, map_insertion_eq hB]
            exact insertion_hom τ.hom y m
          have h₂ : G.obj.map ((atField B).map p) ≫ σ n =
              σ (b ⊙ₗ m) ≫ G'.obj.map ((atField B).map p) :=
            (τ.hom.natTrans.app (ModuleCat.of k k)).naturality p
          rw [Functor.map_comp, Functor.map_comp, Category.assoc, h₂, reassoc_of% h₁]
        have hs (v : ModuleCat.of H H ⟶ ModuleCat.of H H) :
            G.obj.map v ≫ G.obj.map s ≫ σ t ≫ G'.obj.map r =
              (G.obj.map s ≫ σ t ≫ G'.obj.map r) ≫ G'.obj.map v := by
          have e := G.obj.map s ≫= hσ ht (r ≫ v ≫ s) =≫ G'.obj.map r
          rw [Category.assoc, Category.assoc, ← G.obj.map_comp_assoc, ← G'.obj.map_comp,
            reassoc_of% hsr, Category.assoc, Category.assoc, hsr, Category.comp_id] at e
          rw [← G.obj.map_comp_assoc, e, Category.assoc, Category.assoc, ← G'.obj.map_comp]
        obtain ⟨α, hα⟩ := exists_natTrans_app_ring G.property G'.property
          (G.obj.map s ≫ σ t ≫ G'.obj.map r) fun a => hs _
        refine ⟨ObjectProperty.homMk α, ObjectProperty.hom_ext _ (TensorCat.BalancedFunctor.Hom.ext
          (natTrans_ext_of_app_field ((postcompBalanced k L B hB).obj G).property.2
            (NatTrans.ext (funext fun n => hom_ext_of_element (G := G.obj) fun v => ?_))))⟩
        change G.obj.map v ≫ α.app _ = G.obj.map v ≫ σ n
        rw [α.naturality, hα, Category.assoc, Category.assoc, ← G'.obj.map_comp, ← hσ ht,
          ← G.obj.map_comp_assoc, reassoc_of% hsr]⟩
      essSurj := ⟨fun Γ => by
        obtain ⟨G, α, hG, hα⟩ := h.exists_factorisation hB Γ.obj Γ.property
        let Γ' := (postcompBalanced k L B hB).obj ⟨G, hG⟩
        obtain ⟨φ, hφ⟩ := exists_natIso_app_field Γ'.property.2 Γ.property.2 α
        refine ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _ (TensorCat.BalancedFunctor.isoMk φ
          (balancing_hom_comp_app Γ'.property hA φ.hom fun x n => ?_))⟩⟩
        rw [hφ, ← map_insertion_eq hB]
        exact hα x n⟩ }

end StatementNotions.VectorProduct
