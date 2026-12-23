import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Comparison
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.InducedModule

/-!
# Balanced products with a freely generated factor

A monoidal category acting on itself gives the balanced Deligne–Kelly product of itself with any
module category, by the action. Hence, if an object `e` generates a module category freely, then
fixing `e` in any balanced Deligne–Kelly product out of it gives an equivalence from the other
factor: the converse of the criterion for products with a free factor.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u

variable {k : Type w} [CommRing k]
  {A : Type u} [Category.{v} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]

namespace BalancedFunctor

/-- A left action, right exact linear in each variable, as a balanced functor out of the acting
category and the module category. -/
def ofLeftAction [MonoidalLeftAction A N]
    (h₁ : ∀ a : A, IsRightExactLinear k (MonoidalLeftAction.actionLeft N a))
    (h₂ : ∀ n : N, IsRightExactLinear k (MonoidalLeftAction.actionRight A n : A ⥤ N)) :
    letI := MonoidalCategory.selRightfAction A
    BalancedFunctor k A A N N :=
  letI := MonoidalCategory.selRightfAction A
  { toFunctor := MonoidalLeftAction.curriedAction A N
    rightExactLinear_left := h₁
    rightExactLinear_right := h₂
    balance := fun a b n ↦ αₗ a b n
    balance_naturality_left := fun {a a'} f b n ↦ by
      change (f ▷ b) ⊵ₗ n ≫ (αₗ a' b n).hom = (αₗ a b n).hom ≫ f ⊵ₗ (b ⊙ₗ n)
      simp
    balance_naturality_middle := fun a {b b'} f n ↦ by
      change (a ◁ f) ⊵ₗ n ≫ (αₗ a b' n).hom = (αₗ a b n).hom ≫ a ⊴ₗ (f ⊵ₗ n)
      simp
    balance_naturality_right := fun a b {n n'} f ↦ by
      change (a ⊗ b) ⊴ₗ f ≫ (αₗ a b n').hom = (αₗ a b n).hom ≫ a ⊴ₗ (b ⊴ₗ f)
      simp
    pentagon := fun a b b' n ↦ by
      change (αₗ a (b ⊗ b') n).hom ≫ a ⊴ₗ (αₗ b b' n).hom =
        (α_ a b b').inv ⊵ₗ n ≫ (αₗ (a ⊗ b) b' n).hom ≫ (αₗ a b (b' ⊙ₗ n)).hom
      simp [← MonoidalLeftAction.associator_actionHom]
    triangle := fun a n ↦ by
      change (αₗ a (𝟙_ A) n).hom ≫ a ⊴ₗ (λₗ n).hom = (ρ_ a).hom ⊵ₗ n
      simp }

variable [MonoidalLeftAction A N] [IsLocallyPresentable.{v} M] [IsLocallyPresentable.{v} N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {B : BalancedFunctor k A M N P}

/-- The action exhibits a module category as the balanced Deligne–Kelly product of the acting
category with itself. -/
theorem isBalancedDeligneKellyProduct_ofLeftAction
    (h₁ : ∀ a : A, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft N a))
    (h₂ : ∀ n : N, IsCocontinuousLinear k (MonoidalLeftAction.actionRight A n : A ⥤ N)) :
    letI := MonoidalCategory.selRightfAction A
    (ofLeftAction (fun a ↦ (h₁ a).isRightExactLinear) fun n ↦
      (h₂ n).isRightExactLinear).IsBalancedDeligneKellyProduct := by
  let := MonoidalCategory.selRightfAction A
  have : ((MonoidalRightAction.curriedAction A A).flip.obj (𝟙_ A)).IsEquivalence :=
    Functor.isEquivalence_of_iso (leftUnitorNatIso A).symm
  have : ((ofLeftAction (fun a ↦ (h₁ a).isRightExactLinear) fun n ↦
      (h₂ n).isRightExactLinear).toFunctor.obj (𝟙_ A)).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := 𝟭 N)
      (NatIso.ofComponents (fun n ↦ (λₗ n).symm) fun f ↦ by
        change f ≫ (λₗ _).inv = (λₗ _).inv ≫ 𝟙_ A ⊴ₗ f
        simp)
  exact isBalancedDeligneKellyProduct_of_isEquivalence_left (𝟙_ A) ⟨h₁, h₂⟩

/-- If `e` generates `M` freely, fixing it in a balanced Deligne–Kelly product out of `M` and `N`
gives an equivalence from `N`. -/
theorem IsBalancedDeligneKellyProduct.isEquivalence_obj (hB : B.IsBalancedDeligneKellyProduct)
    (e : M) [((MonoidalRightAction.curriedAction A M).flip.obj e).IsEquivalence]
    (hM : ∀ a : A, IsCocontinuousLinear k (MonoidalRightAction.actionRight M a))
    (hM' : ∀ m : M, IsCocontinuousLinear k (MonoidalRightAction.actionLeft A m : A ⥤ M))
    (hN : ∀ a : A, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft N a))
    (hN' : ∀ n : N, IsCocontinuousLinear k (MonoidalLeftAction.actionRight A n : A ⥤ N)) :
    (B.toFunctor.obj e).IsEquivalence := by
  let := MonoidalCategory.selRightfAction A
  let j : A ⥤ M := (MonoidalRightAction.curriedAction A M).flip.obj e
  let α : ∀ q r : A, e ⊙ᵣ (q ⊗ r) ≅ (e ⊙ᵣ q) ⊙ᵣ r := fun q r ↦ αᵣ e q r
  have hnr' : ∀ q {r r' : A} (f : r ⟶ r'),
      e ⊴ᵣ (q ◁ f) ≫ (α q r').hom = (α q r).hom ≫ (e ⊙ᵣ q) ⊴ᵣ f := fun q r r' f ↦ by simp [α]
  have hnl' : ∀ {q q' : A} (f : q ⟶ q') r,
      e ⊴ᵣ (f ▷ r) ≫ (α q' r).hom = (α q r).hom ≫ (e ⊴ᵣ f) ⊵ᵣ r := fun f r ↦ by simp [α]
  have hnr : ∀ q {r r' : A} (f : r ⟶ r'),
      (e ⊙ᵣ q) ⊴ᵣ f ≫ (α q r').inv = (α q r).inv ≫ e ⊴ᵣ (q ◁ f) := fun q r r' f ↦ by simp [α]
  have hnl : ∀ {q q' : A} (f : q ⟶ q') r,
      (e ⊴ᵣ f) ⊵ᵣ r ≫ (α q' r).inv = (α q r).inv ≫ e ⊴ᵣ (f ▷ r) := fun f r ↦ by simp [α]
  have hassoc' : ∀ q r r' : A,
      (α q (r ⊗ r')).hom ≫ (e ⊙ᵣ q) ⊴ᵣ 𝟙 (r ⊗ r') ≫ (αᵣ (e ⊙ᵣ q) r r').hom =
        e ⊴ᵣ (α_ q r r').inv ≫ (α (q ⊗ r) r').hom ≫ (α q r).hom ⊵ᵣ r' := fun q r r' ↦ by
    rw [← cancel_epi (e ⊴ᵣ (α_ q r r').hom)]
    simp [α]
  have hassoc : ∀ q r r' : A,
      (α q (r ⊗ r')).inv ≫ e ⊴ᵣ (α_ q r r').inv =
        ((e ⊙ᵣ q) ⊴ᵣ 𝟙 (r ⊗ r') ≫ (αᵣ (e ⊙ᵣ q) r r').hom) ≫ (α q r).inv ⊵ᵣ r' ≫
          (α (q ⊗ r) r').inv := fun q r r' ↦ by
    rw [← cancel_mono (α (q ⊗ r) r').hom, ← cancel_epi (α q (r ⊗ r')).hom,
      ← cancel_mono ((α q r).hom ⊵ᵣ r')]
    simpa using (hassoc' q r r').symm
  have hunit : ∀ q : A, (e ⊙ᵣ q) ⊴ᵣ 𝟙 _ ≫ (ρᵣ (e ⊙ᵣ q)).hom =
      (α q (𝟙_ A)).inv ≫ e ⊴ᵣ (ρ_ q).hom := fun q ↦ by simp [α]
  have hunit' : ∀ q : A, (ρᵣ (e ⊙ᵣ q)).inv ≫ (e ⊙ᵣ q) ⊴ᵣ 𝟙 _ =
      e ⊴ᵣ (ρ_ q).inv ≫ (α q (𝟙_ A)).hom := fun q ↦ by
    rw [← cancel_epi (e ⊴ᵣ (ρ_ q).hom), MonoidalRightAction.actionHomRight_hom_inv_assoc]
    simp [α]
  let hj : letI := restrictRightAction (𝟭 A) M; j.RightLinear A :=
    letI := restrictRightAction (𝟭 A) M
    { μᵣ := fun q r ↦ (α q r).inv
      μᵣ_naturality_right := fun q {r r'} f ↦ hnr q f
      μᵣ_naturality_left := fun {q q'} f r ↦ hnl f r
      μᵣ_associativity := fun q r r' ↦ hassoc q r r'
      μᵣ_unitality := fun q ↦ hunit q
      δᵣ := fun q r ↦ (α q r).hom
      δᵣ_naturality_right := fun q {r r'} f ↦ hnr' q f
      δᵣ_naturality_left := fun {q q'} f r ↦ hnl' f r
      δᵣ_associativity := fun q r r' ↦ hassoc' q r r'
      δᵣ_unitality_inv := fun q ↦ hunit' q
      μᵣ_comp_δᵣ := fun q r ↦ (α q r).inv_hom_id
      δᵣ_comp_μᵣ := fun q r ↦ (α q r).hom_inv_id }
  have hj' : IsCocontinuousLinear k j := hM' e
  have h₁ : ∀ a : A, IsRightExactLinear k (MonoidalRightAction.actionRight M a) :=
    fun a ↦ (hM a).isRightExactLinear
  have h₂ : ∀ m : M, IsRightExactLinear k (MonoidalRightAction.actionLeft A m : A ⥤ M) :=
    fun m ↦ (hM' m).isRightExactLinear
  have hG : letI := restrictLeftAction (𝟭 A) A
      (inducedBalanced (𝟭 A) j hj h₁ h₂ hj'.isRightExactLinear).IsBalancedDeligneKellyProduct := by
    let := restrictLeftAction (𝟭 A) A
    have : ((MonoidalRightAction.curriedAction A A).flip.obj (𝟙_ A)).IsEquivalence :=
      Functor.isEquivalence_of_iso (leftUnitorNatIso A).symm
    have : ((inducedBalanced (𝟭 A) j hj h₁ h₂ hj'.isRightExactLinear).toFunctor.obj
        (𝟙_ A)).IsEquivalence :=
      Functor.isEquivalence_of_iso (F := j) (NatIso.ofComponents
        (fun q ↦ (MonoidalRightAction.actionLeft A e).mapIso (λ_ q).symm ≪≫ αᵣ e (𝟙_ A) q)
        fun {q q'} f ↦ by
          change e ⊴ᵣ f ≫ e ⊴ᵣ (λ_ q').inv ≫ (αᵣ e (𝟙_ A) q').hom =
            (e ⊴ᵣ (λ_ q).inv ≫ (αᵣ e (𝟙_ A) q).hom) ≫ (e ⊙ᵣ 𝟙_ A) ⊴ᵣ f
          rw [Category.assoc, ← hnr' (𝟙_ A) f, ← MonoidalRightAction.actionHomRight_comp_assoc,
            ← MonoidalRightAction.actionHomRight_comp_assoc, leftUnitor_inv_naturality])
    refine isBalancedDeligneKellyProduct_of_isEquivalence_left (𝟙_ A)
      ⟨fun q ↦ hM' (j.obj q), fun q ↦ ?_⟩
    obtain ⟨_, _, _⟩ := hj'
    obtain ⟨_, _, _⟩ := hM q
    exact ⟨inferInstanceAs (j ⋙ MonoidalRightAction.actionRight M q).Additive,
      inferInstanceAs ((j ⋙ MonoidalRightAction.actionRight M q).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{v, v}
        (j ⋙ MonoidalRightAction.actionRight M q))⟩
  have := hB.isLocallyPresentable
  have hB' := (isBalancedDeligneKellyProduct_restrictAlong_iff (g := 𝟭 A) (hj' := hj') hG hM hN'
    hN ⟨B, hB.isCocontinuousBilinear⟩).2 hB
  let F₀ : N ⥤ P := B.toFunctor.obj (e ⊙ᵣ 𝟙_ A)
  let κ : F₀ ≅ B.toFunctor.obj e := B.toFunctor.mapIso (ρᵣ e)
  let := restrictLeftAction (𝟭 A) N
  have hN₀ : ∀ a : A, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft N a) := fun a ↦ hN a
  have hN₀' : ∀ n : N, IsCocontinuousLinear k (MonoidalLeftAction.actionRight A n : A ⥤ N) :=
    fun n ↦ hN' n
  have h₀ := isBalancedDeligneKellyProduct_ofLeftAction (A := A) (N := N) hN₀ hN₀'
  obtain ⟨G, hG', ⟨i⟩⟩ := h₀.exists_equivalence hB'
  let η : ((ofLeftAction (fun a ↦ (hN₀ a).isRightExactLinear) fun n ↦
      (hN₀' n).isRightExactLinear).toFunctor.obj (𝟙_ A) ⋙ G.functor) ≅
      F₀ :=
    { hom := i.hom.toNatTrans.app (𝟙_ A)
      inv := i.inv.toNatTrans.app (𝟙_ A)
      hom_inv_id := congrArg (fun t ↦ BalancedTransformation.toNatTrans t |>.app (𝟙_ A))
        i.hom_inv_id
      inv_hom_id := congrArg (fun t ↦ BalancedTransformation.toNatTrans t |>.app (𝟙_ A))
        i.inv_hom_id }
  have : ((ofLeftAction (fun a ↦ (hN₀ a).isRightExactLinear) fun n ↦
      (hN₀' n).isRightExactLinear).toFunctor.obj (𝟙_ A)).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := 𝟭 N)
      (NatIso.ofComponents (fun n ↦ (λₗ n).symm) fun f ↦ by
        change f ≫ (λₗ _).inv = (λₗ _).inv ≫ 𝟙_ A ⊴ₗ f
        simp)
  exact Functor.isEquivalence_of_iso (η ≪≫ κ)

end BalancedFunctor

end Canon
