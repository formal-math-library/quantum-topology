/-
Indecomposability of a module category by direct sums and by subcategories.
-/
import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.Lemmas.TensorCat.DualNumberModules
import Canon.Lemmas.TensorCat.ModuleCategory
import Canon.TensorCat.StrongFrobenius

/-!
# Direct sums of module categories and decompositions into subcategories

A module category with binary biproducts is indecomposable for external direct sums exactly
when it has no decomposition by two classes of objects stable under the action.

* `TensorCat.ModuleProjection`: for a class of objects, a natural idempotent onto it which
  commutes with the action, with the functor to the full subcategory that it gives.
* `TensorCat.isIndecomposableModuleCategory_iff_isIndecomposableAction`: the two notions of
  indecomposability agree.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- For a class of objects `P` stable under the action: for every object a retraction onto a
member of `P` through which all morphisms to and from members of `P` factor, whose idempotent
commutes with the action. -/
structure ModuleProjection (P : ObjectProperty M)
    (hP : ∀ (c : C) (m : M), P m → P (c ⊙ₗ m)) where
  /-- The member of `P` under an object. -/
  obj : M → M
  prop : ∀ m, P (obj m)
  /-- Its inclusion. -/
  i : ∀ m, obj m ⟶ m
  /-- The retraction onto it. -/
  r : ∀ m, m ⟶ obj m
  retract : ∀ m, i m ≫ r m = 𝟙 (obj m)
  factor_from : ∀ {x m : M}, P x → ∀ g : x ⟶ m, g ≫ r m ≫ i m = g
  factor_to : ∀ {x m : M}, P x → ∀ g : m ⟶ x, r m ≫ i m ≫ g = g
  action : ∀ (c : C) (m : M), r (c ⊙ₗ m) ≫ i (c ⊙ₗ m) = c ⊴ₗ (r m ≫ i m)

namespace ModuleProjection

variable {P : ObjectProperty M} {hP : ∀ (c : C) (m : M), P m → P (c ⊙ₗ m)}
  (e : ModuleProjection P hP)

attribute [local simp] retract

/-- The retraction law, after composition with a further morphism. -/
@[local simp]
theorem retract_comp {m x : M} (g : e.obj m ⟶ x) : e.i m ≫ e.r m ≫ g = g := by
  rw [← Category.assoc, e.retract, Category.id_comp]

/-- The functor to the full subcategory given by a module projection. -/
def functor : M ⥤ P.FullSubcategory where
  obj m := ⟨e.obj m, e.prop m⟩
  map {m n} f := ObjectProperty.homMk (e.i m ≫ f ≫ e.r n)
  map_id m := P.hom_ext (by simp)
  map_comp {l m n} f g := P.hom_ext (by
    change e.i l ≫ (f ≫ g) ≫ e.r n = (e.i l ≫ f ≫ e.r m) ≫ e.i m ≫ g ≫ e.r n
    simpa only [Category.assoc] using
      congrArg (· ≫ g ≫ e.r n) (e.factor_from (e.prop l) (e.i l ≫ f)).symm)

/-- The idempotent of a module projection is natural. -/
theorem naturality {m n : M} (f : m ⟶ n) : f ≫ e.r n ≫ e.i n = e.r m ≫ e.i m ≫ f := by
  have h₁ := e.factor_to (e.prop n) (f ≫ e.r n)
  have h₂ := e.factor_from (e.prop m) (e.i m ≫ f)
  simp only [Category.assoc] at h₁ h₂
  rw [← h₂, reassoc_of% h₁]

/-- The functor of a module projection is a module functor to the restricted action. -/
@[instance_reducible]
def leftLinear :
    letI := fullSubcategoryLeftAction P hP
    e.functor.LeftLinear C :=
  letI := fullSubcategoryLeftAction P hP
  { μₗ := fun c m => ObjectProperty.homMk (c ⊴ₗ e.i m ≫ e.r (c ⊙ₗ m))
    δₗ := fun c m => ObjectProperty.homMk (e.i (c ⊙ₗ m) ≫ c ⊴ₗ e.r m)
    μₗ_naturality_left := fun {c c'} f m => P.hom_ext (by
      change f ⊵ₗ e.obj m ≫ c' ⊴ₗ e.i m ≫ e.r (c' ⊙ₗ m) =
        (c ⊴ₗ e.i m ≫ e.r (c ⊙ₗ m)) ≫ e.i _ ≫ f ⊵ₗ m ≫ e.r _
      rw [← action_exchange_assoc, Category.assoc, ← reassoc_of% (e.naturality (f ⊵ₗ m))]
      simp)
    μₗ_naturality_right := fun c {m n} f => P.hom_ext (by
      change c ⊴ₗ (e.i m ≫ f ≫ e.r n) ≫ c ⊴ₗ e.i n ≫ e.r (c ⊙ₗ n) =
        (c ⊴ₗ e.i m ≫ e.r (c ⊙ₗ m)) ≫ e.i _ ≫ c ⊴ₗ f ≫ e.r _
      have h := e.factor_from (e.prop m) (e.i m ≫ f)
      simp only [Category.assoc] at h
      rw [← actionHomRight_comp_assoc, Category.assoc, Category.assoc, h,
        actionHomRight_comp]
      simp only [Category.assoc]
      rw [← reassoc_of% (e.naturality (c ⊴ₗ f))]
      simp)
    μₗ_associativity := fun c c' m => P.hom_ext (by
      change ((c ⊗ c') ⊴ₗ e.i m ≫ e.r _) ≫ e.i _ ≫ (αₗ c c' m).hom ≫ e.r _ =
        (αₗ c c' (e.obj m)).hom ≫ c ⊴ₗ (c' ⊴ₗ e.i m ≫ e.r _) ≫ c ⊴ₗ e.i _ ≫ e.r _
      rw [← actionHomRight_comp_assoc, Category.assoc, Category.assoc, e.action c',
        ← actionHomRight_comp, ← reassoc_of% (e.naturality (αₗ c c' m).hom)]
      simp only [reassoc_of% (e.retract m)]
      simp)
    μₗ_unitality := fun m => P.hom_ext (by
      change (λₗ[C] (e.obj m)).hom =
        (𝟙_ C ⊴ₗ e.i m ≫ e.r _) ≫ e.i _ ≫ (λₗ[C] m).hom ≫ e.r m
      rw [Category.assoc, ← reassoc_of% (e.naturality (λₗ[C] m).hom)]
      simp)
    δₗ_naturality_left := fun {c c'} f m => P.hom_ext (by
      change (e.i _ ≫ f ⊵ₗ m ≫ e.r _) ≫ e.i _ ≫ c' ⊴ₗ e.r m =
        (e.i _ ≫ c ⊴ₗ e.r m) ≫ f ⊵ₗ e.obj m
      simp only [Category.assoc]
      rw [reassoc_of% (e.naturality (f ⊵ₗ m)), action_exchange]
      simp)
    δₗ_naturality_right := fun c {m n} f => P.hom_ext (by
      change (e.i _ ≫ c ⊴ₗ f ≫ e.r _) ≫ e.i _ ≫ c ⊴ₗ e.r n =
        (e.i _ ≫ c ⊴ₗ e.r m) ≫ c ⊴ₗ (e.i m ≫ f ≫ e.r n)
      simp only [Category.assoc]
      rw [reassoc_of% (e.naturality (c ⊴ₗ f)), ← actionHomRight_comp, ← actionHomRight_comp,
        e.factor_to (e.prop n) (f ≫ e.r n)]
      simp)
    δₗ_associativity := fun c c' m => P.hom_ext (by
      change (e.i _ ≫ (c ⊗ c') ⊴ₗ e.r m) ≫ (αₗ c c' (e.obj m)).hom =
        (e.i _ ≫ (αₗ c c' m).hom ≫ e.r _) ≫ (e.i _ ≫ c ⊴ₗ e.r _) ≫
          c ⊴ₗ (e.i _ ≫ c' ⊴ₗ e.r m)
      simp only [Category.assoc]
      rw [← actionHomRight_comp, reassoc_of% (e.action c' m), ← actionHomRight_comp,
        reassoc_of% (e.naturality (αₗ c c' m).hom)]
      simp)
    δₗ_unitality_inv := fun m => P.hom_ext (by
      change (λₗ[C] (e.obj m)).inv =
        (e.i m ≫ (λₗ[C] m).inv ≫ e.r _) ≫ e.i _ ≫ 𝟙_ C ⊴ₗ e.r m
      simp only [Category.assoc]
      rw [reassoc_of% (e.naturality (λₗ[C] m).inv)]
      simp)
    μₗ_comp_δₗ := fun c m => P.hom_ext (by
      change (c ⊴ₗ e.i m ≫ e.r _) ≫ e.i _ ≫ c ⊴ₗ e.r m = 𝟙 (c ⊙ₗ e.obj m)
      rw [Category.assoc, reassoc_of% (e.action c m)]
      simp only [← actionHomRight_comp]
      simp)
    δₗ_comp_μₗ := fun c m => P.hom_ext (by
      change (e.i _ ≫ c ⊴ₗ e.r m) ≫ c ⊴ₗ e.i m ≫ e.r _ = 𝟙 (e.obj _)
      rw [Category.assoc, ← actionHomRight_comp_assoc, ← e.action]
      simp) }

end ModuleProjection

section Prod

variable {M₁ : Type u₂} [Category.{v₂} M₁] [MonoidalLeftAction C M₁] {M₂ : Type u₂}
  [Category.{v₂} M₂] [MonoidalLeftAction C M₂]

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

/-- The pairing of two module functors is a module functor to the direct sum. -/
@[instance_reducible]
def prodLeftLinear (F : M ⥤ M₁) (G : M ⥤ M₂) [F.LeftLinear C] [G.LeftLinear C] :
    (F.prod' G).LeftLinear C where
  μₗ c m := (μₗ F c m, μₗ G c m)
  δₗ c m := (δₗ F c m, δₗ G c m)
  μₗ_naturality_left f m := Prod.hom_ext (μₗ_naturality_left F f m) (μₗ_naturality_left G f m)
  μₗ_naturality_right c _ _ f :=
    Prod.hom_ext (μₗ_naturality_right F c f) (μₗ_naturality_right G c f)
  μₗ_associativity c c' m :=
    Prod.hom_ext (μₗ_associativity F c c' m) (μₗ_associativity G c c' m)
  μₗ_unitality m := Prod.hom_ext (μₗ_unitality F m) (μₗ_unitality G m)
  δₗ_naturality_left f m := Prod.hom_ext (δₗ_naturality_left F f m) (δₗ_naturality_left G f m)
  δₗ_naturality_right c _ _ f :=
    Prod.hom_ext (δₗ_naturality_right F c f) (δₗ_naturality_right G c f)
  δₗ_associativity c c' m :=
    Prod.hom_ext (δₗ_associativity F c c' m) (δₗ_associativity G c c' m)
  δₗ_unitality_inv m := Prod.hom_ext (δₗ_unitality_inv F m) (δₗ_unitality_inv G m)
  μₗ_comp_δₗ c m := Prod.hom_ext (μₗ_comp_δₗ F c m) (μₗ_comp_δₗ G c m)
  δₗ_comp_μₗ c m := Prod.hom_ext (δₗ_comp_μₗ F c m) (δₗ_comp_μₗ G c m)

omit [MonoidalLeftAction C M] [MonoidalLeftAction C M₁] [MonoidalLeftAction C M₂] in
/-- An equivalence to a product category sends a zero object to a pair of zero objects. -/
theorem isZero_fst_snd_of_isEquivalence (F : M ⥤ M₁ × M₂) [F.IsEquivalence] {m : M}
    (hm : IsZero m) : IsZero (F.obj m).1 ∧ IsZero (F.obj m).2 := by
  have h : IsZero (F.obj m) :=
    ⟨fun Y => ⟨@Equiv.unique _ _ (hm.unique_to _).some
        (F.asEquivalence.toAdjunction.homEquiv m Y)⟩,
      fun Y => ⟨@Equiv.unique _ _ (hm.unique_from _).some
        (F.asEquivalence.symm.toAdjunction.homEquiv Y m).symm⟩⟩
  set a := (F.obj m).1
  set b := (F.obj m).2
  refine ⟨⟨fun Y => ⟨⟨⟨(h.to_ (Y, b)).1⟩, fun f => ?_⟩⟩,
    fun Y => ⟨⟨⟨(h.from_ (Y, b)).1⟩, fun f => ?_⟩⟩⟩,
    ⟨fun Y => ⟨⟨⟨(h.to_ (a, Y)).2⟩, fun f => ?_⟩⟩,
    fun Y => ⟨⟨⟨(h.from_ (a, Y)).2⟩, fun f => ?_⟩⟩⟩⟩
  · exact congrArg _root_.Prod.fst (h.eq_of_src ((f, 𝟙 b) : F.obj m ⟶ (Y, b)) (h.to_ _))
  · exact congrArg _root_.Prod.fst (h.eq_of_tgt ((f, 𝟙 b) : (Y, b) ⟶ F.obj m) (h.from_ _))
  · exact congrArg _root_.Prod.snd (h.eq_of_src ((𝟙 a, f) : F.obj m ⟶ (a, Y)) (h.to_ _))
  · exact congrArg _root_.Prod.snd (h.eq_of_tgt ((𝟙 a, f) : (a, Y) ⟶ F.obj m) (h.from_ _))

omit [MonoidalLeftAction C M] [MonoidalLeftAction C M₁] [MonoidalLeftAction C M₂] in
/-- An equivalence to a product of categories splits every object as a biproduct of objects
over the two factors. -/
theorem exists_splitting [Preadditive M] (F : M ⥤ M₁ × M₂) [F.IsEquivalence] {z : M}
    (hz : IsZero (F.obj z).1 ∧ IsZero (F.obj z).2) (m : M) :
    ∃ (p q : M) (b : BinaryBicone p q), IsZero (F.obj p).2 ∧ IsZero (F.obj q).1 ∧
      Nonempty b.IsBilimit ∧ Nonempty (m ≅ b.pt) := by
  let x : M₁ × M₂ := ((F.obj m).1, (F.obj z).2)
  let y : M₁ × M₂ := ((F.obj z).1, (F.obj m).2)
  let ep := F.objObjPreimageIso x
  let eq := F.objObjPreimageIso y
  have hp : IsZero (F.obj (F.objPreimage x)).2 := by
    have e := (CategoryTheory.Prod.snd M₁ M₂).mapIso ep
    exact hz.2.of_iso e
  have hq : IsZero (F.obj (F.objPreimage y)).1 := by
    have e := (CategoryTheory.Prod.fst M₁ M₂).mapIso eq
    exact hz.1.of_iso e
  let c : BinaryFan (F.objPreimage x) (F.objPreimage y) := BinaryFan.mk
    (F.preimage ((ep.inv.1, hp.from_ _) : F.obj m ⟶ F.obj (F.objPreimage x)))
    (F.preimage ((hq.from_ _, eq.inv.2) : F.obj m ⟶ F.obj (F.objPreimage y)))
  have e₁ : ep.hom.1 ≫ ep.inv.1 = 𝟙 _ := congrArg _root_.Prod.fst ep.hom_inv_id
  have e₂ : eq.hom.2 ≫ eq.inv.2 = 𝟙 _ := congrArg _root_.Prod.snd eq.hom_inv_id
  have hc : IsLimit c := BinaryFan.IsLimit.mk _
    (fun f g => F.preimage (((F.map f).1 ≫ ep.hom.1, (F.map g).2 ≫ eq.hom.2) : _ ⟶ F.obj m))
    (fun f g => F.map_injective (by
      rw [F.map_comp, Functor.map_preimage]
      simp only [c, BinaryFan.mk_fst]
      exact Prod.hom_ext (by simp [e₁]) (hp.eq_of_tgt _ _)))
    (fun f g => F.map_injective (by
      rw [F.map_comp, Functor.map_preimage]
      simp only [c, BinaryFan.mk_snd]
      exact Prod.hom_ext (hq.eq_of_tgt _ _) (by simp [e₂])))
    (fun f g u hu₁ hu₂ => F.map_injective (by
      rw [Functor.map_preimage, ← hu₁, ← hu₂]
      simp only [c, BinaryFan.mk_fst, BinaryFan.mk_snd]
      have i₁ : ep.inv.1 ≫ ep.hom.1 = 𝟙 _ := congrArg _root_.Prod.fst ep.inv_hom_id
      have i₂ : eq.inv.2 ≫ eq.hom.2 = 𝟙 _ := congrArg _root_.Prod.snd eq.inv_hom_id
      exact Prod.hom_ext (by simp [i₁]; exact (Category.comp_id _).symm)
        (by simp [i₂]; exact (Category.comp_id _).symm)))
  exact ⟨_, _, BinaryBicone.ofLimitCone hc, hp, hq,
    ⟨binaryBiconeIsBilimitOfLimitConeOfIsLimit hc⟩, ⟨Iso.refl _⟩⟩

end Prod

section Decomposition

variable {P Q : ObjectProperty M}

/-- A splitting of every object into a member of `P` and a member of `Q`, with no nonzero
morphisms between members of the two stable classes, gives a module projection onto `P`. -/
def ModuleProjection.ofSplitting (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [Preadditive M] [Linear k M] [ActionLinear k C M]
    (hP : ∀ (c : C) (m : M), P m → P (c ⊙ₗ m)) (hQ : ∀ (c : C) (m : M), Q m → Q (c ⊙ₗ m))
    (z₁ : ∀ {x y : M}, P x → Q y → ∀ f : x ⟶ y, f = 0)
    (z₂ : ∀ {x y : M}, P x → Q y → ∀ f : y ⟶ x, f = 0)
    (p q : M → M) (hp : ∀ m, P (p m)) (hq : ∀ m, Q (q m))
    (i₁ : ∀ m, p m ⟶ m) (r₁ : ∀ m, m ⟶ p m) (i₂ : ∀ m, q m ⟶ m) (r₂ : ∀ m, m ⟶ q m)
    (hret : ∀ m, i₁ m ≫ r₁ m = 𝟙 (p m))
    (htot : ∀ m, r₁ m ≫ i₁ m + r₂ m ≫ i₂ m = 𝟙 m) : ModuleProjection P hP where
  obj := p
  prop := hp
  i := i₁
  r := r₁
  retract := hret
  factor_from {x m} hx g := by
    conv_rhs => rw [← Category.comp_id g, ← htot m]
    rw [Preadditive.comp_add, ← Category.assoc g (r₂ m), z₁ hx (hq m) (g ≫ r₂ m), zero_comp,
      add_zero]
  factor_to {x m} hx g := by
    conv_rhs => rw [← Category.id_comp g, ← htot m]
    rw [Preadditive.add_comp, Category.assoc, Category.assoc,
      z₂ hx (hq m) (i₂ m ≫ g), comp_zero, add_zero]
  action c m := by
    have hsum : c ⊴ₗ (r₁ m ≫ i₁ m) + c ⊴ₗ (r₂ m ≫ i₂ m) = 𝟙 (c ⊙ₗ m) := by
      rw [← ActionLinear.actionHomRight_add (k := k), htot m, actionHomRight_id]
    have h₂ : c ⊴ₗ i₂ m ≫ r₁ (c ⊙ₗ m) = 0 := z₂ (hp _) (hQ c _ (hq m)) _
    have h₃ : c ⊴ₗ i₁ m ≫ r₂ (c ⊙ₗ m) = 0 := z₁ (hP c _ (hp m)) (hq _) _
    have h₁ : c ⊴ₗ i₁ m ≫ r₁ (c ⊙ₗ m) ≫ i₁ (c ⊙ₗ m) = c ⊴ₗ i₁ m := by
      conv_rhs => rw [← Category.comp_id (c ⊴ₗ i₁ m), ← htot (c ⊙ₗ m), Preadditive.comp_add,
        reassoc_of% h₃, zero_comp, add_zero]
    calc r₁ (c ⊙ₗ m) ≫ i₁ (c ⊙ₗ m)
        = (c ⊴ₗ (r₁ m ≫ i₁ m) + c ⊴ₗ (r₂ m ≫ i₂ m)) ≫ r₁ (c ⊙ₗ m) ≫ i₁ (c ⊙ₗ m) := by
          rw [hsum, Category.id_comp]
      _ = c ⊴ₗ (r₁ m ≫ i₁ m) := by
          simp only [Preadditive.add_comp, actionHomRight_comp, Category.assoc, h₁,
            reassoc_of% h₂, zero_comp, comp_zero, add_zero]

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [Preadditive M] [Linear k M]
  [ActionLinear k C M]

include k in
/-- A module category indecomposable for external direct sums has no decomposition into two
nonzero stable classes of objects. -/
theorem isIndecomposableAction_of_isIndecomposableModuleCategory [HasBinaryBiproducts M]
    (h : IsIndecomposableModuleCategory C M) : IsIndecomposableAction C M := by
  refine ⟨not_forall.1 h.1, fun P Q hP hQ hdec hPQ hQP => ?_⟩
  have hP' : ∀ (c : C) (m : M), P.isoClosure m → P.isoClosure (c ⊙ₗ m) :=
    fun c m ⟨m', hm', ⟨u⟩⟩ => ⟨c ⊙ₗ m', hP c m' hm', ⟨(actionLeft M c).mapIso u⟩⟩
  have hQ' : ∀ (c : C) (m : M), Q.isoClosure m → Q.isoClosure (c ⊙ₗ m) :=
    fun c m ⟨m', hm', ⟨u⟩⟩ => ⟨c ⊙ₗ m', hQ c m' hm', ⟨(actionLeft M c).mapIso u⟩⟩
  have z₁ : ∀ {x y : M}, P.isoClosure x → Q.isoClosure y → ∀ f : x ⟶ y, f = 0 := by
    rintro x y ⟨x', hx', ⟨u⟩⟩ ⟨y', hy', ⟨v⟩⟩ f
    rw [← cancel_epi u.inv, ← cancel_mono v.hom, comp_zero, zero_comp]
    exact hPQ x' y' hx' hy' _
  have z₂ : ∀ {x y : M}, P.isoClosure x → Q.isoClosure y → ∀ f : y ⟶ x, f = 0 := by
    rintro x y ⟨x', hx', ⟨u⟩⟩ ⟨y', hy', ⟨v⟩⟩ f
    rw [← cancel_epi v.inv, ← cancel_mono u.hom, comp_zero, zero_comp]
    exact hQP x' y' hx' hy' _
  choose p q b hp hq hb hiso using hdec
  let ψ := fun m => (hiso m).some
  let i₁ := fun m => (b m).inl ≫ (ψ m).inv
  let r₁ := fun m => (ψ m).hom ≫ (b m).fst
  let i₂ := fun m => (b m).inr ≫ (ψ m).inv
  let r₂ := fun m => (ψ m).hom ≫ (b m).snd
  have tot : ∀ m, r₁ m ≫ i₁ m + r₂ m ≫ i₂ m = 𝟙 m := by
    intro m
    have h := congrArg (fun t => (ψ m).hom ≫ t ≫ (ψ m).inv) (IsBilimit.binary_total (hb m).some)
    simpa [i₁, r₁, i₂, r₂, Preadditive.comp_add, Preadditive.add_comp] using h
  let e₁ : ModuleProjection P.isoClosure hP' := ModuleProjection.ofSplitting k hP' hQ' z₁ z₂
    p q (fun m => P.le_isoClosure _ (hp m)) (fun m => Q.le_isoClosure _ (hq m))
    i₁ r₁ i₂ r₂ (fun m => by simp [i₁, r₁]) tot
  let e₂ : ModuleProjection Q.isoClosure hQ' := ModuleProjection.ofSplitting k hQ' hP'
    (fun hx hy => z₂ hy hx) (fun hx hy => z₁ hy hx)
    q p (fun m => Q.le_isoClosure _ (hq m)) (fun m => P.le_isoClosure _ (hp m))
    i₂ r₂ i₁ r₁ (fun m => by simp [i₂, r₂]) (fun m => by rw [add_comm]; exact tot m)
  let := fullSubcategoryLeftAction P.isoClosure hP'
  let := fullSubcategoryLeftAction Q.isoClosure hQ'
  let := e₁.leftLinear
  let := e₂.leftLinear
  let F := e₁.functor.prod' e₂.functor
  have : F.Faithful := ⟨fun {m n} f g hfg => by
    have a : i₁ m ≫ f ≫ r₁ n = i₁ m ≫ g ≫ r₁ n :=
      congrArg (fun φ : F.obj m ⟶ F.obj n => φ.1.hom) hfg
    have b : i₂ m ≫ f ≫ r₂ n = i₂ m ≫ g ≫ r₂ n :=
      congrArg (fun φ : F.obj m ⟶ F.obj n => φ.2.hom) hfg
    have key : ∀ t : m ⟶ n, t = r₁ m ≫ (i₁ m ≫ t ≫ r₁ n) ≫ i₁ n +
        r₂ m ≫ (i₂ m ≫ t ≫ r₂ n) ≫ i₂ n := fun t => by
      have u₁ := e₁.factor_from (e₁.prop m) (i₁ m ≫ t)
      have u₂ := e₂.factor_from (e₂.prop m) (i₂ m ≫ t)
      change (i₁ m ≫ t) ≫ r₁ n ≫ i₁ n = i₁ m ≫ t at u₁
      change (i₂ m ≫ t) ≫ r₂ n ≫ i₂ n = i₂ m ≫ t at u₂
      simp only [Category.assoc] at u₁ u₂
      simp only [Category.assoc, u₁, u₂]
      rw [← Category.assoc (r₁ m) (i₁ m) t, ← Category.assoc (r₂ m) (i₂ m) t,
        ← Preadditive.add_comp, tot, Category.id_comp]
    rw [key f, key g, a, b]⟩
  have : F.Full := ⟨fun {m n} φ =>
    let s : p m ⟶ p n := φ.1.hom
    let t : q m ⟶ q n := φ.2.hom
    ⟨r₁ m ≫ s ≫ i₁ n + r₂ m ≫ t ≫ i₂ n, by
    have a : i₁ m ≫ r₂ m = 0 := by simp [i₁, r₂]
    have b : i₂ m ≫ r₁ m = 0 := by simp [i₂, r₁]
    refine Prod.hom_ext (ObjectProperty.hom_ext _ ?_) (ObjectProperty.hom_ext _ ?_)
    · change i₁ m ≫ (r₁ m ≫ s ≫ i₁ n + r₂ m ≫ t ≫ i₂ n) ≫ r₁ n = s
      have r : ∀ m, i₁ m ≫ r₁ m = 𝟙 (p m) := e₁.retract
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, reassoc_of% a,
        zero_comp, add_zero, reassoc_of% (r m), r n]
      exact Category.comp_id _
    · change i₂ m ≫ (r₁ m ≫ s ≫ i₁ n + r₂ m ≫ t ≫ i₂ n) ≫ r₂ n = t
      have r : ∀ m, i₂ m ≫ r₂ m = 𝟙 (q m) := e₂.retract
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, reassoc_of% b,
        zero_comp, zero_add, reassoc_of% (r m), r n]
      exact Category.comp_id _⟩⟩
  have : F.EssSurj := ⟨fun x => ⟨x.1.obj ⊞ x.2.obj, ⟨Iso.prod
    (ObjectProperty.isoMk _ (show p (x.1.obj ⊞ x.2.obj) ≅ x.1.obj from
      { hom := i₁ _ ≫ biprod.fst
        inv := biprod.inl ≫ r₁ _
        hom_inv_id := by
          have t := congrArg (fun t => i₁ _ ≫ t ≫ r₁ _)
            (biprod.total (X := x.1.obj) (Y := x.2.obj))
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
            Category.id_comp,
            reassoc_of% z₁ (P.le_isoClosure _ (hp _)) x.2.property (i₁ (x.1.obj ⊞ x.2.obj) ≫ biprod.snd),
            zero_comp, add_zero] at t
          rw [Category.assoc, t]
          exact e₁.retract _
        inv_hom_id := by
          have u : biprod.inl ≫ r₁ (x.1.obj ⊞ x.2.obj) ≫ i₁ (x.1.obj ⊞ x.2.obj) = biprod.inl :=
            e₁.factor_from x.1.property biprod.inl
          rw [Category.assoc, reassoc_of% u, biprod.inl_fst] }))
    (ObjectProperty.isoMk _ (show q (x.1.obj ⊞ x.2.obj) ≅ x.2.obj from
      { hom := i₂ _ ≫ biprod.snd
        inv := biprod.inr ≫ r₂ _
        hom_inv_id := by
          have t := congrArg (fun t => i₂ _ ≫ t ≫ r₂ _)
            (biprod.total (X := x.1.obj) (Y := x.2.obj))
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
            Category.id_comp,
            reassoc_of% z₂ x.1.property (Q.le_isoClosure _ (hq _)) (i₂ (x.1.obj ⊞ x.2.obj) ≫ biprod.fst),
            zero_comp, zero_add] at t
          rw [Category.assoc, t]
          exact e₂.retract _
        inv_hom_id := by
          have u : biprod.inr ≫ r₂ (x.1.obj ⊞ x.2.obj) ≫ i₂ (x.1.obj ⊞ x.2.obj) = biprod.inr :=
            e₂.factor_from x.2.property biprod.inr
          rw [Category.assoc, reassoc_of% u, biprod.inr_snd] }))⟩⟩⟩
  have : F.IsEquivalence := { }
  let : F.LeftLinear C := prodLeftLinear e₁.functor e₂.functor
  have conv : ∀ {R : ObjectProperty M}, (∀ m : R.FullSubcategory, IsZero m) →
      ∀ m, R m → IsZero m := fun hR m hm =>
    (IsZero.iff_id_eq_zero m).2
      (congrArg InducedCategory.Hom.hom ((hR ⟨m, hm⟩).eq_of_src (𝟙 _)
        (ObjectProperty.homMk 0)))
  exact (h.2 _ _ F).imp (fun hz m hm => conv hz m (P.le_isoClosure _ hm))
    (fun hz m hm => conv hz m (Q.le_isoClosure _ hm))

include k in
/-- A module category without a decomposition into two nonzero stable classes of objects is
indecomposable for external direct sums. -/
theorem isIndecomposableModuleCategory_of_isIndecomposableAction [HasZeroObject M]
    (h : IsIndecomposableAction C M) : IsIndecomposableModuleCategory C M := by
  refine ⟨not_forall.2 h.1, fun M₁ M₂ _ _ _ _ F _ _ => ?_⟩
  obtain ⟨z, hz⟩ : ∃ z : M, IsZero z := ⟨_, (HasZeroObject.zero (C := M)).choose_spec⟩
  have hFz : IsZero (F.obj z).1 ∧ IsZero (F.obj z).2 := isZero_fst_snd_of_isEquivalence F hz
  have hcz : ∀ c : C, IsZero (c ⊙ₗ z) := fun c =>
    (IsZero.iff_id_eq_zero _).2 (by
      rw [← actionHomRight_id, hz.eq_of_src (𝟙 z) 0, ActionLinear.actionHomRight_zero k])
  have hc : ∀ c : C, IsZero (c ⊙ₗ (F.obj z).1) ∧ IsZero (c ⊙ₗ (F.obj z).2) := fun c => by
    obtain ⟨a, b⟩ := isZero_fst_snd_of_isEquivalence F (hcz c)
    let u := Functor.LeftLinear.μₗIso F c z
    exact ⟨a.of_iso ((CategoryTheory.Prod.fst M₁ M₂).mapIso u), b.of_iso ((CategoryTheory.Prod.snd M₁ M₂).mapIso u)⟩
  let P : ObjectProperty M := fun m => IsZero (F.obj m).2
  let Q : ObjectProperty M := fun m => IsZero (F.obj m).1
  have sub : ∀ p q, P p → Q q → ∀ f : p ⟶ q, f = 0 := fun p q hp hq f =>
    F.map_injective (Prod.hom_ext (hq.eq_of_tgt _ _) (hp.eq_of_src _ _))
  have sub' : ∀ p q, P p → Q q → ∀ f : q ⟶ p, f = 0 := fun p q hp hq f =>
    F.map_injective (Prod.hom_ext (hq.eq_of_src _ _) (hp.eq_of_tgt _ _))
  rcases h.2 P Q
    (fun c m hm => (hc c).2.of_iso
      (((CategoryTheory.Prod.snd M₁ M₂).mapIso (Functor.LeftLinear.μₗIso F c m)).symm ≪≫
        (actionLeft M₂ c).mapIso (hm.iso hFz.2)))
    (fun c m hm => (hc c).1.of_iso
      (((CategoryTheory.Prod.fst M₁ M₂).mapIso (Functor.LeftLinear.μₗIso F c m)).symm ≪≫
        (actionLeft M₁ c).mapIso (hm.iso hFz.1)))
    (fun m => exists_splitting F hFz m) sub sub' with hP | hQ
  · left
    intro x
    let e := F.objObjPreimageIso ((x, (F.obj z).2) : M₁ × M₂)
    exact (isZero_fst_snd_of_isEquivalence F
      (hP (F.objPreimage (x, (F.obj z).2))
        (have e' := (CategoryTheory.Prod.snd M₁ M₂).mapIso e; hFz.2.of_iso e'))).1.of_iso
        ((CategoryTheory.Prod.fst M₁ M₂).mapIso e).symm
  · right
    intro x
    let e := F.objObjPreimageIso (((F.obj z).1, x) : M₁ × M₂)
    exact (isZero_fst_snd_of_isEquivalence F
      (hQ (F.objPreimage ((F.obj z).1, x))
        (have e' := (CategoryTheory.Prod.fst M₁ M₂).mapIso e; hFz.1.of_iso e'))).2.of_iso
        ((CategoryTheory.Prod.snd M₁ M₂).mapIso e).symm

include k in
/-- For a linear module category with a zero object and binary biproducts, indecomposability
for external direct sums is indecomposability for stable classes of objects. -/
theorem isIndecomposableModuleCategory_iff_isIndecomposableAction [HasZeroObject M]
    [HasBinaryBiproducts M] :
    IsIndecomposableModuleCategory C M ↔ IsIndecomposableAction C M :=
  ⟨isIndecomposableAction_of_isIndecomposableModuleCategory k,
    isIndecomposableModuleCategory_of_isIndecomposableAction k⟩

end Decomposition

end TensorCat
