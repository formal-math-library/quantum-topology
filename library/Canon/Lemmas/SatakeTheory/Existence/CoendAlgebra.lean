import Canon.Lemmas.SatakeTheory.Existence.DinaturalFamily
import Canon.Lemmas.SatakeTheory.Existence.StepAlgebra
import Canon.Lemmas.SatakeTheory.Existence.TupleSums
import Canon.Lemmas.SatakeTheory.Unique.OneLabelUnique
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The coend of a monoidal functor of two variables

Let a functor of two variables, contravariant in the first and covariant in the second, be monoidal
with values in the objects over one label.  Its coend is the sum of its values on the diagonal at
the simple objects.  The product of values makes the coend an associative algebra.

See more: Lurie, *Higher algebra*, Section 4.1.3.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.IsDinatural`: maps out of the values on the diagonal that agree along
  all arrows.
* `SatakeTheory.OneLabelFunctor.IsCoendAlgebra`: an algebra that is the coend, with the product of
  values.
* `SatakeTheory.OneLabelFunctor.exists_isCoendAlgebra`: the coend is an algebra.
-/

universe w v₁ u₁ v u

open CategoryTheory Functor Opposite MonoidalCategory InfinityCat LanglandsStatement
  FactorisationOperad
open scoped CategoryTheory.Prod
open LanglandsTheory.UnitAssociative (steps stepsMap stepsMap_comp all surjective_all joinFirst
  joinLast surjective_joinFirst surjective_joinLast)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {𝒳 : Type u} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} (E : OneLabelFunctor (Cᵒᵖ × C) P)
  {K : 𝒳} (ι : ∀ W, E.toFunctor.obj (op W, W) ⟶ K)

attribute [local instance] isHomLift_map isStronglyCocartesian_fst isStronglyCocartesian_snd
  isStronglyCocartesian_mul

/-- Maps out of the values on the diagonal that agree along all arrows. -/
def IsDinatural : Prop :=
  ∀ ⦃A B : C⦄ (f : A ⟶ B),
    E.toFunctor.map (f.op ×ₘ 𝟙 A) ≫ ι A = E.toFunctor.map (𝟙 (op B) ×ₘ f) ≫ ι B

variable {E ι}

theorem IsDinatural.map_comp (h : E.IsDinatural ι) {A B A' : C} (a : A ⟶ B) (b : A' ⟶ A) :
    E.toFunctor.map (a.op ×ₘ b) ≫ ι A = E.toFunctor.map (𝟙 (op B) ×ₘ (b ≫ a)) ≫ ι B := by
  have e : (a.op ×ₘ b : (op B, A') ⟶ (op A, A)) = (𝟙 (op B) ×ₘ b) ≫ (a.op ×ₘ 𝟙 A) := by simp
  rw [e, E.toFunctor.map_comp, Category.assoc, h, ← Category.assoc, ← E.toFunctor.map_comp]
  simp

/-- An isomorphism of both variables. -/
theorem IsDinatural.map_iso (h : E.IsDinatural ι) {A B : C} (e : A ≅ B) :
    E.toFunctor.map (e.inv.op ×ₘ e.hom) ≫ ι B = ι A := by
  rw [h.map_comp, e.hom_inv_id]
  exact (congrArg (· ≫ ι A) (E.toFunctor.map_id (op A, A))).trans (Category.id_comp _)

variable (E ι) in
/-- The multiplication of a pair is the one of values, on the values at two given objects. -/
def IsMulAt {T : 𝒳} (m₀ m₁ mul : T ⟶ K) (V W : C) : Prop :=
  ∀ h : E.pair (op V, V) (op W, W) ⟶ T, P.IsHomLift (𝟙 (steps 2)) h → h ≫ m₀ = E.fst _ _ ≫ ι V →
    h ≫ m₁ = E.snd _ _ ≫ ι W → h ≫ mul = E.mul _ _ ≫ ι (V ⊗ W)

variable [Preadditive C] [MonoidalPreadditive C] [Preadditive (P.Fiber (steps 1))]

theorem isMulAt_of_sum (hP : HasTuples P) (hE : IsBiadditive E.toFiber) (hι : E.IsDinatural ι)
    [∀ W, P.IsHomLift (𝟙 (steps 1)) (ι W)] {T : 𝒳} (m₀ m₁ mul : T ⟶ K)
    [P.IsStronglyCocartesian (firstSteps 1) m₀] [P.IsStronglyCocartesian (lastSteps 1) m₁]
    [P.IsHomLift (convolveSteps 1) mul] {V W : C} {I J : Type*} [Fintype I] [Fintype J] {X : I → C}
    {Y : J → C} {j : ∀ i, X i ⟶ V} {q : ∀ i, V ⟶ X i} (h : ∑ i, q i ≫ j i = 𝟙 V)
    {j' : ∀ i, Y i ⟶ W} {q' : ∀ i, W ⟶ Y i} (h' : ∑ i, q' i ≫ j' i = 𝟙 W)
    (hmul : ∀ i i', E.IsMulAt ι m₀ m₁ mul (X i) (Y i')) : E.IsMulAt ι m₀ m₁ mul V W := by
  intro t ht ht₀ ht₁
  have : P.IsHomLift (convolveSteps 1) (t ≫ mul) :=
    Category.id_comp (convolveSteps.{w} 1) ▸ (inferInstance : P.IsHomLift (𝟙 _ ≫ convolveSteps 1) _)
  let χ := IsCocartesian.map P (convolveSteps 1) (E.mul (op V, V) (op W, W)) (t ≫ mul)
  have hχ : E.mul (op V, V) (op W, W) ≫ χ = t ≫ mul := IsCocartesian.fac P _ _ _
  rw [← hχ]
  refine congrArg (E.mul (op V, V) (op W, W) ≫ ·) ?_
  have hχl : P.IsHomLift (𝟙 (steps 1)) χ := inferInstance
  have hιl : P.IsHomLift (𝟙 (steps 1)) (ι (V ⊗ W)) := inferInstance
  have hK : P.obj K = steps 1 := IsHomLift.codomain_eq P (𝟙 (steps 1)) χ
  let χ' : E.toFiber.obj (op (V ⊗ W), V ⊗ W) ⟶ ⟨K, hK⟩ := ⟨χ, hχl⟩
  let ι' : E.toFiber.obj (op (V ⊗ W), V ⊗ W) ⟶ ⟨K, hK⟩ := ⟨ι (V ⊗ W), hιl⟩
  have hsum : ∑ x : I × J, (q x.1 ⊗ₘ q' x.2) ≫ (j x.1 ⊗ₘ j' x.2) = 𝟙 (V ⊗ W) := by
    simp_rw [tensorHom_comp_tensorHom]
    rw [← id_tensorHom_id, ← h, ← h', Fintype.sum_prod_type]
    simp_rw [sum_tensor, tensor_sum]
  refine congrArg Subtype.val (a₁ := χ') (a₂ := ι') (hE.hom_ext hsum hsum fun ⟨i', k'⟩ ⟨i, k⟩ => ?_)
  refine Subtype.ext ?_
  let c := j i ≫ q i'
  let d := j' k ≫ q' k'
  let f : (op (X i'), X i) ⟶ (op V, V) := (q i').op ×ₘ j i
  let g : (op (Y k'), Y k) ⟶ (op W, W) := (q' k').op ×ₘ j' k
  let f' : (op (X i'), X i) ⟶ (op (X i'), X i') := 𝟙 _ ×ₘ c
  let g' : (op (Y k'), Y k) ⟶ (op (Y k'), Y k') := 𝟙 _ ×ₘ d
  change E.toFunctor.map (f ⊗ₘ g) ≫ χ = E.toFunctor.map (f ⊗ₘ g) ≫ ι (V ⊗ W)
  refine IsCocartesian.ext P (convolveSteps 1) (E.mul (op (X i'), X i) (op (Y k'), Y k)) _ _ ?_
  obtain ⟨u, hu, hu₀, hu₁⟩ := exists_pairMap E E hP (E.toFunctor.map f) (E.toFunctor.map g)
  obtain ⟨u', hu', hu₀', hu₁'⟩ := exists_pairMap E E hP (E.toFunctor.map f') (E.toFunctor.map g')
  obtain ⟨t', ⟨ht', ht₀', ht₁'⟩, -⟩ := hP.hasStepTuples.existsUnique_pair m₀ m₁ (𝟙 (steps 2))
    (E.fst (op (X i'), X i') (op (Y k'), Y k') ≫ ι (X i')) (E.snd _ _ ≫ ι (Y k'))
  have e₀ : E.toFunctor.map f ≫ ι V = E.toFunctor.map f' ≫ ι (X i') := hι.map_comp _ _
  have e₁ : E.toFunctor.map g ≫ ι W = E.toFunctor.map g' ≫ ι (Y k') := hι.map_comp _ _
  have e : u ≫ t = u' ≫ t' := hP.hasStepTuples.pair_ext m₀ m₁ (𝟙 (steps 2))
    (by rw [Category.assoc, Category.assoc, ht₀, ht₀', reassoc_of% hu₀, reassoc_of% hu₀', e₀])
    (by rw [Category.assoc, Category.assoc, ht₁, ht₁', reassoc_of% hu₁, reassoc_of% hu₁', e₁])
  have e' : E.toFunctor.map (f ⊗ₘ g) ≫ ι (V ⊗ W) =
      E.toFunctor.map (f' ⊗ₘ g') ≫ ι (X i' ⊗ Y k') := by
    refine (hι.map_comp (q i' ⊗ₘ q' k') (j i ⊗ₘ j' k)).trans
      (congrArg (E.toFunctor.map · ≫ ι (X i' ⊗ Y k')) (Prod.hom_ext ?_ ?_))
    exacts [(id_tensorHom_id (op (X i')) (op (Y k'))).symm, tensorHom_comp_tensorHom _ _ _ _]
  rw [e', ← reassoc_of% E.mul_natural f g u hu₀ hu₁, ← reassoc_of% E.mul_natural f' g' u' hu₀' hu₁',
    hχ, ← hmul i' k' t' ht' ht₀' ht₁', reassoc_of% e]

/-- An algebra over one label is the coend of a functor of two variables, the sum of its values at
given objects, with the product of values. -/
structure IsCoendAlgebra {Λ : Type*} (V : Λ → C) (A : StepAlgebra P)
    (ι : ∀ W, E.toFunctor.obj (op W, W) ⟶ A.obj) : Prop where
  isHomLift (W : C) : P.IsHomLift (𝟙 (steps 1)) (ι W)
  isDinatural : E.IsDinatural ι
  keepsSums : KeepsSums P fun l => ι (V l)
  isStronglyCocartesian_member {p : ℕ} (i : Fin p) :
    P.IsStronglyCocartesian (singleStep i) (A.member i)
  isMulAt (V W : C) : E.IsMulAt ι (A.member 0) (A.member 1) A.mul V W

omit [Preadditive C] [MonoidalPreadditive C] [Preadditive (P.Fiber (steps 1))] in
/-- The bracketings of three values of a product that is the one of values. -/
theorem assoc_of_isMulAt (hP : HasTuples P) (hι : E.IsDinatural ι)
    [∀ W, P.IsHomLift (𝟙 (steps 1)) (ι W)] {T : 𝒳} (m₀ m₁ mul : T ⟶ K)
    [P.IsStronglyCocartesian (firstSteps 1) m₀] [P.IsStronglyCocartesian (lastSteps 1) m₁]
    [P.IsHomLift (convolveSteps 1) mul] (hmul : ∀ V W, E.IsMulAt ι m₀ m₁ mul V W) (U V W : C)
    {Z : 𝒳} (a : Z ⟶ E.pair (op U, U) (op V, V)) (b : Z ⟶ E.pair (op V, V) (op W, W))
    (ha : P.IsHomLift (firstSteps 2) a) (hb : P.IsHomLift (lastSteps 2) b)
    (hab : a ≫ E.snd _ _ = b ≫ E.fst _ _) (a' b' l r : Z ⟶ T)
    (ha' : P.IsHomLift (firstSteps 2) a') (hb' : P.IsHomLift (lastSteps 2) b')
    (hl : P.IsHomLift (stepsMap joinFirst surjective_joinFirst) l)
    (hr : P.IsHomLift (stepsMap joinLast surjective_joinLast) r)
    (a₀ : a' ≫ m₀ = a ≫ E.fst _ _ ≫ ι U) (a₁ : a' ≫ m₁ = a ≫ E.snd _ _ ≫ ι V)
    (b₀ : b' ≫ m₀ = b ≫ E.fst _ _ ≫ ι V) (b₁ : b' ≫ m₁ = b ≫ E.snd _ _ ≫ ι W)
    (l₀ : l ≫ m₀ = a' ≫ mul) (l₁ : l ≫ m₁ = b' ≫ m₁) (r₀ : r ≫ m₀ = a' ≫ m₀)
    (r₁ : r ≫ m₁ = b' ≫ mul) : l ≫ mul = r ≫ mul := by
  have hP' := hP.hasStepTuples
  choose t ht ht₀ ht₁ using fun V W => (hP'.existsUnique_pair m₀ m₁ (𝟙 (steps 2))
    (E.fst (op V, V) (op W, W) ≫ ι V) (E.snd _ _ ≫ ι W)).exists
  obtain rfl : a' = a ≫ t U V := hP'.pair_ext m₀ m₁ (firstSteps 2)
    (by rw [a₀, Category.assoc, ht₀]) (by rw [a₁, Category.assoc, ht₁])
  obtain rfl : b' = b ≫ t V W := hP'.pair_ext m₀ m₁ (lastSteps 2)
    (by rw [b₀, Category.assoc, ht₀]) (by rw [b₁, Category.assoc, ht₁])
  have h₁ : P.IsHomLift (stepsMap joinFirst surjective_joinFirst ≫ firstSteps 1)
      (a ≫ E.mul (op U, U) (op V, V)) := joinFirst_firstSteps ▸ inferInstance
  have h₂ : P.IsHomLift (stepsMap joinFirst surjective_joinFirst ≫ lastSteps 1)
      (b ≫ E.snd (op V, V) (op W, W)) := joinFirst_lastSteps ▸ inferInstance
  have h₃ : P.IsHomLift (stepsMap joinLast surjective_joinLast ≫ firstSteps 1)
      (a ≫ E.fst (op U, U) (op V, V)) := joinLast_firstSteps ▸ inferInstance
  have h₄ : P.IsHomLift (stepsMap joinLast surjective_joinLast ≫ lastSteps 1)
      (b ≫ E.mul (op V, V) (op W, W)) := joinLast_lastSteps ▸ inferInstance
  obtain ⟨l', ⟨hl', l₀', l₁'⟩, -⟩ := hP'.existsUnique_pair (E.fst (op (U ⊗ V), U ⊗ V) (op W, W))
    (E.snd _ _) (stepsMap joinFirst surjective_joinFirst) (a ≫ E.mul (op U, U) (op V, V))
    (b ≫ E.snd (op V, V) (op W, W))
  obtain ⟨r', ⟨hr', r₀', r₁'⟩, -⟩ := hP'.existsUnique_pair (E.fst (op U, U) (op (V ⊗ W), V ⊗ W))
    (E.snd _ _) (stepsMap joinLast surjective_joinLast) (a ≫ E.fst (op U, U) (op V, V))
    (b ≫ E.mul (op V, V) (op W, W))
  have el : l = l' ≫ t (U ⊗ V) W := hP'.pair_ext m₀ m₁ (stepsMap joinFirst surjective_joinFirst)
    (by rw [l₀, Category.assoc, hmul U V _ (ht U V) (ht₀ U V) (ht₁ U V), Category.assoc, ht₀,
          reassoc_of% l₀'])
    (by rw [l₁, Category.assoc, ht₁, Category.assoc, ht₁, reassoc_of% l₁'])
  have er : r = r' ≫ t U (V ⊗ W) := hP'.pair_ext m₀ m₁ (stepsMap joinLast surjective_joinLast)
    (by rw [r₀, Category.assoc, ht₀, Category.assoc, ht₀, reassoc_of% r₀'])
    (by rw [r₁, Category.assoc, hmul V W _ (ht V W) (ht₀ V W) (ht₁ V W), Category.assoc, ht₁,
          reassoc_of% r₁'])
  rw [el, er, Category.assoc, Category.assoc, hmul (U ⊗ V) W _ (ht _ _) (ht₀ _ _) (ht₁ _ _),
    hmul U (V ⊗ W) _ (ht _ _) (ht₀ _ _) (ht₁ _ _)]
  have e := E.mul_assoc a b l' r' hab l₀' l₁' r₀' r₁'
  have e' : E.toFunctor.map (α_ (op U, U) (op V, V) (op W, W)).hom ≫ ι (U ⊗ V ⊗ W) =
      ι ((U ⊗ V) ⊗ W) := hι.map_iso (α_ U V W)
  rw [← e']
  have e'' := congrArg (· ≫ ι (U ⊗ V ⊗ W)) e
  simp only [Category.assoc] at e''
  exact e''

omit [Preadditive C] [MonoidalPreadditive C] [Preadditive (P.Fiber (steps 1))] in
/-- The pair of two coends is the sum of the pairs of values. -/
theorem isSumOver_pair (hP : HasStepTuples P) {Λ : Type*} {V : Λ → C}
    (hιl : ∀ l, P.IsHomLift (𝟙 (steps 1)) (ι (V l))) (hs : KeepsSums P fun l => ι (V l)) {T : 𝒳}
    (m : Fin 2 → (T ⟶ K)) (hm : ∀ i, P.IsStronglyCocartesian (singleStep i) (m i))
    (t : ∀ V W : C, E.pair (op V, V) (op W, W) ⟶ T) (ht : ∀ V W, P.IsHomLift (𝟙 (steps 2)) (t V W))
    (ht₀ : ∀ V W, t V W ≫ m 0 = E.fst _ _ ≫ ι V) (ht₁ : ∀ V W, t V W ≫ m 1 = E.snd _ _ ≫ ι W) :
    IsSumOver P (steps 2) fun x : Fin 2 → Λ => t (V (x 0)) (V (x 1)) := by
  have hK : P.obj K = steps 1 := IsHomLift.codomain_eq P (singleStep (0 : Fin 2)) (m 0)
  refine hs.isSumOver_tuple hP hK hιl (IsHomLift.domain_eq P (singleStep (0 : Fin 2)) (m 0)) m hm
    (fun x => Fin.cons (E.fst _ _) (Fin.cons (E.snd _ _) finZeroElim)) (fun x => ?_) _
    (fun x => ht _ _) fun x => Fin.forall_fin_two.2 ⟨ht₀ _ _, ht₁ _ _⟩
  exact Fin.forall_fin_two.2 ⟨firstSteps_one ▸ E.isStronglyCocartesian_fst _ _,
    lastSteps_one ▸ E.isStronglyCocartesian_snd _ _⟩

/-- **The coend is an algebra.** -/
theorem exists_isCoendAlgebra (hP : HasTuples P) (hE : IsBiadditive E.toFiber) {Λ : Type*}
    {V : Λ → C} (hV : ∀ W : C, ∃ (n : ℕ) (s : Fin n → Λ) (j : ∀ i, V (s i) ⟶ W)
      (q : ∀ i, W ⟶ V (s i)), ∑ i, q i ≫ j i = 𝟙 W) (hK : P.obj K = steps 1)
    (κ : ∀ l, E.toFunctor.obj (op (V l), V l) ⟶ K) (hκl : ∀ l, P.IsHomLift (𝟙 (steps 1)) (κ l))
    (hκ : ∀ {l m} (c : V m ⟶ V l), E.toFunctor.map (c.op ×ₘ 𝟙 (V m)) ≫ κ m =
      E.toFunctor.map (𝟙 (op (V l)) ×ₘ c) ≫ κ l) (hs : KeepsSums P κ) :
    ∃ (A : StepAlgebra P) (ι : ∀ W, E.toFunctor.obj (op W, W) ⟶ A.obj), E.IsCoendAlgebra V A ι := by
  have hP' := hP.hasStepTuples
  -- the dinatural family
  let K' : P.Fiber (steps 1) := ⟨K, hK⟩
  let κ' : ∀ l, E.toFiber.obj (op (V l), V l) ⟶ K' := fun l => ⟨κ l, hκl l⟩
  obtain ⟨ι', hι', hικ⟩ := hE.exists_dinatural hV κ' fun c => Subtype.ext (hκ c)
  let ι : ∀ W, E.toFunctor.obj (op W, W) ⟶ K := fun W => (ι' W).1
  have hι : E.IsDinatural ι := fun A B f => congrArg Subtype.val (hι' f)
  have hιl : ∀ W, P.IsHomLift (𝟙 (steps 1)) (ι W) := fun W => (ι' W).2
  have hικ' : ∀ l, ι (V l) = κ l := fun l => congrArg Subtype.val (hικ l)
  -- the tuples
  choose T m hT hm using fun p => hP'.exists_tuple (fun _ : Fin p => K) fun _ => hK
  have hm₀ : P.IsStronglyCocartesian (firstSteps 1) (m 2 0) := firstSteps_one ▸ hm 2 0
  have hm₁ : P.IsStronglyCocartesian (lastSteps 1) (m 2 1) := lastSteps_one ▸ hm 2 1
  -- the product
  choose t ht ht₀ ht₁ using fun V W => (hP'.existsUnique_pair (m 2 0) (m 2 1) (𝟙 (steps 2))
    (E.fst (op V, V) (op W, W) ≫ ι V) (E.snd _ _ ≫ ι W)).exists
  have hs' : KeepsSums P fun l => ι (V l) := by rwa [funext hικ']
  have h₂ := isSumOver_pair hP' (fun l => hιl _) hs' (m 2) (hm 2) t ht ht₀ ht₁
  obtain ⟨mul, ⟨hmul, hmulc⟩, -⟩ := h₂ convolvePair (fun _ => Option.some_ne_none _) hK
    (fun x => E.mul _ _ ≫ ι (V (x 0) ⊗ V (x 1))) fun x =>
      isHomLift_comp (E.isStronglyCocartesian_mul _ _).toIsHomLift (hιl _)
        (Category.comp_id convolvePair).symm
  have hat : ∀ l l', E.IsMulAt ι (m 2 0) (m 2 1) mul (V l) (V l') := fun l l' h hh h₀ h₁ => by
    obtain rfl : h = t (V l) (V l') := hP'.pair_ext (m 2 0) (m 2 1) (𝟙 (steps 2))
      (h₀.trans (ht₀ _ _).symm) (h₁.trans (ht₁ _ _).symm)
    exact hmulc ![l, l']
  have : P.IsHomLift (convolveSteps 1) mul := hmul
  have hall : ∀ W W', E.IsMulAt ι (m 2 0) (m 2 1) mul W W' := fun W W' => by
    obtain ⟨n, s, j, q, h⟩ := hV W
    obtain ⟨n', s', j', q', h'⟩ := hV W'
    exact isMulAt_of_sum hP hE hι (m 2 0) (m 2 1) mul h h' fun i i' => hat _ _
  refine ⟨{ obj := K, tuple := T, obj_tuple := hT, member := fun {p} i => m p i, mul := mul,
            isHomLift_member := fun i => (hm _ i).toIsHomLift, isHomLift_mul := hmul,
            existsUnique_lift := fun g hD φ hφ => hP'.existsUnique_lift _ (hT _) (hm _) g hD φ hφ
            mul_assoc := fun a b l r ha hb hl hr a₀ a₁ b₀ b₁ l₀ l₁ r₀ r₁ => ?_ }, ι,
          ⟨hιl, hι, hs', fun i => hm _ i, hall⟩⟩
  -- the product is associative on three summands
  choose Z x y hx hy hxy using fun s : Fin 3 → Λ => hP'.exists_triple
    (E.fst (op (V (s 0)), V (s 0)) (op (V (s 1)), V (s 1))) (E.snd _ _)
    (E.fst _ (op (V (s 2)), V (s 2))) (E.snd _ _)
  let e : ∀ (s : Fin 3 → Λ) i, Z s ⟶ E.toFunctor.obj (op (V (s i)), V (s i)) := fun s =>
    Fin.cons (x s ≫ E.fst _ _) (Fin.cons (x s ≫ E.snd _ _) (Fin.cons (y s ≫ E.snd _ _)
      finZeroElim))
  have he : ∀ s i, P.IsStronglyCocartesian (singleStep i) (e s i) := fun s => by
    have h₀ : P.IsStronglyCocartesian (firstSteps 2 ≫ firstSteps 1) (x s ≫ E.fst _ _) :=
      inferInstance
    have h₁ : P.IsStronglyCocartesian (firstSteps 2 ≫ lastSteps 1) (x s ≫ E.snd _ _) :=
      inferInstance
    have h₂ : P.IsStronglyCocartesian (lastSteps 2 ≫ lastSteps 1) (y s ≫ E.snd _ _) :=
      inferInstance
    rw [firstSteps_one, selectSteps_singleStep] at h₀
    rw [lastSteps_one, selectSteps_singleStep] at h₁ h₂
    exact Fin.forall_fin_succ.2 ⟨h₀, Fin.forall_fin_two.2 ⟨h₁, h₂⟩⟩
  have hZ : ∀ s, P.obj (Z s) = steps 3 := fun s => IsHomLift.domain_eq P (firstSteps 2) (x s)
  choose z hz hzu using fun s => hP'.existsUnique_lift (m 3) (hT 3) (hm 3) (𝟙 (steps 3)) (hZ s)
    (fun i => e s i ≫ ι (V (s i))) fun i => isHomLift_comp (he s i).toIsHomLift (hιl _) (by simp)
  have hz' := fun s => (hz s).1
  have h₃ := hs'.isSumOver_tuple hP' hK (fun l => hιl _) (hT 3) (m 3) (hm 3) e he z hz'
    fun s i => (hz s).2 i
  have hid : ∀ {A B B' : 𝒳} {X Y : FactorisationOperad.{w}} (g : X ⟶ Y) (u : A ⟶ B) (v : B ⟶ B'),
      P.IsHomLift (𝟙 X) u → P.IsHomLift g v → P.IsHomLift g (u ≫ v) :=
    fun g u v hu hv => isHomLift_comp hu hv (Category.id_comp g).symm
  have hlm : P.IsHomLift (stepsMap joinFirst surjective_joinFirst ≫ convolvePair) (l ≫ mul) :=
    inferInstance
  have hrm : P.IsHomLift (stepsMap joinFirst surjective_joinFirst ≫ convolvePair) (r ≫ mul) :=
    isHomLift_comp hr hmul ((stepsMap_comp joinFirst surjective_joinFirst (all 2)
      (surjective_all 1)).trans (stepsMap_comp joinLast surjective_joinLast (all 2)
        (surjective_all 1)).symm)
  refine (h₃ _ (fun _ => Option.some_ne_none _) hK (fun s => z s ≫ r ≫ mul)
    fun s => hid _ _ _ (hz' s) hrm).unique ⟨hlm, fun s => ?_⟩ ⟨hrm, fun s => rfl⟩
  simpa only [Category.assoc] using assoc_of_isMulAt hP hι (m 2 0) (m 2 1) mul hall _ _ _ (x s)
    (y s) inferInstance inferInstance (hxy s) (z s ≫ a) (z s ≫ b) (z s ≫ l) (z s ≫ r)
    (hid _ _ _ (hz' s) ha) (hid _ _ _ (hz' s) hb) (hid _ _ _ (hz' s) hl) (hid _ _ _ (hz' s) hr)
    (by rw [Category.assoc, a₀, (hz s).2, ← Category.assoc]; rfl)
    (by rw [Category.assoc, a₁, (hz s).2, ← Category.assoc]; rfl)
    (by rw [Category.assoc, b₀, (hz s).2, ← Category.assoc, ← hxy]; rfl)
    (by rw [Category.assoc, b₁, (hz s).2, ← Category.assoc]; rfl)
    (by rw [Category.assoc, l₀, Category.assoc]) (by rw [Category.assoc, l₁, Category.assoc, b₁])
    (by rw [Category.assoc, r₀, Category.assoc, a₀]) (by rw [Category.assoc, r₁, Category.assoc])

end SatakeTheory.OneLabelFunctor
