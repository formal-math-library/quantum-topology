import Canon.Lemmas.SatakeTheory.Existence.StepMaps
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Algebras over one label on tuples of steps

Let a category lie over the operators of the factorisation operad.  An object over one step with
tuples of itself over all steps and an associative product along the convolution of two steps has
a product along every convolution: its tuples are functorial in the maps of steps.

See more: Lurie, *Higher algebra*, Section 4.1.3.

## Main definitions and results

* `SatakeTheory.StepAlgebra P`: an associative product on an object over one label.
* `SatakeTheory.StepAlgebra.map`: its products along all maps of steps.
-/

universe w v u

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap joinFirst joinLast surjective_joinFirst
  surjective_joinLast)

noncomputable section

namespace SatakeTheory

variable {𝒳 : Type u} [Category.{v} 𝒳] (P : 𝒳 ⥤ FactorisationOperad.{w})

/-- An object over one label with its tuples and an associative product along the convolution of two
steps. -/
structure StepAlgebra where
  /-- The object. -/
  obj : 𝒳
  /-- The tuple with all members this object. -/
  tuple (p : ℕ) : 𝒳
  obj_tuple (p : ℕ) : P.obj (tuple p) = steps p
  /-- The members of a tuple. -/
  member {p : ℕ} (i : Fin p) : tuple p ⟶ obj
  isHomLift_member {p : ℕ} (i : Fin p) : P.IsHomLift (singleStep i) (member i)
  existsUnique_lift {D : 𝒳} {R : FactorisationOperad.{w}} {p : ℕ} (g : R ⟶ steps p)
    (hD : P.obj D = R) (φ : Fin p → (D ⟶ obj)) (hφ : ∀ i, P.IsHomLift (g ≫ singleStep i) (φ i)) :
    ∃! θ : D ⟶ tuple p, P.IsHomLift g θ ∧ ∀ i, θ ≫ member i = φ i
  /-- The product. -/
  mul : tuple 2 ⟶ obj
  isHomLift_mul : P.IsHomLift convolvePair mul
  /-- The product is associative. -/
  mul_assoc (a b l r : tuple 3 ⟶ tuple 2)
    (ha : P.IsHomLift (selectSteps (Fin.castSuccEmb (n := 2))) a)
    (hb : P.IsHomLift (selectSteps (Fin.succEmb 2)) b)
    (hl : P.IsHomLift (stepsMap joinFirst surjective_joinFirst) l)
    (hr : P.IsHomLift (stepsMap joinLast surjective_joinLast) r)
    (a₀ : a ≫ member 0 = member 0) (a₁ : a ≫ member 1 = member 1) (b₀ : b ≫ member 0 = member 1)
    (b₁ : b ≫ member 1 = member 2) (l₀ : l ≫ member 0 = a ≫ mul) (l₁ : l ≫ member 1 = member 2)
    (r₀ : r ≫ member 0 = member 0) (r₁ : r ≫ member 1 = b ≫ mul) : l ≫ mul = r ≫ mul

namespace StepAlgebra

variable {P} (A : StepAlgebra P) {p q : ℕ}

/-- Products of members along the convolution of two steps. -/
inductive IsProduct : (A.tuple p ⟶ A.obj) → Prop
  | member (i : Fin p) : IsProduct (A.member i)
  | mul (θ : A.tuple p ⟶ A.tuple 2) (h₀ : IsProduct (θ ≫ A.member 0))
      (h₁ : IsProduct (θ ≫ A.member 1)) : IsProduct (θ ≫ A.mul)

variable {A}

/-- Products go to products along a map whose members are products. -/
theorem IsProduct.comp {e : A.tuple p ⟶ A.tuple q} (he : ∀ i, A.IsProduct (e ≫ A.member i))
    {φ : A.tuple q ⟶ A.obj} (h : A.IsProduct φ) : A.IsProduct (e ≫ φ) := by
  induction h with
  | member i => exact he i
  | mul θ _ _ h₀ h₁ =>
    rw [← Category.assoc] at h₀ h₁ ⊢
    exact .mul _ h₀ h₁

variable (A)

instance (i : Fin p) : P.IsHomLift (singleStep i) (A.member i) :=
  A.isHomLift_member i

instance : P.IsHomLift convolvePair A.mul :=
  A.isHomLift_mul

/-- Maps to a tuple are determined by their members. -/
theorem hom_ext {D : 𝒳} {R : FactorisationOperad.{w}} (g : R ⟶ steps p) {θ θ' : D ⟶ A.tuple p}
    [P.IsHomLift g θ] [P.IsHomLift g θ'] (h : ∀ i, θ ≫ A.member i = θ' ≫ A.member i) : θ = θ' :=
  (A.existsUnique_lift g (IsHomLift.domain_eq P g θ) (fun i => θ' ≫ A.member i)
    fun _ => inferInstance).unique ⟨inferInstance, h⟩ ⟨inferInstance, fun _ => rfl⟩

/-- One arrow lifts one map. -/
theorem eq_of_isHomLift {R S : FactorisationOperad.{w}} {D E : 𝒳} (f f' : R ⟶ S) (φ : D ⟶ E)
    [P.IsHomLift f φ] [P.IsHomLift f' φ] : f = f' :=
  (IsHomLift.fac P f φ).trans (IsHomLift.fac P f' φ).symm

/-- Every map of tuples lies over a map of steps. -/
theorem exists_isHomLift (θ : A.tuple p ⟶ A.tuple q) : ∃ g : steps.{w} p ⟶ steps q,
    P.IsHomLift g θ :=
  ⟨eqToHom (A.obj_tuple p).symm ≫ P.map θ ≫ eqToHom (A.obj_tuple q),
    IsHomLift.of_fac _ _ _ (A.obj_tuple p) (A.obj_tuple q) rfl⟩

/-- A map with a given map of steps under it lies over any equal one. -/
theorem isHomLift_of_eq {R S : FactorisationOperad.{w}} {D E : 𝒳} {f f' : R ⟶ S} {φ : D ⟶ E}
    (h : P.IsHomLift f φ) (e : f = f') : P.IsHomLift f' φ :=
  e ▸ h

/-- A pair of maps to the object. -/
theorem exists_pair {D : 𝒳} {R : FactorisationOperad.{w}} (g : R ⟶ steps 2) (hD : P.obj D = R)
    {φ ψ : D ⟶ A.obj} {f₀ f₁ : R ⟶ steps 1} (hφ : P.IsHomLift f₀ φ) (hψ : P.IsHomLift f₁ ψ)
    (h₀ : g ≫ singleStep 0 = f₀) (h₁ : g ≫ singleStep 1 = f₁) :
    ∃ θ : D ⟶ A.tuple 2, P.IsHomLift g θ ∧ θ ≫ A.member 0 = φ ∧ θ ≫ A.member 1 = ψ := by
  obtain ⟨θ, ⟨h, h'⟩, -⟩ := A.existsUnique_lift g hD ![φ, ψ] (Fin.forall_fin_two.2
    ⟨isHomLift_of_eq hφ h₀.symm, isHomLift_of_eq hψ h₁.symm⟩)
  exact ⟨θ, h, h' 0, h' 1⟩

/-- The maps from triples to pairs of the law of associativity. -/
theorem exists_triples : ∃ a b l r : A.tuple 3 ⟶ A.tuple 2,
    P.IsHomLift (selectSteps (Fin.castSuccEmb (n := 2))) a ∧
    P.IsHomLift (stepsMap joinFirst surjective_joinFirst) l ∧
    a ≫ A.member 0 = A.member 0 ∧ a ≫ A.member 1 = A.member 1 ∧
    b ≫ A.member 0 = A.member 1 ∧ b ≫ A.member 1 = A.member 2 ∧
    l ≫ A.member 0 = a ≫ A.mul ∧ l ≫ A.member 1 = A.member 2 ∧
    r ≫ A.member 0 = A.member 0 ∧ r ≫ A.member 1 = b ≫ A.mul ∧ l ≫ A.mul = r ≫ A.mul := by
  obtain ⟨a, ha, a₀, a₁⟩ := A.exists_pair (selectSteps (Fin.castSuccEmb (n := 2))) (A.obj_tuple 3)
    (A.isHomLift_member 0) (A.isHomLift_member 1)
    (selectSteps_singleStep (Fin.castSuccEmb (n := 2)) 0)
    (selectSteps_singleStep (Fin.castSuccEmb (n := 2)) 1)
  obtain ⟨b, hb, b₀, b₁⟩ := A.exists_pair (selectSteps (Fin.succEmb 2)) (A.obj_tuple 3)
    (A.isHomLift_member 1) (A.isHomLift_member 2) (selectSteps_singleStep (Fin.succEmb 2) 0)
    (selectSteps_singleStep (Fin.succEmb 2) 1)
  obtain ⟨l, hl, l₀, l₁⟩ := A.exists_pair (stepsMap joinFirst surjective_joinFirst) (A.obj_tuple 3)
    (φ := a ≫ A.mul) inferInstance (A.isHomLift_member 2) joinFirst_singleStep_zero
    joinFirst_singleStep_one
  obtain ⟨r, hr, r₀, r₁⟩ := A.exists_pair (stepsMap joinLast surjective_joinLast) (A.obj_tuple 3)
    (ψ := b ≫ A.mul) (A.isHomLift_member 0) inferInstance joinLast_singleStep_zero
    joinLast_singleStep_one
  exact ⟨a, b, l, r, ha, hl, a₀, a₁, b₀, b₁, l₀, l₁, r₀, r₁,
    A.mul_assoc a b l r ha hb hl hr a₀ a₁ b₀ b₁ l₀ l₁ r₀ r₁⟩

variable {A}

/-- **A product starts with a member.** -/
theorem IsProduct.exists_first {φ : A.tuple p ⟶ A.obj} (h : A.IsProduct φ) :
    ∃ i, φ = A.member i ∨ ∃ θ : A.tuple p ⟶ A.tuple 2, θ ≫ A.member 0 = A.member i ∧
      A.IsProduct (θ ≫ A.member 1) ∧ θ ≫ A.mul = φ := by
  induction h with
  | member i => exact ⟨i, Or.inl rfl⟩
  | mul θ _ h₁ ih₀ _ =>
    obtain ⟨i, hi | ⟨θ', hi, h', e⟩⟩ := ih₀
    · exact ⟨i, Or.inr ⟨θ, hi, h₁, rfl⟩⟩
    obtain ⟨g, hg⟩ := A.exists_isHomLift θ
    obtain ⟨g', hg'⟩ := A.exists_isHomLift θ'
    have : P.IsHomLift (g' ≫ convolvePair) (θ ≫ A.member 0) := e ▸ inferInstance
    obtain ⟨τ, rfl, rfl⟩ := exists_three_steps (eq_of_isHomLift (P := P) (g ≫ singleStep 0)
      (g' ≫ convolvePair) (θ ≫ A.member 0))
    obtain ⟨a, b, l, r, ha, hl, a₀, a₁, b₀, b₁, l₀, l₁, r₀, r₁, hlr⟩ := A.exists_triples
    have key : ∀ i : Fin 3, P.IsHomLift (τ ≫ singleStep i)
        ((![θ' ≫ A.member 0, θ' ≫ A.member 1, θ ≫ A.member 1] : Fin 3 → _) i) := by
      have h' : ∀ i : Fin 2, (τ ≫ selectSteps Fin.castSuccEmb) ≫ singleStep i =
          τ ≫ singleStep i.castSucc := fun i => by
        rw [Category.assoc, selectSteps_singleStep Fin.castSuccEmb i]
        rfl
      intro i
      fin_cases i
      · exact isHomLift_of_eq (φ := θ' ≫ A.member 0) inferInstance (h' 0)
      · exact isHomLift_of_eq (φ := θ' ≫ A.member 1) inferInstance (h' 1)
      · exact isHomLift_of_eq (φ := θ ≫ A.member 1) inferInstance
          ((Category.assoc _ _ _).trans (congrArg (τ ≫ ·) joinFirst_singleStep_one))
    obtain ⟨T, ⟨hT, hTm⟩, -⟩ := A.existsUnique_lift τ (A.obj_tuple p) _ key
    have h₀ : T ≫ A.member 0 = θ' ≫ A.member 0 := hTm 0
    have h₁' : T ≫ A.member 1 = θ' ≫ A.member 1 := hTm 1
    have h₂ : T ≫ A.member 2 = θ ≫ A.member 1 := hTm 2
    have eθ' : T ≫ a = θ' := A.hom_ext (τ ≫ selectSteps (Fin.castSuccEmb (n := 2)))
      (Fin.forall_fin_two.2 ⟨by rw [Category.assoc, a₀, h₀], by rw [Category.assoc, a₁, h₁']⟩)
    have eθ : T ≫ l = θ := A.hom_ext (τ ≫ stepsMap joinFirst surjective_joinFirst)
      (Fin.forall_fin_two.2 ⟨by rw [Category.assoc, l₀, reassoc_of% eθ', e],
        by rw [Category.assoc, l₁, h₂]⟩)
    refine ⟨i, Or.inr ⟨T ≫ r, by rw [Category.assoc, r₀, h₀, hi], ?_, ?_⟩⟩
    · rw [Category.assoc, r₁, ← Category.assoc]
      refine .mul _ ?_ ?_
      · rwa [Category.assoc, b₀, h₁']
      · rwa [Category.assoc, b₁, h₂]
    · rw [Category.assoc, ← hlr, reassoc_of% eθ]

/-- The number of inputs of a convolution. -/
def inputCount (g : steps.{w} p ⟶ steps 1) : ℕ :=
  (Finset.univ.filter fun a => output g a = some 0).card

/-- The other inputs are fewer. -/
theorem inputCount_lt {θ : steps.{w} p ⟶ steps 2} {i : Fin p}
    (h : θ ≫ singleStep 0 = singleStep i) :
    inputCount (θ ≫ singleStep 1) < inputCount (θ ≫ convolvePair) := by
  have hi : output θ i = some 0 := output_comp_singleStep.1 (h ▸ output_selectSteps.2 rfl)
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun a ha => ?_).2 ⟨i, ?_, fun h => ?_⟩)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ a,
      (output_eq_one_iff.1 (output_comp_singleStep.1 (Finset.mem_filter.1 ha).2)).1⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩
    rw [output_comp, hi]
    rfl
  · exact absurd (hi.symm.trans (output_comp_singleStep.1 (Finset.mem_filter.1 h).2)) (by decide)

variable (A)

/-- **Products exist** along all maps to one step. -/
theorem exists_isProduct (g : steps.{w} p ⟶ steps 1) :
    ∃ φ : A.tuple p ⟶ A.obj, P.IsHomLift g φ ∧ A.IsProduct φ := by
  induction hn : inputCount g using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    obtain ⟨i, rfl | ⟨θ, h, rfl⟩⟩ := exists_first_step g
    · exact ⟨A.member i, A.isHomLift_member i, .member i⟩
    obtain ⟨ψ, hψ, h₁⟩ := ih _ (hn ▸ inputCount_lt h) _ rfl
    obtain ⟨T, hT, T₀, T₁⟩ := A.exists_pair θ (A.obj_tuple p) (A.isHomLift_member i) hψ h rfl
    exact ⟨T ≫ A.mul, inferInstance, .mul T (T₀ ▸ .member i) (T₁ ▸ h₁)⟩

variable {A}

/-- A convolution of two steps is not one step alone. -/
theorem comp_convolvePair_ne_singleStep (θ : steps.{w} p ⟶ steps 2) (i : Fin p) :
    θ ≫ convolvePair ≠ singleStep i := fun h => by
  have key : ∀ b a, output θ a = some b → a = i := fun b a ha => by
    have h' : output (θ ≫ convolvePair) a = some 0 := by
      rw [output_comp, ha]
      rfl
    rw [h, output_selectSteps] at h'
    exact h'.symm
  obtain ⟨a, ha⟩ := exists_output θ 0
  obtain ⟨a', ha'⟩ := exists_output θ 1
  obtain rfl := (key 0 a ha).trans (key 1 a' ha').symm
  exact absurd (ha.symm.trans ha') (by decide)

/-- The first member of a product over a map of steps. -/
theorem IsProduct.exists_first_over {φ : A.tuple p ⟶ A.obj} (h : A.IsProduct φ)
    (g : steps.{w} p ⟶ steps 1) [P.IsHomLift g φ] :
    ∃ i, φ = A.member i ∧ g = singleStep i ∨
      ∃ (θ : A.tuple p ⟶ A.tuple 2) (τ : steps.{w} p ⟶ steps 2),
      P.IsHomLift τ θ ∧ τ ≫ singleStep 0 = singleStep i ∧ τ ≫ convolvePair = g ∧
      θ ≫ A.member 0 = A.member i ∧ A.IsProduct (θ ≫ A.member 1) ∧ θ ≫ A.mul = φ := by
  obtain ⟨i, rfl | ⟨θ, h₀, h₁, rfl⟩⟩ := h.exists_first
  · exact ⟨i, Or.inl ⟨rfl, eq_of_isHomLift (P := P) _ _ (A.member i)⟩⟩
  · obtain ⟨τ, hτ⟩ := A.exists_isHomLift θ
    refine ⟨i, Or.inr ⟨θ, τ, hτ, ?_, eq_of_isHomLift (P := P) _ _ (θ ≫ A.mul), h₀, h₁, rfl⟩⟩
    have : P.IsHomLift (singleStep i) (θ ≫ A.member 0) := h₀ ▸ A.isHomLift_member i
    exact eq_of_isHomLift (P := P) _ _ (θ ≫ A.member 0)

/-- **Products are unique** along each map to one step. -/
theorem IsProduct.unique {φ φ' : A.tuple p ⟶ A.obj} (h : A.IsProduct φ) (h' : A.IsProduct φ')
    (g : steps.{w} p ⟶ steps 1) [P.IsHomLift g φ] [P.IsHomLift g φ'] : φ = φ' := by
  induction hn : inputCount g using Nat.strong_induction_on generalizing g φ φ' with
  | _ n ih =>
    obtain ⟨i, ⟨rfl, hi⟩ | ⟨θ, τ, hτ, h₀, hg, hi, h₁, rfl⟩⟩ := h.exists_first_over g <;>
      obtain ⟨i', ⟨rfl, hi'⟩ | ⟨θ', τ', hτ', h₀', hg', hi', h₁', rfl⟩⟩ := h'.exists_first_over g
    · have : output (singleStep.{w} i) i' = some 0 := by
        rw [← hi, hi']
        exact output_selectSteps.2 rfl
      exact congrArg A.member (output_selectSteps.1 this)
    · exact (comp_convolvePair_ne_singleStep τ' i (hg'.trans hi)).elim
    · exact (comp_convolvePair_ne_singleStep τ i' (hg.trans hi')).elim
    · obtain rfl := eq_of_first_step h₀ h₀' (hg.trans hg'.symm)
      obtain rfl : i = i' := by
        have : output (singleStep.{w} i) i' = some 0 := by
          rw [← h₀, h₀']
          exact output_selectSteps.2 rfl
        exact output_selectSteps.1 this
      rw [A.hom_ext τ (Fin.forall_fin_two.2 ⟨hi.trans hi'.symm,
        ih _ (hn ▸ hg ▸ inputCount_lt h₀) h₁ h₁' (τ ≫ singleStep 1) rfl⟩)]

variable (A)

/-- **The map of tuples over a map of steps** whose members are products. -/
theorem existsUnique_map (g : steps.{w} p ⟶ steps q) : ∃! θ : A.tuple p ⟶ A.tuple q,
    P.IsHomLift g θ ∧ ∀ i, A.IsProduct (θ ≫ A.member i) := by
  choose φ hφ hφ' using fun i => A.exists_isProduct (g ≫ singleStep i)
  obtain ⟨θ, ⟨hθ, hm⟩, -⟩ := A.existsUnique_lift g (A.obj_tuple p) φ hφ
  refine ⟨θ, ⟨hθ, fun i => hm i ▸ hφ' i⟩, fun θ' ⟨_, hm'⟩ => A.hom_ext g fun i => ?_⟩
  exact (hm' i).unique (hm i ▸ hφ' i) (g ≫ singleStep i)

/-- The products of an algebra along a map of steps. -/
def map (g : steps.{w} p ⟶ steps q) : A.tuple p ⟶ A.tuple q :=
  (A.existsUnique_map g).choose

instance isHomLift_map (g : steps.{w} p ⟶ steps q) : P.IsHomLift g (A.map g) :=
  (A.existsUnique_map g).choose_spec.1.1

theorem isProduct_map (g : steps.{w} p ⟶ steps q) (i : Fin q) :
    A.IsProduct (A.map g ≫ A.member i) :=
  (A.existsUnique_map g).choose_spec.1.2 i

/-- A map of tuples whose members are products is a map of the algebra. -/
theorem eq_map (g : steps.{w} p ⟶ steps q) (θ : A.tuple p ⟶ A.tuple q) [P.IsHomLift g θ]
    (h : ∀ i, A.IsProduct (θ ≫ A.member i)) : θ = A.map g :=
  (A.existsUnique_map g).choose_spec.2 θ ⟨inferInstance, h⟩

theorem map_id : A.map (𝟙 (steps p)) = 𝟙 (A.tuple p) :=
  have := IsHomLift.id (A.obj_tuple p)
  (A.eq_map (𝟙 (steps p)) _ fun i => by
    rw [Category.id_comp]
    exact .member i).symm

/-- **The products of an algebra are functorial** in the maps of steps. -/
theorem map_comp {r : ℕ} (g : steps.{w} p ⟶ steps q) (h : steps.{w} q ⟶ steps r) :
    A.map (g ≫ h) = A.map g ≫ A.map h :=
  (A.eq_map (g ≫ h) _ fun i => by
    rw [Category.assoc]
    exact (A.isProduct_map h i).comp (A.isProduct_map g)).symm

/-- The map to one of the steps. -/
theorem map_singleStep_comp (i : Fin p) : A.map (singleStep i) ≫ A.member 0 = A.member i := by
  have : P.IsHomLift (singleStep.{w} i) (A.map (singleStep i) ≫ A.member 0) :=
    isHomLift_of_eq inferInstance (comp_singleStep_zero _)
  exact (A.isProduct_map _ 0).unique (.member i) (singleStep i)

/-- The map to the convolution of two steps. -/
theorem map_convolvePair_comp : A.map convolvePair ≫ A.member 0 = A.mul := by
  have : P.IsHomLift convolvePair.{w} (A.map convolvePair ≫ A.member 0) :=
    isHomLift_of_eq inferInstance (comp_singleStep_zero _)
  have h : ∀ i, A.IsProduct (𝟙 (A.tuple 2) ≫ A.member i) := fun i => by
    rw [Category.id_comp]
    exact .member i
  refine (A.isProduct_map _ 0).unique ?_ convolvePair
  rw [← Category.id_comp A.mul]
  exact .mul _ (h 0) (h 1)

end StepAlgebra

end SatakeTheory
