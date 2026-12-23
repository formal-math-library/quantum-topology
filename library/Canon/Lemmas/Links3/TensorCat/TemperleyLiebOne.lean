import Canon.Lemmas.TemperleyLieb.Pivotal
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.TensorCat.NegligibleIdeal
import Canon.TensorCat.Unitary

/-!
# The Temperley–Lieb category at loop value one

Over the complex numbers the reflection of diagrams in a horizontal line, with the coefficients
conjugated, is a dagger of the Temperley–Lieb category.  At loop value one a combination of diagrams
is negligible exactly when the sum of its coefficients is zero, unless there are no diagrams in the
opposite direction.

* `total`: the sum of the coefficients.
* `dagger`: the dagger.
* `dagger_mem_negligible`: the dagger of a negligible morphism is negligible.
-/

noncomputable section

namespace Published3.TemperleyLiebOne

open CategoryTheory MonoidalCategory TensorCat TemperleyLiebB

variable {l m n : ℕ}

/-- The sum of the coefficients of a combination of diagrams. -/
def total : (Diagram m n →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.lsum ℂ fun _ => LinearMap.id

theorem total_single (D : Diagram m n) (c : ℂ) : total (Finsupp.single D c) = c := by
  simp [total]

theorem total_compose (x : Diagram l m →₀ ℂ) (y : Diagram m n →₀ ℂ) :
    total (compose 1 x y) = total x * total y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂, add_mul]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂, mul_add]
    | single b s =>
      rw [compose_single_single, total_single, total_single, total_single, one_pow, mul_one]

/-- The reflection in a horizontal line with the coefficients conjugated. -/
def reflect : (Diagram m n →₀ ℂ) →ₛₗ[starRingEnd ℂ] (Diagram n m →₀ ℂ) :=
  flipLin.comp (Finsupp.mapRange.linearMap (starRingEnd ℂ).toSemilinearMap)

theorem reflect_single (D : Diagram m n) (c : ℂ) :
    reflect (Finsupp.single D c) = Finsupp.single D.flip (star c) := by
  simp [reflect, flipLin_single]

theorem total_reflect (x : Diagram m n →₀ ℂ) : total (reflect x) = star (total x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r => rw [reflect_single, total_single, total_single]

theorem reflect_compose (x : Diagram l m →₀ ℂ) (y : Diagram m n →₀ ℂ) :
    reflect (compose 1 x y) = compose 1 (reflect y) (reflect x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
    | single b s =>
      rw [compose_single_single, reflect_single, reflect_single, reflect_single,
        compose_single_single, Diagram.flip_comp]
      simp [mul_comm]

theorem reflect_reflect (x : Diagram m n →₀ ℂ) : reflect (reflect x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single a r => rw [reflect_single, reflect_single, Diagram.flip_flip, star_star]

/-- The dagger of the Temperley–Lieb category at loop value one. -/
@[instance_reducible]
def dagger : DaggerCategory (TLCat ℂ 1) where
  dagger {m n} := reflect (m := m) (n := n)
  dagger_comp x y := reflect_compose x y
  dagger_dagger x := reflect_reflect x

/-- The trace of an endomorphism is the sum of its coefficients. -/
theorem leftTrace_eq_total_smul (x : Diagram n n →₀ ℂ) :
    PivotalCategoryB.leftTrace (X := TLCat.obj ℂ 1 n) x = total x • 𝟙 (𝟙_ (TLCat ℂ 1)) := by
  induction x using Finsupp.induction_linear with
  | zero => exact (PivotalCategoryB.leftTrace_zero _).trans (by rw [map_zero, zero_smul])
  | add x₁ x₂ h₁ h₂ =>
    exact (PivotalCategoryB.leftTrace_add (X := TLCat.obj ℂ 1 n) x₁ x₂).trans
      (by rw [h₁, h₂, map_add, add_smul])
  | single a r =>
    obtain ⟨e, he, -⟩ := TLCat.exists_leftTrace_single (k := ℂ) (δ := 1) a
    have h : Finsupp.single a r = r • Finsupp.single a 1 := by simp
    rw [total_single, h]
    refine (PivotalCategoryB.leftTrace_smul (X := TLCat.obj ℂ 1 n) r (Finsupp.single a 1)).trans ?_
    rw [he, one_pow, one_smul]

/-- A combination of diagrams is negligible when the sum of its coefficients is zero, or all the
combinations of diagrams in the opposite direction have this property. -/
theorem mem_negligible_iff (x : Diagram m n →₀ ℂ) :
    x ∈ (TensorIdeal.negligible ℂ (TLCat ℂ 1)).hom (TLCat.obj ℂ 1 m) (TLCat.obj ℂ 1 n) ↔
      ∀ y : Diagram n m →₀ ℂ, total x * total y = 0 := by
  refine (TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero (C := TLCat ℂ 1)
    (X := TLCat.obj ℂ 1 m) (Y := TLCat.obj ℂ 1 n) x).trans (forall_congr' fun y => ?_)
  have h : PivotalCategoryB.leftTrace (X := TLCat.obj ℂ 1 m) (compose 1 x y) =
      (total x * total y) • 𝟙 (𝟙_ (TLCat ℂ 1)) :=
    (leftTrace_eq_total_smul (compose 1 x y)).trans
      (congrArg (fun c => c • 𝟙 (𝟙_ (TLCat ℂ 1))) (total_compose x y))
  refine (Eq.congr_left h).trans ?_
  rw [smul_eq_zero]
  exact or_iff_left fun h1 => one_ne_zero (α := ℂ)
    ((total_single (Diagram.id 0) 1).symm.trans ((congrArg total h1).trans (map_zero _)))

/-- Combinations of diagrams with the same sum of coefficients are equal modulo negligible
morphisms. -/
theorem map_eq_map {x y : Diagram m n →₀ ℂ} (h : total x = total y) :
    (TensorIdeal.negligible ℂ (TLCat ℂ 1)).quotientFunctor.map
        (X := TLCat.obj ℂ 1 m) (Y := TLCat.obj ℂ 1 n) x =
      (TensorIdeal.negligible ℂ (TLCat ℂ 1)).quotientFunctor.map y :=
  (TensorIdeal.quotientFunctor_map_eq_iff _ _ _).2 ((mem_negligible_iff (x - y)).2 fun _ => by
    rw [map_sub, h, sub_self, zero_mul])

/-- The composite of a diagram and its reflection is the identity modulo negligible morphisms. -/
theorem map_comp_map_reflect (D : Diagram m n) :
    (TensorIdeal.negligible ℂ (TLCat ℂ 1)).quotientFunctor.map
        (X := TLCat.obj ℂ 1 m) (Y := TLCat.obj ℂ 1 n) (Finsupp.single D 1) ≫
      (TensorIdeal.negligible ℂ (TLCat ℂ 1)).quotientFunctor.map (reflect (Finsupp.single D 1)) =
      𝟙 _ := by
  refine ((TensorIdeal.negligible ℂ (TLCat ℂ 1)).quotientFunctor.map_comp (Finsupp.single D 1)
    (reflect (Finsupp.single D 1))).symm.trans
    ((map_eq_map (y := Finsupp.single (Diagram.id m) 1) ?_).trans
      (CategoryTheory.Functor.map_id _ _))
  change total (compose 1 _ _) = _
  simp [total_compose, total_reflect, total_single]

/-- No object is zero modulo negligible morphisms. -/
theorem id_ne_zero (n : ℕ) :
    𝟙 ((TensorIdeal.negligible ℂ (TLCat ℂ 1)).quotientFunctor.obj (TLCat.obj ℂ 1 n)) ≠ 0 :=
  fun h => one_ne_zero (α := ℂ) <| by
    have h1 := (mem_negligible_iff (Finsupp.single (Diagram.id n) 1)).1
      (((TensorIdeal.negligible ℂ (TLCat ℂ 1)).quotientFunctor_map_eq_zero_iff _).1 h)
      (Finsupp.single (Diagram.id n) 1)
    rwa [total_single, mul_one] at h1

theorem total_reflect_mul {x : Diagram m n →₀ ℂ} (y : Diagram m n →₀ ℂ)
    (h : total x * total (reflect y) = 0) : total (reflect x) * total y = 0 := by
  rw [total_reflect] at h ⊢
  rw [← star_star (total y), ← star_mul', h, star_zero]

attribute [local instance] dagger in
/-- The adjoint of a negligible morphism is negligible. -/
theorem dagger_mem_negligible {X Y : TLCat ℂ 1} {f : X ⟶ Y}
    (hf : f ∈ (TensorIdeal.negligible ℂ (TLCat ℂ 1)).hom X Y) :
    DaggerCategory.dagger f ∈ (TensorIdeal.negligible ℂ (TLCat ℂ 1)).hom Y X :=
  (mem_negligible_iff (m := Y) (n := X) _).2 fun y =>
    total_reflect_mul y ((mem_negligible_iff (m := X) (n := Y) f).1 hf (reflect y))

end Published3.TemperleyLiebOne

end
