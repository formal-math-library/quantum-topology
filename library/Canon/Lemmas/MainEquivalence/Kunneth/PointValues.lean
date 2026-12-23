import Canon.Lemmas.MainEquivalence.Kunneth.ProductValues
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Products of values at an exterior product

The values of a functor at an exterior product of two objects contain the products of the values at
the factors.  They are independent, they come from exterior products of morphisms, and they span the
values that come from such products.

## Main results

* `MainEquivalence.ValueProducts.injective_productAt`: products of values are independent.
* `MainEquivalence.ValueProducts.mem_span_productAt`: values that come from exterior products.
* `MainEquivalence.ValueProducts.exists_eq_of_productAt`: factors whose values form a line.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace MainEquivalence

section Forms

variable {k ι : Type*} [Field k] [DecidableEq ι] {A B : ι → Type*} [∀ i, AddCommGroup (A i)]
  [∀ i, Module k (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)] {C : Type*}
  [AddCommGroup C] [Module k C] {f : ∀ i, A i →ₗ[k] B i →ₗ[k] C}

/-- Pairings with values in one space are independent if linear forms on the second factors extend
to their values. -/
theorem injective_toModule_lift (h : ∀ i (φ : Module.Dual k (B i)), ∃ r : C →ₗ[k] A i,
      (∀ a b, r (f i a b) = φ b • a) ∧ ∀ j ≠ i, ∀ a b, r (f j a b) = 0) :
    Function.Injective (DirectSum.toModule k ι C fun i => TensorProduct.lift (f i)) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun s hs => DFinsupp.ext fun i => ?_
  let b := Module.Basis.ofVectorSpace k (B i)
  refine (equivFinsuppOfBasisRight b).injective (Finsupp.ext fun n => ?_)
  obtain ⟨r, h₁, h₂⟩ := h i (b.coord n)
  have key : (r ∘ₗ DirectSum.toModule k ι C fun i => TensorProduct.lift (f i)) =
      Finsupp.lapply n ∘ₗ (equivFinsuppOfBasisRight b).toLinearMap ∘ₗ
        DirectSum.component k ι _ i := by
    refine DirectSum.linearMap_ext _ fun j => TensorProduct.ext' fun x y => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp [h₁, DirectSum.component.lof_self]
    · simp [h₂ j hj, DirectSum.component.of, hj]
  exact congr($key s).symm.trans ((congrArg r hs).trans (map_zero r))

end Forms

section Points

variable {k Q₁ Q₂ Q C₁ C₂ C : Type*} [Field k] [Category* Q₁] [Category* Q₂] [Category* Q]
  [Category* C₁] [Category* C₂] [Category* C] [Preadditive C₁] [Preadditive C₂] [Preadditive C]
  [Linear k C₁] [Linear k C₂] [Linear k C] [HasShift C₁ ℤ] [HasShift C₂ ℤ] [HasShift C ℤ]
  {y₁ : C₁} {y₂ : C₂} {y : C} {e₁ : Q₁ ⥤ C₁} {e₂ : Q₂ ⥤ C₂} {e : Q ⥤ C} {X : Q₁ ⥤ Q₂ ⥤ Q}
  (V : ValueProducts k y₁ y₂ y e₁ e₂ e X) {N₁ : Q₁} {N₂ : Q₂} {N : Q}
  (u : (X.obj N₁).obj N₂ ≅ N)

namespace ValueProducts

/-- Products of values at an object that is isomorphic to an exterior product. -/
def productAt (i j m : ℤ) (h : i + j = m) : (y₂ ⟶ (e₂.obj N₂)⟦i⟧) →ₗ[k]
    (y₁ ⟶ (e₁.obj N₁)⟦j⟧) →ₗ[k] (y ⟶ (e.obj N)⟦m⟧) :=
  (V.mul N₁ N₂ j i m ((add_comm j i).trans h)).flip.compr₂
    (Linear.rightComp k _ ((e.map u.hom)⟦m⟧' ))

theorem productAt_apply (i j m : ℤ) (h : i + j = m) (a : y₂ ⟶ (e₂.obj N₂)⟦i⟧)
    (b : y₁ ⟶ (e₁.obj N₁)⟦j⟧) : V.productAt u i j m h a b =
      V.mul N₁ N₂ j i m ((add_comm j i).trans h) b a ≫ (e.map u.hom)⟦m⟧' :=
  rfl

/-- The products are independent. -/
theorem injective_productAt (m : ℤ) :
    Function.Injective (DirectSum.toModule k {p : ℤ × ℤ // p.1 + p.2 = m} (y ⟶ (e.obj N)⟦m⟧)
      fun p => TensorProduct.lift (V.productAt u p.1.1 p.1.2 m p.2)) := by
  refine injective_toModule_lift fun ⟨⟨i, j⟩, h⟩ φ => ?_
  obtain ⟨r, h₁, h₂⟩ := V.exists_apply_mul N₁ N₂ j i m ((add_comm j i).trans h) φ
  have key (i' j' h') (a : y₂ ⟶ (e₂.obj N₂)⟦i'⟧) (b : y₁ ⟶ (e₁.obj N₁)⟦j'⟧) :
      V.productAt u i' j' m h' a b ≫ (e.map u.inv)⟦m⟧' =
        V.mul N₁ N₂ j' i' m ((add_comm j' i').trans h') b a := by
    rw [productAt_apply, Category.assoc, ← Functor.map_comp, ← e.map_comp, u.hom_inv_id]
    simp
  refine ⟨r ∘ₗ Linear.rightComp k _ ((e.map u.inv)⟦m⟧' ), fun a b => ?_, ?_⟩
  · exact (congrArg r (key i j h a b)).trans (h₁ b a)
  · rintro ⟨⟨i', j'⟩, h'⟩ hne a b
    exact (congrArg r (key i' j' h' a b)).trans (h₂ _ _ _ (fun e => hne (by grind)) b a)

variable {M₁ : Q₁} {M₂ : Q₂} {K : Q} (c : (X.obj M₁).obj M₂ ≅ K)

include c

/-- Products of values that come from `M₁` and `M₂` come from their exterior product. -/
theorem exists_productAt_eq {f : M₁ ⟶ N₁} {g : M₂ ⟶ N₂} {i j m : ℤ} (h : i + j = m)
    {a : y₂ ⟶ (e₂.obj N₂)⟦i⟧} {a' : y₂ ⟶ (e₂.obj M₂)⟦i⟧} (ha : a = a' ≫ (e₂.map g)⟦i⟧' )
    {b : y₁ ⟶ (e₁.obj N₁)⟦j⟧} {b' : y₁ ⟶ (e₁.obj M₁)⟦j⟧} (hb : b = b' ≫ (e₁.map f)⟦j⟧' ) :
    ∃ (x : y ⟶ (e.obj K)⟦m⟧) (t : K ⟶ N), V.productAt u i j m h a b = x ≫ (e.map t)⟦m⟧' := by
  refine ⟨V.mul M₁ M₂ j i m ((add_comm j i).trans h) b' a' ≫ (e.map c.hom)⟦m⟧' ,
    c.inv ≫ ((X.map f).app M₂ ≫ (X.obj N₁).map g) ≫ u.hom, ?_⟩
  rw [productAt_apply, ha, hb, V.mul_comp]
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc]

/-- Values that come from exterior products are sums of products. -/
theorem mem_span_productAt {t : K ⟶ N} {f : M₁ ⟶ N₁} {g : M₂ ⟶ N₂}
    (ht : ((X.map f).app M₂ ≫ (X.obj N₁).map g) ≫ u.hom = c.hom ≫ t) {m : ℤ}
    (x : y ⟶ (e.obj K)⟦m⟧) : x ≫ (e.map t)⟦m⟧' ∈ Submodule.span k
      {z | ∃ i j h a b, z = V.productAt u i j m h (a ≫ (e₂.map g)⟦i⟧' ) (b ≫ (e₁.map f)⟦j⟧' )} := by
  have h := Submodule.mem_map_of_mem (f := Linear.rightComp k y ((e.map (c.hom ≫ t))⟦m⟧' ))
    (V.mem_span M₁ M₂ m (x ≫ (e.map c.inv)⟦m⟧' ))
  have h₀ : (x ≫ (e.map c.inv)⟦m⟧' ) ≫ (e.map (c.hom ≫ t))⟦m⟧' = x ≫ (e.map t)⟦m⟧' := by
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc]
  rw [Submodule.map_span, Linear.rightComp_apply, h₀] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨j, i, h, b, a, rfl⟩, rfl⟩
  refine ⟨i, j, (add_comm i j).trans h, a, b, ?_⟩
  rw [productAt_apply, V.mul_comp, Linear.rightComp_apply, ← ht]
  simp only [Functor.map_comp, Category.assoc]

section Line

variable {b₀ : y₁ ⟶ (e₁.obj N₁)⟦(0 : ℤ)⟧} (hb₀ : b₀ ≠ 0)

include hb₀

omit c in
/-- Multiplication by a value of the first factor is injective. -/
theorem injective_productAt_left (m : ℤ) :
    Function.Injective fun a => V.productAt u m 0 m (add_zero m) a b₀ := by
  refine (injective_iff_map_eq_zero ((V.productAt u m 0 m (add_zero m)).flip b₀)).2 fun a ha => ?_
  obtain ⟨φ, hφ⟩ := not_forall.1 fun h => hb₀ ((Module.forall_dual_apply_eq_zero_iff k b₀).1 h)
  obtain ⟨r, hr, -⟩ := V.exists_apply_mul N₁ N₂ 0 m m (zero_add m) φ
  have h := (cancel_mono ((e.map u.hom)⟦m⟧' )).1 (ha.trans Limits.zero_comp.symm)
  exact (smul_eq_zero.1 ((hr b₀ a).symm.trans ((congrArg r h).trans (map_zero r)))).resolve_left hφ

variable (hb : ∀ b : y₁ ⟶ (e₁.obj N₁)⟦(0 : ℤ)⟧, ∃ r : k, b = r • b₀)
  (h₀ : ∀ j : ℤ, j ≠ 0 → ∀ b : y₁ ⟶ (e₁.obj N₁)⟦j⟧, b = 0)

include hb h₀

/-- **If the values of the first factor form a line**, products that come from an exterior product
have factors that come from the second sheaf. -/
theorem exists_eq_of_productAt {t : K ⟶ N} {f : M₁ ⟶ N₁} {g : M₂ ⟶ N₂}
    (ht : ((X.map f).app M₂ ≫ (X.obj N₁).map g) ≫ u.hom = c.hom ≫ t) {m : ℤ}
    {x : y ⟶ (e.obj K)⟦m⟧} {a : y₂ ⟶ (e₂.obj N₂)⟦m⟧}
    (h : V.productAt u m 0 m (add_zero m) a b₀ = x ≫ (e.map t)⟦m⟧' ) :
    ∃ a', a = a' ≫ (e₂.map g)⟦m⟧' := by
  let φ := (V.productAt u m 0 m (add_zero m)).flip b₀ ∘ₗ Linear.rightComp k y₂ ((e₂.map g)⟦m⟧' )
  have key : x ≫ (e.map t)⟦m⟧' ∈ LinearMap.range φ := by
    refine Submodule.span_le.2 ?_ (V.mem_span_productAt u c ht x)
    rintro _ ⟨i, j, h, a', b, rfl⟩
    rcases eq_or_ne j 0 with rfl | hj
    · obtain rfl : i = m := (add_zero i).symm.trans h
      obtain ⟨r, hr⟩ := hb (b ≫ (e₁.map f)⟦(0 : ℤ)⟧' )
      exact ⟨r • a', by simp [φ, hr]⟩
    · rw [h₀ j hj (b ≫ _), map_zero]
      exact zero_mem _
  obtain ⟨a', ha'⟩ := key
  exact ⟨a', (V.injective_productAt_left u hb₀ m (ha'.trans h.symm)).symm⟩

end Line

end ValueProducts

end Points

end MainEquivalence

end
