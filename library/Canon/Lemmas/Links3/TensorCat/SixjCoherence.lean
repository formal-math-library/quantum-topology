/-
The laws of the tensor category of a system of 6j-symbols.
-/
import Canon.Published3.TensorCat.SixjAssociator
import Canon.Published3.TensorCat.SixjProductMap
import Canon.Published3.TensorCat.SixjUnitor
import Mathlib.Algebra.Module.BigOperators

/-!
# The laws of the tensor category of a system of 6j-symbols

The tensor product of morphisms, the associativity isomorphism and the unit isomorphisms on pure
tensors, and the laws that make the families of vector spaces over a system of 6j-symbols a monoidal
category: the associativity and unit isomorphisms are natural isomorphisms and satisfy the pentagon
and triangle equations.
-/

open CategoryTheory TensorProduct

universe u w

noncomputable section

namespace Published3.SixjSymbols

variable {k : Type u} [Field k] {M : Type w} [Fintype M] [DecidableEq M] {D : SixjSymbols k M}

section Morphisms

/-- The tensor product of two morphisms sends `x ⊗ y` in the summand of a splitting to
`f x ⊗ g y` in the summand of the same splitting. -/
theorem tensorHom_split {A A' B B' : D.Cat} (f : A ⟶ A') (g : B ⟶ B') {a b c : M}
    (ξ : D.V a b c) (x : A.space a) (y : B.space b) :
    tensorHom f g c (split ξ (x ⊗ₜ y)) = split ξ (f a x ⊗ₜ g b y) :=
  DirectSum.lmap_lof ..

/-- The tensor product preserves identities. -/
theorem tensorHom_id (A B : D.Cat) : tensorHom (𝟙 A) (𝟙 B) = 𝟙 (tensorObj A B) :=
  funext fun _ => split_ext fun _ _ ξ x y => tensorHom_split (𝟙 A) (𝟙 B) ξ x y

/-- The tensor product preserves composition. -/
theorem tensorHom_comp {A A' A'' B B' B'' : D.Cat} (f : A ⟶ A') (g : B ⟶ B') (f' : A' ⟶ A'')
    (g' : B' ⟶ B'') : tensorHom f g ≫ tensorHom f' g' = tensorHom (f ≫ f') (g ≫ g') :=
  funext fun c => split_ext fun a b ξ x y => by
    change tensorHom f' g' c (tensorHom f g c (split ξ (x ⊗ₜ y))) = _
    rw [tensorHom_split, tensorHom_split, tensorHom_split]
    rfl

/-- The tensor product is additive in the first morphism. -/
theorem tensorHom_add_left {A A' B B' : D.Cat} (f f' : A ⟶ A') (g : B ⟶ B') :
    tensorHom (fun a => f a + f' a : A ⟶ A') g = fun c => tensorHom f g c + tensorHom f' g c :=
  funext fun c => split_ext fun a b ξ x y => by
    rw [LinearMap.add_apply, tensorHom_split, tensorHom_split, tensorHom_split, ← map_add,
      ← TensorProduct.add_tmul]
    rfl

/-- The tensor product is additive in the second morphism. -/
theorem tensorHom_add_right {A A' B B' : D.Cat} (f : A ⟶ A') (g g' : B ⟶ B') :
    tensorHom f (fun b => g b + g' b : B ⟶ B') = fun c => tensorHom f g c + tensorHom f g' c :=
  funext fun c => split_ext fun a b ξ x y => by
    rw [LinearMap.add_apply, tensorHom_split, tensorHom_split, tensorHom_split, ← map_add,
      ← TensorProduct.tmul_add]
    rfl

end Morphisms

section Associator

/-- The composite of two morphisms at a label. -/
theorem comp_apply {A B C : D.Cat} (f : A ⟶ B) (g : B ⟶ C) (a : M) :
    (f ≫ g) a = g a ∘ₗ f a :=
  rfl

/-- The identity at a label. -/
theorem id_apply (A : D.Cat) (a : M) : (𝟙 A : A ⟶ A) a = LinearMap.id :=
  rfl

/-- The associativity isomorphism on pure tensors: the left tree `(e, ξ, η)` goes to the sum of
the right trees with the 6j-symbols as coefficients. -/
theorem associatorHom_split (A B C : D.Cat) {a b c e u : M} (ξ : D.V a b e) (η : D.V e c u)
    (x : A.space a) (y : B.space b) (z : C.space c) :
    associatorHom A B C u (split η (split ξ (x ⊗ₜ y) ⊗ₜ z)) =
      ∑ r : Σ f, D.V a f u × D.V b c f, D.F a b c u ⟨e, ξ, η⟩ r •
        split r.2.1 (x ⊗ₜ split (A := B) (B := C) r.2.2 (y ⊗ₜ z)) := by
  rw [associatorHom, desc_split, TensorProduct.lift.tmul, desc_split]
  simp [LinearMap.sum_apply]

/-- The inverse of the associativity isomorphism on pure tensors: a right tree goes to the sum of
the left trees with the entries of the inverse matrix as coefficients. -/
theorem associatorInv_split (A B C : D.Cat) {a b c f u : M} (ξ : D.V a f u) (η : D.V b c f)
    (x : A.space a) (y : B.space b) (z : C.space c) :
    associatorInv A B C u (split ξ (x ⊗ₜ split η (y ⊗ₜ z))) =
      ∑ l : Σ e, D.V a b e × D.V e c u, D.Finv a b c u ⟨f, ξ, η⟩ l •
        split l.2.2 (split (A := A) (B := B) l.2.1 (x ⊗ₜ y) ⊗ₜ z) := by
  rw [associatorInv, desc_split, TensorProduct.lift.tmul, LinearMap.flip_apply, desc_split]
  simp [LinearMap.sum_apply]

/-- The associativity isomorphism followed by its inverse is the identity. -/
theorem associatorHom_comp_associatorInv (A B C : D.Cat) :
    associatorHom A B C ≫ associatorInv A B C = 𝟙 _ := by
  refine funext fun u => split_ext₃ fun a b c e ξ η x y z => ?_
  rw [comp_apply, id_apply, LinearMap.comp_apply, LinearMap.id_apply, associatorHom_split, map_sum]
  simp only [map_smul, associatorInv_split, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h := D.F_mul_Finv a b c u ⟨e, ξ, η⟩
  simp only [h]
  simp

/-- The inverse of the associativity isomorphism followed by the isomorphism is the identity. -/
theorem associatorInv_comp_associatorHom (A B C : D.Cat) :
    associatorInv A B C ≫ associatorHom A B C = 𝟙 _ := by
  refine funext fun u => split_ext₃' fun a b c e ξ η x y z => ?_
  rw [comp_apply, id_apply, LinearMap.comp_apply, LinearMap.id_apply, associatorInv_split, map_sum]
  simp only [map_smul, associatorHom_split, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h := D.Finv_mul_F a b c u ⟨e, ξ, η⟩
  simp only [h]
  simp

/-- The associativity isomorphism is natural. -/
theorem associatorHom_naturality {A A' B B' C C' : D.Cat} (f : A ⟶ A') (g : B ⟶ B')
    (h : C ⟶ C') :
    tensorHom (tensorHom f g) h ≫ associatorHom A' B' C' =
      associatorHom A B C ≫ tensorHom f (tensorHom g h) :=
  funext fun u => split_ext₃ fun a b c e ξ η x y z => by
    rw [comp_apply, comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      tensorHom_split, tensorHom_split, associatorHom_split, associatorHom_split, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, tensorHom_split, tensorHom_split]

/-- Reordering of a sum over trees with four leaves that are reached by three F-moves. -/
theorem sum_three_moves {N ρ σ τ : Type*} [AddCommMonoid N] [Fintype ρ] [Fintype σ] [Fintype τ]
    {α : σ → Type*} {β : ρ → σ → Type*} {γ : σ → τ → Type*} {δ : τ → Type*}
    [∀ s, Fintype (α s)] [∀ r s, Fintype (β r s)] [∀ s t, Fintype (γ s t)] [∀ t, Fintype (δ t)]
    (f : ∀ (r : ρ) (s : σ) (t : τ), α s → β r s → γ s t → δ t → N) :
    (∑ r : ρ, ∑ r' : Σ s, α s × β r s, ∑ r'' : Σ t, γ r'.1 t × δ t,
      f r r'.1 r''.1 r'.2.1 r'.2.2 r''.2.1 r''.2.2) =
    ∑ s, ∑ t, ∑ a : α s, ∑ b : γ s t, ∑ c : δ t, ∑ r, ∑ j : β r s, f r s t a j b c := by
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (β _ s))) (t := (Finset.univ : Finset τ))]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (α s))) (t := (Finset.univ : Finset τ))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (β _ s)))
    (t := (Finset.univ : Finset (γ s t)))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (β _ s)))
    (t := (Finset.univ : Finset (δ t)))]
  rw [Finset.sum_comm]

/-- Reordering of a sum over trees with four leaves that are reached by two F-moves. -/
theorem sum_two_moves {N σ τ : Type*} [AddCommMonoid N] [Fintype σ] [Fintype τ]
    {α : σ → Type*} {β : τ → Type*} {γ : σ → τ → Type*} {δ : τ → Type*}
    [∀ s, Fintype (α s)] [∀ s, Fintype (β s)] [∀ s t, Fintype (γ s t)] [∀ t, Fintype (δ t)]
    (f : ∀ (s : σ) (t : τ), α s → β t → γ s t → δ t → N) :
    (∑ r : Σ t, β t × δ t, ∑ r' : Σ s, α s × γ s r.1, f r'.1 r.1 r'.2.1 r.2.1 r'.2.2 r.2.2) =
    ∑ s, ∑ t, ∑ a : α s, ∑ b : γ s t, ∑ c : δ t, ∑ g : β t, f s t a g b c := by
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_comm (s := (Finset.univ : Finset σ))]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (δ t))) (t := (Finset.univ : Finset σ))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (δ t)))
    (t := (Finset.univ : Finset (α s)))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (δ t)))
    (t := (Finset.univ : Finset (γ s t)))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

/-- The pentagon equation of the associativity isomorphisms. -/
theorem associatorHom_pentagon (A B C E : D.Cat) :
    tensorHom (associatorHom A B C) (𝟙 E) ≫ associatorHom A (tensorObj B C) E ≫
        tensorHom (𝟙 A) (associatorHom B C E) =
      associatorHom (tensorObj A B) C E ≫ associatorHom A B (tensorObj C E) :=
  funext fun u => split_ext₄ fun a b c d p q ξ η ζ x y z w => by
    have hL : (tensorHom (associatorHom A B C) (𝟙 E) ≫ associatorHom A (tensorObj B C) E ≫
        tensorHom (𝟙 A) (associatorHom B C E)) u
          (split ζ (split η (split ξ (x ⊗ₜ y) ⊗ₜ z) ⊗ₜ w)) =
        ∑ r : Σ r, D.V a r q × D.V b c r, ∑ r' : Σ s, D.V a s u × D.V r.1 d s,
          ∑ r'' : Σ t, D.V b t r'.1 × D.V c d t,
            (D.F a b c q ⟨p, ξ, η⟩ r * D.F a r.1 d u ⟨q, r.2.1, ζ⟩ r' *
              D.F b c d r'.1 ⟨r.1, r.2.2, r'.2.2⟩ r'') •
            split r'.2.1 (x ⊗ₜ split r''.2.1 (y ⊗ₜ split (A := C) (B := E) r''.2.2 (z ⊗ₜ w))) := by
      rw [comp_apply, comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        tensorHom_split, associatorHom_split, id_apply, LinearMap.id_apply,
        TensorProduct.sum_tmul]
      simp only [map_sum, ← TensorProduct.smul_tmul', map_smul, associatorHom_split,
        tensorHom_split, TensorProduct.tmul_sum, TensorProduct.tmul_smul, Finset.smul_sum,
        smul_smul, id_apply, LinearMap.id_apply]
    have hR : (associatorHom (tensorObj A B) C E ≫ associatorHom A B (tensorObj C E)) u
          (split ζ (split η (split ξ (x ⊗ₜ y) ⊗ₜ z) ⊗ₜ w)) =
        ∑ r : Σ t, D.V p t u × D.V c d t, ∑ r' : Σ s, D.V a s u × D.V b r.1 s,
          (D.F p c d u ⟨q, η, ζ⟩ r * D.F a b r.1 u ⟨p, ξ, r.2.1⟩ r') •
          split r'.2.1 (x ⊗ₜ split r'.2.2 (y ⊗ₜ split (A := C) (B := E) r.2.2 (z ⊗ₜ w))) := by
      rw [comp_apply, LinearMap.comp_apply, associatorHom_split]
      simp only [map_sum, map_smul, associatorHom_split, Finset.smul_sum, smul_smul]
    rw [hL, hR]
    refine (sum_three_moves (α := fun s => D.V a s u)
      (β := fun (r : Σ r, D.V a r q × D.V b c r) s => D.V r.1 d s)
      (γ := fun s t => D.V b t s) (δ := fun t => D.V c d t) fun r s t a' j b' c' =>
        (D.F a b c q ⟨p, ξ, η⟩ r * D.F a r.1 d u ⟨q, r.2.1, ζ⟩ ⟨s, a', j⟩ *
          D.F b c d s ⟨r.1, r.2.2, j⟩ ⟨t, b', c'⟩) •
        split a' (x ⊗ₜ split b' (y ⊗ₜ split (A := C) (B := E) c' (z ⊗ₜ w)))).trans
      (Eq.trans ?_ (sum_two_moves (α := fun s => D.V a s u) (β := fun t => D.V p t u)
        (γ := fun s t => D.V b t s) (δ := fun t => D.V c d t) fun s t a' g b' c' =>
        (D.F p c d u ⟨q, η, ζ⟩ ⟨t, g, c'⟩ * D.F a b t u ⟨p, ξ, g⟩ ⟨s, a', b'⟩) •
        split a' (x ⊗ₜ split b' (y ⊗ₜ split (A := C) (B := E) c' (z ⊗ₜ w)))).symm)
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
      Finset.sum_congr rfl fun c' _ => ?_
    simp only [← Finset.sum_smul]
    rw [D.pentagon a b c d u p q s t ξ η ζ a' b' c', Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type]

end Associator

section Unitors

variable (D) in
/-- The vector `1` of the unit object at the vacuum label. -/
def vacuum : (tensorUnit D).space D.one :=
  fun _ => 1

/-- Every vector of the unit object at the vacuum label is a multiple of the vector `1`. -/
theorem eq_smul_vacuum (s : (tensorUnit D).space D.one) : s = vacuumCoord D s • vacuum D :=
  funext fun _ => (mul_one _).symm

/-- The unit object is zero at the other labels. -/
theorem eq_zero_of_ne {a : M} (h : a ≠ D.one) (s : (tensorUnit D).space a) : s = 0 :=
  funext fun h' => absurd h'.down.down h

/-- The left unit isomorphism sends `1 ⊗ x` to `x`. -/
theorem leftUnitorHom_split (A : D.Cat) {c : M} (x : A.space c) :
    leftUnitorHom A c (split (D.unitR c) (vacuum D ⊗ₜ x)) = x := by
  change TensorProduct.lift _ (DirectSum.component k (Σ a b, D.V a b c) _ ⟨D.one, c, D.unitR c⟩
    (DirectSum.lof k (Σ a b, D.V a b c)
      (fun p => (tensorUnit D).space p.1 ⊗[k] A.space p.2.1)
      ⟨D.one, c, D.unitR c⟩ (vacuum D ⊗ₜ x))) = x
  rw [DirectSum.component.lof_self, TensorProduct.lift.tmul]
  change (1 : k) • x = x
  exact one_smul k x

/-- The right unit isomorphism sends `x ⊗ 1` to `x`. -/
theorem rightUnitorHom_split (A : D.Cat) {c : M} (x : A.space c) :
    rightUnitorHom A c (split (D.unitL c) (x ⊗ₜ vacuum D)) = x := by
  change TensorProduct.lift _ (DirectSum.component k (Σ a b, D.V a b c) _ ⟨c, D.one, D.unitL c⟩
    (DirectSum.lof k (Σ a b, D.V a b c)
      (fun p => A.space p.1 ⊗[k] (tensorUnit D).space p.2.1)
      ⟨c, D.one, D.unitL c⟩ (x ⊗ₜ vacuum D))) = x
  rw [DirectSum.component.lof_self, TensorProduct.lift.tmul]
  change (1 : k) • x = x
  exact one_smul k x

/-- Linear maps out of `(𝟙 ⊗ A)_c` agree if they agree on the vectors `1 ⊗ x`. -/
theorem unit_split_ext {A : D.Cat} {c : M} {N : Type*} [AddCommMonoid N] [Module k N]
    {f g : (tensorObj (tensorUnit D) A).space c →ₗ[k] N}
    (h : ∀ x : A.space c, f (split (D.unitR c) (vacuum D ⊗ₜ x)) =
      g (split (D.unitR c) (vacuum D ⊗ₜ x))) : f = g := by
  refine split_ext fun a b ξ s x => ?_
  by_cases ha : a = D.one
  · subst ha
    obtain rfl := D.vacuum_left b c ξ
    rw [D.unitR_unique b ξ, eq_smul_vacuum s, ← TensorProduct.smul_tmul', map_smul, map_smul,
      map_smul, h]
  · rw [eq_zero_of_ne ha s, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]

/-- Linear maps out of `(A ⊗ 𝟙)_c` agree if they agree on the vectors `x ⊗ 1`. -/
theorem split_unit_ext {A : D.Cat} {c : M} {N : Type*} [AddCommMonoid N] [Module k N]
    {f g : (tensorObj A (tensorUnit D)).space c →ₗ[k] N}
    (h : ∀ x : A.space c, f (split (D.unitL c) (x ⊗ₜ vacuum D)) =
      g (split (D.unitL c) (x ⊗ₜ vacuum D))) : f = g := by
  refine split_ext fun a b ξ x s => ?_
  by_cases hb : b = D.one
  · subst hb
    obtain rfl := D.vacuum_right a c ξ
    rw [D.unitL_unique a ξ, eq_smul_vacuum s, TensorProduct.tmul_smul, map_smul, map_smul,
      map_smul, h]
  · rw [eq_zero_of_ne hb s, TensorProduct.tmul_zero, map_zero, map_zero, map_zero]

/-- The two maps between `𝟙 ⊗ A` and `A` are inverse to each other. -/
theorem leftUnitor_inverse (A : D.Cat) :
    leftUnitorHom A ≫ leftUnitorInv A = 𝟙 _ ∧ leftUnitorInv A ≫ leftUnitorHom A = 𝟙 _ :=
  ⟨funext fun c => unit_split_ext fun x => congrArg (leftUnitorInv A c) (leftUnitorHom_split A x),
    funext fun _ => LinearMap.ext fun x => leftUnitorHom_split A x⟩

/-- The two maps between `A ⊗ 𝟙` and `A` are inverse to each other. -/
theorem rightUnitor_inverse (A : D.Cat) :
    rightUnitorHom A ≫ rightUnitorInv A = 𝟙 _ ∧ rightUnitorInv A ≫ rightUnitorHom A = 𝟙 _ :=
  ⟨funext fun c => split_unit_ext fun x => congrArg (rightUnitorInv A c) (rightUnitorHom_split A x),
    funext fun _ => LinearMap.ext fun x => rightUnitorHom_split A x⟩

/-- The left unit isomorphism is natural. -/
theorem leftUnitorHom_naturality {A B : D.Cat} (f : A ⟶ B) :
    tensorHom (𝟙 (tensorUnit D)) f ≫ leftUnitorHom B = leftUnitorHom A ≫ f :=
  funext fun c => unit_split_ext fun x => by
    rw [comp_apply, comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      tensorHom_split, leftUnitorHom_split, id_apply, LinearMap.id_apply, leftUnitorHom_split]

/-- The right unit isomorphism is natural. -/
theorem rightUnitorHom_naturality {A B : D.Cat} (f : A ⟶ B) :
    tensorHom f (𝟙 (tensorUnit D)) ≫ rightUnitorHom B = rightUnitorHom A ≫ f :=
  funext fun c => split_unit_ext fun x => by
    rw [comp_apply, comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      tensorHom_split, rightUnitorHom_split, id_apply, LinearMap.id_apply, rightUnitorHom_split]

/-- The triangle equation of the associativity and unit isomorphisms. -/
theorem associatorHom_triangle (A B : D.Cat) :
    associatorHom A (tensorUnit D) B ≫ tensorHom (𝟙 A) (leftUnitorHom B) =
      tensorHom (rightUnitorHom A) (𝟙 B) := by
  refine funext fun u => split_ext fun e c η t y => ?_
  have key : (TensorProduct.curry ((associatorHom A (tensorUnit D) B ≫
        tensorHom (𝟙 A) (leftUnitorHom B)) u ∘ₗ split η)).flip y =
      (TensorProduct.curry (tensorHom (rightUnitorHom A) (𝟙 B) u ∘ₗ split η)).flip y := by
    refine split_unit_ext fun x => ?_
    change tensorHom (𝟙 A) (leftUnitorHom B) u (associatorHom A (tensorUnit D) B u
      (split η (split (D.unitL e) (x ⊗ₜ vacuum D) ⊗ₜ y))) =
      tensorHom (rightUnitorHom A) (𝟙 B) u (split η (split (D.unitL e) (x ⊗ₜ vacuum D) ⊗ₜ y))
    rw [associatorHom_split, tensorHom_split, rightUnitorHom_split, map_sum, Fintype.sum_sigma,
      Finset.sum_eq_single c]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single η]
      · rw [Finset.sum_eq_single (D.unitR c) (fun ζ _ h => absurd (D.unitR_unique c ζ) h)
          (fun h => absurd (Finset.mem_univ _) h), D.triangle, if_pos rfl, one_smul,
          tensorHom_split, leftUnitorHom_split]
        rfl
      · intro ψ _ hψ
        refine Finset.sum_eq_zero fun ζ _ => ?_
        rw [D.unitR_unique c ζ, D.triangle, if_neg (Ne.symm hψ), zero_smul, map_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun f _ hf => Finset.sum_eq_zero fun r _ => absurd (D.vacuum_left c f r.2).symm hf
    · exact fun h => absurd (Finset.mem_univ _) h
  exact LinearMap.congr_fun key t

end Unitors

end Published3.SixjSymbols
