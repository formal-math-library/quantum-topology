/-
An algebra and its completed tensor square as a complete filtered module and its tensor square.
-/
import Canon.Lemmas.StatementNotions.CompleteHopf.Monoidal
import Canon.Lemmas.StatementNotions.CompleteHopf.Transport

/-!
# Models of completed tensor squares

A complete Hopf algebra consists of an algebra `A` and of an algebra `A₂` that is a model of the
completed tensor square of `A`.  Its laws, which hold to every order, are identities between
morphisms of complete filtered modules.

## Main definitions

* `StatementNotions.SquareModel F F₂ l r X`: the identification of `A` and `A₂` with the complete
  filtered module `X` and its tensor square.

## Main results

* `StatementNotions.SquareModel.app_toSquare_eq_iff`: an identity holds if it holds to every order.
* `StatementNotions.SquareModel.coassoc_iff`: the coassociative law.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace StatementNotions

open CompleteFilteredModule

variable {k : Type u} [CommRing k] {A A₂ : Type*} [Ring A] [Algebra k A] [Ring A₂] [Algebra k A₂]

/-- The algebra `A` with the filtration `F` is the complete filtered module `X`, and the algebra
`A₂` with the filtration `F₂` is the tensor square of `X`, where `x ⊗ y` is `l x * r y`. -/
structure SquareModel (F : ℕ → Submodule k A) (F₂ : ℕ → Submodule k A₂) (l r : A →ₐ[k] A₂)
    (X : CompleteFilteredModule k) where
  /-- The elements of the algebra as elements of the module. -/
  toObject : A ≃ₗ[k] X
  /-- The elements of the completed tensor square as elements of the tensor square. -/
  toSquare : A₂ ≃ₗ[k] (X ⊗ X : CompleteFilteredModule k)
  /-- The filtrations correspond. -/
  toObject_mem_iff' : ∀ m x, toObject x ∈ X.filtration m ↔ x ∈ F m
  /-- The filtrations of the squares correspond. -/
  toSquare_mem_iff' : ∀ m t, toSquare t ∈ (X ⊗ X : CompleteFilteredModule k).filtration m ↔ t ∈ F₂ m
  /-- Tensors correspond to products. -/
  toSquare_mul : ∀ x y, toSquare (l x * r y) = pure (toObject x) (toObject y)

namespace SquareModel

variable {F : ℕ → Submodule k A} {F₂ : ℕ → Submodule k A₂} {l r : A →ₐ[k] A₂}
  {X Y : CompleteFilteredModule k} (e : SquareModel F F₂ l r X)

attribute [simp] toSquare_mul

theorem toObject_mem_iff {m : ℕ} {x : A} : e.toObject x ∈ X.filtration m ↔ x ∈ F m :=
  e.toObject_mem_iff' m x

theorem toSquare_mem_iff {m : ℕ} {t : A₂} :
    e.toSquare t ∈ (X ⊗ X : CompleteFilteredModule k).filtration m ↔ t ∈ F₂ m :=
  e.toSquare_mem_iff' m t

theorem toSquare_left (x : A) : e.toSquare (l x) = pure (e.toObject x) (e.toObject 1) := by
  rw [← e.toSquare_mul, map_one, mul_one]

theorem toSquare_right (x : A) : e.toSquare (r x) = pure (e.toObject 1) (e.toObject x) := by
  rw [← e.toSquare_mul, map_one, one_mul]

theorem toSquare_tensorLift (t : A ⊗[k] A) : e.toSquare (tensorLift l r t) =
    ofTensor X X (TensorProduct.congr e.toObject e.toObject t) :=
  LinearMap.congr_fun (f := e.toSquare.toLinearMap ∘ₗ tensorLift l r)
    (g := ofTensor X X ∘ₗ (TensorProduct.congr e.toObject e.toObject).toLinearMap)
    (TensorProduct.ext' e.toSquare_mul) t

include e in
/-- The algebra is complete. -/
theorem isCompletion_id : IsCompletion F F LinearMap.id :=
  X.isCompletion.congr X.antitone e.toObject.symm e.toObject.symm (fun _ => rfl)
    (fun m x => by rw [← e.toObject_mem_iff, e.toObject.apply_symm_apply])
    fun m x => by rw [← e.toObject_mem_iff, e.toObject.apply_symm_apply]

include e in
/-- The completed tensor square is the completion of the tensor square. -/
theorem isCompletion : IsCompletion (tensorFiltration F F) F₂ (tensorLift l r) :=
  isCompletion_ofTensor.congr (antitone_tensorFiltration X.antitone X.antitone)
    (TensorProduct.congr e.toObject e.toObject).symm e.toSquare.symm
    (fun t => by rw [LinearEquiv.eq_symm_apply, toSquare_tensorLift, LinearEquiv.apply_symm_apply])
    (fun m t => by
      rw [← congr_mem_tensorFiltration_iff e.toObject_mem_iff' e.toObject_mem_iff',
        LinearEquiv.apply_symm_apply])
    fun m t => by rw [← e.toSquare_mem_iff, e.toSquare.apply_symm_apply]; rfl

/-- Values of a morphism on the completed tensor square are near to values on the tensor square. -/
theorem app_toSquare_sub_mem {f : X ⊗ X ⟶ Y} {g : A ⊗[k] A →ₗ[k] Y}
    (h : ∀ x y, app f (pure (e.toObject x) (e.toObject y)) = g (x ⊗ₜ y)) {z : A₂} {m : ℕ}
    {t : A ⊗[k] A} (ht : z - tensorLift l r t ∈ F₂ m) :
    app f (e.toSquare z) - g t ∈ Y.filtration m := by
  have hg : app f ∘ₗ e.toSquare.toLinearMap ∘ₗ tensorLift l r = g :=
    TensorProduct.ext' fun x y => (congrArg (app f) (e.toSquare_mul x y)).trans (h x y)
  rw [← hg, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, ← map_sub, ← map_sub]
  exact app_mem f (e.toSquare_mem_iff.2 ht)

/-- A morphism out of the tensor square has the value `y` if it does so to every order. -/
theorem app_toSquare_eq_iff {f : X ⊗ X ⟶ Y} {g : A ⊗[k] A →ₗ[k] Y}
    (h : ∀ x y, app f (pure (e.toObject x) (e.toObject y)) = g (x ⊗ₜ y)) {z : A₂} {y : Y} :
    app f (e.toSquare z) = y ↔ ∀ m t, z - tensorLift l r t ∈ F₂ m → g t - y ∈ Y.filtration m := by
  refine ⟨fun hy m t ht => ?_, fun hy => eq_of_forall_sub_mem fun m => ?_⟩
  · rw [← hy, ← neg_sub]
    exact neg_mem (e.app_toSquare_sub_mem h ht)
  · obtain ⟨t, ht⟩ := e.isCompletion.exists_sub_mem m z
    rw [← sub_add_sub_cancel _ (g t)]
    exact add_mem (e.app_toSquare_sub_mem h ht) (hy m t ht)

/-! ### The laws -/

/-- The left law of the counit on an element of the tensor square. -/
theorem counit_left_iff {f : X ⟶ 𝟙_ (CompleteFilteredModule k)} {ε : A →ₗ[k] k}
    (hf : ∀ x, app f (e.toObject x) = unitIso k (ε x)) {z : A₂} {x : A} :
    app (f ▷ X ≫ (λ_ X).hom) (e.toSquare z) = e.toObject x ↔
      ∀ m t, z - tensorLift l r t ∈ F₂ m → TensorProduct.lid k A (ε.rTensor A t) - x ∈ F m := by
  rw [e.app_toSquare_eq_iff (g := e.toObject.toLinearMap ∘ₗ (TensorProduct.lid k A).toLinearMap ∘ₗ
    ε.rTensor A) fun x y => by simp [hf]]
  simp only [← e.toObject_mem_iff, map_sub]
  rfl

/-- The right law of the counit on an element of the tensor square. -/
theorem counit_right_iff {f : X ⟶ 𝟙_ (CompleteFilteredModule k)} {ε : A →ₗ[k] k}
    (hf : ∀ x, app f (e.toObject x) = unitIso k (ε x)) {z : A₂} {x : A} :
    app (X ◁ f ≫ (ρ_ X).hom) (e.toSquare z) = e.toObject x ↔
      ∀ m t, z - tensorLift l r t ∈ F₂ m → TensorProduct.rid k A (ε.lTensor A t) - x ∈ F m := by
  rw [e.app_toSquare_eq_iff (g := e.toObject.toLinearMap ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ
    ε.lTensor A) fun x y => by simp [hf]]
  simp only [← e.toObject_mem_iff, map_sub]
  rfl

/-- The left law of the antipode on an element of the tensor square. -/
theorem antipode_left_iff {f : X ⟶ X} {S : A →ₗ[k] A} {μ : X ⊗ X ⟶ X}
    (hf : ∀ x, app f (e.toObject x) = e.toObject (S x))
    (hμ : ∀ x y, app μ (pure (e.toObject x) (e.toObject y)) = e.toObject (x * y)) {z : A₂} {x : A} :
    app (f ▷ X ≫ μ) (e.toSquare z) = e.toObject x ↔
      ∀ m t, z - tensorLift l r t ∈ F₂ m → LinearMap.mul' k A (S.rTensor A t) - x ∈ F m := by
  rw [e.app_toSquare_eq_iff (g := e.toObject.toLinearMap ∘ₗ LinearMap.mul' k A ∘ₗ
    S.rTensor A) fun x y => by simp [hf, hμ]]
  simp only [← e.toObject_mem_iff, map_sub]
  rfl

/-- The right law of the antipode on an element of the tensor square. -/
theorem antipode_right_iff {f : X ⟶ X} {S : A →ₗ[k] A} {μ : X ⊗ X ⟶ X}
    (hf : ∀ x, app f (e.toObject x) = e.toObject (S x))
    (hμ : ∀ x y, app μ (pure (e.toObject x) (e.toObject y)) = e.toObject (x * y)) {z : A₂} {x : A} :
    app (X ◁ f ≫ μ) (e.toSquare z) = e.toObject x ↔
      ∀ m t, z - tensorLift l r t ∈ F₂ m → LinearMap.mul' k A (S.lTensor A t) - x ∈ F m := by
  rw [e.app_toSquare_eq_iff (g := e.toObject.toLinearMap ∘ₗ LinearMap.mul' k A ∘ₗ
    S.lTensor A) fun x y => by simp [hf, hμ]]
  simp only [← e.toObject_mem_iff, map_sub]
  rfl

/-- The map `a ⊗ b ↦ a ⊗ b` to the threefold tensor product, for `b` in the tensor square. -/
def toTripleRight : A ⊗[k] A₂ →ₗ[k] (X ⊗ (X ⊗ X) : CompleteFilteredModule k) :=
  ofTensor X (X ⊗ X) ∘ₗ (TensorProduct.congr e.toObject e.toSquare).toLinearMap

/-- The map `b ⊗ a ↦ b ⊗ a` to the threefold tensor product, for `b` in the tensor square. -/
def toTripleLeft : A₂ ⊗[k] A →ₗ[k] ((X ⊗ X) ⊗ X : CompleteFilteredModule k) :=
  ofTensor (X ⊗ X) X ∘ₗ (TensorProduct.congr e.toSquare e.toObject).toLinearMap

theorem toTripleRight_mem_iff {m : ℕ} {t : A ⊗[k] A₂} :
    e.toTripleRight t ∈ (X ⊗ (X ⊗ X) : CompleteFilteredModule k).filtration m ↔
      t ∈ tensorFiltration F F₂ m :=
  isCompletion_ofTensor.mem_iff.trans
    (congr_mem_tensorFiltration_iff e.toObject_mem_iff' e.toSquare_mem_iff' m t)

theorem toTripleLeft_mem_iff {m : ℕ} {t : A₂ ⊗[k] A} :
    e.toTripleLeft t ∈ ((X ⊗ X) ⊗ X : CompleteFilteredModule k).filtration m ↔
      t ∈ tensorFiltration F₂ F m :=
  isCompletion_ofTensor.mem_iff.trans
    (congr_mem_tensorFiltration_iff e.toSquare_mem_iff' e.toObject_mem_iff' m t)

theorem toTripleRight_lTensor (s : A ⊗[k] (A ⊗[k] A)) :
    e.toTripleRight ((tensorLift l r).lTensor A s) = app (α_ X X X).hom
      (e.toTripleLeft ((tensorLift l r).rTensor A ((TensorProduct.assoc k A A A).symm s))) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' h h' => simp only [map_add, h, h']
  | tmul x s =>
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
    | tmul y z =>
      change pure (e.toObject x) (e.toSquare (l y * r z)) = app (α_ _ _ _).hom
        (pure (e.toSquare (l x * r y)) (e.toObject z))
      simp

include e in
/-- Elements of the tensor product with the completed square are near to threefold tensors. -/
theorem exists_lTensor_sub_mem (m : ℕ) (t : A ⊗[k] A₂) : ∃ s : A ⊗[k] (A ⊗[k] A),
    t - (tensorLift l r).lTensor A s ∈ tensorFiltration F F₂ m := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero, sub_zero]; exact zero_mem _⟩
  | add t t' h h' =>
    obtain ⟨s, hs⟩ := h
    obtain ⟨s', hs'⟩ := h'
    exact ⟨s + s', by rw [map_add, add_sub_add_comm]; exact add_mem hs hs'⟩
  | tmul x t =>
    obtain ⟨s, hs⟩ := e.isCompletion.exists_sub_mem m t
    exact ⟨x ⊗ₜ s, by
      rw [LinearMap.lTensor_tmul, ← TensorProduct.tmul_sub]
      exact tmul_mem_tensorFiltration (zero_add m)
        (e.toObject_mem_iff.1 (mem_filtration_zero _)) hs⟩

/-- **The coassociative law** on an element of the tensor square. -/
theorem coassoc_iff {f : X ⟶ X ⊗ X} {D : A →ₗ[k] A₂}
    (hf : ∀ x, app f (e.toObject x) = e.toSquare (D x)) {z : A₂} :
    app (X ◁ f) (e.toSquare z) = app (f ▷ X ≫ (α_ X X X).hom) (e.toSquare z) ↔
      ∀ m t s, z - tensorLift l r t ∈ F₂ m →
        D.lTensor A t - (tensorLift l r).lTensor A s ∈ tensorFiltration F F₂ m →
        D.rTensor A t - (tensorLift l r).rTensor A ((TensorProduct.assoc k A A A).symm s) ∈
          tensorFiltration F₂ F m := by
  have key {m : ℕ} {t : A ⊗[k] A} {s : A ⊗[k] (A ⊗[k] A)} (ht : z - tensorLift l r t ∈ F₂ m)
      (hs : D.lTensor A t - (tensorLift l r).lTensor A s ∈ tensorFiltration F F₂ m) :
      app (X ◁ f) (e.toSquare z) - app (f ▷ X ≫ (α_ X X X).hom) (e.toSquare z) ∈
        (X ⊗ (X ⊗ X) : CompleteFilteredModule k).filtration m ↔
      D.rTensor A t - (tensorLift l r).rTensor A ((TensorProduct.assoc k A A A).symm s) ∈
        tensorFiltration F₂ F m := by
    have h1 := e.app_toSquare_sub_mem (f := X ◁ f) (g := e.toTripleRight ∘ₗ D.lTensor A)
      (fun x y => by rw [app_whiskerLeft, hf]; rfl) ht
    have h2 := app_mem (α_ X X X).hom <| e.app_toSquare_sub_mem (f := f ▷ X)
      (g := e.toTripleLeft ∘ₗ D.rTensor A) (fun x y => by rw [app_whiskerRight, hf]; rfl) ht
    have h3 := e.toTripleRight_mem_iff.2 hs
    rw [map_sub, toTripleRight_lTensor] at h3
    rw [map_sub] at h2
    rw [← e.toTripleLeft_mem_iff, ← app_hom_mem_iff (α_ X X X), map_sub, map_sub, app_comp,
      ← Submodule.sub_mem_iff_right _ (sub_mem (add_mem h1 h3) h2)]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, sub_add_sub_cancel, sub_sub_sub_comm,
      sub_sub_cancel_left, sub_sub_cancel_left, neg_sub_neg]
  refine ⟨fun h m t s ht hs => (key ht hs).1 ?_, fun h => eq_of_forall_sub_mem fun m => ?_⟩
  · rw [h, sub_self]
    exact zero_mem _
  · obtain ⟨t, ht⟩ := e.isCompletion.exists_sub_mem m z
    obtain ⟨s, hs⟩ := e.exists_lTensor_sub_mem m (D.lTensor A t)
    exact (key ht hs).2 (h m t s ht hs)

end SquareModel

end StatementNotions
