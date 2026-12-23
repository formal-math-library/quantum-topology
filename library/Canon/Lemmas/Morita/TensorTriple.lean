/-
Maps out of iterated relative tensor products of three bimodules.
-/
import Canon.Lemmas.Morita.TensorHom

/-!
# Maps out of iterated relative tensor products of three bimodules

For bimodules `X`, `Y`, `Z` over consecutive algebras, a `k`-trilinear map that is balanced in
both places gives a `k`-linear map out of `X ⊗ (Y ⊗ Z)` and out of `(X ⊗ Y) ⊗ Z`; a `k`-linear
map out of either is a map of bimodules as soon as it commutes with the two actions on the
pure tensors.
-/

universe u

open MulOpposite

namespace Morita

namespace Bimodule

variable {k : Type u} [CommRing k] {A B C D : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring C] [Algebra k C] [Ring D] [Algebra k D] {X Y Z P : Type*} [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z] [AddCommGroup P] [Module k P]
  {s : Bimodule k A B X} {t : Bimodule k B C Y} {u : Bimodule k C D Z}

/-- The `k`-linear map `X ⊗_B (Y ⊗_C Z) → P`, `x ⊗ (y ⊗ z) ↦ f x y z`, given by a `k`-trilinear
map `f` that is balanced over `B` and over `C`. -/
def Tensor.lift₃ (f : X →ₗ[k] Y →ₗ[k] Z →ₗ[k] P)
    (h₁ : ∀ b x y z, f (s.rsmul (op b) x) y z = f x (t.lsmul b y) z)
    (h₂ : ∀ c x y z, f x (t.rsmul (op c) y) z = f x y (u.lsmul c z)) :
    Tensor s (t.tensor u) →ₗ[k] P :=
  Tensor.lift
    (Tensor.lift (s := t) (t := u) (LinearMap.lflip.toLinearMap ∘ₗ f.flip) fun c y z =>
      LinearMap.ext fun x => h₂ c x y z).flip
    fun b x w => by
      induction w using Tensor.induction_on with
      | zero => simp only [map_zero]
      | tmul y z => exact h₁ b x y z
      | add w w' hw hw' => simp only [map_add, hw, hw']

@[simp]
theorem Tensor.lift₃_tmul (f : X →ₗ[k] Y →ₗ[k] Z →ₗ[k] P)
    (h₁ : ∀ b x y z, f (s.rsmul (op b) x) y z = f x (t.lsmul b y) z)
    (h₂ : ∀ c x y z, f x (t.rsmul (op c) y) z = f x y (u.lsmul c z)) (x : X) (y : Y) (z : Z) :
    Tensor.lift₃ f h₁ h₂ (tmul s (t.tensor u) x (tmul t u y z)) = f x y z :=
  rfl

/-- The `k`-linear map `(X ⊗_B Y) ⊗_C Z → P`, `(x ⊗ y) ⊗ z ↦ f x y z`, given by a `k`-trilinear
map `f` that is balanced over `B` and over `C`. -/
def Tensor.lift₃' (f : X →ₗ[k] Y →ₗ[k] Z →ₗ[k] P)
    (h₁ : ∀ b x y z, f (s.rsmul (op b) x) y z = f x (t.lsmul b y) z)
    (h₂ : ∀ c x y z, f x (t.rsmul (op c) y) z = f x y (u.lsmul c z)) :
    Tensor (s.tensor t) u →ₗ[k] P :=
  Tensor.lift
    (Tensor.lift (s := s) (t := t) f fun b x y => LinearMap.ext fun z => h₁ b x y z)
    fun c w z => by
      induction w using Tensor.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | tmul x y => exact h₂ c x y z
      | add w w' hw hw' => simp only [map_add, LinearMap.add_apply, hw, hw']

@[simp]
theorem Tensor.lift₃'_tmul (f : X →ₗ[k] Y →ₗ[k] Z →ₗ[k] P)
    (h₁ : ∀ b x y z, f (s.rsmul (op b) x) y z = f x (t.lsmul b y) z)
    (h₂ : ∀ c x y z, f x (t.rsmul (op c) y) z = f x y (u.lsmul c z)) (x : X) (y : Y) (z : Z) :
    Tensor.lift₃' f h₁ h₂ (tmul (s.tensor t) u (tmul s t x y) z) = f x y z :=
  rfl

/-- Two `k`-linear maps out of `X ⊗_B (Y ⊗_C Z)` that agree on the pure tensors are equal. -/
theorem Tensor.ext₃ {f g : Tensor s (t.tensor u) →ₗ[k] P}
    (h : ∀ x y z, f (tmul s (t.tensor u) x (tmul t u y z)) =
      g (tmul s (t.tensor u) x (tmul t u y z))) : f = g := by
  ext x y z
  exact h x y z

/-- Two `k`-linear maps out of `(X ⊗_B Y) ⊗_C Z` that agree on the pure tensors are equal. -/
theorem Tensor.ext₃' {f g : Tensor (s.tensor t) u →ₗ[k] P}
    (h : ∀ x y z, f (tmul (s.tensor t) u (tmul s t x y) z) =
      g (tmul (s.tensor t) u (tmul s t x y) z)) : f = g := by
  ext x y z
  exact h x y z

/-- A `k`-linear map out of `X ⊗_B (Y ⊗_C Z)` that commutes with the two actions on the pure
tensors is a map of bimodules. -/
theorem Tensor.isHom_of_tmul₃ {v : Bimodule k A D P} {f : Tensor s (t.tensor u) →ₗ[k] P}
    (hl : ∀ a x y z, f (tmul s (t.tensor u) (s.lsmul a x) (tmul t u y z)) =
      v.lsmul a (f (tmul s (t.tensor u) x (tmul t u y z))))
    (hr : ∀ d x y z, f (tmul s (t.tensor u) x (tmul t u y (u.rsmul d z))) =
      v.rsmul d (f (tmul s (t.tensor u) x (tmul t u y z)))) :
    IsHom (s.tensor (t.tensor u)) v f :=
  Tensor.isHom_of_tmul
    (fun a x w => by
      induction w using Tensor.induction_on with
      | zero => simp only [map_zero]
      | tmul y z => exact hl a x y z
      | add w w' hw hw' => simp only [map_add, hw, hw'])
    fun d x w => by
      induction w using Tensor.induction_on with
      | zero => simp only [map_zero]
      | tmul y z => exact hr d x y z
      | add w w' hw hw' => simp only [map_add, hw, hw']

/-- A `k`-linear map out of `(X ⊗_B Y) ⊗_C Z` that commutes with the two actions on the pure
tensors is a map of bimodules. -/
theorem Tensor.isHom_of_tmul₃' {v : Bimodule k A D P} {f : Tensor (s.tensor t) u →ₗ[k] P}
    (hl : ∀ a x y z, f (tmul (s.tensor t) u (tmul s t (s.lsmul a x) y) z) =
      v.lsmul a (f (tmul (s.tensor t) u (tmul s t x y) z)))
    (hr : ∀ d x y z, f (tmul (s.tensor t) u (tmul s t x y) (u.rsmul d z)) =
      v.rsmul d (f (tmul (s.tensor t) u (tmul s t x y) z))) :
    IsHom ((s.tensor t).tensor u) v f :=
  Tensor.isHom_of_tmul
    (fun a w z => by
      induction w using Tensor.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | tmul x y => exact hl a x y z
      | add w w' hw hw' => simp only [map_add, LinearMap.add_apply, hw, hw'])
    fun d w z => by
      induction w using Tensor.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | tmul x y => exact hr d x y z
      | add w w' hw hw' => simp only [map_add, LinearMap.add_apply, hw, hw']

end Bimodule

end Morita
