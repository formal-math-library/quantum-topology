import Canon.Lemmas.Subfactor.Haagerup.FusionSquare

/-!
# The bimodule `A ⊗_N A`

For a subalgebra `N` of an algebra `A` over a commutative ring, the `A`-`A`-bimodule `A ⊗_N A` and
the morphisms of bimodules out of it and out of its tensor square over `A`.

## Main definitions

* `Published3.inducedBimodule N`: the bimodule `A ⊗_N A`, with `Published3.inducedBimodule.tmul`.
* `Published3.inducedBimodule.desc`, `Published3.inducedBimodule.desc₂`: the morphisms of bimodules
  out of `A ⊗_N A` and out of its square that are given on classes of pure tensors.
* `Published3.inducedBimodule.hom_ext`, `Published3.inducedBimodule.hom_ext₂`: such morphisms are
  determined by their values on classes of pure tensors.
-/

open CategoryTheory MonoidalCategory TensorProduct MulOpposite ModuleCat.Algebra

open _root_.Subfactor

universe w u

namespace Published3

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

section Category

theorem BimodCatB.comp_apply {X Y Z : BimodCatB k A} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).hom x = g.hom (f.hom x) := rfl

/-- A morphism of bimodules as an additive map. -/
def BimodCatB.toAddMonoidHom {X Y : BimodCatB k A} (f : X ⟶ Y) : X.toModuleCat →+ Y.toModuleCat :=
  (show X.toModuleCat ⟶ Y.toModuleCat from f).hom.toAddMonoidHom

theorem BimodCatB.hom_sum {X Y : BimodCatB k A} (f : X ⟶ Y) {κ : Type*} (s : Finset κ)
    (x : κ → X.toModuleCat) :
    f.hom (∑ i ∈ s, x i : X.toModuleCat) = (∑ i ∈ s, f.hom (x i) : Y.toModuleCat) :=
  map_sum (BimodCatB.toAddMonoidHom f) x s

theorem BimodCatB.whiskerRight_tmul {X X' : BimodCatB k A} (f : X ⟶ X') (Z : BimodCatB k A) (x : X)
    (z : Z) : (f ▷ Z).hom (bimodTensor.tmul x z) = bimodTensor.tmul (f.hom x) z :=
  BimodCatB.tensorHom_tmul f (𝟙 Z) x z

theorem BimodCatB.whiskerLeft_tmul (X : BimodCatB k A) {Z Z' : BimodCatB k A} (f : Z ⟶ Z') (x : X)
    (z : Z) : (X ◁ f).hom (bimodTensor.tmul x z) = bimodTensor.tmul x (f.hom z) :=
  BimodCatB.tensorHom_tmul (𝟙 X) f x z

theorem BimodCatB.associator_inv_tmul (X Y Z : BimodCatB k A) (x : X) (y : Y) (z : Z) :
    (α_ X Y Z).inv.hom (bimodTensor.tmul x (bimodTensor.tmul y z)) =
      bimodTensor.tmul (bimodTensor.tmul x y) z := by
  rw [← BimodCatB.associator_hom_tmul]
  exact congrArg (fun f => f.hom (bimodTensor.tmul (bimodTensor.tmul x y) z))
    (α_ X Y Z).hom_inv_id

/-- The morphism `a ↦ a c` of bimodules out of the unit bimodule `A`, for a central element `c` of
a bimodule. -/
noncomputable def BimodCatB.ofCentral {X : BimodCatB k A} (c : X.toModuleCat)
    (hc : ∀ a : A, (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • c = ((1 : A) ⊗ₜ[k] op a) • c) :
    𝟙_ (BimodCatB k A) ⟶ X :=
  bimodTensor.homOfPure (A := A) (B := A) (X := regularBimod k A) (Z := X.toModuleCat)
    (AddMonoidHom.mk' (fun a => ((regularBimod.equiv k A).symm a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • c)
      fun a b => by rw [map_add, TensorProduct.add_tmul, add_smul])
    fun a b x => by
      have h := congrArg (((a * (regularBimod.equiv k A).symm x) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • ·) (hc b.unop)
      simp only [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, op_unop] at h
      simp only [AddMonoidHom.mk'_apply]
      rw [regularBimod.equiv_symm_smul, h, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one]

theorem BimodCatB.ofCentral_apply {X : BimodCatB k A} (c : X.toModuleCat)
    (hc : ∀ a : A, (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • c = ((1 : A) ⊗ₜ[k] op a) • c) (a : A) :
    (BimodCatB.ofCentral c hc).hom (regularBimod.equiv k A a) = (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • c := rfl

end Category

noncomputable section

/-- The `A`-`A`-bimodule `A ⊗_N A` of a subalgebra `N` of `A`. -/
abbrev inducedBimodule (N : Subalgebra k A) : BimodCatB k A :=
  bimodTensor (A := A) (B := N) (C := A) (algBimod (AlgHom.id k A) N.val)
    (algBimod N.val (AlgHom.id k A))

namespace inducedBimodule

variable {N : Subalgebra k A}

variable (N) in
/-- The class of `x ⊗ y` in `A ⊗_N A`. -/
def tmul (x y : A) : inducedBimodule N :=
  bimodTensor.tmul (X := algBimod (AlgHom.id k A) N.val) (Y := algBimod N.val (AlgHom.id k A))
    (algBimod.equiv _ _ x) (algBimod.equiv _ _ y)

theorem add_tmul (x x' y : A) : tmul N (x + x') y = tmul N x y + tmul N x' y := by
  unfold tmul; rw [map_add, bimodTensor.add_tmul]

theorem tmul_add (x y y' : A) : tmul N x (y + y') = tmul N x y + tmul N x y' := by
  unfold tmul; rw [map_add, bimodTensor.tmul_add]

theorem sum_tmul {κ : Type*} (s : Finset κ) (x : κ → A) (y : A) :
    tmul N (∑ i ∈ s, x i) y = ∑ i ∈ s, tmul N (x i) y :=
  map_sum (AddMonoidHom.mk' (fun x => tmul N x y) fun x x' => add_tmul x x' y) x s

theorem tmul_sum {κ : Type*} (s : Finset κ) (x : A) (y : κ → A) :
    tmul N x (∑ i ∈ s, y i) = ∑ i ∈ s, tmul N x (y i) :=
  map_sum (AddMonoidHom.mk' (tmul N x) (tmul_add x)) y s

variable (N) in
/-- The class of `x ⊗ y` as a biadditive map. -/
def tmulHom : A →+ A →+ (inducedBimodule N).toModuleCat :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (tmul N x) (tmul_add x)) fun x x' =>
    AddMonoidHom.ext fun y => add_tmul x x' y

theorem mul_tmul (x : A) (n : N) (y : A) : tmul N (x * n) y = tmul N x (n * y) := by
  have h := bimodTensor.tmul_balanced (X := algBimod (AlgHom.id k A) N.val)
    (Y := algBimod N.val (AlgHom.id k A)) (algBimod.equiv _ _ x) n (algBimod.equiv _ _ y)
  rw [algBimod.smul_equiv, algBimod.smul_equiv] at h
  simpa [tmul] using h

theorem smul_tmul (a b x y : A) : (a ⊗ₜ[k] op b) • tmul N x y = tmul N (a * x) (y * b) := by
  have h := bimodTensor.smul_tmul (X := algBimod (AlgHom.id k A) N.val)
    (Y := algBimod N.val (AlgHom.id k A)) a (op b) (algBimod.equiv _ _ x) (algBimod.equiv _ _ y)
  rw [algBimod.smul_equiv, algBimod.smul_equiv] at h
  simpa [tmul] using h

theorem induction {p : inducedBimodule N → Prop} (h : ∀ x y, p (tmul N x y))
    (hadd : ∀ s t, p s → p t → p (s + t)) (t : inducedBimodule N) : p t :=
  bimodTensor.induction (fun x y => h ((algBimod.equiv _ _).symm x) ((algBimod.equiv _ _).symm y))
    hadd t

/-- Two bimodule maps out of `A ⊗_N A` agree when they agree on classes of pure tensors. -/
theorem hom_ext {Z : BimodCatB k A} {f g : inducedBimodule N ⟶ Z}
    (h : ∀ x y, f.hom (tmul N x y) = g.hom (tmul N x y)) : f = g :=
  bimodTensor.hom_ext (fun x y => h ((algBimod.equiv _ _).symm x) ((algBimod.equiv _ _).symm y))

/-- Two additive maps out of `A ⊗_N A` agree when they agree on classes of pure tensors. -/
theorem addHom_ext {P : Type*} [AddCommGroup P] {f g : inducedBimodule N →+ P}
    (h : ∀ x y, f (tmul N x y) = g (tmul N x y)) : f = g := by
  ext t
  induction t using inducedBimodule.induction with
  | h x y => exact h x y
  | hadd s t hs ht => rw [map_add, map_add, hs, ht]

/-- The additive map out of `A ⊗_N A` with the values `f x y` on classes of pure tensors. -/
def descAdd {P : Type u} [AddCommGroup P] (f : A → A → P)
    (hl : ∀ x x' y, f (x + x') y = f x y + f x' y) (hr : ∀ x y y', f x (y + y') = f x y + f x y')
    (hN : ∀ (x : A) (n : N) (y : A), f (x * n) y = f x (n * y)) : inducedBimodule N →+ P :=
  bimodTensor.liftAddHom
    (X := algBimod (AlgHom.id k A) N.val) (Y := algBimod N.val (AlgHom.id k A))
    (AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => f ((algBimod.equiv _ _).symm x) ((algBimod.equiv _ _).symm y))
      (fun y y' => by rw [map_add, hr]))
      (fun x x' => AddMonoidHom.ext fun y => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, hl]))
    (bimodTensor.base_smul_balanced _ fun x n y => by
      simp only [AddMonoidHom.mk'_apply, algBimod.equiv_symm_smul]
      simpa using hN ((algBimod.equiv _ _).symm x) n ((algBimod.equiv _ _).symm y))
    (fun x n y => by
      simp only [AddMonoidHom.mk'_apply, algBimod.equiv_symm_smul]
      simpa using hN ((algBimod.equiv _ _).symm x) n ((algBimod.equiv _ _).symm y))

theorem descAdd_tmul {P : Type u} [AddCommGroup P] (f : A → A → P)
    (hl : ∀ x x' y, f (x + x') y = f x y + f x' y) (hr : ∀ x y y', f x (y + y') = f x y + f x y')
    (hN : ∀ (x : A) (n : N) (y : A), f (x * n) y = f x (n * y)) (x y : A) :
    descAdd f hl hr hN (tmul N x y) = f x y :=
  bimodTensor.liftAddHom_tmul _ _ _ _ _

/-- The morphism of bimodules out of `A ⊗_N A` with the values `f x y` on classes of pure
tensors. -/
def desc {Z : BimodCatB k A} (f : A → A → Z.toModuleCat)
    (hl : ∀ x x' y, f (x + x') y = f x y + f x' y) (hr : ∀ x y y', f x (y + y') = f x y + f x y')
    (hN : ∀ (x : A) (n : N) (y : A), f (x * n) y = f x (n * y))
    (hA : ∀ a b x y, f (a * x) (y * b) = (a ⊗ₜ[k] op b) • f x y) : inducedBimodule N ⟶ Z :=
  bimodTensor.homOfPure (A := A) (B := A) (X := inducedBimodule N) (Z := Z.toModuleCat)
    (descAdd f hl hr hN) (fun a b t => by
      induction t using inducedBimodule.induction with
      | h x y =>
        have h := smul_tmul (k := k) (N := N) a b.unop x y
        rw [op_unop] at h
        rw [h, descAdd_tmul, descAdd_tmul, hA, op_unop]
      | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add])

theorem desc_tmul {Z : BimodCatB k A} (f : A → A → Z.toModuleCat)
    (hl : ∀ x x' y, f (x + x') y = f x y + f x' y) (hr : ∀ x y y', f x (y + y') = f x y + f x y')
    (hN : ∀ (x : A) (n : N) (y : A), f (x * n) y = f x (n * y))
    (hA : ∀ a b x y, f (a * x) (y * b) = (a ⊗ₜ[k] op b) • f x y) (x y : A) :
    (desc f hl hr hN hA).hom (tmul N x y) = f x y :=
  descAdd_tmul f hl hr hN x y

/-- The class of `s ⊗ t` in the square of `A ⊗_N A` over `A`. -/
abbrev tmul₂ (s t : inducedBimodule N) : (inducedBimodule N ⊗ inducedBimodule N : BimodCatB k A) :=
  bimodTensor.tmul (X := inducedBimodule N) (Y := inducedBimodule N) s t

theorem add_tmul₂ (s s' t : inducedBimodule N) : tmul₂ (s + s') t = tmul₂ s t + tmul₂ s' t :=
  bimodTensor.add_tmul _ _ _

theorem tmul₂_add (s t t' : inducedBimodule N) : tmul₂ s (t + t') = tmul₂ s t + tmul₂ s t' :=
  bimodTensor.tmul_add _ _ _

theorem hom_sum_tmul₂ {Z : BimodCatB k A} (f : inducedBimodule N ⊗ inducedBimodule N ⟶ Z)
    {κ : Type*} (s : Finset κ) (r : κ → inducedBimodule N) (t : inducedBimodule N) :
    f.hom (tmul₂ (∑ i ∈ s, r i) t) = (∑ i ∈ s, f.hom (tmul₂ (r i) t) : Z.toModuleCat) :=
  map_sum ((BimodCatB.toAddMonoidHom f).comp
    (AddMonoidHom.mk' (fun r => tmul₂ r t) fun r r' => add_tmul₂ r r' t)) r s

theorem hom_tmul₂_sum {Z : BimodCatB k A} (f : inducedBimodule N ⊗ inducedBimodule N ⟶ Z)
    {κ : Type*} (s : Finset κ) (r : inducedBimodule N) (t : κ → inducedBimodule N) :
    f.hom (tmul₂ r (∑ i ∈ s, t i)) = (∑ i ∈ s, f.hom (tmul₂ r (t i)) : Z.toModuleCat) :=
  map_sum ((BimodCatB.toAddMonoidHom f).comp
    (AddMonoidHom.mk' (fun t => tmul₂ r t) fun t t' => tmul₂_add r t t')) t s

theorem tmul₂_mul (x y a x' y' : A) :
    tmul₂ (tmul N x (y * a)) (tmul N x' y') = tmul₂ (tmul N x y) (tmul N (a * x') y') := by
  have h := bimodTensor.tmul_balanced (X := inducedBimodule N) (Y := inducedBimodule N)
    (tmul N x y) a (tmul N x' y')
  rw [smul_tmul, ← op_one, smul_tmul, one_mul, mul_one] at h
  exact h

theorem tmul₂_one (x a y : A) :
    tmul₂ (tmul N x a) (tmul N 1 y) = tmul₂ (tmul N x 1) (tmul N a y) := by
  simpa only [one_mul, mul_one] using tmul₂_mul (N := N) x 1 a 1 y

theorem smul_tmul₂ (a b x y x' y' : A) :
    (a ⊗ₜ[k] op b) • tmul₂ (tmul N x y) (tmul N x' y') =
      tmul₂ (tmul N (a * x) y) (tmul N x' (y' * b)) := by
  have h := bimodTensor.smul_tmul (X := inducedBimodule N) (Y := inducedBimodule N) a (op b)
    (tmul N x y) (tmul N x' y')
  rw [smul_tmul, ← op_one, smul_tmul, one_mul, mul_one] at h
  exact h

/-- Two bimodule maps out of the square of `A ⊗_N A` agree when they agree on classes of pure
tensors. -/
theorem hom_ext₂ {Z : BimodCatB k A} {f g : inducedBimodule N ⊗ inducedBimodule N ⟶ Z}
    (h : ∀ x y x' y', f.hom (tmul₂ (tmul N x y) (tmul N x' y')) =
      g.hom (tmul₂ (tmul N x y) (tmul N x' y'))) : f = g := by
  have hadd (l : inducedBimodule N ⊗ inducedBimodule N ⟶ Z.toModuleCat) (a b) :
      l.hom (a + b) = l.hom a + l.hom b := map_add l.hom a b
  refine bimodTensor.hom_ext (A := A) (B := A) (C := A) (X := inducedBimodule N)
    (Y := inducedBimodule N) fun s t => ?_
  induction s using inducedBimodule.induction with
  | hadd s s' hs hs' =>
    rw [bimodTensor.add_tmul]
    exact (hadd f _ _).trans ((congrArg₂ _ hs hs').trans (hadd g _ _).symm)
  | h x y =>
    induction t using inducedBimodule.induction with
    | hadd t t' ht ht' =>
      rw [bimodTensor.tmul_add]
      exact (hadd f _ _).trans ((congrArg₂ _ ht ht').trans (hadd g _ _).symm)
    | h x' y' => exact h x y x' y'

/-- Two bimodule maps out of the cube of `A ⊗_N A` agree when they agree on classes of pure
tensors. -/
theorem hom_ext₃ {Z : BimodCatB k A}
    {f g : (inducedBimodule N ⊗ inducedBimodule N) ⊗ inducedBimodule N ⟶ Z}
    (h : ∀ x y x' y' x'' y'',
      f.hom (bimodTensor.tmul (tmul₂ (tmul N x y) (tmul N x' y')) (tmul N x'' y'')) =
        g.hom (bimodTensor.tmul (tmul₂ (tmul N x y) (tmul N x' y')) (tmul N x'' y''))) : f = g := by
  have hadd (l : (inducedBimodule N ⊗ inducedBimodule N) ⊗ inducedBimodule N ⟶ Z.toModuleCat)
      (a b) : l.hom (a + b) = l.hom a + l.hom b := map_add l.hom a b
  refine bimodTensor.hom_ext₃ (A := A) (B := A) (C := A) (D := A) (inducedBimodule N)
    (inducedBimodule N) (inducedBimodule N) fun s t r => ?_
  induction s using inducedBimodule.induction with
  | hadd s s' hs hs' =>
    rw [bimodTensor.add_tmul, bimodTensor.add_tmul]
    exact (hadd f _ _).trans ((congrArg₂ _ hs hs').trans (hadd g _ _).symm)
  | h x y =>
    induction t using inducedBimodule.induction with
    | hadd t t' ht ht' =>
      rw [bimodTensor.tmul_add, bimodTensor.add_tmul]
      exact (hadd f _ _).trans ((congrArg₂ _ ht ht').trans (hadd g _ _).symm)
    | h x' y' =>
      induction r using inducedBimodule.induction with
      | hadd r r' hr hr' =>
        rw [bimodTensor.tmul_add]
        exact (hadd f _ _).trans ((congrArg₂ _ hr hr').trans (hadd g _ _).symm)
      | h x'' y'' => exact h x y x' y' x'' y''

section Four

variable {P : Type u} [AddCommGroup P] (f : A → A → A → A → P)
  (h₁ : ∀ x₁ x₂ y x' y', f (x₁ + x₂) y x' y' = f x₁ y x' y' + f x₂ y x' y')
  (h₂ : ∀ x y₁ y₂ x' y', f x (y₁ + y₂) x' y' = f x y₁ x' y' + f x y₂ x' y')
  (h₃ : ∀ x y x₁ x₂ y', f x y (x₁ + x₂) y' = f x y x₁ y' + f x y x₂ y')
  (h₄ : ∀ x y x' y₁ y₂, f x y x' (y₁ + y₂) = f x y x' y₁ + f x y x' y₂)
  (hN : ∀ (x : A) (n : N) (y x' y' : A), f (x * n) y x' y' = f x (n * y) x' y')
  (hN' : ∀ (x y x' : A) (n : N) (y' : A), f x y (x' * n) y' = f x y x' (n * y'))

/-- The biadditive map on `A ⊗_N A` with the values `f x y x' y'` on classes of pure tensors. -/
def descAdd₂ : inducedBimodule N →+ inducedBimodule N →+ P :=
  descAdd (fun x y => descAdd (f x y) (h₃ x y) (h₄ x y) (hN' x y))
    (fun x₁ x₂ y => addHom_ext fun x' y' => by
      simp only [descAdd_tmul, AddMonoidHom.add_apply, h₁])
    (fun x y₁ y₂ => addHom_ext fun x' y' => by
      simp only [descAdd_tmul, AddMonoidHom.add_apply, h₂])
    (fun x n y => addHom_ext fun x' y' => by simp only [descAdd_tmul, hN])

theorem descAdd₂_tmul (x y x' y' : A) :
    descAdd₂ f h₁ h₂ h₃ h₄ hN hN' (tmul N x y) (tmul N x' y') = f x y x' y' := by
  rw [descAdd₂, descAdd_tmul, descAdd_tmul]

end Four

/-- The morphism of bimodules out of the square of `A ⊗_N A` over `A` with the values
`f x y x' y'` on classes of pure tensors. -/
def desc₂ {Z : BimodCatB k A} (f : A → A → A → A → Z.toModuleCat)
    (h₁ : ∀ x₁ x₂ y x' y', f (x₁ + x₂) y x' y' = f x₁ y x' y' + f x₂ y x' y')
    (h₂ : ∀ x y₁ y₂ x' y', f x (y₁ + y₂) x' y' = f x y₁ x' y' + f x y₂ x' y')
    (h₃ : ∀ x y x₁ x₂ y', f x y (x₁ + x₂) y' = f x y x₁ y' + f x y x₂ y')
    (h₄ : ∀ x y x' y₁ y₂, f x y x' (y₁ + y₂) = f x y x' y₁ + f x y x' y₂)
    (hN : ∀ (x : A) (n : N) (y x' y' : A), f (x * n) y x' y' = f x (n * y) x' y')
    (hA : ∀ x y a x' y' : A, f x (y * a) x' y' = f x y (a * x') y')
    (hN' : ∀ (x y x' : A) (n : N) (y' : A), f x y (x' * n) y' = f x y x' (n * y'))
    (hsmul : ∀ a b x y x' y', f (a * x) y x' (y' * b) = (a ⊗ₜ[k] op b) • f x y x' y') :
    inducedBimodule N ⊗ inducedBimodule N ⟶ Z :=
  bimodTensor.homOfBalanced (A := A) (B := A) (C := A) (X := inducedBimodule N)
    (Y := inducedBimodule N) (Z := Z.toModuleCat) (descAdd₂ f h₁ h₂ h₃ h₄ hN hN')
    (fun s a t => by
      induction s using inducedBimodule.induction with
      | hadd s s' hs hs' =>
        rw [smul_add, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hs, hs']
      | h x y =>
        induction t using inducedBimodule.induction with
        | hadd t t' ht ht' => rw [smul_add, map_add, map_add, ht, ht']
        | h x' y' =>
          rw [smul_tmul, ← op_one, smul_tmul, descAdd₂_tmul, descAdd₂_tmul, one_mul, mul_one, hA])
    (fun a c s t => by
      induction s using inducedBimodule.induction with
      | hadd s s' hs hs' =>
        rw [smul_add, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hs, hs',
          smul_add]
      | h x y =>
        induction t using inducedBimodule.induction with
        | hadd t t' ht ht' => rw [smul_add, map_add, map_add, ht, ht', smul_add]
        | h x' y' =>
          rw [← op_one, ← op_unop c, smul_tmul, smul_tmul, descAdd₂_tmul, descAdd₂_tmul, one_mul,
            mul_one, hsmul])

theorem desc₂_tmul {Z : BimodCatB k A} (f : A → A → A → A → Z.toModuleCat)
    (h₁ : ∀ x₁ x₂ y x' y', f (x₁ + x₂) y x' y' = f x₁ y x' y' + f x₂ y x' y')
    (h₂ : ∀ x y₁ y₂ x' y', f x (y₁ + y₂) x' y' = f x y₁ x' y' + f x y₂ x' y')
    (h₃ : ∀ x y x₁ x₂ y', f x y (x₁ + x₂) y' = f x y x₁ y' + f x y x₂ y')
    (h₄ : ∀ x y x' y₁ y₂, f x y x' (y₁ + y₂) = f x y x' y₁ + f x y x' y₂)
    (hN : ∀ (x : A) (n : N) (y x' y' : A), f (x * n) y x' y' = f x (n * y) x' y')
    (hA : ∀ x y a x' y' : A, f x (y * a) x' y' = f x y (a * x') y')
    (hN' : ∀ (x y x' : A) (n : N) (y' : A), f x y (x' * n) y' = f x y x' (n * y'))
    (hsmul : ∀ a b x y x' y', f (a * x) y x' (y' * b) = (a ⊗ₜ[k] op b) • f x y x' y')
    (x y x' y' : A) :
    (desc₂ f h₁ h₂ h₃ h₄ hN hA hN' hsmul).hom (tmul₂ (tmul N x y) (tmul N x' y')) =
      f x y x' y' :=
  (bimodTensor.homOfBalanced_tmul _ _ _ _ _).trans (descAdd₂_tmul f h₁ h₂ h₃ h₄ hN hN' x y x' y')

end inducedBimodule

end

end Published3
