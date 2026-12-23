import Canon.Models.GradedVec.Basic

open CategoryTheory MonoidalCategory TensorProduct

namespace CategoryTheory.GradedVec

section Laws

variable {k : Type} [Field k] {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {β : Bichar k A}

namespace MonoidalAux

omit [Fintype A] [DecidableEq A] in
/-- Two `homMk`s agree if their linear maps agree pointwise. -/
theorem homMk_ext {X Y : GrVec k A β} {f f' : ∀ a, fib X a →ₗ[k] fib Y a}
    (h : ∀ a x, f a x = f' a x) : homMk f = homMk f' :=
  congrArg homMk (funext fun a => LinearMap.ext (h a))

omit [Fintype A] [DecidableEq A] in
/-- Composition of `homMk`s is fibrewise composition. -/
theorem homMk_comp {X Y Z : GrVec k A β} (f : ∀ a, fib X a →ₗ[k] fib Y a)
    (f' : ∀ a, fib Y a →ₗ[k] fib Z a) : homMk f ≫ homMk f' = homMk fun a => f' a ∘ₗ f a :=
  rfl

omit [Fintype A] [DecidableEq A] in
/-- The identity is `homMk` of the identities. -/
theorem id_eq_homMk (X : GrVec k A β) : 𝟙 X = homMk fun _ => LinearMap.id :=
  rfl

omit [AddCommGroup A] [Fintype A] [DecidableEq A] in
/-- Transport commutes with a family of fibre maps. -/
theorem tr_nat {X Y : A → FGModuleCat.{0} k} (f : ∀ a, X a ⟶ Y a) {a b : A} (h : a = b)
    (x : X a) : (f b).hom.hom (tr X h x) = tr Y h ((f a).hom.hom x) := by
  subst h; rfl

/-- A tensor with a zero left factor `ι → k`, `ι` empty, is zero. -/
theorem tmul_eq_zero_of_isEmpty {ι : Type} [IsEmpty ι] {M : Type} [AddCommGroup M]
    [Module k M] (t : (ι → k) ⊗[k] M) : t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => rfl
  | tmul f x => rw [Subsingleton.elim f 0, zero_tmul]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- A tensor with a zero right factor `ι → k`, `ι` empty, is zero. -/
theorem tmul_eq_zero_of_isEmpty' {ι : Type} [IsEmpty ι] {M : Type} [AddCommGroup M]
    [Module k M] (t : M ⊗[k] (ι → k)) : t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => rfl
  | tmul x f => rw [Subsingleton.elim f 0, tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

omit [Fintype A] [DecidableEq A] in
/-- A function on `Z0 a` (`a = 0`) is its value times the constant `1`. -/
theorem smul_const_one {a : A} (h : a = 0) (f : Z0 a → k) :
    f ⟨h⟩ • (fun _ => 1 : Z0 a → k) = f := by
  funext ⟨h'⟩; simp

omit [Fintype A] in
/-- The inverse left unitor is a left inverse on fibres. -/
theorem leftUnitorInvFib_leftUnitorFib (X : A → FGModuleCat.{0} k) (g : A)
    (v : ∀ a : A, (Z0 a → k) ⊗[k] X (g - a)) :
    leftUnitorInvFib X g (leftUnitorFib X g v) = v := by
  funext a
  simp only [leftUnitorInvFib, LinearMap.pi_apply]
  split_ifs with h
  · subst h
    simp only [leftUnitorFib, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.coe_proj, Function.eval]
    generalize v 0 = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f x =>
      simp only [map_tmul, LinearMap.coe_proj, Function.eval, LinearMap.id_apply,
        TensorProduct.lid_tmul, map_smul, tr_tr, tr_self,
        TensorProduct.lid_symm_apply]
      rw [smul_tmul']
      exact congrArg (· ⊗ₜ[k] x) (smul_const_one rfl f)
    | add x y hx hy => simp only [map_add, hx, hy]
  · have : IsEmpty (Z0 a) := ⟨fun p => h p.down⟩
    exact (tmul_eq_zero_of_isEmpty _).symm

omit [Fintype A] in
/-- The inverse left unitor is a right inverse on fibres. -/
theorem leftUnitorFib_leftUnitorInvFib (X : A → FGModuleCat.{0} k) (g : A) (x : X g) :
    leftUnitorFib X g (leftUnitorInvFib X g x) = x := by
  simp [leftUnitorFib, leftUnitorInvFib, tr_tr, tr_self]

omit [Fintype A] in
/-- The inverse right unitor is a left inverse on fibres. -/
theorem rightUnitorInvFib_rightUnitorFib (X : A → FGModuleCat.{0} k) (g : A)
    (v : ∀ a : A, X a ⊗[k] (Z0 (g - a) → k)) :
    rightUnitorInvFib X g (rightUnitorFib X g v) = v := by
  funext a
  simp only [rightUnitorInvFib, LinearMap.pi_apply]
  split_ifs with h
  · subst h
    simp only [rightUnitorFib, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.coe_proj, Function.eval]
    generalize v a = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x f =>
      simp only [map_tmul, LinearMap.coe_proj, Function.eval, LinearMap.id_apply,
        TensorProduct.rid_tmul, map_smul, tr_self, LinearMap.id_apply, TensorProduct.rid_symm_apply]
      rw [← tmul_smul]
      exact congrArg (x ⊗ₜ[k] ·) (smul_const_one (sub_self a) f)
    | add x y hx hy => simp only [map_add, hx, hy]
  · have : IsEmpty (Z0 (g - a)) := ⟨fun p => h (sub_eq_zero.mp p.down).symm⟩
    exact (tmul_eq_zero_of_isEmpty' _).symm

omit [Fintype A] in
/-- The inverse right unitor is a right inverse on fibres. -/
theorem rightUnitorFib_rightUnitorInvFib (X : A → FGModuleCat.{0} k) (g : A) (x : X g) :
    rightUnitorFib X g (rightUnitorInvFib X g x) = x := by
  simp [rightUnitorFib, rightUnitorInvFib, tr_self]

/-- `(λ_ X).hom ≫ (λ_ X).inv = 𝟙`. -/
theorem leftUnitor_hom_inv_id (X : GrVec k A β) :
    (homMk (β := β) (X := (tensorFib (unitFib : A → FGModuleCat.{0} k) (fib X) : GrVec k A β))
      fun g => leftUnitorFib (fib X) g) ≫ homMk (fun g => leftUnitorInvFib (fib X) g) = 𝟙 _ :=
  homMk_ext fun g v => leftUnitorInvFib_leftUnitorFib _ g v

/-- `(λ_ X).inv ≫ (λ_ X).hom = 𝟙`. -/
theorem leftUnitor_inv_hom_id (X : GrVec k A β) :
    (homMk (Y := (tensorFib (unitFib : A → FGModuleCat.{0} k) (fib X) : GrVec k A β))
      fun g => leftUnitorInvFib (fib X) g) ≫ homMk (fun g => leftUnitorFib (fib X) g) = 𝟙 _ :=
  homMk_ext fun g x => leftUnitorFib_leftUnitorInvFib _ g x

/-- `(ρ_ X).hom ≫ (ρ_ X).inv = 𝟙`. -/
theorem rightUnitor_hom_inv_id (X : GrVec k A β) :
    (homMk (β := β) (X := (tensorFib (fib X) (unitFib : A → FGModuleCat.{0} k) : GrVec k A β))
      fun g => rightUnitorFib (fib X) g) ≫ homMk (fun g => rightUnitorInvFib (fib X) g) = 𝟙 _ :=
  homMk_ext fun g v => rightUnitorInvFib_rightUnitorFib _ g v

/-- `(ρ_ X).inv ≫ (ρ_ X).hom = 𝟙`. -/
theorem rightUnitor_inv_hom_id (X : GrVec k A β) :
    (homMk (Y := (tensorFib (fib X) (unitFib : A → FGModuleCat.{0} k) : GrVec k A β))
      fun g => rightUnitorInvFib (fib X) g) ≫ homMk (fun g => rightUnitorFib (fib X) g) = 𝟙 _ :=
  homMk_ext fun g x => rightUnitorFib_rightUnitorInvFib _ g x

omit [AddCommGroup A] in
/-- Projecting `(piRight).symm F` to the component `c` gives `F c`. -/
theorem piRight_symm_proj {M : Type} [AddCommGroup M] [Module k M] {N : A → Type}
    [∀ c, AddCommGroup (N c)] [∀ c, Module k (N c)] (F : ∀ c, M ⊗[k] N c) (c : A) :
    map LinearMap.id (LinearMap.proj c) ((piRight k k M N).symm F) = F c := by
  obtain ⟨w, rfl⟩ := (piRight k k M N).surjective F
  rw [LinearEquiv.symm_apply_apply]
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul m n => simp
  | add x y hx hy => simp only [map_add, hx, hy, Pi.add_apply]

omit [AddCommGroup A] in
/-- The sum of the projections to the components of a product is the identity. -/
theorem sum_single_proj {M : A → Type} [∀ c, AddCommGroup (M c)] [∀ c, Module k (M c)]
    {N : Type} [AddCommGroup N] [Module k N] (t : (∀ c, M c) ⊗[k] N) :
    ∑ a : A, map (LinearMap.single k M a ∘ₗ LinearMap.proj a) LinearMap.id t = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x z => simp [← sum_tmul, Finset.univ_sum_single]
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]

omit [AddCommGroup A] [Fintype A] in
/-- Projecting an inclusion to another component gives zero. -/
theorem proj_single_tensor_ne {M : A → Type} [∀ c, AddCommGroup (M c)] [∀ c, Module k (M c)]
    {N : Type} [AddCommGroup N] [Module k N] {a a' : A} (h : a ≠ a') (t : M a' ⊗[k] N) :
    map (LinearMap.proj a) LinearMap.id (map (LinearMap.single k M a') LinearMap.id t) = 0 := by
  rw [← LinearMap.comp_apply, ← map_comp, LinearMap.proj_comp_single_ne k M a a' h]
  simp

omit [AddCommGroup A] [Fintype A] in
/-- Projecting an inclusion to its own component gives the element. -/
theorem proj_single_tensor_same {M : A → Type} [∀ c, AddCommGroup (M c)]
    [∀ c, Module k (M c)] {N : Type} [AddCommGroup N] [Module k N] (a : A) (t : M a ⊗[k] N) :
    map (LinearMap.proj a) LinearMap.id (map (LinearMap.single k M a) LinearMap.id t) = t := by
  rw [← LinearMap.comp_apply, ← map_comp, LinearMap.proj_comp_single_same k M a]
  simp

section Assoc

variable (X Y Z : A → FGModuleCat.{0} k) (g : A)

/-- The associator on fibres, component `a`. -/
theorem assocFib_apply (v : ∀ b : A, tensorFib X Y b ⊗[k] Z (g - b)) (a : A) :
    assocFib X Y Z g v a = (piRight k k (X a) fun c => Y c ⊗[k] Z (g - a - c)).symm
      (fun c => map LinearMap.id
        (map (tr Y (add_sub_cancel_left a c)) (tr Z (sub_sub g a c).symm))
        (TensorProduct.assoc k _ _ _ (map (LinearMap.proj a) LinearMap.id (v (a + c))))) :=
  rfl

/-- The inverse associator on fibres, component `b`. -/
theorem assocInvFib_apply (w : ∀ a : A, X a ⊗[k] tensorFib Y Z (g - a)) (b : A) :
    assocInvFib X Y Z g w b = ∑ a : A,
      map (LinearMap.single k (fun a' => X a' ⊗[k] Y (b - a')) a) LinearMap.id
        ((TensorProduct.assoc k _ _ _).symm
          (map LinearMap.id (map LinearMap.id (tr Z (sub_sub_sub_cancel_right g b a)))
            (map LinearMap.id (LinearMap.proj (b - a)) (w a)))) := by
  simp [assocInvFib]

omit [Fintype A] in
/-- One summand of the associator followed by its inverse. -/
theorem assoc_hom_inv_term (v : ∀ b : A, (∀ a', X a' ⊗[k] Y (b - a')) ⊗[k] Z (g - b))
    (a b b' : A)
    (h : b' = b) (h1 : b' - a = b - a) (h2 : g - b' = g - a - (b - a))
    (h3 : g - a - (b - a) = g - b) :
    map (LinearMap.single k (fun a' => X a' ⊗[k] Y (b - a')) a) LinearMap.id
      ((TensorProduct.assoc k _ _ _).symm
        (map LinearMap.id (map LinearMap.id (tr Z h3))
          (map LinearMap.id (map (tr Y h1) (tr Z h2))
            (TensorProduct.assoc k _ _ _ (map (LinearMap.proj a) LinearMap.id (v b')))))) =
      map (LinearMap.single k (fun a' => X a' ⊗[k] Y (b - a')) a ∘ₗ LinearMap.proj a)
        LinearMap.id (v b) := by
  subst h
  generalize v b' = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x z =>
    simp only [map_tmul, LinearMap.proj_apply, LinearMap.id_apply, LinearMap.comp_apply]
    generalize x a = u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x' y => simp [tr_tr, tr_self]
    | add p q hp hq => simp only [add_tmul, map_add, hp, hq]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- One summand of the inverse associator followed by the associator. -/
theorem assoc_inv_hom_term (a c c' : A) (u : X a ⊗[k] ∀ c, Y c ⊗[k] Z (g - a - c))
    (h1 : c' = c)
    (h2 : g - (a + c) = g - a - c) (h3 : g - a - c' = g - (a + c)) :
    map LinearMap.id (map (tr Y h1) (tr Z h2))
      (map LinearMap.id (map LinearMap.id (tr Z h3)) (map LinearMap.id (LinearMap.proj c') u)) =
      piRight k k (X a) (fun c => Y c ⊗[k] Z (g - a - c)) u c := by
  subst h1
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x f =>
    simp only [map_tmul, LinearMap.coe_proj, Function.eval, LinearMap.id_apply, piRight_apply,
      piRightHom_tmul]
    generalize f c' = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y z => simp [tr_tr, tr_self]
    | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
  | add p q hp hq => simp only [map_add, hp, hq, Pi.add_apply]

/-- The inverse associator is a left inverse on fibres. -/
theorem assocInvFib_assocFib (v : ∀ b : A, tensorFib X Y b ⊗[k] Z (g - b)) :
    assocInvFib X Y Z g (assocFib X Y Z g v) = v := by
  funext b
  rw [assocInvFib_apply]
  simp only [assocFib_apply, piRight_symm_proj]
  calc _ = ∑ a : A, map (LinearMap.single k (fun a' => X a' ⊗[k] Y (b - a')) a ∘ₗ
          LinearMap.proj a) LinearMap.id (v b) :=
        Finset.sum_congr rfl fun a _ =>
          assoc_hom_inv_term X Y Z g v a b _ (add_sub_cancel a b) _ _ _
    _ = v b := sum_single_proj _

/-- The inverse associator is a right inverse on fibres. -/
theorem assocFib_assocInvFib (w : ∀ a : A, X a ⊗[k] tensorFib Y Z (g - a)) :
    assocFib X Y Z g (assocInvFib X Y Z g w) = w := by
  funext a
  rw [assocFib_apply, ← (piRight k k (X a) fun c => Y c ⊗[k] Z (g - a - c)).symm_apply_apply
    (w a)]
  congr 1
  funext c
  rw [assocInvFib_apply]
  simp only [map_sum]
  rw [Finset.sum_eq_single a (fun a' _ h => by rw [proj_single_tensor_ne (Ne.symm h)]; simp)
    (fun h => absurd (Finset.mem_univ a) h), proj_single_tensor_same,
    LinearEquiv.apply_symm_apply]
  exact assoc_inv_hom_term X Y Z g a c _ (w a) (add_sub_cancel_left a c) _ _

end Assoc

/-- `(α_ X Y Z).hom ≫ (α_ X Y Z).inv = 𝟙`. -/
theorem associator_hom_inv_id (X Y Z : GrVec k A β) :
    (homMk (β := β) (X := (tensorFib (tensorFib (fib X) (fib Y)) (fib Z) : GrVec k A β))
      (Y := (tensorFib (fib X) (tensorFib (fib Y) (fib Z)) : GrVec k A β))
      fun g => assocFib (fib X) (fib Y) (fib Z) g) ≫
      homMk (β := β) (fun g => assocInvFib (fib X) (fib Y) (fib Z) g) = 𝟙 _ :=
  homMk_ext fun g v => assocInvFib_assocFib _ _ _ g v

/-- `(α_ X Y Z).inv ≫ (α_ X Y Z).hom = 𝟙`. -/
theorem associator_inv_hom_id (X Y Z : GrVec k A β) :
    (homMk (β := β) (X := (tensorFib (fib X) (tensorFib (fib Y) (fib Z)) : GrVec k A β))
      (Y := (tensorFib (tensorFib (fib X) (fib Y)) (fib Z) : GrVec k A β))
      fun g => assocInvFib (fib X) (fib Y) (fib Z) g) ≫
      homMk (β := β) (fun g => assocFib (fib X) (fib Y) (fib Z) g) = 𝟙 _ :=
  homMk_ext fun g w => assocFib_assocInvFib _ _ _ g w

end MonoidalAux

/-- The tensor product, unit, associator and unitors of `GrVec k A β`. -/
noncomputable instance : MonoidalCategoryStruct (GrVec k A β) where
  tensorObj X Y := (tensorFib (fib X) (fib Y) : A → FGModuleCat.{0} k)
  whiskerLeft X _ _ f := homMk fun g => tensorHomFib (X := fib X) (X' := fib X)
    (fun a => 𝟙 (fib X a)) f g
  whiskerRight f Y := homMk fun g => tensorHomFib (Y := fib Y) (Y' := fib Y) f
    (fun a => 𝟙 (fib Y a)) g
  tensorHom f f' := homMk fun g => tensorHomFib f f' g
  tensorUnit := (unitFib : A → FGModuleCat.{0} k)
  associator X Y Z :=
    { hom := homMk fun g => assocFib (fib X) (fib Y) (fib Z) g
      inv := homMk fun g => assocInvFib (fib X) (fib Y) (fib Z) g
      hom_inv_id := MonoidalAux.associator_hom_inv_id X Y Z
      inv_hom_id := MonoidalAux.associator_inv_hom_id X Y Z }
  leftUnitor X :=
    { hom := homMk fun g => leftUnitorFib (fib X) g
      inv := homMk fun g => leftUnitorInvFib (fib X) g
      hom_inv_id := MonoidalAux.leftUnitor_hom_inv_id X
      inv_hom_id := MonoidalAux.leftUnitor_inv_hom_id X }
  rightUnitor X :=
    { hom := homMk fun g => rightUnitorFib (fib X) g
      inv := homMk fun g => rightUnitorInvFib (fib X) g
      hom_inv_id := MonoidalAux.rightUnitor_hom_inv_id X
      inv_hom_id := MonoidalAux.rightUnitor_inv_hom_id X }

namespace MonoidalAux

omit [DecidableEq A] in
/-- `f ⊗ f'` on fibres, component `a`. -/
theorem tensorHomFib_apply {X X' Y Y' : A → FGModuleCat.{0} k} (f : ∀ a, X a ⟶ X' a)
    (f' : ∀ a, Y a ⟶ Y' a) (g : A) (v : ∀ a, X a ⊗[k] Y (g - a)) (a : A) :
    tensorHomFib f f' g v a = map (f a).hom.hom (f' (g - a)).hom.hom (v a) :=
  rfl

section Fibre

variable {X₁ X₂ X₃ Y₁ Y₂ Y₃ Z₁ Z₂ : A → FGModuleCat.{0} k}

omit [DecidableEq A] in
/-- `f ⊗ f'` is the composite of the two whiskerings on fibres. -/
theorem tensorHomFib_whisker (f : ∀ a, X₁ a ⟶ Y₁ a) (f' : ∀ a, X₂ a ⟶ Y₂ a) (b : A)
    (v : ∀ a, X₁ a ⊗[k] X₂ (b - a)) :
    tensorHomFib f f' b v = tensorHomFib (fun a => 𝟙 (Y₁ a)) f' b
      (tensorHomFib f (fun a => 𝟙 (X₂ a)) b v) := by
  funext a
  simp only [tensorHomFib_apply, FGModuleCat.hom_hom_id]
  rw [← LinearMap.comp_apply (map _ _), ← map_comp]
  rfl

omit [DecidableEq A] in
/-- `𝟙 ⊗ 𝟙 = 𝟙` on fibres. -/
theorem tensorHomFib_id (b : A) (v : ∀ a, X₁ a ⊗[k] X₂ (b - a)) :
    tensorHomFib (fun a => 𝟙 (X₁ a)) (fun a => 𝟙 (X₂ a)) b v = v := by
  funext a
  simp only [tensorHomFib_apply, FGModuleCat.hom_hom_id, map_id, LinearMap.id_apply]

omit [DecidableEq A] in
/-- `(f₁ ≫ g₁) ⊗ (f₂ ≫ g₂) = (f₁ ⊗ f₂) ≫ (g₁ ⊗ g₂)` on fibres. -/
theorem tensorHomFib_comp (f₁ : ∀ a, X₁ a ⟶ Y₁ a) (f₂ : ∀ a, X₂ a ⟶ Y₂ a)
    (g₁ : ∀ a, Y₁ a ⟶ Z₁ a) (g₂ : ∀ a, Y₂ a ⟶ Z₂ a) (b : A)
    (v : ∀ a, X₁ a ⊗[k] X₂ (b - a)) :
    tensorHomFib g₁ g₂ b (tensorHomFib f₁ f₂ b v) =
      tensorHomFib (fun a => f₁ a ≫ g₁ a) (fun a => f₂ a ≫ g₂ a) b v := by
  funext a
  simp only [tensorHomFib_apply, FGModuleCat.hom_hom_comp]
  rw [← LinearMap.comp_apply (map _ _), ← map_comp]

omit [AddCommGroup A] in
/-- `piRight` commutes with maps of both factors. -/
theorem piRight_map_pi {M M' : Type} [AddCommGroup M] [Module k M] [AddCommGroup M']
    [Module k M'] {N N' : A → Type} [∀ c, AddCommGroup (N c)] [∀ c, Module k (N c)]
    [∀ c, AddCommGroup (N' c)] [∀ c, Module k (N' c)] (φ : M →ₗ[k] M')
    (ψ : ∀ c, N c →ₗ[k] N' c) (w : M ⊗[k] ∀ c, N c) (c : A) :
    piRight k k M' N' (map φ (LinearMap.pi fun c => ψ c ∘ₗ LinearMap.proj c) w) c =
      map φ (ψ c) (piRight k k M N w c) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul m n => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

omit [AddCommGroup A] in
/-- `(piRight).symm` commutes with maps of both factors. -/
theorem map_piRight_symm {M M' : Type} [AddCommGroup M] [Module k M] [AddCommGroup M']
    [Module k M'] {N N' : A → Type} [∀ c, AddCommGroup (N c)] [∀ c, Module k (N c)]
    [∀ c, AddCommGroup (N' c)] [∀ c, Module k (N' c)] (φ : M →ₗ[k] M')
    (ψ : ∀ c, N c →ₗ[k] N' c) (F : ∀ c, M ⊗[k] N c) :
    map φ (LinearMap.pi fun c => ψ c ∘ₗ LinearMap.proj c) ((piRight k k M N).symm F) =
      (piRight k k M' N').symm fun c => map φ (ψ c) (F c) := by
  rw [LinearEquiv.eq_symm_apply]
  funext c
  rw [piRight_map_pi, LinearEquiv.apply_symm_apply]

omit [DecidableEq A] in
/-- Naturality of one block of the associator. -/
theorem assoc_block_nat (f₁ : ∀ a, X₁ a ⟶ Y₁ a) (f₂ : ∀ a, X₂ a ⟶ Y₂ a)
    (f₃ : ∀ a, X₃ a ⟶ Y₃ a) (g a c : A)
    (t : (∀ a', X₁ a' ⊗[k] X₂ (a + c - a')) ⊗[k] X₃ (g - (a + c))) :
    map LinearMap.id (map (tr Y₂ (add_sub_cancel_left a c)) (tr Y₃ (sub_sub g a c).symm))
      (TensorProduct.assoc k _ _ _ (map (LinearMap.proj a) LinearMap.id
        (map (tensorHomFib f₁ f₂ (a + c)) (f₃ (g - (a + c))).hom.hom t))) =
      map (f₁ a).hom.hom (map (f₂ c).hom.hom (f₃ (g - a - c)).hom.hom)
        (map LinearMap.id (map (tr X₂ (add_sub_cancel_left a c)) (tr X₃ (sub_sub g a c).symm))
          (TensorProduct.assoc k _ _ _ (map (LinearMap.proj a) LinearMap.id t))) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x z =>
    simp only [map_tmul, LinearMap.proj_apply, LinearMap.id_apply, tensorHomFib_apply]
    generalize x a = u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x' y => simp [tr_nat]
    | add p q hp hq => simp only [map_add, add_tmul, hp, hq]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- Naturality of the associator on fibres. -/
theorem assocFib_nat (f₁ : ∀ a, X₁ a ⟶ Y₁ a) (f₂ : ∀ a, X₂ a ⟶ Y₂ a)
    (f₃ : ∀ a, X₃ a ⟶ Y₃ a) (g : A)
    (v : ∀ b, (∀ a', X₁ a' ⊗[k] X₂ (b - a')) ⊗[k] X₃ (g - b)) :
    assocFib Y₁ Y₂ Y₃ g
      (tensorHomFib (fun c => FGModuleCat.ofHom (tensorHomFib f₁ f₂ c)) f₃ g v) =
      tensorHomFib f₁ (fun c => FGModuleCat.ofHom (tensorHomFib f₂ f₃ c)) g
        (assocFib X₁ X₂ X₃ g v) := by
  funext a
  rw [tensorHomFib_apply, assocFib_apply, assocFib_apply]
  erw [map_piRight_symm]
  congr 1
  funext c
  exact assoc_block_nat f₁ f₂ f₃ g a c (v (a + c))

omit [DecidableEq A] in
/-- Naturality of the left unitor on fibres. -/
theorem leftUnitorFib_nat (f : ∀ a, X₁ a ⟶ Y₁ a) (g : A)
    (v : ∀ a : A, (Z0 a → k) ⊗[k] X₁ (g - a)) :
    leftUnitorFib Y₁ g
      (tensorHomFib (fun a => 𝟙 (unitFib a : FGModuleCat.{0} k)) f g v) =
      (f g).hom.hom (leftUnitorFib X₁ g v) := by
  simp only [leftUnitorFib, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply,
    tensorHomFib_apply, FGModuleCat.hom_hom_id]
  rw [tr_nat]
  congr 1
  generalize v 0 = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x z => simp
  | add p q hp hq => simp only [map_add, hp, hq]

omit [DecidableEq A] in
/-- Naturality of the right unitor on fibres. -/
theorem rightUnitorFib_nat (f : ∀ a, X₁ a ⟶ Y₁ a) (g : A)
    (v : ∀ a : A, X₁ a ⊗[k] (Z0 (g - a) → k)) :
    rightUnitorFib Y₁ g
      (tensorHomFib f (fun a => 𝟙 (unitFib a : FGModuleCat.{0} k)) g v) =
      (f g).hom.hom (rightUnitorFib X₁ g v) := by
  simp only [rightUnitorFib, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply,
    tensorHomFib_apply, FGModuleCat.hom_hom_id]
  generalize v g = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x z => simp
  | add p q hp hq => simp only [map_add, hp, hq]

end Fibre

/-- `f ⊗ g = (f ▷ X₂) ≫ (Y₁ ◁ g)`. -/
theorem tensorHom_def {X₁ Y₁ X₂ Y₂ : GrVec k A β} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = f ▷ X₂ ≫ Y₁ ◁ g :=
  hom_ext fun b => LinearMap.ext fun v => tensorHomFib_whisker f g b v

/-- `𝟙 ⊗ 𝟙 = 𝟙`. -/
theorem id_tensorHom_id (X₁ X₂ : GrVec k A β) : 𝟙 X₁ ⊗ₘ 𝟙 X₂ = 𝟙 (X₁ ⊗ X₂) :=
  hom_ext fun b => LinearMap.ext fun v => tensorHomFib_id (X₁ := fib X₁) (X₂ := fib X₂) b v

/-- `(f₁ ⊗ f₂) ≫ (g₁ ⊗ g₂) = (f₁ ≫ g₁) ⊗ (f₂ ≫ g₂)`. -/
theorem tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : GrVec k A β} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) :=
  hom_ext fun b => LinearMap.ext fun v => tensorHomFib_comp f₁ f₂ g₁ g₂ b v

/-- `X ◁ 𝟙 Y = 𝟙 (X ⊗ Y)`. -/
theorem whiskerLeft_id (X Y : GrVec k A β) : X ◁ 𝟙 Y = 𝟙 (X ⊗ Y) :=
  hom_ext fun b => LinearMap.ext fun v => tensorHomFib_id (X₁ := fib X) (X₂ := fib Y) b v

/-- `𝟙 X ▷ Y = 𝟙 (X ⊗ Y)`. -/
theorem id_whiskerRight (X Y : GrVec k A β) : 𝟙 X ▷ Y = 𝟙 (X ⊗ Y) :=
  hom_ext fun b => LinearMap.ext fun v => tensorHomFib_id (X₁ := fib X) (X₂ := fib Y) b v

/-- Naturality of the associator. -/
theorem associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : GrVec k A β} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom = (α_ X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ f₂ ⊗ₘ f₃) :=
  hom_ext fun b => LinearMap.ext fun v => assocFib_nat f₁ f₂ f₃ b v

/-- Naturality of the left unitor. -/
theorem leftUnitor_naturality {X Y : GrVec k A β} (f : X ⟶ Y) :
    𝟙_ (GrVec k A β) ◁ f ≫ (λ_ Y).hom = (λ_ X).hom ≫ f :=
  hom_ext fun b => LinearMap.ext fun v => leftUnitorFib_nat f b v

/-- Naturality of the right unitor. -/
theorem rightUnitor_naturality {X Y : GrVec k A β} (f : X ⟶ Y) :
    f ▷ 𝟙_ (GrVec k A β) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f :=
  hom_ext fun b => LinearMap.ext fun v => rightUnitorFib_nat f b v

end MonoidalAux

end Laws

section Coherence

variable {k : Type} [Field k] {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]

namespace CoherenceAux

omit [Fintype A] in
/-- A pure tensor of a tensor fibre, read off at an equal index. -/
theorem single_apply_of_eq (Y Z : A → FGModuleCat.{0} k) (g0 : A) {e c : A} (h : e = c)
    (y : Y e) (w : Z (g0 - e)) :
    Pi.single (M := fun c => Y c ⊗[k] Z (g0 - c)) e (y ⊗ₜ w) c =
      tr Y h y ⊗ₜ tr Z (congrArg (g0 - ·) h) w := by
  subst h; simp [tr_self]

omit [Fintype A] in
/-- A transport of the left factor moves into the index of `Pi.single`. -/
theorem single_tr (Y Z : A → FGModuleCat.{0} k) (g0 : A) {e e' : A} (h : e = e')
    (y : Y e) (w : Z (g0 - e')) :
    Pi.single (M := fun c => Y c ⊗[k] Z (g0 - c)) e' (tr Y h y ⊗ₜ w) =
      Pi.single e (y ⊗ₜ tr Z (congrArg (g0 - ·) h.symm) w) := by
  subst h; simp [tr_self]

/-- Transport in a tensor fibre moves onto the right factor. -/
theorem tr_tensorFib (Y Z : A → FGModuleCat.{0} k) {g g' : A} (h : g = g') (e : A)
    (y : Y e) (w : Z (g - e)) :
    tr (tensorFib Y Z) h (Pi.single e (y ⊗ₜ w)) =
      Pi.single e (y ⊗ₜ tr Z (congrArg (· - e) h) w) := by
  subst h; simp [tr_self]

/-- `f ⊗ f'` on a pure tensor in a fixed component. -/
theorem tensorHomFib_single {X X' Y Y' : A → FGModuleCat.{0} k} (f : ∀ a, X a ⟶ X' a)
    (f' : ∀ a, Y a ⟶ Y' a) (g a : A) (x : X a) (y : Y (g - a)) :
    tensorHomFib f f' g (Pi.single a (x ⊗ₜ y)) =
      Pi.single a ((f a).hom.hom x ⊗ₜ (f' (g - a)).hom.hom y) := by
  funext a0
  by_cases h : a0 = a
  · subst h; simp [tensorHomFib]
  · simp [tensorHomFib, Pi.single_eq_of_ne h]

omit [Fintype A] in
/-- The left unitor on a pure tensor in component `e`: nonzero only for `e = 0`. -/
theorem leftUnitorFib_single (Y : A → FGModuleCat.{0} k) (g e : A) (u : Z0 e → k)
    (y : Y (g - e)) :
    leftUnitorFib Y g (Pi.single e (u ⊗ₜ y)) =
      if h : e = 0 then u ⟨h⟩ • tr Y (by rw [h, sub_zero]) y else 0 := by
  by_cases h : e = 0
  · subst h; simp [leftUnitorFib]
  · simp [leftUnitorFib, h]

/-- The associator on `(x ⊗ y) ⊗ z` in components `(a, b)`: `x ⊗ (y ⊗ z)` in components
`(a, b - a)`, with `z` transported. -/
theorem assocFib_single (X Y Z : A → FGModuleCat.{0} k) (g b a : A) (x : X a) (y : Y (b - a))
    (z : Z (g - b)) :
    assocFib X Y Z g (Pi.single b (Pi.single a (x ⊗ₜ y) ⊗ₜ z)) =
      Pi.single a
        (x ⊗ₜ Pi.single (b - a) (y ⊗ₜ tr Z (sub_sub_sub_cancel_right g b a).symm z)) := by
  funext a0
  simp only [assocFib, LinearMap.pi_apply, LinearMap.comp_apply]
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq]
  funext c
  by_cases ha : a0 = a
  · subst ha
    simp only [Pi.single_eq_same]
    by_cases hb : b = a0 + c
    · subst hb
      simp [single_apply_of_eq Y Z (g - a0) (add_sub_cancel_left a0 c), tr_tr]
    · have hc : c ≠ b - a0 := fun h => hb (by rw [h, add_sub_cancel])
      have hb' : a0 + c ≠ b := fun h => hb h.symm
      simp [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne hb']
  · by_cases hb : b = a0 + c
    · subst hb
      simp [Pi.single_eq_of_ne ha]
    · have hb' : a0 + c ≠ b := fun h => hb h.symm
      simp [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb']

omit [Fintype A] in
/-- The right unitor on a pure tensor in component `a`: nonzero only for `a = g`. -/
theorem rightUnitorFib_single (X : A → FGModuleCat.{0} k) (g a : A) (x : X a)
    (u : Z0 (g - a) → k) :
    rightUnitorFib X g (Pi.single a (x ⊗ₜ u)) =
      if h : a = g then u ⟨by rw [h, sub_self]⟩ • tr X h x else 0 := by
  by_cases h : a = g
  · subst h; simp [rightUnitorFib, tr_self]
  · simp [rightUnitorFib, h, Ne.symm h]

/-- Linear maps out of `((X ⊗ U) ⊗ Y)_g` agree if they agree on pure tensors in fixed
components. -/
theorem ext3 {X U Y : A → FGModuleCat.{0} k} {N : Type} [AddCommGroup N] [Module k N] (g : A)
    {f f' : (∀ b, (∀ a, X a ⊗[k] U (b - a)) ⊗[k] Y (g - b)) →ₗ[k] N}
    (h : ∀ b a (x : X a) (u : U (b - a)) (y : Y (g - b)),
      f (Pi.single b (Pi.single a (x ⊗ₜ u) ⊗ₜ y)) =
      f' (Pi.single b (Pi.single a (x ⊗ₜ u) ⊗ₜ y))) : f = f' := by
  refine LinearMap.pi_ext' fun b => TensorProduct.ext ?_
  refine LinearMap.pi_ext' fun a => TensorProduct.ext ?_
  ext x u y
  exact h b a x u y

/-- Linear maps out of `(((W ⊗ X) ⊗ Y) ⊗ Z)_g` agree if they agree on pure tensors in fixed
components. -/
theorem ext4 {W X Y Z : A → FGModuleCat.{0} k} {N : Type} [AddCommGroup N] [Module k N] (g : A)
    {f f' :
      (∀ b, (∀ a, (∀ a', W a' ⊗[k] X (a - a')) ⊗[k] Y (b - a)) ⊗[k] Z (g - b)) →ₗ[k] N}
    (h : ∀ b a a' (w : W a') (x : X (a - a')) (y : Y (b - a)) (z : Z (g - b)),
      f (Pi.single b (Pi.single a (Pi.single a' (w ⊗ₜ x) ⊗ₜ y) ⊗ₜ z)) =
      f' (Pi.single b (Pi.single a (Pi.single a' (w ⊗ₜ x) ⊗ₜ y) ⊗ₜ z))) : f = f' := by
  ext b a a' w x y z
  exact h b a a' w x y z

/-- The pentagon on the fibre `g`, in terms of the fibre maps. -/
theorem pentagonFib (W X Y Z : A → FGModuleCat.{0} k) (g : A) :
    tensorHomFib (X := W) (X' := W) (fun a => 𝟙 (W a))
        (fun b => FGModuleCat.ofHom (assocFib X Y Z b)) g ∘ₗ
      assocFib W (tensorFib X Y) Z g ∘ₗ
      tensorHomFib (Y := Z) (Y' := Z) (fun b => FGModuleCat.ofHom (assocFib W X Y b))
        (fun a => 𝟙 (Z a)) g =
    assocFib W X (tensorFib Y Z) g ∘ₗ assocFib (tensorFib W X) Y Z g := by
  refine ext4 g fun b a a' w x y z => ?_
  simp only [LinearMap.comp_apply]
  rw [tensorHomFib_single]
  simp only [FGModuleCat.hom_hom_id, LinearMap.id_apply, ofHom_hom_hom]
  rw [assocFib_single, assocFib_single, tensorHomFib_single]
  simp only [FGModuleCat.hom_hom_id, LinearMap.id_apply, ofHom_hom_hom]
  rw [assocFib_single, assocFib_single]
  rw [assocFib_single W X (tensorFib Y Z) g a a', tr_tensorFib, single_tr]
  simp only [tr_tr]

/-- The triangle on the fibre `g`, in terms of the fibre maps. -/
theorem triangleFib (X Y : A → FGModuleCat.{0} k) (g : A) :
    tensorHomFib (X := X) (X' := X) (fun a => 𝟙 (X a))
        (fun b => FGModuleCat.ofHom (leftUnitorFib Y b)) g ∘ₗ
      assocFib X (unitFib : A → FGModuleCat.{0} k) Y g =
    tensorHomFib (Y := Y) (Y' := Y) (fun b => FGModuleCat.ofHom (rightUnitorFib X b))
      (fun a => 𝟙 (Y a)) g := by
  refine ext3 g fun b a x u y => ?_
  simp only [LinearMap.comp_apply]
  rw [assocFib_single, tensorHomFib_single, tensorHomFib_single]
  simp only [FGModuleCat.hom_hom_id, LinearMap.id_apply, ofHom_hom_hom]
  rw [leftUnitorFib_single, rightUnitorFib_single]
  by_cases h : a = b
  · subst h
    simp [tr_tr, tr_self, smul_tmul]
  · have h' : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, h']

variable {β : Bichar k A}

end CoherenceAux

variable {β : Bichar k A}

/-- The pentagon identity for `GrVec k A β` (the field `MonoidalCategory.pentagon`). -/
theorem pentagon (W X Y Z : GrVec k A β) :
    (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom :=
  hom_ext fun g => CoherenceAux.pentagonFib (fib W) (fib X) (fib Y) (fib Z) g

/-- The triangle identity for `GrVec k A β` (the field `MonoidalCategory.triangle`). -/
theorem triangle (X Y : GrVec k A β) :
    (α_ X (𝟙_ (GrVec k A β)) Y).hom ≫ X ◁ (λ_ Y).hom = (ρ_ X).hom ▷ Y :=
  hom_ext fun g => CoherenceAux.triangleFib (fib X) (fib Y) g

end Coherence

section

variable {k : Type} [Field k] {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {β : Bichar k A}

/-- `GrVec k A β` is a monoidal category. -/
noncomputable instance : MonoidalCategory (GrVec k A β) where
  tensorHom_def := MonoidalAux.tensorHom_def
  id_tensorHom_id := MonoidalAux.id_tensorHom_id
  tensorHom_comp_tensorHom := MonoidalAux.tensorHom_comp_tensorHom
  whiskerLeft_id := MonoidalAux.whiskerLeft_id
  id_whiskerRight := MonoidalAux.id_whiskerRight
  associator_naturality := MonoidalAux.associator_naturality
  leftUnitor_naturality := MonoidalAux.leftUnitor_naturality
  rightUnitor_naturality := MonoidalAux.rightUnitor_naturality
  pentagon := CategoryTheory.GradedVec.pentagon
  triangle := CategoryTheory.GradedVec.triangle

end

section Additive

variable {k : Type} [Field k] {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {β : Bichar k A}

namespace AdditiveAux

variable {X X' Y Y' : A → FGModuleCat.{0} k}

omit [DecidableEq A] in
/-- `tensorHomFib` is additive in its first map. -/
theorem tensorHomFib_add_left (f₁ f₂ : ∀ a, X a ⟶ X' a) (f' : ∀ a, Y a ⟶ Y' a) (g : A) :
    tensorHomFib (fun a => f₁ a + f₂ a) f' g =
      tensorHomFib f₁ f' g + tensorHomFib f₂ f' g :=
  LinearMap.ext fun x => funext fun a => LinearMap.congr_fun
    (TensorProduct.map_add_left (f₁ a).hom.hom (f₂ a).hom.hom (f' (g - a)).hom.hom) (x a)

omit [DecidableEq A] in
/-- `tensorHomFib` is additive in its second map. -/
theorem tensorHomFib_add_right (f : ∀ a, X a ⟶ X' a) (f₁ f₂ : ∀ a, Y a ⟶ Y' a) (g : A) :
    tensorHomFib f (fun a => f₁ a + f₂ a) g = tensorHomFib f f₁ g + tensorHomFib f f₂ g :=
  LinearMap.ext fun x => funext fun a => LinearMap.congr_fun
    (TensorProduct.map_add_right (f a).hom.hom (f₁ (g - a)).hom.hom (f₂ (g - a)).hom.hom) (x a)

omit [DecidableEq A] in
/-- `tensorHomFib` vanishes when its first map is zero. -/
theorem tensorHomFib_zero_left (f' : ∀ a, Y a ⟶ Y' a) (g : A) :
    tensorHomFib (fun a => (0 : X a ⟶ X' a)) f' g = 0 :=
  LinearMap.ext fun x => funext fun a => LinearMap.congr_fun
    (TensorProduct.map_zero_left (M := X a) (M₂ := X' a) (f' (g - a)).hom.hom) (x a)

omit [DecidableEq A] in
/-- `tensorHomFib` vanishes when its second map is zero. -/
theorem tensorHomFib_zero_right (f : ∀ a, X a ⟶ X' a) (g : A) :
    tensorHomFib f (fun a => (0 : Y a ⟶ Y' a)) g = 0 :=
  LinearMap.ext fun x => funext fun a => LinearMap.congr_fun
    (TensorProduct.map_zero_right (N := Y (g - a)) (N₂ := Y' (g - a)) (f a).hom.hom) (x a)

omit [DecidableEq A] in
/-- `tensorHomFib` is `k`-linear in its first map. -/
theorem tensorHomFib_smul_left (r : k) (f : ∀ a, X a ⟶ X' a) (f' : ∀ a, Y a ⟶ Y' a)
    (g : A) : tensorHomFib (fun a => r • f a) f' g = r • tensorHomFib f f' g :=
  LinearMap.ext fun x => funext fun a => LinearMap.congr_fun
    (TensorProduct.map_smul_left r (f a).hom.hom (f' (g - a)).hom.hom) (x a)

omit [DecidableEq A] in
/-- `tensorHomFib` is `k`-linear in its second map. -/
theorem tensorHomFib_smul_right (r : k) (f : ∀ a, X a ⟶ X' a) (f' : ∀ a, Y a ⟶ Y' a)
    (g : A) : tensorHomFib f (fun a => r • f' a) g = r • tensorHomFib f f' g :=
  LinearMap.ext fun x => funext fun a => LinearMap.congr_fun
    (TensorProduct.map_smul_right r (f a).hom.hom (f' (g - a)).hom.hom) (x a)

end AdditiveAux

open AdditiveAux

/-- `X ◁ 0 = 0`. -/
theorem whiskerLeft_zero' {X Y Z : GrVec k A β} : X ◁ (0 : Y ⟶ Z) = 0 :=
  hom_ext fun g => tensorHomFib_zero_right (X := fib X) (X' := fib X) (Y := fib Y)
    (Y' := fib Z) (fun a => 𝟙 (fib X a)) g

/-- `0 ▷ X = 0`. -/
theorem zero_whiskerRight' {X Y Z : GrVec k A β} : (0 : Y ⟶ Z) ▷ X = 0 :=
  hom_ext fun g => tensorHomFib_zero_left (X := fib Y) (X' := fib Z) (Y := fib X)
    (Y' := fib X) (fun a => 𝟙 (fib X a)) g

/-- `X ◁ (f + g) = X ◁ f + X ◁ g`. -/
theorem whiskerLeft_add' {X Y Z : GrVec k A β} (f g : Y ⟶ Z) :
    X ◁ (f + g) = X ◁ f + X ◁ g :=
  hom_ext fun a => tensorHomFib_add_right (X := fib X) (X' := fib X) (Y := fib Y)
    (Y' := fib Z) (fun a => 𝟙 (fib X a)) f g a

/-- `(f + g) ▷ X = f ▷ X + g ▷ X`. -/
theorem add_whiskerRight' {X Y Z : GrVec k A β} (f g : Y ⟶ Z) :
    (f + g) ▷ X = f ▷ X + g ▷ X :=
  hom_ext fun a => tensorHomFib_add_left (X := fib Y) (X' := fib Z) (Y := fib X)
    (Y' := fib X) f g (fun a => 𝟙 (fib X a)) a

/-- `X ◁ (r • f) = r • X ◁ f`. -/
theorem whiskerLeft_smul' (X : GrVec k A β) {Y Z : GrVec k A β} (r : k) (f : Y ⟶ Z) :
    X ◁ (r • f) = r • X ◁ f :=
  hom_ext fun a => tensorHomFib_smul_right (X := fib X) (X' := fib X) (Y := fib Y)
    (Y' := fib Z) r (fun a => 𝟙 (fib X a)) f a

/-- `(r • f) ▷ X = r • f ▷ X`. -/
theorem smul_whiskerRight' (r : k) {Y Z : GrVec k A β} (f : Y ⟶ Z) (X : GrVec k A β) :
    (r • f) ▷ X = r • f ▷ X :=
  hom_ext fun a => tensorHomFib_smul_left (X := fib Y) (X' := fib Z) (Y := fib X)
    (Y' := fib X) r f (fun a => 𝟙 (fib X a)) a

end Additive

section

variable {k : Type} [Field k] {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {β : Bichar k A}

/-- `⊗` is additive in each variable. -/
instance : MonoidalPreadditive (GrVec k A β) where
  whiskerLeft_zero := whiskerLeft_zero'
  zero_whiskerRight := zero_whiskerRight'
  whiskerLeft_add := whiskerLeft_add'
  add_whiskerRight := add_whiskerRight'

/-- `⊗` is `k`-linear in each variable. -/
instance : MonoidalLinear k (GrVec k A β) where
  whiskerLeft_smul := whiskerLeft_smul'
  smul_whiskerRight := smul_whiskerRight'

end

end CategoryTheory.GradedVec
