import Canon.Models.GradedVec.Rigid

open CategoryTheory MonoidalCategory TensorProduct

namespace CategoryTheory.GradedVec

section

variable {k : Type} [Field k] {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- The braiding on the fibre `g`: `x ⊗ y ↦ β(g - b, b) • y ⊗ x` into the component `b`. -/
noncomputable def braidFib (β : A → A → k) (X Y : A → FGModuleCat.{0} k) (g : A) :
    tensorFib X Y g →ₗ[k] tensorFib Y X g :=
  LinearMap.pi fun b => β (g - b) b •
    (TensorProduct.map (tr Y (sub_sub_cancel g b)) LinearMap.id ∘ₗ
      (TensorProduct.comm k _ _).toLinearMap ∘ₗ LinearMap.proj (g - b))

/-- The inverse braiding on the fibre `g`: `y ⊗ x ↦ β(a, g - a)⁻¹ • x ⊗ y` into the
component `a`. -/
noncomputable def braidInvFib (β : A → A → k) (X Y : A → FGModuleCat.{0} k) (g : A) :
    tensorFib Y X g →ₗ[k] tensorFib X Y g :=
  LinearMap.pi fun a => (β a (g - a))⁻¹ •
    (TensorProduct.map (tr X (sub_sub_cancel g a)) LinearMap.id ∘ₗ
      (TensorProduct.comm k _ _).toLinearMap ∘ₗ LinearMap.proj (g - a))

/-- The twist `θ_X` on the fibre `a`: the scalar `β(a, a)`. -/
noncomputable def twistFib (β : A → A → k) (X : A → FGModuleCat.{0} k) (a : A) :
    X a →ₗ[k] X a :=
  β a a • LinearMap.id

end

section

variable {k : Type} [Field k] {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {β : Bichar k A}

namespace BraidingAux

variable {X Y Z : A → FGModuleCat.{0} k}

/-- The monomial `x ⊗ y` in the component `a` of `(X ⊗ Y)_g`. -/
noncomputable def m2 (X Y : A → FGModuleCat.{0} k) (g a : A) (x : X a) (y : Y (g - a)) :
    tensorFib X Y g :=
  Pi.single (M := fun a => X a ⊗[k] Y (g - a)) a (x ⊗ₜ y)

/-- The monomial `x ⊗ y` of the component `a`, read at `c = a`. -/
theorem m2_apply_of_eq {g a c : A} (x : X a) (y : Y (g - a)) (h : a = c) :
    m2 X Y g a x y c = tr X h x ⊗ₜ tr Y (congrArg (g - ·) h) y := by
  subst h; exact Pi.single_eq_same _ _

/-- The monomial of the component `a` vanishes at every other component. -/
theorem m2_apply_of_ne {g a c : A} (x : X a) (y : Y (g - a)) (h : c ≠ a) :
    m2 X Y g a x y c = 0 :=
  Pi.single_eq_of_ne h _

/-- Projecting a monomial to the component `i` is reading it at `i`. -/
theorem proj_m2 {g a : A} (x : X a) (y : Y (g - a)) (i : A) :
    LinearMap.proj (R := k) (φ := fun j => X j ⊗[k] Y (g - j)) i (m2 X Y g a x y) =
      m2 X Y g a x y i := rfl

/-- Reindexing a monomial along `a = a'`. -/
theorem m2_congr {g a a' : A} (x : X a) (y : Y (g - a)) (h : a = a') :
    m2 X Y g a x y = m2 X Y g a' (tr X h x) (tr Y (congrArg (g - ·) h) y) := by
  subst h; rfl

/-- A scalar on the left factor of a monomial pulls out. -/
theorem m2_smul_left {g a : A} (c : k) (x : X a) (y : Y (g - a)) :
    m2 X Y g a (c • x) y = c • m2 X Y g a x y := by
  rw [m2, m2, ← TensorProduct.smul_tmul']
  exact (LinearMap.single k (fun a => X a ⊗[k] Y (g - a)) a).map_smul c (x ⊗ₜ y)

/-- A scalar on the right factor of a monomial pulls out. -/
theorem m2_smul_right {g a : A} (c : k) (x : X a) (y : Y (g - a)) :
    m2 X Y g a x (c • y) = c • m2 X Y g a x y := by
  rw [m2, m2, TensorProduct.tmul_smul]
  exact (LinearMap.single k (fun a => X a ⊗[k] Y (g - a)) a).map_smul c (x ⊗ₜ y)

/-- Transport of a monomial of `X ⊗ Y` along the total degree. -/
theorem tr_m2 {g g' : A} (h : g = g') (a : A) (x : X a) (y : Y (g - a)) :
    tr (tensorFib X Y) h (m2 X Y g a x y) =
      m2 X Y g' a x (tr Y (congrArg (· - a) h) y) := by
  subst h; rfl

/-- Linear maps out of `(X ⊗ Y)_g` agree if they agree on monomials. -/
theorem ext2 {M : Type} [AddCommGroup M] [Module k M] {g : A}
    {F G : (∀ a, X a ⊗[k] Y (g - a)) →ₗ[k] M}
    (h : ∀ a x y, F (m2 X Y g a x y) = G (m2 X Y g a x y)) : F = G :=
  LinearMap.pi_ext' fun a => TensorProduct.ext' fun x y => h a x y

omit [Fintype A] [DecidableEq A] in
/-- A bicharacter is nowhere zero: `β(a, b) β(-a, b) = 1`. -/
theorem bichar_ne_zero (β : Bichar k A) (a b : A) : β.toFun a b ≠ 0 := by
  intro h
  have := β.map_add_left a (-a) b
  rw [add_neg_cancel, β.map_zero_left, h, zero_mul] at this
  exact one_ne_zero this

omit [Fintype A] [DecidableEq A] in
/-- `β(g - (g - a), b) = β(a, b)`. -/
theorem bichar_sub_sub (β : Bichar k A) (g a b : A) :
    β.toFun (g - (g - a)) b = β.toFun a b := by
  rw [sub_sub_cancel]

omit [Fintype A] [DecidableEq A] in
/-- `β(b, g - (g - a)) = β(b, a)`. -/
theorem bichar_sub_sub' (β : Bichar k A) (g a b : A) :
    β.toFun b (g - (g - a)) = β.toFun b a := by
  rw [sub_sub_cancel]

/-- The braiding on a monomial: `x ⊗ y ↦ β(a, g - a) • y ⊗ x`. -/
theorem braidFib_m2 (b : A → A → k) {g a : A} (x : X a) (y : Y (g - a)) :
    braidFib b X Y g (m2 X Y g a x y) =
      b a (g - a) • m2 Y X g (g - a) y (tr X (sub_sub_cancel g a).symm x) := by
  funext c
  change b (g - c) c • TensorProduct.map (tr Y (sub_sub_cancel g c)) LinearMap.id
    (TensorProduct.comm k _ _ (m2 X Y g a x y (g - c))) = b a (g - a) • m2 Y X g (g - a) y _ c
  by_cases h : g - c = a
  · obtain rfl : c = g - a := by rw [← h, sub_sub_cancel]
    rw [m2_apply_of_eq _ _ h.symm, m2_apply_of_eq _ _ rfl]
    simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, tr_tr]
    rw [show b (g - (g - a)) (g - a) = b a (g - a) by rw [sub_sub_cancel]]
  · rw [m2_apply_of_ne _ _ h, m2_apply_of_ne _ _ (fun h' => h (by rw [h', sub_sub_cancel]))]
    simp

/-- The inverse braiding on a monomial. -/
theorem braidInvFib_m2 (b : A → A → k) {g a : A} (y : Y a) (x : X (g - a)) :
    braidInvFib b X Y g (m2 Y X g a y x) =
      (b (g - a) a)⁻¹ • m2 X Y g (g - a) x (tr Y (sub_sub_cancel g a).symm y) := by
  funext c
  change (b c (g - c))⁻¹ • TensorProduct.map (tr X (sub_sub_cancel g c)) LinearMap.id
    (TensorProduct.comm k _ _ (m2 Y X g a y x (g - c))) =
      (b (g - a) a)⁻¹ • m2 X Y g (g - a) x _ c
  by_cases h : g - c = a
  · obtain rfl : c = g - a := by rw [← h, sub_sub_cancel]
    rw [m2_apply_of_eq _ _ h.symm, m2_apply_of_eq _ _ rfl]
    simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, tr_tr]
    rw [show b (g - a) (g - (g - a)) = b (g - a) a by rw [sub_sub_cancel]]
  · rw [m2_apply_of_ne _ _ h, m2_apply_of_ne _ _ (fun h' => h (by rw [h', sub_sub_cancel]))]
    simp

/-- `f ⊗ f'` on a monomial. -/
theorem tensorHomFib_m2 {X' Y' : A → FGModuleCat.{0} k} (f : ∀ a, X a ⟶ X' a)
    (f' : ∀ a, Y a ⟶ Y' a) {g a : A} (x : X a) (y : Y (g - a)) :
    tensorHomFib f f' g (m2 X Y g a x y) =
      m2 X' Y' g a ((f a).hom.hom x) ((f' (g - a)).hom.hom y) := by
  funext c
  change TensorProduct.map (f c).hom.hom (f' (g - c)).hom.hom (m2 X Y g a x y c) =
    m2 X' Y' g a _ _ c
  by_cases h : a = c
  · subst h
    rw [m2_apply_of_eq _ _ rfl, m2_apply_of_eq _ _ rfl, TensorProduct.map_tmul]
    rfl
  · rw [m2_apply_of_ne _ _ (Ne.symm h), m2_apply_of_ne _ _ (Ne.symm h), map_zero]

/-- Linear maps out of `((X ⊗ Y) ⊗ Z)_g` agree if they agree on monomials. -/
theorem ext3L {M : Type} [AddCommGroup M] [Module k M] {g : A}
    {F G : (∀ b, tensorFib X Y b ⊗[k] Z (g - b)) →ₗ[k] M}
    (h : ∀ b a x y z, F (m2 (tensorFib X Y) Z g b (m2 X Y b a x y) z) =
      G (m2 (tensorFib X Y) Z g b (m2 X Y b a x y) z)) : F = G :=
  ext2 fun b w z => LinearMap.congr_fun
    (ext2 (F := F ∘ₗ LinearMap.single k (fun b => tensorFib X Y b ⊗[k] Z (g - b)) b ∘ₗ
        (TensorProduct.mk k _ _).flip z)
      (G := G ∘ₗ LinearMap.single k (fun b => tensorFib X Y b ⊗[k] Z (g - b)) b ∘ₗ
        (TensorProduct.mk k _ _).flip z)
      fun a x y => h b a x y z) w

/-- Linear maps out of `(X ⊗ (Y ⊗ Z))_g` agree if they agree on monomials. -/
theorem ext3R {M : Type} [AddCommGroup M] [Module k M] {g : A}
    {F G : (∀ a, X a ⊗[k] tensorFib Y Z (g - a)) →ₗ[k] M}
    (h : ∀ a c x y z, F (m2 X (tensorFib Y Z) g a x (m2 Y Z (g - a) c y z)) =
      G (m2 X (tensorFib Y Z) g a x (m2 Y Z (g - a) c y z))) : F = G :=
  ext2 fun a x w => LinearMap.congr_fun
    (ext2 (F := F ∘ₗ LinearMap.single k (fun a => X a ⊗[k] tensorFib Y Z (g - a)) a ∘ₗ
        TensorProduct.mk k _ _ x)
      (G := G ∘ₗ LinearMap.single k (fun a => X a ⊗[k] tensorFib Y Z (g - a)) a ∘ₗ
        TensorProduct.mk k _ _ x)
      fun c y z => h a c x y z) w

/-- The associator on a monomial `(x ⊗ y) ⊗ z`. -/
theorem assocFib_m2 {g b a : A} (x : X a) (y : Y (b - a)) (z : Z (g - b)) :
    assocFib X Y Z g (m2 (tensorFib X Y) Z g b (m2 X Y b a x y) z) =
      m2 X (tensorFib Y Z) g a x
        (m2 Y Z (g - a) (b - a) y (tr Z (by abel) z)) := by
  funext a'
  change (piRight k k (X a') fun c => Y c ⊗[k] Z (g - a' - c)).symm (fun c =>
    TensorProduct.map LinearMap.id
      (TensorProduct.map (tr Y (add_sub_cancel_left a' c)) (tr Z (sub_sub g a' c).symm))
      (TensorProduct.assoc k _ _ _ (TensorProduct.map (LinearMap.proj a') LinearMap.id
        (m2 (tensorFib X Y) Z g b (m2 X Y b a x y) z (a' + c))))) = _
  rw [LinearEquiv.symm_apply_eq]
  funext c
  by_cases ha : a = a'
  · subst ha
    rw [m2_apply_of_eq _ _ rfl, piRight_apply, piRightHom_tmul, tr_self, tr_self,
      LinearMap.id_apply, LinearMap.id_apply]
    by_cases hc : b - a = c
    · subst hc
      rw [m2_apply_of_eq _ _ (show b = a + (b - a) by abel), tr_m2]
      simp only [TensorProduct.map_tmul, LinearMap.proj_apply]
      rw [m2_apply_of_eq _ _ rfl, m2_apply_of_eq _ _ rfl]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.assoc_tmul, tr_tr]
      rfl
    · rw [m2_apply_of_ne _ _ (fun h => hc (by rw [← h]; abel))]
      beta_reduce
      rw [m2_apply_of_ne _ _ (Ne.symm hc)]
      simp
  · rw [m2_apply_of_ne _ _ (Ne.symm ha)]
    by_cases hb : b = a' + c
    · rw [m2_apply_of_eq _ _ hb, tr_m2]
      simp only [TensorProduct.map_tmul, LinearMap.proj_apply]
      rw [m2_apply_of_ne _ _ (Ne.symm ha)]
      simp
    · rw [m2_apply_of_ne _ _ (Ne.symm hb)]
      simp

/-- The inverse associator on a monomial `x ⊗ (y ⊗ z)`. -/
theorem assocInvFib_m2 {g a c : A} (x : X a) (y : Y c) (z : Z (g - a - c)) :
    assocInvFib X Y Z g (m2 X (tensorFib Y Z) g a x (m2 Y Z (g - a) c y z)) =
      m2 (tensorFib X Y) Z g (a + c) (m2 X Y (a + c) a x (tr Y (by abel) y))
        (tr Z (by abel) z) := by
  funext b
  change (∑ a' : A,
    TensorProduct.map (LinearMap.single k (fun a'' => X a'' ⊗[k] Y (b - a'')) a')
      LinearMap.id ∘ₗ
    (TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id
      (TensorProduct.map LinearMap.id (tr Z (sub_sub_sub_cancel_right g b a'))) ∘ₗ
    TensorProduct.map LinearMap.id (LinearMap.proj (b - a')) ∘ₗ LinearMap.proj a')
      (m2 X (tensorFib Y Z) g a x (m2 Y Z (g - a) c y z)) = _
  rw [LinearMap.sum_apply, Finset.sum_eq_single a]
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply]
    rw [m2_apply_of_eq _ _ rfl]
    by_cases hb : a + c = b
    · subst hb
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, tr_self]
      rw [proj_m2, m2_apply_of_eq _ _ (show c = a + c - a by abel), m2_apply_of_eq _ _ rfl]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
        TensorProduct.assoc_symm_tmul, tr_tr]
      rfl
    · simp only [TensorProduct.map_tmul, LinearMap.id_apply, tr_self]
      rw [proj_m2, m2_apply_of_ne _ _ (fun h => hb (by rw [← h]; abel)),
        m2_apply_of_ne _ _ (Ne.symm hb)]
      simp
  · intro a' _ ha'
    simp only [LinearMap.comp_apply]
    rw [proj_m2, m2_apply_of_ne _ _ ha']
    simp
  · intro h; exact absurd (Finset.mem_univ a) h

omit [Fintype A] [DecidableEq A] in
/-- The underlying map of `FGModuleCat.ofHom F` is `F`. -/
theorem ofHom_hom {V W : Type} [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W] (F : V →ₗ[k] W) (v : V) :
    (FGModuleCat.ofHom F).hom.hom v = F v := rfl

omit [Fintype A] [DecidableEq A] in
/-- The underlying map of an identity is the identity. -/
theorem id_hom (V : FGModuleCat.{0} k) (v : V) : (𝟙 V : V ⟶ V).hom.hom v = v := rfl

/-- Fibrewise naturality of the braiding in the second variable. -/
theorem braid_natural_right (b : A → A → k) (X Y Z : A → FGModuleCat.{0} k)
    (f : ∀ a, Y a ⟶ Z a) (g : A) :
    braidFib b X Z g ∘ₗ tensorHomFib (fun a => 𝟙 (X a)) f g =
      tensorHomFib f (fun a => 𝟙 (X a)) g ∘ₗ braidFib b X Y g :=
  ext2 fun a x y => by
    simp only [LinearMap.comp_apply]
    rw [tensorHomFib_m2, braidFib_m2, braidFib_m2, map_smul, tensorHomFib_m2]
    rfl

/-- Fibrewise naturality of the braiding in the first variable. -/
theorem braid_natural_left (b : A → A → k) (X Y Z : A → FGModuleCat.{0} k)
    (f : ∀ a, X a ⟶ Y a) (g : A) :
    braidFib b Y Z g ∘ₗ tensorHomFib f (fun a => 𝟙 (Z a)) g =
      tensorHomFib (fun a => 𝟙 (Z a)) f g ∘ₗ braidFib b X Z g :=
  ext2 fun a x z => by
    simp only [LinearMap.comp_apply]
    rw [tensorHomFib_m2, braidFib_m2, braidFib_m2, map_smul, tensorHomFib_m2,
      MonoidalAux.tr_nat]

/-- The first hexagon on the fibre `g`. -/
theorem hexagon_forward_fib (β : Bichar k A) (X Y Z : A → FGModuleCat.{0} k) (g : A) :
    assocFib Y Z X g ∘ₗ braidFib β.toFun X (tensorFib Y Z) g ∘ₗ assocFib X Y Z g =
      tensorHomFib (fun a => 𝟙 (Y a))
          (fun c => FGModuleCat.ofHom (braidFib β.toFun X Z c)) g ∘ₗ
        assocFib Y X Z g ∘ₗ
        tensorHomFib (fun c => FGModuleCat.ofHom (braidFib β.toFun X Y c))
          (fun a => 𝟙 (Z a)) g :=
  ext3L fun b a x y z => by
    simp only [LinearMap.comp_apply]
    rw [assocFib_m2, braidFib_m2, map_smul, assocFib_m2, tensorHomFib_m2, ofHom_hom, id_hom,
      braidFib_m2, m2_smul_left, map_smul, assocFib_m2, map_smul, tensorHomFib_m2, ofHom_hom,
      id_hom, braidFib_m2, m2_smul_right, smul_smul]
    have hs : β.toFun a (g - a) =
        β.toFun a (b - a) * β.toFun (b - (b - a)) (g - (b - a) - (b - (b - a))) := by
      rw [sub_sub_cancel, ← β.map_add_right]
      congr 1
      abel
    rw [hs, m2_congr (X := Z) (Y := X) _ _
      (show g - a - (b - a) = g - (b - a) - (b - (b - a)) by abel)]
    simp only [tr_tr]

/-- The second hexagon on the fibre `g`. -/
theorem hexagon_reverse_fib (β : Bichar k A) (X Y Z : A → FGModuleCat.{0} k) (g : A) :
    assocInvFib Z X Y g ∘ₗ braidFib β.toFun (tensorFib X Y) Z g ∘ₗ assocInvFib X Y Z g =
      tensorHomFib (fun c => FGModuleCat.ofHom (braidFib β.toFun X Z c))
          (fun a => 𝟙 (Y a)) g ∘ₗ
        assocInvFib X Z Y g ∘ₗ
        tensorHomFib (fun a => 𝟙 (X a))
          (fun c => FGModuleCat.ofHom (braidFib β.toFun Y Z c)) g :=
  ext3R fun a c x y z => by
    simp only [LinearMap.comp_apply]
    rw [assocInvFib_m2, braidFib_m2, map_smul, tr_m2, assocInvFib_m2, tensorHomFib_m2,
      ofHom_hom, id_hom, braidFib_m2, m2_smul_right, map_smul, assocInvFib_m2, map_smul,
      tensorHomFib_m2, ofHom_hom, id_hom, braidFib_m2, m2_smul_left, smul_smul]
    have hs : β.toFun (a + c) (g - (a + c)) =
        β.toFun c (g - a - c) * β.toFun a (a + (g - a - c) - a) := by
      rw [β.map_add_left, mul_comm]
      congr 2 <;> abel
    rw [hs, m2_congr (X := tensorFib Z X) (Y := Y) _ _
      (show g - (a + c) + a = a + (g - a - c) by abel), tr_m2,
      m2_congr (X := Z) (Y := X) _ _ (show g - (a + c) = a + (g - a - c) - a by abel)]
    simp only [tr_tr]

end BraidingAux

open BraidingAux

/-- The braiding followed by its inverse is the identity. -/
theorem braiding_hom_inv_id (X Y : GrVec k A β) :
    (homMk fun g => braidFib β.toFun (fib X) (fib Y) g) ≫
      (homMk fun g => braidInvFib β.toFun (fib X) (fib Y) g) = 𝟙 (X ⊗ Y) := by
  refine hom_ext fun g => ext2 fun a x y => ?_
  change braidInvFib β.toFun (fib X) (fib Y) g
    (braidFib β.toFun (fib X) (fib Y) g (m2 (fib X) (fib Y) g a x y)) =
      m2 (fib X) (fib Y) g a x y
  rw [braidFib_m2, map_smul, braidInvFib_m2, smul_smul, bichar_sub_sub,
    m2_congr _ _ (sub_sub_cancel g a), tr_tr, tr_tr, mul_inv_cancel₀ (bichar_ne_zero _ _ _),
    one_smul]
  rfl

/-- The inverse braiding followed by the braiding is the identity. -/
theorem braiding_inv_hom_id (X Y : GrVec k A β) :
    (homMk fun g => braidInvFib β.toFun (fib X) (fib Y) g) ≫
      (homMk fun g => braidFib β.toFun (fib X) (fib Y) g) = 𝟙 (Y ⊗ X) := by
  refine hom_ext fun g => ext2 fun a y x => ?_
  change braidFib β.toFun (fib X) (fib Y) g
    (braidInvFib β.toFun (fib X) (fib Y) g (m2 (fib Y) (fib X) g a y x)) =
      m2 (fib Y) (fib X) g a y x
  rw [braidInvFib_m2, map_smul, braidFib_m2, smul_smul, bichar_sub_sub',
    m2_congr _ _ (sub_sub_cancel g a), tr_tr, tr_tr, inv_mul_cancel₀ (bichar_ne_zero _ _ _),
    one_smul]
  rfl

/-- The braiding `X ⊗ Y ≅ Y ⊗ X`. -/
noncomputable def braidingIso (X Y : GrVec k A β) : X ⊗ Y ≅ Y ⊗ X where
  hom := homMk fun g => braidFib β.toFun (fib X) (fib Y) g
  inv := homMk fun g => braidInvFib β.toFun (fib X) (fib Y) g
  hom_inv_id := braiding_hom_inv_id X Y
  inv_hom_id := braiding_inv_hom_id X Y

/-- Naturality of the braiding in the second variable. -/
theorem braiding_naturality_right (X : GrVec k A β) {Y Z : GrVec k A β} (f : Y ⟶ Z) :
    X ◁ f ≫ (braidingIso X Z).hom = (braidingIso X Y).hom ≫ f ▷ X :=
  hom_ext fun g => braid_natural_right β.toFun (fib X) (fib Y) (fib Z) f g

/-- Naturality of the braiding in the first variable. -/
theorem braiding_naturality_left {X Y : GrVec k A β} (f : X ⟶ Y) (Z : GrVec k A β) :
    f ▷ Z ≫ (braidingIso Y Z).hom = (braidingIso X Z).hom ≫ Z ◁ f :=
  hom_ext fun g => braid_natural_left β.toFun (fib X) (fib Y) (fib Z) f g

/-- The first hexagon identity. -/
theorem hexagon_forward (X Y Z : GrVec k A β) :
    (α_ X Y Z).hom ≫ (braidingIso X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((braidingIso X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (braidingIso X Z).hom) :=
  hom_ext fun g => hexagon_forward_fib β (fib X) (fib Y) (fib Z) g

/-- The second hexagon identity. -/
theorem hexagon_reverse (X Y Z : GrVec k A β) :
    (α_ X Y Z).inv ≫ (braidingIso (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      (X ◁ (braidingIso Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((braidingIso X Z).hom ▷ Y) :=
  hom_ext fun g => hexagon_reverse_fib β (fib X) (fib Y) (fib Z) g

end

section

variable {k : Type} [Field k] {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {β : Bichar k A}

/-- The braiding of `GrVec k A β` is `braidingIso`, built from `β`. -/
noncomputable instance : BraidedCategory (GrVec k A β) where
  braiding := braidingIso
  braiding_naturality_right := braiding_naturality_right
  braiding_naturality_left := braiding_naturality_left
  hexagon_forward := hexagon_forward
  hexagon_reverse := hexagon_reverse

end

end CategoryTheory.GradedVec
