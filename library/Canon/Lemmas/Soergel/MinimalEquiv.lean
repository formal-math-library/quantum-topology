import Canon.Lemmas.Soergel.Minimal

/-!
# The powers of a crossing and their minimal complexes

The Rouquier complex of the braid word `σ_i^(m+1)`, in the normalisation of Hogancamp and
Mellit, is homotopy equivalent to the minimal complex `B → B → ⋯ → B → R` of
`Canon.Lemmas.Soergel.Minimal`.  The proof tensors the minimal complex with one more crossing
and removes the contractible summand of `B ⊗ B` by Gaussian elimination:

* `Soergel.positiveHM_tensor`: tensoring with the complex of a crossing is the explicit model
  `Fh`;
* `Soergel.BimoduleComplex.Fh.twistRetract`: the model of a twisted direct sum is the twisted
  direct sum of the models;
* `Soergel.BimoduleComplex.absorb`: the retraction of `F(σ) ⊗ B ⊗ Y` onto `B ⊗ Y`;
* `Soergel.BimoduleComplex.stepRetract`: one step of the induction;
* `Soergel.rouquierHM_replicate_htpyEquiv`: the homotopy equivalence.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section Bridge

variable (i j : Fin n) (X : BimoduleComplex k n)

/-- The isomorphism between the shifted model of the crossing in the normalisation of Elias and
Hogancamp and the model in the normalisation of Hogancamp and Mellit: the sign of the Soergel
bimodule summand is changed. -/
def fhEquiv : ((Fp i j X).shift 1 (-1)).carrier ≃ₗ[k] (Fh i j X).carrier :=
  (LinearEquiv.neg k (M := X.carrier × X.carrier)).prodCongr (LinearEquiv.refl k X.carrier)

/-- The change of sign is a homogeneous bimodule map between the two models of the crossing. -/
theorem fhEquiv_isBimodHom :
    IsBimodHom ((Fp i j X).shift 1 (-1)) (Fh i j X) 0 0 (fhEquiv i j X).toLinearMap where
  xl p m := by
    refine Prod.ext ?_ rfl
    change -((Bfun i j X).xl p (m.1 : (Bfun i j X).carrier)) = (Bfun i j X).xl p (-m.1)
    rw [map_neg]
  xr p m := by
    refine Prod.ext ?_ rfl
    change -((Bfun i j X).xr p (m.1 : (Bfun i j X).carrier)) = (Bfun i j X).xr p (-m.1)
    rw [map_neg]
  mem p q m hm := by
    have h1 : m.1.1 ∈ X.piece (p - 1 + 1) (q - -1) := hm.1.1
    have h2 : m.1.2 ∈ X.piece (p - 1 - 1) (q - -1) := hm.1.2
    have h3 : m.2 ∈ X.piece (p - 1 - -1) (q - -1 - 1) := hm.2
    have e1 : p - 1 + 1 = p + 0 + 1 - 1 := by ring
    have e2 : q - -1 = q + 0 - -1 := by ring
    have e3 : p - 1 - 1 = p + 0 - 1 - 1 := by ring
    have e4 : p - 1 - -1 = p + 0 := by ring
    have e5 : q - -1 - 1 = q + 0 := by ring
    rw [e1, e2] at h1
    rw [e3, e2] at h2
    rw [e4, e5] at h3
    exact ⟨⟨neg_mem h1, neg_mem h2⟩, h3⟩

/-- The change of sign commutes with the differentials of the two models of the crossing. -/
theorem fhEquiv_d (m : ((Fp i j X).shift 1 (-1)).carrier) :
    fhEquiv i j X (((Fp i j X).shift 1 (-1)).d m) = (Fh i j X).d (fhEquiv i j X m) := by
  obtain ⟨⟨u0, u1⟩, x⟩ := m
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change -((((-1 : ℤ).negOnePow : ℤ) : k) • X.d u0) =
      (((-1 : ℤ).negOnePow : ℤ) : k) • X.d (-u0)
    rw [map_neg, smul_neg]
  · change -((((-1 : ℤ).negOnePow : ℤ) : k) • X.d u1) =
      (((-1 : ℤ).negOnePow : ℤ) : k) • X.d (-u1)
    rw [map_neg, smul_neg]
  · change (((-1 : ℤ).negOnePow : ℤ) : k) • ((u0 + X.xl i u1) +
        (((1 : ℤ).negOnePow : ℤ) : k) • X.d x) = (-u0 + X.xl i (-u1)) + X.d x
    simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_smul, one_smul, map_neg, neg_add, neg_neg]

/-- The shifted model of the crossing in the normalisation of Elias and Hogancamp is the model
in the normalisation of Hogancamp and Mellit. -/
theorem HtpyEquiv.shift_Fp : HtpyEquiv ((Fp i j X).shift 1 (-1)) (Fh i j X) :=
  ⟨HtpyData.ofEquiv' (fhEquiv i j X) (fhEquiv_isBimodHom i j X) (fhEquiv_d i j X)⟩

end Bridge

section Functor

variable (i j : Fin n) {A X : BimoduleComplex k n}

/-- The multiplication `B ⊗ X → X` in coordinates: the pair `(x₀, x₁)` goes to `x₀ + x_i x₁`. -/
theorem fhMap_apply (X : BimoduleComplex k n) (w : (Bfun i j (X.shift 1 (-1))).carrier) :
    (fhMap i j X).toFun w =
      shiftOut 1 (-1) X (Bfun.fst w) + X.xl i (shiftOut 1 (-1) X (Bfun.snd w)) := rfl

/-- The multiplication `B ⊗ X → X` is natural with respect to the maps that commute with the
left multiplication by `x_i`. -/
theorem fhMap_map {f : A.carrier →ₗ[k] X.carrier} (hf : ∀ a, f (A.xl i a) = X.xl i (f a))
    (u : (Bfun i j (A.shift 1 (-1))).carrier) :
    (fhMap i j X).toFun (Bfun.map i j (shiftHom f 1 (-1)) u) = f ((fhMap i j A).toFun u) := by
  rw [fhMap_apply, fhMap_apply, map_add, hf]
  rfl

/-- The map induced on the models of the tensor product with the complex of a crossing by a
twisting map: it is the twisting map of the model of the tensor product with a twisted direct
sum. -/
def Fh.twistMap (φ : TwistMap A X) : TwistMap (Fh i j A) (Fh i j X) where
  toFun := LinearMap.prod (-(Bfun.map i j (shiftHom φ.toFun 1 (-1)) ∘ₗ twist.fst))
    (φ.toFun ∘ₗ twist.snd)
  isBimodHom :=
    { xl := fun p m => twist.ext
        ((congrArg Neg.neg ((Bfun.map_isBimodHom i j (φ.isBimodHom.shiftHom 1 (-1))).xl p
          (twist.fst m))).trans (map_neg _ _).symm)
        (φ.isBimodHom.xl p (twist.snd m))
      xr := fun p m => twist.ext
        ((congrArg Neg.neg ((Bfun.map_isBimodHom i j (φ.isBimodHom.shiftHom 1 (-1))).xr p
          (twist.fst m))).trans (map_neg _ _).symm)
        (φ.isBimodHom.xr p (twist.snd m))
      mem := fun p q m hm =>
        ⟨neg_mem ((Bfun.map_isBimodHom i j (φ.isBimodHom.shiftHom 1 (-1))).mem p q _ hm.1),
          φ.isBimodHom.mem p q _ hm.2⟩ }
  anti m := by
    refine twist.ext (Bfun.ext ?_ ?_) ?_
    · change -shiftHom φ.toFun 1 (-1) ((A.shift 1 (-1)).d (Bfun.fst (twist.fst m))) +
        (X.shift 1 (-1)).d (-shiftHom φ.toFun 1 (-1) (Bfun.fst (twist.fst m))) = 0
      rw [map_neg, ← neg_add, φ.shiftHom_anti, neg_zero]
    · change -shiftHom φ.toFun 1 (-1) ((A.shift 1 (-1)).d (Bfun.snd (twist.fst m))) +
        (X.shift 1 (-1)).d (-shiftHom φ.toFun 1 (-1) (Bfun.snd (twist.fst m))) = 0
      rw [map_neg, ← neg_add, φ.shiftHom_anti, neg_zero]
    · change φ.toFun ((fhMap i j A).toFun (twist.fst m) + A.d (twist.snd m)) +
        ((fhMap i j X).toFun (-Bfun.map i j (shiftHom φ.toFun 1 (-1)) (twist.fst m)) +
          X.d (φ.toFun (twist.snd m))) = 0
      have h := φ.anti (twist.snd m)
      rw [map_neg, fhMap_map i j (φ.isBimodHom.xl i), map_add,
        eq_neg_of_add_eq_zero_left h]
      abel

/-- The rearrangement of the summands which identifies the model of the tensor product of the
complex of a crossing with a twisted direct sum and the twisted direct sum of the models. -/
def Fh.twistEquiv (φ : TwistMap A X) :
    (Fh i j (twist A X φ)).carrier ≃ₗ[k]
      (twist (Fh i j A) (Fh i j X) (Fh.twistMap i j φ)).carrier where
  toFun := fun (m : ((A.carrier × X.carrier) × (A.carrier × X.carrier)) ×
      (A.carrier × X.carrier)) =>
    ((((m.1.1.1, m.1.2.1), m.2.1), ((m.1.1.2, m.1.2.2), m.2.2)) :
      ((A.carrier × A.carrier) × A.carrier) × ((X.carrier × X.carrier) × X.carrier))
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  invFun := fun (w : ((A.carrier × A.carrier) × A.carrier) ×
      ((X.carrier × X.carrier) × X.carrier)) =>
    ((((w.1.1.1, w.2.1.1), (w.1.1.2, w.2.1.2)), (w.1.2, w.2.2)) :
      ((A.carrier × X.carrier) × (A.carrier × X.carrier)) × (A.carrier × X.carrier))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The rearrangement of the summands is a homogeneous bimodule map. -/
theorem Fh.twistEquiv_isBimodHom (φ : TwistMap A X) :
    IsBimodHom (Fh i j (twist A X φ)) (twist (Fh i j A) (Fh i j X) (Fh.twistMap i j φ)) 0 0
      (Fh.twistEquiv i j φ).toLinearMap where
  xl p m := rfl
  xr p m := rfl
  mem p q m hm := by
    rw [add_zero, add_zero]
    exact ⟨⟨⟨hm.1.1.1, hm.1.2.1⟩, hm.2.1⟩, ⟨⟨hm.1.1.2, hm.1.2.2⟩, hm.2.2⟩⟩

/-- The rearrangement of the summands commutes with the differentials. -/
theorem Fh.twistEquiv_d (φ : TwistMap A X) (m : (Fh i j (twist A X φ)).carrier) :
    Fh.twistEquiv i j φ ((Fh i j (twist A X φ)).d m) =
      (twist (Fh i j A) (Fh i j X) (Fh.twistMap i j φ)).d (Fh.twistEquiv i j φ m) := by
  obtain ⟨⟨⟨a0, x0⟩, ⟨a1, x1⟩⟩, ⟨a, x⟩⟩ := m
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) ?_)
  · change (((-1 : ℤ).negOnePow : ℤ) : k) • (φ.toFun a0 + X.d x0) =
      -φ.toFun a0 + (((-1 : ℤ).negOnePow : ℤ) : k) • X.d x0
    simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_smul, one_smul, neg_add]
  · change (((-1 : ℤ).negOnePow : ℤ) : k) • (φ.toFun a1 + X.d x1) =
      -φ.toFun a1 + (((-1 : ℤ).negOnePow : ℤ) : k) • X.d x1
    simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_smul, one_smul, neg_add]
  · change (x0 + X.xl i x1) + (φ.toFun a + X.d x) = φ.toFun a + ((x0 + X.xl i x1) + X.d x)
    abel

/-- The model of the tensor product of the complex of a crossing with a twisted direct sum
retracts onto (is isomorphic to) the twisted direct sum of the models. -/
def Fh.twistRetract (φ : TwistMap A X) :
    Retract (Fh i j (twist A X φ)) (twist (Fh i j A) (Fh i j X) (Fh.twistMap i j φ)) :=
  Retract.ofEquiv (Fh.twistEquiv i j φ) (Fh.twistEquiv_isBimodHom i j φ) (Fh.twistEquiv_d i j φ)

end Functor

attribute [local instance] lmod

/-- The scalar multiplication of the left module structure is the left action. -/
theorem lmod_smul_def (Y : BimoduleComplex k n) (f : MvPolynomial (Fin n) k) (y : Y.carrier) :
    f • y = lact Y f y := rfl

/-- The left action of the polynomial ring is compatible with the action of the scalars. -/
theorem lmod_isScalarTower (Y : BimoduleComplex k n) :
    IsScalarTower k (MvPolynomial (Fin n) k) Y.carrier where
  smul_assoc c f y := by
    rw [lmod_smul_def, lmod_smul_def, map_smul]
    rfl

attribute [local instance] lmod_isScalarTower

section Absorb

variable (i j : Fin n) (Y : BimoduleComplex k n)

/-- The inclusion of the summand of `B ⊗ B ⊗ Y` that survives Gaussian elimination: the
kernel of the multiplication on the first two factors. -/
def kapLin : Y.carrier × Y.carrier →ₗ[k] (Y.carrier × Y.carrier) × (Y.carrier × Y.carrier) :=
  LinearMap.prod
    (LinearMap.prod (-(Y.xl i ∘ₗ Y.xl j ∘ₗ LinearMap.snd k _ _)) (-LinearMap.fst k _ _))
    (LinearMap.prod (LinearMap.fst k _ _ + (Y.xl i + Y.xl j) ∘ₗ LinearMap.snd k _ _)
      (-LinearMap.snd k _ _))

/-- The projection onto the summand of `B ⊗ B ⊗ Y` that survives Gaussian elimination. -/
def rhoLin : (Y.carrier × Y.carrier) × (Y.carrier × Y.carrier) →ₗ[k] Y.carrier × Y.carrier :=
  LinearMap.prod (-(LinearMap.snd k _ _ ∘ₗ LinearMap.fst k _ _))
    (-(LinearMap.snd k _ _ ∘ₗ LinearMap.snd k _ _))

/-- The section of the multiplication `B ⊗ B ⊗ Y → B ⊗ Y` used in Gaussian elimination. -/
def sigLin : Y.carrier × Y.carrier →ₗ[k] (Y.carrier × Y.carrier) × (Y.carrier × Y.carrier) :=
  LinearMap.prod (LinearMap.inl k _ _ ∘ₗ LinearMap.fst k _ _)
    (LinearMap.inl k _ _ ∘ₗ LinearMap.snd k _ _)

/-- The left multiplication by a variable on the model of the tensor product with a Soergel
bimodule, as an operator on `Y × Y`. -/
def bfunL (p : Fin n) : Y.carrier × Y.carrier →ₗ[k] Y.carrier × Y.carrier :=
  (Y.xl p).prodMap (Y.xl p) + eps k i j p • bfunOp i j Y

/-- The left multiplication by a variable on the model of the tensor product with two Soergel
bimodules, as an operator on `(Y × Y) × (Y × Y)`. -/
def bfunLL (p : Fin n) :
    (Y.carrier × Y.carrier) × (Y.carrier × Y.carrier) →ₗ[k]
      (Y.carrier × Y.carrier) × (Y.carrier × Y.carrier) :=
  (bfunL i j Y p).prodMap (bfunL i j Y p) + eps k i j p • LinearMap.prod
    (-(bfunL i j Y i ∘ₗ LinearMap.fst k _ _) -
      bfunL i j Y i ∘ₗ bfunL i j Y j ∘ₗ LinearMap.snd k _ _)
    (LinearMap.fst k _ _ + bfunL i j Y j ∘ₗ LinearMap.snd k _ _)

variable {i j}

/-- The inclusion of the surviving summand commutes with the left multiplications. -/
theorem kapLin_comp_bfunL (hij : i ≠ j) (p : Fin n) :
    kapLin i j Y ∘ₗ bfunL i j Y p = bfunLL i j Y p ∘ₗ kapLin i j Y := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨y0, y1⟩ := y
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  all_goals
    simp [kapLin, bfunL, bfunLL, bfunOp, eps_left hij, eps_right hij]
    simp only [xl_eq_smul]
    module

/-- The projection onto the surviving summand commutes with the left multiplications. -/
theorem rhoLin_comp_bfunLL (hij : i ≠ j) (p : Fin n) :
    rhoLin Y ∘ₗ bfunLL i j Y p = bfunL i j Y p ∘ₗ rhoLin Y := by
  refine LinearMap.ext fun U => ?_
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := U
  refine Prod.ext ?_ ?_
  all_goals
    simp [rhoLin, bfunL, bfunLL, bfunOp, eps_left hij, eps_right hij]
    simp only [xl_eq_smul]
    module

/-- The section of the multiplication commutes with the left multiplications. -/
theorem sigLin_comp_bfunL (hij : i ≠ j) (p : Fin n) :
    sigLin Y ∘ₗ bfunL i j Y p = bfunLL i j Y p ∘ₗ sigLin Y := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨v0, v1⟩ := v
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  all_goals
    simp [sigLin, bfunL, bfunLL, bfunOp, eps_left hij, eps_right hij]
    try simp only [xl_eq_smul]
    try module

/-- The projection is a left inverse of the inclusion of the surviving summand. -/
theorem rhoLin_kapLin (y : Y.carrier × Y.carrier) : rhoLin Y (kapLin i j Y y) = y := by
  obtain ⟨y0, y1⟩ := y
  simp [rhoLin, kapLin]

/-- The projection kills the image of the section of the multiplication. -/
theorem rhoLin_sigLin (v : Y.carrier × Y.carrier) : rhoLin Y (sigLin Y v) = 0 := by
  obtain ⟨v0, v1⟩ := v
  simp [rhoLin, sigLin]

variable (i j) in
/-- The multiplication `B ⊗ B ⊗ Y → B ⊗ Y` on the first two factors, as an operator. -/
def mulLin : (Y.carrier × Y.carrier) × (Y.carrier × Y.carrier) →ₗ[k] Y.carrier × Y.carrier :=
  LinearMap.fst k _ _ + bfunL i j Y i ∘ₗ LinearMap.snd k _ _

/-- The multiplication kills the surviving summand. -/
theorem mulLin_kapLin (hij : i ≠ j) (y : Y.carrier × Y.carrier) :
    mulLin i j Y (kapLin i j Y y) = 0 := by
  obtain ⟨y0, y1⟩ := y
  refine Prod.ext ?_ ?_
  all_goals
    simp [mulLin, kapLin, bfunL, bfunOp, eps_left hij]
    simp only [xl_eq_smul]
    module

/-- The section is a right inverse of the multiplication. -/
theorem mulLin_sigLin (hij : i ≠ j) (v : Y.carrier × Y.carrier) :
    mulLin i j Y (sigLin Y v) = v := by
  obtain ⟨v0, v1⟩ := v
  refine Prod.ext ?_ ?_
  all_goals
    simp [mulLin, sigLin, bfunL, bfunOp, eps_left hij]

/-- The decomposition of `B ⊗ B ⊗ Y` into the surviving summand and the image of the section of
the multiplication. -/
theorem kapLin_rhoLin_add (hij : i ≠ j)
    (U : (Y.carrier × Y.carrier) × (Y.carrier × Y.carrier)) :
    kapLin i j Y (rhoLin Y U) + sigLin Y (mulLin i j Y U) = U := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := U
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  all_goals
    simp [mulLin, sigLin, kapLin, rhoLin, bfunL, bfunOp, eps_left hij]
    try simp only [xl_eq_smul]
    try module

/-- The inclusion of the surviving summand commutes with the maps induced by a linear map that
commutes with the left multiplications by `x_i` and `x_j`. -/
theorem kapLin_comp_prodMap (f : Y.carrier →ₗ[k] Y.carrier)
    (hi : ∀ y, f (Y.xl i y) = Y.xl i (f y)) (hj : ∀ y, f (Y.xl j y) = Y.xl j (f y))
    (y : Y.carrier × Y.carrier) :
    kapLin i j Y (f.prodMap f y) = (f.prodMap f).prodMap (f.prodMap f) (kapLin i j Y y) := by
  obtain ⟨y0, y1⟩ := y
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  all_goals simp [kapLin, hi, hj]

/-- The projection onto the surviving summand commutes with the maps induced by a linear
map. -/
theorem rhoLin_comp_prodMap (f : Y.carrier →ₗ[k] Y.carrier)
    (U : (Y.carrier × Y.carrier) × (Y.carrier × Y.carrier)) :
    rhoLin Y ((f.prodMap f).prodMap (f.prodMap f) U) = f.prodMap f (rhoLin Y U) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := U
  refine Prod.ext ?_ ?_
  all_goals simp [rhoLin]

/-- The section of the multiplication commutes with the maps induced by a linear map. -/
theorem sigLin_comp_prodMap (f : Y.carrier →ₗ[k] Y.carrier) (v : Y.carrier × Y.carrier) :
    sigLin Y (f.prodMap f v) = (f.prodMap f).prodMap (f.prodMap f) (sigLin Y v) := by
  obtain ⟨v0, v1⟩ := v
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  all_goals simp [sigLin]

variable (i j) in
/-- The inclusion of the Gaussian elimination, on plain products. -/
def absorbIncl : Y.carrier × Y.carrier →ₗ[k]
    ((Y.carrier × Y.carrier) × (Y.carrier × Y.carrier)) × (Y.carrier × Y.carrier) :=
  LinearMap.inl k _ _ ∘ₗ kapLin i j Y

/-- The projection of the Gaussian elimination, on plain products. -/
def absorbProj : ((Y.carrier × Y.carrier) × (Y.carrier × Y.carrier)) × (Y.carrier × Y.carrier)
    →ₗ[k] Y.carrier × Y.carrier :=
  rhoLin Y ∘ₗ LinearMap.fst k _ _

/-- The homotopy of the Gaussian elimination, on plain products. -/
def absorbH : ((Y.carrier × Y.carrier) × (Y.carrier × Y.carrier)) × (Y.carrier × Y.carrier)
    →ₗ[k] ((Y.carrier × Y.carrier) × (Y.carrier × Y.carrier)) × (Y.carrier × Y.carrier) :=
  LinearMap.inl k _ _ ∘ₗ sigLin Y ∘ₗ (-LinearMap.snd k _ _)

/-- The differential of the model of `B ⊗ Y(2)[-1]` is the negative of the componentwise
differential. -/
theorem absorb_dN (y : Y.carrier × Y.carrier) :
    (((((-1 : ℤ).negOnePow : ℤ) : k) • Y.d).prodMap ((((-1 : ℤ).negOnePow : ℤ) : k) • Y.d)) y =
      -(Y.d.prodMap Y.d y) := by
  obtain ⟨a, b⟩ := y
  refine Prod.ext ?_ ?_ <;> simp

/-- The differential of the model of `B ⊗ (B ⊗ Y)(1)[-1]` is the negative of the componentwise
differential. -/
theorem absorb_dK (U : (Y.carrier × Y.carrier) × (Y.carrier × Y.carrier)) :
    (((((-1 : ℤ).negOnePow : ℤ) : k) • Y.d.prodMap Y.d).prodMap
      ((((-1 : ℤ).negOnePow : ℤ) : k) • Y.d.prodMap Y.d)) U =
      -((Y.d.prodMap Y.d).prodMap (Y.d.prodMap Y.d) U) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := U
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp

/-- The inclusion of the Gaussian elimination commutes with the differentials. -/
theorem absorb_incl_d (hij : i ≠ j) (y : Y.carrier × Y.carrier) :
    absorbIncl i j Y
        ((((((-1 : ℤ).negOnePow : ℤ) : k) • Y.d).prodMap
          ((((-1 : ℤ).negOnePow : ℤ) : k) • Y.d)) y) =
      ((((((-1 : ℤ).negOnePow : ℤ) : k) • Y.d.prodMap Y.d).prodMap
          ((((-1 : ℤ).negOnePow : ℤ) : k) • Y.d.prodMap Y.d)) (kapLin i j Y y),
        mulLin i j Y (kapLin i j Y y) + Y.d.prodMap Y.d 0) := by
  rw [absorb_dN, absorb_dK, mulLin_kapLin Y hij, map_zero, add_zero]
  refine Prod.ext ?_ rfl
  change kapLin i j Y (-(Y.d.prodMap Y.d y)) = _
  rw [map_neg,
    kapLin_comp_prodMap Y Y.d (fun y => Y.d_xl_apply i y) (fun y => Y.d_xl_apply j y)]

/-- The section of the multiplication, composed with the change of sign, commutes with the left
multiplications. -/
theorem sigLin_neg_bfunL (hij : i ≠ j) (p : Fin n) (v : Y.carrier × Y.carrier) :
    sigLin Y (-(bfunL i j Y p v)) = bfunLL i j Y p (sigLin Y (-v)) := by
  rw [← map_neg]
  exact LinearMap.congr_fun (sigLin_comp_bfunL Y hij p) (-v)

/-- The section of the multiplication, composed with the change of sign, commutes with the maps
induced by a linear map. -/
theorem sigLin_neg_prodMap (f : Y.carrier →ₗ[k] Y.carrier) (v : Y.carrier × Y.carrier) :
    sigLin Y (-(f.prodMap f v)) = (f.prodMap f).prodMap (f.prodMap f) (sigLin Y (-v)) := by
  rw [← map_neg]
  exact sigLin_comp_prodMap Y f (-v)

/-- The projection of the Gaussian elimination commutes with the differentials. -/
theorem absorb_proj_d (U : (Y.carrier × Y.carrier) × (Y.carrier × Y.carrier)) :
    rhoLin Y ((((((-1 : ℤ).negOnePow : ℤ) : k) • Y.d.prodMap Y.d).prodMap
          ((((-1 : ℤ).negOnePow : ℤ) : k) • Y.d.prodMap Y.d)) U) =
      (((((-1 : ℤ).negOnePow : ℤ) : k) • Y.d).prodMap
          ((((-1 : ℤ).negOnePow : ℤ) : k) • Y.d)) (rhoLin Y U) := by
  rw [absorb_dN, absorb_dK, map_neg, rhoLin_comp_prodMap]

/-- The homotopy of the Gaussian elimination: the inclusion after the projection differs from
the identity by `d h + h d`. -/
theorem absorb_incl_proj (hij : i ≠ j)
    (U : (Y.carrier × Y.carrier) × (Y.carrier × Y.carrier)) (v : Y.carrier × Y.carrier) :
    ((kapLin i j Y (rhoLin Y U), 0) :
        ((Y.carrier × Y.carrier) × (Y.carrier × Y.carrier)) × (Y.carrier × Y.carrier)) -
      (U, v) =
      ((((((-1 : ℤ).negOnePow : ℤ) : k) • Y.d.prodMap Y.d).prodMap
          ((((-1 : ℤ).negOnePow : ℤ) : k) • Y.d.prodMap Y.d)) (sigLin Y (-v)),
        mulLin i j Y (sigLin Y (-v)) + Y.d.prodMap Y.d 0) +
      (sigLin Y (-(mulLin i j Y U + Y.d.prodMap Y.d v)), 0) := by
  have h := kapLin_rhoLin_add Y hij U
  rw [absorb_dK, mulLin_sigLin Y hij, map_zero, add_zero, map_neg, map_neg, neg_neg,
    ← sigLin_comp_prodMap, map_neg, map_add]
  refine Prod.ext ?_ ?_
  · change kapLin i j Y (rhoLin Y U) - U =
      sigLin Y (Y.d.prodMap Y.d v) +
        -(sigLin Y (mulLin i j Y U) + sigLin Y (Y.d.prodMap Y.d v))
    rw [← sub_eq_iff_eq_add.mpr h.symm]
    abel
  · change (0 : Y.carrier × Y.carrier) - v = -v + 0
    rw [zero_sub, add_zero]

variable (i j) in
/-- Gaussian elimination: the model of the tensor product of the complex of a crossing with a
Soergel bimodule `B ⊗ Y` retracts onto one shifted copy of `B ⊗ Y`. -/
def absorb (hij : i ≠ j) : Retract (Fh i j (Bfun i j Y)) (Bfun i j (Y.shift 2 (-1))) where
  incl := absorbIncl i j Y
  proj := absorbProj Y
  h := absorbH Y
  hincl :=
    { xl := fun p y => Prod.ext (LinearMap.congr_fun (kapLin_comp_bfunL Y hij p) y)
        (map_zero ((Bfun i j Y).xl p)).symm
      xr := fun p y => Prod.ext
        (kapLin_comp_prodMap Y (Y.xr p) (fun y => (Y.xl_xr_comm_apply i p y).symm)
          (fun y => (Y.xl_xr_comm_apply j p y).symm) y)
        (map_zero ((Bfun i j Y).xr p)).symm
      mem := fun p q y hy => by
        have h1 : y.1 ∈ Y.piece (p + 1 - 2) (q - -1) := hy.1
        have h2 : y.2 ∈ Y.piece (p - 1 - 2) (q - -1) := hy.2
        have e1 : p - 1 - 2 + 2 + 2 = p + 0 + 1 - 1 + 1 := by ring
        have e2 : p + 1 - 2 = p + 0 + 1 - 1 - 1 := by ring
        have e3 : p + 1 - 2 = p + 0 - 1 - 1 + 1 := by ring
        have e4 : p - 1 - 2 + 2 = p + 0 - 1 - 1 + 1 := by ring
        have e5 : p - 1 - 2 = p + 0 - 1 - 1 - 1 := by ring
        have e6 : q - -1 = q + 0 - -1 := by ring
        have h3 := Y.xl_mem i _ _ _ (Y.xl_mem j _ _ _ h2)
        have h4 := Y.xl_mem i _ _ _ h2
        have h5 := Y.xl_mem j _ _ _ h2
        have h1' := h1
        rw [e1, e6] at h3
        rw [e2, e6] at h1
        rw [e3, e6] at h1'
        rw [e4, e6] at h4 h5
        rw [e5, e6] at h2
        exact ⟨⟨⟨neg_mem h3, neg_mem h1⟩, ⟨add_mem h1' (add_mem h4 h5), neg_mem h2⟩⟩,
          zero_mem _⟩ }
  hproj :=
    { xl := fun p m => LinearMap.congr_fun (rhoLin_comp_bfunLL Y hij p) m.1
      xr := fun p m => rhoLin_comp_prodMap Y (Y.xr p) m.1
      mem := fun p q m hm => by
        have h1 : m.1.1.2 ∈ Y.piece (p + 1 - 1 - 1) (q - -1) := hm.1.1.2
        have h2 : m.1.2.2 ∈ Y.piece (p - 1 - 1 - 1) (q - -1) := hm.1.2.2
        have e1 : p + 1 - 1 - 1 = p + 0 + 1 - 2 := by ring
        have e2 : p - 1 - 1 - 1 = p + 0 - 1 - 2 := by ring
        have e3 : q - -1 = q + 0 - -1 := by ring
        rw [e1, e3] at h1
        rw [e2, e3] at h2
        exact ⟨neg_mem h1, neg_mem h2⟩ }
  hh :=
    { xl := fun p m => Prod.ext (sigLin_neg_bfunL Y hij p m.2)
        (map_zero ((Bfun i j Y).xl p)).symm
      xr := fun p m => Prod.ext (sigLin_neg_prodMap Y (Y.xr p) m.2)
        (map_zero ((Bfun i j Y).xr p)).symm
      mem := fun p q m hm => by
        have h1 : m.2.1 ∈ Y.piece (p + 1) q := hm.2.1
        have h2 : m.2.2 ∈ Y.piece (p - 1) q := hm.2.2
        have e1 : p + 1 = p + 0 + 1 - 1 + 1 := by ring
        have e2 : p - 1 = p + 0 - 1 - 1 + 1 := by ring
        have e3 : q = q + -1 - -1 := by ring
        rw [e1, e3] at h1
        rw [e2, e3] at h2
        exact ⟨⟨⟨neg_mem h1, zero_mem _⟩, ⟨neg_mem h2, zero_mem _⟩⟩, zero_mem _⟩ }
  incl_d y := absorb_incl_d Y hij y
  proj_d m := absorb_proj_d Y m.1
  proj_incl y := rhoLin_kapLin Y y
  incl_proj m := absorb_incl_proj Y hij m.1 m.2
  proj_h m := rhoLin_sigLin Y (-m.2)
  h_incl y := by
    change ((sigLin Y (-(0 : Y.carrier × Y.carrier)), (0 : Y.carrier × Y.carrier)) :
      ((Y.carrier × Y.carrier) × (Y.carrier × Y.carrier)) × (Y.carrier × Y.carrier)) = 0
    rw [neg_zero, map_zero]
    rfl
  h_h m := by
    change ((sigLin Y (-(0 : Y.carrier × Y.carrier)), (0 : Y.carrier × Y.carrier)) :
      ((Y.carrier × Y.carrier) × (Y.carrier × Y.carrier)) × (Y.carrier × Y.carrier)) = 0
    rw [neg_zero, map_zero]
    rfl

end Absorb

/-- The composite of a twisting map with a chain map of bimodules. -/
def TwistMap.precomp {K Z X : BimoduleComplex k n} (φ : TwistMap Z X)
    (ι : K.carrier →ₗ[k] Z.carrier) (hι : IsBimodHom K Z 0 0 ι)
    (hd : ∀ x, ι (K.d x) = Z.d (ι x)) : TwistMap K X where
  toFun := φ.toFun ∘ₗ ι
  isBimodHom := (φ.isBimodHom.comp hι).congr_deg (by norm_num) (by norm_num)
  anti m := by
    change φ.toFun (ι (K.d m)) + X.d (φ.toFun (ι m)) = 0
    rw [hd]
    exact φ.anti _

section Step

variable (i j : Fin n)

/-- The inclusion of the summand of `B ⊗ B ⊗ Y` that survives Gaussian elimination, between the
models. -/
def kap (Y : BimoduleComplex k n) :
    (Bfun i j (Y.shift 2 (-1))).carrier →ₗ[k]
      (Bfun i j ((Bfun i j Y).shift 1 (-1))).carrier :=
  kapLin i j Y

variable {i j}

/-- One step of the induction: tensoring a stage `B ⊗ Y → D` with a crossing gives, after
Gaussian elimination and a retraction of `F(σ) ⊗ D` onto `D'`, a complex `B ⊗ Y(2)[-1] → D'`. -/
def stepRetract (hij : i ≠ j) {Y D D' : BimoduleComplex k n} (g : TwistMap (Bfun i j Y) D)
    (r : Retract (Fh i j D) D') (G : TwistMap (Bfun i j (Y.shift 2 (-1))) D')
    (hG : ∀ y, G.toFun y =
      r.proj (twist.inl (-(Bfun.map i j (shiftHom g.toFun 1 (-1)) (kap i j Y y))))) :
    Retract (Fh i j (twist (Bfun i j Y) D g)) (twist (Bfun i j (Y.shift 2 (-1))) D' G) :=
  (Fh.twistRetract i j g).trans
    ((Retract.twistLeft (absorb i j Y hij) (Fh.twistMap i j g)
      ((Fh.twistMap i j g).precomp (absorb i j Y hij).incl (absorb i j Y hij).hincl
        (absorb i j Y hij).incl_d) (fun _ => rfl)).trans
    (Retract.twistRight r _ G (fun y => by
      rw [hG y]
      refine congrArg r.proj (twist.ext rfl ?_)
      change (0 : D.carrier) = g.toFun 0
      rw [map_zero])))

/-- The projection of one step of the induction sends the surviving summand of
`F(σ) ⊗ B ⊗ Y` identically onto the new bimodule `B ⊗ Y(2)[-1]`. -/
theorem stepRetract_proj_inl (hij : i ≠ j) {Y D D' : BimoduleComplex k n}
    (g : TwistMap (Bfun i j Y) D) (r : Retract (Fh i j D) D')
    (G : TwistMap (Bfun i j (Y.shift 2 (-1))) D')
    (hG : ∀ y, G.toFun y =
      r.proj (twist.inl (-(Bfun.map i j (shiftHom g.toFun 1 (-1)) (kap i j Y y)))))
    (z : (Bfun i j (Y.shift 2 (-1))).carrier) :
    (stepRetract hij g r G hG).proj
        (twist.inl (Bfun.map i j (shiftHom twist.inl 1 (-1)) (kap i j Y z))) =
      twist.inl z := by
  refine twist.ext ?_ ?_
  · exact rhoLin_kapLin Y z
  · change r.proj ((0 : (Fh i j D).carrier) +
      (Fh.twistMap i j g).toFun ((absorb i j Y hij).h ((absorb i j Y hij).incl z))) = 0
    rw [(absorb i j Y hij).h_incl, map_zero, add_zero, map_zero]

section Identities

variable (Y : BimoduleComplex k n)

/-- The multiplication `B ⊗ Y → Y`, applied to the two components of the surviving summand
of `B ⊗ B ⊗ Y`, is the operator `x_i ⊗ 1 - 1 ⊗ x_i`. -/
theorem prodMap_mul_kapLin (y : Y.carrier × Y.carrier) :
    ((LinearMap.fst k Y.carrier Y.carrier + Y.xl i ∘ₗ LinearMap.snd k Y.carrier Y.carrier).prodMap
        (LinearMap.fst k Y.carrier Y.carrier + Y.xl i ∘ₗ LinearMap.snd k Y.carrier Y.carrier))
      (kapLin i j Y y) = bfunOp i j Y y := by
  obtain ⟨y0, y1⟩ := y
  refine Prod.ext ?_ ?_
  all_goals
    simp [kapLin, bfunOp]
    simp only [xl_eq_smul]
    module

/-- The map `-(x_i ⊗ 1 - 1 ⊗ x_i)`, applied to the two components of the surviving summand of
`B ⊗ B ⊗ Y`, is the surviving summand of `x_i ⊗ 1 - 1 ⊗ x_j`. -/
theorem prodMap_neg_bfunOp_kapLin (y : Y.carrier × Y.carrier) :
    ((-bfunOp i j Y).prodMap (-bfunOp i j Y)) (kapLin i j Y y) =
      kapLin i j Y (upsOp i j Y y) := by
  obtain ⟨y0, y1⟩ := y
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  all_goals
    simp [kapLin, bfunOp, upsOp]
    simp only [xl_eq_smul]
    module

/-- The map `-(x_i ⊗ 1 - 1 ⊗ x_j)`, applied to the two components of the surviving summand of
`B ⊗ B ⊗ Y`, is the surviving summand of `x_i ⊗ 1 - 1 ⊗ x_i`. -/
theorem prodMap_neg_upsOp_kapLin (y : Y.carrier × Y.carrier) :
    ((-upsOp i j Y).prodMap (-upsOp i j Y)) (kapLin i j Y y) =
      kapLin i j Y (bfunOp i j Y y) := by
  obtain ⟨y0, y1⟩ := y
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  all_goals
    simp [kapLin, bfunOp, upsOp]
    simp only [xl_eq_smul]
    module

/-- The map between consecutive terms of the minimal complex, applied to the two components of
the surviving summand of `B ⊗ B ⊗ Y`, is the surviving summand of the next map. -/
theorem prodMap_epsMap_kapLin (par : Bool) (y : Y.carrier × Y.carrier) :
    -(((epsMap i j Y par).toFun.prodMap (epsMap i j Y par).toFun) (kapLin i j Y y)) =
      kapLin i j Y ((epsMap i j (Y.shift 2 (-1)) (!par)).toFun y) := by
  cases par
  · change -(((-upsOp i j Y).prodMap (-upsOp i j Y)) (kapLin i j Y y)) =
      kapLin i j Y ((-bfunOp i j Y) y)
    rw [prodMap_neg_upsOp_kapLin, LinearMap.neg_apply, map_neg]
  · change -(((-bfunOp i j Y).prodMap (-bfunOp i j Y)) (kapLin i j Y y)) =
      kapLin i j Y ((-upsOp i j Y) y)
    rw [prodMap_neg_bfunOp_kapLin, LinearMap.neg_apply, map_neg]

end Identities

/-- The map between consecutive terms of the minimal complex, applied to the surviving summand
of `B ⊗ B ⊗ Y`, is the surviving summand of the next map, up to sign. -/
theorem map_epsMap_kap (Y : BimoduleComplex k n) (par : Bool)
    (m : (Bfun i j ((Y.shift 2 (-1)).shift 2 (-1))).carrier) :
    Bfun.map i j (shiftHom (epsMap i j Y par).toFun 1 (-1)) (kap i j (Y.shift 2 (-1)) m) =
      -(kap i j Y ((epsMap i j (Y.shift 2 (-1)) (!par)).toFun m)) :=
  neg_eq_iff_eq_neg.mp (prodMap_epsMap_kapLin Y par m)

/-- The projection of one step of the induction is compatible with the map from the next
bimodule: the map of the next step, read on the surviving summand, is the next map of the
minimal complex. -/
theorem stepRetract_compat (hij : i ≠ j) {Y D D' : BimoduleComplex k n}
    (g : TwistMap (Bfun i j Y) D) (r : Retract (Fh i j D) D')
    (G : TwistMap (Bfun i j (Y.shift 2 (-1))) D')
    (hG : ∀ y, G.toFun y =
      r.proj (twist.inl (-(Bfun.map i j (shiftHom g.toFun 1 (-1)) (kap i j Y y)))))
    (par : Bool) (G' : TwistMap (Bfun i j (Y.shift 2 (-1))) (twist (Bfun i j Y) D g))
    (hG' : ∀ u, G'.toFun u = twist.inl ((epsMap i j Y par).toFun u))
    (m : (Bfun i j ((Y.shift 2 (-1)).shift 2 (-1))).carrier) :
    (stepRetract hij g r G hG).proj (twist.inl
        (-(Bfun.map i j (shiftHom G'.toFun 1 (-1)) (kap i j (Y.shift 2 (-1)) m)))) =
      twist.inl ((epsMap i j (Y.shift 2 (-1)) (!par)).toFun m) := by
  have h1 : Bfun.map i j (shiftHom G'.toFun 1 (-1)) (kap i j (Y.shift 2 (-1)) m) =
      Bfun.map i j (shiftHom twist.inl 1 (-1))
        (Bfun.map i j (shiftHom (epsMap i j Y par).toFun 1 (-1))
          (kap i j (Y.shift 2 (-1)) m)) := by
    refine Bfun.ext ?_ ?_
    · rw [Bfun.fst_map, Bfun.fst_map, Bfun.fst_map]
      exact hG' _
    · rw [Bfun.snd_map, Bfun.snd_map, Bfun.snd_map]
      exact hG' _
  rw [h1, map_epsMap_kap, map_neg (Bfun.map i j (shiftHom twist.inl 1 (-1))), neg_neg]
  exact stepRetract_proj_inl hij g r G hG _

section Induction

/-- The compatibility of a retraction of `F(σ) ⊗ D` onto the complex of a stage with the map
from the next bimodule. -/
def Tower.Compat (T : Tower k i j) (r : Retract (Fh i j T.D) T.total) : Prop :=
  ∀ m, T.nextMap.toFun m =
    r.proj (twist.inl (-(Bfun.map i j (shiftHom T.g.toFun 1 (-1)) (kap i j T.Y m))))

/-- The retraction of the tensor product of the complex of a stage with a crossing onto the
complex of the next stage. -/
def Tower.stepRetract (hij : i ≠ j) (T : Tower k i j) (r : Retract (Fh i j T.D) T.total)
    (hr : T.Compat r) : Retract (Fh i j T.total) T.next.total :=
  BimoduleComplex.stepRetract hij T.g r T.nextMap hr

/-- The retraction onto the complex of the next stage is compatible with the map from the next
bimodule. -/
theorem Tower.compat_stepRetract (hij : i ≠ j) (T : Tower k i j)
    (r : Retract (Fh i j T.D) T.total) (hr : T.Compat r) :
    T.next.Compat (T.stepRetract hij r hr) := fun m =>
  (stepRetract_compat hij T.g r T.nextMap hr T.par T.nextMap (fun _ => rfl) m).symm

/-- The identity retraction of the first stage is compatible with the map from the next
bimodule. -/
theorem Tower.compat_base (X : BimoduleComplex k n) :
    (Tower.base i j X).Compat (Retract.refl (Fh i j X)) := by
  intro m
  refine congrArg twist.inl ?_
  exact (congrArg Neg.neg (prodMap_mul_kapLin (i := i) (j := j) (X.shift 1 (-1)) m)).symm

/-- Every stage of the minimal complex carries a compatible retraction of `F(σ) ⊗ D` onto its
complex. -/
theorem minimalTower_retract (hij : i ≠ j) (X : BimoduleComplex k n) (m : ℕ) :
    ∃ r : Retract (Fh i j (minimalTower i j X m).D) (minimalTower i j X m).total,
      (minimalTower i j X m).Compat r := by
  induction m with
  | zero => exact ⟨Retract.refl (Fh i j X), Tower.compat_base X⟩
  | succ m ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨(minimalTower i j X m).stepRetract hij r hr,
      (minimalTower i j X m).compat_stepRetract hij r hr⟩

/-- Tensoring the minimal complex of `σ^(m+1)` with one more crossing gives the minimal complex
of `σ^(m+2)`, up to homotopy equivalence. -/
theorem Fh_minimalTower (hij : i ≠ j) (X : BimoduleComplex k n) (m : ℕ) :
    HtpyEquiv (Fh i j (minimalTower i j X m).total) (minimalTower i j X (m + 1)).total := by
  obtain ⟨r, hr⟩ := minimalTower_retract hij X m
  exact ((minimalTower i j X m).stepRetract hij r hr).htpyEquiv

end Induction

end Step

end BimoduleComplex

open BimoduleComplex

/-- Tensoring the complex `B_i(-1) → R` of a positive crossing, in the normalisation of
Hogancamp and Mellit, with a complex `X` gives the explicit model `Fh lo hi X`. -/
theorem positiveHM_tensor (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (X : BimoduleComplex k n) :
    HtpyEquiv ((positiveHM k n i).tensor X) (Fh (lo n i) (hi n i) X) :=
  (((positiveEH_shift k n i).symm.tensor (HtpyEquiv.refl X)).trans
    ⟨HtpyData.shiftTensor (positiveEH k n i) X 1 (-1)⟩).trans
    (((positiveEH_tensor k n i X).shift 1 (-1)).trans (HtpyEquiv.shift_Fp (lo n i) (hi n i) X))

/-- The Rouquier complex of the braid word `σ_i^(m+1)`, in the normalisation of Hogancamp and
Mellit, is homotopy equivalent to the minimal complex `B → B → ⋯ → B → R` with `m + 1` copies
of the Soergel bimodule `B = R ⊗_{R^s} R`. -/
theorem rouquierHM_replicate_htpyEquiv (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (m : ℕ) :
    HtpyEquiv (rouquierHM k n (List.replicate (m + 1) (i, true)))
      (minimalTower (lo n i) (hi n i) (regular k n) m).total := by
  induction m with
  | zero =>
    exact ((HtpyEquiv.refl (positiveHM k n i)).tensor (HtpyEquiv.refl (regular k n))).trans
      (positiveHM_tensor k n i (regular k n))
  | succ m ih =>
    exact (((HtpyEquiv.refl (positiveHM k n i)).tensor ih).trans
      (positiveHM_tensor k n i _)).trans (Fh_minimalTower (lo_ne_hi n i) (regular k n) m)

end Soergel
