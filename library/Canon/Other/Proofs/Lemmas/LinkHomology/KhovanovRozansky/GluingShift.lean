import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Gluing
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CubeMorphism

/-!
# Gluing shifted factorizations

The shift `⟨p⟩{q}` of factorizations up to homotopy commutes with gluing in either argument. In
the second argument the underlying map is the identity; in the first it is the sign of the parity
of the second factor, `p` times.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization

namespace MatrixFactorization

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ}

variable (n w) in
/-- The shift `⟨p⟩{q}` on factorizations up to homotopy. -/
def quotientShift (p : ZMod 2) (q : ℤ) :
    CategoryTheory.Quotient (homotopic n w) ⥤ CategoryTheory.Quotient (homotopic n w) :=
  CategoryTheory.Quotient.lift _
    { obj := fun M => (CategoryTheory.Quotient.functor _).obj (M.shift p q)
      map := fun f => (CategoryTheory.Quotient.functor _).map (shiftHom f rfl rfl)
      map_id := fun M =>
        (congrArg (CategoryTheory.Quotient.functor _).map
          (hom_ext rfl : shiftHom (𝟙 M) (p := p) (q := q) rfl rfl = 𝟙 (M.shift p q))).trans
          ((CategoryTheory.Quotient.functor _).map_id _)
      map_comp := fun f g =>
        (congrArg (CategoryTheory.Quotient.functor _).map
          (hom_ext rfl : shiftHom (f ≫ g) (p := p) (q := q) rfl rfl =
            shiftHom f rfl rfl ≫ shiftHom g rfl rfl)).trans
          ((CategoryTheory.Quotient.functor _).map_comp _ _) }
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (homotopic_shiftHom h rfl rfl)

instance (p : ZMod 2) (q : ℤ) : (quotientShift n w p q).Additive where
  map_add {X Y f g} := by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective g
    rfl

variable (n w) in
/-- On `hmf_w` the shift is that of factorizations up to homotopy. -/
def shiftFunctorCompι (p : ZMod 2) (q : ℤ) :
    shiftFunctor n w p q ⋙ ObjectProperty.ι _ ≅ ObjectProperty.ι _ ⋙ quotientShift n w p q :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {X Y} f => by
    obtain ⟨f⟩ := f
    obtain ⟨g, rfl⟩ := Quot.exists_rep f
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The sign of the parity of a shift. -/
lemma parityTwist_shift (M : MatrixFactorization n w) (p : ZMod 2) (q : ℤ) (v : M.Carrier) :
    (M.shift p q).parityTwist v = (-1 : MvPolynomial σ ℚ) ^ p.val • M.parityTwist v := by
  refine M.basis.repr.injective (Finsupp.ext fun i => ?_)
  refine ((M.shift p q).repr_parityTwist v i).trans ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, M.repr_parityTwist, ← mul_assoc, ← pow_add]
  show (-1) ^ (M.parity i + p).val * M.basis.repr v i = _
  congr 1
  rw [neg_one_pow_eq_pow_mod_two (p.val + _), ZMod.val_add, add_comm (M.parity i).val,
    neg_one_pow_eq_pow_mod_two]

/-- The differential of a shift is the differential with the sign of the shift. -/
lemma shift_differential_apply (M : MatrixFactorization n w) (p : ZMod 2) (q : ℤ) (v : M.Carrier) :
    (M.shift p q).differential v = (-1 : MvPolynomial σ ℚ) ^ p.val • M.differential v := by
  rw [shift_differential]
  obtain rfl | rfl : p = 0 ∨ p = 1 := (by decide : ∀ p : ZMod 2, p = 0 ∨ p = 1) p
  · simp
    rfl
  · simp [ZMod.val_one]
    rfl

/-- The sign of the parity, `p` times. -/
def parityTwistPow (M : MatrixFactorization n w) (p : ZMod 2) :
    M.Carrier →ₗ[MvPolynomial σ ℚ] M.Carrier :=
  if p = 0 then LinearMap.id else M.parityTwist

lemma parityTwistPow_parityTwistPow (M : MatrixFactorization n w) (p : ZMod 2) :
    M.parityTwistPow p ∘ₗ M.parityTwistPow p = LinearMap.id := by
  unfold parityTwistPow
  split
  exacts [LinearMap.id_comp _, parityTwist_parityTwist M]

lemma isHomogeneousMap_parityTwistPow (M : MatrixFactorization n w) (p : ZMod 2) :
    IsHomogeneousMap (M := M.toGradedFreeModule) (N := M.toGradedFreeModule)
      (M.parityTwistPow p) 0 0 := by
  unfold parityTwistPow
  split
  exacts [isHomogeneousMap_id, M.isHomogeneousMap_parityTwist]

lemma parityTwistPow_comp_parityTwist (M : MatrixFactorization n w) (p : ZMod 2) :
    M.parityTwistPow p ∘ₗ M.parityTwist = M.parityTwist ∘ₗ M.parityTwistPow p := by
  unfold parityTwistPow
  split <;> rfl

/-- A map of degree and parity zero commutes with the sign of the parity. -/
lemma parityTwistPow_naturality {M N : MatrixFactorization n w} (f : M ⟶ N) (p : ZMod 2) :
    N.parityTwistPow p ∘ₗ f.1 = f.1 ∘ₗ M.parityTwistPow p := by
  have ht := parityTwist_comp f.2.1
  simp only [ZMod.val_zero, pow_zero, one_smul] at ht
  unfold parityTwistPow
  split
  exacts [rfl, ht]

lemma differential_comp_parityTwistPow (M : MatrixFactorization n w) (p : ZMod 2) :
    M.differential ∘ₗ M.parityTwistPow p =
      (-1 : MvPolynomial σ ℚ) ^ p.val • (M.parityTwistPow p ∘ₗ M.differential) := by
  obtain rfl | rfl : p = 0 ∨ p = 1 := (by decide : ∀ p : ZMod 2, p = 0 ∨ p = 1) p
  · simp [parityTwistPow]
  · rw [ZMod.val_one, pow_one, parityTwistPow, if_neg one_ne_zero,
      parityTwist_comp M.differential_isHomogeneous, ZMod.val_one, pow_one, smul_smul,
      neg_mul_neg, one_mul, one_smul]

end MatrixFactorization

namespace Gluing

variable {n : ℕ} {σ₁ σ₂ ι σ : Type} {w₁ : MvPolynomial σ₁ ℚ} {w₂ : MvPolynomial σ₂ ℚ}
  {w : MvPolynomial σ ℚ} (Φ : Data n ι w₁ w₂ w) (M : MatrixFactorization n w₁)
  (M' : MatrixFactorization n w₂) (p : ZMod 2) (q : ℤ)

lemma subst_neg_one_pow {τ : Type} (f : τ → MvPolynomial ι (MvPolynomial σ ℚ)) (k : ℕ) :
    subst f ((-1) ^ k) = (-1) ^ k := by
  rw [map_pow, map_neg, map_one]

/-- The sign of the parity of the second factor, `p` times, as a map of glued modules. -/
def twistMap : (M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ))
    →ₗ[MvPolynomial ι (MvPolynomial σ ℚ)] (M.Index × M'.Index →₀ MvPolynomial ι
        (MvPolynomial σ ℚ)) :=
  tensorMap Φ.left Φ.right (LinearMap.id : M.Carrier →ₗ[_] M.Carrier) (M'.parityTwistPow p)

lemma twistMap_twistMap : twistMap Φ M M' p ∘ₗ twistMap Φ M M' p = LinearMap.id := by
  rw [twistMap, tensorMap_comp, LinearMap.id_comp, parityTwistPow_parityTwistPow, tensorMap_id]

lemma isHomogeneousMap_twistMap :
    IsHomogeneousMap
      (M := (glue Φ M M').toGradedFreeModule) (N := (glue Φ M M').toGradedFreeModule)
      ((twistMap Φ M M' p).restrictScalars (MvPolynomial σ ℚ)) 0 0 :=
  (isHomogeneousMap_tensorMap Φ.left Φ.right Φ.left_degree Φ.right_degree
    (isHomogeneousMap_id (M := M.toGradedFreeModule))
    (M'.isHomogeneousMap_parityTwistPow p)).congr' (add_zero 0) (add_zero 0)

/-- The differential of the glued shift, on the modules of the factors. -/
def signedDifferential : (M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ))
    →ₗ[MvPolynomial ι (MvPolynomial σ ℚ)] (M.Index × M'.Index →₀ MvPolynomial ι
        (MvPolynomial σ ℚ)) :=
  ((-1 : MvPolynomial ι (MvPolynomial σ ℚ)) ^ p.val) •
      tensorMap Φ.left Φ.right M.differential M'.parityTwist +
    tensorMap Φ.left Φ.right (LinearMap.id : M.Carrier →ₗ[_] M.Carrier) M'.differential

lemma glueDifferential_shift_left (v : M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) :
    glueDifferential Φ (M.shift p q) M' v = signedDifferential Φ M M' p v := by
  have hd : (M.shift p q).differential =
      ((-1 : MvPolynomial σ₁ ℚ) ^ p.val) • M.differential :=
    LinearMap.ext fun u => M.shift_differential_apply p q u
  have key : ∀ d : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] M.Carrier,
      d = ((-1 : MvPolynomial σ₁ ℚ) ^ p.val) • M.differential →
        (tensorMap Φ.left Φ.right d M'.parityTwist +
          tensorMap Φ.left Φ.right (LinearMap.id : M.Carrier →ₗ[_] M.Carrier) M'.differential) v =
          signedDifferential Φ M M' p v := by
    rintro d rfl
    rw [tensorMap_smul_left, subst_neg_one_pow]
    rfl
  exact key _ hd

lemma glueDifferential_shift_right (v : M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) :
    glueDifferential Φ M (M'.shift p q) v =
      ((-1 : MvPolynomial ι (MvPolynomial σ ℚ)) ^ p.val) • glueDifferential Φ M M' v := by
  have hd : (M'.shift p q).differential =
      ((-1 : MvPolynomial σ₂ ℚ) ^ p.val) • M'.differential :=
    LinearMap.ext fun u => M'.shift_differential_apply p q u
  have ht : (M'.shift p q).parityTwist = ((-1 : MvPolynomial σ₂ ℚ) ^ p.val) • M'.parityTwist :=
    LinearMap.ext fun u => M'.parityTwist_shift p q u
  have key : ∀ d e : M'.Carrier →ₗ[MvPolynomial σ₂ ℚ] M'.Carrier,
      d = ((-1 : MvPolynomial σ₂ ℚ) ^ p.val) • M'.differential →
      e = ((-1 : MvPolynomial σ₂ ℚ) ^ p.val) • M'.parityTwist →
        (tensorMap Φ.left Φ.right M.differential e +
          tensorMap Φ.left Φ.right (LinearMap.id : M.Carrier →ₗ[_] M.Carrier) d) v =
          ((-1 : MvPolynomial ι (MvPolynomial σ ℚ)) ^ p.val) • glueDifferential Φ M M' v := by
    rintro d e rfl rfl
    rw [tensorMap_smul_right, tensorMap_smul_right, subst_neg_one_pow, glueDifferential, ← smul_add]
    rfl
  exact key _ _ hd ht

lemma shift_glue_differential (v : M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) :
    ((glue Φ M M').shift p q).differential v =
      ((-1 : MvPolynomial ι (MvPolynomial σ ℚ)) ^ p.val) • glueDifferential Φ M M' v := by
  refine ((glue Φ M M').shift_differential_apply p q v).trans (Finsupp.ext fun x => ?_)
  show (-1 : MvPolynomial σ ℚ) ^ p.val • glueDifferential Φ M M' v x =
    (-1 : MvPolynomial ι (MvPolynomial σ ℚ)) ^ p.val * glueDifferential Φ M M' v x
  rw [smul_eq_C_mul, map_pow, map_neg, map_one]

lemma glueDifferential_twistMap :
    ((-1 : MvPolynomial ι (MvPolynomial σ ℚ)) ^ p.val) • (glueDifferential Φ M M' ∘ₗ
        twistMap Φ M M' p) =
      twistMap Φ M M' p ∘ₗ signedDifferential Φ M M' p := by
  rw [glueDifferential, signedDifferential, twistMap, LinearMap.add_comp, LinearMap.comp_add,
    LinearMap.comp_smul, tensorMap_comp, tensorMap_comp, tensorMap_comp, tensorMap_comp,
    LinearMap.id_comp, LinearMap.id_comp, LinearMap.comp_id, parityTwistPow_comp_parityTwist,
    differential_comp_parityTwistPow, tensorMap_smul_right, subst_neg_one_pow, smul_add,
    smul_smul, ← mul_pow, show (-1 : MvPolynomial ι (MvPolynomial σ ℚ)) * -1 = 1 by ring, one_pow,
    one_smul]

lemma glueDifferential_twistMap_apply
    (v : M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) :
    ((-1 : MvPolynomial ι (MvPolynomial σ ℚ)) ^ p.val) •
        glueDifferential Φ M M' (twistMap Φ M M' p v) =
      twistMap Φ M M' p (signedDifferential Φ M M' p v) := by
  have h := LinearMap.congr_fun (glueDifferential_twistMap Φ M M' p) v
  rwa [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply] at h

lemma signedDifferential_twistMap (v : M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) :
    signedDifferential Φ M M' p (twistMap Φ M M' p v) =
      twistMap Φ M M' p (((-1 : MvPolynomial ι (MvPolynomial σ ℚ)) ^ p.val) •
        glueDifferential Φ M M' v) := by
  have h := LinearMap.congr_fun (glueDifferential_twistMap Φ M M' p) (twistMap Φ M M' p v)
  have ht := fun u => LinearMap.congr_fun (twistMap_twistMap Φ M M' p) u
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply] at h ht
  rw [ht v] at h
  rw [h, ht]

lemma shift_glue_differential_twistMap
    (v : M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) :
    ((glue Φ M M').shift p q).differential (twistMap Φ M M' p v) =
      twistMap Φ M M' p (glueDifferential Φ (M.shift p q) M' v) :=
  (shift_glue_differential Φ M M' p q _).trans
    ((glueDifferential_twistMap_apply Φ M M' p v).trans
      (congrArg (fun u => twistMap Φ M M' p u) (glueDifferential_shift_left Φ M M' p q v).symm))

lemma glueDifferential_shift_twistMap
    (v : M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) :
    glueDifferential Φ (M.shift p q) M' (twistMap Φ M M' p v) =
      twistMap Φ M M' p (((glue Φ M M').shift p q).differential v) :=
  (glueDifferential_shift_left Φ M M' p q _).trans
    ((signedDifferential_twistMap Φ M M' p v).trans
      (congrArg (fun u => twistMap Φ M M' p u) (shift_glue_differential Φ M M' p q v).symm))

lemma glueShiftLeft_source (i : (glue Φ (M.shift p q) M').Index) :
    (glue Φ (M.shift p q) M').parity i = (glue Φ M M').parity i + p ∧
      (glue Φ (M.shift p q) M').degree i = (glue Φ M M').degree i + q := by
  obtain ⟨⟨x, y⟩, e⟩ := i
  exact ⟨add_right_comm (M.parity x) p (M'.parity y),
    show M.degree x + q + M'.degree y + 2 * e.degree =
      M.degree x + M'.degree y + 2 * e.degree + q by ring⟩

lemma glueShiftRight_source (i : (glue Φ M (M'.shift p q)).Index) :
    (glue Φ M (M'.shift p q)).parity i = (glue Φ M M').parity i + p ∧
      (glue Φ M (M'.shift p q)).degree i = (glue Φ M M').degree i + q := by
  obtain ⟨⟨x, y⟩, e⟩ := i
  exact ⟨(add_assoc (M.parity x) (M'.parity y) p).symm,
    show M.degree x + (M'.degree y + q) + 2 * e.degree =
      M.degree x + M'.degree y + 2 * e.degree + q by ring⟩

/-- A shift of the first factor comes out of the glued factorization, up to the sign of the parity
of the second factor. -/
def glueShiftLeft : glue Φ (M.shift p q) M' ≅ (glue Φ M M').shift p q where
  hom := ⟨(twistMap Φ M M' p).restrictScalars (MvPolynomial σ ℚ), fun i j m h => by
      obtain ⟨h₁, h₂⟩ := isHomogeneousMap_twistMap Φ M M' p i j m h
      obtain ⟨a₁, a₂⟩ := glueShiftLeft_source Φ M M' p q i
      refine ⟨?_, ?_⟩
      · show (glue Φ M M').parity j + p = _
        rw [a₁, h₁, add_zero, add_zero]
      · show 2 * (m.degree : ℤ) + ((glue Φ M M').degree j + q) = _
        rw [a₂]
        omega,
    LinearMap.ext fun (v : M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) =>
      shift_glue_differential_twistMap Φ M M' p q v⟩
  inv := ⟨(twistMap Φ M M' p).restrictScalars (MvPolynomial σ ℚ), fun i j m h => by
      obtain ⟨h₁, h₂⟩ := isHomogeneousMap_twistMap Φ M M' p i j m h
      obtain ⟨a₁, a₂⟩ := glueShiftLeft_source Φ M M' p q j
      refine ⟨?_, ?_⟩
      · show _ = (glue Φ M M').parity i + p + 0
        rw [a₁, h₁, add_zero, add_zero]
      · show _ = (glue Φ M M').degree i + q + 0
        rw [a₂]
        omega,
    LinearMap.ext fun (v : M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) =>
      glueDifferential_shift_twistMap Φ M M' p q v⟩
  hom_inv_id := MatrixFactorization.hom_ext
    (LinearMap.ext fun v => LinearMap.congr_fun (twistMap_twistMap Φ M M' p) v)
  inv_hom_id := MatrixFactorization.hom_ext
    (LinearMap.ext fun v => LinearMap.congr_fun (twistMap_twistMap Φ M M' p) v)

/-- A shift of the second factor comes out of the glued factorization. -/
def glueShiftRight : glue Φ M (M'.shift p q) ≅ (glue Φ M M').shift p q where
  hom := ⟨LinearMap.id, fun i j m h => by
      obtain ⟨h₁, h₂⟩ := isHomogeneousMap_id (M := (glue Φ M M').toGradedFreeModule) i j m h
      obtain ⟨a₁, a₂⟩ := glueShiftRight_source Φ M M' p q i
      refine ⟨?_, ?_⟩
      · show (glue Φ M M').parity j + p = _
        rw [a₁, h₁, add_zero, add_zero]
      · show 2 * (m.degree : ℤ) + ((glue Φ M M').degree j + q) = _
        rw [a₂]
        omega,
    LinearMap.ext fun v => (shift_glue_differential Φ M M' p q v).trans
      (glueDifferential_shift_right Φ M M' p q v).symm⟩
  inv := ⟨LinearMap.id, fun i j m h => by
      obtain ⟨h₁, h₂⟩ := isHomogeneousMap_id (M := (glue Φ M M').toGradedFreeModule) i j m h
      obtain ⟨a₁, a₂⟩ := glueShiftRight_source Φ M M' p q j
      refine ⟨?_, ?_⟩
      · show _ = (glue Φ M M').parity i + p + 0
        rw [a₁, h₁, add_zero, add_zero]
      · show _ = (glue Φ M M').degree i + q + 0
        rw [a₂]
        omega,
    LinearMap.ext fun v => (glueDifferential_shift_right Φ M M' p q v).trans
      (shift_glue_differential Φ M M' p q v).symm⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {M M'}

lemma glueShiftLeft_naturality {N : MatrixFactorization n w₁} {N' : MatrixFactorization n w₂}
    (f : M ⟶ N) (g : M' ⟶ N') :
    glueHom Φ (shiftHom f rfl rfl) g ≫ (glueShiftLeft Φ N N' p q).hom =
      (glueShiftLeft Φ M M' p q).hom ≫ shiftHom (glueHom Φ f g) rfl rfl := by
  refine MatrixFactorization.hom_ext (LinearMap.ext fun v => LinearMap.congr_fun (?_ :
    twistMap Φ N N' p ∘ₗ tensorMap Φ.left Φ.right f.1 g.1 =
      tensorMap Φ.left Φ.right f.1 g.1 ∘ₗ twistMap Φ M M' p) v)
  rw [twistMap, twistMap, tensorMap_comp, tensorMap_comp, LinearMap.id_comp, LinearMap.comp_id,
    parityTwistPow_naturality]

lemma glueShiftRight_naturality {N : MatrixFactorization n w₁} {N' : MatrixFactorization n w₂}
    (f : M ⟶ N) (g : M' ⟶ N') :
    glueHom Φ f (shiftHom g rfl rfl) ≫ (glueShiftRight Φ N N' p q).hom =
      (glueShiftRight Φ M M' p q).hom ≫ shiftHom (glueHom Φ f g) rfl rfl :=
  MatrixFactorization.hom_ext rfl

/-- Gluing commutes with the shift of the first factor. -/
def glueFunctorShiftLeft :
    quotientShift n w₁ p q ⋙ glueFunctor Φ ≅
      glueFunctor Φ ⋙ (Functor.whiskeringRight _ _ _).obj (quotientShift n w p q) :=
  NatIso.ofComponents
    (fun M => NatIso.ofComponents
      (fun M' => (CategoryTheory.Quotient.functor _).mapIso (glueShiftLeft Φ M.as M'.as p q))
      fun {X Y} g => by
        obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective g
        refine ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
          ((congrArg (CategoryTheory.Quotient.functor _).map ?_).trans
            ((CategoryTheory.Quotient.functor _).map_comp _ _))
        exact (congrArg (fun f => glueHom Φ f g ≫ _) (MatrixFactorization.hom_ext rfl :
          𝟙 (M.as.shift p q) = shiftHom (𝟙 M.as) rfl rfl)).trans
            (glueShiftLeft_naturality Φ p q (𝟙 M.as) g))
    fun {M N} f => by
      obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
      ext M'
      exact ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
        ((congrArg (CategoryTheory.Quotient.functor _).map
          (glueShiftLeft_naturality Φ p q f (𝟙 M'.as))).trans
            ((CategoryTheory.Quotient.functor _).map_comp _ _))

/-- Gluing commutes with the shift of the second factor. -/
def glueFunctorShiftRight :
    glueFunctor Φ ⋙ (Functor.whiskeringLeft _ _ _).obj (quotientShift n w₂ p q) ≅
      glueFunctor Φ ⋙ (Functor.whiskeringRight _ _ _).obj (quotientShift n w p q) :=
  NatIso.ofComponents
    (fun M => NatIso.ofComponents
      (fun M' => (CategoryTheory.Quotient.functor _).mapIso (glueShiftRight Φ M.as M'.as p q))
      fun {X Y} g => by
        obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective g
        exact ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
          ((congrArg (CategoryTheory.Quotient.functor _).map
            (glueShiftRight_naturality Φ p q (𝟙 M.as) g)).trans
              ((CategoryTheory.Quotient.functor _).map_comp _ _)))
    fun {M N} f => by
      obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
      ext M'
      refine ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
        ((congrArg (CategoryTheory.Quotient.functor _).map ?_).trans
          ((CategoryTheory.Quotient.functor _).map_comp _ _))
      exact (congrArg (fun g => glueHom Φ f g ≫ _) (MatrixFactorization.hom_ext rfl :
        𝟙 (M'.as.shift p q) = shiftHom (𝟙 M'.as) rfl rfl)).trans
          (glueShiftRight_naturality Φ p q f (𝟙 M'.as))

end Gluing

end Canon.LinkHomology.KhovanovRozansky
