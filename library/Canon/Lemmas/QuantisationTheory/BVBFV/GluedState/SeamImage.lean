/-
The Hamiltonian vector field of the form of a seam in residual coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Frame
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.ImageFrame

/-!
# The image of the lines under the form of a seam

The vector whose pairing is the form of the seam on a given vector depends linearly on it: in
coordinates it is the differential of the form.  It kills the image of an identification and has
square zero.  In the frame of a fibre integral the images of the lines are `q f` modulo the image
and the lines, so the Gaussian factor has no phase and no determinant in the frame made of the
lines and their images.

## Main definitions

* `QuantisationTheory.BVBFV.GluedState.seamImage`: the map.
* `QuantisationTheory.BVBFV.GluedState.imageFactor`: the Gaussian factor in the frame of images.

## Main results

* `QuantisationTheory.BVBFV.GluedState.seamImage_componentCoordinates`: it is the differential.
* `QuantisationTheory.BVBFV.GluedState.seamImage_seamImage`: it has square zero.
* `QuantisationTheory.BVBFV.GluedState.gaussianFactor_eq_imageFactor`: the factor.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedState

/-- The Gaussian factor of lines, read in the frame made of them and their images. -/
def imageFactor {m : ℕ} (de : Fin m → ℤ) (B : ℝ) : LaurentSeries ℂ :=
  HahnSeries.single
    (((Fintype.card {r // Even (de r)} / 2 : ℕ) : ℤ) - (Fintype.card {r // Odd (de r)} / 2 : ℕ))
    (((2 * Real.pi : ℝ) : ℂ) ^ ((Fintype.card {r // Even (de r)} : ℂ) / 2) *
      Complex.I ^ (Fintype.card {r // Odd (de r)} / 2) * (Real.sqrt B : ℂ))

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) {c : ResidualBases gf}
  (ι : Type) [Fintype ι]

/-- The vector whose pairing is the form of the seam on `v`. -/
def seamImage : (Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ) →ₗ[ℝ]
    Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ where
  toFun v y := koszulSign ℝ 1
      (1 + (n : ℤ) * (1 - ((Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg y.2.2 : ℕ) : ℤ))) *
    ∑ y', v y' * seamMatrix G c₁ c₂ y' (!y.1, y.2)
  map_add' u v := funext fun y => by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' r v := funext fun y => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
    ring

variable {c₁ c₂ ι}

/-- The pairing of the image is the form. -/
theorem coordinatePairing_seamImage (v u : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ) :
    coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (seamImage G c₁ c₂ ι v) u =
      Matrix.toBilin' (Matrix.of (seamMatrix G c₁ c₂)) v u := by
  simp only [Matrix.toBilin'_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : koszulSign ℝ 1
        (1 + (n : ℤ) * (1 - ((Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg s : ℕ) : ℤ))) *
      koszulSign ℝ 1
        (1 + (n : ℤ) * (1 - ((Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg s : ℕ) : ℤ))) = 1 :=
    coordinateSign_mul_self n _
  simp only [seamImage, LinearMap.coe_mk, AddHom.coe_mk, Bool.not_true, Bool.not_false]
  linear_combination (u (true, i, s) * (∑ y', v y' * seamMatrix G c₁ c₂ y' (true, i, s)) +
    u (false, i, s) * (∑ y', v y' * seamMatrix G c₁ c₂ y' (false, i, s))) * hs

/-- The image has one degree less. -/
theorem seamImage_eq_zero_of_degree {g : ℤ}
    {v : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ}
    (hv : ∀ y, coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ g → v y = 0)
    (y : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res))
    (hy : coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ g - 1) :
    seamImage G c₁ c₂ ι v y = 0 := by
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y' _ => ?_)
  by_cases hy' : coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y' = g
  · rw [seamMatrix_eq_zero_of_degree G c₁ c₂, mul_zero]
    rw [hy']
    obtain ⟨_ | _, i, s⟩ := y <;>
      simp only [coordinateDegree, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        if_true, if_false] at hy ⊢ <;> omega
  · rw [hv y' hy', zero_mul]

variable {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}

/-- The image of an identification is killed. -/
theorem seamImage_identificationMatrix (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    (x : Bool × ι × c.gaugeData.Res) :
    seamImage G c₁ c₂ ι (identificationMatrix c₁ c₂ c ι Φ x) = 0 :=
  funext fun y => mul_eq_zero_of_right _
    (sum_seamMatrix_identificationMatrix G hb₁ hb₂ hΦ x (!y.1, y.2)).1

/-- The pairing sees every coordinate. -/
theorem eq_of_coordinatePairing_eq
    {v w : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ}
    (h : ∀ y, coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) v (Pi.single y 1) =
      coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) w (Pi.single y 1)) :
    v = w := by
  funext y
  have key : ∀ u : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ,
      coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) u
          (Pi.single (!y.1, y.2) 1) =
        koszulSign ℝ 1
            (1 + (n : ℤ) * (1 - ((Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg y.2.2 : ℕ) : ℤ))) * u y := by
    intro u
    obtain ⟨_ | _, i, s⟩ := y <;>
      (simp only [coordinatePairing, Bool.not_true, Bool.not_false]
       rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun t _ => by
         simp [hj]) (by simp), Finset.sum_eq_single s (fun t _ ht => by
         simp [ht]) (by simp)]
       simp)
  have e := h (!y.1, y.2)
  rw [key, key] at e
  refine mul_left_cancel₀ (fun h0 => ?_) e
  have h1 := coordinateSign_mul_self n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg y.2.2)
  simp [h0] at h1

/-- **The image is the differential of the form of the seam.** -/
theorem seamImage_componentCoordinates (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) {D : ∀ g k, PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ k}
    (hD : ∀ g h v w, pairForm b₁ b₂ (g - 1) h (D g (g - 1) v) w = G.seamBilin g h v w)
    (i : ι) {g : ℤ} (v : PairResidual P₁ P₂ g) :
    seamImage G c₁ c₂ ι (componentCoordinates b₁ b₂ i g v) =
      componentCoordinates b₁ b₂ i (g - 1) (D g (g - 1) v) := by
  refine eq_of_coordinatePairing_eq fun y => ?_
  rw [coordinatePairing_seamImage, ← componentCoordinates_pairVector hb₁ hb₂ y.2.1 (y.1, y.2.2),
    coordinatePairing_componentCoordinates hb₁ hb₂, hD, Matrix.toBilin'_apply]
  refine Eq.trans (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_)
    (sum_componentCoordinates hb₁ hb₂ G.seamBilin i v y.2.1 _)
  rw [Matrix.of_apply, seamMatrix]
  ring

/-- **The image has square zero.** -/
theorem seamImage_seamImage (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    {D : ∀ g k, PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ k}
    (hD : ∀ g h v w, pairForm b₁ b₂ (g - 1) h (D g (g - 1) v) w = G.seamBilin g h v w)
    (hsq : ∀ g k l v, D k l (D g k v) = 0)
    (v : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ) :
    seamImage G c₁ c₂ ι (seamImage G c₁ c₂ ι v) = 0 := by
  have h : (seamImage G c₁ c₂ ι).comp (seamImage G c₁ c₂ ι) = 0 :=
    (Pi.basisFun ℝ _).ext fun y => by
      rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.zero_apply,
        ← componentCoordinates_pairVector hb₁ hb₂ y.2.1 (y.1, y.2.2),
        seamImage_componentCoordinates G hb₁ hb₂ hD, seamImage_componentCoordinates G hb₁ hb₂ hD,
        hsq, map_zero]
  exact LinearMap.congr_fun h v

variable {m : ℕ} {de : Fin m → ℤ} {e f : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ}
  {σ : (Bool × ι × c.gaugeData.Res) ⊕ Fin m ⊕ Fin m ≃
    Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)} {q : Matrix (Fin m) (Fin m) ℝ}

/-- **The Gaussian factor of the frame of a fibre integral is its factor in the frame of the
images.** -/
theorem gaussianFactor_eq_imageFactor (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    (hdeg : ∀ r y, (coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ de r →
        e r y = 0) ∧
      (coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ -1 - de r → f r y = 0))
    (horth : ∀ r x, coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (e r)
      (identificationMatrix c₁ c₂ c ι Φ x) = 0)
    (hdual : ∀ r s,
      coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (e r) (e s) = 0 ∧
      coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (e r) (f s) =
        if r = s then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range (identificationMatrix c₁ c₂ c ι Φ) ∪ Set.range e ∪
      Set.range f) = ⊤)
    (hσ : ∀ x, Even (coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (σ x)) ↔
      Even (frameDegree c.gaugeData.deg de x))
    (hsymm : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0))
    (hdet : q.det ≠ 0)
    (hq : ∀ r s, q r s = Matrix.toBilin' (Matrix.of (seamMatrix G c₁ c₂)) (e r) (e s)) :
    ⊤ ≤ Submodule.span ℝ (Set.range
        (imageFrame (identificationMatrix c₁ c₂ c ι Φ) (seamImage G c₁ c₂ ι) e)) ∧
      (∀ t, Even (coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (σ t)) ↔
        Even (imageDegree (coordinateDegree c.gaugeData.deg) de t)) ∧
      gaussianFactor de q (frameBerezinian c.gaugeData.deg de σ
          (identificationMatrix c₁ c₂ c ι Φ) e f) =
        imageFactor de (parityBerezinian (imageDegree (coordinateDegree c.gaugeData.deg) de)
          (Matrix.of fun t t' => imageFrame (identificationMatrix c₁ c₂ c ι Φ)
            (seamImage G c₁ c₂ ι) e t (σ t'))) := by
  set deg := Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg
  set M := identificationMatrix c₁ c₂ c ι Φ with hMdef
  set S := seamImage G c₁ c₂ ι with hSdef
  have hpar : ∀ t : (Bool × ι × c.gaugeData.Res) ⊕ Fin m ⊕ Fin m, Even (frameDegree c.gaugeData.deg de t) ↔
      Even (imageDegree (coordinateDegree c.gaugeData.deg) de t) := by
    rintro (x | r | r) <;> simp [frameDegree, imageDegree, parity_simps]
  have hMdeg : ∀ x y, coordinateDegree deg y ≠ coordinateDegree c.gaugeData.deg x → M x y = 0 :=
    fun x y h => by
      rw [hMdef, identificationMatrix_eq hb₁ hb₂ hΦ]
      exact componentCoordinates_eq_zero hb₁ hb₂ _ _ y
        (by rwa [← c.coordinateVector_degree x.2.1])
  let R := Sum.elim M (Sum.elim e f)
  let B := basisOfTopLeSpanOfCardEqFinrank R (by
    rw [Set.Sum.elim_range, Set.Sum.elim_range, ← Set.union_assoc, hspan]) (by
    rw [finrank_fintype_fun_eq_card, Fintype.card_congr σ])
  have hB : ⇑B = R := coe_basisOfTopLeSpanOfCardEqFinrank _ _ _
  have hBdeg : ∀ t y, coordinateDegree deg y ≠ frameDegree c.gaugeData.deg de t → B t y = 0 := by
    rintro (x | r | r) y hy <;> rw [hB]
    exacts [hMdeg x y hy, (hdeg r y).1 hy, (hdeg r y).2 hy]
  -- the images in the frame
  let K : Matrix ((Bool × ι × c.gaugeData.Res) ⊕ Fin m ⊕ Fin m)
      ((Bool × ι × c.gaugeData.Res) ⊕ Fin m ⊕ Fin m) ℝ :=
    Matrix.of fun t u => B.repr (imageFrame M S e t) u
  have hKM : ∀ x u, K (Sum.inl x) u = (1 : Matrix _ _ ℝ) (Sum.inl x) u := fun x u => by
    show B.repr (M x) u = _
    rw [show M x = B (Sum.inl x) by rw [hB]; rfl, Basis.repr_self, Finsupp.single_apply,
      Matrix.one_apply]
  have hKe : ∀ r u, K (Sum.inr (Sum.inl r)) u =
      (1 : Matrix _ _ ℝ) (Sum.inr (Sum.inl r)) u := fun r u => by
    show B.repr (e r) u = _
    rw [show e r = B (Sum.inr (Sum.inl r)) by rw [hB]; rfl, Basis.repr_self,
      Finsupp.single_apply, Matrix.one_apply]
  have hKq : ∀ r s, K (Sum.inr (Sum.inr r)) (Sum.inr (Sum.inr s)) = q r s := fun r s => by
    have h := congrArg (fun v => pairingForm deg n (e s) v) (B.sum_repr (S (e r)))
    simp only [map_add, map_sum, map_smul, smul_eq_mul, Fintype.sum_sum_type, hB, R, Sum.elim_inl,
      Sum.elim_inr, show ∀ x, pairingForm deg n (e s) (M x) = 0 from fun x => horth s x,
      show ∀ t, pairingForm deg n (e s) (e t) = 0 from fun t => (hdual s t).1,
      show ∀ t, pairingForm deg n (e s) (f t) = if s = t then 1 else 0 from
        fun t => (hdual s t).2, mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    refine h.trans ((coordinatePairing_symm deg _ _).trans ?_)
    rw [hSdef, coordinatePairing_seamImage, hq]
  have hKdeg : ∀ t u, K t u ≠ 0 → (Even (imageDegree (coordinateDegree c.gaugeData.deg) de t) ↔
      Even (imageDegree (coordinateDegree c.gaugeData.deg) de u)) := fun t u h => by
    rw [← hpar u, show frameDegree c.gaugeData.deg de u =
        imageDegree (coordinateDegree c.gaugeData.deg) de t from
      by_contra fun hne => h (repr_eq_zero_of_degree B hBdeg (fun y hy => by
        rcases t with x | r | r
        exacts [hMdeg x y hy, (hdeg r y).1 hy,
          seamImage_eq_zero_of_degree G (fun y => (hdeg r y).1) y hy]) hne)]
  have hblock : ∀ (Q : ℤ → Prop) [DecidablePred Q],
      (K.submatrix
          (fun x : {x // Q (imageDegree (coordinateDegree c.gaugeData.deg) de x)} => x.1)
          (fun x => x.1)).det =
        (q.submatrix (fun a : {a // Q (de a - 1)} => a.1) (fun a => a.1)).det := by
    intro Q _
    rw [det_part_lowerTriangular
        (fun t => Q (imageDegree (coordinateDegree c.gaugeData.deg) de t)) K
        (fun x b => by rw [hKM, Matrix.one_apply, if_neg (by simp)])]
    rw [show (K.submatrix
        (fun a : {a // Q (imageDegree (coordinateDegree c.gaugeData.deg) de (Sum.inl a))} =>
          Sum.inl a.1) fun a => Sum.inl a.1).det = 1 from
      det_part_one (fun a => Q (imageDegree (coordinateDegree c.gaugeData.deg) de (Sum.inl a)))
        (G := K.submatrix Sum.inl Sum.inl) (Matrix.ext fun x x' => by
          simp [hKM, Matrix.one_apply]), one_mul]
    refine (det_part_lowerTriangular
      (fun b => Q (imageDegree (coordinateDegree c.gaugeData.deg) de (Sum.inr b)))
      (K.submatrix Sum.inr Sum.inr) fun r s => by simp [hKe]).trans ?_
    refine Eq.trans (congrArg₂ (· * ·)
      (det_part_one (fun a => Q (imageDegree (coordinateDegree c.gaugeData.deg) de
          (Sum.inr (Sum.inl a))))
        (G := (K.submatrix Sum.inr Sum.inr).submatrix Sum.inl Sum.inl)
        (Matrix.ext fun x x' => by simp [hKe, Matrix.one_apply]))
      (congrArg Matrix.det (Matrix.ext fun r s => hKq r.1 s.1))) (one_mul _)
  have hswap : ∀ (p p' : Fin m → Prop) [DecidablePred p] [DecidablePred p'],
      (∀ a, p a ↔ p' a) →
        (q.submatrix (fun a : {a // p a} => a.1) (fun a => a.1)).det =
          (q.submatrix (fun a : {a // p' a} => a.1) (fun a => a.1)).det := fun p p' _ _ h =>
    Matrix.det_submatrix_equiv_self (Equiv.subtypeEquivRight h)
      (q.submatrix (fun a : {a // p' a} => a.1) (fun a => a.1))
  refine ⟨?_, fun t => (hσ t).trans (hpar t), ?_⟩
  · have hKdet : K.det ≠ 0 := by
      rw [det_eq_mul_parity (imageDegree (coordinateDegree c.gaugeData.deg) de) K
          fun t u h => by_contra fun hne => h (hKdeg t u hne),
        hblock Even, hblock Odd,
        hswap (fun a => Even (de a - 1)) (fun a => Odd (de a)) (fun a => by simp [parity_simps]),
        hswap (fun a => Odd (de a - 1)) (fun a => Even (de a)) (fun a => by simp [parity_simps])]
      rw [mul_comm, ← det_eq_mul_parity de q fun r s hrs => (hsymm r s).2 fun h0 => hrs (by
        rw [show de s = -de r by omega, even_neg])]
      exact hdet
    have h : IsUnit (B.det (imageFrame M S e)) := by
      rw [Basis.det_apply, show B.toMatrix (imageFrame M S e) = K.transpose from rfl,
        Matrix.det_transpose]
      exact hKdet.isUnit
    exact ((B.is_basis_iff_det).2 h).2.ge
  · let N : Matrix ((Bool × ι × c.gaugeData.Res) ⊕ Fin m ⊕ Fin m)
        ((Bool × ι × c.gaugeData.Res) ⊕ Fin m ⊕ Fin m) ℝ := Matrix.of fun t t' => R t (σ t')
    have hprod : (Matrix.of fun t t' => imageFrame M S e t (σ t')) = K * N := by
      ext t t'
      have h := congrFun (B.sum_repr (imageFrame M S e t)) (σ t')
      rw [Matrix.of_apply, ← h]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hB, Matrix.mul_apply]
      rfl
    rw [hprod, parityBerezinian_mul hKdeg, show parityBerezinian
        (imageDegree (coordinateDegree c.gaugeData.deg) de) N =
          frameBerezinian c.gaugeData.deg de σ M e f from
        (parityBerezinian_congr (fun t => (hpar t).symm) N).trans
          (parityBerezinian_eq_frameBerezinian de σ M e f),
      parityBerezinian, hblock Even, hblock Odd,
      hswap (fun a => Even (de a - 1)) (fun a => Odd (de a)) (fun a => by simp [parity_simps]),
      hswap (fun a => Odd (de a - 1)) (fun a => Even (de a)) (fun a => by simp [parity_simps])]
    have hsig : (q.submatrix (fun r : {r // Even (de r)} => r.1) (fun r => r.1)).signature = 0 := by
      obtain ⟨hdetE, T, hT⟩ := exists_neg_evenBlock_eq_congr
        (S := Matrix.of (seamMatrix G c₁ c₂ (ι := ι))) (d := coordinateDegree deg) (de := de)
        (e := e) (q := q)
        (ε := fun y : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) => if y.1 then -1 else 1)
        (fun y y' h => seamMatrix_eq_zero_of_degree G c₁ c₂ h) (fun y y' h => by
          rw [Matrix.of_apply, Matrix.of_apply, seamMatrix_symm G c₁ c₂ y y', koszulSign,
            Int.negOnePow_even _ (h.mul_right _)]
          simp) (fun y y' => by
          by_cases hk : y.1 = y'.1
          · simp [Matrix.of_apply, seamMatrix_eq_zero_of_kind G c₁ c₂ hk]
          · have hk' : (if y.1 then (-1 : ℝ) else 1) * (if y'.1 then -1 else 1) = -1 := by
              revert hk
              cases y.1 <;> cases y'.1 <;> simp
            rw [hk', neg_one_mul])
        (fun r y => (hdeg r y).1) hq hdet fun v hv w =>
          seamMatrix_radical G hb₁ hb₂ hΦ horth hdual hspan hq hdet hv w
      have hsymmE : (q.submatrix (fun r : {r // Even (de r)} => r.1) (fun r => r.1)).IsSymm :=
        Matrix.IsSymm.ext fun r s => by
          show q s.1 r.1 = q r.1 s.1
          rw [(hsymm s.1 r.1).1, koszulSign, Int.negOnePow_even _ (s.2.mul_right _)]
          simp
      have hT0 : T.transpose.det ≠ 0 := fun h0 => by
        have h1 := congrArg Matrix.det hT
        rw [Matrix.det_neg, Matrix.det_mul, h0, mul_zero, mul_eq_zero] at h1
        exact hdetE (h1.resolve_left (pow_ne_zero _ (by norm_num)))
      have h := _root_.BVBFV.signature_congr hsymmE hT0
      rw [Matrix.transpose_transpose, ← hT, Matrix.signature_neg] at h
      omega
    rw [gaussianFactor, imageFactor, gaussianNormalisation, hsig, Real.sqrt_mul
      (div_nonneg (abs_nonneg _) (abs_nonneg _)), Real.sqrt_div (abs_nonneg _)]
    refine congrArg _ ?_
    push_cast
    simp only [mul_one, div_one, mul_zero, Complex.exp_zero]
    ring

end QuantisationTheory.BVBFV.GluedState

end
