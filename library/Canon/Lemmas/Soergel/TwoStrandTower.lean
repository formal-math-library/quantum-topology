import Canon.Lemmas.Soergel.TwoStrandSlices
import Canon.Lemmas.Soergel.Minimal

/-!
# The minimal complexes of the two-strand torus braids

The minimal complex of the braid `σ_1^(m+1)` on two strands is the stage `m` of the tower
`Soergel.BimoduleComplex.minimalTower`, built from the explicit models `Bfun` of the tensor
product with a Soergel bimodule.  This file identifies its terms with the Soergel bimodule
`B = R ⊗_{R^s} R (1)` and computes its triply graded homology over any commutative ring.

* `Soergel.soergelBfunEquiv`: the coordinates of `B_i` in the basis `1 ⊗ 1`, `x_lo ⊗ 1` over the
  right factor, an isomorphism of bimodules with the model `Bfun lo hi R`, under which the
  multiplications by `x_lo ⊗ 1 - 1 ⊗ x_lo` and `x_lo ⊗ 1 - 1 ⊗ x_hi` become the operators
  `bfunOp` and `upsOp`.
* `Soergel.BimoduleComplex.BimodIso`: bijective maps of graded bimodules of a given bidegree.
* `Soergel.TwoStrand.Slices.attach`: attaching one more term `B` to a complex
  `B → ⋯ → B → R`; `Soergel.TwoStrand.towerSlices`: every stage of the tower on two strands is
  such a complex.
* `Soergel.TwoStrand.free_HHH_minimalTower`, `Soergel.TwoStrand.finite_HHH_minimalTower`,
  `Soergel.TwoStrand.finrank_HHH_minimalTower`: the triply graded homology of the stages is
  free of finite rank, with the rank expressed by those of the two crossings and of the
  unlink.
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

open BimoduleComplex Crossing

section Coordinates

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The coefficient of `x_lo ⊗ 1` lowers the degree by two. -/
theorem kappaOne_mem {a : ℤ}
    {t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k}
    (ht : t ∈ soergelPiece k n i a) : kappaOne k n i t ∈ polyPiece k n (a - 2) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, f, g, hf, hg, rfl⟩ := ht
    rw [kappaOne_tmul]
    have := mul_mem_polyPiece k n (p - 2) (a - p) _ g
      (demazure_mem_polyPiece k n (Soergel.lo_ne_hi n i) hf) hg
    rwa [show p - 2 + (a - p) = a - 2 by ring] at this
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The coefficient of `1 ⊗ 1` preserves the degree. -/
theorem kappaZero_mem {a : ℤ}
    {t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k}
    (ht : t ∈ soergelPiece k n i a) : kappaZero k n i t ∈ polyPiece k n a := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, f, g, hf, hg, rfl⟩ := ht
    rw [kappaZero_tmul]
    have h1 := mul_mem_polyPiece k n 2 (p - 2) _ _ (X_mem_polyPiece k n (lo n i))
      (demazure_mem_polyPiece k n (Soergel.lo_ne_hi n i) hf)
    rw [show (2 : ℤ) + (p - 2) = p by ring] at h1
    have := mul_mem_polyPiece k n p (a - p) _ g (sub_mem hf h1) hg
    rwa [show p + (a - p) = a by ring] at this
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The element `1 ⊗ u₀ + x_lo ⊗ u₁` of `R ⊗_{R^s} R` with the coordinates `(u₀, u₁)`. -/
def ofCoordinates : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k →ₗ[k]
    MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k where
  toFun u := 1 ⊗ₜ[invariants k n i] u.1 + X (lo n i) ⊗ₜ[invariants k n i] u.2
  map_add' u v := by
    rw [Prod.fst_add, Prod.snd_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
    abel
  map_smul' c u := by
    rw [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, ← TensorProduct.smul_tmul,
      ← TensorProduct.smul_tmul, smul_tmul', smul_tmul']

/-- The element with given coordinates. -/
theorem ofCoordinates_apply (u : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) :
    ofCoordinates k n i u =
      1 ⊗ₜ[invariants k n i] u.1 + X (lo n i) ⊗ₜ[invariants k n i] u.2 := rfl

/-- The coefficient of `1 ⊗ 1` of the element with the coordinates `(u₀, u₁)` is `u₀`. -/
theorem kappaZero_ofCoordinates (u : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) :
    kappaZero k n i (ofCoordinates k n i u) = u.1 := by
  rw [ofCoordinates_apply, map_add, kappaZero_tmul, kappaZero_tmul,
    demazure_one (Soergel.lo_ne_hi n i), demazure_X_left (Soergel.lo_ne_hi n i)]
  ring

/-- The coefficient of `x_lo ⊗ 1` of the element with the coordinates `(u₀, u₁)` is `u₁`. -/
theorem kappaOne_ofCoordinates (u : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) :
    kappaOne k n i (ofCoordinates k n i u) = u.2 := by
  rw [ofCoordinates_apply, map_add, kappaOne_tmul, kappaOne_tmul,
    demazure_one (Soergel.lo_ne_hi n i), demazure_X_left (Soergel.lo_ne_hi n i)]
  ring

/-- Every element of `R ⊗_{R^s} R` is the element with its coordinates. -/
theorem ofCoordinates_kappa
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    ofCoordinates k n i (kappaZero k n i t, kappaOne k n i t) = t := by
  rw [ofCoordinates_apply]
  have h := eq_one_tmul_kappaZero_add k n i t
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h
  exact h.symm

/-- The coordinates of the Soergel bimodule `B_i = R ⊗_{R^s} R (1)` in the basis `1 ⊗ 1`,
`x_lo ⊗ 1` over the right factor: the isomorphism of `B_i` with the explicit model of
`B_i ⊗ R`. -/
def soergelBfunEquiv :
    (soergel k n i).carrier ≃ₗ[k] (Bfun (lo n i) (hi n i) (regular k n)).carrier :=
  LinearEquiv.ofLinearMap (LinearMap.prod (kappaZero k n i) (kappaOne k n i))
    (ofCoordinates k n i)
    (LinearMap.ext fun u =>
      Prod.ext (kappaZero_ofCoordinates k n i u) (kappaOne_ofCoordinates k n i u))
    (LinearMap.ext fun t => ofCoordinates_kappa k n i t)

/-- The isomorphism of the Soergel bimodule with its explicit model is a map of bimodules
preserving both degrees. -/
theorem isBimodHom_soergelBfunEquiv :
    IsBimodHom (soergel k n i) (Bfun (lo n i) (hi n i) (regular k n)) 0 0
      (soergelBfunEquiv k n i).toLinearMap where
  xl p t := by
    refine Prod.ext ?_ ?_
    · exact kappaZero_X_tmul_one_mul k n i p t
    · exact kappaOne_X_tmul_one_mul k n i p t
  xr p t := by
    refine Prod.ext ?_ ?_
    · exact kappa_one_tmul_mul k n i _ (X p) t
    · exact kappa_one_tmul_mul k n i _ (X p) t
  mem a b t ht := by
    rw [add_zero, add_zero]
    by_cases hb : b = 0
    · subst hb
      rw [soergel_piece_zero] at ht
      refine ⟨?_, ?_⟩
      · rw [regular_piece_zero]
        exact kappaZero_mem k n i ht
      · rw [regular_piece_zero]
        have h := kappaOne_mem k n i ht
        rwa [show a + 1 - 2 = a - 1 by ring] at h
    · have hpiece : (soergel k n i).piece a b = ⊥ := if_neg hb
      rw [hpiece, Submodule.mem_bot] at ht
      rw [ht, map_zero]
      exact zero_mem _

/-- The coefficient of `1 ⊗ 1` is linear for the multiplication by the right factor. -/
theorem kappaZero_one_tmul_mul (g : MvPolynomial (Fin n) k)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    kappaZero k n i ((1 ⊗ₜ[invariants k n i] g) * t) = g * kappaZero k n i t :=
  kappa_one_tmul_mul k n i _ g t

/-- The coefficient of `x_lo ⊗ 1` is linear for the multiplication by the right factor. -/
theorem kappaOne_one_tmul_mul (g : MvPolynomial (Fin n) k)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    kappaOne k n i ((1 ⊗ₜ[invariants k n i] g) * t) = g * kappaOne k n i t :=
  kappa_one_tmul_mul k n i _ g t

/-- The coefficient of `1 ⊗ 1` in a multiple of `x_lo ⊗ 1 - 1 ⊗ x_lo`. -/
theorem kappaZero_xi_mul
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    kappaZero k n i (xi k n i (lo n i) * t) =
      -(X (lo n i) * kappaZero k n i t) - X (lo n i) * (X (hi n i) * kappaOne k n i t) := by
  rw [xi, sub_mul, map_sub, kappaZero_X_tmul_one_mul, kappaZero_one_tmul_mul,
    BimoduleComplex.eps_left (Soergel.lo_ne_hi n i), one_smul]
  ring

/-- The coefficient of `x_lo ⊗ 1` in a multiple of `x_lo ⊗ 1 - 1 ⊗ x_lo`. -/
theorem kappaOne_xi_mul
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    kappaOne k n i (xi k n i (lo n i) * t) =
      kappaZero k n i t + X (hi n i) * kappaOne k n i t := by
  rw [xi, sub_mul, map_sub, kappaOne_X_tmul_one_mul, kappaOne_one_tmul_mul,
    BimoduleComplex.eps_left (Soergel.lo_ne_hi n i), one_smul]
  ring

/-- On the coordinates, the multiplication by `x_lo ⊗ 1 - 1 ⊗ x_lo` is the operator
`bfunOp`. -/
theorem soergelBfunEquiv_theta (t : (soergel k n i).carrier) :
    soergelBfunEquiv k n i ((soergel k n i).theta (lo n i) t) =
      bfunOp (lo n i) (hi n i) (regular k n) (soergelBfunEquiv k n i t) :=
  Prod.ext ((congrArg (kappaZero k n i) (soergel_theta k n i (lo n i) t)).trans
      (kappaZero_xi_mul k n i t))
    ((congrArg (kappaOne k n i) (soergel_theta k n i (lo n i) t)).trans
      (kappaOne_xi_mul k n i t))

/-- The coefficient of `1 ⊗ 1` in the image of the composite `B_i → R → B_i`. -/
theorem kappaZero_unitMap_mulMap
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    kappaZero k n i (unitMap k n i (mulMap k n i t)) =
      -(X (lo n i) * kappaZero k n i t) - X (lo n i) * (X (hi n i) * kappaOne k n i t) +
        X (lo n i) * kappaZero k n i t - X (hi n i) * kappaZero k n i t := by
  rw [kappaZero_unitMap, mulMap_eq_kappa]
  ring

/-- The coefficient of `x_lo ⊗ 1` in the image of the composite `B_i → R → B_i`. -/
theorem kappaOne_unitMap_mulMap
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    kappaOne k n i (unitMap k n i (mulMap k n i t)) =
      kappaZero k n i t + X (hi n i) * kappaOne k n i t + X (lo n i) * kappaOne k n i t -
        X (hi n i) * kappaOne k n i t := by
  rw [kappaOne_unitMap, mulMap_eq_kappa]
  ring

/-- On the coordinates, the multiplication by `x_lo ⊗ 1 - 1 ⊗ x_hi`, the composite of the
multiplication `B_i → R` and of the map `R → B_i`, is the operator `upsOp`. -/
theorem soergelBfunEquiv_unitMap_mulMap (t : (soergel k n i).carrier) :
    soergelBfunEquiv k n i (unitMap k n i (mulMap k n i t)) =
      upsOp (lo n i) (hi n i) (regular k n) (soergelBfunEquiv k n i t) :=
  Prod.ext (kappaZero_unitMap_mulMap k n i t) (kappaOne_unitMap_mulMap k n i t)

end Coordinates

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- A bijective map of graded bimodules of bidegree `(s, t)`, with its inverse. -/
structure BimodIso (A K : BimoduleComplex k n) (s t : ℤ) where
  /-- The map. -/
  toFun : A.carrier →ₗ[k] K.carrier
  /-- The inverse map. -/
  invFun : K.carrier →ₗ[k] A.carrier
  isBimodHom_toFun : IsBimodHom A K s t toFun
  isBimodHom_invFun : IsBimodHom K A (-s) (-t) invFun
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

namespace BimodIso

variable {A K L : BimoduleComplex k n} {s t s' t' : ℤ}

/-- A bijective map of bidegree `(s, t)` also has any bidegree equal to `(s, t)`. -/
def congrDeg (e : BimodIso A K s t) (hs : s = s') (ht : t = t') : BimodIso A K s' t' where
  toFun := e.toFun
  invFun := e.invFun
  isBimodHom_toFun := e.isBimodHom_toFun.congr_deg hs ht
  isBimodHom_invFun := e.isBimodHom_invFun.congr_deg (by rw [hs]) (by rw [ht])
  left_inv := e.left_inv
  right_inv := e.right_inv

/-- The composite of two bijective maps of graded bimodules. -/
def trans (e : BimodIso A K s t) (f : BimodIso K L s' t') : BimodIso A L (s + s') (t + t') where
  toFun := f.toFun ∘ₗ e.toFun
  invFun := e.invFun ∘ₗ f.invFun
  isBimodHom_toFun := f.isBimodHom_toFun.comp e.isBimodHom_toFun
  isBimodHom_invFun := (e.isBimodHom_invFun.comp f.isBimodHom_invFun).congr_deg (by ring)
    (by ring)
  left_inv x := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, f.left_inv, e.left_inv]
  right_inv y := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, e.right_inv, f.right_inv]

/-- A bijective map of graded bimodules multiplied by a scalar of square one. -/
def smul (e : BimodIso A K s t) (c : k) (hc : c * c = 1) : BimodIso A K s t where
  toFun := c • e.toFun
  invFun := c • e.invFun
  isBimodHom_toFun := e.isBimodHom_toFun.smul c
  isBimodHom_invFun := e.isBimodHom_invFun.smul c
  left_inv x := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, e.left_inv, smul_smul, hc,
      one_smul]
  right_inv y := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, e.right_inv, smul_smul, hc,
      one_smul]

/-- The identity map from a complex to its shift. -/
def shift (A : BimoduleComplex k n) (a b : ℤ) : BimodIso A (A.shift a b) a b where
  toFun := shiftIn a b A
  invFun := shiftOut a b A
  isBimodHom_toFun := (shiftIn_isRHom a b A).isBimodHom fun _ _ => rfl
  isBimodHom_invFun := (shiftOut_isRHom a b A).isBimodHom fun _ _ => rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- A bijective map of graded bimodules `X → Y` induces one between the models of the tensor
products of a Soergel bimodule with `X` and with `Y`. -/
def bfun (i j : Fin n) {X Y : BimoduleComplex k n} (e : BimodIso X Y s t) :
    BimodIso (Bfun i j X) (Bfun i j Y) s t where
  toFun := e.toFun.prodMap e.toFun
  invFun := e.invFun.prodMap e.invFun
  isBimodHom_toFun :=
    { xl := fun p u => Prod.ext
        (by
          change e.toFun (X.xl p u.1 + eps k i j p • (-X.xl i u.1 - X.xl i (X.xl j u.2))) =
            Y.xl p (e.toFun u.1) +
              eps k i j p • (-Y.xl i (e.toFun u.1) - Y.xl i (Y.xl j (e.toFun u.2)))
          simp only [map_add, map_smul, map_sub, map_neg, e.isBimodHom_toFun.xl])
        (by
          change e.toFun (X.xl p u.2 + eps k i j p • (u.1 + X.xl j u.2)) =
            Y.xl p (e.toFun u.2) + eps k i j p • (e.toFun u.1 + Y.xl j (e.toFun u.2))
          simp only [map_add, map_smul, e.isBimodHom_toFun.xl])
      xr := fun p u => Prod.ext (e.isBimodHom_toFun.xr p u.1) (e.isBimodHom_toFun.xr p u.2)
      mem := fun p q u hu => by
        have h1 := e.isBimodHom_toFun.mem _ _ _ hu.1
        have h2 := e.isBimodHom_toFun.mem _ _ _ hu.2
        rw [show p + 1 + s = p + s + 1 by ring] at h1
        rw [show p - 1 + s = p + s - 1 by ring] at h2
        exact ⟨h1, h2⟩ }
  isBimodHom_invFun :=
    { xl := fun p u => Prod.ext
        (by
          change e.invFun (Y.xl p u.1 + eps k i j p • (-Y.xl i u.1 - Y.xl i (Y.xl j u.2))) =
            X.xl p (e.invFun u.1) +
              eps k i j p • (-X.xl i (e.invFun u.1) - X.xl i (X.xl j (e.invFun u.2)))
          simp only [map_add, map_smul, map_sub, map_neg, e.isBimodHom_invFun.xl])
        (by
          change e.invFun (Y.xl p u.2 + eps k i j p • (u.1 + Y.xl j u.2)) =
            X.xl p (e.invFun u.2) + eps k i j p • (e.invFun u.1 + X.xl j (e.invFun u.2))
          simp only [map_add, map_smul, e.isBimodHom_invFun.xl])
      xr := fun p u => Prod.ext (e.isBimodHom_invFun.xr p u.1) (e.isBimodHom_invFun.xr p u.2)
      mem := fun p q u hu => by
        have h1 := e.isBimodHom_invFun.mem _ _ _ hu.1
        have h2 := e.isBimodHom_invFun.mem _ _ _ hu.2
        rw [show p + 1 + -s = p + -s + 1 by ring] at h1
        rw [show p - 1 + -s = p + -s - 1 by ring] at h2
        exact ⟨h1, h2⟩ }
  left_inv u := Prod.ext (e.left_inv u.1) (e.left_inv u.2)
  right_inv u := Prod.ext (e.right_inv u.1) (e.right_inv u.2)

end BimodIso

end BimoduleComplex

/-- The coordinates of the Soergel bimodule, as a bijective map of graded bimodules onto the
explicit model. -/
def soergelBfunIso (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    BimodIso (soergel k n i) (Bfun (lo n i) (hi n i) (regular k n)) 0 0 where
  toFun := (soergelBfunEquiv k n i).toLinearMap
  invFun := (soergelBfunEquiv k n i).symm.toLinearMap
  isBimodHom_toFun := isBimodHom_soergelBfunEquiv k n i
  isBimodHom_invFun := (IsBimodHom.symm _ (isBimodHom_soergelBfunEquiv k n i)).congr_deg
    neg_zero.symm neg_zero.symm
  left_inv t := (soergelBfunEquiv k n i).symm_apply_apply t
  right_inv u := (soergelBfunEquiv k n i).apply_symm_apply u

namespace TwoStrand

variable {k : Type} [CommRing k]

/-- The polynomial ring on two strands, as a complex `B → ⋯ → B → R` without any term `B`. -/
def Slices.regular : Slices k (regular k 2) 0 where
  inc _ := 0
  pr _ := 0
  incR := LinearMap.id
  prR := LinearMap.id
  isBimodHom_inc l hl := absurd hl (Nat.not_lt_zero l)
  isBimodHom_pr l hl := absurd hl (Nat.not_lt_zero l)
  isBimodHom_incR := IsBimodHom.id _
  isBimodHom_prR := (IsBimodHom.id _).congr_deg neg_zero.symm neg_zero.symm
  pr_inc l hl := absurd hl (Nat.not_lt_zero l)
  prR_incR _ := rfl
  inc_pr l hl := absurd hl (Nat.not_lt_zero l)
  incR_prR _ _ _ := rfl
  piece_eq_bot p b hb := regular_piece_of_ne k 2 p (by
    rw [Nat.cast_zero, neg_zero] at hb
    omega)
  d_inc_zero h := absurd h (lt_irrefl 0)
  d_inc_succ_of_even l hl := absurd hl (Nat.not_lt_zero _)
  d_inc_succ_of_odd l hl := absurd hl (Nat.not_lt_zero _)

/-- A complex isomorphic to a shift of `B` vanishes outside one homological degree. -/
theorem eq_zero_of_mem_piece {K : BimoduleComplex k 2} {s t : ℤ}
    (e : BimodIso (soergel k 2 0) K s t) {p b : ℤ} (hb : b ≠ t) {x : K.carrier}
    (hx : x ∈ K.piece p b) : x = 0 := by
  have h := e.isBimodHom_invFun.mem p b x hx
  have hpiece : (soergel k 2 0).piece (p + -s) (b + -t) = ⊥ := if_neg (by omega)
  rw [hpiece, Submodule.mem_bot] at h
  rw [← e.right_inv x, h, map_zero]

/-- Attaching one more term `B` on the left of a complex `B → ⋯ → B → R` on two strands: the
twisted direct sum of a complex `K` isomorphic to a shift of `B` and of a complex `D` with `m`
terms `B` has `m + 1` terms `B`, when the twisting map is the multiplication (for `m = 0`) or
the appropriate multiplication operator into the last term of `D`. -/
def Slices.attach {D K : BimoduleComplex k 2} {m : ℕ} (S : Slices k D m)
    (e : BimodIso (soergel k 2 0) K (2 * (m : ℤ) + 1) (-1 - (m : ℤ)))
    (hd : ∀ x, K.d x = 0) (g : TwistMap K D)
    (h0 : m = 0 → ∀ t, g.toFun (e.toFun t) = S.incR (mulMap k 2 0 t))
    (he : ∀ l, l + 1 = m → Even l → ∀ t,
      g.toFun (e.toFun t) = S.inc l ((soergel k 2 0).theta 0 t))
    (ho : ∀ l, l + 1 = m → Odd l → ∀ t,
      g.toFun (e.toFun t) = S.inc l (unitMap k 2 0 (mulMap k 2 0 t))) :
    Slices k (twist K D g) (m + 1) where
  inc l := if l = m then twist.inl ∘ₗ e.toFun else twist.inr ∘ₗ S.inc l
  pr l := if l = m then e.invFun ∘ₗ twist.fst else S.pr l ∘ₗ twist.snd
  incR := twist.inr ∘ₗ S.incR
  prR := S.prR ∘ₗ twist.snd
  isBimodHom_inc l hl := by
    split_ifs with h
    · subst h
      exact (twist.inl_isBimodHom.comp e.isBimodHom_toFun).congr_deg (add_zero _) (add_zero _)
    · exact (twist.inr_isBimodHom.comp (S.isBimodHom_inc l (by omega))).congr_deg (add_zero _)
        (add_zero _)
  isBimodHom_pr l hl := by
    split_ifs with h
    · subst h
      exact (e.isBimodHom_invFun.comp twist.fst_isBimodHom).congr_deg (zero_add _) (zero_add _)
    · exact ((S.isBimodHom_pr l (by omega)).comp twist.snd_isBimodHom).congr_deg (zero_add _)
        (zero_add _)
  isBimodHom_incR := (twist.inr_isBimodHom.comp S.isBimodHom_incR).congr_deg (add_zero _)
    (add_zero _)
  isBimodHom_prR := (S.isBimodHom_prR.comp twist.snd_isBimodHom).congr_deg (zero_add _)
    (zero_add _)
  pr_inc l hl t := by
    split_ifs with h
    · exact e.left_inv t
    · exact S.pr_inc l (by omega) t
  prR_incR f := S.prR_incR f
  inc_pr l hl p x hx := by
    split_ifs with h
    · subst h
      have h2 : twist.snd x = 0 := by
        have h3 : twist.snd x ∈ D.piece p (-1 - (l : ℤ)) := hx.2
        rwa [S.piece_eq_bot p _ (Or.inr (by omega)), Submodule.mem_bot] at h3
      exact twist.ext (e.right_inv _) h2.symm
    · have h1 : twist.fst x = 0 := eq_zero_of_mem_piece e (by omega) hx.1
      exact twist.ext h1.symm (S.inc_pr l (by omega) p _ hx.2)
  incR_prR p x hx := by
    have h1 : twist.fst x = 0 := eq_zero_of_mem_piece e (by omega) hx.1
    exact twist.ext h1.symm (S.incR_prR p _ hx.2)
  piece_eq_bot p b hb := by
    rw [eq_bot_iff]
    intro x hx
    have h1 : twist.fst x = 0 := eq_zero_of_mem_piece e (by push_cast at hb; omega) hx.1
    have h2 : twist.snd x = 0 := by
      have h3 : twist.snd x ∈ D.piece p b := hx.2
      rwa [S.piece_eq_bot p b (by push_cast at hb; omega), Submodule.mem_bot] at h3
    exact twist.ext h1 h2
  d_inc_zero _ t := by
    split_ifs with h
    · refine twist.ext (hd _) ?_
      change g.toFun (e.toFun t) + D.d 0 = S.incR (mulMap k 2 0 t)
      rw [map_zero, add_zero, h0 h.symm]
    · refine twist.ext (show K.d 0 = 0 from map_zero _) ?_
      change g.toFun 0 + D.d (S.inc 0 t) = S.incR (mulMap k 2 0 t)
      rw [map_zero, zero_add, S.d_inc_zero (by omega)]
  d_inc_succ_of_even l hl hev t := by
    by_cases h : l + 1 = m
    · rw [if_pos h, if_neg (by omega)]
      refine twist.ext (hd _) ?_
      change g.toFun (e.toFun t) + D.d 0 = S.inc l ((soergel k 2 0).theta 0 t)
      rw [map_zero, add_zero, he l h hev]
    · rw [if_neg h, if_neg (by omega)]
      refine twist.ext (show K.d 0 = 0 from map_zero _) ?_
      change g.toFun 0 + D.d (S.inc (l + 1) t) = S.inc l ((soergel k 2 0).theta 0 t)
      rw [map_zero, zero_add, S.d_inc_succ_of_even l (by omega) hev]
  d_inc_succ_of_odd l hl hod t := by
    by_cases h : l + 1 = m
    · rw [if_pos h, if_neg (by omega)]
      refine twist.ext (hd _) ?_
      change g.toFun (e.toFun t) + D.d 0 = S.inc l (unitMap k 2 0 (mulMap k 2 0 t))
      rw [map_zero, add_zero, ho l h hod]
    · rw [if_neg h, if_neg (by omega)]
      refine twist.ext (show K.d 0 = 0 from map_zero _) ?_
      change g.toFun 0 + D.d (S.inc (l + 1) t) = S.inc l (unitMap k 2 0 (mulMap k 2 0 t))
      rw [map_zero, zero_add, S.d_inc_succ_of_odd l (by omega) hod]

/-- The inclusion of the term attached last. -/
theorem Slices.attach_inc {D K : BimoduleComplex k 2} {m : ℕ} (S : Slices k D m)
    (e : BimodIso (soergel k 2 0) K (2 * (m : ℤ) + 1) (-1 - (m : ℤ)))
    (hd : ∀ x, K.d x = 0) (g : TwistMap K D)
    (h0 : m = 0 → ∀ t, g.toFun (e.toFun t) = S.incR (mulMap k 2 0 t))
    (he : ∀ l, l + 1 = m → Even l → ∀ t,
      g.toFun (e.toFun t) = S.inc l ((soergel k 2 0).theta 0 t))
    (ho : ∀ l, l + 1 = m → Odd l → ∀ t,
      g.toFun (e.toFun t) = S.inc l (unitMap k 2 0 (mulMap k 2 0 t)))
    (t : (soergel k 2 0).carrier) :
    (S.attach e hd g h0 he ho).inc m t = twist.inl (e.toFun t) := by
  change (if m = m then twist.inl ∘ₗ e.toFun else twist.inr ∘ₗ S.inc m) t = _
  rw [if_pos rfl]
  rfl

/-- The operator `bfunOp` commutes with the maps induced by the maps that commute with the
left multiplications. -/
theorem bfunOp_prodMap {n : ℕ} {X Y : BimoduleComplex k n} (i j : Fin n)
    (f : X.carrier →ₗ[k] Y.carrier) (hf : ∀ p x, f (X.xl p x) = Y.xl p (f x))
    (u : X.carrier × X.carrier) :
    bfunOp i j Y (f.prodMap f u) = f.prodMap f (bfunOp i j X u) := by
  refine Prod.ext ?_ ?_ <;> simp [bfunOp, hf]

/-- The operator `upsOp` commutes with the maps induced by the maps that commute with the
left multiplications. -/
theorem upsOp_prodMap {n : ℕ} {X Y : BimoduleComplex k n} (i j : Fin n)
    (f : X.carrier →ₗ[k] Y.carrier) (hf : ∀ p x, f (X.xl p x) = Y.xl p (f x))
    (u : X.carrier × X.carrier) :
    upsOp i j Y (f.prodMap f u) = f.prodMap f (upsOp i j X u) := by
  refine Prod.ext ?_ ?_ <;> simp [upsOp, bfunOp, hf]

/-- The identification, up to the sign `(-1) ^ m`, of the Soergel bimodule `B` with the model
of its tensor product with a complex `Y` isomorphic to a shift of the polynomial ring. -/
def termIso {Y : BimoduleComplex k 2} {s t : ℤ} (e : BimodIso (regular k 2) Y s t) (m : ℕ) :
    BimodIso (soergel k 2 0) (Bfun (lo 2 0) (hi 2 0) Y) s t :=
  (((soergelBfunIso k 2 0).trans (e.bfun (lo 2 0) (hi 2 0))).congrDeg (zero_add s)
    (zero_add t)).smul ((-1) ^ m) (by rw [← mul_pow, neg_mul_neg, one_mul, one_pow])

/-- A sign rule: the opposite of the image of `(-1) ^ (m + 1) • v` is `(-1) ^ m` times the
image of `v`. -/
theorem neg_map_neg_one_pow_succ_smul {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) (m : ℕ) (v : V) :
    -(f ((-1 : k) ^ (m + 1) • v)) = (-1 : k) ^ m • f v := by
  rw [map_smul, pow_succ, mul_neg_one, neg_smul, neg_neg]

/-- The map `-(x_0 ⊗ 1 - 1 ⊗ x_0)` between consecutive terms of the minimal complex, through the
identifications of the terms with `B`. -/
theorem thetaMap_termIso {Y : BimoduleComplex k 2} {s t s' t' : ℤ}
    (e : BimodIso (regular k 2) Y s t) (hs : s + 2 = s') (ht : t + -1 = t') (m : ℕ)
    (x : (soergel k 2 0).carrier) :
    (thetaMap (lo 2 0) (hi 2 0) Y).toFun
        ((termIso ((e.trans (BimodIso.shift Y 2 (-1))).congrDeg hs ht) (m + 1)).toFun x) =
      (termIso e m).toFun ((soergel k 2 0).theta 0 x) := by
  have h1 : (thetaMap (lo 2 0) (hi 2 0) Y).toFun
        ((termIso ((e.trans (BimodIso.shift Y 2 (-1))).congrDeg hs ht) (m + 1)).toFun x) =
      -(bfunOp (lo 2 0) (hi 2 0) Y
        ((-1 : k) ^ (m + 1) • e.toFun.prodMap e.toFun (soergelBfunEquiv k 2 0 x))) := rfl
  have h2 : soergelBfunEquiv k 2 0 ((soergel k 2 0).theta 0 x) =
      bfunOp (lo 2 0) (hi 2 0) (regular k 2) (soergelBfunEquiv k 2 0 x) :=
    soergelBfunEquiv_theta k 2 0 x
  have h3 := bfunOp_prodMap (lo 2 0) (hi 2 0) e.toFun e.isBimodHom_toFun.xl
    (soergelBfunEquiv k 2 0 x)
  have h4 : (termIso e m).toFun ((soergel k 2 0).theta 0 x) =
      (-1 : k) ^ m • e.toFun.prodMap e.toFun
        (bfunOp (lo 2 0) (hi 2 0) (regular k 2) (soergelBfunEquiv k 2 0 x)) :=
    congrArg (fun u => (-1 : k) ^ m • e.toFun.prodMap e.toFun u) h2
  exact h1.trans ((neg_map_neg_one_pow_succ_smul _ m _).trans
    ((congrArg (fun u => (-1 : k) ^ m • u) h3).trans h4.symm))

/-- The map `-(x_0 ⊗ 1 - 1 ⊗ x_1)` between consecutive terms of the minimal complex, through the
identifications of the terms with `B`. -/
theorem upsMap_termIso {Y : BimoduleComplex k 2} {s t s' t' : ℤ}
    (e : BimodIso (regular k 2) Y s t) (hs : s + 2 = s') (ht : t + -1 = t') (m : ℕ)
    (x : (soergel k 2 0).carrier) :
    (upsMap (lo 2 0) (hi 2 0) Y).toFun
        ((termIso ((e.trans (BimodIso.shift Y 2 (-1))).congrDeg hs ht) (m + 1)).toFun x) =
      (termIso e m).toFun (unitMap k 2 0 (mulMap k 2 0 x)) := by
  have h1 : (upsMap (lo 2 0) (hi 2 0) Y).toFun
        ((termIso ((e.trans (BimodIso.shift Y 2 (-1))).congrDeg hs ht) (m + 1)).toFun x) =
      -(upsOp (lo 2 0) (hi 2 0) Y
        ((-1 : k) ^ (m + 1) • e.toFun.prodMap e.toFun (soergelBfunEquiv k 2 0 x))) := rfl
  have h2 : soergelBfunEquiv k 2 0 (unitMap k 2 0 (mulMap k 2 0 x)) =
      upsOp (lo 2 0) (hi 2 0) (regular k 2) (soergelBfunEquiv k 2 0 x) :=
    soergelBfunEquiv_unitMap_mulMap k 2 0 x
  have h3 := upsOp_prodMap (lo 2 0) (hi 2 0) e.toFun e.isBimodHom_toFun.xl
    (soergelBfunEquiv k 2 0 x)
  have h4 : (termIso e m).toFun (unitMap k 2 0 (mulMap k 2 0 x)) =
      (-1 : k) ^ m • e.toFun.prodMap e.toFun
        (upsOp (lo 2 0) (hi 2 0) (regular k 2) (soergelBfunEquiv k 2 0 x)) :=
    congrArg (fun u => (-1 : k) ^ m • e.toFun.prodMap e.toFun u) h2
  exact h1.trans ((neg_map_neg_one_pow_succ_smul _ m _).trans
    ((congrArg (fun u => (-1 : k) ^ m • u) h3).trans h4.symm))

/-- The slices of a stage of the minimal complex on two strands: a presentation of the complex
of the stage as a complex `B → ⋯ → B → R`, an identification of the coefficient complex of the
term attached last with a shift of the polynomial ring, and the parity of the stage. -/
structure TowerSlices (T : Tower k (lo 2 0) (hi 2 0)) (m : ℕ) where
  /-- The presentation of the complex of the stage. -/
  slices : Slices k T.total (m + 1)
  /-- The identification of the coefficient complex with a shift of the polynomial ring. -/
  coeff : BimodIso (regular k 2) T.Y (2 * (m : ℤ) + 1) (-1 - (m : ℤ))
  d_eq_zero : ∀ y, T.Y.d y = 0
  par : T.par = decide (Even m)
  inc_top : ∀ x, slices.inc m x = twist.inl ((termIso coeff m).toFun x)

/-- The coefficient complex of the first stage is a shift of the polynomial ring. -/
def baseCoeff (k : Type) [CommRing k] :
    BimodIso (regular k 2) ((regular k 2).shift 1 (-1)) (2 * ((0 : ℕ) : ℤ) + 1)
      (-1 - ((0 : ℕ) : ℤ)) :=
  (BimodIso.shift (regular k 2) 1 (-1)).congrDeg (by norm_num) (by norm_num)

/-- The differential of the model of the tensor product of a Soergel bimodule with a complex
with zero differential is zero. -/
theorem bfun_d_eq_zero {n : ℕ} (i j : Fin n) {Y : BimoduleComplex k n} (hd : ∀ y, Y.d y = 0)
    (u : (Bfun i j Y).carrier) : (Bfun i j Y).d u = 0 :=
  Prod.ext (hd u.1) (hd u.2)

/-- The differential of a shift of a complex with zero differential is zero. -/
theorem shift_d_eq_zero {n : ℕ} {Y : BimoduleComplex k n} (hd : ∀ y, Y.d y = 0) (a b : ℤ)
    (y : (Y.shift a b).carrier) : (Y.shift a b).d y = 0 := by
  rw [shift_d_apply, hd, smul_zero, map_zero]

/-- The first stage of the minimal complex on two strands is the complex `B → R` of the
multiplication. -/
def TowerSlices.base (k : Type) [CommRing k] :
    TowerSlices (Tower.base (lo 2 0) (hi 2 0) (regular k 2)) 0 where
  slices := Slices.regular.attach (termIso (baseCoeff k) 0)
    (bfun_d_eq_zero _ _ (shift_d_eq_zero (fun _ => rfl) 1 (-1)))
    (fhMap (lo 2 0) (hi 2 0) (regular k 2))
    (fun _ x => by
      have h1 : (fhMap (lo 2 0) (hi 2 0) (regular k 2)).toFun ((termIso (baseCoeff k) 0).toFun x) =
          (-1 : k) ^ 0 • kappaZero k 2 0 x + X (lo 2 0) * ((-1 : k) ^ 0 • kappaOne k 2 0 x) := rfl
      rw [h1, pow_zero, one_smul, one_smul]
      exact (mulMap_eq_kappa k 2 0 x).symm)
    (fun l hl => absurd hl (Nat.succ_ne_zero l))
    (fun l hl => absurd hl (Nat.succ_ne_zero l))
  coeff := baseCoeff k
  d_eq_zero := shift_d_eq_zero (fun _ => rfl) 1 (-1)
  par := by simp [Tower.base]
  inc_top x := Slices.attach_inc _ _ _ _ _ _ _ x

/-- The next stage of the minimal complex on two strands has one more term `B`. -/
def TowerSlices.next {T : Tower k (lo 2 0) (hi 2 0)} {m : ℕ} (S : TowerSlices T m) :
    TowerSlices T.next (m + 1) where
  slices := S.slices.attach
    (termIso ((S.coeff.trans (BimodIso.shift T.Y 2 (-1))).congrDeg
      (show 2 * (m : ℤ) + 1 + 2 = 2 * ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring)
      (show -1 - (m : ℤ) + -1 = -1 - ((m + 1 : ℕ) : ℤ) by push_cast; ring)) (m + 1))
    (bfun_d_eq_zero _ _ (shift_d_eq_zero S.d_eq_zero 2 (-1))) T.nextMap
    (fun h => absurd h (Nat.succ_ne_zero m))
    (fun l hl hev x => by
      obtain rfl : l = m := by omega
      have hp : T.par = true := by rw [S.par, decide_eq_true hev]
      have h1 : T.nextMap.toFun = twist.inl ∘ₗ (thetaMap (lo 2 0) (hi 2 0) T.Y).toFun := by
        change twist.inl ∘ₗ (epsMap (lo 2 0) (hi 2 0) T.Y T.par).toFun = _
        rw [hp]
        rfl
      exact ((LinearMap.congr_fun h1 _).trans
        (congrArg twist.inl (thetaMap_termIso S.coeff _ _ l x))).trans (S.inc_top _).symm)
    (fun l hl hod x => by
      obtain rfl : l = m := by omega
      have hp : T.par = false := by
        rw [S.par, decide_eq_false (Nat.not_even_iff_odd.mpr hod)]
      have h1 : T.nextMap.toFun = twist.inl ∘ₗ (upsMap (lo 2 0) (hi 2 0) T.Y).toFun := by
        change twist.inl ∘ₗ (epsMap (lo 2 0) (hi 2 0) T.Y T.par).toFun = _
        rw [hp]
        rfl
      exact ((LinearMap.congr_fun h1 _).trans
        (congrArg twist.inl (upsMap_termIso S.coeff _ _ l x))).trans (S.inc_top _).symm)
  coeff := (S.coeff.trans (BimodIso.shift T.Y 2 (-1))).congrDeg
    (show 2 * (m : ℤ) + 1 + 2 = 2 * ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring)
    (show -1 - (m : ℤ) + -1 = -1 - ((m + 1 : ℕ) : ℤ) by push_cast; ring)
  d_eq_zero := shift_d_eq_zero S.d_eq_zero 2 (-1)
  par := by
    change (!T.par) = decide (Even (m + 1))
    rw [S.par]
    rcases Nat.even_or_odd m with h | h
    · rw [decide_eq_true h]
      exact (decide_eq_false (by rw [Nat.even_add_one]; exact not_not.mpr h)).symm
    · rw [decide_eq_false (Nat.not_even_iff_odd.mpr h)]
      exact (decide_eq_true h.add_one).symm
  inc_top x := Slices.attach_inc _ _ _ _ _ _ _ x

/-- The stages of the minimal complex of the powers of the crossing on two strands are
complexes `B → ⋯ → B → R`. -/
def towerSlices (k : Type) [CommRing k] :
    (m : ℕ) → TowerSlices (minimalTower (lo 2 0) (hi 2 0) (regular k 2) m) m
  | 0 => TowerSlices.base k
  | m + 1 => (towerSlices k m).next

/-- The triply graded homology of the minimal complexes of the powers of the crossing on two
strands is free in every tridegree, over any commutative ring. -/
theorem free_HHH_minimalTower (k : Type) [CommRing k] (m : ℕ) (a j b : ℤ) :
    Module.Free k (HHH (minimalTower (lo 2 0) (hi 2 0) (regular k 2) m).total a j b) :=
  (towerSlices k m).slices.free_HHH (Nat.succ_pos m) a j b

/-- The triply graded homology of the minimal complexes of the powers of the crossing on two
strands is finitely generated in every tridegree, over any commutative ring. -/
theorem finite_HHH_minimalTower (k : Type) [CommRing k] (m : ℕ) (a j b : ℤ) :
    Module.Finite k (HHH (minimalTower (lo 2 0) (hi 2 0) (regular k 2) m).total a j b) :=
  (towerSlices k m).slices.finite_HHH (Nat.succ_pos m) a j b

/-- The ranks of the triply graded homology of the minimal complex `B → ⋯ → B → R` with `m + 1`
terms `B` on two strands, in terms of those of the two crossings and of the unlink. -/
theorem finrank_HHH_minimalTower (k : Type) [CommRing k] [Nontrivial k] (m : ℕ) (a j b : ℤ) :
    Module.finrank k (HHH (minimalTower (lo 2 0) (hi 2 0) (regular k 2) m).total a j b) =
      if b = 0 then Module.finrank k (HHH (positiveHM k 2 0) a j 0)
      else if Even b ∧ -((m + 1 : ℕ) : ℤ) < b ∧ b < 0 then
        Module.finrank k (HHH (positiveHM k 2 0) (a + 2 * b) j 0) +
          Module.finrank k (HHH (negativeHM k 2 0) (a + 2 * b) j 1)
      else if Even b ∧ b = -((m + 1 : ℕ) : ℤ) then
        Module.finrank k (HHH (regular k 2) (a + 2 * b) j 0) +
          Module.finrank k (HHH (negativeHM k 2 0) (a + 2 * b) j 1)
      else 0 :=
  (towerSlices k m).slices.finrank_HHH (Nat.succ_pos m) a j b

section Recursion

variable (k : Type) [CommRing k] [Nontrivial k]

/-- The triply graded homology of a positive crossing is concentrated in homological degree
zero. -/
theorem finrank_HHH_positiveHM_of_ne (a j : ℤ) {b : ℤ} (hb : b ≠ 0) :
    Module.finrank k (HHH (positiveHM k 2 0) a j b) = 0 := by
  rw [finrank_HHH_positiveHM, if_neg fun h => hb h.1]

/-- The triply graded homology of a negative crossing in homological degree one, in terms of
that of a positive crossing. -/
theorem finrank_HHH_negativeHM_sub_four (a j : ℤ) :
    Module.finrank k (HHH (negativeHM k 2 0) (a - 4) j 1) =
      Module.finrank k (HHH (positiveHM k 2 0) a (j - 1) 0) := by
  rw [finrank_HHH_negativeHM_eq, sub_add_cancel, sub_self]

/-- The first stage of the minimal complex on two strands has the triply graded homology of
one positive crossing. -/
theorem finrank_HHH_minimalTower_zero (a j b : ℤ) :
    Module.finrank k (HHH (minimalTower (lo 2 0) (hi 2 0) (regular k 2) 0).total a j b) =
      Module.finrank k (HHH (positiveHM k 2 0) a j b) := by
  rw [finrank_HHH_minimalTower]
  by_cases hb0 : b = 0
  · subst hb0
    rw [if_pos rfl]
  · rw [if_neg hb0, if_neg fun h => by have := h.2.1; have := h.2.2; omega,
      if_neg fun h => by
        have h1 := h.1
        rw [h.2] at h1
        exact absurd h1 (by decide),
      finrank_HHH_positiveHM_of_ne k a j hb0]

/-- **The Hopf link.** The ranks of the triply graded homology of the second stage of the
minimal complex on two strands: those of the unknot, of the unknot shifted by `A T⁻²`, and of
the unlink of two components shifted by `Q⁴ T⁻²`. -/
theorem finrank_HHH_minimalTower_one (a j b : ℤ) :
    Module.finrank k (HHH (minimalTower (lo 2 0) (hi 2 0) (regular k 2) 1).total a j b) =
      Module.finrank k (HHH (positiveHM k 2 0) a j b) +
        Module.finrank k (HHH (positiveHM k 2 0) a (j - 1) (b + 2)) +
        Module.finrank k (HHH (regular k 2) (a - 4) j (b + 2)) := by
  have hr : ∀ a' j' b' : ℤ, b' ≠ 0 → Module.finrank k (HHH (regular k 2) a' j' b') = 0 :=
    fun a' j' b' h => by rw [HHH.finrank_regular_eq, if_neg fun h' => h h'.1]
  rw [finrank_HHH_minimalTower]
  by_cases hb0 : b = 0
  · subst hb0
    rw [if_pos rfl, finrank_HHH_positiveHM_of_ne k a (j - 1) (by norm_num),
      hr _ _ _ (by norm_num), add_zero, add_zero]
  · rw [if_neg hb0, finrank_HHH_positiveHM_of_ne k a j hb0, zero_add]
    by_cases hb2 : b = -2
    · subst hb2
      rw [if_neg fun h => by have := h.2.1; omega,
        if_pos ⟨by decide, by norm_num⟩]
      have e1 : a + 2 * (-2 : ℤ) = a - 4 := by ring
      have e2 : (-2 : ℤ) + 2 = 0 := by norm_num
      rw [e1, e2, finrank_HHH_negativeHM_sub_four, add_comm]
    · rw [if_neg fun h => by
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          have h4 : b = -1 := by omega
          rw [h4] at h1
          exact absurd h1 (by decide),
        if_neg fun h => by have := h.2; omega,
        finrank_HHH_positiveHM_of_ne k a (j - 1) (by omega), hr _ _ _ (by omega)]

/-- **The recursion for the torus links on two strands.** The ranks of the triply graded
homology of the stage `m + 2` of the minimal complex on two strands are the sums of those of
the unknot, of the unknot shifted by `A T⁻²`, and of the stage `m` shifted by `Q⁴ T⁻²`. -/
theorem finrank_HHH_minimalTower_add_two (m : ℕ) (a j b : ℤ) :
    Module.finrank k (HHH (minimalTower (lo 2 0) (hi 2 0) (regular k 2) (m + 2)).total a j b) =
      Module.finrank k (HHH (positiveHM k 2 0) a j b) +
        Module.finrank k (HHH (positiveHM k 2 0) a (j - 1) (b + 2)) +
        Module.finrank k
          (HHH (minimalTower (lo 2 0) (hi 2 0) (regular k 2) m).total (a - 4) j (b + 2)) := by
  rw [finrank_HHH_minimalTower k (m + 2) a j b, finrank_HHH_minimalTower k m (a - 4) j (b + 2)]
  by_cases hb0 : b = 0
  · subst hb0
    rw [if_pos rfl, finrank_HHH_positiveHM_of_ne k a (j - 1) (by norm_num),
      if_neg (by norm_num), if_neg fun h => by have := h.2.2; omega,
      if_neg fun h => by have := h.2; omega, add_zero, add_zero]
  · rw [if_neg hb0, finrank_HHH_positiveHM_of_ne k a j hb0, zero_add]
    by_cases hb2 : b = -2
    · subst hb2
      rw [if_pos ⟨by decide, by omega, by norm_num⟩, if_pos (by norm_num)]
      have e1 : a + 2 * (-2 : ℤ) = a - 4 := by ring
      have e2 : (-2 : ℤ) + 2 = 0 := by norm_num
      rw [e1, e2, finrank_HHH_negativeHM_sub_four, add_comm]
    · have e1 : a - 4 + 2 * (b + 2) = a + 2 * b := by ring
      have hev : Even (b + 2) ↔ Even b := by
        rw [Int.even_add]
        exact iff_true_right (by decide)
      rw [finrank_HHH_positiveHM_of_ne k a (j - 1) (by omega), zero_add,
        if_neg (by omega : ¬(b + 2 = 0)), e1]
      by_cases he : Even b
      · have hb1 : b ≠ -1 := by
          rintro rfl
          exact absurd he (by decide)
        refine if_congr ?_ rfl (if_congr ?_ rfl rfl)
        · constructor
          · rintro ⟨h1, h2, h3⟩
            exact ⟨hev.mpr h1, by omega, by omega⟩
          · rintro ⟨h1, h2, h3⟩
            exact ⟨he, by omega, by omega⟩
        · constructor
          · rintro ⟨h1, h2⟩
            exact ⟨hev.mpr h1, by omega⟩
          · rintro ⟨h1, h2⟩
            exact ⟨he, by omega⟩
      · rw [if_neg fun h => he h.1, if_neg fun h => he h.1, if_neg fun h => he (hev.mp h.1),
          if_neg fun h => he (hev.mp h.1)]

end Recursion

end TwoStrand

end Soergel
