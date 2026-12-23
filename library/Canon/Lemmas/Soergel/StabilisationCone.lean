import Canon.Lemmas.Soergel.LastVariable
import Canon.Lemmas.Soergel.Shear
import Canon.Lemmas.Soergel.EvalVar

/-!
# Crossing the last two strands: removal of the last variable

Let `X` be a complex of graded bimodules over the polynomial ring in `m + 2` variables on which
the last variable `y` acts in the same way on both sides, and let `x` be the second to last
variable. The triply graded homology of the complexes `F(σ) ⊗ X` and `F(σ⁻¹) ⊗ X` of the
crossing of the last two strands, in their explicit models `Fp` and `Fm`, is computed by a
complex over the first `m + 1` variables: the cone of `x - y` on `X`
(`Soergel.HHH.nonempty_linearEquiv_Fp_last`, `Soergel.HHH.nonempty_linearEquiv_Fm_last`).

The proof changes the basis of the Koszul complex (`Soergel.HHH.nonempty_linearEquiv_shear`),
so that the operators `m ↦ x_i m - m x_i` of the first `m + 1` variables act on the three
components of the models through those of `X`, and then removes the last variable
(`Soergel.HHH.nonempty_linearEquiv_of_rest`, `Soergel.HHH.nonempty_linearEquiv_of_last`).
-/

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k]

namespace BimoduleComplex

section ThetaHom

variable {n : ℕ} {N N' : BimoduleComplex k (n + 1)} {C : BimoduleComplex k n} {p q : ℤ}

/-- A linear map from a complex over `n + 1` variables to a complex over `n` variables which
intertwines the operators `m ↦ x_i m - m x_i` of the first `n` variables and has bidegree
`(p, q)`. -/
theorem IsThetaHom.of_castSucc_left {g : N.carrier →ₗ[k] C.carrier}
    (hθ : ∀ (i : Fin n) (u : N.carrier), g (N.theta i.castSucc u) = C.theta i (g u))
    (hmem : ∀ a b u, u ∈ N.piece a b → g u ∈ C.piece (a + p) (b + q)) :
    IsThetaHom (N.restrictVariables (Fin.last n).succAbove) C p q g := by
  refine ⟨fun i u => ?_, hmem⟩
  show g (N.theta ((Fin.last n).succAbove i) u) = C.theta i (g u)
  rw [Fin.succAbove_last_apply]
  exact hθ i u

/-- A linear map from a complex over `n` variables to a complex over `n + 1` variables which
intertwines the operators `m ↦ x_i m - m x_i` of the first `n` variables and has bidegree
`(p, q)`. -/
theorem IsThetaHom.of_castSucc_right {g : C.carrier →ₗ[k] N.carrier}
    (hθ : ∀ (i : Fin n) (c : C.carrier), g (C.theta i c) = N.theta i.castSucc (g c))
    (hmem : ∀ a b c, c ∈ C.piece a b → g c ∈ N.piece (a + p) (b + q)) :
    IsThetaHom C (N.restrictVariables (Fin.last n).succAbove) p q g := by
  refine ⟨fun i c => ?_, hmem⟩
  show g (C.theta i c) = N.theta ((Fin.last n).succAbove i) (g c)
  rw [Fin.succAbove_last_apply]
  exact hθ i c

/-- A linear map between two complexes over `n + 1` variables which commutes with the operators
`m ↦ x_i m - m x_i` of the first `n` variables and has bidegree `(p, q)`. -/
theorem IsThetaHom.of_castSucc {g : N.carrier →ₗ[k] N'.carrier}
    (hθ : ∀ (i : Fin n) (u : N.carrier), g (N.theta i.castSucc u) = N'.theta i.castSucc (g u))
    (hmem : ∀ a b u, u ∈ N.piece a b → g u ∈ N'.piece (a + p) (b + q)) :
    IsThetaHom (N.restrictVariables (Fin.last n).succAbove)
      (N'.restrictVariables (Fin.last n).succAbove) p q g := by
  refine ⟨fun i u => ?_, hmem⟩
  show g (N.theta ((Fin.last n).succAbove i) u) = N'.theta ((Fin.last n).succAbove i) (g u)
  rw [Fin.succAbove_last_apply]
  exact hθ i u

end ThetaHom

section LastCone

variable {n : ℕ} (X : BimoduleComplex k (n + 1)) (a : Fin n) (c e : ℤ)

/-- The cone of the difference `x_a - y` of the left multiplications by the variable `x_a` and by
the last variable `y` on a complex over `n + 1` variables, as a complex over the first `n`
variables: the twisted direct sum of the shifts of `X` by `(c, e)` and by `(c - 2, e + 1)`. -/
abbrev lastCone : BimoduleComplex k n :=
  twist (X.restrict.shift c e) (X.restrict.shift (c - 2) (e + 1)) (xlSubLast X a c e)

namespace lastCone

variable {X a c e}

/-- The component of an element of the cone in the first term. -/
def fst : (lastCone X a c e).carrier →ₗ[k] X.carrier :=
  shiftOut c e X.restrict ∘ₗ twist.fst

/-- The component of an element of the cone in the second term. -/
def snd : (lastCone X a c e).carrier →ₗ[k] X.carrier :=
  shiftOut (c - 2) (e + 1) X.restrict ∘ₗ twist.snd

/-- Two elements of the cone with the same components are equal. -/
theorem ext {u v : (lastCone X a c e).carrier} (h1 : fst u = fst v) (h2 : snd u = snd v) :
    u = v :=
  twist.ext h1 h2

variable (X a c e) in
/-- The linear map into the cone with the given two components. -/
def lift {V : Type*} [AddCommGroup V] [Module k V] (f g : V →ₗ[k] X.carrier) :
    V →ₗ[k] (lastCone X a c e).carrier :=
  LinearMap.prod (shiftIn c e X.restrict ∘ₗ f) (shiftIn (c - 2) (e + 1) X.restrict ∘ₗ g)

/-- The first component of the map into the cone with two given components. -/
@[simp]
theorem fst_lift {V : Type*} [AddCommGroup V] [Module k V] (f g : V →ₗ[k] X.carrier) (v : V) :
    fst (lift X a c e f g v) = f v := rfl

/-- The second component of the map into the cone with two given components. -/
@[simp]
theorem snd_lift {V : Type*} [AddCommGroup V] [Module k V] (f g : V →ₗ[k] X.carrier) (v : V) :
    snd (lift X a c e f g v) = g v := rfl

/-- The operators `m ↦ x_i m - m x_i` of the cone act on the first component through those of
`X`. -/
theorem fst_theta (i : Fin n) (u : (lastCone X a c e).carrier) :
    fst ((lastCone X a c e).theta i u) = X.theta i.castSucc (fst u) := rfl

/-- The operators `m ↦ x_i m - m x_i` of the cone act on the second component through those of
`X`. -/
theorem snd_theta (i : Fin n) (u : (lastCone X a c e).carrier) :
    snd ((lastCone X a c e).theta i u) = X.theta i.castSucc (snd u) := rfl

/-- The first component of the differential of the cone. -/
theorem fst_d (u : (lastCone X a c e).carrier) :
    fst ((lastCone X a c e).d u) = ((e.negOnePow : ℤ) : k) • X.d (fst u) := rfl

/-- The second component of the differential of the cone. -/
theorem snd_d (u : (lastCone X a c e).carrier) :
    snd ((lastCone X a c e).d u) = X.xl a.castSucc (fst u) - X.xl (Fin.last n) (fst u) +
      (((e + 1).negOnePow : ℤ) : k) • X.d (snd u) := rfl

/-- An element of the cone has bidegree `(p, q)` exactly when its components have bidegrees
`(p - c, q - e)` and `(p - (c - 2), q - (e + 1))`. -/
theorem mem_piece_iff (p q : ℤ) (u : (lastCone X a c e).carrier) :
    u ∈ (lastCone X a c e).piece p q ↔
      fst u ∈ X.piece (p - c) (q - e) ∧ snd u ∈ X.piece (p - (c - 2)) (q - (e + 1)) := Iff.rfl

end lastCone

end LastCone


namespace Fp

variable {n : ℕ} {i j : Fin n} {X : BimoduleComplex k n}

/-- The component `p0` of the operator `m ↦ x_p m - m x_p` on `Fp i j X`. -/
theorem p0_theta (p : Fin n) (u : (Fp i j X).carrier) :
    p0 i j ((Fp i j X).theta p u) = X.theta p (p0 i j u) +
      eps k i j p • (-X.xl i (p0 i j u) - X.xl i (X.xl j (p1 i j u))) := by
  rw [theta_apply, map_sub, p0_xl, p0_xr, theta_apply]
  abel

/-- The component `p1` of the operator `m ↦ x_p m - m x_p` on `Fp i j X`. -/
theorem p1_theta (p : Fin n) (u : (Fp i j X).carrier) :
    p1 i j ((Fp i j X).theta p u) = X.theta p (p1 i j u) +
      eps k i j p • (p0 i j u + X.xl j (p1 i j u)) := by
  rw [theta_apply, map_sub, p1_xl, p1_xr, theta_apply]
  abel

/-- The operators `m ↦ x_p m - m x_p` of `Fp i j X` act on the component `p2` through those of
`X`. -/
theorem p2_theta (p : Fin n) (u : (Fp i j X).carrier) :
    p2 i j ((Fp i j X).theta p u) = X.theta p (p2 i j u) := by
  rw [theta_apply, map_sub, p2_xl, p2_xr, theta_apply]

end Fp

section FpLast

variable {m : ℕ} {X : BimoduleComplex k (m + 2)}

/-- The coefficient of the Demazure operator of the last two variables on one of the first
variables: it is `1` on the second to last variable and `0` otherwise. -/
theorem eps_castSucc (q : Fin (m + 1)) :
    eps k (Fin.last m).castSucc (Fin.last (m + 1)) q.castSucc =
      if q.castSucc = (Fin.last m).castSucc then 1 else 0 := by
  rw [eps, if_neg (Fin.castSucc_lt_last q).ne, sub_zero]

/-- In the model `Fp` of the crossing of the last two strands, after the change of basis of the
Koszul complex, the operators `m ↦ x_q m - m x_q` of the first variables act on the component
`p0` through those of `X`. -/
theorem Fp.p0_shear_theta_castSucc (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    (q : Fin (m + 1)) (u : (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier) :
    Fp.p0 _ _ ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.theta q.castSucc u) =
      X.theta q.castSucc (Fp.p0 _ _ u) := by
  have h0 : X.theta (Fin.last (m + 1)) = 0 := sub_eq_zero.mpr hX
  rw [shear_theta, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, Fp.p0_theta,
    Fp.p0_theta, eps_castSucc, eps_right (Fin.castSucc_lt_last _).ne, h0, LinearMap.zero_apply,
    zero_add, neg_smul, one_smul, smul_neg]
  abel

/-- In the model `Fp` of the crossing of the last two strands, after the change of basis of the
Koszul complex, the operators `m ↦ x_q m - m x_q` of the first variables act on the component
`p1` through those of `X`. -/
theorem Fp.p1_shear_theta_castSucc (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    (q : Fin (m + 1)) (u : (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier) :
    Fp.p1 _ _ ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.theta q.castSucc u) =
      X.theta q.castSucc (Fp.p1 _ _ u) := by
  have h0 : X.theta (Fin.last (m + 1)) = 0 := sub_eq_zero.mpr hX
  rw [shear_theta, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, Fp.p1_theta,
    Fp.p1_theta, eps_castSucc, eps_right (Fin.castSucc_lt_last _).ne, h0, LinearMap.zero_apply,
    zero_add, neg_smul, one_smul, smul_neg]
  abel

/-- In the model `Fp` of the crossing of the last two strands, after the change of basis of the
Koszul complex, the operators `m ↦ x_q m - m x_q` of the first variables act on the component
`p2` through those of `X`. -/
theorem Fp.p2_shear_theta_castSucc (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    (q : Fin (m + 1)) (u : (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier) :
    Fp.p2 _ _ ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.theta q.castSucc u) =
      X.theta q.castSucc (Fp.p2 _ _ u) := by
  have h0 : X.theta (Fin.last (m + 1)) = 0 := sub_eq_zero.mpr hX
  rw [shear_theta, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, Fp.p2_theta,
    Fp.p2_theta, h0, LinearMap.zero_apply, smul_zero, add_zero]

/-- The component `p0` of the operator `m ↦ y m - m y` of the last variable `y` on the model
`Fp` of the crossing of the last two strands. -/
theorem Fp.p0_theta_last (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    (u : (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier) :
    Fp.p0 _ _ ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).theta (Fin.last (m + 1)) u) =
      X.xl (Fin.last m).castSucc (Fp.p0 _ _ u) +
        X.xl (Fin.last m).castSucc (X.xl (Fin.last (m + 1)) (Fp.p1 _ _ u)) := by
  have h0 : X.theta (Fin.last (m + 1)) = 0 := sub_eq_zero.mpr hX
  rw [Fp.p0_theta, eps_right (Fin.castSucc_lt_last _).ne, h0, LinearMap.zero_apply, zero_add,
    neg_smul, one_smul]
  abel

/-- The component `p1` of the operator `m ↦ y m - m y` of the last variable `y` on the model
`Fp` of the crossing of the last two strands. -/
theorem Fp.p1_theta_last (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    (u : (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier) :
    Fp.p1 _ _ ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).theta (Fin.last (m + 1)) u) =
      -(Fp.p0 _ _ u + X.xl (Fin.last (m + 1)) (Fp.p1 _ _ u)) := by
  have h0 : X.theta (Fin.last (m + 1)) = 0 := sub_eq_zero.mpr hX
  rw [Fp.p1_theta, eps_right (Fin.castSucc_lt_last _).ne, h0, LinearMap.zero_apply, zero_add,
    neg_smul, one_smul]

/-- The component `p2` of the operator `m ↦ y m - m y` of the last variable `y` on the model
`Fp` of the crossing of the last two strands is zero. -/
theorem Fp.p2_theta_last (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    (u : (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier) :
    Fp.p2 _ _ ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).theta (Fin.last (m + 1)) u) =
      0 := by
  have h0 : X.theta (Fin.last (m + 1)) = 0 := sub_eq_zero.mpr hX
  rw [Fp.p2_theta, h0, LinearMap.zero_apply]

end FpLast

namespace Fm

variable {n : ℕ} {i j : Fin n} {X : BimoduleComplex k n}

/-- The operators `m ↦ x_p m - m x_p` of `Fm i j X` act on the component `p0` through those of
`X`. -/
theorem p0_theta (p : Fin n) (u : (Fm i j X).carrier) :
    p0 i j ((Fm i j X).theta p u) = X.theta p (p0 i j u) := by
  rw [theta_apply, map_sub, p0_xl, p0_xr, theta_apply]

/-- The component `p1` of the operator `m ↦ x_p m - m x_p` on `Fm i j X`. -/
theorem p1_theta (p : Fin n) (u : (Fm i j X).carrier) :
    p1 i j ((Fm i j X).theta p u) = X.theta p (p1 i j u) +
      eps k i j p • (-X.xl i (p1 i j u) - X.xl i (X.xl j (p2 i j u))) := by
  rw [theta_apply, map_sub, p1_xl, p1_xr, theta_apply]
  abel

/-- The component `p2` of the operator `m ↦ x_p m - m x_p` on `Fm i j X`. -/
theorem p2_theta (p : Fin n) (u : (Fm i j X).carrier) :
    p2 i j ((Fm i j X).theta p u) = X.theta p (p2 i j u) +
      eps k i j p • (p1 i j u + X.xl j (p2 i j u)) := by
  rw [theta_apply, map_sub, p2_xl, p2_xr, theta_apply]
  abel

end Fm

section FmLast

variable {m : ℕ} {X : BimoduleComplex k (m + 2)}

/-- In the model `Fm` of the inverse crossing of the last two strands, after the change of basis
of the Koszul complex, the operators `m ↦ x_q m - m x_q` of the first variables act on the
component `p0` through those of `X`. -/
theorem Fm.p0_shear_theta_castSucc (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    (q : Fin (m + 1)) (u : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier) :
    Fm.p0 _ _ ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.theta q.castSucc u) =
      X.theta q.castSucc (Fm.p0 _ _ u) := by
  have h0 : X.theta (Fin.last (m + 1)) = 0 := sub_eq_zero.mpr hX
  rw [shear_theta, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, Fm.p0_theta,
    Fm.p0_theta, h0, LinearMap.zero_apply, smul_zero, add_zero]

/-- In the model `Fm` of the inverse crossing of the last two strands, after the change of basis
of the Koszul complex, the operators `m ↦ x_q m - m x_q` of the first variables act on the
component `p1` through those of `X`. -/
theorem Fm.p1_shear_theta_castSucc (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    (q : Fin (m + 1)) (u : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier) :
    Fm.p1 _ _ ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.theta q.castSucc u) =
      X.theta q.castSucc (Fm.p1 _ _ u) := by
  have h0 : X.theta (Fin.last (m + 1)) = 0 := sub_eq_zero.mpr hX
  rw [shear_theta, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, Fm.p1_theta,
    Fm.p1_theta, eps_castSucc, eps_right (Fin.castSucc_lt_last _).ne, h0, LinearMap.zero_apply,
    zero_add, neg_smul, one_smul, smul_neg]
  abel

/-- In the model `Fm` of the inverse crossing of the last two strands, after the change of basis
of the Koszul complex, the operators `m ↦ x_q m - m x_q` of the first variables act on the
component `p2` through those of `X`. -/
theorem Fm.p2_shear_theta_castSucc (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    (q : Fin (m + 1)) (u : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier) :
    Fm.p2 _ _ ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.theta q.castSucc u) =
      X.theta q.castSucc (Fm.p2 _ _ u) := by
  have h0 : X.theta (Fin.last (m + 1)) = 0 := sub_eq_zero.mpr hX
  rw [shear_theta, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, Fm.p2_theta,
    Fm.p2_theta, eps_castSucc, eps_right (Fin.castSucc_lt_last _).ne, h0, LinearMap.zero_apply,
    zero_add, neg_smul, one_smul, smul_neg]
  abel

/-- The component `p0` of the operator `m ↦ y m - m y` of the last variable `y` on the model
`Fm` of the inverse crossing of the last two strands is zero. -/
theorem Fm.p0_theta_last (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    (u : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier) :
    Fm.p0 _ _ ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).theta (Fin.last (m + 1)) u) =
      0 := by
  have h0 : X.theta (Fin.last (m + 1)) = 0 := sub_eq_zero.mpr hX
  rw [Fm.p0_theta, h0, LinearMap.zero_apply]

/-- The component `p1` of the operator `m ↦ y m - m y` of the last variable `y` on the model
`Fm` of the inverse crossing of the last two strands. -/
theorem Fm.p1_theta_last (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    (u : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier) :
    Fm.p1 _ _ ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).theta (Fin.last (m + 1)) u) =
      X.xl (Fin.last m).castSucc (Fm.p1 _ _ u) +
        X.xl (Fin.last m).castSucc (X.xl (Fin.last (m + 1)) (Fm.p2 _ _ u)) := by
  have h0 : X.theta (Fin.last (m + 1)) = 0 := sub_eq_zero.mpr hX
  rw [Fm.p1_theta, eps_right (Fin.castSucc_lt_last _).ne, h0, LinearMap.zero_apply, zero_add,
    neg_smul, one_smul]
  abel

/-- The component `p2` of the operator `m ↦ y m - m y` of the last variable `y` on the model
`Fm` of the inverse crossing of the last two strands. -/
theorem Fm.p2_theta_last (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    (u : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier) :
    Fm.p2 _ _ ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).theta (Fin.last (m + 1)) u) =
      -(Fm.p1 _ _ u + X.xl (Fin.last (m + 1)) (Fm.p2 _ _ u)) := by
  have h0 : X.theta (Fin.last (m + 1)) = 0 := sub_eq_zero.mpr hX
  rw [Fm.p2_theta, eps_right (Fin.castSucc_lt_last _).ne, h0, LinearMap.zero_apply, zero_add,
    neg_smul, one_smul]

end FmLast

end BimoduleComplex

/-- **The positive crossing of the last two strands.** Let `X` be a complex of graded bimodules
over `m + 2` variables on which the last variable `y` acts in the same way on both sides, and
`x` the second to last variable. The triply graded homology of the model `Fp` of `F(σ) ⊗ X`,
for the crossing `σ` of the last two strands, is the triply graded homology, over the first
`m + 1` variables, of the cone of `x - y : X(1) → X(-1)[1]`, in the same tridegree. -/
theorem HHH.nonempty_linearEquiv_Fp_last {m : ℕ} (X : BimoduleComplex k (m + 2))
    (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1))) (a j b : ℤ) :
    Nonempty (HHH (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X) a j b ≃ₗ[k]
      HHH (twist (X.restrict.shift 1 0) (X.restrict.shift (1 - 2) (0 + 1))
        (xlSubLast X (Fin.last m) 1 0)) a j b) := by
  obtain ⟨e₁⟩ :=
    HHH.nonempty_linearEquiv_shear (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X) a j b
  suffices h : Nonempty (HHH (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).shear a j b ≃ₗ[k]
      HHH (lastCone X (Fin.last m) 1 0) a j b) by
    obtain ⟨e₂⟩ := h
    exact ⟨e₁.trans e₂⟩
  have h0 : ∀ (q : Fin (m + 1)) (u : (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier),
      Fp.p0 _ _ ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.theta q.castSucc u) =
        X.theta q.castSucc (Fp.p0 _ _ u) :=
    fun q u => Fp.p0_shear_theta_castSucc hX q u
  have h1 : ∀ (q : Fin (m + 1)) (u : (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier),
      Fp.p1 _ _ ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.theta q.castSucc u) =
        X.theta q.castSucc (Fp.p1 _ _ u) :=
    fun q u => Fp.p1_shear_theta_castSucc hX q u
  have h2 : ∀ (q : Fin (m + 1)) (u : (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier),
      Fp.p2 _ _ ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.theta q.castSucc u) =
        X.theta q.castSucc (Fp.p2 _ _ u) :=
    fun q u => Fp.p2_shear_theta_castSucc hX q u
  have hcomm : ∀ (q : Fin (m + 1)) (x : X.carrier),
      X.theta q.castSucc (X.xl (Fin.last (m + 1)) x) =
        X.xl (Fin.last (m + 1)) (X.theta q.castSucc x) :=
    fun q x => LinearMap.congr_fun (theta_commute_xl q.castSucc (Fin.last (m + 1)) X).eq x
  refine HHH.nonempty_linearEquiv_of_rest (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).shear
    (lastCone X (Fin.last m) 1 0)
    (lastCone.lift X (Fin.last m) 1 0 (Fp.p1 _ _) (Fp.p2 _ _))
    (lastCone.lift X (Fin.last m) 1 0 0 (-Fp.p1 _ _))
    (Fp.lift _ _ (-(X.xl (Fin.last (m + 1)) ∘ₗ lastCone.fst)) lastCone.fst lastCone.snd)
    (-(Fp.i0 _ _ ∘ₗ Fp.p1 _ _)) (Fp.i0 _ _ ∘ₗ Fp.p2 _ _)
    (IsThetaHom.of_castSucc_left (fun q u => lastCone.ext ?_ ?_) fun p q u hu => ?_)
    (IsThetaHom.of_castSucc_right (fun q c => Fp.ext ?_ ?_ ?_) fun p q c hc => ?_)
    (IsThetaHom.of_castSucc_left (fun q u => lastCone.ext ?_ ?_) fun p q u hu => ?_)
    (IsThetaHom.of_castSucc (fun q u => Fp.ext ?_ ?_ ?_) fun p q u hu => ?_)
    (IsThetaHom.of_castSucc (fun q u => Fp.ext ?_ ?_ ?_) fun p q u hu => ?_)
    (fun c => Fp.ext ?_ ?_ ?_) (fun u => Fp.ext ?_ ?_ ?_)
    (fun c => lastCone.ext ?_ ?_) (fun c => Fp.ext ?_ ?_ ?_)
    (fun u => lastCone.ext ?_ ?_) (fun u => Fp.ext ?_ ?_ ?_)
    (fun u => Fp.ext ?_ ?_ ?_) a j b
  -- `π` commutes with the operators of the first variables and has bidegree `(0, 0)`
  · rw [lastCone.fst_lift, lastCone.fst_theta, lastCone.fst_lift]
    exact h1 q u
  · rw [lastCone.snd_lift, lastCone.snd_theta, lastCone.snd_lift]
    exact h2 q u
  · obtain ⟨hu0, hu1, hu2⟩ := (Fp.mem_piece_iff _ _ p q u).mp hu
    rw [lastCone.mem_piece_iff, lastCone.fst_lift, lastCone.snd_lift]
    refine ⟨?_, ?_⟩
    · convert hu1 using 2 <;> ring
    · convert hu2 using 2 <;> ring
  -- `ι` commutes with the operators of the first variables and has bidegree `(0, 0)`
  · rw [Fp.p0_lift]
    refine Eq.trans ?_ (h0 q _).symm
    rw [Fp.p0_lift]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, lastCone.fst_theta, map_neg, hcomm]
  · rw [Fp.p1_lift]
    refine Eq.trans ?_ (h1 q _).symm
    rw [Fp.p1_lift, lastCone.fst_theta]
  · rw [Fp.p2_lift]
    refine Eq.trans ?_ (h2 q _).symm
    rw [Fp.p2_lift, lastCone.snd_theta]
  · obtain ⟨hc1, hc2⟩ := (lastCone.mem_piece_iff p q c).mp hc
    refine (Fp.mem_piece_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩
    · rw [Fp.p0_lift, LinearMap.neg_apply, LinearMap.comp_apply]
      convert neg_mem (X.xl_mem (Fin.last (m + 1)) _ _ _ hc1) using 2 <;> ring
    · rw [Fp.p1_lift]
      convert hc1 using 2 <;> ring
    · rw [Fp.p2_lift]
      convert hc2 using 2 <;> ring
  -- `γ` commutes with the operators of the first variables and has bidegree `(-2, 1)`
  · rw [lastCone.fst_lift, lastCone.fst_theta, lastCone.fst_lift, LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]
  · rw [lastCone.snd_lift, lastCone.snd_theta, lastCone.snd_lift, LinearMap.neg_apply,
      LinearMap.neg_apply, map_neg]
    exact congrArg Neg.neg (h1 q u)
  · obtain ⟨hu0, hu1, hu2⟩ := (Fp.mem_piece_iff _ _ p q u).mp hu
    rw [lastCone.mem_piece_iff, lastCone.fst_lift, lastCone.snd_lift, LinearMap.zero_apply,
      LinearMap.neg_apply]
    refine ⟨zero_mem _, ?_⟩
    convert neg_mem hu1 using 2 <;> ring
  -- `β` commutes with the operators of the first variables and has bidegree `(-2, 0)`
  · refine Eq.trans ?_ (h0 q _).symm
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p0_i0]
    exact congrArg Neg.neg (h1 q u)
  · refine Eq.trans ?_ (h1 q _).symm
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p1_i0, neg_zero, map_zero]
  · refine Eq.trans ?_ (h2 q _).symm
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p2_i0, neg_zero, map_zero]
  · obtain ⟨hu0, hu1, hu2⟩ := (Fp.mem_piece_iff _ _ p q u).mp hu
    refine (Fp.mem_piece_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩
    · simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p0_i0]
      convert neg_mem hu1 using 2 <;> ring
    · simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p1_i0, neg_zero]
      exact zero_mem _
    · simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p2_i0, neg_zero]
      exact zero_mem _
  -- `h` commutes with the operators of the first variables and has bidegree `(0, -1)`
  · refine Eq.trans ?_ (h0 q _).symm
    simp only [LinearMap.comp_apply, Fp.p0_i0]
    exact h2 q u
  · refine Eq.trans ?_ (h1 q _).symm
    simp only [LinearMap.comp_apply, Fp.p1_i0, map_zero]
  · refine Eq.trans ?_ (h2 q _).symm
    simp only [LinearMap.comp_apply, Fp.p2_i0, map_zero]
  · obtain ⟨hu0, hu1, hu2⟩ := (Fp.mem_piece_iff _ _ p q u).mp hu
    refine (Fp.mem_piece_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩
    · simp only [LinearMap.comp_apply, Fp.p0_i0]
      convert hu2 using 2 <;> ring
    · simp only [LinearMap.comp_apply, Fp.p1_i0]
      exact zero_mem _
    · simp only [LinearMap.comp_apply, Fp.p2_i0]
      exact zero_mem _
  -- `θ ι = 0`
  · rw [shear_theta_last, Fp.p0_theta_last hX, Fp.p0_lift, Fp.p1_lift, map_zero]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, neg_add_cancel]
  · rw [shear_theta_last, Fp.p1_theta_last hX, Fp.p0_lift, Fp.p1_lift, map_zero]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, neg_add_cancel, neg_zero]
  · rw [shear_theta_last, Fp.p2_theta_last hX, map_zero]
  -- `h θ = 0`
  · simp only [LinearMap.comp_apply, Fp.p0_i0, map_zero]
    rw [shear_theta_last]
    exact Fp.p2_theta_last hX u
  · simp only [LinearMap.comp_apply, Fp.p1_i0, map_zero]
  · simp only [LinearMap.comp_apply, Fp.p2_i0, map_zero]
  -- `π ι = 1`
  · rw [lastCone.fst_lift, Fp.p1_lift]
  · rw [lastCone.snd_lift, Fp.p2_lift]
  -- `d ι = ι d`
  · rw [Fp.p0_d, Fp.p0_lift, Fp.p0_lift]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, lastCone.fst_d,
      Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul, X.d_xl_apply]
  · rw [Fp.p1_d, Fp.p1_lift, Fp.p1_lift, lastCone.fst_d]
    simp only [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]
  · rw [Fp.p2_d, Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fp.p2_lift, lastCone.snd_d]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, zero_add, Int.negOnePow_one,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul]
    abel
  -- `π d - d π = γ θ`
  · rw [map_sub, lastCone.fst_lift, lastCone.fst_d, lastCone.fst_lift, lastCone.fst_lift,
      Fp.p1_d]
    simp only [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul, sub_self,
      LinearMap.zero_apply]
  · rw [map_sub, lastCone.snd_lift, lastCone.snd_d, lastCone.snd_lift, lastCone.fst_lift,
      lastCone.snd_lift, Fp.p2_d, LinearMap.neg_apply, shear_theta_last, Fp.p1_theta_last hX]
    simp only [zero_add, Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_smul, one_smul]
    abel
  -- `1 - ι π = β θ`
  · rw [map_sub, Fp.p0_lift, shear_theta_last]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p0_i0, lastCone.fst_lift,
      Fp.p1_theta_last hX]
    abel
  · rw [map_sub, Fp.p1_lift, lastCone.fst_lift]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p1_i0, sub_self, neg_zero]
  · rw [map_sub, Fp.p2_lift, lastCone.snd_lift]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p2_i0, sub_self, neg_zero]
  -- `1 - (d h + h d) = θ β`
  · rw [map_sub, map_add, Fp.p0_d, shear_theta_last, Fp.p0_theta_last hX]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p0_i0, Fp.p1_i0, Fp.p2_d,
      map_zero, neg_zero, add_zero]
    abel
  · rw [map_sub, map_add, Fp.p1_d, shear_theta_last, Fp.p1_theta_last hX]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p0_i0, Fp.p1_i0,
      map_zero, neg_zero, add_zero, sub_zero, neg_neg]
  · rw [map_sub, map_add, Fp.p2_d, shear_theta_last, Fp.p2_theta_last hX]
    simp only [LinearMap.comp_apply, Fp.p0_i0, Fp.p1_i0, Fp.p2_i0, map_zero, add_zero, sub_zero,
      sub_self]

/-- **The negative crossing of the last two strands.** Let `X` be a complex of graded bimodules
over `m + 2` variables on which the last variable `y` acts in the same way on both sides, and
`x` the second to last variable. The triply graded homology of the model `Fm` of
`F(σ⁻¹) ⊗ X`, for the crossing `σ` of the last two strands, in tridegree `(a, j, b)`, is the
triply graded homology, over the first `m + 1` variables, of the cone of
`x - y : X(1)[-1] → X(-1)`, in tridegree `(a + 2, j - 1, b)`. -/
theorem HHH.nonempty_linearEquiv_Fm_last {m : ℕ} (X : BimoduleComplex k (m + 2))
    (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1))) (a j b : ℤ) :
    Nonempty (HHH (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X) a j b ≃ₗ[k]
      HHH (twist (X.restrict.shift 1 (-1)) (X.restrict.shift (1 - 2) (-1 + 1))
        (xlSubLast X (Fin.last m) 1 (-1))) (a + 2) (j - 1) b) := by
  obtain ⟨e₁⟩ :=
    HHH.nonempty_linearEquiv_shear (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X) a j b
  suffices h : Nonempty (HHH (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).shear a j b ≃ₗ[k]
      HHH (lastCone X (Fin.last m) 1 (-1)) (a + 2) (j - 1) b) by
    obtain ⟨e₂⟩ := h
    exact ⟨e₁.trans e₂⟩
  have h0 : ∀ (q : Fin (m + 1)) (u : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier),
      Fm.p0 _ _ ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.theta q.castSucc u) =
        X.theta q.castSucc (Fm.p0 _ _ u) :=
    fun q u => Fm.p0_shear_theta_castSucc hX q u
  have h1 : ∀ (q : Fin (m + 1)) (u : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier),
      Fm.p1 _ _ ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.theta q.castSucc u) =
        X.theta q.castSucc (Fm.p1 _ _ u) :=
    fun q u => Fm.p1_shear_theta_castSucc hX q u
  have h2 : ∀ (q : Fin (m + 1)) (u : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier),
      Fm.p2 _ _ ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.theta q.castSucc u) =
        X.theta q.castSucc (Fm.p2 _ _ u) :=
    fun q u => Fm.p2_shear_theta_castSucc hX q u
  have hcomm : ∀ (q : Fin (m + 1)) (x : X.carrier),
      X.theta q.castSucc (X.xl (Fin.last m).castSucc x) =
        X.xl (Fin.last m).castSucc (X.theta q.castSucc x) :=
    fun q x => LinearMap.congr_fun (theta_commute_xl q.castSucc (Fin.last m).castSucc X).eq x
  refine HHH.nonempty_linearEquiv_of_last (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).shear
    (lastCone X (Fin.last m) 1 (-1))
    (lastCone.lift X (Fin.last m) 1 (-1) (Fm.p0 _ _)
      (Fm.p1 _ _ + X.xl (Fin.last m).castSucc ∘ₗ Fm.p2 _ _))
    (Fm.lift _ _ lastCone.fst lastCone.snd 0) (-(Fm.i1 _ _ ∘ₗ lastCone.fst))
    (-(Fm.i1 _ _ ∘ₗ Fm.p2 _ _)) (Fm.i0 _ _ ∘ₗ Fm.p2 _ _)
    (IsThetaHom.of_castSucc_left (fun q u => lastCone.ext ?_ ?_) fun p q u hu => ?_)
    (IsThetaHom.of_castSucc_right (fun q c => Fm.ext ?_ ?_ ?_) fun p q c hc => ?_)
    (IsThetaHom.of_castSucc_right (fun q c => Fm.ext ?_ ?_ ?_) fun p q c hc => ?_)
    (IsThetaHom.of_castSucc (fun q u => Fm.ext ?_ ?_ ?_) fun p q u hu => ?_)
    (IsThetaHom.of_castSucc (fun q u => Fm.ext ?_ ?_ ?_) fun p q u hu => ?_)
    (fun u => lastCone.ext ?_ ?_) (fun u => Fm.ext ?_ ?_ ?_)
    (fun c => lastCone.ext ?_ ?_) (fun u => lastCone.ext ?_ ?_)
    (fun c => Fm.ext ?_ ?_ ?_) (fun u => Fm.ext ?_ ?_ ?_)
    (fun u => Fm.ext ?_ ?_ ?_) a j b
  -- `π` commutes with the operators of the first variables and has bidegree `(0, 0)`
  · rw [lastCone.fst_lift, lastCone.fst_theta, lastCone.fst_lift]
    exact h0 q u
  · rw [lastCone.snd_lift, lastCone.snd_theta, lastCone.snd_lift]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, h1, h2, hcomm]
  · obtain ⟨hu0, hu1, hu2⟩ := (Fm.mem_piece_iff _ _ p q u).mp hu
    rw [lastCone.mem_piece_iff, lastCone.fst_lift, lastCone.snd_lift]
    refine ⟨?_, ?_⟩
    · convert hu0 using 2 <;> ring
    · rw [LinearMap.add_apply, LinearMap.comp_apply]
      refine add_mem ?_ ?_
      · convert hu1 using 2 <;> ring
      · convert X.xl_mem (Fin.last m).castSucc _ _ _ hu2 using 2 <;> ring
  -- `ι` commutes with the operators of the first variables and has bidegree `(0, 0)`
  · rw [Fm.p0_lift]
    refine Eq.trans ?_ (h0 q _).symm
    rw [Fm.p0_lift, lastCone.fst_theta]
  · rw [Fm.p1_lift]
    refine Eq.trans ?_ (h1 q _).symm
    rw [Fm.p1_lift, lastCone.snd_theta]
  · rw [Fm.p2_lift]
    refine Eq.trans ?_ (h2 q _).symm
    rw [Fm.p2_lift, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  · obtain ⟨hc1, hc2⟩ := (lastCone.mem_piece_iff p q c).mp hc
    refine (Fm.mem_piece_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩
    · rw [Fm.p0_lift]
      convert hc1 using 2 <;> ring
    · rw [Fm.p1_lift]
      convert hc2 using 2 <;> ring
    · rw [Fm.p2_lift, LinearMap.zero_apply]
      exact zero_mem _
  -- `κ` commutes with the operators of the first variables and has bidegree `(-2, 1)`
  · refine Eq.trans ?_ (h0 q _).symm
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p0_i1, neg_zero, map_zero]
  · refine Eq.trans ?_ (h1 q _).symm
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p1_i1, lastCone.fst_theta]
  · refine Eq.trans ?_ (h2 q _).symm
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p2_i1, neg_zero, map_zero]
  · obtain ⟨hc1, hc2⟩ := (lastCone.mem_piece_iff p q c).mp hc
    refine (Fm.mem_piece_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩
    · simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p0_i1, neg_zero]
      exact zero_mem _
    · simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p1_i1]
      convert neg_mem hc1 using 2 <;> ring
    · simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p2_i1, neg_zero]
      exact zero_mem _
  -- `β` commutes with the operators of the first variables and has bidegree `(-2, 0)`
  · refine Eq.trans ?_ (h0 q _).symm
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p0_i1, neg_zero, map_zero]
  · refine Eq.trans ?_ (h1 q _).symm
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p1_i1]
    exact congrArg Neg.neg (h2 q u)
  · refine Eq.trans ?_ (h2 q _).symm
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p2_i1, neg_zero, map_zero]
  · obtain ⟨hu0, hu1, hu2⟩ := (Fm.mem_piece_iff _ _ p q u).mp hu
    refine (Fm.mem_piece_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩
    · simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p0_i1, neg_zero]
      exact zero_mem _
    · simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p1_i1]
      convert neg_mem hu2 using 2 <;> ring
    · simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p2_i1, neg_zero]
      exact zero_mem _
  -- `η` commutes with the operators of the first variables and has bidegree `(0, -1)`
  · refine Eq.trans ?_ (h0 q _).symm
    simp only [LinearMap.comp_apply, Fm.p0_i0]
    exact h2 q u
  · refine Eq.trans ?_ (h1 q _).symm
    simp only [LinearMap.comp_apply, Fm.p1_i0, map_zero]
  · refine Eq.trans ?_ (h2 q _).symm
    simp only [LinearMap.comp_apply, Fm.p2_i0, map_zero]
  · obtain ⟨hu0, hu1, hu2⟩ := (Fm.mem_piece_iff _ _ p q u).mp hu
    refine (Fm.mem_piece_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩
    · simp only [LinearMap.comp_apply, Fm.p0_i0]
      convert hu2 using 2 <;> ring
    · simp only [LinearMap.comp_apply, Fm.p1_i0]
      exact zero_mem _
    · simp only [LinearMap.comp_apply, Fm.p2_i0]
      exact zero_mem _
  -- `π θ = 0`
  · rw [lastCone.fst_lift, shear_theta_last, Fm.p0_theta_last hX, map_zero]
  · rw [lastCone.snd_lift, shear_theta_last, LinearMap.add_apply, LinearMap.comp_apply,
      Fm.p1_theta_last hX, Fm.p2_theta_last hX, map_zero, map_neg, map_add]
    abel
  -- `θ η = 0`
  · rw [shear_theta_last, Fm.p0_theta_last hX, map_zero]
  · rw [shear_theta_last, Fm.p1_theta_last hX]
    simp only [LinearMap.comp_apply, Fm.p1_i0, Fm.p2_i0, map_zero, add_zero]
  · rw [shear_theta_last, Fm.p2_theta_last hX]
    simp only [LinearMap.comp_apply, Fm.p1_i0, Fm.p2_i0, map_zero, add_zero, neg_zero]
  -- `π ι = 1`
  · rw [lastCone.fst_lift, Fm.p0_lift]
  · rw [lastCone.snd_lift, LinearMap.add_apply, LinearMap.comp_apply, Fm.p1_lift, Fm.p2_lift,
      LinearMap.zero_apply, map_zero, add_zero]
  -- `π d = d π`
  · rw [lastCone.fst_lift, lastCone.fst_d, lastCone.fst_lift, Fm.p0_d]
    simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_smul, one_smul]
  · rw [lastCone.snd_lift, lastCone.snd_d, lastCone.snd_lift, lastCone.fst_lift,
      LinearMap.add_apply, LinearMap.comp_apply, Fm.p1_d, Fm.p2_d, LinearMap.add_apply,
      LinearMap.comp_apply]
    simp only [neg_add_cancel, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul,
      map_add, X.d_xl_apply]
    abel
  -- `d ι - ι d = θ κ`
  · rw [map_sub, Fm.p0_d, Fm.p0_lift, Fm.p0_lift, lastCone.fst_d, shear_theta_last,
      Fm.p0_theta_last hX]
    simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_smul, one_smul, sub_self]
  · rw [map_sub, Fm.p1_d, Fm.p0_lift, Fm.p1_lift, Fm.p1_lift, lastCone.snd_d, shear_theta_last,
      Fm.p1_theta_last hX]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p1_i1, Fm.p2_i1,
      neg_add_cancel, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul, map_zero,
      neg_zero, add_zero]
    abel
  · rw [map_sub, Fm.p2_d, Fm.p0_lift, Fm.p2_lift, Fm.p2_lift, shear_theta_last,
      Fm.p2_theta_last hX]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p1_i1, Fm.p2_i1,
      LinearMap.zero_apply, map_zero, neg_zero, add_zero, sub_zero, neg_neg]
  -- `1 - ι π = θ β`
  · rw [map_sub, Fm.p0_lift, lastCone.fst_lift, shear_theta_last, Fm.p0_theta_last hX, sub_self]
  · rw [map_sub, Fm.p1_lift, lastCone.snd_lift, shear_theta_last, Fm.p1_theta_last hX]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.add_apply, map_neg,
      Fm.p1_i1, Fm.p2_i1, map_zero, neg_zero, add_zero]
    abel
  · rw [map_sub, Fm.p2_lift, shear_theta_last, Fm.p2_theta_last hX]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p1_i1, Fm.p2_i1,
      LinearMap.zero_apply, map_zero, neg_zero, add_zero, sub_zero, neg_neg]
  -- `1 - (d η + η d) = β θ`
  · rw [map_sub, map_add, Fm.p0_d]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p0_i0, Fm.p0_i1, Fm.p2_d,
      neg_zero]
    abel
  · rw [map_sub, map_add, Fm.p1_d, shear_theta_last]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p0_i0, Fm.p1_i0, Fm.p1_i1,
      Fm.p2_theta_last hX, map_zero, add_zero, neg_neg]
    abel
  · rw [map_sub, map_add, Fm.p2_d]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p0_i0, Fm.p2_i0, Fm.p2_i1,
      map_zero, add_zero, neg_zero, sub_self]

end Soergel
