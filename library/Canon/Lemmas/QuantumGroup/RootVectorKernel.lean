/-
Root vectors of families in which the symbols `E_j` and `F_j` take the value zero.
-/
import Canon.Lemmas.QuantumGroup.RootVectorMap
import Canon.Lemmas.QuantumGroup.SmallModules

/-!
# Algebra maps that kill the generators `E_i`, `F_i` kill the root vectors

Each braid substitution sends a symbol `E_j` or `F_j` to a sum of products that all contain a
symbol `E_l` or `F_l`.  Hence the root vectors of four families `e`, `f`, `g`, `ginv` with
`e = f = 0` vanish, and an algebra map out of `U_q(𝔤)` that kills all `E_i` and `F_i` kills
every root vector.

* `QuantumGroup.rootVectorE_zero_zero`, `QuantumGroup.rootVectorF_zero_zero`: the root vectors
  of families with `e = f = 0` are zero.
* `QuantumGroup.Uq.map_posRootVector_eq_zero`, `QuantumGroup.Uq.map_negRootVector_eq_zero`: an
  algebra map that kills the `E_i` and the `F_i` kills the root vectors of every word.
* `QuantumGroup.Uq.trivialHom_dividedPower_posRootVector`,
  `QuantumGroup.Uq.trivialHom_dividedPower_negRootVector`: the trivial character is `0` on the
  divided powers `E_γ^(n)`, `F_γ^(n)` with `n ≠ 0`.
-/

namespace QuantumGroup

variable {I : Type*} [DecidableEq I]

section Free

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]

/-- Evaluating the symbols `E_j`, `F_j` at zero after a braid substitution is again an
evaluation with the symbols `E_j`, `F_j` at zero, at other values of the symbols `K_j`,
`K_j⁻¹`. -/
theorem lift_zero_zero_comp_braidSubst (v : kˣ) (C : CartanDatum I) (i : I) (g ginv : I → B) :
    (FreeAlgebra.lift k (Sum.elim (fun _ => (0 : B))
        (Sum.elim (fun _ => (0 : B)) (Sum.elim g ginv)))).comp (braidSubst k v C i) =
      FreeAlgebra.lift k (Sum.elim (fun _ => (0 : B)) (Sum.elim (fun _ => (0 : B)) (Sum.elim
        (fun j => g j * g i ^ (-C.cartan i j).toNat * ginv i ^ (C.cartan i j).toNat)
        (fun j => ginv j * ginv i ^ (-C.cartan i j).toNat * g i ^ (C.cartan i j).toNat)))) := by
  refine FreeAlgebra.hom_ext (funext fun x => ?_)
  rcases x with j | j | j | j
  · by_cases h : j = i <;> simp [braidSubst, h]
  · by_cases h : j = i <;> simp [braidSubst, h]
  · simp [braidSubst]
  · simp [braidSubst]

/-- With the symbols `E_j`, `F_j` evaluated at zero, a symbol `E_j` is sent to zero after any
sequence of braid substitutions. -/
theorem lift_zero_zero_foldr_braidSubst_E (v : kˣ) (C : CartanDatum I) (l : List I) (j : I) :
    ∀ g ginv : I → B, FreeAlgebra.lift k (Sum.elim (fun _ => (0 : B))
        (Sum.elim (fun _ => (0 : B)) (Sum.elim g ginv)))
      (l.foldr (fun i x => braidSubst k v C i x) (FreeAlgebra.ι k (Sum.inl j))) = 0 := by
  induction l with
  | nil => intro g ginv; simp
  | cons i l ih =>
    intro g ginv
    rw [List.foldr_cons, ← AlgHom.comp_apply, lift_zero_zero_comp_braidSubst]
    exact ih _ _

/-- With the symbols `E_j`, `F_j` evaluated at zero, a symbol `F_j` is sent to zero after any
sequence of braid substitutions. -/
theorem lift_zero_zero_foldr_braidSubst_F (v : kˣ) (C : CartanDatum I) (l : List I) (j : I) :
    ∀ g ginv : I → B, FreeAlgebra.lift k (Sum.elim (fun _ => (0 : B))
        (Sum.elim (fun _ => (0 : B)) (Sum.elim g ginv)))
      (l.foldr (fun i x => braidSubst k v C i x) (FreeAlgebra.ι k (Sum.inr (Sum.inl j)))) = 0 := by
  induction l with
  | nil => intro g ginv; simp
  | cons i l ih =>
    intro g ginv
    rw [List.foldr_cons, ← AlgHom.comp_apply, lift_zero_zero_comp_braidSubst]
    exact ih _ _

/-- The root vectors `E_γ` of four families whose first two vanish are zero. -/
theorem rootVectorE_zero_zero (v : kˣ) (C : CartanDatum I) (g ginv : I → B) (w : List I)
    (r : Fin w.length) :
    rootVectorE v C (fun _ => (0 : B)) (fun _ => (0 : B)) g ginv w r = 0 :=
  lift_zero_zero_foldr_braidSubst_E v C _ _ g ginv

/-- The root vectors `F_γ` of four families whose first two vanish are zero. -/
theorem rootVectorF_zero_zero (v : kˣ) (C : CartanDatum I) (g ginv : I → B) (w : List I)
    (r : Fin w.length) :
    rootVectorF v C (fun _ => (0 : B)) (fun _ => (0 : B)) g ginv w r = 0 :=
  lift_zero_zero_foldr_braidSubst_F v C _ _ g ginv

end Free

namespace Uq

variable {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I) {B : Type*} [Ring B] [Algebra k B]

/-- An algebra map out of `U_q(𝔤)` that kills all `E_i` and all `F_i` kills the root vectors
`E_γ` of every word. -/
theorem map_posRootVector_eq_zero (φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] B)
    (hE : ∀ i, φ (E k q (RootDatum.rootLattice C) i) = 0)
    (hF : ∀ i, φ (F k q (RootDatum.rootLattice C) i) = 0) (w : List I) (r : Fin w.length) :
    φ (posRootVector k q C w r) = 0 := by
  rw [posRootVector, map_rootVectorE]
  simp only [hE, hF]
  exact rootVectorE_zero_zero q C _ _ w r

/-- An algebra map out of `U_q(𝔤)` that kills all `E_i` and all `F_i` kills the root vectors
`F_γ` of every word. -/
theorem map_negRootVector_eq_zero (φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] B)
    (hE : ∀ i, φ (E k q (RootDatum.rootLattice C) i) = 0)
    (hF : ∀ i, φ (F k q (RootDatum.rootLattice C) i) = 0) (w : List I) (r : Fin w.length) :
    φ (negRootVector k q C w r) = 0 := by
  rw [negRootVector, map_rootVectorF]
  simp only [hE, hF]
  exact rootVectorF_zero_zero q C _ _ w r

/-- The trivial character of `U_q(𝔤)` is `0` on a divided power `E_γ^(n)`, `n ≠ 0`, of a root
vector, whatever the parameter of the divided power. -/
theorem trivialHom_dividedPower_posRootVector (u : kˣ) (w : List I) (r : Fin w.length) {n : ℕ}
    (hn : n ≠ 0) :
    trivialHom q (RootDatum.rootLattice C) (dividedPowerB u (posRootVector k q C w r) n) = 0 := by
  rw [map_dividedPower, map_posRootVector_eq_zero q C _ (trivialHom_E q _) (trivialHom_F q _),
    dividedPowerB, zero_pow hn, smul_zero]

/-- The trivial character of `U_q(𝔤)` is `0` on a divided power `F_γ^(n)`, `n ≠ 0`, of a root
vector, whatever the parameter of the divided power. -/
theorem trivialHom_dividedPower_negRootVector (u : kˣ) (w : List I) (r : Fin w.length) {n : ℕ}
    (hn : n ≠ 0) :
    trivialHom q (RootDatum.rootLattice C) (dividedPowerB u (negRootVector k q C w r) n) = 0 := by
  rw [map_dividedPower, map_negRootVector_eq_zero q C _ (trivialHom_E q _) (trivialHom_F q _),
    dividedPowerB, zero_pow hn, smul_zero]

end Uq

end QuantumGroup
