import Canon.Lemmas.Soergel.EvalVar
import Canon.Lemmas.Soergel.Rasmussen.BfunSequence

/-!
# The free cover of `B ⊗ E`

For a complex `E` of graded bimodules over the polynomial ring in `n` variables and two strands
`a ≠ b`, the complex `B ⊗ E = Bfun a b E` is generated from the left by `(1 ⊗ 1) ⊗ E` under
`x_a`. This file makes the statement explicit: `E[t]`, the polynomials in a new variable with
coefficients in `E` on which `x_a` acts from the left as `t`
(`Soergel.BimoduleComplex.freeLeft`), maps to `B ⊗ E` by `t ^ m e ↦ x_a ^ m ((1 ⊗ 1) ⊗ e)`
(`freeLeftToBfun`). The map is compatible with the left multiplications other than `x_b`
(`freeLeftToBfun_xl`) and with the right multiplications (`freeLeftToBfun_xr`), and it carries
the operator `x_a - t` of `E[t]` (`freeLeftTau`, with `x_a` acting on the coefficients) to
`θ_b` when `x_b` acts alike on both sides of `E` (`theta_freeLeftToBfun`) and the multiplication
`B ⊗ E → E` to the evaluation `t ↦ x_a` (`bfunMul_freeLeftToBfun`). On `E[t]` the
sequence `0 → E[t] → E[t] → E → 0` of `x_a - t` and the evaluation `t ↦ x_a` (`freeLeftEval`)
is exact (`freeLeftTau_injective`, `ker_freeLeftEval`, `freeLeftEval_surjective`), and both
maps commute with the variables.

The carrier of `E.freeLeft a` is `ℕ →₀ E.carrier` only up to unfolding `freeLeft`; the lemmas
`freeLeftToBfun_apply`, `freeLeftToBfun_mulVar`, `freeLeftToBfun_mapRange`, `freeLeft_xl_self`,
`freeLeft_xl_of_ne` and `freeLeft_xr` are stated for polynomials and move between the two forms.
-/

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

namespace BimoduleComplex

section Cover

/-- A complex of bimodules over `m` variables as a complex over `n` variables: the `p`-th
variable acts from the left as the variable `L p` and from the right as the variable `R p`. -/
def relabel {m : ℕ} (X : BimoduleComplex k m) (L R : Fin n → Fin m) : BimoduleComplex k n where
  carrier := X.carrier
  xl p := X.xl (L p)
  xr p := X.xr (R p)
  xl_comm p q := X.xl_comm (L p) (L q)
  xr_comm p q := X.xr_comm (R p) (R q)
  xl_xr_comm p q := X.xl_xr_comm (L p) (R q)
  piece := X.piece
  isInternal := X.isInternal
  xl_mem p := X.xl_mem (L p)
  xr_mem p := X.xr_mem (R p)
  d := X.d
  d_xl p := X.d_xl (L p)
  d_xr p := X.d_xr (R p)
  d_mem := X.d_mem
  d_comp_d := X.d_comp_d

/-- The polynomials `E[t]` with coefficients in `E`, with the left multiplication by `x_a`
replaced by the multiplication by `t`; the other variables act on the coefficients. -/
def freeLeft (E : BimoduleComplex k n) (a : Fin n) : BimoduleComplex k n :=
  E.extend.relabel (fun p => if p = a then Fin.last n else p.castSucc) Fin.castSucc

variable (a b : Fin n) (E : BimoduleComplex k n)

/-- On `E[t]` the variable `x_a` acts from the left as the multiplication by `t`. -/
theorem freeLeft_xl_self : (E.freeLeft a).xl a = mulVar E.carrier := by
  show E.extend.xl (if a = a then Fin.last n else a.castSucc) = _
  rw [if_pos rfl, extend_xl_last]

/-- On `E[t]` the variables other than `x_a` act from the left on the coefficients. -/
theorem freeLeft_xl_of_ne {p : Fin n} (hp : p ≠ a) :
    (E.freeLeft a).xl p = Finsupp.mapRange.linearMap (E.xl p) := by
  show E.extend.xl (if p = a then Fin.last n else p.castSucc) = _
  rw [if_neg hp, extend_xl_castSucc]

/-- On `E[t]` the variables act from the right on the coefficients. -/
theorem freeLeft_xr (p : Fin n) :
    (E.freeLeft a).xr p = Finsupp.mapRange.linearMap (E.xr p) :=
  E.extend_xr_castSucc p

/-- The map `E[t] → B ⊗ E`, `t^m e ↦ x_a^m (1 ⊗ 1) ⊗ e`. -/
def freeLeftToBfun : (E.freeLeft a).carrier →ₗ[k] (Bfun a b E).carrier :=
  evalVar ((Bfun a b E).xl a) ∘ₗ
    Finsupp.mapRange.linearMap (Bfun.inl (i := a) (j := b) (X := E))

/-- The operator `x_a - t` on `E[t]`, where `x_a` acts on the coefficients. -/
def freeLeftTau : (E.freeLeft a).carrier →ₗ[k] (E.freeLeft a).carrier :=
  Finsupp.mapRange.linearMap (E.xl a) - mulVar E.carrier

/-- The evaluation `E[t] → E`, `t ↦ x_a`. -/
def freeLeftEval : (E.freeLeft a).carrier →ₗ[k] E.carrier :=
  evalVar (E.xl a)

variable {a b E}

/-- The map `E[t] → B ⊗ E` is the evaluation at the left multiplication by `x_a` of the
polynomial with coefficients `(1 ⊗ 1) ⊗ e`. -/
theorem freeLeftToBfun_apply (u : ℕ →₀ E.carrier) :
    freeLeftToBfun a b E u = evalVar ((Bfun a b E).xl a)
      (Finsupp.mapRange.linearMap (Bfun.inl (i := a) (j := b) (X := E)) u) :=
  rfl

/-- The operator `x_a - t` of `E[t]` on a polynomial. -/
theorem freeLeftTau_apply (u : ℕ →₀ E.carrier) :
    freeLeftTau a E u = Finsupp.mapRange.linearMap (E.xl a) u - mulVar (k := k) E.carrier u :=
  rfl

/-- The evaluation `t ↦ x_a` of a polynomial. -/
theorem freeLeftEval_apply (u : ℕ →₀ E.carrier) : freeLeftEval a E u = evalVar (E.xl a) u :=
  rfl

/-- The map `E[t] → B ⊗ E` carries the multiplication by `t` to the left multiplication by
`x_a`. -/
theorem freeLeftToBfun_mulVar (u : ℕ →₀ E.carrier) :
    freeLeftToBfun a b E (mulVar (k := k) E.carrier u) =
      (Bfun a b E).xl a (freeLeftToBfun a b E u) := by
  rw [freeLeftToBfun_apply, freeLeftToBfun_apply, ← mulVar_mapRange, evalVar_mulVar]

/-- The map `E[t] → B ⊗ E` carries an operator on the coefficients of `E[t]` to an operator of
`B ⊗ E` that extends it along `e ↦ (1 ⊗ 1) ⊗ e` and commutes with the left multiplication by
`x_a`. -/
theorem freeLeftToBfun_mapRange {g : E.carrier →ₗ[k] E.carrier}
    {G : (Bfun a b E).carrier →ₗ[k] (Bfun a b E).carrier}
    (hinl : ∀ e, Bfun.inl (g e) = G (Bfun.inl e))
    (hG : ∀ w, G ((Bfun a b E).xl a w) = (Bfun a b E).xl a (G w)) (u : ℕ →₀ E.carrier) :
    freeLeftToBfun a b E (Finsupp.mapRange.linearMap g u) = G (freeLeftToBfun a b E u) := by
  rw [freeLeftToBfun_apply, freeLeftToBfun_apply, ← evalVar_mapRange hG]
  congr 1
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | single m e =>
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, hinl]

/-- The map `E[t] → B ⊗ E` commutes with the left multiplication by every variable but `x_b`:
`x_a` acts on `E[t]` as `t`, the others act on the coefficients. -/
theorem freeLeftToBfun_xl (hab : a ≠ b) (p : Fin n) (hp : p ≠ b) (u : (E.freeLeft a).carrier) :
    freeLeftToBfun a b E ((E.freeLeft a).xl p u) =
      (Bfun a b E).xl p (freeLeftToBfun a b E u) := by
  change ℕ →₀ E.carrier at u
  by_cases hpa : p = a
  · subst hpa
    rw [freeLeft_xl_self]
    exact freeLeftToBfun_mulVar u
  · rw [freeLeft_xl_of_ne a E hpa]
    refine freeLeftToBfun_mapRange (fun e => ?_) (fun w => (Bfun a b E).xl_comm_apply p a w) u
    refine Bfun.ext ?_ ?_
    · rw [Bfun.fst_xl, eps_of_ne hpa hp, zero_smul, add_zero, Bfun.fst_inl, Bfun.fst_inl]
    · rw [Bfun.snd_xl, eps_of_ne hpa hp, zero_smul, add_zero, Bfun.snd_inl, Bfun.snd_inl,
        map_zero]

/-- The map `E[t] → B ⊗ E` commutes with the right multiplications. -/
theorem freeLeftToBfun_xr (p : Fin n) (u : (E.freeLeft a).carrier) :
    freeLeftToBfun a b E ((E.freeLeft a).xr p u) =
      (Bfun a b E).xr p (freeLeftToBfun a b E u) := by
  change ℕ →₀ E.carrier at u
  rw [freeLeft_xr]
  refine freeLeftToBfun_mapRange (fun e => ?_)
    (fun w => ((Bfun a b E).xl_xr_comm_apply a p w).symm) u
  refine Bfun.ext ?_ ?_
  · rw [Bfun.fst_xr, Bfun.fst_inl, Bfun.fst_inl]
  · rw [Bfun.snd_xr, Bfun.snd_inl, Bfun.snd_inl, map_zero]

/-- On `B ⊗ E`, when `x_b` acts alike on both sides of `E`, the operator `θ_b` is the
multiplication by `x_a` on the factor `E` minus the left multiplication by `x_a`. -/
theorem Bfun.theta_right (hab : a ≠ b) (hE : E.xl b = E.xr b) (w : (Bfun a b E).carrier) :
    (Bfun a b E).theta b w = Bfun.map a b (E.xl a) w - (Bfun a b E).xl a w := by
  refine Bfun.ext ?_ ?_
  · rw [theta, LinearMap.sub_apply, map_sub, map_sub, Bfun.fst_xl, Bfun.fst_xl, Bfun.fst_xr,
      Bfun.fst_map, eps_left hab, eps_right hab, ← hE]
    module
  · rw [theta, LinearMap.sub_apply, map_sub, map_sub, Bfun.snd_xl, Bfun.snd_xl, Bfun.snd_xr,
      Bfun.snd_map, eps_left hab, eps_right hab, ← hE]
    module

/-- The map `E[t] → B ⊗ E` carries the operator `x_a - t` of `E[t]` to `θ_b`, when `x_b` acts
alike on both sides of `E`. -/
theorem theta_freeLeftToBfun (hab : a ≠ b) (hE : E.xl b = E.xr b) (u : (E.freeLeft a).carrier) :
    (Bfun a b E).theta b (freeLeftToBfun a b E u) = freeLeftToBfun a b E (freeLeftTau a E u) := by
  change ℕ →₀ E.carrier at u
  have h1 : freeLeftToBfun a b E (Finsupp.mapRange.linearMap (E.xl a) u) =
      Bfun.map a b (E.xl a) (freeLeftToBfun a b E u) := by
    refine freeLeftToBfun_mapRange (fun e => ?_) (fun w => ?_) u
    · refine Bfun.ext ?_ ?_
      · rw [Bfun.fst_map, Bfun.fst_inl, Bfun.fst_inl]
      · rw [Bfun.snd_map, Bfun.snd_inl, Bfun.snd_inl, map_zero]
    · refine Bfun.ext ?_ ?_
      · rw [Bfun.fst_map, Bfun.fst_xl, Bfun.fst_xl, Bfun.fst_map, Bfun.snd_map]
        simp only [map_add, map_smul, map_sub, map_neg, E.xl_comm_apply a b]
      · rw [Bfun.snd_map, Bfun.snd_xl, Bfun.snd_xl, Bfun.fst_map, Bfun.snd_map]
        simp only [map_add, map_smul, E.xl_comm_apply a b]
  rw [Bfun.theta_right hab hE, freeLeftTau_apply, ← h1, ← freeLeftToBfun_mulVar]
  exact (map_sub (freeLeftToBfun a b E) _ _).symm

/-- The multiplication `B ⊗ E → E` of the image of a polynomial in `E[t]` is its value at
`t = x_a`. -/
theorem bfunMul_freeLeftToBfun (hab : a ≠ b) (u : (E.freeLeft a).carrier) :
    bfunMul a b E (freeLeftToBfun a b E u) = freeLeftEval a E u := by
  change ℕ →₀ E.carrier at u
  have h : ∀ v : ℕ →₀ E.carrier,
      Finsupp.mapRange.linearMap (bfunMul a b E)
        (Finsupp.mapRange.linearMap (Bfun.inl (i := a) (j := b) (X := E)) v) = v := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | single m e =>
      simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
      rw [bfunMul_apply, Bfun.fst_inl, Bfun.snd_inl, map_zero, add_zero]
  have h3 := evalVar_mapRange (fun w => bfunMul_xl hab a w)
    (Finsupp.mapRange.linearMap (Bfun.inl (i := a) (j := b) (X := E)) u)
  rw [h] at h3
  exact h3.symm

/-- The operator `x_a - t` of `E[t]` is the difference of two left multiplications of the
polynomials in a new variable. -/
theorem freeLeftTau_eq :
    freeLeftTau a E = E.extend.xl a.castSucc - E.extend.xl (Fin.last n) := by
  rw [extend_xl_castSucc, extend_xl_last]
  rfl

/-- The operator `x_a - t` of `E[t]` commutes with the left multiplications. -/
theorem freeLeftTau_xl (p : Fin n) (u : (E.freeLeft a).carrier) :
    freeLeftTau a E ((E.freeLeft a).xl p u) = (E.freeLeft a).xl p (freeLeftTau a E u) := by
  rw [freeLeftTau_eq]
  exact xl_sub_xl_xl E.extend a _ u

/-- The operator `x_a - t` of `E[t]` commutes with the right multiplications. -/
theorem freeLeftTau_xr (p : Fin n) (u : (E.freeLeft a).carrier) :
    freeLeftTau a E ((E.freeLeft a).xr p u) = (E.freeLeft a).xr p (freeLeftTau a E u) := by
  rw [freeLeftTau_eq]
  exact xl_sub_xl_xr E.extend a _ u

/-- The evaluation `t ↦ x_a` carries the left multiplications of `E[t]` to those of `E`. -/
theorem freeLeftEval_xl (p : Fin n) (u : (E.freeLeft a).carrier) :
    freeLeftEval a E ((E.freeLeft a).xl p u) = E.xl p (freeLeftEval a E u) := by
  change ℕ →₀ E.carrier at u
  by_cases hpa : p = a
  · subst hpa
    rw [freeLeft_xl_self]
    exact evalVar_mulVar (E.xl p) u
  · rw [freeLeft_xl_of_ne a E hpa]
    exact evalVar_mapRange (fun v => E.xl_comm_apply p a v) u

/-- The evaluation `t ↦ x_a` carries the right multiplications of `E[t]` to those of `E`. -/
theorem freeLeftEval_xr (p : Fin n) (u : (E.freeLeft a).carrier) :
    freeLeftEval a E ((E.freeLeft a).xr p u) = E.xr p (freeLeftEval a E u) :=
  evalVar_extend_xr E a p u

/-- The divided difference at `x_a` is, up to sign, a left inverse of the operator `x_a - t`
of `E[t]`. -/
theorem divDiff_freeLeftTau (u : ℕ →₀ E.carrier) :
    divDiff (E.xl a) (freeLeftTau a E u) = -u := by
  rw [freeLeftTau_apply, map_sub, ← neg_sub, divDiff_mulVar_sub]

/-- The operator `x_a - t` is injective on `E[t]`. -/
theorem freeLeftTau_injective : Function.Injective (freeLeftTau a E) := by
  intro u v h
  change ℕ →₀ E.carrier at u v
  have h' := congrArg (divDiff (E.xl a)) h
  rw [divDiff_freeLeftTau, divDiff_freeLeftTau] at h'
  exact neg_injective h'

/-- The evaluation `t ↦ x_a` maps `E[t]` onto `E`. -/
theorem freeLeftEval_surjective : Function.Surjective (freeLeftEval a E) := fun e =>
  ⟨Finsupp.single 0 e, evalVar_single_zero (E.xl a) e⟩

/-- A polynomial in `E[t]` vanishes at `t = x_a` exactly when it is a multiple of `x_a - t`. -/
theorem ker_freeLeftEval :
    LinearMap.ker (freeLeftEval a E) = LinearMap.range (freeLeftTau a E) := by
  ext u
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hu
    change ℕ →₀ E.carrier at u
    rw [freeLeftEval_apply] at hu
    have h := mulVar_divDiff_sub (E.xl a) u
    rw [hu, Finsupp.single_zero, sub_zero] at h
    refine ⟨-divDiff (E.xl a) u, ?_⟩
    have h2 : freeLeftTau a E (-divDiff (E.xl a) u) = -freeLeftTau a E (divDiff (E.xl a) u) :=
      map_neg (freeLeftTau a E) _
    rw [h2, freeLeftTau_apply]
    exact (neg_sub _ _).trans h
  · rintro ⟨v, rfl⟩
    change ℕ →₀ E.carrier at v
    rw [freeLeftTau_apply, freeLeftEval_apply, map_sub, evalVar_mapRange_self, evalVar_mulVar,
      sub_self]

end Cover

end BimoduleComplex

end Soergel
