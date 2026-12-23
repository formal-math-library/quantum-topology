import Canon.Soergel.Hochschild
import Canon.Lemmas.Soergel.RestrictVariables
import Canon.Lemmas.Soergel.Extension
import Canon.Lemmas.Soergel.Minimal

/-!
# Evaluating the new variable of `M[y]`

For a module `V` with an endomorphism `A`, the polynomials `V[y]` in a variable `y` with
coefficients in `V` carry the evaluation `f ↦ f(A)` (`Soergel.BimoduleComplex.evalVar`) and the
divided difference `f ↦ (f(y) - f(A)) / (y - A)` (`Soergel.BimoduleComplex.divDiff`), with

* `(y - A) ((f(y) - f(A)) / (y - A)) = f(y) - f(A)` (`mulVar_divDiff_sub`),
* `((y - A) f)(A) = 0` (`evalVar_mulVar`, `evalVar_mapRange_self`), and
* the divided difference of `(y - A) f` is `f` (`divDiff_mulVar_sub`).

For a complex `M` of graded bimodules over the polynomial ring in `n` variables and a variable
`x_a`, this gives a strong deformation retraction of the cone of `x_a - y` on `M[y]`, a complex
of graded bimodules over the old variables, onto `M` (`Retract.coneEval`,
`HtpyEquiv.coneEval`): multiplication by `x_a - y` is injective on `M[y]` with cokernel `M`.
The cone is the twisted direct sum of two shifts of `M[y]` with the last variable forgotten
(`restrict`, `xlSubLast`); the general statement about twisted direct sums is
`Retract.ofTwistSplit`.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section Module

variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Evaluation of the variable `y` at an endomorphism `A` of the module of coefficients: the
monomial `v y ^ j` is sent to `A ^ j v`. -/
def evalVar (A : V →ₗ[k] V) : (ℕ →₀ V) →ₗ[k] V :=
  Finsupp.lsum k fun j : ℕ => A ^ j

/-- The evaluation of `v y ^ j` at `A` is `A ^ j v`. -/
@[simp]
theorem evalVar_single (A : V →ₗ[k] V) (j : ℕ) (v : V) :
    evalVar A (Finsupp.single j v) = (A ^ j) v := by
  simp [evalVar]

/-- The divided difference `(f(y) - f(A)) / (y - A)` of a polynomial `f` in `y` with
coefficients in a module, for an endomorphism `A` of the module: the monomial `v y ^ j` is sent
to `∑ i < j, (A ^ (j - 1 - i) v) y ^ i`. -/
def divDiff (A : V →ₗ[k] V) : (ℕ →₀ V) →ₗ[k] (ℕ →₀ V) :=
  Finsupp.lsum k fun j : ℕ => ∑ i ∈ Finset.range j, Finsupp.lsingle i ∘ₗ A ^ (j - 1 - i)

/-- The divided difference of the monomial `v y ^ j`. -/
theorem divDiff_single (A : V →ₗ[k] V) (j : ℕ) (v : V) :
    divDiff A (Finsupp.single j v) =
      ∑ i ∈ Finset.range j, Finsupp.single i ((A ^ (j - 1 - i)) v) := by
  simp [divDiff]

/-- A constant polynomial is its own value. -/
theorem evalVar_single_zero (A : V →ₗ[k] V) (v : V) : evalVar A (Finsupp.single 0 v) = v := by
  rw [evalVar_single, pow_zero, Module.End.one_apply]

/-- The value of `y f` at `A` is `A` applied to the value of `f`. -/
theorem evalVar_mulVar (A : V →ₗ[k] V) (u : ℕ →₀ V) :
    evalVar A (mulVar (k := k) V u) = A (evalVar A u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | single j v =>
    rw [mulVar_single, evalVar_single, evalVar_single, pow_succ', Module.End.mul_apply]

/-- The value at `A` of the polynomial with `A` applied to its coefficients is `A` applied to
the value. -/
theorem evalVar_mapRange_self (A : V →ₗ[k] V) (u : ℕ →₀ V) :
    evalVar A (Finsupp.mapRange.linearMap A u) = A (evalVar A u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | single j v =>
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, evalVar_single, evalVar_single,
      ← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]

/-- The divided difference of a constant polynomial is zero. -/
theorem divDiff_single_zero (A : V →ₗ[k] V) (v : V) : divDiff A (Finsupp.single 0 v) = 0 := by
  rw [divDiff_single, Finset.range_zero, Finset.sum_empty]

/-- `(y - A) ((f(y) - f(A)) / (y - A)) = f(y) - f(A)`. -/
theorem mulVar_divDiff_sub (A : V →ₗ[k] V) (u : ℕ →₀ V) :
    mulVar (k := k) V (divDiff A u) - Finsupp.mapRange.linearMap A (divDiff A u) =
      u - Finsupp.single 0 (evalVar A u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, Finsupp.single_add]
    rw [add_sub_add_comm, hu, hv]
    abel
  | single j v =>
    rw [divDiff_single, map_sum, map_sum, ← Finset.sum_sub_distrib, evalVar_single]
    have h : ∀ i ∈ Finset.range j,
        mulVar (k := k) V (Finsupp.single i ((A ^ (j - 1 - i)) v)) -
            Finsupp.mapRange.linearMap A (Finsupp.single i ((A ^ (j - 1 - i)) v)) =
          Finsupp.single (i + 1) ((A ^ (j - (i + 1))) v) - Finsupp.single i ((A ^ (j - i)) v) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [mulVar_single, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
        ← Module.End.mul_apply, ← pow_succ', show j - 1 - i + 1 = j - i by omega,
        show j - 1 - i = j - (i + 1) by omega]
    rw [Finset.sum_congr rfl h,
      Finset.sum_range_sub (fun i => Finsupp.single i ((A ^ (j - i)) v)) j, Nat.sub_self,
      pow_zero, Module.End.one_apply, Nat.sub_zero]

/-- `((y - A) f(y) - ((y - A) f)(A)) / (y - A) = f(y)`: the divided difference is a left inverse
of the multiplication by `y - A`. -/
theorem divDiff_mulVar_sub (A : V →ₗ[k] V) (u : ℕ →₀ V) :
    divDiff A (mulVar (k := k) V u) - divDiff A (Finsupp.mapRange.linearMap A u) = u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add]
    rw [add_sub_add_comm, hu, hv]
  | single j v =>
    rw [mulVar_single, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, divDiff_single,
      divDiff_single, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      Module.End.one_apply]
    have h : ∀ i ∈ Finset.range j, Finsupp.single i ((A ^ (j - 1 - i)) (A v)) =
        Finsupp.single i ((A ^ (j - i)) v) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [← Module.End.mul_apply, ← pow_succ, show j - 1 - i + 1 = j - i by omega]
    rw [Finset.sum_congr rfl h, add_sub_cancel_left]

/-- Powers of intertwined endomorphisms are intertwined. -/
theorem pow_apply_of_comm {A : V →ₗ[k] V} {B : W →ₗ[k] W} {g : V →ₗ[k] W}
    (h : ∀ v, g (A v) = B (g v)) (j : ℕ) (v : V) : g ((A ^ j) v) = (B ^ j) (g v) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]

/-- Evaluation is natural: a linear map intertwining `A` and `B` sends the value at `A` to the
value at `B` of the image polynomial. -/
theorem evalVar_mapRange {A : V →ₗ[k] V} {B : W →ₗ[k] W} {g : V →ₗ[k] W}
    (h : ∀ v, g (A v) = B (g v)) (u : ℕ →₀ V) :
    evalVar B (Finsupp.mapRange.linearMap g u) = g (evalVar A u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | single j v =>
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, evalVar_single, evalVar_single,
      pow_apply_of_comm h]

/-- The divided difference is natural for linear maps intertwining `A` and `B`. -/
theorem divDiff_mapRange {A : V →ₗ[k] V} {B : W →ₗ[k] W} {g : V →ₗ[k] W}
    (h : ∀ v, g (A v) = B (g v)) (u : ℕ →₀ V) :
    divDiff B (Finsupp.mapRange.linearMap g u) = Finsupp.mapRange.linearMap g (divDiff A u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | single j v =>
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, divDiff_single, divDiff_single,
      map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, pow_apply_of_comm h]

end Module

section Degree

variable (M : BimoduleComplex k n) {A : M.carrier →ₗ[k] M.carrier}

/-- The `j`-th power of an endomorphism of internal degree two has internal degree `2 j`. -/
theorem pow_mem_piece (hA : ∀ a b m, m ∈ M.piece a b → A m ∈ M.piece (a + 2) b) (j : ℕ)
    {a b : ℤ} {m : M.carrier} (hm : m ∈ M.piece a b) : (A ^ j) m ∈ M.piece (a + 2 * j) b := by
  induction j with
  | zero => simpa using hm
  | succ j ih =>
    have := hA _ _ _ ih
    rw [pow_succ', Module.End.mul_apply]
    rwa [show a + 2 * ((j + 1 : ℕ) : ℤ) = a + 2 * j + 2 by push_cast; ring]

/-- Evaluating `y` at an endomorphism of internal degree two preserves the bidegree. -/
theorem evalVar_mem_piece (hA : ∀ a b m, m ∈ M.piece a b → A m ∈ M.piece (a + 2) b) {a b : ℤ}
    {u : ℕ →₀ M.carrier} (hu : u ∈ M.extendPiece a b) : evalVar A u ∈ M.piece a b := by
  rw [evalVar, Finsupp.lsum_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  have := M.pow_mem_piece hA j (hu j)
  rwa [sub_add_cancel] at this

/-- The divided difference at an endomorphism of internal degree two lowers the internal degree
by two. -/
theorem divDiff_mem_extendPiece (hA : ∀ a b m, m ∈ M.piece a b → A m ∈ M.piece (a + 2) b)
    {a b : ℤ} {u : ℕ →₀ M.carrier} (hu : u ∈ M.extendPiece a b) :
    divDiff A u ∈ M.extendPiece (a - 2) b := by
  rw [divDiff, Finsupp.lsum_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  simp only [LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  have := M.single_mem_extendPiece i (M.pow_mem_piece hA (j - 1 - i) (hu j))
  rw [show a - 2 * (j : ℤ) + 2 * ((j - 1 - i : ℕ) : ℤ) + 2 * (i : ℤ) = a - 2 by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring] at this
  exact this

end Degree

/-- A twisted direct sum `A ⊕ B` whose twisting map `φ : A → B` is injective with a bimodule
retraction and with cokernel `N` retracts onto `N`: the data are a projection `ev : B → N` with
a section `ι`, both chain maps of bimodules, with `ev ∘ φ = 0`, and a bimodule map `η : B → A`
of homological degree `-1` that anticommutes with the differentials, with `η ∘ φ = -1`,
`φ ∘ η = ι ∘ ev - 1` and `η ∘ ι = 0`. -/
def Retract.ofTwistSplit {A B N : BimoduleComplex k n} (φ : TwistMap A B)
    (ev : B.carrier →ₗ[k] N.carrier) (ι : N.carrier →ₗ[k] B.carrier)
    (η : B.carrier →ₗ[k] A.carrier) (hev : IsBimodHom B N 0 0 ev) (hι : IsBimodHom N B 0 0 ι)
    (hη : IsBimodHom B A 0 (-1) η) (ev_d : ∀ z, ev (B.d z) = N.d (ev z))
    (ι_d : ∀ x, ι (N.d x) = B.d (ι x)) (η_d : ∀ z, η (B.d z) + A.d (η z) = 0)
    (ev_φ : ∀ x, ev (φ.toFun x) = 0) (ev_ι : ∀ x, ev (ι x) = x)
    (η_φ : ∀ x, η (φ.toFun x) = -x) (φ_η : ∀ z, φ.toFun (η z) = ι (ev z) - z)
    (η_ι : ∀ x, η (ι x) = 0) : Retract (twist A B φ) N where
  incl := twist.inr ∘ₗ ι
  proj := ev ∘ₗ twist.snd
  h := twist.inl ∘ₗ η ∘ₗ twist.snd
  hincl := (twist.inr_isBimodHom.comp hι).congr_deg (by simp) (by simp)
  hproj := (hev.comp twist.snd_isBimodHom).congr_deg (by simp) (by simp)
  hh := (twist.inl_isBimodHom.comp (hη.comp twist.snd_isBimodHom)).congr_deg (by simp) (by simp)
  incl_d x := by
    refine twist.ext ?_ ?_
    · simp only [LinearMap.coe_comp, Function.comp_apply, twist.fst_d, twist.fst_inr, map_zero]
    · simp only [LinearMap.coe_comp, Function.comp_apply, twist.snd_d, twist.snd_inr,
        twist.fst_inr, map_zero, zero_add, ι_d]
  proj_d m := by
    simp only [LinearMap.coe_comp, Function.comp_apply, twist.snd_d, map_add, ev_φ, zero_add,
      ev_d]
  proj_incl x := by
    simp only [LinearMap.coe_comp, Function.comp_apply, twist.snd_inr, ev_ι]
  incl_proj m := by
    refine twist.ext ?_ ?_
    · simp only [LinearMap.coe_comp, Function.comp_apply, map_sub, map_add, twist.fst_d,
        twist.fst_inr, twist.fst_inl, twist.snd_d, η_φ]
      have := η_d (twist.snd m)
      rw [zero_sub, add_comm (A.d _), add_assoc, this, add_zero]
    · simp only [LinearMap.coe_comp, Function.comp_apply, map_sub, map_add, twist.snd_d,
        twist.snd_inr, twist.snd_inl, twist.fst_inl, map_zero, add_zero, φ_η]
  proj_h m := by
    simp only [LinearMap.coe_comp, Function.comp_apply, twist.snd_inl, map_zero]
  h_incl x := by
    simp only [LinearMap.coe_comp, Function.comp_apply, twist.snd_inr, η_ι, map_zero]
  h_h m := by
    simp only [LinearMap.coe_comp, Function.comp_apply, twist.snd_inl, map_zero]


section Restrict

/-- Forgetting the last variable: a complex of graded bimodules over the polynomial ring in
`n + 1` variables, as a complex of graded bimodules over the polynomial ring in the first `n`
variables. -/
abbrev restrict (X : BimoduleComplex k (n + 1)) : BimoduleComplex k n :=
  X.restrictVariables Fin.castSucc

variable (X : BimoduleComplex k (n + 1)) (a : Fin n)

/-- The difference `x_a - x_last` of two left multiplications commutes with the left
multiplications. -/
theorem xl_sub_xl_xl (i : Fin (n + 1)) (x : X.carrier) :
    (X.xl a.castSucc - X.xl (Fin.last n)) (X.xl i x) =
      X.xl i ((X.xl a.castSucc - X.xl (Fin.last n)) x) := by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, X.xl_comm_apply a.castSucc,
    X.xl_comm_apply (Fin.last n)]

/-- The difference `x_a - x_last` of two left multiplications commutes with the right
multiplications. -/
theorem xl_sub_xl_xr (i : Fin (n + 1)) (x : X.carrier) :
    (X.xl a.castSucc - X.xl (Fin.last n)) (X.xr i x) =
      X.xr i ((X.xl a.castSucc - X.xl (Fin.last n)) x) := by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, X.xl_xr_comm_apply, X.xl_xr_comm_apply]

/-- The difference `x_a - x_last` of two left multiplications raises the internal degree by
two. -/
theorem xl_sub_xl_mem {p q : ℤ} {x : X.carrier} (hx : x ∈ X.piece p q) :
    (X.xl a.castSucc - X.xl (Fin.last n)) x ∈ X.piece (p + 2) q :=
  sub_mem (X.xl_mem _ _ _ _ hx) (X.xl_mem _ _ _ _ hx)

/-- The difference `x_a - x_last` of two left multiplications anticommutes with the
differentials of two shifts whose homological degrees differ by one. -/
theorem xl_sub_xl_smul_d (e : ℤ) (x : X.carrier) :
    (X.xl a.castSucc - X.xl (Fin.last n)) (((e.negOnePow : ℤ) : k) • X.d x) +
      ((((e + 1).negOnePow : ℤ) : k)) • X.d ((X.xl a.castSucc - X.xl (Fin.last n)) x) = 0 := by
  have h : X.d ((X.xl a.castSucc - X.xl (Fin.last n)) x) =
      (X.xl a.castSucc - X.xl (Fin.last n)) (X.d x) := by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, X.d_xl_apply, X.d_xl_apply]
  rw [h, map_smul, ← add_smul, Int.negOnePow_succ]
  simp

/-- The difference `x_a - x_last` of the left multiplications by an old variable and by the
last variable, as a twisting map between two shifts of the complex over the old variables. -/
def xlSubLast (c e : ℤ) :
    TwistMap (X.restrict.shift c e) (X.restrict.shift (c - 2) (e + 1)) where
  toFun := shiftIn (c - 2) (e + 1) X.restrict ∘ₗ (X.xl a.castSucc - X.xl (Fin.last n)) ∘ₗ
    shiftOut c e X.restrict
  isBimodHom :=
    { xl := fun p x => xl_sub_xl_xl X a p.castSucc x
      xr := fun p x => xl_sub_xl_xr X a p.castSucc x
      mem := fun p q x hx => by
        have hx' : x ∈ X.piece (p - c) (q - e) := hx
        have h := xl_sub_xl_mem X a hx'
        rw [show p - c + 2 = p + 0 - (c - 2) by ring, show q - e = q + 1 - (e + 1) by ring] at h
        exact h }
  anti x := xl_sub_xl_smul_d X a e x

end Restrict

section Cone

variable (M : BimoduleComplex k n) (a : Fin n)

/-- Evaluation at `x_a` commutes with the left multiplications by the old variables. -/
theorem evalVar_extend_xl (p : Fin n) (z : ℕ →₀ M.carrier) :
    evalVar (M.xl a) (M.extend.xl p.castSucc z) = M.xl p (evalVar (M.xl a) z) := by
  rw [extend_xl_castSucc]
  exact evalVar_mapRange (fun v => M.xl_comm_apply p a v) z

/-- Evaluation at `x_a` commutes with the right multiplications by the old variables. -/
theorem evalVar_extend_xr (p : Fin n) (z : ℕ →₀ M.carrier) :
    evalVar (M.xl a) (M.extend.xr p.castSucc z) = M.xr p (evalVar (M.xl a) z) := by
  rw [extend_xr_castSucc]
  exact evalVar_mapRange (fun v => (M.xl_xr_comm_apply a p v).symm) z

/-- Evaluation at `x_a` commutes with the differentials, up to a common scalar. -/
theorem evalVar_smul_extend_d (c : k) (z : ℕ →₀ M.carrier) :
    evalVar (M.xl a) (c • M.extend.d z) = c • M.d (evalVar (M.xl a) z) := by
  change evalVar (M.xl a) (c • Finsupp.mapRange.linearMap M.d z) = _
  rw [map_smul, evalVar_mapRange (fun v => M.d_xl_apply a v)]

/-- The divided difference at `x_a` commutes with the left multiplications by the old
variables. -/
theorem divDiff_extend_xl (p : Fin n) (z : ℕ →₀ M.carrier) :
    divDiff (M.xl a) (M.extend.xl p.castSucc z) = M.extend.xl p.castSucc (divDiff (M.xl a) z) := by
  rw [extend_xl_castSucc]
  exact divDiff_mapRange (fun v => M.xl_comm_apply p a v) z

/-- The divided difference at `x_a` commutes with the right multiplications by the old
variables. -/
theorem divDiff_extend_xr (p : Fin n) (z : ℕ →₀ M.carrier) :
    divDiff (M.xl a) (M.extend.xr p.castSucc z) = M.extend.xr p.castSucc (divDiff (M.xl a) z) := by
  rw [extend_xr_castSucc]
  exact divDiff_mapRange (fun v => (M.xl_xr_comm_apply a p v).symm) z

/-- The divided difference at `x_a` anticommutes with the differentials of two shifts whose
homological degrees differ by one. -/
theorem divDiff_smul_extend_d (e : ℤ) (z : ℕ →₀ M.carrier) :
    divDiff (M.xl a) ((((e + 1).negOnePow : ℤ) : k) • Finsupp.mapRange.linearMap M.d z) +
      ((e.negOnePow : ℤ) : k) • Finsupp.mapRange.linearMap M.d (divDiff (M.xl a) z) = 0 := by
  rw [map_smul, divDiff_mapRange (fun v => M.d_xl_apply a v), Int.negOnePow_succ]
  simp

/-- The value at `x_a` of `(x_a - y) f` is zero. -/
theorem evalVar_xl_sub_xl (x : ℕ →₀ M.carrier) :
    evalVar (M.xl a) ((M.extend.xl a.castSucc - M.extend.xl (Fin.last n)) x) = 0 := by
  rw [extend_xl_castSucc, extend_xl_last]
  change evalVar (M.xl a) (Finsupp.mapRange.linearMap (M.xl a) x - mulVar M.carrier x) = 0
  rw [map_sub, evalVar_mapRange_self, evalVar_mulVar, sub_self]

/-- The divided difference at `x_a` of `(x_a - y) f` is `-f`. -/
theorem divDiff_xl_sub_xl (x : ℕ →₀ M.carrier) :
    divDiff (M.xl a) ((M.extend.xl a.castSucc - M.extend.xl (Fin.last n)) x) = -x := by
  rw [extend_xl_castSucc, extend_xl_last]
  change divDiff (M.xl a) (Finsupp.mapRange.linearMap (M.xl a) x - mulVar M.carrier x) = -x
  rw [map_sub, ← neg_sub, divDiff_mulVar_sub]

/-- `(x_a - y)` times the divided difference of `f` at `x_a` is `f(x_a) - f`. -/
theorem xl_sub_xl_divDiff (z : ℕ →₀ M.carrier) :
    (M.extend.xl a.castSucc - M.extend.xl (Fin.last n)) (divDiff (M.xl a) z) =
      Finsupp.single 0 (evalVar (M.xl a) z) - z := by
  rw [extend_xl_castSucc, extend_xl_last]
  change Finsupp.mapRange.linearMap (M.xl a) (divDiff (M.xl a) z) -
    mulVar M.carrier (divDiff (M.xl a) z) = _
  rw [← neg_sub, mulVar_divDiff_sub, neg_sub]
  rfl

/-- The constant polynomials are compatible with the left multiplications by the old
variables. -/
theorem single_zero_extend_xl (p : Fin n) (x : M.carrier) :
    (Finsupp.single 0 (M.xl p x) : ℕ →₀ M.carrier) =
      M.extend.xl p.castSucc (Finsupp.single 0 x) := by
  rw [extend_xl_castSucc]
  exact (Finsupp.mapRange_single (f := M.xl p) (hf := map_zero _) (a := 0) (b := x)).symm

/-- The constant polynomials are compatible with the right multiplications by the old
variables. -/
theorem single_zero_extend_xr (p : Fin n) (x : M.carrier) :
    (Finsupp.single 0 (M.xr p x) : ℕ →₀ M.carrier) =
      M.extend.xr p.castSucc (Finsupp.single 0 x) := by
  rw [extend_xr_castSucc]
  exact (Finsupp.mapRange_single (f := M.xr p) (hf := map_zero _) (a := 0) (b := x)).symm

/-- The constant polynomials are compatible with the differentials, up to a common scalar. -/
theorem single_zero_smul_extend_d (c : k) (x : M.carrier) :
    (Finsupp.single 0 (c • M.d x) : ℕ →₀ M.carrier) = c • M.extend.d (Finsupp.single 0 x) := by
  change _ = c • Finsupp.mapRange.linearMap M.d (Finsupp.single 0 x)
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, Finsupp.smul_single]

variable (c e : ℤ)

/-- Evaluation of the new variable at the left multiplication by `x_a`, from a shift of `M[y]`
to the same shift of `M`. -/
def evalCone : (M.extend.restrict.shift c e).carrier →ₗ[k] (M.shift c e).carrier :=
  evalVar (M.xl a)

/-- The constant polynomials, from a shift of `M` to the same shift of `M[y]`. -/
def constCone : (M.shift c e).carrier →ₗ[k] (M.extend.restrict.shift c e).carrier :=
  Finsupp.lsingle 0

/-- The divided difference at the left multiplication by `x_a`, from the second term of the
cone of `x_a - y` on `M[y]` to the first. -/
def divDiffCone :
    (M.extend.restrict.shift (c - 2) (e + 1)).carrier →ₗ[k]
      (M.extend.restrict.shift c e).carrier :=
  divDiff (M.xl a)

/-- Evaluation at `x_a` is a degree-preserving bimodule map over the old variables. -/
theorem evalCone_isBimodHom :
    IsBimodHom (M.extend.restrict.shift c e) (M.shift c e) 0 0 (evalCone M a c e) where
  xl p z := evalVar_extend_xl M a p z
  xr p z := evalVar_extend_xr M a p z
  mem p q z hz := by
    have hz' : z ∈ M.extendPiece (p - c) (q - e) := hz
    have h := M.evalVar_mem_piece (M.xl_mem a) hz'
    rw [← add_zero p, ← add_zero q] at h
    exact h

/-- The inclusion of the constant polynomials is a degree-preserving bimodule map over the old
variables. -/
theorem constCone_isBimodHom :
    IsBimodHom (M.shift c e) (M.extend.restrict.shift c e) 0 0 (constCone M c e) where
  xl p x := single_zero_extend_xl M p x
  xr p x := single_zero_extend_xr M p x
  mem p q x hx := by
    have hx' : x ∈ M.piece (p - c) (q - e) := hx
    have h := M.single_mem_extendPiece 0 hx'
    rw [Nat.cast_zero, mul_zero, add_zero] at h
    rw [← add_zero p, ← add_zero q] at h
    exact h

/-- The divided difference at `x_a` is a bimodule map over the old variables, of homological
degree `-1` between the two terms of the cone. -/
theorem divDiffCone_isBimodHom :
    IsBimodHom (M.extend.restrict.shift (c - 2) (e + 1)) (M.extend.restrict.shift c e) 0 (-1)
      (divDiffCone M a c e) where
  xl p z := divDiff_extend_xl M a p z
  xr p z := divDiff_extend_xr M a p z
  mem p q z hz := by
    have hz' : z ∈ M.extendPiece (p - (c - 2)) (q - (e + 1)) := hz
    have h := M.divDiff_mem_extendPiece (M.xl_mem a) hz'
    rw [show p - (c - 2) - 2 = p + 0 - c by ring, show q - (e + 1) = q + -1 - e by ring] at h
    exact h

/-- **The cone of `x_a - y` on `M[y]` retracts onto `M`.** For a complex `M` of graded bimodules
over `n` variables, the cone of the difference of the left multiplications by `x_a` and by the
new variable `y` on `M[y]`, a complex of graded bimodules over the old variables, has a strong
deformation retraction onto `M` with the gradings of the second term of the cone: evaluation of
`y` at `x_a`, the constant polynomials and the divided difference. -/
def Retract.coneEval :
    Retract (twist (M.extend.restrict.shift c e) (M.extend.restrict.shift (c - 2) (e + 1))
      (xlSubLast M.extend a c e)) (M.shift (c - 2) (e + 1)) :=
  Retract.ofTwistSplit (xlSubLast M.extend a c e) (evalCone M a (c - 2) (e + 1))
    (constCone M (c - 2) (e + 1)) (divDiffCone M a c e)
    (evalCone_isBimodHom M a (c - 2) (e + 1)) (constCone_isBimodHom M (c - 2) (e + 1))
    (divDiffCone_isBimodHom M a c e)
    (fun z => evalVar_smul_extend_d M a _ z)
    (fun x => single_zero_smul_extend_d M _ x)
    (fun z => divDiff_smul_extend_d M a e z)
    (fun x => evalVar_xl_sub_xl M a x)
    (fun x => evalVar_single_zero (M.xl a) x)
    (fun x => divDiff_xl_sub_xl M a x)
    (fun z => xl_sub_xl_divDiff M a z)
    (fun x => divDiff_single_zero (M.xl a) x)

/-- The cone of `x_a - y` on `M[y]` is homotopy equivalent, over the old variables, to `M` with
the gradings of the second term of the cone. -/
theorem HtpyEquiv.coneEval :
    HtpyEquiv (twist (M.extend.restrict.shift c e) (M.extend.restrict.shift (c - 2) (e + 1))
      (xlSubLast M.extend a c e)) (M.shift (c - 2) (e + 1)) :=
  (Retract.coneEval M a c e).htpyEquiv

end Cone

end BimoduleComplex

end Soergel
