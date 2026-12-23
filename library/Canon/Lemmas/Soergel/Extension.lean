import Canon.Soergel.Basic
import Canon.Lemmas.Soergel.Internal

/-!
# Adding a variable to a complex of graded bimodules

For a complex `M` of graded bimodules over the polynomial ring in `n` variables,
`Soergel.BimoduleComplex.extend M` is the complex `M[y]` over the polynomial ring in `n + 1`
variables: polynomials in a new variable `y`, the last one, with coefficients in `M`. The new
variable acts by multiplication by `y` on both sides, the old ones act on the coefficients, and
`y` has degree two. For the Rouquier complex of a braid word on `n` strands this is the Rouquier
complex of the same word read on `n + 1` strands.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- Multiplication by the variable `y` on the polynomials in `y` with coefficients in a module:
the coefficient of `y ^ m` becomes the coefficient of `y ^ (m + 1)`. -/
def mulVar (V : Type) [AddCommGroup V] [Module k V] : (ℕ →₀ V) →ₗ[k] (ℕ →₀ V) :=
  Finsupp.lmapDomain V k (· + 1)

section MulVar

variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Multiplication by `y` sends `v y ^ m` to `v y ^ (m + 1)`. -/
@[simp]
theorem mulVar_single (m : ℕ) (v : V) :
    mulVar (k := k) V (Finsupp.single m v) = Finsupp.single (m + 1) v := by
  simp [mulVar]

/-- The coefficient of `y ^ (m + 1)` in `y f` is the coefficient of `y ^ m` in `f`. -/
@[simp]
theorem mulVar_apply_succ (f : ℕ →₀ V) (m : ℕ) : mulVar (k := k) V f (m + 1) = f m := by
  simp only [mulVar, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_apply (add_left_injective 1) f m

/-- The constant coefficient of `y f` is zero. -/
@[simp]
theorem mulVar_apply_zero (f : ℕ →₀ V) : mulVar (k := k) V f 0 = 0 := by
  simp only [mulVar, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)

/-- Multiplication by `y` commutes with a linear map applied to the coefficients. -/
theorem mulVar_mapRange (g : V →ₗ[k] W) (f : ℕ →₀ V) :
    mulVar (k := k) W (Finsupp.mapRange.linearMap g f) =
      Finsupp.mapRange.linearMap g (mulVar (k := k) V f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, hf, hf']
  | single m v => simp

end MulVar

variable (M : BimoduleComplex k n)

/-- The polynomials in `y` with coefficients in `M` of internal degree `a` and homological
degree `b`: the coefficient of `y ^ m` has internal degree `a - 2 m`. -/
def extendPiece (a b : ℤ) : Submodule k (ℕ →₀ M.carrier) where
  carrier := {f | ∀ m : ℕ, f m ∈ M.piece (a - 2 * m) b}
  add_mem' hf hg m := add_mem (hf m) (hg m)
  zero_mem' _ := zero_mem _
  smul_mem' c _ hf m := Submodule.smul_mem _ c (hf m)

/-- The monomial `v y ^ m` with `v` of internal degree `a` has internal degree `a + 2 m`. -/
theorem single_mem_extendPiece {a b : ℤ} (m : ℕ) {v : M.carrier} (hv : v ∈ M.piece a b) :
    Finsupp.single m v ∈ M.extendPiece (a + 2 * m) b := by
  intro m'
  by_cases h : m = m'
  · subst h
    rw [Finsupp.single_eq_same, add_sub_cancel_right]
    exact hv
  · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
    exact zero_mem _

/-- A linear map of bidegree `(c, e)` applied to the coefficients has bidegree `(c, e)`. -/
theorem mapRange_mem_extendPiece {N : BimoduleComplex k n} {g : M.carrier →ₗ[k] N.carrier}
    {c e : ℤ} (hg : ∀ a b m, m ∈ M.piece a b → g m ∈ N.piece (a + c) (b + e)) {a b : ℤ}
    {f : ℕ →₀ M.carrier} (hf : f ∈ M.extendPiece a b) :
    Finsupp.mapRange.linearMap g f ∈ N.extendPiece (a + c) (b + e) := by
  intro m
  have := hg _ _ _ (hf m)
  rw [show a - 2 * (m : ℤ) + c = a + c - 2 * m by ring] at this
  simpa using this

/-- Multiplication by `y` raises the internal degree by two. -/
theorem mulVar_mem_extendPiece {a b : ℤ} {f : ℕ →₀ M.carrier} (hf : f ∈ M.extendPiece a b) :
    mulVar (k := k) M.carrier f ∈ M.extendPiece (a + 2) b := by
  intro m
  cases m with
  | zero =>
    rw [mulVar_apply_zero]
    exact zero_mem _
  | succ m =>
    rw [mulVar_apply_succ]
    have := hf m
    rwa [show a - 2 * (m : ℤ) = a + 2 - 2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-- The polynomials in `y` with coefficients in `M` are the direct sum of their graded
pieces. -/
theorem isInternal_extendPiece :
    DirectSum.IsInternal (fun p : ℤ × ℤ => M.extendPiece p.1 p.2) := by
  classical
  let P : ℤ × ℤ → Submodule k M.carrier := fun q => M.piece q.1 q.2
  let π : ℤ × ℤ → (ℕ →₀ M.carrier) →ₗ[k] (ℕ →₀ M.carrier) := fun p =>
    Finsupp.lsum ℕ fun m : ℕ =>
      Finsupp.lsingle m ∘ₗ Internal.proj P M.isInternal (p.1 - 2 * m, p.2)
  have hπ : ∀ (p : ℤ × ℤ) (f : ℕ →₀ M.carrier) (m : ℕ),
      π p f m = Internal.proj P M.isInternal (p.1 - 2 * m, p.2) (f m) := by
    intro p f m
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f f' hf hf' => simp only [map_add, Finsupp.add_apply, hf, hf']
    | single m' v =>
      simp only [π, Finsupp.lsum_single, LinearMap.coe_comp, Function.comp_apply,
        Finsupp.lsingle_apply]
      by_cases h : m' = m
      · subst h
        simp
      · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h), map_zero]
  refine Internal.isInternal_of_proj _ ?_ π ?_ ?_
  · rw [eq_top_iff]
    intro f _
    induction f using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add f f' hf hf' => exact add_mem (hf trivial) (hf' trivial)
    | single m v =>
      obtain ⟨s, hs⟩ := Internal.exists_finset_sum_proj P M.isInternal v
      rw [hs, ← Finsupp.lsingle_apply (R := k), map_sum]
      refine sum_mem fun q _ => ?_
      exact Submodule.mem_iSup_of_mem (q.1 + 2 * m, q.2)
        (M.single_mem_extendPiece m (Internal.proj_mem P M.isInternal q v))
  · intro p f hf
    ext m
    rw [hπ]
    exact Internal.proj_of_mem P M.isInternal (hf m)
  · intro p q hpq f hf
    ext m
    rw [hπ, Finsupp.zero_apply]
    refine Internal.proj_of_mem_ne P M.isInternal (i := (p.1 - 2 * m, p.2))
      (j := (q.1 - 2 * m, q.2)) ?_ (hf m)
    intro h
    apply hpq
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    exact Prod.ext (by omega) h2

/-- **Adding a variable.** The complex `M[y]` of graded bimodules over the polynomial ring in
`n + 1` variables: its elements are the polynomials in a new variable `y` with coefficients in
`M`, the first `n` variables act on the coefficients, the last variable acts by multiplication
by `y` on both sides, `y` has internal degree two and the differential acts on the
coefficients. -/
def extend : BimoduleComplex k (n + 1) where
  carrier := ℕ →₀ M.carrier
  xl := Fin.lastCases (mulVar M.carrier) fun p => Finsupp.mapRange.linearMap (M.xl p)
  xr := Fin.lastCases (mulVar M.carrier) fun p => Finsupp.mapRange.linearMap (M.xr p)
  xl_comm i j := by
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        ext m v : 2
        simp
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        ext m v : 2
        simp
      | cast j =>
        ext m v : 2
        simp [M.xl_comm_apply i j]
  xr_comm i j := by
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        ext m v : 2
        simp
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        ext m v : 2
        simp
      | cast j =>
        ext m v : 2
        simp [M.xr_comm_apply i j]
  xl_xr_comm i j := by
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp only [Fin.lastCases_last]
      | cast j =>
        ext m v : 2
        simp
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        ext m v : 2
        simp
      | cast j =>
        ext m v : 2
        simp [M.xl_xr_comm_apply i j]
  piece := M.extendPiece
  isInternal := M.isInternal_extendPiece
  xl_mem i a b f hf := by
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last]
      exact M.mulVar_mem_extendPiece hf
    | cast i =>
      rw [Fin.lastCases_castSucc]
      have := M.mapRange_mem_extendPiece (N := M) (g := M.xl i) (c := 2) (e := 0)
        (fun a b m hm => by simpa using M.xl_mem i a b m hm) hf
      simpa using this
  xr_mem i a b f hf := by
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last]
      exact M.mulVar_mem_extendPiece hf
    | cast i =>
      rw [Fin.lastCases_castSucc]
      have := M.mapRange_mem_extendPiece (N := M) (g := M.xr i) (c := 2) (e := 0)
        (fun a b m hm => by simpa using M.xr_mem i a b m hm) hf
      simpa using this
  d := Finsupp.mapRange.linearMap M.d
  d_xl i := by
    induction i using Fin.lastCases with
    | last =>
      ext m v : 2
      simp
    | cast i =>
      ext m v : 2
      simp [M.d_xl_apply]
  d_xr i := by
    induction i using Fin.lastCases with
    | last =>
      ext m v : 2
      simp
    | cast i =>
      ext m v : 2
      simp [M.d_xr_apply]
  d_mem a b f hf := by
    have := M.mapRange_mem_extendPiece (N := M) (g := M.d) (c := 0) (e := 1)
      (fun a b m hm => by simpa using M.d_mem a b m hm) hf
    simpa using this
  d_comp_d := by
    ext m v : 2
    simp [M.d_d_apply]

/-- The old variables act on `M[y]` from the left through the coefficients. -/
@[simp]
theorem extend_xl_castSucc (p : Fin n) :
    M.extend.xl p.castSucc = Finsupp.mapRange.linearMap (M.xl p) := by
  simp only [extend, Fin.lastCases_castSucc]
  rfl

/-- The new variable acts on `M[y]` from the left by multiplication by `y`. -/
@[simp]
theorem extend_xl_last : M.extend.xl (Fin.last n) = mulVar M.carrier := by
  simp only [extend, Fin.lastCases_last]
  rfl

/-- The old variables act on `M[y]` from the right through the coefficients. -/
@[simp]
theorem extend_xr_castSucc (p : Fin n) :
    M.extend.xr p.castSucc = Finsupp.mapRange.linearMap (M.xr p) := by
  simp only [extend, Fin.lastCases_castSucc]
  rfl

/-- The new variable acts on `M[y]` from the right by multiplication by `y`. -/
@[simp]
theorem extend_xr_last : M.extend.xr (Fin.last n) = mulVar M.carrier := by
  simp only [extend, Fin.lastCases_last]
  rfl

/-- The new variable acts on `M[y]` in the same way from the left and from the right. -/
theorem extend_xl_last_eq_xr_last : M.extend.xl (Fin.last n) = M.extend.xr (Fin.last n) := by
  rw [extend_xl_last, extend_xr_last]

end BimoduleComplex

end Soergel
