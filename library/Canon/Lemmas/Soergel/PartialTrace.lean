import Canon.Lemmas.Soergel.NullHom
import Canon.Lemmas.Soergel.KoszulQuotient
import Canon.Lemmas.Soergel.ExtensionWords

/-!
# The invariants of the last variable

For a complex `N` of graded bimodules over the polynomial ring in `n + 1` variables, the elements
`v` with `y v = v y`, for the last variable `y`, form a complex `N.kerLast` of graded bimodules
over the polynomial ring in the first `n` variables: the kernel of the operator `m ↦ y m - m y`.
This is the part of Hochschild degree zero of the partial trace of the last strand, and it is
right adjoint to adding a variable, on the nose: the homogeneous bimodule maps `M[y] → N` are the
homogeneous bimodule maps `M → N.kerLast` (`IsBimodHom.kerLastRestr`, `kerLastExt`), compatibly
with the differentials and with homotopies. In particular the chain maps `M[y] → N` of a given
bidegree are all null-homotopic exactly when the chain maps `M → N.kerLast` of that bidegree are
(`nullHom_extend_iff`).
-/

noncomputable section

namespace Soergel

namespace Internal

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
variable {ι : Type*} [DecidableEq ι]

/-- A submodule of an internally graded module which is preserved by the projections onto the
pieces is internally graded by its intersections with the pieces. -/
theorem isInternal_comap_subtype (P : ι → Submodule k V) (h : DirectSum.IsInternal P)
    (S : Submodule k V) (hS : ∀ i, ∀ v ∈ S, proj P h i v ∈ S) :
    DirectSum.IsInternal (fun i => (P i).comap S.subtype) := by
  classical
  refine isInternal_of_proj _ ?_ (fun i => (proj P h i).restrict (hS i)) ?_ ?_
  · rw [eq_top_iff]
    rintro ⟨v, hv⟩ -
    obtain ⟨s, hs⟩ := exists_finset_sum_proj P h v
    have hv' : (⟨v, hv⟩ : S) = ∑ i ∈ s, (proj P h i).restrict (hS i) ⟨v, hv⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact hs
    rw [hv']
    refine Submodule.sum_mem _ fun i _ => ?_
    refine Submodule.mem_iSup_of_mem i ?_
    exact proj_mem P h i v
  · rintro i ⟨v, hv⟩ hvi
    apply Subtype.ext
    exact proj_of_mem P h hvi
  · rintro i j hij ⟨v, hv⟩ hvj
    apply Subtype.ext
    exact proj_of_mem_ne P h hij hvj

end Internal

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section KerLast

variable (N : BimoduleComplex k (n + 1))

/-- The elements `v` with `y v = v y`, for the last variable `y`: the kernel of the operator
`m ↦ y m - m y`. -/
def lastKer : Submodule k N.carrier :=
  LinearMap.ker (N.theta (Fin.last n))

/-- An element is an invariant of the last variable exactly when the operator of that variable
kills it. -/
theorem mem_lastKer {x : N.carrier} : x ∈ N.lastKer ↔ N.theta (Fin.last n) x = 0 :=
  LinearMap.mem_ker

/-- On the invariants of the last variable the left and the right multiplication by it agree. -/
theorem xl_last_eq_xr_last_of_mem {x : N.carrier} (hx : x ∈ N.lastKer) :
    N.xl (Fin.last n) x = N.xr (Fin.last n) x :=
  sub_eq_zero.mp (N.mem_lastKer.mp hx)

/-- A linear endomorphism that commutes with the operator of the last variable preserves its
invariants. -/
theorem lastKer_le_comap (T : N.carrier →ₗ[k] N.carrier)
    (hT : ∀ x, N.theta (Fin.last n) (T x) = T (N.theta (Fin.last n) x)) :
    ∀ x ∈ N.lastKer, T x ∈ N.lastKer := by
  intro x hx
  rw [mem_lastKer] at hx ⊢
  rw [hT, hx, map_zero]

/-- The projection onto a piece preserves the invariants of the last variable. -/
theorem proj_mem_lastKer (c : ℤ × ℤ) (v : N.carrier) (hv : v ∈ N.lastKer) :
    Internal.proj (fun p : ℤ × ℤ => N.piece p.1 p.2) N.isInternal c v ∈ N.lastKer := by
  obtain ⟨a, b⟩ := c
  rw [mem_lastKer] at hv ⊢
  rw [← N.proj_theta_last a b v, hv, map_zero]

/-- The invariants of the last variable of a complex of graded bimodules over the polynomial ring
in `n + 1` variables: the kernel of the operator `m ↦ y m - m y` of the last variable `y`, as a
complex of graded bimodules over the polynomial ring in the first `n` variables. -/
def kerLast : BimoduleComplex k n where
  carrier := N.lastKer
  xl i := (N.xl i.castSucc).restrict (N.lastKer_le_comap _ fun x => N.theta_xl _ _ x)
  xr i := (N.xr i.castSucc).restrict (N.lastKer_le_comap _ fun x => N.theta_xr _ _ x)
  xl_comm i j := by
    ext x
    simp [N.xl_comm_apply i.castSucc j.castSucc]
  xr_comm i j := by
    ext x
    simp [N.xr_comm_apply i.castSucc j.castSucc]
  xl_xr_comm i j := by
    ext x
    simp [N.xl_xr_comm_apply i.castSucc j.castSucc]
  piece a b := (N.piece a b).comap N.lastKer.subtype
  isInternal := Internal.isInternal_comap_subtype (fun p : ℤ × ℤ => N.piece p.1 p.2)
    N.isInternal N.lastKer N.proj_mem_lastKer
  xl_mem i a b m hm := N.xl_mem i.castSucc a b m.1 hm
  xr_mem i a b m hm := N.xr_mem i.castSucc a b m.1 hm
  d := N.d.restrict (N.lastKer_le_comap _ fun x => N.theta_d _ x)
  d_xl i := by
    ext x
    simp [N.d_xl_apply]
  d_xr i := by
    ext x
    simp [N.d_xr_apply]
  d_mem a b m hm := N.d_mem a b m.1 hm
  d_comp_d := by
    ext x
    simp [N.d_d_apply]

/-- The inclusion of the invariants of the last variable. -/
def kerLastIncl : N.kerLast.carrier →ₗ[k] N.carrier :=
  N.lastKer.subtype

/-- The inclusion of the invariants of the last variable is injective. -/
theorem kerLastIncl_injective : Function.Injective N.kerLastIncl :=
  Subtype.val_injective

/-- The first `n` variables act on the invariants from the left as they do on `N`. -/
@[simp]
theorem kerLastIncl_xl (i : Fin n) (x : N.kerLast.carrier) :
    N.kerLastIncl (N.kerLast.xl i x) = N.xl i.castSucc (N.kerLastIncl x) := rfl

/-- The first `n` variables act on the invariants from the right as they do on `N`. -/
@[simp]
theorem kerLastIncl_xr (i : Fin n) (x : N.kerLast.carrier) :
    N.kerLastIncl (N.kerLast.xr i x) = N.xr i.castSucc (N.kerLastIncl x) := rfl

/-- The differential of the invariants is that of `N`. -/
@[simp]
theorem kerLastIncl_d (x : N.kerLast.carrier) :
    N.kerLastIncl (N.kerLast.d x) = N.d (N.kerLastIncl x) := rfl

/-- An invariant of the last variable has bidegree `(a, b)` exactly when it has that bidegree in
`N`. -/
theorem mem_kerLast_piece_iff {a b : ℤ} {x : N.kerLast.carrier} :
    x ∈ N.kerLast.piece a b ↔ N.kerLastIncl x ∈ N.piece a b := Iff.rfl

/-- The left and the right multiplication by the last variable agree on the invariants. -/
theorem xl_last_kerLastIncl (x : N.kerLast.carrier) :
    N.xl (Fin.last n) (N.kerLastIncl x) = N.xr (Fin.last n) (N.kerLastIncl x) :=
  N.xl_last_eq_xr_last_of_mem x.2

end KerLast

/-- A homogeneous bimodule map commutes with the operator of the last variable. -/
theorem IsBimodHom.theta_apply {m : ℕ} {M M' : BimoduleComplex k m} {a b : ℤ}
    {f : M.carrier →ₗ[k] M'.carrier} (hf : IsBimodHom M M' a b f) (i : Fin m) (x : M.carrier) :
    M'.theta i (f x) = f (M.theta i x) := by
  rw [BimoduleComplex.theta_apply, BimoduleComplex.theta_apply, map_sub, hf.xl, hf.xr]

section ExtendApi

variable (M : BimoduleComplex k n)

/-- The monomial `m y ^ j` of `M[y]`, as a linear map in the coefficient `m`. -/
def extendSingle (j : ℕ) : M.carrier →ₗ[k] M.extend.carrier :=
  Finsupp.lsingle j

variable {M}

/-- Multiplying a monomial of `M[y]` by `y` on the left raises the exponent by one. -/
@[simp]
theorem extend_xl_last_single (j : ℕ) (m : M.carrier) :
    M.extend.xl (Fin.last n) (M.extendSingle j m) = M.extendSingle (j + 1) m := by
  rw [extend_xl_last]
  exact mulVar_single j m

/-- Multiplying a monomial of `M[y]` by `y` on the right raises the exponent by one. -/
@[simp]
theorem extend_xr_last_single (j : ℕ) (m : M.carrier) :
    M.extend.xr (Fin.last n) (M.extendSingle j m) = M.extendSingle (j + 1) m := by
  rw [extend_xr_last]
  exact mulVar_single j m

/-- The old variables act on a monomial of `M[y]` from the left through its coefficient. -/
@[simp]
theorem extend_xl_castSucc_single (i : Fin n) (j : ℕ) (m : M.carrier) :
    M.extend.xl i.castSucc (M.extendSingle j m) = M.extendSingle j (M.xl i m) := by
  rw [extend_xl_castSucc]
  exact Finsupp.mapRange_single (hf := map_zero _)

/-- The old variables act on a monomial of `M[y]` from the right through its coefficient. -/
@[simp]
theorem extend_xr_castSucc_single (i : Fin n) (j : ℕ) (m : M.carrier) :
    M.extend.xr i.castSucc (M.extendSingle j m) = M.extendSingle j (M.xr i m) := by
  rw [extend_xr_castSucc]
  exact Finsupp.mapRange_single (hf := map_zero _)

/-- The differential of `M[y]` acts on a monomial through its coefficient. -/
@[simp]
theorem extend_d_single (j : ℕ) (m : M.carrier) :
    M.extend.d (M.extendSingle j m) = M.extendSingle j (M.d m) :=
  Finsupp.mapRange_single (hf := map_zero _)

/-- The monomial `m y ^ j` with `m` of internal degree `a` has internal degree `a + 2 j`. -/
theorem extendSingle_mem {a b : ℤ} (j : ℕ) {m : M.carrier} (hm : m ∈ M.piece a b) :
    M.extendSingle j m ∈ M.extend.piece (a + 2 * j) b :=
  M.single_mem_extendPiece j hm

/-- Two linear maps out of `M[y]` that agree on the monomials are equal. -/
theorem extend_hom_ext {V : Type*} [AddCommGroup V] [Module k V]
    {F G : M.extend.carrier →ₗ[k] V}
    (h : ∀ (j : ℕ) (m : M.carrier), F (M.extendSingle j m) = G (M.extendSingle j m)) : F = G :=
  Finsupp.lhom_ext h

/-- A homogeneous element of `M[y]` is a sum of monomials `m y ^ j` of the same bidegree. -/
theorem extend_piece_induction {p q : ℤ} {motive : M.extend.carrier → Prop}
    (single : ∀ (j : ℕ) (m : M.carrier), m ∈ M.piece (p - 2 * j) q →
      motive (M.extendSingle j m))
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y))
    (u : M.extend.carrier) (hu : u ∈ M.extend.piece p q) : motive u := by
  classical
  let f : ℕ →₀ M.carrier := u
  have hf : ∀ j : ℕ, f j ∈ M.piece (p - 2 * j) q := hu
  have hsum : (∑ j ∈ f.support, (M.extendSingle j (f j) : M.extend.carrier)) = u :=
    Finsupp.sum_single f
  rw [← hsum]
  exact Finset.sum_induction _ motive add zero fun j _ => single j (f j) (hf j)

end ExtendApi

section Adjunction

variable {M : BimoduleComplex k n} {N : BimoduleComplex k (n + 1)}

/-- The restriction to the constant polynomials of a homogeneous bimodule map `M[y] → N`: its
values are invariants of the last variable. -/
def IsBimodHom.kerLastRestr {a b : ℤ} {F : M.extend.carrier →ₗ[k] N.carrier}
    (hF : IsBimodHom M.extend N a b F) : M.carrier →ₗ[k] N.kerLast.carrier :=
  LinearMap.codRestrict N.lastKer (F ∘ₗ M.extendSingle 0) fun m => by
    rw [mem_lastKer, LinearMap.comp_apply, hF.theta_apply, BimoduleComplex.theta_apply,
      M.extend_xl_last_eq_xr_last, sub_self, map_zero]

/-- The restriction to the constants sends `m` to the image of the constant polynomial `m`. -/
@[simp]
theorem IsBimodHom.kerLastIncl_kerLastRestr {a b : ℤ} {F : M.extend.carrier →ₗ[k] N.carrier}
    (hF : IsBimodHom M.extend N a b F) (m : M.carrier) :
    N.kerLastIncl (hF.kerLastRestr m) = F (M.extendSingle 0 m) := rfl

/-- The extension to `M[y]` of a linear map from `M` to the invariants of the last variable of
`N`: the monomial `m y ^ j` goes to `y ^ j` times the image of `m`. -/
def kerLastExt (g : M.carrier →ₗ[k] N.kerLast.carrier) : M.extend.carrier →ₗ[k] N.carrier :=
  Finsupp.lsum ℕ fun j : ℕ => ((N.xl (Fin.last n)) ^ j) ∘ₗ N.kerLastIncl ∘ₗ g

/-- The extension sends the monomial `m y ^ j` to `y ^ j` times the image of `m`. -/
@[simp]
theorem kerLastExt_single (g : M.carrier →ₗ[k] N.kerLast.carrier) (j : ℕ) (m : M.carrier) :
    kerLastExt g (M.extendSingle j m) = ((N.xl (Fin.last n)) ^ j) (N.kerLastIncl (g m)) :=
  Finsupp.lsum_single ℕ _ j m

/-- The powers of the left multiplication by the last variable commute with the left
multiplications. -/
theorem pow_xl_last_comm_xl (N : BimoduleComplex k (n + 1)) (j : ℕ) (i : Fin (n + 1))
    (x : N.carrier) :
    ((N.xl (Fin.last n)) ^ j) (N.xl i x) = N.xl i (((N.xl (Fin.last n)) ^ j) x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply, N.xl_comm_apply]

/-- The powers of the left multiplication by the last variable commute with the right
multiplications. -/
theorem pow_xl_last_comm_xr (N : BimoduleComplex k (n + 1)) (j : ℕ) (i : Fin (n + 1))
    (x : N.carrier) :
    ((N.xl (Fin.last n)) ^ j) (N.xr i x) = N.xr i (((N.xl (Fin.last n)) ^ j) x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply, N.xl_xr_comm_apply]

/-- The powers of the left multiplication by the last variable commute with the
differential. -/
theorem pow_xl_last_comm_d (N : BimoduleComplex k (n + 1)) (j : ℕ) (x : N.carrier) :
    ((N.xl (Fin.last n)) ^ j) (N.d x) = N.d (((N.xl (Fin.last n)) ^ j) x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply, N.d_xl_apply]

/-- The `j`-th power of the left multiplication by the last variable raises the internal degree
by `2 j`. -/
theorem pow_xl_last_mem (N : BimoduleComplex k (n + 1)) (j : ℕ) {a b : ℤ} {x : N.carrier}
    (hx : x ∈ N.piece a b) : ((N.xl (Fin.last n)) ^ j) x ∈ N.piece (a + 2 * j) b := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    have := N.xl_mem (Fin.last n) _ _ _ ih
    rwa [show a + 2 * (j : ℤ) + 2 = a + 2 * ((j + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-- The extension to `M[y]` of a homogeneous bimodule map from `M` to the invariants of the last
variable of `N` is a homogeneous bimodule map of the same bidegree. -/
theorem isBimodHom_kerLastExt {a b : ℤ} {g : M.carrier →ₗ[k] N.kerLast.carrier}
    (hg : IsBimodHom M N.kerLast a b g) : IsBimodHom M.extend N a b (kerLastExt g) where
  xl i u := by
    have key : kerLastExt g ∘ₗ M.extend.xl i = N.xl i ∘ₗ kerLastExt g := by
      refine extend_hom_ext fun j m => ?_
      simp only [LinearMap.comp_apply]
      induction i using Fin.lastCases with
      | last =>
        rw [extend_xl_last_single, kerLastExt_single, kerLastExt_single, pow_succ',
          Module.End.mul_apply]
      | cast i =>
        rw [extend_xl_castSucc_single, kerLastExt_single, kerLastExt_single, hg.xl,
          kerLastIncl_xl, pow_xl_last_comm_xl]
    exact LinearMap.congr_fun key u
  xr i u := by
    have key : kerLastExt g ∘ₗ M.extend.xr i = N.xr i ∘ₗ kerLastExt g := by
      refine extend_hom_ext fun j m => ?_
      simp only [LinearMap.comp_apply]
      induction i using Fin.lastCases with
      | last =>
        rw [extend_xr_last_single, kerLastExt_single, kerLastExt_single, pow_succ,
          Module.End.mul_apply, N.xl_last_kerLastIncl, pow_xl_last_comm_xr]
      | cast i =>
        rw [extend_xr_castSucc_single, kerLastExt_single, kerLastExt_single, hg.xr,
          kerLastIncl_xr, pow_xl_last_comm_xr]
    exact LinearMap.congr_fun key u
  mem p q u hu := by
    refine extend_piece_induction (motive := fun u => kerLastExt g u ∈ N.piece (p + a) (q + b))
      (fun j m hm => ?_) ?_ (fun x y hx hy => ?_) u hu
    · rw [kerLastExt_single]
      have h1 := hg.mem _ _ _ hm
      have h2 := pow_xl_last_mem N j (N.mem_kerLast_piece_iff.mp h1)
      rwa [show p - 2 * (j : ℤ) + a + 2 * j = p + a by ring] at h2
    · rw [map_zero]
      exact zero_mem _
    · rw [map_add]
      exact add_mem hx hy

/-- Extending the restriction of a homogeneous bimodule map `M[y] → N` gives the map back. -/
theorem IsBimodHom.kerLastExt_kerLastRestr {a b : ℤ} {F : M.extend.carrier →ₗ[k] N.carrier}
    (hF : IsBimodHom M.extend N a b F) : kerLastExt hF.kerLastRestr = F := by
  refine extend_hom_ext fun j m => ?_
  rw [kerLastExt_single, hF.kerLastIncl_kerLastRestr]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, ← hF.xl, extend_xl_last_single]

/-- Restricting the extension of a homogeneous bimodule map from `M` to the invariants of the
last variable gives the map back. -/
theorem kerLastRestr_kerLastExt {a b : ℤ} {g : M.carrier →ₗ[k] N.kerLast.carrier}
    (hg : IsBimodHom M N.kerLast a b g) : (isBimodHom_kerLastExt hg).kerLastRestr = g := by
  ext m
  apply N.kerLastIncl_injective
  rw [IsBimodHom.kerLastIncl_kerLastRestr, kerLastExt_single]
  simp

/-- The restriction to the constants of a homogeneous bimodule map `M[y] → N` is a homogeneous
bimodule map of the same bidegree from `M` to the invariants of the last variable. -/
theorem IsBimodHom.isBimodHom_kerLastRestr {a b : ℤ} {F : M.extend.carrier →ₗ[k] N.carrier}
    (hF : IsBimodHom M.extend N a b F) : IsBimodHom M N.kerLast a b hF.kerLastRestr where
  xl i m := by
    apply N.kerLastIncl_injective
    rw [kerLastIncl_xl, hF.kerLastIncl_kerLastRestr, hF.kerLastIncl_kerLastRestr, ← hF.xl,
      extend_xl_castSucc_single]
  xr i m := by
    apply N.kerLastIncl_injective
    rw [kerLastIncl_xr, hF.kerLastIncl_kerLastRestr, hF.kerLastIncl_kerLastRestr, ← hF.xr,
      extend_xr_castSucc_single]
  mem p q m hm := by
    refine N.mem_kerLast_piece_iff.mpr ?_
    rw [hF.kerLastIncl_kerLastRestr]
    refine hF.mem p q _ ?_
    have := extendSingle_mem 0 hm
    simpa using this

/-- The extension to `M[y]` of a chain map from `M` to the invariants of the last variable of
`N` is a chain map. -/
theorem isChainMap_kerLastExt {a b : ℤ} {g : M.carrier →ₗ[k] N.kerLast.carrier}
    (hg : IsChainMap M N.kerLast a b g) : IsChainMap M.extend N a b (kerLastExt g) where
  toIsBimodHom := isBimodHom_kerLastExt hg.toIsBimodHom
  d_apply u := by
    have key : N.d ∘ₗ kerLastExt g = ((b.negOnePow : ℤ) : k) • (kerLastExt g ∘ₗ M.extend.d) := by
      refine extend_hom_ext fun j m => ?_
      simp only [LinearMap.comp_apply, LinearMap.smul_apply]
      rw [extend_d_single, kerLastExt_single, kerLastExt_single, ← pow_xl_last_comm_d,
        ← kerLastIncl_d, hg.d_apply, map_smul, map_smul]
    exact LinearMap.congr_fun key u

/-- The restriction to the constants of a chain map `M[y] → N` is a chain map from `M` to the
invariants of the last variable. -/
theorem IsChainMap.isChainMap_kerLastRestr {a b : ℤ} {F : M.extend.carrier →ₗ[k] N.carrier}
    (hF : IsChainMap M.extend N a b F) :
    IsChainMap M N.kerLast a b hF.toIsBimodHom.kerLastRestr where
  toIsBimodHom := hF.toIsBimodHom.isBimodHom_kerLastRestr
  d_apply m := by
    apply N.kerLastIncl_injective
    rw [kerLastIncl_d, IsBimodHom.kerLastIncl_kerLastRestr, map_smul,
      IsBimodHom.kerLastIncl_kerLastRestr, hF.d_apply, extend_d_single]

/-- The extension to `M[y]` of a null-homotopic map from `M` to the invariants of the last
variable of `N` is null-homotopic. -/
theorem isNullHtpy_kerLastExt {a b : ℤ} {g : M.carrier →ₗ[k] N.kerLast.carrier}
    (hg : IsNullHtpy M N.kerLast a b g) : IsNullHtpy M.extend N a b (kerLastExt g) := by
  obtain ⟨h, hh, hgh⟩ := hg
  refine ⟨kerLastExt h, isBimodHom_kerLastExt hh, fun u => ?_⟩
  have key : kerLastExt g = N.d ∘ₗ kerLastExt h +
      ((b.negOnePow : ℤ) : k) • (kerLastExt h ∘ₗ M.extend.d) := by
    refine extend_hom_ext fun j m => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [extend_d_single, kerLastExt_single, kerLastExt_single, kerLastExt_single,
      ← pow_xl_last_comm_d, ← kerLastIncl_d, ← map_smul, ← map_smul, ← map_add, ← map_add, hgh]
  exact LinearMap.congr_fun key u

/-- The restriction to the constants of a null-homotopic map `M[y] → N` is null-homotopic. -/
theorem IsNullHtpy.isNullHtpy_kerLastRestr {a b : ℤ} {F : M.extend.carrier →ₗ[k] N.carrier}
    (hF : IsNullHtpy M.extend N a b F) :
    IsNullHtpy M N.kerLast a b hF.isChainMap.toIsBimodHom.kerLastRestr := by
  obtain ⟨H, hH, hFH⟩ := hF
  refine ⟨hH.kerLastRestr, hH.isBimodHom_kerLastRestr, fun m => ?_⟩
  apply N.kerLastIncl_injective
  rw [IsBimodHom.kerLastIncl_kerLastRestr, hFH, map_add, map_smul, kerLastIncl_d,
    IsBimodHom.kerLastIncl_kerLastRestr, IsBimodHom.kerLastIncl_kerLastRestr, extend_d_single]

/-- **Adjunction.** The chain maps of bidegree `(a, b)` from `M[y]` to `N` are all
null-homotopic exactly when the chain maps of that bidegree from `M` to the invariants of the
last variable of `N` are. -/
theorem nullHom_extend_iff {a b : ℤ} : NullHom M.extend N a b ↔ NullHom M N.kerLast a b := by
  constructor
  · intro h g hg
    have h1 := (h _ (isChainMap_kerLastExt hg)).isNullHtpy_kerLastRestr
    rwa [kerLastRestr_kerLastExt hg.toIsBimodHom] at h1
  · intro h F hF
    have h1 := isNullHtpy_kerLastExt (h _ hF.isChainMap_kerLastRestr)
    rwa [hF.toIsBimodHom.kerLastExt_kerLastRestr] at h1

end Adjunction

end BimoduleComplex

end Soergel
