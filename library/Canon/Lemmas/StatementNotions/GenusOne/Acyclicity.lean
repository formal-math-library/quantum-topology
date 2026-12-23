/-
The acyclicity lemma for complexes of modules of sufficient depth.
-/
import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.Regular.RegularSequence

/-!
# The acyclicity lemma

Lemmas only: a complex of finite length with homology supported on a closed subset is exact in
positive degrees, if the depth of its term of degree `i` along the subset is at least `i`, and the
homology in degree zero has no section supported there, if the depth is at least `i + 1`.

## Main results

* `StatementNotions.GenusOne.ker_eq_range_of_isWeaklyRegular`: **the acyclicity lemma.**
* `StatementNotions.GenusOne.mem_range_of_isWeaklyRegular`: the homology in degree zero.
-/

universe u

open CategoryTheory Abelian RingTheory.Sequence LinearMap

namespace StatementNotions.GenusOne

variable {R : Type u} [CommRing R]

/-- The third module of a short exact sequence has no `Ext` in a degree, if the second has none in
this degree and the first has none in the next. -/
theorem subsingleton_ext_of_shortExact {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (N : ModuleCat.{u} R) {k : ℕ} (h₁ : Subsingleton (Ext N S.X₁ (k + 1)))
    (h₂ : Subsingleton (Ext N S.X₂ k)) : Subsingleton (Ext N S.X₃ k) :=
  AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
    (Ext.covariant_sequence_exact₃' N hS k (k + 1) rfl)
    ((AddCommGrpCat.isZero_of_iff_subsingleton.mpr h₂).eq_zero_of_src _)
    ((AddCommGrpCat.isZero_of_iff_subsingleton.mpr h₁).eq_zero_of_tgt _)

/-- A module that is killed by a sequence has no `Ext` below its length into a module on which the
sequence is weakly regular. -/
theorem subsingleton_ext_of_isWeaklyRegular (N : ModuleCat.{u} R) (rs : List R)
    (hN : ∀ r ∈ rs, ∀ x : N, r • x = 0) (M : ModuleCat.{u} R) (hM : IsWeaklyRegular M rs) {k : ℕ}
    (hk : k < rs.length) : Subsingleton (Ext N M k) := by
  induction rs generalizing M k with
  | nil => simp at hk
  | cons a rs ih =>
    rw [isWeaklyRegular_cons_iff] at hM
    have ha : ∀ x : N, a • x = 0 := hN a List.mem_cons_self
    obtain _ | k := k
    · have : Subsingleton (N →ₗ[R] M) :=
        subsingleton_of_forall_eq 0 fun f => LinearMap.ext fun x =>
          hM.1 (show a • f x = a • 0 by rw [← map_smul, ha, map_zero, smul_zero])
      exact (Ext.addEquiv₀.trans ModuleCat.homAddEquiv).subsingleton
    · have h := ih (fun r hr => hN r (List.mem_cons_of_mem a hr))
        (ModuleCat.of R (QuotSMulTop a M)) hM.2 (k := k) (by simpa using hk)
      let g := AddCommGrpCat.ofHom ((Ext.mk₀ (M.smulShortComplex a).f).postcomp N
        (add_zero (k + 1)))
      have : Mono g :=
        (Ext.covariant_sequence_exact₁' N hM.1.smulShortComplex_shortExact k (k + 1) rfl).mono_g
          ((AddCommGrpCat.isZero_of_iff_subsingleton.mpr h).eq_zero_of_src _)
      have hg : g = 0 := Ext.postcomp_smul_id_eq_zero_of_mem_annihilator
        (Module.mem_annihilator.2 ha) (k + 1)
      exact AddCommGrpCat.subsingleton_of_isZero (Limits.IsZero.of_mono_eq_zero _ hg)

variable {P : ℕ → Type u} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  (d : ∀ i, P (i + 1) →ₗ[R] P i)

/-- A zero module receives no extensions. -/
theorem subsingleton_ext_of_subsingleton (N : ModuleCat.{u} R) (M : Type u) [AddCommGroup M]
    [Module R M] [Subsingleton M] (k : ℕ) : Subsingleton (Ext N (ModuleCat.of R M) k) :=
  subsingleton_of_forall_eq 0 fun x => by
    rw [← x.comp_mk₀_id, (ModuleCat.isZero_of_subsingleton _).eq_of_src (𝟙 (ModuleCat.of R M)) 0,
      Ext.mk₀_zero, Ext.comp_zero]

/-- The boundaries of a complex that is exact in higher degrees have no `Ext` in low degrees. -/
theorem subsingleton_ext_range {n c : ℕ} (hP : ∀ i, n < i → Subsingleton (P i))
    (N : ModuleCat.{u} R)
    (hN : ∀ i, ∀ k < i + c, Subsingleton (Ext N (ModuleCat.of R (P i)) k)) {i k : ℕ}
    (hd : ∀ j, i ≤ j → ker (d j) = range (d (j + 1))) (hk : k < i + 1 + c) :
    Subsingleton (Ext N (ModuleCat.of R (range (d i))) k) := by
  induction h : n - i generalizing i k with
  | zero =>
    have := hP (i + 1) (by omega)
    have h0 : d i = 0 := LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]
    have : Subsingleton (range (d i)) := by
      rw [h0, range_zero]
      infer_instance
    exact subsingleton_ext_of_subsingleton N _ k
  | succ j ih =>
    refine subsingleton_ext_of_shortExact
      (LinearMap.shortExact_shortComplexKer (d i).surjective_rangeRestrict) N ?_
      (hN _ k (by omega))
    change Subsingleton (Ext N (ModuleCat.of R (ker (d i).rangeRestrict)) (k + 1))
    rw [ker_rangeRestrict, hd i le_rfl]
    exact ih (fun j hj => hd j (by omega)) (by omega) (by omega)

/-- An element that an ideal brings into a submodule lies in it, if the quotient by the ideal has no
homomorphism to the module and no extension by the submodule. -/
theorem mem_of_subsingleton_ext {M : Type u} [AddCommGroup M] [Module R M] (B : Submodule R M)
    (I : Ideal R) (h₀ : Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R M) 0))
    (h₁ : Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R B) 1)) {x : M}
    (hx : ∀ r ∈ I, r • x ∈ B) : x ∈ B := by
  have h : Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R (M ⧸ B)) 0) := by
    refine subsingleton_ext_of_shortExact (LinearMap.shortExact_shortComplexKer B.mkQ_surjective) _
      ?_ h₀
    change Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R (ker B.mkQ)) 1)
    rwa [B.ker_mkQ]
  have : Subsingleton ((R ⧸ I) →ₗ[R] M ⧸ B) :=
    (Ext.addEquiv₀.trans (ModuleCat.homAddEquiv (M := ModuleCat.of R (R ⧸ I))
      (N := ModuleCat.of R (M ⧸ B)))).symm.subsingleton
  have hI : I ≤ ker (toSpanSingleton R (M ⧸ B) (B.mkQ x)) := fun r hr =>
    (Submodule.Quotient.mk_eq_zero B).2 (hx r hr)
  have h : (1 : R) • B.mkQ x = 0 := LinearMap.congr_fun
    (Subsingleton.elim (I.liftQ (toSpanSingleton R (M ⧸ B) (B.mkQ x)) hI) 0) (I.mkQ 1)
  exact (Submodule.Quotient.mk_eq_zero B).1 (by rwa [one_smul] at h)

/-- Let `P` be a complex of finite length that is exact in degrees above `i`, and let `I` be an
ideal with a weakly regular sequence of length `j + c` on the term of degree `j`. If `0 < i + c`,
then every element of degree `i` that a power of `I` brings into the boundaries is a boundary. -/
theorem mem_range_of_forall_smul_mem {n c : ℕ} (hP : ∀ i, n < i → Subsingleton (P i)) {I : Ideal R}
    (hI : ∀ i, ∃ rs : List R, (∀ r ∈ rs, r ∈ I) ∧ i + c ≤ rs.length ∧ IsWeaklyRegular (P i) rs)
    {i : ℕ} (hd : ∀ j, i ≤ j → ker (d j) = range (d (j + 1))) (hi : 0 < i + c) {m : ℕ} {x : P i}
    (hx : ∀ r ∈ I ^ m, r • x ∈ range (d i)) : x ∈ range (d i) := by
  have hext : ∀ i, ∀ k < i + c,
      Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R (P i)) k) := fun i k hk => by
    obtain ⟨rs, hrs, hc, hreg⟩ := hI i
    exact subsingleton_ext_of_isWeaklyRegular _ rs (fun r hr y => Module.mem_annihilator.1
      (by rw [Ideal.annihilator_quotient]; exact hrs r hr) y) _ hreg (hk.trans_le hc)
  induction m generalizing x with
  | zero => simpa using hx 1 (by simp)
  | succ m ih =>
    refine ih fun r hr => mem_of_subsingleton_ext (range (d i)) I (hext i 0 hi)
      (subsingleton_ext_range d hP _ hext hd (by omega)) fun s hs => ?_
    rw [smul_smul]
    exact hx _ (by rw [pow_succ']; exact Ideal.mul_mem_mul hs hr)

/-- **The acyclicity lemma**: let `P` be a complex of finite length, and let `I` be an ideal with a
weakly regular sequence of length `i` on the term of degree `i`, for every `i`. If each cycle of
positive degree is brought into the boundaries by a power of `I`, then `P` is exact in positive
degrees. -/
theorem ker_eq_range_of_isWeaklyRegular {n : ℕ} (hP : ∀ i, n < i → Subsingleton (P i))
    (hd : ∀ i, range (d (i + 1)) ≤ ker (d i)) {I : Ideal R}
    (hI : ∀ i, ∃ rs : List R, (∀ r ∈ rs, r ∈ I) ∧ i ≤ rs.length ∧ IsWeaklyRegular (P i) rs)
    (h : ∀ i, ∀ x ∈ ker (d i), ∃ m, ∀ r ∈ I ^ m, r • x ∈ range (d (i + 1))) (i : ℕ) :
    ker (d i) = range (d (i + 1)) := by
  induction hj : n - i using Nat.strong_induction_on generalizing i with
  | _ j ih =>
    refine (hd i).antisymm' fun x hx => ?_
    obtain ⟨m, hm⟩ := h i x hx
    by_cases hi : n ≤ i
    · have := hP (i + 1) (by omega)
      rw [Subsingleton.elim x 0]
      exact zero_mem _
    · exact mem_range_of_forall_smul_mem d (c := 0) hP hI
        (fun k hk => ih (n - k) (by omega) k rfl) (by omega) hm

/-- The homology in degree zero: if there are weakly regular sequences of length `i + 1` in the
acyclicity lemma, then every element of degree zero that a power of `I` brings into the boundaries
is a boundary. -/
theorem mem_range_of_isWeaklyRegular {n : ℕ} (hP : ∀ i, n < i → Subsingleton (P i))
    (hd : ∀ i, range (d (i + 1)) ≤ ker (d i)) {I : Ideal R}
    (hI : ∀ i, ∃ rs : List R, (∀ r ∈ rs, r ∈ I) ∧ i + 1 ≤ rs.length ∧ IsWeaklyRegular (P i) rs)
    (h : ∀ i, ∀ x ∈ ker (d i), ∃ m, ∀ r ∈ I ^ m, r • x ∈ range (d (i + 1))) {m : ℕ} {x : P 0}
    (hx : ∀ r ∈ I ^ m, r • x ∈ range (d 0)) : x ∈ range (d 0) :=
  mem_range_of_forall_smul_mem d hP hI (fun j _ => ker_eq_range_of_isWeaklyRegular d hP hd
    (fun i => (hI i).imp fun _ hrs => ⟨hrs.1, Nat.le_of_succ_le hrs.2.1, hrs.2.2⟩) h j)
    (by omega) hx

end StatementNotions.GenusOne
