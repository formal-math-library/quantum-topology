import Canon.Lemmas.Virasoro.OscillatorTorus
import Canon.Lemmas.Virasoro.OuterTensor
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Irreducible highest weight modules of the Virasoro algebra of central charge one

For every complex number `μ` the Fock space `ℂ[x₁, x₂, …]` of a free boson of momentum `μ` is a
module of the Virasoro algebra of central charge `1`, in which the constant polynomial `1` is a
highest weight vector of weight `μ² / 2`.  The submodule that this vector generates has a largest
proper submodule, and the quotient is an irreducible module with a highest weight vector of the
same weight.

## Main definitions and results

* `LieSubmodule.maxAvoiding R L v`: the sum of the Lie submodules without the vector `v`, and
  `LieSubmodule.isIrreducible_lieSpan_mk`: if this sum does not contain `v`, the class of `v`
  generates an irreducible submodule of the quotient by it.
* `VirasoroAlgebra.lieSubalgebra_eq_top`: the elements `L_n` and `C` generate the Virasoro
  algebra; `VirasoroAlgebra.lie_L_lie_L_eq_add`: the Virasoro relation for operators.
* `VirasoroAlgebra.IsHighestWeightVector.lieSpan_toSubmodule`: in a module with a central charge
  the lowering modes alone generate the submodule of a highest weight vector, so in an
  irreducible module the descendants span (`IsHighestWeightVector.vacuumModule_eq_top`).
* `VirasoroAlgebra.lie_L_zero_descendant_eq_smul`, `exists_nat_eq_add_of_mem_vacuumModule`: the
  grading by the eigenvalues of `L_0`; hence a highest weight vector is not spanned by the
  descendants of its proper descendants, and in an irreducible module with a central charge all
  highest weight vectors have the same weight.
* `VirasoroAlgebra.OscillatorModule μ`: the Fock space as a module of the Virasoro algebra.
* `VirasoroAlgebra.FockQuotient μ`, with `FockQuotient.vacuum μ`: the irreducible quotient; it is
  irreducible (`FockQuotient.isIrreducible`) of central charge `1`, its vacuum is a highest
  weight vector of weight `μ² / 2` whose descendants span it, and for `μ = 0` the vacuum is
  not killed by `L_{-2}`.
-/

noncomputable section

/-! ### Cyclic modules and their irreducible quotients -/

namespace LieSubmodule

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]

variable (R L) in
/-- The sum of all Lie submodules that do not contain the vector `v`. -/
def maxAvoiding (v : M) : LieSubmodule R L M :=
  sSup {N | v ∉ N}

omit [LieAlgebra R L] [LieModule R L M] in
/-- A Lie submodule that does not contain `v` lies in the sum of all of them. -/
theorem le_maxAvoiding {N : LieSubmodule R L M} {v : M} (h : v ∉ N) : N ≤ maxAvoiding R L v :=
  le_sSup h

/-- If the sum of all Lie submodules without `v` does not contain `v`, then the Lie submodule
that the class of `v` generates in the quotient by this sum is irreducible. -/
theorem isIrreducible_lieSpan_mk {v : M} (hv : v ∉ maxAvoiding R L v) :
    LieModule.IsIrreducible R L
      (lieSpan R L {(Quotient.mk' (maxAvoiding R L v) v)}) := by
  set N₀ := maxAvoiding R L v
  set S := lieSpan R L {(Quotient.mk' N₀ v)}
  have hπv : Quotient.mk' N₀ v ∈ S := subset_lieSpan rfl
  have : Nontrivial S := ⟨⟨⟨Quotient.mk' N₀ v, hπv⟩, 0, fun h =>
    hv ((Quotient.mk_eq_zero (N := N₀)).1 (congrArg Subtype.val h))⟩⟩
  refine LieModule.IsIrreducible.mk fun P hP => ?_
  have hvP : Quotient.mk' N₀ v ∈ P.map S.incl := by
    by_contra hcon
    have hle : (P.map S.incl).comap (Quotient.mk' N₀) ≤ N₀ :=
      le_maxAvoiding (by rwa [mem_comap])
    refine hP ((LieSubmodule.eq_bot_iff P).2 fun x hx => ?_)
    obtain ⟨m, hm⟩ := Quotient.surjective_mk' N₀ (x : M ⧸ N₀)
    have h1 : m ∈ (P.map S.incl).comap (Quotient.mk' N₀) := by
      rw [mem_comap, hm]
      exact (mem_map _).2 ⟨x, hx, rfl⟩
    have h3 : (x : M ⧸ N₀) = 0 := by
      rw [← hm]
      exact (Quotient.mk_eq_zero (N := N₀)).2 (hle h1)
    exact Subtype.ext h3
  have hS : S ≤ P.map S.incl := lieSpan_le.2 (Set.singleton_subset_iff.2 hvP)
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨y, hy, hyz⟩ := (mem_map _).1 (hS z.2)
  have hyz' : y = z := Subtype.ext hyz
  exact hyz' ▸ hy

end LieSubmodule

namespace Virasoro.Oscillator

open MvPolynomial

/-! ### The grading of the Fock space by the level -/

/-- Only the monomial `1` has level zero. -/
theorem level_eq_zero_iff (s : ℕ →₀ ℕ) : level s = 0 ↔ s = 0 := by
  refine ⟨fun h => Finsupp.ext fun i => ?_, fun h => by rw [h, level, Finsupp.sum_zero_index]⟩
  have h1 := mul_le_level s i
  rw [h] at h1
  rcases Nat.mul_eq_zero.1 (Nat.le_zero.1 h1) with h2 | h2
  · omega
  · exact h2

/-- The first order part of `L 0` multiplies the coefficient of a monomial by its level. -/
theorem coeff_D_zero (s : ℕ →₀ ℕ) (f : Fock) :
    coeff s (D 0 f) = (level s : ℂ) * coeff s f := by
  induction f using MvPolynomial.induction_on' with
  | monomial u a =>
    have h : monomial u a = a • monomial u (1 : ℂ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [h, Derivation.map_smul, D_zero_monomial, coeff_smul, coeff_smul, coeff_smul,
      coeff_monomial]
    split_ifs with hus
    · rw [hus]
      simp only [smul_eq_mul]
      ring
    · simp
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]

/-- A subspace of the Fock space that is stable under the first order part of `L 0` contains
the constant term of each of its elements. -/
theorem C_coeff_zero_mem_of_D_zero_mem (W : Submodule ℂ Fock) (hW : ∀ f ∈ W, D 0 f ∈ W)
    {f : Fock} (hf : f ∈ W) : MvPolynomial.C (coeff 0 f) ∈ W := by
  have key : ∀ n : ℕ, ∀ f ∈ W, (∀ s, n < level s → coeff s f = 0) →
      MvPolynomial.C (coeff 0 f) ∈ W := by
    intro n
    induction n with
    | zero =>
      intro f hf h
      have hfC : f = MvPolynomial.C (coeff 0 f) := by
        ext s
        rw [coeff_C]
        split_ifs with hs
        · rw [hs]
        · exact h s (Nat.pos_of_ne_zero fun h0 => hs ((level_eq_zero_iff s).1 h0).symm)
      rw [← hfC]
      exact hf
    | succ n ih =>
      intro f hf h
      have hg : ((n + 1 : ℕ) : ℂ) • f - D 0 f ∈ W :=
        sub_mem (Submodule.smul_mem _ _ hf) (hW f hf)
      have hcoeff : ∀ s, coeff s (((n + 1 : ℕ) : ℂ) • f - D 0 f) =
          (((n + 1 : ℕ) : ℂ) - (level s : ℂ)) * coeff s f := by
        intro s
        rw [coeff_sub, coeff_smul, coeff_D_zero, smul_eq_mul, sub_mul]
      have h1 := ih _ hg fun s hs => by
        rw [hcoeff]
        rcases Nat.lt_or_ge (n + 1) (level s) with h2 | h2
        · rw [h s h2, mul_zero]
        · rw [show level s = n + 1 by omega, sub_self, zero_mul]
      rw [hcoeff, show level (0 : ℕ →₀ ℕ) = 0 from (level_eq_zero_iff 0).2 rfl, Nat.cast_zero,
        sub_zero, MvPolynomial.C_mul, MvPolynomial.C_mul'] at h1
      have h2 := Submodule.smul_mem W (((n + 1 : ℕ) : ℂ)⁻¹) h1
      rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)), one_smul] at h2
  refine key (f.support.sup level) f hf fun s hs => ?_
  by_contra hne
  exact absurd (Finset.le_sup (f := level) (mem_support_iff.2 hne)) (not_le.2 hs)

end Virasoro.Oscillator

namespace VirasoroAlgebra

/-! ### The generators and the relations -/

/-- A Lie subalgebra of the Virasoro algebra that contains every `L_n` and `C` is everything. -/
theorem lieSubalgebra_eq_top (K : LieSubalgebra ℂ VirasoroAlgebra) (hL : ∀ n, L n ∈ K)
    (hC : C ∈ K) : K = ⊤ := by
  let g : FreeLieAlgebra ℂ (Option ℤ) →ₗ⁅ℂ⁆ K :=
    FreeLieAlgebra.lift ℂ fun i : Option ℤ =>
      (⟨i.elim C L, by
        cases i with
        | none => exact hC
        | some n => exact hL n⟩ : K)
  have hg : K.incl.comp g = mk := by
    apply FreeLieAlgebra.hom_ext
    intro i
    cases i <;> simp [g, L, C]
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ x
  have : mk y = K.incl (g y) := by rw [← hg]; rfl
  exact this ▸ (g y).2

/-- The bracket of two generators `L_m`, `L_n` of the Virasoro algebra. -/
theorem lie_L_L_eq_add (m n : ℤ) :
    ⁅L m, L n⁆ = ((m - n : ℤ) : ℂ) • L (m + n) +
      (if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) / 12 else 0) • C := by
  have h : mk (⁅FreeLieAlgebra.of ℂ (some m), FreeLieAlgebra.of ℂ (some n)⁆ -
      ((m - n : ℤ) : ℂ) • FreeLieAlgebra.of ℂ (some (m + n)) -
      (if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) / 12 else 0) • FreeLieAlgebra.of ℂ none) = 0 :=
    (LieSubmodule.Quotient.mk_eq_zero' (N := LieSubmodule.lieSpan ℂ _ relations)).mpr
      (LieSubmodule.subset_lieSpan (Set.mem_union_left _ (Set.mem_range_self (m, n))))
  simp only [map_sub, LieHom.map_lie, sub_sub, sub_eq_zero] at h
  exact h

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule VirasoroAlgebra V]
  [LieModule ℂ VirasoroAlgebra V]

/-- On a vector on which `C` acts by the number `c` the operators `L_m`, `L_n` obey the Virasoro
relation with central charge `c`. -/
theorem lie_L_lie_L_eq_add {v : V} {c : ℂ} (hv : ⁅C, v⁆ = c • v) (m n : ℤ) :
    ⁅L m, ⁅L n, v⁆⁆ = ⁅L n, ⁅L m, v⁆⁆ + ((m - n : ℤ) : ℂ) • ⁅L (m + n), v⁆ +
      (if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) / 12 * c else 0) • v := by
  rw [leibniz_lie, lie_L_L_eq_add, add_lie, smul_lie, smul_lie, hv, smul_smul]
  split_ifs <;> simp [add_comm, add_left_comm]

/-- A quotient of a module of central charge `c` has central charge `c`. -/
theorem HasCentralCharge.quotient {c : ℂ} (hc : HasCentralCharge V c)
    (N : LieSubmodule ℂ VirasoroAlgebra V) : HasCentralCharge (V ⧸ N) c := by
  intro m
  obtain ⟨v, rfl⟩ := LieSubmodule.Quotient.surjective_mk' N m
  rw [← LieModuleHom.map_lie, hc v, map_smul]

omit [LieModule ℂ VirasoroAlgebra V] in
/-- A submodule of a module of central charge `c` has central charge `c`. -/
theorem HasCentralCharge.lieSubmodule {c : ℂ} (hc : HasCentralCharge V c)
    (N : LieSubmodule ℂ VirasoroAlgebra V) : HasCentralCharge N c :=
  fun m => Subtype.ext (hc (m : V))

/-- The norm of the first descendants of a highest weight vector `v` of weight `h` on which `C`
acts by `c`: `L_n L_{-n} v = (2 n h + (n³ - n) c / 12) v` for `n > 0`. -/
theorem IsHighestWeightVector.lie_L_lie_L_neg {v : V} {h c : ℂ} (hv : IsHighestWeightVector v h)
    (hc : ⁅C, v⁆ = c • v) {n : ℤ} (hn : 0 < n) :
    ⁅L n, ⁅L (-n), v⁆⁆ = (2 * (n : ℂ) * h + ((n ^ 3 - n : ℤ) : ℂ) / 12 * c) • v := by
  rw [lie_L_lie_L_eq_add hc, hv.2.2 n hn, lie_zero, zero_add, add_neg_cancel, if_pos rfl, hv.2.1,
    smul_smul, ← add_smul]
  congr 1
  push_cast
  ring

/-! ### The span of the descendants of a highest weight vector -/

/-- The lowering modes `L_{-n-1}` map the span of the descendants of a vector into itself. -/
theorem lie_L_neg_mem_vacuumModule (v : V) (n : ℕ) {w : V} (hw : w ∈ vacuumModule v) :
    ⁅L (-((n : ℤ) + 1)), w⁆ ∈ vacuumModule v := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨l, rfl⟩ := hw
    exact Submodule.subset_span ⟨n :: l, rfl⟩
  | zero => rw [lie_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [lie_add]; exact add_mem hx hy
  | smul a x _ hx => rw [lie_smul]; exact Submodule.smul_mem _ _ hx

/-- Every `L_n` maps a descendant of a highest weight vector, in a module with a central charge,
into the span of the descendants. -/
theorem IsHighestWeightVector.lie_L_descendant_mem {v : V} {h c : ℂ}
    (hv : IsHighestWeightVector v h) (hc : HasCentralCharge V c) :
    ∀ (l : List ℕ) (n : ℤ), ⁅L n, descendant v l⁆ ∈ vacuumModule v
  | [], n => by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
      exact Submodule.subset_span ⟨[k], rfl⟩
    · rw [descendant_nil, hv.2.1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], rfl⟩)
    · rw [descendant_nil, hv.2.2 n hn]
      exact zero_mem _
  | m :: l, n => by
    have ih := IsHighestWeightVector.lie_L_descendant_mem hv hc l
    rw [descendant_cons, lie_L_lie_L_eq_add (hc (descendant v l))]
    exact add_mem (add_mem (lie_L_neg_mem_vacuumModule v m (ih n))
      (Submodule.smul_mem _ _ (ih _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))

/-- The span of the descendants of a highest weight vector, in a module with a central charge,
is stable under the whole Virasoro algebra. -/
theorem IsHighestWeightVector.lie_mem_vacuumModule {v : V} {h c : ℂ}
    (hv : IsHighestWeightVector v h) (hc : HasCentralCharge V c) (x : VirasoroAlgebra) {w : V}
    (hw : w ∈ vacuumModule v) : ⁅x, w⁆ ∈ vacuumModule v := by
  let K : LieSubalgebra ℂ VirasoroAlgebra :=
    { carrier := {x | ∀ w ∈ vacuumModule v, ⁅x, w⁆ ∈ vacuumModule v}
      add_mem' := fun {x y} hx hy w hw => by
        rw [add_lie]
        exact add_mem (hx w hw) (hy w hw)
      zero_mem' := fun w _ => by
        rw [zero_lie]
        exact zero_mem _
      smul_mem' := fun a x hx w hw => by
        rw [smul_lie]
        exact Submodule.smul_mem _ _ (hx w hw)
      lie_mem' := fun {x y} hx hy w hw => by
        rw [lie_lie]
        exact sub_mem (hx _ (hy w hw)) (hy _ (hx w hw)) }
  have hL : ∀ n, L n ∈ K := fun n w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨l, rfl⟩ := hw
      exact hv.lie_L_descendant_mem hc l n
    | zero => rw [lie_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [lie_add]; exact add_mem hx hy
    | smul a x _ hx => rw [lie_smul]; exact Submodule.smul_mem _ _ hx
  have hC : C ∈ K := fun w hw => by
    rw [hc w]
    exact Submodule.smul_mem _ _ hw
  have hx : x ∈ K := lieSubalgebra_eq_top K hL hC ▸ LieSubalgebra.mem_top x
  exact hx w hw

/-- The descendants of a highest weight vector, in a module with a central charge, span the Lie
submodule that the vector generates. -/
theorem IsHighestWeightVector.lieSpan_toSubmodule {v : V} {h c : ℂ}
    (hv : IsHighestWeightVector v h) (hc : HasCentralCharge V c) :
    (LieSubmodule.lieSpan ℂ VirasoroAlgebra {v} : Submodule ℂ V) = vacuumModule v := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · let N : LieSubmodule ℂ VirasoroAlgebra V :=
      { vacuumModule v with lie_mem := fun {x m} hm => hv.lie_mem_vacuumModule hc x hm }
    have hN : LieSubmodule.lieSpan ℂ VirasoroAlgebra {v} ≤ N :=
      LieSubmodule.lieSpan_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span ⟨[], rfl⟩))
    exact fun w hw => hN hw
  · rintro _ ⟨l, rfl⟩
    induction l with
    | nil => exact LieSubmodule.subset_lieSpan rfl
    | cons n l ih =>
      rw [descendant_cons]
      exact (LieSubmodule.lieSpan ℂ VirasoroAlgebra {v}).lie_mem ih

/-- In an irreducible module with a central charge the descendants of a highest weight vector
span the module. -/
theorem IsHighestWeightVector.vacuumModule_eq_top [LieModule.IsIrreducible ℂ VirasoroAlgebra V]
    {v : V} {h c : ℂ} (hv : IsHighestWeightVector v h) (hc : HasCentralCharge V c) :
    vacuumModule v = ⊤ := by
  rw [← hv.lieSpan_toSubmodule hc, lieSpan_singleton_eq_top hv.1, LieSubmodule.top_toSubmodule]

/-! ### The grading by the eigenvalues of `L_0` -/

/-- The descendants of an eigenvector of `L_0` are eigenvectors of `L_0`: the descendant
`L_{-n₁-1} ⋯ L_{-n_k-1} w` has the eigenvalue of `w` plus the sum of the `n_i + 1`. -/
theorem lie_L_zero_descendant_eq_smul {w : V} {a : ℂ} (hw : ⁅L 0, w⁆ = a • w) :
    ∀ l : List ℕ, ⁅L 0, descendant w l⁆ =
      (a + (((l.map (· + 1)).sum : ℕ) : ℂ)) • descendant w l
  | [] => by simpa [descendant] using hw
  | n :: l => by
    have ih := lie_L_zero_descendant_eq_smul hw l
    have hL : ⁅L 0, L (-((n : ℤ) + 1))⁆ = ((n : ℂ) + 1) • L (-((n : ℤ) + 1)) := by
      rw [lie_L_L_eq_add, if_neg (by omega), zero_smul, add_zero, zero_add]
      congr 1
      push_cast
      ring
    rw [descendant_cons, leibniz_lie, ih, lie_smul, hL, smul_lie, ← add_smul]
    congr 1
    simp only [List.map_cons, List.sum_cons]
    push_cast
    ring

/-- The span of the descendants of an eigenvector `w` of `L_0` lies in the sum of the
eigenspaces of `L_0` for the eigenvalue of `w` plus a natural number. -/
theorem vacuumModule_le_iSup_eigenspace {w : V} {a : ℂ} (hw : ⁅L 0, w⁆ = a • w) :
    vacuumModule w ≤
      ⨆ k : ℕ, (LieModule.toEnd ℂ VirasoroAlgebra V (L 0)).eigenspace (a + (k : ℂ)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨l, rfl⟩
  refine Submodule.mem_iSup_of_mem ((l.map (· + 1)).sum) ?_
  rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply,
    lie_L_zero_descendant_eq_smul hw]

/-- A nonzero eigenvector of `L_0` in the span of the descendants of an eigenvector `w` of `L_0`
has the eigenvalue of `w` plus a natural number. -/
theorem exists_nat_eq_add_of_mem_vacuumModule {v w : V} {h a : ℂ} (hv0 : v ≠ 0)
    (hv : ⁅L 0, v⁆ = h • v) (hw : ⁅L 0, w⁆ = a • w) (hmem : v ∈ vacuumModule w) :
    ∃ k : ℕ, h = a + (k : ℂ) := by
  by_contra hcon
  have hle : (⨆ k : ℕ, (LieModule.toEnd ℂ VirasoroAlgebra V (L 0)).eigenspace (a + (k : ℂ))) ≤
      ⨆ (μ : ℂ) (_ : μ ≠ h), (LieModule.toEnd ℂ VirasoroAlgebra V (L 0)).eigenspace μ :=
    iSup_le fun k => le_iSup₂_of_le (a + (k : ℂ)) (fun hk => hcon ⟨k, hk.symm⟩) le_rfl
  have hdis := Module.End.eigenspaces_iSupIndep (LieModule.toEnd ℂ VirasoroAlgebra V (L 0)) h
  exact hv0 (Submodule.disjoint_def.1 hdis v (Module.End.mem_eigenspace_iff.2 hv)
    (hle (vacuumModule_le_iSup_eigenspace hw hmem)))

/-- A highest weight vector does not lie in the span of the descendants of any of its
descendants of positive length. -/
theorem IsHighestWeightVector.notMem_vacuumModule_descendant {v : V} {h : ℂ}
    (hv : IsHighestWeightVector v h) {l : List ℕ} (hl : l ≠ []) :
    v ∉ vacuumModule (descendant v l) := by
  intro hmem
  obtain ⟨k, hk⟩ := exists_nat_eq_add_of_mem_vacuumModule hv.1 hv.2.1
    (lie_L_zero_descendant_eq_smul hv.2.1 l) hmem
  have h0 : (((l.map (· + 1)).sum + k : ℕ) : ℂ) = 0 := by
    rw [Nat.cast_add]
    linear_combination -hk
  obtain ⟨n, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  have h1 := Nat.cast_eq_zero.1 h0
  simp only [List.map_cons, List.sum_cons] at h1
  omega

/-- In an irreducible module with a central charge all highest weight vectors have the same
weight. -/
theorem IsHighestWeightVector.weight_eq_of_isIrreducible
    [LieModule.IsIrreducible ℂ VirasoroAlgebra V] {v v' : V} {h h' c : ℂ}
    (hv : IsHighestWeightVector v h) (hv' : IsHighestWeightVector v' h')
    (hc : HasCentralCharge V c) : h = h' := by
  obtain ⟨k, hk⟩ := exists_nat_eq_add_of_mem_vacuumModule hv'.1 hv'.2.1 hv.2.1
    (hv.vacuumModule_eq_top hc ▸ Submodule.mem_top)
  obtain ⟨k', hk'⟩ := exists_nat_eq_add_of_mem_vacuumModule hv.1 hv.2.1 hv'.2.1
    (hv'.vacuumModule_eq_top hc ▸ Submodule.mem_top)
  have h0 : ((k + k' : ℕ) : ℂ) = 0 := by
    push_cast
    linear_combination -hk - hk'
  have hk0 : k = 0 := by
    have := Nat.cast_eq_zero.1 h0
    omega
  rw [hk, hk0, Nat.cast_zero, add_zero]

/-! ### The Fock space as a module of the Virasoro algebra -/

open Virasoro

/-- The Fock space `ℂ[x₁, x₂, …]` of a free boson of momentum `μ` as a module of the Virasoro
algebra: `L_n` acts by the oscillator operator `Virasoro.Oscillator.L μ n` and `C` by the
identity. -/
def OscillatorModule (_μ : ℂ) : Type := Oscillator.Fock

namespace OscillatorModule

variable (μ : ℂ)

instance : AddCommGroup (OscillatorModule μ) := inferInstanceAs (AddCommGroup Oscillator.Fock)

instance : Module ℂ (OscillatorModule μ) := inferInstanceAs (Module ℂ Oscillator.Fock)

instance : LieRingModule VirasoroAlgebra (OscillatorModule μ) :=
  Oscillator.lieRingModule μ relations (Oscillator.freeRep_eq_zero_of_mem μ)

instance : LieModule ℂ VirasoroAlgebra (OscillatorModule μ) :=
  Oscillator.lieModule μ relations (Oscillator.freeRep_eq_zero_of_mem μ)

/-- The identity, from the Fock space to the module of the Virasoro algebra on it. -/
def of : Oscillator.Fock ≃ₗ[ℂ] OscillatorModule μ := LinearEquiv.refl ℂ Oscillator.Fock

/-- The generator `L_n` acts on the Fock space by the oscillator operator. -/
theorem lie_L_of (n : ℤ) (f : Oscillator.Fock) :
    ⁅L n, of μ f⁆ = of μ (Oscillator.L μ n f) := by
  have h := Oscillator.lieRingModule_bracket_mk μ relations (Oscillator.freeRep_eq_zero_of_mem μ)
    (FreeLieAlgebra.of ℂ (some n)) f
  rw [Oscillator.freeRep_some] at h
  exact h

/-- The central element `C` acts on the Fock space by the identity. -/
theorem lie_C_of (f : Oscillator.Fock) : ⁅C, of μ f⁆ = of μ f := by
  have h := Oscillator.lieRingModule_bracket_mk μ relations (Oscillator.freeRep_eq_zero_of_mem μ)
    (FreeLieAlgebra.of ℂ none) f
  rw [Oscillator.freeRep_none] at h
  exact h

/-- The Fock space has central charge `1`. -/
theorem hasCentralCharge : HasCentralCharge (OscillatorModule μ) 1 := by
  intro v
  obtain ⟨f, rfl⟩ := (of μ).surjective v
  rw [lie_C_of, one_smul]

/-- The vacuum of the Fock space: the constant polynomial `1`. -/
def vacuum : OscillatorModule μ := of μ 1

/-- The vacuum of the Fock space of momentum `μ` is a highest weight vector of weight
`μ² / 2`. -/
theorem isHighestWeightVector_vacuum : IsHighestWeightVector (vacuum μ) (μ ^ 2 / 2) := by
  refine ⟨(LinearEquiv.map_ne_zero_iff (of μ)).2 one_ne_zero, ?_, fun n hn => ?_⟩
  · rw [vacuum, lie_L_of, Oscillator.L_zero_apply_one, map_smul]
  · rw [vacuum, lie_L_of, Oscillator.L_apply_one_of_pos μ hn, map_zero]

/-- A submodule of the Fock space contains the constant term of each of its elements, as a
multiple of the vacuum. -/
theorem coeff_zero_smul_vacuum_mem (N : LieSubmodule ℂ VirasoroAlgebra (OscillatorModule μ))
    {f : Oscillator.Fock} (hf : of μ f ∈ N) : MvPolynomial.coeff 0 f • vacuum μ ∈ N := by
  have h := Oscillator.C_coeff_zero_mem_of_D_zero_mem
    ((N : Submodule ℂ (OscillatorModule μ)).comap (of μ).toLinearMap) (fun g hg => by
      have h1 : of μ (Oscillator.L μ 0 g) ∈ N := by
        rw [← lie_L_of]
        exact N.lie_mem hg
      have h2 : of μ (Oscillator.D 0 g) = of μ (Oscillator.L μ 0 g) - (μ ^ 2 / 2) • of μ g := by
        rw [Oscillator.L_zero, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
          map_add, map_smul, add_sub_cancel_right]
        rfl
      change of μ (Oscillator.D 0 g) ∈ N
      rw [h2]
      exact sub_mem h1 (N.smul_mem _ hg)) (f := f) hf
  have h3 : MvPolynomial.coeff 0 f • vacuum μ = of μ (MvPolynomial.C (MvPolynomial.coeff 0 f)) := by
    rw [vacuum, ← map_smul, MvPolynomial.C_eq_smul_one]
  rw [h3]
  exact h

/-- The vacuum does not lie in the sum of the submodules of the Fock space without the
vacuum: each of them consists of polynomials without constant term. -/
theorem vacuum_notMem_maxAvoiding :
    vacuum μ ∉ LieSubmodule.maxAvoiding ℂ VirasoroAlgebra (vacuum μ) := by
  let K : Submodule ℂ (OscillatorModule μ) :=
    LinearMap.ker ((MvPolynomial.lcoeff ℂ (0 : ℕ →₀ ℕ)) ∘ₗ (of μ).symm.toLinearMap)
  have hK : (LieSubmodule.maxAvoiding ℂ VirasoroAlgebra (vacuum μ) :
      Submodule ℂ (OscillatorModule μ)) ≤ K := by
    rw [LieSubmodule.maxAvoiding, LieSubmodule.sSup_toSubmodule]
    refine sSup_le ?_
    rintro _ ⟨N, hN, rfl⟩ v hv
    obtain ⟨f, rfl⟩ := (of μ).surjective v
    have h1 := coeff_zero_smul_vacuum_mem μ N hv
    by_contra h2
    have h3 : MvPolynomial.coeff 0 f ≠ 0 := fun h0 => h2 (by
      simpa [K] using h0)
    have h4 := N.smul_mem (MvPolynomial.coeff 0 f)⁻¹ h1
    rw [smul_smul, inv_mul_cancel₀ h3, one_smul] at h4
    exact hN h4
  intro hmem
  have h5 : vacuum μ ∈ K := hK hmem
  have h6 : MvPolynomial.coeff 0 (1 : Oscillator.Fock) = 0 := h5
  rw [MvPolynomial.coeff_zero_one] at h6
  exact one_ne_zero h6

end OscillatorModule

/-! ### The irreducible quotient -/

/-- The irreducible module of the Virasoro algebra of central charge `1` with a highest weight
vector of weight `μ² / 2`: in the quotient of the Fock space of momentum `μ` by the sum of its
submodules without the vacuum, the submodule that the class of the vacuum generates. -/
def FockQuotient (μ : ℂ) : Type :=
  LieSubmodule.lieSpan ℂ VirasoroAlgebra
    {LieSubmodule.Quotient.mk'
      (LieSubmodule.maxAvoiding ℂ VirasoroAlgebra (OscillatorModule.vacuum μ))
      (OscillatorModule.vacuum μ)}

namespace FockQuotient

variable (μ : ℂ)

instance : AddCommGroup (FockQuotient μ) :=
  inferInstanceAs (AddCommGroup (LieSubmodule.lieSpan ℂ VirasoroAlgebra
    {LieSubmodule.Quotient.mk'
      (LieSubmodule.maxAvoiding ℂ VirasoroAlgebra (OscillatorModule.vacuum μ))
      (OscillatorModule.vacuum μ)}))

instance : Module ℂ (FockQuotient μ) :=
  inferInstanceAs (Module ℂ (LieSubmodule.lieSpan ℂ VirasoroAlgebra
    {LieSubmodule.Quotient.mk'
      (LieSubmodule.maxAvoiding ℂ VirasoroAlgebra (OscillatorModule.vacuum μ))
      (OscillatorModule.vacuum μ)}))

instance : LieRingModule VirasoroAlgebra (FockQuotient μ) :=
  inferInstanceAs (LieRingModule VirasoroAlgebra (LieSubmodule.lieSpan ℂ VirasoroAlgebra
    {LieSubmodule.Quotient.mk'
      (LieSubmodule.maxAvoiding ℂ VirasoroAlgebra (OscillatorModule.vacuum μ))
      (OscillatorModule.vacuum μ)}))

instance : LieModule ℂ VirasoroAlgebra (FockQuotient μ) :=
  inferInstanceAs (LieModule ℂ VirasoroAlgebra (LieSubmodule.lieSpan ℂ VirasoroAlgebra
    {LieSubmodule.Quotient.mk'
      (LieSubmodule.maxAvoiding ℂ VirasoroAlgebra (OscillatorModule.vacuum μ))
      (OscillatorModule.vacuum μ)}))

/-- The inclusion into the quotient of the Fock space. -/
def val : FockQuotient μ →ₗ⁅ℂ,VirasoroAlgebra⁆
    OscillatorModule μ ⧸ LieSubmodule.maxAvoiding ℂ VirasoroAlgebra (OscillatorModule.vacuum μ) :=
  LieSubmodule.incl _

/-- The inclusion into the quotient of the Fock space is injective. -/
theorem val_injective : Function.Injective (val μ) :=
  Subtype.val_injective

/-- The class of the vacuum of the Fock space. -/
def vacuum : FockQuotient μ :=
  ⟨LieSubmodule.Quotient.mk' _ (OscillatorModule.vacuum μ), LieSubmodule.subset_lieSpan rfl⟩

/-- The vacuum of the irreducible quotient is the class of the vacuum of the Fock space. -/
theorem val_vacuum : val μ (vacuum μ) = LieSubmodule.Quotient.mk' _ (OscillatorModule.vacuum μ) :=
  rfl

/-- The module `FockQuotient μ` is irreducible. -/
theorem isIrreducible : LieModule.IsIrreducible ℂ VirasoroAlgebra (FockQuotient μ) :=
  LieSubmodule.isIrreducible_lieSpan_mk (OscillatorModule.vacuum_notMem_maxAvoiding μ)

/-- The module `FockQuotient μ` has central charge `1`. -/
theorem hasCentralCharge : HasCentralCharge (FockQuotient μ) 1 :=
  ((OscillatorModule.hasCentralCharge μ).quotient _).lieSubmodule _

/-- The vacuum of `FockQuotient μ` is a highest weight vector of weight `μ² / 2`. -/
theorem isHighestWeightVector_vacuum : IsHighestWeightVector (vacuum μ) (μ ^ 2 / 2) := by
  have hF := OscillatorModule.isHighestWeightVector_vacuum μ
  refine ⟨fun h0 => ?_, val_injective μ ?_, fun n hn => val_injective μ ?_⟩
  · have h1 := congrArg (val μ) h0
    rw [val_vacuum, map_zero, LieSubmodule.Quotient.mk_eq_zero] at h1
    exact OscillatorModule.vacuum_notMem_maxAvoiding μ h1
  · rw [LieModuleHom.map_lie, map_smul, val_vacuum, ← LieModuleHom.map_lie, hF.2.1, map_smul]
  · rw [LieModuleHom.map_lie, val_vacuum, ← LieModuleHom.map_lie, hF.2.2 n hn, map_zero, map_zero]

/-- The descendants of the vacuum span `FockQuotient μ`. -/
theorem vacuumModule_vacuum : vacuumModule (vacuum μ) = ⊤ :=
  haveI := isIrreducible μ
  (isHighestWeightVector_vacuum μ).vacuumModule_eq_top (hasCentralCharge μ)

/-- The norm of the descendant of level two of the vacuum:
`L_2 L_{-2} v = (2 μ² + 1 / 2) v`. -/
theorem lie_L_two_lie_L_neg_two_vacuum :
    ⁅L 2, ⁅L (-2), vacuum μ⁆⁆ = (2 * μ ^ 2 + 1 / 2) • vacuum μ := by
  rw [(isHighestWeightVector_vacuum μ).lie_L_lie_L_neg (hasCentralCharge μ (vacuum μ))
    (n := 2) (by norm_num)]
  congr 1
  push_cast
  ring

/-- At momentum zero the descendant `L_{-2} v` of the vacuum is not zero. -/
theorem lie_L_neg_two_vacuum_ne_zero : ⁅L (-2), vacuum 0⁆ ≠ 0 := by
  intro h0
  have h1 := lie_L_two_lie_L_neg_two_vacuum 0
  rw [h0, lie_zero] at h1
  have h2 : (2 * (0 : ℂ) ^ 2 + 1 / 2) ≠ 0 := by norm_num
  exact (isHighestWeightVector_vacuum 0).1 ((smul_eq_zero.1 h1.symm).resolve_left h2)

/-- The descendants of the descendant `L_{-2} v` of the vacuum do not span the module. -/
theorem vacuumModule_lie_L_neg_two_vacuum_ne_top : vacuumModule ⁅L (-2), vacuum μ⁆ ≠ ⊤ := by
  intro htop
  have h1 : ⁅L (-2), vacuum μ⁆ = descendant (vacuum μ) [1] := by
    rw [descendant_cons, descendant_nil]
    norm_num
  rw [h1] at htop
  exact (isHighestWeightVector_vacuum μ).notMem_vacuumModule_descendant (List.cons_ne_nil 1 [])
    (htop ▸ Submodule.mem_top)

end FockQuotient

end VirasoroAlgebra
