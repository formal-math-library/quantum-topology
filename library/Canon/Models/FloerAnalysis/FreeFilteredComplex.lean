/-
Free complexes over the polynomial ring over the field with two elements on graded generators.
-/
import Canon.Grid.Filtered
import Canon.HeegaardFloer.Holomorphic.LinkComplex.Sanity
import Canon.Lemmas.GradedModule.Internal

/-!
# Free filtered complexes on finitely many graded generators

A differential of the free module over `F₂[U_1, …, U_l]` on finitely many generators with a
Maslov grading `M` and an Alexander multi-grading `A` makes it a filtered complex as soon as it
squares to zero, lowers the grading of every generator by one and keeps the level of every
generator.  The small complexes of this kind are the models against which the notions of filtered
chain homotopy are tried.
-/

open scoped MvPolynomial

namespace FloerAnalysis.FreeComplexModel

open HeegaardFloer HeegaardFloer.LinkComplexSanity

variable {G : Type*} {l : ℕ} {ι : Type*} [DecidableEq ι] (comp : Fin l → ι) (M : G → ℤ)
  (A : G → ι → ℚ)

/-- The Maslov grading of the monomial `U^m x`. -/
def monomialDegree (p : G × (Fin l →₀ ℕ)) : ℤ :=
  M p.1 - 2 * ∑ i, (p.2 i : ℤ)

/-- The monomials `U^m x` are a basis over the field with two elements. -/
noncomputable def monomials : Module.Basis ((_ : G) × (Fin l →₀ ℕ)) (ZMod 2)
    (G →₀ MvPolynomial (Fin l) (ZMod 2)) :=
  Finsupp.basis fun _ => MvPolynomial.basisMonomials (Fin l) (ZMod 2)

/-- The constants keep the Maslov pieces. -/
theorem C_smul_mem_maslovPiece (a : ZMod 2) (e : ℤ) {c : G →₀ MvPolynomial (Fin l) (ZMod 2)}
    (hc : c ∈ maslovPiece M e) :
    (MvPolynomial.C a : MvPolynomial (Fin l) (ZMod 2)) • c ∈ maslovPiece M e := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
  · simp [zero_mem]
  · simpa using hc

/-- The Maslov pieces decompose the free module. -/
theorem isInternal_maslovPiece :
    DirectSum.IsInternal fun e : ℤ => maslovPiece (G := G) (l := l) M e := by
  classical
  rw [GradedModule.isInternal_addSubgroup_iff]
  refine ⟨fun e => ?_, eq_top_iff.2 fun c _ => ?_⟩
  · rw [disjoint_iff_inf_le]
    rintro c ⟨hc, hc'⟩
    have key : ∀ x, ∀ m ∈ (c x).support, M x - 2 * ∑ i, (m i : ℤ) ≠ e := by
      refine AddSubgroup.iSup_induction (fun j : ℤ => ⨆ (_ : j ≠ e), maslovPiece M j)
        (C := fun c => ∀ x, ∀ m ∈ (c x).support, M x - 2 * ∑ i, (m i : ℤ) ≠ e) hc'
        (fun j c hc => ?_) (by simp) fun c c' hc hc' x m hm => ?_
      · by_cases hj : j = e
        · simp [hj] at hc
          simp [hc]
        · rw [iSup_pos hj] at hc
          intro x m hm h
          exact hj (((mem_maslovPiece_iff M j c).1 hc x m hm).symm.trans h)
      · rw [Finsupp.add_apply] at hm
        rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
        · exact hc x m h
        · exact hc' x m h
    rw [AddSubgroup.mem_bot]
    ext x m
    by_contra h
    exact key x m (by simpa using h) ((mem_maslovPiece_iff M e c).1 hc x m (by simpa using h))
  · rw [eq_sum_monomials c]
    refine sum_mem fun x _ => sum_mem fun m _ => ?_
    exact AddSubgroup.mem_iSup_of_mem _ ((single_monomial_mem_maslovPiece_iff M _ x m).2 rfl)

/-- Each level is the sum of its homogeneous parts. -/
theorem alexanderLevel_le_iSup (s : ι → ℚ) :
    (alexanderLevel comp A s).toAddSubgroup ≤
      ⨆ e : ℤ, (alexanderLevel comp A s).toAddSubgroup ⊓ maslovPiece M e := by
  classical
  intro c hc
  rw [eq_sum_monomials c]
  refine sum_mem fun x _ => sum_mem fun m hm => ?_
  refine AddSubgroup.mem_iSup_of_mem _ ⟨?_, (single_monomial_mem_maslovPiece_iff M _ x m).2 rfl⟩
  exact (single_monomial_mem_alexanderLevel_iff comp A s x m).2
    ((mem_alexanderLevel_iff comp A s c).1 hc x m hm)

/-- Every monomial of `U^m c` is `U^m` times a monomial of `c`. -/
theorem exists_add_of_mem_support {m m' : Fin l →₀ ℕ} {p : MvPolynomial (Fin l) (ZMod 2)}
    (h : m' ∈ (MvPolynomial.monomial m (1 : ZMod 2) * p).support) :
    ∃ m'' ∈ p.support, m' = m + m'' := by
  classical
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ h)
  obtain rfl := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm₁)
  exact ⟨m₂, hm₂, rfl⟩

/-- The monomial `U^m` lowers the Maslov grading by twice its degree. -/
theorem monomial_smul_mem_maslovPiece (m : Fin l →₀ ℕ) {e : ℤ}
    {c : G →₀ MvPolynomial (Fin l) (ZMod 2)} (hc : c ∈ maslovPiece M e) :
    MvPolynomial.monomial m (1 : ZMod 2) • c ∈
      maslovPiece M (e - 2 * ∑ i, (m i : ℤ)) := by
  rw [mem_maslovPiece_iff] at hc ⊢
  intro x m' hm'
  rw [Finsupp.smul_apply, smul_eq_mul] at hm'
  obtain ⟨m'', hm'', rfl⟩ := exists_add_of_mem_support hm'
  simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib]
  linarith [hc x m'' hm'']

/-- The monomial `U^m` lowers every level by its degree on that component. -/
theorem monomial_smul_mem_alexanderLevel (m : Fin l →₀ ℕ) {s : ι → ℚ}
    {c : G →₀ MvPolynomial (Fin l) (ZMod 2)} (hc : c ∈ alexanderLevel comp A s) :
    MvPolynomial.monomial m (1 : ZMod 2) • c ∈ alexanderLevel comp A
      (fun j => s j - ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m i : ℚ)) := by
  rw [mem_alexanderLevel_iff] at hc ⊢
  intro x m' hm' j
  rw [Finsupp.smul_apply, smul_eq_mul] at hm'
  obtain ⟨m'', hm'', rfl⟩ := exists_add_of_mem_support hm'
  simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib]
  linarith [hc x m'' hm'' j]

/-- The image of the monomial `U^m x` under a linear map. -/
theorem map_single_monomial {B : Type*} [AddCommGroup B] [Module (MvPolynomial (Fin l) (ZMod 2)) B]
    (f : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)] B) (x : G)
    (m : Fin l →₀ ℕ) : f (Finsupp.single x (MvPolynomial.monomial m 1)) =
      MvPolynomial.monomial m (1 : ZMod 2) • f (Finsupp.single x 1) := by
  rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

variable {M A} {G' : Type*} {M' : G' → ℤ} {A' : G' → ι → ℚ}

/-- A linear map that sends every generator into the piece of its grading plus `k` raises the
grading by `k`. -/
theorem map_mem_maslovPiece (k : ℤ)
    (f : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2)))
    (hf : ∀ x, f (Finsupp.single x 1) ∈ maslovPiece M' (M x + k)) {e : ℤ}
    {c : G →₀ MvPolynomial (Fin l) (ZMod 2)} (hc : c ∈ maslovPiece M e) :
    f c ∈ maslovPiece M' (e + k) := by
  refine AddSubgroup.closure_induction (p := fun c _ => f c ∈ maslovPiece M' (e + k)) ?_
    (by simp [zero_mem]) (fun c c' _ _ h h' => by simpa using add_mem h h')
    (fun c _ h => by simpa using h) hc
  rintro c ⟨x, m, rfl, rfl⟩
  rw [map_single_monomial, show M x - 2 * ∑ i, (m i : ℤ) + k = M x + k - 2 * ∑ i, (m i : ℤ) by
    ring]
  exact monomial_smul_mem_maslovPiece M' m (hf x)

/-- A linear map that keeps the level of every generator keeps every level. -/
theorem map_mem_alexanderLevel
    (f : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2)))
    (hf : ∀ x, f (Finsupp.single x 1) ∈ alexanderLevel comp A' (A x)) {s : ι → ℚ}
    {c : G →₀ MvPolynomial (Fin l) (ZMod 2)} (hc : c ∈ alexanderLevel comp A s) :
    f c ∈ alexanderLevel comp A' s := by
  refine Submodule.span_induction (p := fun c _ => f c ∈ alexanderLevel comp A' s) ?_
    (by simp) (fun c c' _ _ h h' => by simpa using add_mem h h')
    (fun a c _ h => by simpa using Submodule.smul_mem _ a h) hc
  rintro c ⟨x, m, hxm, rfl⟩
  rw [map_single_monomial]
  have h := monomial_smul_mem_alexanderLevel comp A' m (hf x)
  rw [mem_alexanderLevel_iff] at h ⊢
  exact fun y n hn j => (h y n hn j).trans (hxm j)

/-- A free module on finitely many graded generators, with a differential of square zero that
lowers the grading of every generator by one and keeps its level, is a filtered complex. -/
theorem isFilteredComplex [Finite G]
    (d : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G →₀ MvPolynomial (Fin l) (ZMod 2)))
    (hM : ∀ x, d (Finsupp.single x 1) ∈ maslovPiece M (M x + (-1)))
    (hA : ∀ x, d (Finsupp.single x 1) ∈ alexanderLevel comp A (A x)) (hd : d ∘ₗ d = 0) :
    Grid.IsFilteredComplex (fun i => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) d where
  weight_nonneg i j := by
    by_cases h : j = comp i
    · simp [h]
    · simp [h]
  grade_isInternal := isInternal_maslovPiece M
  C_smul_mem_grade a e c hc := C_smul_mem_maslovPiece M a e hc
  X_smul_mem_grade i e c hc := X_smul_mem_maslovPiece M i e c hc
  level_mono s t hst c hc := by
    rw [mem_alexanderLevel_iff] at hc ⊢
    exact fun x m hm j => (hc x m hm j).trans (hst j)
  X_smul_mem_level i s c hc := by
    have h := monomial_smul_mem_alexanderLevel comp A (Finsupp.single i 1) hc
    rw [mem_alexanderLevel_iff] at h ⊢
    intro x m hm j
    refine (h x m hm j).trans (le_of_eq ?_)
    rw [Pi.sub_apply]
    congr 1
    rcases eq_or_ne j (comp i) with rfl | hj
    · rw [Pi.single_eq_same, Finset.sum_eq_single_of_mem i (by simp)
        (fun b _ hb => by simp [Finsupp.single_eq_of_ne hb])]
      simp
    · rw [Pi.single_eq_of_ne hj]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbi : b ≠ i := fun h => hj (h ▸ (Finset.mem_filter.1 hb).2.symm)
      simp [hbi]
  exists_level_eq_top := by
    have := Fintype.ofFinite G
    refine ⟨fun j => ∑ x, |A x j|, fun s hs => eq_top_iff.2 fun c _ => ?_⟩
    rw [mem_alexanderLevel_iff]
    intro x m _ j
    have h1 : A x j ≤ ∑ y, |A y j| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun y => |A y j|) (fun y _ => abs_nonneg _) (Finset.mem_univ x))
    have h2 : (0 : ℚ) ≤ ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m i : ℚ) :=
      Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
    linarith [hs j]
  level_le_iSup_inf_grade s := alexanderLevel_le_iSup comp M A s
  d_mem_level s c hc := map_mem_alexanderLevel comp d hA hc
  d_mem_grade e c hc := by simpa [sub_eq_add_neg] using map_mem_maslovPiece (-1) d hM hc
  d_comp_d := hd

end FloerAnalysis.FreeComplexModel
