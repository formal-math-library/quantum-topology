/-
Wehrli's formal bracket of a link diagram and its Khovanov homology.
-/
import Canon.Lemmas.StatementNotions.Mutation.BracketIso
import Canon.Lemmas.StatementNotions.Mutation.EllGrading

/-!
# The formal bracket of a link diagram has the homotopy type given by Khovanov homology

The morphisms from a shifted empty smoothing to another are `0` and, if the shift grows by a
multiple `4 n` of four, the `n` spheres with three dots.  So the number of the morphisms from
`∅{j}` to a formal direct sum of shifted empty smoothings tells its summands, and homotopy
equivalent brackets have equal dimensions of Khovanov homology over `𝔽₂` in every bidegree.

## Main results

* `KhovanovB.Wehrli.nonempty_homotopyEquiv_formalBracket_iff`.
-/

open CategoryTheory BarNatan GradedModule GradedMatrix

namespace KhovanovB.Wehrli

/-- A homogeneous endomorphism of the empty smoothing is zero or some spheres with three dots. -/
theorem eq_threePow_of_mem_homogeneous {d : ℤ}
    {f : CobEll.of (Smoothing.circles 0) ⟶ CobEll.of (Smoothing.circles 0)}
    (hf : f ∈ CobEll.homogeneous _ _ d) (hne : f ≠ 0) :
    ∃ n : ℕ, d = -4 * n ∧ f = CobEll.threePow n := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (CobEll.mem_span_threePow f)
  let p : ℕ → Prop := fun n => -4 * (n : ℤ) = d
  have hp : DecidablePred p := fun n => inferInstanceAs (Decidable (_ = _))
  rw [Finsupp.sum, ← Finset.sum_filter_add_sum_filter_not c.support p] at hc
  have h1 : ∑ n ∈ c.support.filter p, c n • CobEll.threePow n ∈
      CobEll.homogeneous _ _ d := Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _
    ((Finset.mem_filter.1 hn).2 ▸ threePow_mem_homogeneous n)
  have h2 : ∑ n ∈ c.support.filter fun n => ¬ p n, c n • CobEll.threePow n = 0 := by
    refine Submodule.disjoint_def.1 (StatementNotions.WehrliGrading.iSupIndep_homogeneous
      (Smoothing.circles 0) (Smoothing.circles 0) d) _
      ((Submodule.add_mem_iff_right _ h1).1 (hc ▸ hf)) ?_
    exact Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 hn).2
        (threePow_mem_homogeneous n)))
  rw [h2, add_zero] at hc
  obtain ⟨n, hn⟩ : (c.support.filter p).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    exact hne (by rw [← hc, h, Finset.sum_empty])
  have hs : c.support.filter p = {n} := Finset.eq_singleton_iff_unique_mem.2 ⟨hn, fun m hm => by
    have h := (Finset.mem_filter.1 hm).2.trans (Finset.mem_filter.1 hn).2.symm
    omega⟩
  refine ⟨n, (Finset.mem_filter.1 hn).2.symm, ?_⟩
  have hcn := Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hn).1
  rw [← hc, hs, Finset.sum_singleton, (by decide : ∀ r : ZMod 2, r ≠ 0 → r = 1) _ hcn, one_smul]

/-- The spheres with three dots are not zero. -/
theorem threePow_ne_zero (n : ℕ) : CobEll.threePow n ≠ 0 := fun h => by
  have h' := evalMatrix_threePow rootVar n ∅ ∅
  rw [h, evalMatrix_zero] at h'
  exact (rootVar ^ (2 * n)).ne_zero h'.symm

/-- The morphisms between two shifted empty smoothings: there are two if the shift grows by a
multiple of four, and one otherwise. -/
theorem card_hom_empty (j m : ℤ) :
    Nat.card ((⟨Smoothing.circles 0, j⟩ : ShiftedEll 0) ⟶ ⟨Smoothing.circles 0, m⟩) =
      if j ≤ m ∧ 4 ∣ m - j then 2 else 1 := by
  have key (f : (⟨Smoothing.circles 0, j⟩ : ShiftedEll 0) ⟶ ⟨Smoothing.circles 0, m⟩)
      (hf : f ≠ 0) : ∃ n : ℕ, j - m = -4 * n ∧ f.1 = CobEll.threePow n :=
    eq_threePow_of_mem_homogeneous f.2 fun h => hf (Subtype.ext h)
  split_ifs with h
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, j - m = -4 * n := by
      obtain ⟨c, hc⟩ := h.2
      exact ⟨c.toNat, by omega⟩
    refine Nat.card_eq_two_iff.2 ⟨0, ⟨CobEll.threePow n, hn ▸ threePow_mem_homogeneous n⟩,
      fun h => threePow_ne_zero n (congrArg Subtype.val h).symm, Set.eq_univ_of_forall fun f => ?_⟩
    by_cases hf : f = 0
    · exact Or.inl hf
    · obtain ⟨n', hn', hf'⟩ := key f hf
      obtain rfl : n' = n := by omega
      exact Or.inr (Subtype.ext hf')
  · have : Subsingleton ((⟨Smoothing.circles 0, j⟩ : ShiftedEll 0) ⟶ ⟨Smoothing.circles 0, m⟩) := by
      refine subsingleton_of_forall_eq 0 fun f => by_contra fun hf => h ?_
      obtain ⟨n, hn, -⟩ := key f hf
      omega
    exact Nat.card_unique

variable {G G' : Type} [Fintype G] [Fintype G'] {gr : G → ℤ × ℤ} {gr' : G' → ℤ × ℤ}

/-- The number of the morphisms from a shifted empty smoothing to a formal direct sum of such. -/
theorem card_hom_emptyObj (gr : G → ℤ × ℤ) (i j : ℤ) :
    Nat.card ((⟨Unit, fun _ => ⟨Smoothing.circles 0, j⟩⟩ : Mat_ (ShiftedEll 0)) ⟶ emptyObj gr i) =
      2 ^ (Finset.univ.filter fun x => (gr x).1 = i ∧ j ≤ (gr x).2 ∧ 4 ∣ (gr x).2 - j).card := by
  have e : ((⟨Unit, fun _ => ⟨Smoothing.circles 0, j⟩⟩ : Mat_ (ShiftedEll 0)) ⟶ emptyObj gr i) ≃
      ∀ x : {x : G // (gr x).1 = i}, (⟨Smoothing.circles 0, j⟩ : ShiftedEll 0) ⟶
        ⟨Smoothing.circles 0, (gr x.1).2⟩ :=
    ⟨fun f => f (), fun f _ => f, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [card_hom_empty]
  rw [← Finset.prod_subtype (Finset.univ.filter fun x => (gr x).1 = i) (by simp)
    fun x => if j ≤ (gr x).2 ∧ 4 ∣ (gr x).2 - j then 2 else 1, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_filter]

/-- **Isomorphic formal direct sums of shifted empty smoothings have the same summands.** -/
theorem card_eq_of_iso {i : ℤ} (e : emptyObj gr i ≅ emptyObj gr' i) (j : ℤ) :
    Fintype.card {x // gr x = (i, j)} = Fintype.card {x // gr' x = (i, j)} := by
  classical
  have h (j : ℤ) :
      (Finset.univ.filter fun x => (gr x).1 = i ∧ j ≤ (gr x).2 ∧ 4 ∣ (gr x).2 - j).card =
        (Finset.univ.filter fun x => (gr' x).1 = i ∧ j ≤ (gr' x).2 ∧ 4 ∣ (gr' x).2 - j).card := by
    refine Nat.pow_right_injective le_rfl ?_
    simp only [← card_hom_emptyObj]
    exact Nat.card_congr (e.homToEquiv)
  have split {H : Type} [Fintype H] (g : H → ℤ × ℤ) :
      (Finset.univ.filter fun x => (g x).1 = i ∧ j ≤ (g x).2 ∧ 4 ∣ (g x).2 - j).card =
        Fintype.card {x // g x = (i, j)} + (Finset.univ.filter fun x =>
          (g x).1 = i ∧ j + 4 ≤ (g x).2 ∧ 4 ∣ (g x).2 - (j + 4)).card := by
    rw [Fintype.card_subtype, ← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp [Prod.ext_iff]
      omega
    · refine Finset.disjoint_filter.2 fun x _ hx => ?_
      rw [hx]
      omega
  have := h j
  have := h (j + 4)
  have := split gr
  have := split gr'
  omega

/-- Homotopy equivalent complexes without differentials have isomorphic objects. -/
theorem nonempty_iso_of_homotopyEquiv {V : Type*} [Category V] [Preadditive V]
    {C D : CochainComplex V ℤ} (hC : C.d = 0) (hD : D.d = 0) (e : HomotopyEquiv C D) (i : ℤ) :
    Nonempty (C.X i ≅ D.X i) :=
  ⟨⟨e.hom.f i, e.inv.f i, by simpa [dNext, prevD, hC] using e.homotopyHomInvId.comm i,
    by simpa [dNext, prevD, hD] using e.homotopyInvHomId.comm i⟩⟩

/-- **The formal bracket of a link diagram is known up to homotopy equivalence from Khovanov
homology**: two link diagrams have homotopy equivalent brackets if and only if their Khovanov
homologies over `𝔽₂` have equal dimensions in every homological and quantum degree. -/
theorem nonempty_homotopyEquiv_formalBracket_iff (X X' : OrientedTangleDiagram []) :
    Nonempty (HomotopyEquiv (formalBracket X) (formalBracket X')) ↔
      ∀ i j, Module.finrank (ZMod 2) (homology (ZMod 2) X.toCode.1 X.toCode.2 i j) =
        Module.finrank (ZMod 2) (homology (ZMod 2) X'.toCode.1 X'.toCode.2 i j) := by
  refine ⟨fun ⟨h⟩ i j => ?_, nonempty_homotopyEquiv_formalBracket X X'⟩
  have key (Y : OrientedTangleDiagram []) : ∃ (s : Finset (Generator Y)) (gr : s → ℤ × ℤ)
      (h1 : IsHomogeneous (trivialGrading (ZMod 2)) gr gr 1 0),
      (∀ i j, Module.finrank (ZMod 2) (homology (ZMod 2) Y.toCode.1 Y.toCode.2 i j) =
        Fintype.card {x // gr x = (i, j)}) ∧
      Nonempty (HomotopyEquiv (formalBracket Y) (emptyComplex gr 0 h1 (Matrix.mul_zero 0))) := by
    classical
    obtain ⟨s, hs⟩ := exists_isHomotopyEquivalent_zero _ _ (isHomogeneous_generatorMatrix Y)
      (generatorMatrix_mul_self Y)
    obtain ⟨e⟩ := nonempty_bracketIso Y
    obtain ⟨f⟩ := nonempty_homotopyEquiv_emptyComplex (hM := isHomogeneous_generatorMatrix Y)
      (hsq := generatorMatrix_mul_self Y) (hM' := isHomogeneous_zero)
      (hsq' := Matrix.mul_zero 0) hs
    exact ⟨s, _, isHomogeneous_zero,
      finrank_homology_eq_card _ ((isHomotopyEquivalent_generatorMatrix Y).trans hs),
      ⟨(HomotopyEquiv.ofIso e).trans f⟩⟩
  obtain ⟨s, gr, hgr, hc, ⟨e⟩⟩ := key X
  obtain ⟨s', gr', hgr', hc', ⟨e'⟩⟩ := key X'
  obtain ⟨f⟩ := nonempty_iso_of_homotopyEquiv (funext₂ fun i j => emptyBlock_zero hgr rfl i j)
    (funext₂ fun i j => emptyBlock_zero hgr' rfl i j) ((e.symm.trans h).trans e') i
  rw [hc, hc', card_eq_of_iso f]

end KhovanovB.Wehrli
