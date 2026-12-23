import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Homotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerTangle
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.PairNull

/-!
# A saddle there and back

Where inside both diagrams are two arcs and nothing else, and those after exchange the heads of
those before, every non-null chain map of parity one and degree `n - 1` sends the product of the
arcs before to a non-zero multiple of the sum of those after. So the composite of two such maps,
there and back, is up to homotopy multiplication by a non-zero multiple of the polynomial
`π_{n-1}` of two ends on different arcs.

## Main results

* `LinkHomology.KhovanovRozansky.DiagramMatching.HasPair.exists_comp_eq_scale`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open Outside MvPolynomial

section Polynomial

variable {ι : Type}

/-- A polynomial of degree zero is a rational number. -/
lemma exists_eq_algebraMap {P : MvPolynomial ι (MvPolynomial (Fin 0) ℚ)}
    (hP : HasTotalDegree P 0) : ∃ c : ℚ, P = algebraMap ℚ _ c := by
  have h₀ : P.IsHomogeneous 0 := hasTotalDegree_two_mul_iff.1 (hP.congr (by simp))
  obtain ⟨r, rfl⟩ : ∃ r, P = C r :=
    ⟨_, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h₀.totalDegree_le)⟩
  refine ⟨constantCoeff r, ?_⟩
  conv_lhs => rw [eq_C_of_isEmpty r]
  rfl

/-- With `x 0` renamed `x 3` and `x 2` renamed `x 1`, the sum of the cofactors in the equation of
the product of two exchanged arcs is a multiple of `π_{n-1}`. -/
lemma substitution_add_eq_of_exchange {n : ℕ} (hn : 0 < n) {x : Fin 4 → ι}
    (hx : Function.Injective x) {a : ℚ} {G₁ G₂ : MvPolynomial ι (MvPolynomial (Fin 0) ℚ)}
    (e : algebraMap ℚ _ a *
        (arcPolynomial n (X (x 2)) (X (x 1)) - arcPolynomial n (X (x 0)) (X (x 3))) +
      ((X (x 2) - X (x 3)) * G₁ - (X (x 0) - X (x 1)) * G₂) = 0) :
    Canon.substitution {x 2} (X (x 1)) (Canon.substitution {x 0} (X (x 3)) (G₁ + G₂)) =
      (-(a * ((n : ℚ) + 1))) • arcPolynomial (n - 1) (X (x 3)) (X (x 1)) := by
  set S₁ := Canon.substitution {x 0} (X (x 3) : MvPolynomial ι (MvPolynomial (Fin 0) ℚ))
  set S₂ := Canon.substitution {x 2} (X (x 1) : MvPolynomial ι (MvPolynomial (Fin 0) ℚ))
  have hne : ∀ {a b : Fin 4}, a ≠ b → x a ∉ ({x b} : Finset ι) :=
    fun hab => Finset.notMem_singleton.2 (hx.ne hab)
  have hS : ∀ i, S₂ (S₁ (X (x i))) = X (x (![3, 1, 1, 3] i)) := fun i => by
    fin_cases i <;>
      simp [S₁, S₂, substitution_X_of_mem, substitution_X_of_notMem, hne]
  have e' := congrArg (fun P => S₂ (S₁ P)) e
  simp only [map_add, map_sub, map_mul, map_zero, map_arcPolynomial, hS, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val,
    show ∀ r : ℚ, S₁ (algebraMap ℚ _ r) = algebraMap ℚ _ r from (S₁.restrictScalars ℚ).commutes,
    show ∀ r : ℚ, S₂ (algebraMap ℚ _ r) = algebraMap ℚ _ r from (S₂.restrictScalars ℚ).commutes,
    arcPolynomial_self] at e'
  rw [map_add, map_add]
  refine mul_left_cancel₀ (a := (X (x 3) - X (x 1) : MvPolynomial ι (MvPolynomial (Fin 0) ℚ)))
    (sub_ne_zero.2 fun e0 => absurd (hx (X_injective e0)) (by decide)) ?_
  have hg := sub_mul_arcPolynomial (n - 1)
    (X (x 3) : MvPolynomial ι (MvPolynomial (Fin 0) ℚ)) (X (x 1))
  rw [Nat.sub_add_cancel hn] at hg
  rw [Algebra.smul_def, mul_left_comm, hg, map_neg, map_mul, map_add, map_natCast, map_one]
  linear_combination -e'

end Polynomial

namespace DiagramMatching

variable {D D' : LinkDiagram} {L : DiagramMatching D D'} {n : ℕ}

/-- With every crossing outside, both diagrams have the same quantum shift. -/
lemma resolutionShift_empty_eq (hc : ∀ c, L.crossings c ≠ none)
    (hc' : ∀ c, L.symm.crossings c ≠ none) :
    resolutionShift n D ∅ = resolutionShift n D' ∅ := by
  choose σ hσ using fun c => Option.ne_none_iff_exists'.1 (hc c)
  choose τ hτ using fun c => Option.ne_none_iff_exists'.1 (hc' c)
  refine Fintype.sum_bijective σ ⟨fun a b e => L.crossings.inj (hσ a) (e ▸ hσ b), fun c =>
    ⟨τ c, Option.some.inj ((hσ (τ c)).symm.trans ((PEquiv.eq_some_iff _).1 (hτ c)))⟩⟩ _ _
    fun c => ?_
  simp [L.isPositive_eq c (σ c) (hσ c)]

namespace HasPair

variable {j : Fin 2 → Fin L.marking.arcs.length} {x : Fin 4 → L.marking.InternalMark}
  (h : L.HasPair j x)
include h

/-- The two arcs inside on the replacement of the first diagram by itself. -/
lemma source : L.source.HasPair j x where
  crossings c := mt (InnerTangle.trans_symm_eq_none_iff _ c).1 (h.crossings c)
  marks m := mt (InnerTangle.trans_symm_eq_none_iff _ m).1 (h.marks m)
  arcs i := (InnerTangle.trans_symm_eq_none_iff _ i).trans (h.arcs i)
  injective := h.injective
  get_zero := h.get_zero
  get_one := h.get_one

/-- A chain of the arcs is zero only with all its four coefficients. -/
lemma eq_zero_of_sum {A B C E : L.marking.Ring}
    (e : A • L.marking.baseChain +
        B • L.marking.addArc (j 1) (L.marking.addArc (j 0) L.marking.baseChain) +
        (C • L.marking.addArc (j 0) L.marking.baseChain +
          E • L.marking.addArc (j 1) L.marking.baseChain) = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ E = 0 := by
  classical
  obtain ⟨q, hq, hc⟩ := L.marking.cell_eq_smul_word h.arcs_ne
  have hw : L.marking.addArc (j 1) (L.marking.addArc (j 0) L.marking.baseChain) =
      q • L.marking.cell ∅ {Fin.natAdd _ (j 0), Fin.natAdd _ (j 1)} 1 := by
    rw [hc, smul_smul, hq, one_smul]
  rw [hw, ← LinkMarking.cell_singleton, ← LinkMarking.cell_singleton] at e
  have hq0 : q ≠ 0 := left_ne_zero_of_mul_eq_one hq
  have hne := (Fin.natAdd_injective L.marking.arcs.length
    ((VirtualTangleDiagram.ofLinkDiagram D).numCrossings * 2)).ne h.arcs_ne
  set a : Fin L.marking.numRows := Fin.natAdd _ (j 0)
  set b : Fin L.marking.numRows := Fin.natAdd _ (j 1)
  have n₁ : ({a, b} : Finset (Fin L.marking.numRows)) ≠ {a} := fun e' =>
    absurd (congrArg Finset.card e') (by simp [Finset.card_pair hne])
  have n₂ : ({a, b} : Finset (Fin L.marking.numRows)) ≠ {b} := fun e' =>
    absurd (congrArg Finset.card e') (by simp [Finset.card_pair hne])
  have at' := fun S => congrFun (congrFun e ∅) S
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [LinkMarking.baseChain_eq, LinkMarking.cell] using at' ∅
  · simpa [LinkMarking.baseChain_eq, LinkMarking.cell, n₁, n₂, hq0] using at' {a, b}
  · simpa [LinkMarking.baseChain_eq, LinkMarking.cell, n₁.symm, hne] using at' {a}
  · simpa [LinkMarking.baseChain_eq, LinkMarking.cell, n₂.symm, hne.symm] using at' {b}

/-- A chain free of the outside is a combination of the four products of the arcs, of the
degree that its own degree asks, and of the parity of the chain. -/
lemma exists_eq_sum {p : ZMod 2} {i k : ℤ} {v : L.marking.Chain} (hv : v ∈ L.outerFree)
    (hp : v ∈ L.marking.part n p i k) :
    ∃ A B C E : L.marking.Ring,
      v = A • L.marking.baseChain +
        B • L.marking.addArc (j 1) (L.marking.addArc (j 0) L.marking.baseChain) +
        (C • L.marking.addArc (j 0) L.marking.baseChain +
          E • L.marking.addArc (j 1) L.marking.baseChain) ∧
      (p = 0 → C = 0 ∧ E = 0) ∧ (p = 1 → A = 0 ∧ B = 0) ∧
      HasTotalDegree A (k - resolutionShift n D ∅) ∧
      HasTotalDegree B (k - resolutionShift n D ∅ - 2 * (1 - (n : ℤ))) ∧
      HasTotalDegree C (k - resolutionShift n D ∅ - (1 - (n : ℤ))) ∧
      HasTotalDegree E (k - resolutionShift n D ∅ - (1 - (n : ℤ))) := by
  classical
  obtain ⟨q, hq, hc⟩ := L.marking.cell_eq_smul_word h.arcs_ne
  have hne := (Fin.natAdd_injective L.marking.arcs.length
    ((VirtualTangleDiagram.ofLinkDiagram D).numCrossings * 2)).ne h.arcs_ne
  rw [L.marking.mem_part_iff_hasTotalDegree] at hp
  refine ⟨v ∅ ∅, q • v ∅ {Fin.natAdd _ (j 0), Fin.natAdd _ (j 1)},
    v ∅ {Fin.natAdd _ (j 0)}, v ∅ {Fin.natAdd _ (j 1)}, ?_, fun hp0 => ⟨?_, ?_⟩,
    fun hp1 => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [eq_sum_cell h.crossings hv, h.innerRows_eq]
    rw [Finset.sum_powerset_insert (Finset.notMem_singleton.2 hne),
      ← insert_empty_eq (Fin.natAdd _ (j 1)),
      Finset.sum_powerset_insert (Finset.notMem_empty _), Finset.powerset_empty,
      Finset.sum_singleton, Finset.sum_singleton,
      Finset.sum_powerset_insert (Finset.notMem_empty _), Finset.powerset_empty,
      Finset.sum_singleton, Finset.sum_singleton]
    simp only [insert_empty_eq]
    have cs : ∀ S P, L.marking.cell ∅ S P = P • L.marking.cell ∅ S 1 := fun S P => by
      rw [← L.marking.cell_smul, mul_one]
    rw [cs ∅, cs {Fin.natAdd _ (j 1)}, cs {Fin.natAdd _ (j 0)},
      cs {Fin.natAdd _ (j 0), Fin.natAdd _ (j 1)}, hc, ← LinkMarking.baseChain_eq,
      LinkMarking.cell_singleton, LinkMarking.cell_singleton, smul_assoc, smul_comm q]
    abel
  · by_contra hC
    exact zero_ne_one (α := ZMod 2) (hp0.symm.trans (by simpa using ((hp _ _).1 hC).1.symm))
  · by_contra hC
    exact zero_ne_one (α := ZMod 2) (hp0.symm.trans (by simpa using ((hp _ _).1 hC).1.symm))
  · by_contra hC
    exact one_ne_zero (α := ZMod 2) (hp1.symm.trans (by simpa using ((hp _ _).1 hC).1.symm))
  · by_contra hC
    have e := ((hp _ _).1 (right_ne_zero_of_smul hC)).1
    rw [Finset.card_pair hne, hp1] at e
    exact absurd e (by decide)
  all_goals have hd := fun S => (hp ∅ S).2
  · exact (hd ∅).congr (by simp)
  · rw [Algebra.smul_def]
    refine ((hasTotalDegree_C q).mul (hd _)).congr ?_
    rw [Finset.sum_pair hne, L.marking.rowDegree_arcRow, L.marking.rowDegree_arcRow]
    simp only [Finset.card_empty, Nat.cast_zero]
    ring
  · refine (hd _).congr ?_
    simp [L.marking.rowDegree_arcRow]
  · refine (hd _).congr ?_
    simp [L.marking.rowDegree_arcRow]

/-- Multiplication by a polynomial that vanishes when the two ends of each arc are identified is
null-homotopic. -/
lemma isNullHomotopic_scale {P : L.marking.Ring} {d : ℤ} (hP : HasTotalDegree P d)
    (h₀ : Canon.substitution {x 2} (X (x 1))
      (Canon.substitution {x 0} (X (x 3) : L.marking.Ring) P) = 0) :
    L.source.IsNullHomotopic n 0 d (LinkMarking.scale L.marking P) := by
  classical
  set S₁ := Canon.substitution {x 0} (X (x 3) : L.marking.Ring)
  have hd₁ : HasTotalDegree (S₁ P) d := by
    refine hP.map_algHom S₁ fun m => ?_
    by_cases hm : m ∈ ({x 0} : Finset L.marking.InternalMark)
    · simpa [S₁, substitution_X_of_mem _ _ hm] using hasTotalDegree_X (x 3)
    · simpa [S₁, substitution_X_of_notMem _ _ hm] using hasTotalDegree_X m
  obtain ⟨Q₁, hQ₁, hQ₁d⟩ := exists_mul_eq_of_substitution
    (h.injective.ne (by decide : (0 : Fin 4) ≠ 3)) (P := P - S₁ P)
    ((mem_substitutionIdeal_iff (substitution_X_of_notMem _ _
      (Finset.notMem_singleton.2 (h.injective.ne (by decide))))).1 (sub_substitution_mem _ _ P))
  obtain ⟨Q₂, hQ₂, hQ₂d⟩ := exists_mul_eq_of_substitution
    (h.injective.ne (by decide : (2 : Fin 4) ≠ 1)) (P := S₁ P) h₀
  have n₁ := (L.isNullHomotopic_arc_sub n ((h.arcs (j 0)).2 (.inl rfl))).scale_comp
    (L := L.source) (hQ₁d d (hP.sub hd₁))
  have n₂ := (L.isNullHomotopic_arc_sub n ((h.arcs (j 1)).2 (.inr rfl))).scale_comp
    (L := L.source) (hQ₂d d hd₁)
  rw [add_sub_cancel] at n₁ n₂
  refine Eq.mp (congrArg (L.source.IsNullHomotopic n 0 _)
      (LinearMap.ext fun (v : L.marking.Chain) => ?_))
    (IsNullHomotopic.add n₁ n₂)
  show (Q₁ : L.marking.Ring) •
      ((L.marking.arcs.get (j 0)).1 - (L.marking.arcs.get (j 0)).2) • (v : L.marking.Chain) +
    (Q₂ : L.marking.Ring) •
      ((L.marking.arcs.get (j 1)).1 - (L.marking.arcs.get (j 1)).2) • (v : L.marking.Chain) = P • v
  rw [h.get_zero, h.get_one, smul_smul, smul_smul, ← add_smul, mul_comm Q₁, mul_comm Q₂, hQ₁,
    hQ₂, sub_add_cancel]

variable {j' : Fin 2 → Fin L.marking'.arcs.length} {z : Fin 4 → L.marking'.InternalMark}
  (h' : L.symm.HasPair j' z) (hz : ∀ i, z (Equiv.swap 1 3 i) ∈ L.marks (x i))
  {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
include h' hz

omit h h' in
/-- The renamed ends. -/
lemma markHom_exchange : L.markHom (X (x 0)) = X (z 0) ∧ L.markHom (X (x 1)) = X (z 3) ∧
    L.markHom (X (x 2)) = X (z 2) ∧ L.markHom (X (x 3)) = X (z 1) :=
  ⟨L.markHom_X (hz 0), L.markHom_X (hz 1), L.markHom_X (hz 2), L.markHom_X (hz 3)⟩

/-- **The value of a non-null map on the product of the two arcs before.** -/
lemma exists_apply_word (hf : L.IsChainMap n 1 ((n : ℤ) - 1) f)
    (hne : ¬ L.IsNullHomotopic n 1 ((n : ℤ) - 1) f) :
    ∃ c : ℚ, c ≠ 0 ∧ f (L.marking.addArc (j 1) (L.marking.addArc (j 0) L.marking.baseChain)) =
      c • (L.marking'.addArc (j' 0) L.marking'.baseChain +
        L.marking'.addArc (j' 1) L.marking'.baseChain) := by
  classical
  have hsmul : ∀ P v, f (P • v) = L.markHom P • f v := hf.1.map_smul_markHom h.marks
  obtain ⟨-, -, -, t₁₂⟩ := L.marking.twoTerms_apply n h.arcs_ne
  obtain ⟨-, s₁, s₂, -⟩ := L.marking'.twoTerms_apply n h'.arcs_ne
  simp only [← h.innerTotal_eq n, h.get_zero, h.get_one] at t₁₂
  have hT' : L.innerTotal' n = L.marking'.rowTerm n (Fin.natAdd _ (j' 0)) +
      L.marking'.rowTerm n (Fin.natAdd _ (j' 1)) := h'.innerTotal_eq n
  simp only [← hT', show L.marking'.arcs.get (j' 0) = (X (z 0), X (z 3)) from h'.get_zero,
    show L.marking'.arcs.get (j' 1) = (X (z 2), X (z 1)) from h'.get_one] at s₁ s₂
  have hfw : L.marking.addArc (j 1) (L.marking.addArc (j 0) L.marking.baseChain) ∈ L.outerFree :=
    addArc_mem_outerFree ((h.arcs _).2 (.inr rfl))
      (addArc_mem_outerFree ((h.arcs _).2 (.inl rfl)) baseChain_mem_outerFree)
  have hp : f (L.marking.addArc (j 1) (L.marking.addArc (j 0) L.marking.baseChain)) ∈
      L.marking'.part n 1 0 (resolutionShift n D ∅ + (1 - (n : ℤ))) := by
    have := hf.2.1 _ _ _ (L.marking.addArc_mem_part n (j 1)
      (L.marking.addArc_mem_part n (j 0) (L.marking.baseChain_mem_part n)))
    rwa [show (0 : ZMod 2) + 1 + 1 + 1 = 1 from by decide, add_zero,
      show resolutionShift n D ∅ + (1 - (n : ℤ)) + (1 - n) + (n - 1) =
        resolutionShift n D ∅ + (1 - n) by ring] at this
  obtain ⟨A, B, C, E, e, -, hAB, -, -, hC, hE⟩ := h'.exists_eq_sum (hf.1.apply_mem hfw) hp
  obtain ⟨rfl, rfl⟩ := hAB rfl
  have hdeg : resolutionShift n D ∅ + (1 - (n : ℤ)) - resolutionShift n D' ∅ -
      (1 - (n : ℤ)) = 0 := by
    rw [resolutionShift_empty_eq h.crossings h'.crossings]
    ring
  obtain ⟨c, rfl⟩ := exists_eq_algebraMap (hC.congr hdeg)
  obtain ⟨c₂, rfl⟩ := exists_eq_algebraMap (hE.congr hdeg)
  have e' : f (L.marking.addArc (j 1) (L.marking.addArc (j 0) L.marking.baseChain)) =
      c • L.marking'.addArc (j' 0) L.marking'.baseChain +
        c₂ • L.marking'.addArc (j' 1) L.marking'.baseChain := by
    rw [e, zero_smul, zero_smul, add_zero, zero_add, algebraMap_smul, algebraMap_smul]
    rfl
  clear e
  obtain ⟨e₀, e₁, e₂, e₃⟩ := markHom_exchange hz
  have eq₁₂ := hf.1.totalDifferential_comp_iff.1 hf.2.2.1 _ hfw
  rw [e', map_add, map_smul, map_smul, s₁, s₂, t₁₂, map_sub, hsmul, hsmul, map_sub, map_sub, e₀,
    e₁, e₂, e₃, ZMod.val_one, pow_one] at eq₁₂
  have hval : c = c₂ := by
    have q₀ := congrFun (congrFun eq₁₂ ∅) ∅
    have hb : ∀ i : Fin 2, L.marking'.addArc (j' i) L.marking'.baseChain ∅ ∅ = 0 := fun i => by
      simp [LinkMarking.addArc, LinkMarking.rowUp_apply_apply]
    have hb₁₂ : ∀ v, L.marking'.addArc (j' 1) v ∅ ∅ = 0 := fun v => by
      simp [LinkMarking.addArc, LinkMarking.rowUp_apply_apply]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hb₁₂,
      mul_zero, sub_zero, add_zero, neg_smul, one_smul] at q₀
    have hzi : Function.Injective z := h'.injective
    have q₁ := congrArg (MvPolynomial.eval₂Hom (constantCoeff : MvPolynomial (Fin 0) ℚ →+* ℚ)
      fun m => if m = z 0 ∨ m = z 1 then (1 : ℚ) else 0) q₀
    simp [LinkMarking.baseChain_eq, LinkMarking.cell, hzi.eq_iff, Algebra.smul_def] at q₁
    linarith
  subst hval
  refine ⟨c, fun hc => hne ?_, by rw [e', smul_add]⟩
  refine h.isNullHomotopic hf.1 hf.2.1 hf.2.2.1 ?_
  rw [e', hc, zero_smul, zero_smul, add_zero]

/-- The sum of the values of a map back on the two arcs after is a multiple of the product of
those before, which is a multiple of `π_{n-1}` when the ends of each arc are identified. -/
lemma exists_apply_add (hn : 0 < n) {g : L.marking'.Chain →ₗ[ℚ] L.marking.Chain}
    (hg : L.symm.IsChainMap n 1 ((n : ℤ) - 1) g) {c' : ℚ}
    (hgw : g (L.marking'.addArc (j' 1) (L.marking'.addArc (j' 0) L.marking'.baseChain)) =
      c' • (L.marking.addArc (j 0) L.marking.baseChain +
        L.marking.addArc (j 1) L.marking.baseChain)) :
    ∃ G : L.marking.Ring, HasTotalDegree G (2 * ((n : ℤ) - 1)) ∧
      g (L.marking'.addArc (j' 0) L.marking'.baseChain +
          L.marking'.addArc (j' 1) L.marking'.baseChain) =
        G • L.marking.addArc (j 1) (L.marking.addArc (j 0) L.marking.baseChain) ∧
      Canon.substitution {x 2} (X (x 1)) (Canon.substitution {x 0} (X (x 3)) G) =
        (-(c' * ((n : ℚ) + 1))) • arcPolynomial (n - 1) (X (x 3)) (X (x 1)) := by
  classical
  obtain ⟨-, t₁, t₂, -⟩ := L.marking.twoTerms_apply n h.arcs_ne
  obtain ⟨-, -, -, s₁₂⟩ := L.marking'.twoTerms_apply n h'.arcs_ne
  simp only [← h.innerTotal_eq n, h.get_zero, h.get_one] at t₁ t₂
  have hT' : L.innerTotal' n = L.marking'.rowTerm n (Fin.natAdd _ (j' 0)) +
      L.marking'.rowTerm n (Fin.natAdd _ (j' 1)) := h'.innerTotal_eq n
  simp only [← hT', show L.marking'.arcs.get (j' 0) = (X (z 0), X (z 3)) from h'.get_zero,
    show L.marking'.arcs.get (j' 1) = (X (z 2), X (z 1)) from h'.get_one] at s₁₂
  let σ : L.marking'.Ring →ₐ[MvPolynomial (Fin 0) ℚ] L.marking.Ring := L.symm.markHom
  have hgs : ∀ (P : L.marking'.Ring) v, g (P • v) = σ P • g v :=
    hg.1.map_smul_markHom h'.marks
  have hσ : ∀ i, σ (X (z (Equiv.swap 1 3 i))) = X (x i) := fun i =>
    L.symm.markHom_X ((PEquiv.mem_iff_mem _).2 (hz i))
  have hσ₀ : σ (X (z 0)) = X (x 0) ∧ σ (X (z 3)) = X (x 1) ∧ σ (X (z 2)) = X (x 2) ∧
      σ (X (z 1)) = X (x 3) := ⟨hσ 0, hσ 1, hσ 2, hσ 3⟩
  have hfree : ∀ i, L.marking'.addArc (j' i) L.marking'.baseChain ∈ L.symm.outerFree :=
    fun i => addArc_mem_outerFree (L := L.symm) ((h'.arcs _).2
      ((Fin.forall_fin_two (p := fun i => j' i = j' 0 ∨ j' i = j' 1)).2 ⟨.inl rfl, .inr rfl⟩ i))
      (baseChain_mem_outerFree (L := L.symm))
  have heven : ∀ i, ∃ A G : L.marking.Ring,
      g (L.marking'.addArc (j' i) L.marking'.baseChain) = A • L.marking.baseChain +
        G • L.marking.addArc (j 1) (L.marking.addArc (j 0) L.marking.baseChain) ∧
      HasTotalDegree A 0 ∧ HasTotalDegree G (2 * ((n : ℤ) - 1)) := fun i => by
    have hp := hg.2.1 _ _ _ (L.marking'.addArc_mem_part n (j' i)
      (L.marking'.baseChain_mem_part n))
    rw [show (0 : ZMod 2) + 1 + 1 = 0 from by decide, add_zero] at hp
    obtain ⟨A, G, C, E, e, hCE, -, hA, hG, -, -⟩ :=
      h.exists_eq_sum (hg.1.apply_mem (hfree i)) hp
    obtain ⟨rfl, rfl⟩ := hCE rfl
    have hsh := resolutionShift_empty_eq (n := n) h.crossings h'.crossings
    exact ⟨A, G, e.trans (by rw [zero_smul, zero_smul, add_zero, add_zero]),
      hA.congr (by rw [hsh]; ring), hG.congr (by rw [hsh]; ring)⟩
  obtain ⟨A₁, G₁, hu₁, hA₁, hG₁⟩ := heven 0
  obtain ⟨A₂, G₂, hu₂, hA₂, hG₂⟩ := heven 1
  have hw₁₂ : L.marking'.addArc (j' 1) (L.marking'.addArc (j' 0) L.marking'.baseChain) ∈
      L.symm.outerFree :=
    addArc_mem_outerFree (L := L.symm) ((h'.arcs _).2 (.inr rfl)) (hfree 0)
  have hcomm := hg.1.totalDifferential_comp_iff.1 hg.2.2.1
  have e : ∀ v : L.marking'.Chain, v ∈ L.symm.outerFree →
      L.innerTotal n (g v) = (-1 : ℚ) ^ (1 : ZMod 2).val • g (L.innerTotal' n v) := hcomm
  replace e := e _ hw₁₂
  rw [hgw, map_smul, map_add, t₁, t₂, s₁₂, map_sub, hgs, hgs, map_sub, map_sub, hσ₀.1, hσ₀.2.1,
    hσ₀.2.2.1, hσ₀.2.2.2, hu₁, hu₂, ZMod.val_one, pow_one,
    ← algebraMap_smul L.marking.Ring c', ← algebraMap_smul L.marking.Ring (-1 : ℚ), map_neg,
    map_one] at e
  obtain ⟨keyA, keyB, -, -⟩ := h.eq_zero_of_sum (C := 0) (E := 0)
    (A := algebraMap ℚ _ c' * (X (x 0) - X (x 3) + (X (x 2) - X (x 1))) +
      ((X (x 2) - X (x 3)) * A₁ - (X (x 0) - X (x 1)) * A₂))
    (B := algebraMap ℚ _ c' * (arcPolynomial n (X (x 2)) (X (x 1)) -
        arcPolynomial n (X (x 0)) (X (x 3))) +
      ((X (x 2) - X (x 3)) * G₁ - (X (x 0) - X (x 1)) * G₂))
    (by rw [← sub_eq_zero.2 e]; module)
  have hκ : A₁ + A₂ = 0 := by
    obtain ⟨κ, hκ⟩ := exists_eq_algebraMap (hA₁.add hA₂)
    let ev := MvPolynomial.eval₂Hom (constantCoeff : MvPolynomial (Fin 0) ℚ →+* ℚ)
      fun m => if m = x 1 ∨ m = x 2 then (1 : ℚ) else 0
    have e₁ := congrArg ev keyA
    have e₂ := congrArg ev hκ
    simp [ev, h.injective.eq_iff] at e₁ e₂
    rw [hκ, show κ = 0 by linarith, map_zero]
  refine ⟨G₁ + G₂, hG₁.add hG₂, ?_, substitution_add_eq_of_exchange hn h.injective keyB⟩
  rw [map_add, hu₁, hu₂, eq_neg_of_add_eq_zero_right hκ]
  module

/-- **A non-null map there and one back compose to a multiple of `π_{n-1}` of two ends.** -/
theorem exists_comp_eq_scale (hn : 0 < n) (hf : L.IsChainMap n 1 ((n : ℤ) - 1) f)
    (hfne : ¬ L.IsNullHomotopic n 1 ((n : ℤ) - 1) f)
    {g : L.marking'.Chain →ₗ[ℚ] L.marking.Chain} (hg : L.symm.IsChainMap n 1 ((n : ℤ) - 1) g)
    (hgne : ¬ L.symm.IsNullHomotopic n 1 ((n : ℤ) - 1) g) :
    ∃ q : ℚ, q ≠ 0 ∧ L.source.IsNullHomotopic n 0 (2 * ((n : ℤ) - 1))
      (g ∘ₗ f - LinkMarking.scale L.marking
        (q • arcPolynomial (n - 1) (X (x 3)) (X (x 1)))) := by
  classical
  obtain ⟨c, hc, hfw⟩ := h.exists_apply_word h' hz hf hfne
  have hz' : ∀ i, x (Equiv.swap 1 3 i) ∈ L.symm.marks (z i) := fun i => by
    have := hz (Equiv.swap 1 3 i)
    rw [Equiv.swap_apply_self] at this
    exact (PEquiv.mem_iff_mem _).2 this
  obtain ⟨c', hc', hgw⟩ := h'.exists_apply_word h hz' hg hgne
  obtain ⟨G, hG, hgu, hGS⟩ := h.exists_apply_add h' hz hn hg hgw
  set R : L.marking.Ring := c • G with hR
  set π : L.marking.Ring := arcPolynomial (n - 1) (X (x 3)) (X (x 1)) with hπ
  set q : ℚ := -(c * c' * ((n : ℚ) + 1)) with hq
  refine ⟨q, neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hc hc') (by positivity)), ?_⟩
  let φ : L.marking.Chain →ₗ[ℚ] L.marking.Chain := g ∘ₗ f
  have hφOL : L.source.IsOutsideLinear 0 0 φ := by
    have t := DiagramMatching.IsOutsideLinear.comp (L := L) (L' := L.symm) rfl hg.1 hf.1
    rw [show (1 : ZMod 2) + 1 = 0 from by decide, add_zero] at t
    exact t
  have hφq : L.source.IsHomogeneous n 0 0 (2 * ((n : ℤ) - 1)) φ := by
    have t := DiagramMatching.IsHomogeneous.comp (L := L) (L' := L.symm) rfl hg.2.1 hf.2.1
    rw [show (1 : ZMod 2) + 1 = 0 from by decide, add_zero,
      show ((n : ℤ) - 1) + (n - 1) = 2 * (n - 1) by ring] at t
    exact t
  have hRdeg : HasTotalDegree R (2 * ((n : ℤ) - 1)) := by
    rw [hR, Algebra.smul_def]
    exact ((hasTotalDegree_C c).mul hG).congr (zero_add _)
  have hπdeg : HasTotalDegree (q • π) (2 * ((n : ℤ) - 1)) := by
    rw [hπ, arcPolynomial, Finset.smul_sum]
    refine HasTotalDegree.sum _ fun k hk => ?_
    rw [Algebra.smul_def]
    have := Finset.mem_range.1 hk
    exact ((hasTotalDegree_C q).mul
      (((hasTotalDegree_X _).pow k).mul ((hasTotalDegree_X _).pow (n - 1 - k)))).congr (by omega)
  have hcS : ∀ (r : ℚ) (P : L.marking.Ring),
      Canon.substitution {x 2} (X (x 1)) (Canon.substitution {x 0} (X (x 3)) (r • P)) =
        r • Canon.substitution {x 2} (X (x 1) : L.marking.Ring)
          (Canon.substitution {x 0} (X (x 3)) P) := fun r P =>
    (congrArg _ (LinearMap.map_smul_of_tower
      (Canon.substitution {x 0} (X (x 3) : L.marking.Ring)).toLinearMap r P)).trans
      (LinearMap.map_smul_of_tower
        (Canon.substitution {x 2} (X (x 1) : L.marking.Ring)).toLinearMap r _)
  have hsub : φ - LinkMarking.scale L.marking R =
      φ + (-1 : ℚ) • LinkMarking.scale L.marking R := LinearMap.ext fun v => by
    simp [sub_eq_add_neg]
  have hkill : φ (L.marking.addArc (j 1) (L.marking.addArc (j 0) L.marking.baseChain)) -
      R • L.marking.addArc (j 1) (L.marking.addArc (j 0) L.marking.baseChain) = 0 := by
    simp only [φ, LinearMap.comp_apply]
    rw [hfw, map_smul, hgu, hR, smul_assoc, sub_self]
  have hψOL : L.source.IsOutsideLinear 0 0 (φ - LinkMarking.scale L.marking R) := by
    rw [hsub]
    exact hφOL.add ((L.isOutsideLinear_source_scale R).smul (-1))
  have hψq : L.source.IsHomogeneous n 0 0 (2 * ((n : ℤ) - 1))
      (φ - LinkMarking.scale L.marking R) := by
    rw [hsub]
    exact hφq.add ((L.isHomogeneous_source_scale (n := n) hRdeg).smul (-1))
  have hnull₁ : L.source.IsNullHomotopic n 0 (2 * ((n : ℤ) - 1))
      (φ - LinkMarking.scale L.marking R) :=
    h.source.isNullHomotopic hψOL hψq (LinearMap.ext fun (v : L.marking.Chain) => by
      have hcm : ∀ w, L.marking.totalDifferential n (R • w) =
          R • L.marking.totalDifferential n w := fun w => funext fun s =>
        map_smul (koszulDifferential (L.marking.first n s) (L.marking.second s)) R (w s)
      have e₁ : L.marking'.totalDifferential n (f v) =
          (-1 : ℚ) ^ (1 : ZMod 2).val • f (L.marking.totalDifferential n v) :=
        LinearMap.congr_fun hf.2.2.1 v
      have e₂ : L.marking.totalDifferential n (g (f v)) =
          (-1 : ℚ) ^ (1 : ZMod 2).val • g (L.marking'.totalDifferential n (f v)) :=
        LinearMap.congr_fun hg.2.2.1 (f v)
      show L.marking.totalDifferential n (g (f v) - R • v) = (-1 : ℚ) ^ (0 : ZMod 2).val •
        (g (f (L.marking.totalDifferential n v)) - R • L.marking.totalDifferential n v)
      rw [map_sub, hcm, e₂, e₁, map_smul, smul_smul, ZMod.val_one, ZMod.val_zero, pow_one,
        pow_zero, one_smul, neg_one_mul, neg_neg, one_smul]) hkill
  have hnull₂ := h.isNullHomotopic_scale (n := n) (hRdeg.sub hπdeg) (by
    rw [map_sub, map_sub, hR, hcS, hGS, hcS, hπ, map_arcPolynomial, map_arcPolynomial]
    simp [substitution_X_of_notMem, h.injective.eq_iff, smul_smul, hq, mul_assoc])
  refine Eq.mp (congrArg (L.source.IsNullHomotopic n 0 _)
      (LinearMap.ext fun (v : L.marking.Chain) => ?_))
    (hnull₁.add hnull₂)
  show g (f v) - R • v + (R - q • π) • v = g (f v) - (q • π) • v
  module

end HasPair

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
