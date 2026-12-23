/-
The normal form of a graded nilpotent operator with a covector.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.GoodPair
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.GradedStrings
import Mathlib.Data.Finset.Sort

/-!
# Normal form of a graded pair

A nilpotent operator which shifts a grading by `e`, with a covector living in degree zero, has a
homogeneous basis made of a good part, following the pattern of a Young diagram, and of strings
killed by the covector: in the strings of `SkeinStructure.GradedStrings.exists_isStrings_marks`
the arms and legs at the marks are strictly ordered, so the marked ones are the hooks of a
diagram.

## Main results

* `SkeinStructure.PlaneCurve.exists_normalForm`: the normal form.
-/

open Module Submodule

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {ι : Type} {D : ℕ}

/-- The degrees are independent. -/
private theorem iSupIndep_gradePiece (deg : ι → ZMod D) : iSupIndep (gradePiece deg) := by
  refine fun r => disjoint_def.mpr fun v hv hv' => funext fun i => ?_
  by_cases hi : deg i = r
  · have h : (⨆ (s) (_ : s ≠ r), gradePiece deg s) ≤ LinearMap.ker (LinearMap.proj i) :=
      iSup₂_le fun s hs => iInf₂_le_of_le i (fun h => hs (h.symm.trans hi)) le_rfl
    exact h hv'
  · simp only [gradePiece, mem_iInf] at hv
    exact hv i hi

/-- The degrees span. -/
private theorem iSup_gradePiece [Finite ι] (deg : ι → ZMod D) : ⨆ r, gradePiece deg r = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  refine eq_top_iff.mpr fun v _ => ?_
  rw [← Finset.univ_sum_single v]
  refine sum_mem fun i _ => mem_iSup_of_mem (deg i) ?_
  simp only [gradePiece, mem_iInf]
  intro j hj
  exact Pi.single_eq_of_ne (M := fun _ : ι => ℂ) (fun h : j = i => hj (h ▸ rfl)) (v i)

/-- The position `q` of the hook of the diagonal cell `(i, i)` with arm `m`, from the end of the
arm to the end of the leg. -/
private def hookCell (i m q : ℕ) : ℕ × ℕ :=
  if q ≤ m then (i, i + (m - q)) else (i + (q - m), i)

/-- A strictly decreasing sequence falls by at least one at each step. -/
private theorem add_sub_le_of_strictAnti {r : ℕ} {f : Fin r → ℕ} (hf : StrictAnti f) (i : Fin r) :
    ∀ j : Fin r, i ≤ j → f j + ((j : ℕ) - i) ≤ f i := by
  rintro ⟨j, hj⟩ hij
  induction j with
  | zero => rw [show i = ⟨0, hj⟩ from le_antisymm hij (Nat.zero_le _)]; simp
  | succ j ih =>
    rcases hij.eq_or_lt with h | h
    · simp [h]
    have hlt : f ⟨j + 1, hj⟩ < f ⟨j, by omega⟩ := hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    have hle := ih (by omega) (Nat.lt_succ_iff.mp h)
    simp only at hle ⊢
    have : (i : ℕ) ≤ j := Nat.lt_succ_iff.mp h
    omega

/-- Hooks with strictly decreasing arms and legs make a diagram. -/
private theorem exists_hookDiagram {r : ℕ} {k m : Fin r → ℕ} (hmk : ∀ i, m i < k i)
    (hm : StrictAnti m) (hl : StrictAnti fun i => k i - 1 - m i) :
    ∃ (ν : YoungDiagram) (φ : (Σ i : Fin r, Fin (k i)) ≃ ν.cells),
      ∀ x, ((φ x : ν.cells) : ℕ × ℕ) = hookCell x.1 (m x.1) x.2 := by
  classical
  let g : (Σ i : Fin r, Fin (k i)) → ℕ × ℕ := fun x => hookCell x.1 (m x.1) x.2
  let cs : Finset (ℕ × ℕ) := Finset.univ.image g
  have hginj : Function.Injective g := by
    rintro ⟨i, q⟩ ⟨i', q'⟩ h
    simp only [g, hookCell] at h
    have hii : i = i' := Fin.ext (by
      split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega)
    subst hii
    have hqq : q = q' := Fin.ext (by
      split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega)
    rw [hqq]
  have hlow : IsLowerSet (cs : Set (ℕ × ℕ)) := by
    rintro p ⟨i', j'⟩ ⟨hi', hj'⟩ hp
    rw [Finset.mem_coe, Finset.mem_image] at hp ⊢
    obtain ⟨⟨I, q⟩, -, rfl⟩ := hp
    have hq := q.2
    have hI := hmk I
    simp only [g, hookCell] at hi' hj' ⊢
    by_cases hc : i' ≤ j'
    · have hlt : i' ≤ I := by split_ifs at hi' hj' <;> simp only at hi' hj' <;> omega
      let J : Fin r := ⟨i', hlt.trans_lt I.2⟩
      have hJ := add_sub_le_of_strictAnti hm J I hlt
      have hJk := hmk J
      simp only [J] at hJ
      refine ⟨⟨J, m J - (j' - i'), by omega⟩, Finset.mem_univ _, ?_⟩
      have hb : j' - i' ≤ m J := by
        simp only [J]
        split_ifs at hi' hj' <;> simp only at hi' hj' <;> omega
      simp only [J] at hb ⊢
      rw [if_pos (Nat.sub_le _ _)]
      exact Prod.ext rfl (by simp only; omega)
    · have hlt : j' ≤ I := by split_ifs at hi' hj' <;> simp only at hi' hj' <;> omega
      let J : Fin r := ⟨j', hlt.trans_lt I.2⟩
      have hJ := add_sub_le_of_strictAnti hl J I hlt
      have hJk := hmk J
      simp only [J] at hJ hJk
      have hb : i' - j' ≤ k J - 1 - m J := by
        simp only [J]
        split_ifs at hi' hj' <;> simp only at hi' hj' <;> omega
      simp only [J] at hb
      refine ⟨⟨J, m J + (i' - j'), by simp only [J]; omega⟩, Finset.mem_univ _, ?_⟩
      simp only [J]
      rw [if_neg (by omega)]
      exact Prod.ext (by simp only; omega) rfl
  refine ⟨⟨cs, hlow⟩, Equiv.ofBijective
    (fun x => ⟨g x, Finset.mem_image_of_mem g (Finset.mem_univ x)⟩)
    ⟨fun x y h => hginj (congrArg Subtype.val h), fun c => ?_⟩, fun x => rfl⟩
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp c.2
  exact ⟨x, Subtype.ext hx⟩

/-- The content falls by one along a hook. -/
private theorem content_hookCell (i m q : ℕ) : content (hookCell i m q) = (m : ℤ) - q := by
  simp only [hookCell, content]
  split_ifs <;> simp only <;> omega

/-- The pattern moves along the hooks. -/
private theorem nextCell_hookCell (i m q : ℕ) :
    nextCell (hookCell i m q) = hookCell i m (q + 1) := by
  rcases lt_trichotomy q m with h | rfl | h
  · have h' : i < i + (m - q) := by omega
    simp only [hookCell, nextCell, if_pos h.le, if_pos h', if_pos (Nat.succ_le_of_lt h)]
    exact Prod.ext rfl (by simp only; omega)
  · simp [hookCell, nextCell]
  · have h' : ¬ i + (q - m) < i := by omega
    simp only [hookCell, nextCell, if_neg (not_le.mpr h), if_neg h',
      if_neg (show ¬ q + 1 ≤ m by omega)]
    exact Prod.ext (by simp only; omega) rfl

/-- A hook meets the diagonal at the position of its arm. -/
private theorem diagValue_hookCell (i m q : ℕ) :
    diagValue (hookCell i m q) = if q = m then 1 else 0 := by
  simp only [hookCell, diagValue]
  split_ifs <;> simp_all <;> omega

variable [Fintype ι]

/-- A graded nilpotent operator with a covector in degree zero is, in a homogeneous basis, a good
pair and strings killed by the covector. -/
theorem exists_normalForm (deg : ι → ZMod D) (e : ZMod D)
    (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) (hnil : IsNilpotent a)
    (ha : ∀ r, (gradePiece deg r).map a ≤ gradePiece deg (r + e))
    (hη : ∀ r ≠ 0, gradePiece deg r ≤ LinearMap.ker η) :
    ∃ (ν : YoungDiagram) (p : ℕ) (k : Fin p → ℕ) (d : Fin p → ZMod D)
      (b : Basis (ν.cells ⊕ Σ i : Fin p, Fin (k i)) ℂ (ι → ℂ)),
      (∀ c : ν.cells, a (b (.inl c)) = goodNext ν (fun c' => b (.inl c')) c ∧
        η (b (.inl c)) = diagValue c.1 ∧
        b (.inl c) ∈ gradePiece deg (-(content c.1 : ZMod D) * e)) ∧
      ∀ q : Σ i : Fin p, Fin (k i),
        a (b (.inr q)) =
          (if h : (q.2 : ℕ) + 1 < k q.1 then b (.inr ⟨q.1, ⟨q.2 + 1, h⟩⟩) else 0) ∧
        η (b (.inr q)) = 0 ∧ b (.inr q) ∈ gradePiece deg (d q.1 + (q.2 : ℕ) • e) := by
  classical
  obtain ⟨p, len, d, u, mk, hS, hord⟩ :=
    GradedStrings.exists_isStrings_marks (Z := a) (η := η) (σ := fun r => r + e) (r₀ := 0)
      (iSupIndep_gradePiece deg) (iSup_gradePiece deg) hnil
      (fun r => map_le_iff_le_comap.mp (ha r)) (add_left_injective e) hη
  have hpow (i : Fin p) (q : ℕ) : (a ^ q) (u i) ∈ gradePiece deg (d i + q • e) := by
    simpa [add_right_iterate] using
      GradedStrings.pow_mem (fun r => map_le_iff_le_comap.mp (ha r)) (hS.mem i) q
  let M : Finset (Fin p) := Finset.univ.filter fun i => (mk i).isSome
  let m : Fin p → ℕ := fun i => (mk i).getD 0
  have hM : ∀ i ∈ M, mk i = some (m i) := fun i hi => by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
    simp [m, ht]
  have hunmarked : ∀ i, i ∉ M → mk i = none := fun i hi => by simpa [M] using hi
  have hinj : Set.InjOn m M := fun i hi j hj hij => by
    by_contra hne
    rcases hord i j _ _ (hM i hi) (hM j hj) hne with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  let g : Fin (M.image m).card → ℕ := fun i => (M.image m).orderEmbOfFin rfl i.rev
  have hg : ∀ i, g i ∈ M.image m := fun i => Finset.orderEmbOfFin_mem _ _ _
  choose σ hσM hσm using fun i => Finset.mem_image.mp (hg i)
  have hganti : StrictAnti g := fun i j hij =>
    ((M.image m).orderEmbOfFin rfl).strictMono (Fin.rev_lt_rev.mpr hij)
  have hσinj : Function.Injective σ := fun i j hij => hganti.injective (by rw [← hσm, hij, hσm])
  have hσsurj : ∀ i ∈ M, ∃ r, σ r = i := fun i hi => by
    have h : m i ∈ Set.range ((M.image m).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem m hi
    obtain ⟨r, hr⟩ := h
    refine ⟨r.rev, hinj (hσM _) hi ?_⟩
    rw [hσm]
    simpa [g] using hr
  have hmk : ∀ r, m (σ r) < len (σ r) := fun r => hS.mark_lt (hM _ (hσM r))
  obtain ⟨ν, φ, hφ⟩ := exists_hookDiagram (k := fun r => len (σ r))
    (m := fun r => m (σ r)) hmk
    (fun i j hij => by simpa [hσm] using hganti hij)
    (fun i j hij => by
      have hlt : m (σ j) < m (σ i) := by rw [hσm, hσm]; exact hganti hij
      have := hmk j
      dsimp only
      rcases hord _ _ _ _ (hM _ (hσM i)) (hM _ (hσM j)) (hσinj.ne hij.ne) with
        ⟨h, -⟩ | ⟨-, h⟩ <;> omega)
  let ψ : Fin (Fintype.card {i // i ∉ M}) ≃ {i // i ∉ M} := (Fintype.equivFin _).symm
  let k : Fin (Fintype.card {i // i ∉ M}) → ℕ := fun i => len (ψ i).1
  let emb : ν.cells ⊕ (Σ i, Fin (k i)) → Σ i, Fin (len i) :=
    Sum.elim (fun c => ⟨σ (φ.symm c).1, (φ.symm c).2⟩) fun q => ⟨(ψ q.1).1, q.2⟩
  have hemb : Function.Bijective emb := by
    constructor
    · rintro (c | ⟨i, q⟩) (c' | ⟨i', q'⟩) h <;> simp only [emb, Sum.elim_inl, Sum.elim_inr] at h
      · refine congrArg Sum.inl (φ.symm.injective ?_)
        generalize φ.symm c = x at h
        generalize φ.symm c' = y at h
        obtain ⟨x1, x2⟩ := x
        obtain ⟨y1, y2⟩ := y
        obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
        obtain rfl := hσinj h1
        exact congrArg _ (eq_of_heq h2)
      · have h' : σ (φ.symm c).1 = (ψ i').1 := congrArg Sigma.fst h
        exact absurd (h' ▸ hσM (φ.symm c).1) (ψ i').2
      · have h' : σ (φ.symm c').1 = (ψ i).1 := (congrArg Sigma.fst h).symm
        exact absurd (h' ▸ hσM (φ.symm c').1) (ψ i).2
      · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
        obtain rfl := ψ.injective (Subtype.ext h1)
        rw [eq_of_heq h2]
    · rintro ⟨i, q⟩
      by_cases hi : i ∈ M
      · obtain ⟨r, rfl⟩ := hσsurj i hi
        refine ⟨.inl (φ ⟨r, q⟩), ?_⟩
        simp only [emb, Sum.elim_inl]
        rw [φ.symm_apply_apply]
      · obtain ⟨r, hr⟩ := ψ.surjective ⟨i, hi⟩
        obtain rfl : (ψ r).1 = i := congrArg Subtype.val hr
        exact ⟨.inr ⟨r, q⟩, rfl⟩
  let B : Basis (Σ i, Fin (len i)) ℂ (ι → ℂ) :=
    basisOfTopLeSpanOfCardEqFinrank (fun q => (a ^ (q.2 : ℕ)) (u q.1)) hS.span_eq.ge
      (by simpa [finrank_top] using hS.card_eq)
  let b : Basis (ν.cells ⊕ Σ i, Fin (k i)) ℂ (ι → ℂ) :=
    B.reindex (Equiv.ofBijective emb hemb).symm
  have hb : ∀ x, b x = (a ^ ((emb x).2 : ℕ)) (u (emb x).1) := fun x => by
    rw [Basis.reindex_apply]
    exact congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ hS.span_eq.ge _) _
  have hel : ∀ x, emb (.inl (φ x)) = ⟨σ x.1, x.2⟩ := fun x => by
    show (⟨σ (φ.symm (φ x)).1, (φ.symm (φ x)).2⟩ : Σ i, Fin (len i)) = _
    rw [φ.symm_apply_apply]
  refine ⟨ν, _, k, fun i => d (ψ i).1, b, fun c => ?_, fun q => ?_⟩
  · obtain ⟨⟨r, q⟩, rfl⟩ := φ.surjective c
    have hcell := hφ ⟨r, q⟩
    rw [hb, hel]
    refine ⟨?_, ?_, ?_⟩
    · rw [← Module.End.mul_apply, ← pow_succ', goodNext]
      by_cases hq : (q : ℕ) + 1 < len (σ r)
      · have hx : nextCell (φ ⟨r, q⟩).1 = (φ ⟨r, ⟨q + 1, hq⟩⟩ : ν.cells).1 := by
          rw [hcell, hφ, nextCell_hookCell]
        rw [dif_pos (hx ▸ (φ _).2), hb]
        have hsub : (⟨nextCell (φ ⟨r, q⟩).1, hx ▸ (φ _).2⟩ : ν.cells) = φ ⟨r, ⟨q + 1, hq⟩⟩ :=
          Subtype.ext hx
        rw [hsub, hel]
      · rw [show (q : ℕ) + 1 = len (σ r) by have := q.2; omega, hS.pow_eq_zero, dif_neg]
        intro hmem
        obtain ⟨⟨r', q'⟩, h⟩ := φ.surjective ⟨_, hmem⟩
        have h' := congrArg Subtype.val h
        simp only [hφ, nextCell_hookCell] at h'
        simp only [hookCell, Prod.ext_iff] at h'
        have hrr : r' = r := Fin.ext (by split_ifs at h' <;> omega)
        subst hrr
        have := q'.2
        split_ifs at h' <;> omega
    · rw [hcell, diagValue_hookCell, hS.covector, hM _ (hσM r)]
      simp [eq_comm]
    · rw [hcell, content_hookCell]
      convert hpow (σ r) q using 2
      have h0 := hS.mark_degree _ _ (hM _ (hσM r))
      rw [add_right_iterate] at h0
      rw [eq_neg_of_add_eq_zero_left h0, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
  · obtain ⟨i, q⟩ := q
    rw [hb]
    simp only [emb, Sum.elim_inr]
    refine ⟨?_, by simp [hS.covector, hunmarked _ (ψ i).2], hpow _ _⟩
    · rw [← Module.End.mul_apply, ← pow_succ']
      split_ifs with hq
      · rw [hb]
        rfl
      · rw [show (q : ℕ) + 1 = len (ψ i).1 by have := q.2; simp only [k] at hq; omega]
        exact hS.pow_eq_zero _

end SkeinStructure.PlaneCurve

end
