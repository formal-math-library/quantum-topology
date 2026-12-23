/-
The facts about a surface group in the modular group used to follow boundary chains.
-/
import Canon.Lemmas.Surface.CurveGraph.Modular
import Canon.Lemmas.Surface.CurveGraph.ChainCount

/-!
# Parabolic matrices and the Farey triangulation of a surface group

A matrix of trace `±2` fixes a cusp and, unless it is `±1`, translates the other cusps; every
cusp is fixed by such a matrix of the group. The orbits of the oriented edges of the Farey
triangulation are the cosets of the group.

* `Surface.IsModularSurfaceGroup.hasTranslations`, `isCusped`, `exists_smul_eq_of_abs_trace`.
* `Surface.IsModularSurfaceGroup.exists_triangulation`.
-/

open scoped MatrixGroups
open FareySet FareySet.Modular

namespace Surface

variable {Γ : Subgroup SL(2, ℤ)}

/-- Every cusp is the image of the cusp at infinity. -/
theorem exists_smul_infty_eq (c : Cusp) : ∃ σ : SL(2, ℤ), σ • infty = c := by
  obtain ⟨r, s, hrs⟩ := isCoprime_vec c
  let σ : SL(2, ℤ) := ⟨!![(vec c).1, -s; (vec c).2, r], by
    rw [Matrix.det_fin_two_of]
    linear_combination hrs⟩
  refine ⟨σ, ?_⟩
  rw [Development.smul_infty]
  exact ofVec_vec c

/-- A matrix of trace `±2` fixes a cusp. -/
theorem exists_smul_eq_of_abs_trace {γ : SL(2, ℤ)} (h : |γ 0 0 + γ 1 1| = 2) :
    ∃ c : Cusp, γ • c = c := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  by_cases h10 : γ 1 0 = 0
  · exact ⟨infty, by rw [Development.smul_infty, h10, ofVec_of_eq_zero rfl]⟩
  set v : ℤ × ℤ := (γ 0 0 - γ 1 1, 2 * γ 1 0)
  have hv : v ≠ 0 := fun e => h10 (by simpa [v] using congrArg Prod.snd e)
  refine ⟨ofVec v, ?_⟩
  rw [smul_ofVec γ hv, ofVec_eq_ofVec_iff (act_ne_zero γ hv) hv]
  have h2 : (γ 0 0 + γ 1 1) ^ 2 = 4 := by
    rw [← sq_abs, h]
    norm_num
  simp only [act, Modular.det, v]
  linear_combination γ 1 0 * h2 - 4 * γ 1 0 * hdet

/-- A matrix fixing the cusp at infinity translates the rational cusps. -/
theorem exists_translation {δ : SL(2, ℤ)} (h : δ • infty = infty) :
    ∃ t : ℤ, (∀ (m : ℤ) (r : ℚ), δ ^ m • ofRat r = ofRat (r + m * t)) ∧
      (t = 0 → ∀ x : Cusp, δ • x = x) := by
  have h10 : δ 1 0 = 0 := by
    rw [Development.smul_infty] at h
    by_contra h0
    rw [ofVec_of_ne_zero h0] at h
    exact ofRat_ne_infty _ h
  have hdet : δ 0 0 * δ 1 1 = 1 := by
    have := δ.det_coe
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at this
    exact this
  have hone : ∀ r : ℚ, δ • ofRat r = ofRat (r + (δ 0 1 * δ 1 1 : ℤ)) := fun r => by
    have hd : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    have h11 : δ 1 1 ≠ 0 := right_ne_zero_of_mul (hdet.trans_ne one_ne_zero)
    rw [Modular.smul_def, vec_ofRat]
    simp only [act, h10, zero_mul, zero_add]
    rw [ofVec_of_ne_zero (mul_ne_zero h11 hd)]
    congr 1
    have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 r.den_ne_zero
    have h11' : (δ 1 1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h11
    have hsq : (δ 1 1 : ℚ) * δ 1 1 = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm (δ 0 0) _ ▸ hdet) with e | e <;>
        rw [e] <;> norm_num
    have h00 : (δ 0 0 : ℚ) = δ 1 1 := by
      have := congrArg (Int.cast (R := ℚ)) hdet
      push_cast at this
      linear_combination (δ 1 1 : ℚ) * this - (δ 0 0 : ℚ) * hsq
    push_cast
    rw [h00, div_eq_iff (mul_ne_zero h11' hden)]
    linear_combination (-(δ 1 1 : ℚ)) * Rat.mul_den_eq_num r - (δ 0 1 * r.den : ℚ) * hsq
  refine ⟨δ 0 1 * δ 1 1, fun m => ?_, fun ht x => ?_⟩
  · induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro r
      rw [add_comm, zpow_one_add, mul_smul, ih, hone]
      congr 1
      push_cast
      ring
    | pred n ih =>
      intro r
      refine MulAction.injective δ ?_
      dsimp only
      rw [← mul_smul, ← zpow_one_add, add_sub_cancel, ih, hone]
      congr 1
      push_cast
      ring
  · refine cusp_cases (P := fun x => δ • x = x) h (fun r => ?_) x
    rw [hone, ht, Int.cast_zero, add_zero]

/-- Powers of a deck element act as powers of its matrix. -/
theorem zpow_smul_of_eq {g : deckGroup Γ} {γ : SL(2, ℤ)} (hγ : ∀ x : Cusp, g • x = γ • x)
    (m : ℤ) (x : Cusp) : g ^ m • x = γ ^ m • x := by
  induction m using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih => rw [add_comm, zpow_one_add, zpow_one_add, mul_smul, mul_smul, ih, hγ]
  | pred n ih =>
    refine MulAction.injective g ?_
    dsimp only
    rw [← mul_smul, ← zpow_one_add, add_sub_cancel, ih, hγ, ← mul_smul, ← zpow_one_add,
      add_sub_cancel]

variable (h : IsModularSurfaceGroup Γ)
include h

omit h in
/-- A parabolic element carries any cusp other than the fixed one round the whole circle. -/
theorem hasTranslations : HasTranslations (deckGroup Γ) Cusp := by
  intro g c x u hg hc hx hu
  obtain ⟨γ, -, hγ⟩ := exists_of_mem_deckGroup g
  obtain ⟨σ, rfl⟩ := exists_smul_infty_eq c
  rw [hγ] at hc
  set δ := σ⁻¹ * γ * σ with hδ
  have hδi : δ • infty = infty := by
    rw [hδ, mul_smul, mul_smul, hc, inv_smul_smul]
  obtain ⟨t, ht, ht0⟩ := exists_translation hδi
  have htne : t ≠ 0 := fun e => hg (Subtype.ext (Equiv.ext fun y => by
    have := ht0 e (σ⁻¹ • y)
    rw [hδ, mul_smul, mul_smul, smul_inv_smul] at this
    change g • y = y
    rw [hγ]
    exact MulAction.injective σ⁻¹ this))
  have hpow : ∀ (m : ℤ) (y : Cusp), g ^ m • y = σ • δ ^ m • σ⁻¹ • y := fun m y => by
    rw [zpow_smul_of_eq hγ, hδ]
    have : (σ⁻¹ * γ * σ) ^ m = σ⁻¹ * γ ^ m * σ := by
      simpa using conj_zpow (a := σ⁻¹) (b := γ) (i := m)
    rw [this, mul_smul, mul_smul, smul_inv_smul, smul_inv_smul]
  obtain ⟨rx, hrx⟩ : ∃ r, σ⁻¹ • x = ofRat r :=
    cusp_cases (P := fun y => y ≠ infty → ∃ r, y = ofRat r) (fun e => absurd rfl e)
      (fun r _ => ⟨r, rfl⟩) _ fun e => hx (inv_smul_eq_iff.1 e)
  obtain ⟨ru, hru⟩ : ∃ r, σ⁻¹ • u = ofRat r :=
    cusp_cases (P := fun y => y ≠ infty → ∃ r, y = ofRat r) (fun e => absurd rfl e)
      (fun r _ => ⟨r, rfl⟩) _ fun e => hu (inv_smul_eq_iff.1 e)
  refine ⟨⌊(ru - rx) / t⌋, ?_⟩
  set m := ⌊(ru - rx) / t⌋
  have hu' : u = σ • ofRat ru := by rw [← hru, smul_inv_smul]
  rw [hpow, hpow, hrx, ht, ht, hu']
  by_cases he : rx + m * t = ru
  · exact Or.inl (by rw [he])
  refine Or.inr (crosses_iff.2 ?_)
  simp only [Modular.sbtw_smul_iff]
  have h1 := Int.floor_le ((ru - rx) / t)
  have h2 := Int.lt_floor_add_one ((ru - rx) / t)
  rw [Modular.sbtw_iff, Modular.sbtw_iff, Modular.sbtw_iff, Modular.sbtw_iff]
  simp only [ofRat_lt_ofRat, not_infty_lt, ofRat_lt_infty, false_and, and_false, and_true,
    false_or, or_false]
  push_cast
  rcases lt_or_gt_of_ne htne with ht' | ht'
  · have htq : (t : ℚ) < 0 := Int.cast_lt_zero.2 ht'
    rw [le_div_iff_of_neg htq] at h1
    rw [div_lt_iff_of_neg htq] at h2
    have := lt_of_le_of_ne (show ru ≤ rx + m * t by linarith) (fun e => he e.symm)
    exact Or.inr ⟨by linarith, this⟩
  · have htq : (0 : ℚ) < t := Int.cast_pos.2 ht'
    rw [le_div_iff₀ htq] at h1
    rw [div_lt_iff₀ htq] at h2
    have := lt_of_le_of_ne (show rx + m * t ≤ ru by linarith) he
    exact Or.inl ⟨this, by linarith⟩

/-- Every cusp is fixed by an element other than the identity. -/
theorem IsModularSurfaceGroup.isCusped : IsCusped (deckGroup Γ) Cusp := by
  refine ⟨fun y => ?_, h.finite_cr_smul⟩
  obtain ⟨σ, rfl⟩ := exists_smul_infty_eq y
  let T : SL(2, ℤ) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩
  obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero h.finiteIndex.index_ne_zero
    (σ * T * σ⁻¹)
  have hT : T • infty = infty := by
    rw [Development.smul_infty, ofVec_of_eq_zero]
    rfl
  have hT1 : T • ofRat 0 = ofRat 1 := by
    rw [Development.smul_ofRat_zero, Development.ofRat_one_eq_ofVec]
    rfl
  obtain ⟨t, ht, -⟩ := exists_translation hT
  have ht1 : t = 1 := by
    have := ht 1 0
    rw [zpow_one, hT1] at this
    simpa [eq_comm] using ofRat_injective this
  have hfix : T ^ n • infty = infty := pow_smul_eq_of_smul_eq hT n
  refine ⟨deck ⟨_, hmem⟩, fun e => ?_, ?_⟩
  · have := congrArg (fun g : deckGroup Γ => g • (σ • ofRat 0)) e
    simp only [one_smul, deck_smul] at this
    rw [conj_pow, mul_smul, mul_smul, inv_smul_smul] at this
    have := MulAction.injective σ this
    rw [← zpow_natCast, ht, ht1] at this
    have := ofRat_injective this
    push_cast at this
    linarith [(Nat.cast_pos (α := ℚ)).2 hn]
  · rw [deck_smul]
    simp only
    rw [conj_pow, mul_smul, mul_smul, inv_smul_smul, hfix]

/-- An element without fixed cusp comes from a hyperbolic matrix. -/
theorem IsModularSurfaceGroup.exists_two_lt_abs_trace (g : deckGroup Γ)
    (hg : ∀ c : Cusp, g • c ≠ c) :
    ∃ γ ∈ Γ, 2 < |γ 0 0 + γ 1 1| ∧ ∀ x : Cusp, g • x = γ • x := by
  obtain ⟨γ, hmem, hγ⟩ := exists_of_mem_deckGroup g
  refine ⟨γ, hmem, lt_of_le_of_ne (h.two_le_abs_trace γ hmem) fun e => ?_, hγ⟩
  obtain ⟨c, hc⟩ := exists_smul_eq_of_abs_trace e.symm
  exact hg c (by rw [hγ, hc])

/-- The Farey triangulation, for the deck group: its oriented edges are the cosets of the
group. -/
theorem IsModularSurfaceGroup.exists_triangulation [IsFareyAction (deckGroup Γ) Cusp] :
    ∃ (_ : Finite (Edge Γ)) (T : ModelTriangulation (deckGroup Γ) Cusp (Edge Γ)),
      Nat.card T.OrientedEdges = Γ.index := by
  have := h.finiteIndex
  have hsymm : ∀ x y, orbitLabel Γ x y = orbitLabel Γ y x := fun x y => by
    by_cases hd : |Modular.det (vec x) (vec y)| = 1
    · have hd' : |Modular.det (vec y) (vec x)| = 1 := by rw [det_swap, abs_neg]; exact hd
      rw [orbitLabel_of_abs_det Γ hd]
      exact ((orbitLabel_eq_some_iff Γ hd).2
        ⟨1, by rw [one_smul, one_smul]; exact Sym2.eq_swap⟩).symm
    · have hd' : ¬ |Modular.det (vec y) (vec x)| = 1 := by rw [det_swap, abs_neg]; exact hd
      simp only [orbitLabel, dif_neg hd, dif_neg hd']
  let T : ModelTriangulation (deckGroup Γ) Cusp (Edge Γ) :=
    IdealTriangulation.ofPairs (orbitLabel Γ) hsymm
      (fun g x y => by
        obtain ⟨γ, hmem, hγ⟩ := exists_of_mem_deckGroup g
        rw [hγ, hγ]
        by_cases hd : |Modular.det (vec x) (vec y)| = 1
        · rw [orbitLabel_of_abs_det Γ hd, orbitLabel_eq_some_iff]
          exact ⟨⟨γ⁻¹, Γ.inv_mem hmem⟩, by simp [Subgroup.smul_def]⟩
        · have hd' : ¬ |Modular.det (vec (γ • x)) (vec (γ • y))| = 1 := by
            rwa [abs_det_vec_smul]
          simp only [orbitLabel, dif_neg hd, dif_neg hd'])
      (fun a b c d i h1 h2 => by
        have hcd := (orbitLabel_isSome Γ c d).mp (by rw [h2]; rfl)
        rw [orbitLabel_of_abs_det Γ hcd] at h2
        rw [← Option.some.inj h2] at h1
        obtain ⟨γ, hγ⟩ := (orbitLabel_eq_some_iff Γ hcd).mp h1
        exact ⟨deck γ, hγ⟩)
      (fun i => by
        induction i using Quotient.ind with
        | _ p => exact ⟨p.1.1, p.1.2, orbitLabel_of_abs_det Γ p.2⟩)
      (fun a => by simp [orbitLabel, det_self])
      (fun a b c d h1 h2 => not_linked_of_abs_det_eq_one ((orbitLabel_isSome Γ a b).1 h1)
        ((orbitLabel_isSome Γ c d).1 h2))
      (fun a b => by simpa only [orbitLabel_isSome] using finite_linked_abs_det_eq_one a b)
      (fun a b hab hn => by
        obtain ⟨c, d, h1, h2, h3⟩ := exists_linked_abs_det_eq_one hab fun e => by
          rw [← orbitLabel_isSome Γ, hn] at e
          simp at e
        exact ⟨c, d, (orbitLabel_isSome Γ c d).2 h1, h2, h3⟩)
      exists_three_cusps
  refine ⟨inferInstance, T, ?_⟩
  have hT : ∀ x y, T.IsEdge s(x, y) ↔ |Modular.det (vec x) (vec y)| = 1 :=
    fun x y => orbitLabel_isSome Γ x y
  have hbase : ∀ σ : SL(2, ℤ), T.IsEdge s(σ • infty, σ • ofRat 0) := fun σ => by
    rw [hT, abs_det_vec_smul, vec_infty, vec_ofRat]
    simp [Modular.det]
  let F : SL(2, ℤ) ⧸ Γ → T.OrientedEdges := Quotient.lift
    (fun σ => Quotient.mk _ ⟨(σ⁻¹ • infty, σ⁻¹ • ofRat 0), hbase σ⁻¹⟩) (by
      intro σ τ hστ
      have hm : σ⁻¹ * τ ∈ Γ := QuotientGroup.leftRel_apply.mp hστ
      refine Quotient.sound (s := MulAction.orbitRel (deckGroup Γ) T.edgeEnds)
        (MulAction.mem_orbit_iff.2 ⟨deck ⟨_, hm⟩, Subtype.ext ?_⟩)
      simp [deck_smul, smul_smul])
  have hinj : Function.Injective F := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ σ =>
      induction b using Quotient.inductionOn with
      | _ τ =>
        intro hF
        obtain ⟨g, hg⟩ := Quotient.exact hF
        obtain ⟨γ, hmem, hγ⟩ := exists_of_mem_deckGroup g
        have hg' : g • (τ⁻¹ • infty, τ⁻¹ • ofRat 0) = (σ⁻¹ • infty, σ⁻¹ • ofRat 0) :=
          congrArg Subtype.val hg
        rw [Prod.smul_mk, Prod.mk.injEq, hγ, hγ, smul_smul, smul_smul, eq_inv_smul_iff,
          eq_inv_smul_iff, smul_smul, smul_smul] at hg'
        refine Quotient.sound (s := QuotientGroup.leftRel Γ) (QuotientGroup.leftRel_apply.2 ?_)
        rcases Development.eqSign_one_of_smul_eq hg'.1 hg'.2 with e | e
        · have : σ⁻¹ * τ = γ := by rw [← mul_assoc, mul_inv_eq_one] at e; rw [← e]; simp
          rwa [this]
        · have : σ⁻¹ * τ = -γ := by
            have e' : σ * γ = -τ := by
              have := congrArg (· * τ) e
              simpa [mul_assoc] using this
            rw [inv_mul_eq_iff_eq_mul, mul_neg, e', neg_neg]
          rw [this, show -γ = -1 * γ by simp]
          exact Γ.mul_mem h.neg_one_mem hmem
  have hsurj : Function.Surjective F := fun q => by
    induction q using Quotient.inductionOn with
    | _ e =>
      obtain ⟨⟨x, y⟩, he⟩ := e
      obtain ⟨σ, h1, h2⟩ := exists_smul_infty_zero ((hT x y).1 he)
      refine ⟨((σ⁻¹ : SL(2, ℤ)) : SL(2, ℤ) ⧸ Γ), congrArg (Quotient.mk _) (Subtype.ext ?_)⟩
      simp [h1, h2]
  exact (Nat.card_eq_of_bijective F ⟨hinj, hsurj⟩).symm

end Surface
