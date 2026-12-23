/-
Bars of cells: ties, the empty bar and the pattern of a diagram.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.CellPair
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.CutPoly
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.Giambelli
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.HookUnique
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.Invariance

/-!
# Bars of cells

The ends of the bars and what remains when ends are taken away.  A bar whose difference with
another one is stable and killed by the covector makes `omega` zero: so does a tie of two lengths
and a bar with no cell of content zero; an empty bar may be dropped.  The pattern of a diagram is
the pair of the bars of its hooks.

## Main results

* `SkeinStructure.PlaneCurve.barsOmega_fin_zero`, `constantCoeff_barsOmega`,
  `barsOmega_eq_zero_of_tie_upper`, `barsOmega_eq_zero_of_tie_lower`,
  `barsOmega_eq_zero_of_free`, `barsOmega_drop`.
* `SkeinStructure.PlaneCurve.omega_eq_barsOmega`.
-/

open Set Module
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

section Ends

variable {d : ℕ} (A b : Fin d → ℕ)

/-- One cell less at some upper ends. -/
theorem barCells_lowerOn_upper (hA : ∀ i, 0 < A i) (T : Finset (Fin d)) :
    barCells (lowerOn A T) b = barCells A b \ T.image fun k => (k, (A k : ℤ) - 1) := by
  ext ⟨k, c⟩
  have := hA k
  by_cases hk : k ∈ T <;> simp [mem_barCells, lowerOn, hk]
  all_goals omega

/-- One cell less at some lower ends. -/
theorem barCells_lowerOn_lower (S : Finset (Fin d)) (hS : ∀ i ∈ S, 0 < b i) :
    barCells A (lowerOn b S) = barCells A b \ S.image fun k => (k, -(b k : ℤ)) := by
  ext ⟨k, c⟩
  by_cases hk : k ∈ S
  · have := hS k hk
    simp [mem_barCells, lowerOn, hk]
    omega
  · simp [mem_barCells, lowerOn, hk]

/-- The upper ends of the bars. -/
theorem topCells_barCells (hA : ∀ i, 0 < A i) :
    topCells (barCells A b) = Finset.univ.image fun k => (k, (A k : ℤ) - 1) := by
  ext ⟨k, c⟩
  have := hA k
  simp [topCells, mem_barCells]
  omega

/-- The lower ends of the bars. -/
theorem mem_bottomCells_barCells (hA : ∀ i, 0 < A i) (q : Fin d × ℤ) :
    q ∈ bottomCells (barCells A b) ↔ q.2 = -(b q.1 : ℤ) := by
  obtain ⟨k, c⟩ := q
  have := hA k
  simp [bottomCells, mem_barCells]
  omega

/-- The lower ends killed by the covector. -/
theorem freeBottoms_barCells (hA : ∀ i, 0 < A i) :
    freeBottoms (barCells A b) =
      (Finset.univ.filter fun k => 0 < b k).image fun k => (k, -(b k : ℤ)) := by
  ext ⟨k, c⟩
  simp [freeBottoms, mem_bottomCells_barCells A b hA]
  omega

/-- The upper ends have different contents. -/
theorem injOn_snd_topCells (hA : StrictAnti A) (hpos : ∀ i, 0 < A i) :
    Set.InjOn Prod.snd (topCells (barCells A b) : Set (Fin d × ℤ)) := by
  intro p hp q hq h
  simp only [topCells_barCells A b hpos, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Set.mem_range] at hp hq
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hq
  simp only at h
  rw [hA.injective (show A i = A j by omega)]

/-- The lower ends have different contents. -/
theorem injOn_snd_bottomCells (hb : StrictAnti b) (hpos : ∀ i, 0 < A i) :
    Set.InjOn Prod.snd (bottomCells (barCells A b) : Set (Fin d × ℤ)) := by
  intro p hp q hq h
  rw [SetLike.mem_coe, mem_bottomCells_barCells A b hpos] at hp hq
  exact Prod.ext (hb.injective (by omega)) h

end Ends

section Values

variable {β γ : Type} [DecidableEq β] [DecidableEq γ]

/-- **A separable bar.** If the difference of the bar `p` with the bar `q` is stable and killed by
the covector, `omega` vanishes. -/
theorem omega_shiftOp_eq_zero (K : Finset (β × ℤ)) (p q : β) {c₀ : ℤ} (hp : (p, c₀) ∈ K)
    (hs : q ≠ p → ∀ c, (q, c) ∈ K → (p, c + 1) ∈ K → ((p, c) ∈ K ↔ (q, c + 1) ∈ K))
    (h0 : (p, 0) ∈ K → q ≠ p ∧ (q, 0) ∈ K) :
    omega (shiftOp K) (markDual K) = 0 := by
  classical
  set K₁ := K.filter fun r => r.1 ≠ p with hK₁
  set K₂ := K.filter fun r => r.1 = p with hK₂
  have hsub₁ : ∀ {r}, r ∈ K₁ → r ∈ K := fun h => (Finset.mem_filter.1 h).1
  have hsub₂ : ∀ {r}, r ∈ K₂ → r ∈ K := fun h => (Finset.mem_filter.1 h).1
  let g : (K → ℂ) →ₗ[ℂ] (K₁ → ℂ) × (K₂ → ℂ) :=
    (LinearMap.pi fun r : K₁ => LinearMap.proj (⟨r.1, hsub₁ r.2⟩ : K) +
      if h : r.1.1 = q ∧ (p, r.1.2) ∈ K then LinearMap.proj (⟨_, h.2⟩ : K) else 0).prod
    (LinearMap.pi fun r : K₂ => LinearMap.proj (⟨r.1, hsub₂ r.2⟩ : K))
  have hg₁ : ∀ v (r : K₁), (g v).1 r = v ⟨r.1, hsub₁ r.2⟩ +
      if h : r.1.1 = q ∧ (p, r.1.2) ∈ K then v ⟨_, h.2⟩ else 0 := fun v r => by
    show (LinearMap.proj (⟨r.1, hsub₁ r.2⟩ : K) + _ : (K → ℂ) →ₗ[ℂ] ℂ) v = _
    split_ifs <;> simp
  have hg₂ : ∀ v (r : K₂), (g v).2 r = v ⟨r.1, hsub₂ r.2⟩ := fun v r => rfl
  have hinj : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun v hv => funext fun ⟨⟨i, c⟩, hr⟩ => ?_
    have h₂ : ∀ c (h : (p, c) ∈ K), v ⟨_, h⟩ = 0 := fun c h => by
      have := congrFun (congrArg Prod.snd hv) ⟨(p, c), Finset.mem_filter.2 ⟨h, rfl⟩⟩
      rwa [hg₂] at this
    by_cases hi : i = p
    · subst hi
      exact h₂ c hr
    · have := congrFun (congrArg Prod.fst hv) ⟨(i, c), Finset.mem_filter.2 ⟨hr, hi⟩⟩
      rw [hg₁] at this
      split_ifs at this with h
      · simpa [h₂ c h.2] using this
      · simpa using this
  have hdim : finrank ℂ (K → ℂ) = finrank ℂ ((K₁ → ℂ) × (K₂ → ℂ)) := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    rw [hK₁, hK₂, add_comm]
    exact (Finset.card_filter_add_card_filter_not fun r : β × ℤ => r.1 = p).symm
  let e : (K → ℂ) ≃ₗ[ℂ] (K₁ → ℂ) × (K₂ → ℂ) := LinearEquiv.ofBijective g
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩
  have : Nonempty K₂ := ⟨⟨(p, c₀), Finset.mem_filter.2 ⟨hp, rfl⟩⟩⟩
  refine omega_eq_zero_of_prod e (η₁ := markDual K₁) (isNilpotent_shiftOp K)
    (isNilpotent_shiftOp K₂) (a₁ := shiftOp K₁) (fun v => ?_) fun v => ?_
  · show g (shiftOp K v) = (shiftOp K₁ (g v).1, shiftOp K₂ (g v).2)
    refine Prod.ext (funext fun ⟨⟨i, c⟩, hr⟩ => ?_) (funext fun ⟨⟨i, c⟩, hr⟩ => ?_)
    · obtain ⟨hrK, hi⟩ := Finset.mem_filter.1 hr
      have hmem : (i, c + 1) ∈ K₁ ↔ (i, c + 1) ∈ K :=
        ⟨hsub₁, fun h => Finset.mem_filter.2 ⟨h, hi⟩⟩
      simp only [hg₁, shiftOp_apply, hmem]
      by_cases hiq : i = q
      · subst hiq
        by_cases h2 : (p, c + 1) ∈ K
        · have hiff := hs hi c hrK h2
          by_cases h1 : (p, c) ∈ K
          · simp [h1, h2, hiff.1 h1]
          · simp [h1, mt hiff.2 h1]
        · by_cases h1 : (p, c) ∈ K <;> by_cases h3 : (i, c + 1) ∈ K <;>
            simp only [h1, h2, h3, and_false, and_true, dite_true, dite_false, add_zero]
      · simp [hiq]
    · obtain ⟨hrK, hi⟩ := Finset.mem_filter.1 hr
      have hmem : (i, c + 1) ∈ K₂ ↔ (i, c + 1) ∈ K :=
        ⟨hsub₂, fun h => Finset.mem_filter.2 ⟨h, hi⟩⟩
      simp only [hg₂, shiftOp_apply, hmem]
  · show markDual K v = markDual K₁ (g v).1
    set V : β × ℤ → ℂ := fun r => if h : r ∈ K then v ⟨r, h⟩ else 0 with hV
    have hl : markDual K v = ∑ r ∈ K, if r.2 = 0 then V r else 0 := by
      rw [markDual_apply, ← Finset.sum_coe_sort K fun r => if r.2 = 0 then V r else 0]
      exact Finset.sum_congr rfl fun r _ => by simp [hV, r.2]
    have hr : markDual K₁ (g v).1 = ∑ r ∈ K₁,
        ((if r.2 = 0 then V r else 0) + if r = (q, 0) then V (p, 0) else 0) := by
      rw [markDual_apply, ← Finset.sum_coe_sort K₁]
      refine Finset.sum_congr rfl fun r _ => ?_
      obtain ⟨⟨i, c⟩, hr⟩ := r
      rw [hg₁]
      by_cases hc : c = 0
      · subst hc
        rcases eq_or_ne i q with rfl | hiq <;> by_cases hp0 : (p, (0 : ℤ)) ∈ K <;>
          simp_all [hsub₁ hr]
      · simp [hc]
    rw [hl, hr, Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.sum_filter_add_sum_filter_not K
      (fun r => r.1 = p) fun r => if r.2 = 0 then V r else 0, add_comm, hK₁]
    refine congrArg (_ + ·) ?_
    by_cases hp0 : (p, (0 : ℤ)) ∈ K
    · obtain ⟨hqp, hq0⟩ := h0 hp0
      rw [if_pos (Finset.mem_filter.2 ⟨hq0, hqp⟩)]
      refine (Finset.sum_eq_single_of_mem (p, 0) ?_ ?_).trans (if_pos rfl)
      · exact Finset.mem_filter.2 ⟨hp0, rfl⟩
      · rintro ⟨i, c⟩ hic hne
        obtain rfl : i = p := (Finset.mem_filter.1 hic).2
        exact if_neg fun h : c = 0 => hne (by rw [h])
    · rw [show V (p, 0) = 0 from dif_neg hp0, ite_self, Finset.sum_eq_zero]
      rintro ⟨i, c⟩ hic
      obtain rfl : i = p := (Finset.mem_filter.1 hic).2
      exact if_neg fun h : c = 0 => hp0 (h ▸ (Finset.mem_filter.1 hic).1)

/-- Renaming the bars keeps `omega`. -/
theorem omega_shiftOp_image (f : β → γ) (hf : Function.Injective f) (K : Finset (β × ℤ))
    (K' : Finset (γ × ℤ)) (hK : K' = K.image (Prod.map f id)) :
    omega (shiftOp K') (markDual K') = omega (shiftOp K) (markDual K) := by
  subst hK
  have hmem : ∀ i c, (f i, c) ∈ K.image (Prod.map f id) ↔ (i, c) ∈ K := fun i c => by
    refine ⟨fun h => ?_, fun h => Finset.mem_image.2 ⟨_, h, rfl⟩⟩
    obtain ⟨⟨j, d⟩, hj, h⟩ := Finset.mem_image.1 h
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at h
    rwa [← hf h.1, ← h.2]
  let u : K ≃ K.image (Prod.map f id) := Equiv.ofBijective
    (fun q => ⟨(f q.1.1, q.1.2), (hmem _ _).2 q.2⟩)
    ⟨fun q r h => by
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext (hf h.1) h.2),
    fun ⟨x, hx⟩ => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨⟨q, hq⟩, rfl⟩⟩
  let e := LinearEquiv.funCongrLeft ℂ ℂ u
  rw [← omega_conj e (shiftOp _) (markDual _)]
  have he : ∀ v q, e v q = v (u q) := fun v q => rfl
  congr 1
  · refine LinearMap.ext fun w => funext fun q => ?_
    obtain ⟨v, rfl⟩ := e.surjective w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, he,
      shiftOp_apply]
    show (if h : (f q.1.1, q.1.2 + 1) ∈ K.image (Prod.map f id) then v ⟨_, h⟩ else 0) = _
    by_cases h : (q.1.1, q.1.2 + 1) ∈ K
    · rw [dif_pos h, dif_pos ((hmem _ _).2 h)]
      rfl
    · rw [dif_neg h, dif_neg (mt (hmem _ _).1 h)]
  · refine LinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := e.surjective w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      markDual_apply]
    exact (Fintype.sum_equiv u _ _ fun q => rfl).symm

end Values

section Hypotheses

/-- The constant term of `omega` vanishes in positive dimension. -/
theorem constantCoeff_omega {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {a : End ℂ (ι → ℂ)} (ha : IsNilpotent a) (η : Dual ℂ (ι → ℂ)) :
    MvPolynomial.constantCoeff (omega a η) = 0 := by
  have hhom : ∀ x, MvPolynomial.constantCoeff (elementaryHom x) =
      MvPolynomial.constantCoeff x := fun x => by
    refine RingHom.congr_fun (f := MvPolynomial.constantCoeff.comp elementaryHom)
      (MvPolynomial.ringHom_ext (fun r => by simp [elementaryHom]) fun i => ?_) x
    rw [RingHom.comp_apply, elementaryHom, MvPolynomial.eval₂Hom_X', MvPolynomial.constantCoeff_X,
      elementary, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_mul, map_mul, show ((j : ℕ) : ℤ) + 1 = (((j : ℕ) + 1 : ℕ) : ℤ) by push_cast; rfl,
      complete_natCast_succ, MvPolynomial.constantCoeff_X, mul_zero, zero_mul]
  rw [omega_eq_sum_typeCuts, map_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  rcases Set.eq_empty_or_nonempty
    (typeCutSet a η q.2.1 q.2.2 ∩ {U | finrank ℂ U = q.1}) with h | h
  · rw [h, subspaceChi, image_empty, Constructible.chi_empty, zero_smul, map_zero]
  · obtain ⟨U, ⟨-, hs, hx, hy⟩, -⟩ := h
    rw [map_zsmul, map_mul, map_mul, hhom, ← hx, ← hy]
    rcases Nat.eq_zero_or_pos (finrank ℂ U) with hU | hU
    · rw [constantCoeff_blockProd (Module.End.IsNilpotent.mapQ hs ha) ?_, mul_zero, smul_zero]
      have := U.finrank_quotient_add_finrank
      have : finrank ℂ (ι → ℂ) = Fintype.card ι := Module.finrank_fintype_fun_eq_card ℂ
      have : 0 < Fintype.card ι := Fintype.card_pos
      omega
    · rw [constantCoeff_blockProd (Module.End.isNilpotent.restrict hs ha) hU, mul_zero, zero_mul,
        smul_zero]

/-- No bar: the value one. -/
theorem barsOmega_fin_zero (A b : Fin 0 → ℕ) : barsOmega A b = 1 := by
  have : IsEmpty (barCells A b) := ⟨fun q => q.1.1.elim0⟩
  have h : markDual (barCells A b) = 0 := LinearMap.ext fun v => by
    simp [Subsingleton.elim v 0]
  rw [barsOmega, ← constantCoeff_cutPoly (isNilpotent_shiftOp _), h,
    cutPoly_zero (isNilpotent_shiftOp _), blockProd_of_subsingleton, map_one, map_one]

variable {d : ℕ} (A b : Fin (d + 1) → ℕ)

/-- The constant term of a family with a bar. -/
theorem constantCoeff_barsOmega (hA : ∀ i, 0 < A i) :
    MvPolynomial.constantCoeff (barsOmega A b) = 0 := by
  have := hA 0
  have : Nonempty (barCells A b) := ⟨⟨(0, 0), mem_barCells.2 (by simp; omega)⟩⟩
  exact constantCoeff_omega (isNilpotent_shiftOp _) _

/-- A tie of two upper lengths. -/
theorem barsOmega_eq_zero_of_tie_upper (i : Fin d) (hb : StrictAnti b)
    (he : A i.castSucc = A i.succ) (hp : 0 < A i.succ) : barsOmega A b = 0 := by
  have := hb (Fin.castSucc_lt_succ (i := i))
  refine omega_shiftOp_eq_zero _ i.castSucc i.succ (c₀ := 0) ?_ (fun _ c => ?_) fun _ =>
    ⟨(Fin.castSucc_lt_succ (i := i)).ne', ?_⟩ <;> simp only [mem_barCells] <;> omega

/-- A tie of two lower lengths. -/
theorem barsOmega_eq_zero_of_tie_lower (i : Fin d) (hA : StrictAnti A) (hpos : ∀ k, 0 < A k)
    (he : b i.castSucc = b i.succ) : barsOmega A b = 0 := by
  have := hA (Fin.castSucc_lt_succ (i := i))
  have := hpos i.succ
  refine omega_shiftOp_eq_zero _ i.succ i.castSucc (c₀ := 0) ?_ (fun _ c => ?_) fun _ =>
    ⟨(Fin.castSucc_lt_succ (i := i)).ne, ?_⟩ <;> simp only [mem_barCells] <;> omega

/-- A bar with cells of negative content only. -/
theorem barsOmega_eq_zero_of_free (hA : A (Fin.last d) = 0) (hb : 0 < b (Fin.last d)) :
    barsOmega A b = 0 := by
  refine omega_shiftOp_eq_zero _ (Fin.last d) (Fin.last d) (c₀ := -1) ?_
    (fun h => absurd rfl h) fun h => absurd (mem_barCells.1 h).2 (by simp [hA])
  rw [mem_barCells]
  simp only [hA, Nat.cast_zero]
  omega

/-- An empty bar drops out. -/
theorem barsOmega_drop (hA : A (Fin.last d) = 0) (hb : b (Fin.last d) = 0) :
    barsOmega A b = barsOmega (A ∘ Fin.castSucc) (b ∘ Fin.castSucc) := by
  refine omega_shiftOp_image Fin.castSucc (Fin.castSucc_injective _) _ _ ?_
  ext ⟨k, c⟩
  induction k using Fin.lastCases with
  | last => simp [mem_barCells, hA, hb, Fin.castSucc_ne_last]
  | cast k => simp [mem_barCells, Fin.castSucc_inj]

end Hypotheses

/-- The cell of a hook with a given content. -/
def hookCellAt {d : ℕ} (q : Fin d × ℤ) : ℕ × ℕ :=
  ((q.1 : ℕ) + (-q.2).toNat, (q.1 : ℕ) + q.2.toNat)

/-- **The pattern of a diagram is the pair of its hooks.** -/
theorem omega_eq_barsOmega {μ : YoungDiagram} {d : ℕ} (hd : ∀ i, (i, i) ∈ μ ↔ i < d) {V : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {a : End ℂ V} {η : Dual ℂ V}
    {b : Basis μ.cells ℂ V} (hb : IsGoodBasis μ a η b) :
    omega a η = barsOmega (fun i : Fin d => μ.rowLen i - (i : ℕ))
      (fun i => μ.colLen i - (i : ℕ) - 1) := by
  classical
  set A := fun i : Fin d => μ.rowLen i - (i : ℕ)
  set B := fun i : Fin d => μ.colLen i - (i : ℕ) - 1
  set K := barCells A B
  have hK : ∀ q : Fin d × ℤ, hookCellAt q ∈ μ.cells ↔ q ∈ K := by
    rintro ⟨k, c⟩
    rw [mem_barCells, YoungDiagram.mem_cells]
    have := lt_rowLen_of_lt hd k.2
    have := lt_colLen_of_lt hd k.2
    rcases le_or_gt 0 c with hc | hc
    · rw [show hookCellAt (k, c) = ((k : ℕ), (k : ℕ) + c.toNat) by
        simp [hookCellAt, show (-c).toNat = 0 by omega], YoungDiagram.mem_iff_lt_rowLen]
      simp only [A, B]
      omega
    · rw [show hookCellAt (k, c) = ((k : ℕ) + (-c).toNat, (k : ℕ)) by
        simp [hookCellAt, show c.toNat = 0 by omega], YoungDiagram.mem_iff_lt_colLen]
      simp only [A, B]
      omega
  have hsurj : ∀ p : μ.cells, ∃ q : K, hookCellAt q.1 = p.1 := by
    rintro ⟨⟨i, j⟩, hp⟩
    have hk : min i j < d := (hd _).1 (μ.up_left_mem (min_le_left _ _) (min_le_right _ _) hp)
    have he : hookCellAt (⟨min i j, hk⟩, (j : ℤ) - i) = (i, j) := by
      simp only [hookCellAt, Prod.mk.injEq]
      omega
    exact ⟨⟨(⟨min i j, hk⟩, (j : ℤ) - i), (hK _).1 (he ▸ hp)⟩, he⟩
  let u : K ≃ μ.cells := Equiv.ofBijective (fun q => ⟨hookCellAt q.1, (hK _).2 q.2⟩)
    ⟨fun ⟨⟨k, c⟩, hq⟩ ⟨⟨k', c'⟩, hq'⟩ h => by
      simp only [hookCellAt, Subtype.mk.injEq, Prod.mk.injEq] at h
      simp only [Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff]
      omega,
    fun p => (hsurj p).imp fun q h => Subtype.ext h⟩
  let e := b.equivFun.trans (LinearEquiv.funCongrLeft ℂ ℂ u)
  have he : ∀ q, e (b (u q)) = Pi.single q 1 := fun q => by
    funext r
    show b.equivFun (b (u q)) (u r) = _
    rw [Basis.equivFun_self, Pi.single_apply]
    exact if_congr ⟨fun h => (u.injective h).symm, fun h => h ▸ rfl⟩ rfl rfl
  rw [barsOmega, ← omega_conj e a η]
  congr 1
  · refine (Pi.basisFun ℂ K).ext fun q => ?_
    rw [Pi.basisFun_apply, ← he q]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hb.1]
    rw [he, shiftOp_single]
    have hnext : nextCell (u q).1 = hookCellAt (q.1.1, q.1.2 - 1) := by
      obtain ⟨⟨k, c⟩, hq⟩ := q
      show nextCell (hookCellAt (k, c)) = _
      by_cases hc : 0 < c
      · rw [nextCell, if_pos (by simp only [hookCellAt]; omega)]
        apply Prod.ext <;> simp only [hookCellAt] <;> omega
      · rw [nextCell, if_neg (by simp only [hookCellAt]; omega)]
        apply Prod.ext <;> simp only [hookCellAt] <;> omega
    rw [goodNext]
    by_cases h : (q.1.1, q.1.2 - 1) ∈ K
    · have h' : nextCell (u q).1 ∈ μ.cells := hnext ▸ (hK _).2 h
      rw [dif_pos h, dif_pos h', show (⟨_, h'⟩ : μ.cells) = u ⟨_, h⟩ from Subtype.ext hnext, he]
    · rw [dif_neg h, dif_neg (hnext ▸ mt (hK _).1 h), map_zero]
  · refine (Pi.basisFun ℂ K).ext fun q => ?_
    rw [Pi.basisFun_apply, ← he q]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hb.2]
    rw [he, markDual_single]
    obtain ⟨⟨k, c⟩, hq⟩ := q
    show diagValue (hookCellAt (k, c)) = _
    simp only [diagValue, hookCellAt]
    exact if_congr (by omega) rfl rfl

end SkeinStructure.PlaneCurve

end
