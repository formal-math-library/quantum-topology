import Canon.Lemmas.Links3.Proofs.Tangle.BigonChange
import Canon.Lemmas.Links3.Proofs.Tangle.DiscStrands
import Canon.Lemmas.Links3.Proofs.Tangle.TriangleChange

/-!
# Reidemeister moves over rectangles and over round discs

The tangency move replaces two strands without crossings by two strands of which one passes over the
other twice, and the triple point move exchanges the two sides of a triangle of three strands. The
official moves do so over a rectangle of the plane, the moves of some proofs over a round disc.

## Main definitions

* `Published3.Links.DiscMoves.IsBigon α α'`, `Published3.Links.DiscMoves.IsTriangle α α'`: what the
  moves do to the strands.

## Main results

* `Published3.Links.DiscMoves.isTangencyMove_iff`: the tangency move.
* `Published3.Links.DiscMoves.isTriplePointMove_iff`: the triple point move.
-/

open Set TangleB

namespace Published3.Links.DiscMoves

open Disc Region Slab
open StrandWindows (Layered)

variable {a c k : ℕ} {V U : Set (ℝ × ℝ)}

/-- The strands `α` have no crossings, and of the strands `α'` the first one passes over the second
one at exactly two crossings. -/
def IsBigon (α α' : Fin 2 → ℝ → ℝ × ℝ × ℝ) : Prop :=
  (∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, proj (α i s) = proj (α j t) → i = j ∧ s = t) ∧
    Layered α' ∧ (crossing α' 0 1).ncard = 2

/-- The crossings over the region are those of the two strands. -/
theorem crossings_inter_eq {S : TangleB a c} {α : Fin 2 → ℝ → ℝ × ℝ × ℝ} (h : IsStrands V U S α)
    (hl : Layered α) : S.crossings ∩ V = (fun p => proj (α 0 p.1)) '' crossing α 0 1 := by
  ext x
  constructor
  · rintro ⟨⟨p, hp, q, hq, hne, rfl, e⟩, hx⟩
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 (h.carrier_inter.subset ⟨hp, hx⟩)
    obtain ⟨j, t, ht, rfl⟩ :=
      mem_iUnion.1 (h.carrier_inter.subset ⟨hq, (congrArg (· ∈ V) e).mpr hx⟩)
    fin_cases i <;> fin_cases j
    exacts [absurd (congrArg _ (hl.1 0 hs ht e.symm)) hne, ⟨(s, t), ⟨hs, ht, e.symm⟩, rfl⟩,
      ⟨(t, s), ⟨ht, hs, e⟩, e⟩, absurd (congrArg _ (hl.1 1 hs ht e.symm)) hne]
  · rintro ⟨⟨s, t⟩, ⟨hs, ht, e⟩, rfl⟩
    exact ⟨⟨_, (h.mem 0 hs).1, _, (h.mem 1 ht).1, fun h01 => Set.disjoint_left.1
      (h.disjoint 0 1 (by decide)) ⟨s, hs, rfl⟩ ⟨t, ht, h01.symm⟩, rfl, e.symm⟩, (h.mem 0 hs).2⟩

theorem ncard_crossings_inter {S : TangleB a c} {α : Fin 2 → ℝ → ℝ × ℝ × ℝ}
    (h : IsStrands V U S α) (hl : Layered α) :
    (S.crossings ∩ V).ncard = (crossing α 0 1).ncard := by
  rw [crossings_inter_eq h hl]
  refine InjOn.ncard_image fun p hp q hq e => Prod.ext (hl.1 0 hp.1 hq.1 e) ?_
  exact hl.1 1 hp.2.1 hq.2.1 (hp.2.2.symm.trans (Eq.trans e hq.2.2))

/-- The official move adds a bigon over a rectangle. -/
theorem addsBigon_iff {S S' : TangleB a c} : AddsBigon S S' ↔ ∃ x y α α',
    Replaces (rect x y) (openRect x y) S S' α α' ∧ IsBigon α α' := by
  have hun {γ δ : ℝ → ℝ × ℝ × ℝ} : γ '' Icc 0 1 ∪ δ '' Icc 0 1 = ⋃ j, ![γ, δ] j '' Icc 0 1 := by
    ext p
    simp [Fin.exists_fin_two]
  have hstr {x y : ℝ × ℝ} {S : TangleB a c} {γ δ : ℝ → ℝ × ℝ × ℝ}
      (hs : rect x y ⊆ Ioo 0 S.width ×ˢ Ioo 0 S.height) (hγ : IsStrandIn x y γ)
      (hδ : IsStrandIn x y δ) (hd : Disjoint (γ '' Icc 0 1) (δ '' Icc 0 1))
      (hc : S.carrier ∩ proj ⁻¹' rect x y = γ '' Icc 0 1 ∪ δ '' Icc 0 1) :
      IsStrands (rect x y) (openRect x y) S ![γ, δ] :=
    ⟨isOpen_Ioo.prod isOpen_Ioo, prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self, hs,
      Fin.forall_fin_two.2 ⟨hγ.1, hδ.1⟩, Fin.forall_fin_two.2 ⟨hγ.2.1, hδ.2.1⟩,
      Fin.forall_fin_two.2 ⟨hγ.2.2.1, hδ.2.2.1⟩, Fin.forall_fin_two.2 ⟨hγ.2.2.2.1, hδ.2.2.2.1⟩,
      Fin.forall_fin_two.2 ⟨hγ.2.2.2.2, hδ.2.2.2.2⟩, fun i j hij => by
        fin_cases i <;> fin_cases j
        exacts [absurd rfl hij, hd, hd.symm, absurd rfl hij], hc.trans hun⟩
  constructor
  · rintro ⟨x, y, hA, α, β, α', β', hα, hβ, hα', hβ', hα0, hα1, hβ0, hβ1, hT, hT', hd, hd', hcr,
      c₁, c₂, hne, hc, hover⟩
    have hl' := BigonChange.layered_of_crossings hA.2.2.2.1 hα'.2.1 hβ'.2.1 hT' hd' hover
    have hS := hstr hA.2.2.2.2.1 hα hβ hd hT
    have hS' := hstr (hA.1 ▸ hA.2.1 ▸ hA.2.2.2.2.1) hα' hβ' hd' hT'
    refine ⟨x, y, ![α, β], ![α', β'], ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hS, hS',
      hA.2.2.2.2.2.2, Fin.forall_fin_two.2 ⟨hα0, hβ0⟩, Fin.forall_fin_two.2 ⟨hα1, hβ1⟩⟩,
      fun i j s hs t ht e => ?_, hl', ?_⟩
    · have h1 : ![α, β] i s = ![α, β] j t := by
        by_contra hne
        exact Set.disjoint_left.1 hcr ⟨_, (hS.mem i hs).1, _, (hS.mem j ht).1, hne, rfl, e.symm⟩
          (hS.mem i hs).2
      obtain rfl : i = j := by
        by_contra hij
        exact Set.disjoint_left.1 (hS.disjoint i j hij) ⟨s, hs, rfl⟩ ⟨t, ht, h1.symm⟩
      exact ⟨rfl, hS.injOn i hs ht h1⟩
    · rw [← ncard_crossings_inter hS' hl', hc, ncard_pair hne]
  · rintro ⟨x, y, α, α', hR, hα, hl', h2⟩
    have hin {S : TangleB a c} {γ : Fin 2 → ℝ → ℝ × ℝ × ℝ}
        (h : IsStrands (rect x y) (openRect x y) S γ) (j : Fin 2) : IsStrandIn x y (γ j) :=
      ⟨h.continuousOn j, h.injOn j, h.inner j, h.start_mem j, h.end_mem j⟩
    have hcov {S : TangleB a c} {γ : Fin 2 → ℝ → ℝ × ℝ × ℝ}
        (h : IsStrands (rect x y) (openRect x y) S γ) :
        S.carrier ∩ proj ⁻¹' rect x y = γ 0 '' Icc 0 1 ∪ γ 1 '' Icc 0 1 := by
      rw [h.carrier_inter]
      ext p
      simp [Fin.exists_fin_two]
    have hS := hR.strands
    have hS' := hR.strands'
    rw [← ncard_crossings_inter hS' hl'] at h2
    obtain ⟨c₁, c₂, hne, hc⟩ := ncard_eq_two.1 h2
    refine ⟨x, y, ⟨hR.width_eq, hR.height_eq, hR.generic, hR.generic', hS.subset,
      ⟨_, hS.inner 0 (1 / 2) ⟨by norm_num, by norm_num⟩⟩, hR.carrier_diff⟩, α 0, α 1, α' 0, α' 1,
      hin hS 0, hin hS 1, hin hS' 0, hin hS' 1, hR.start_eq 0, hR.end_eq 0, hR.start_eq 1,
      hR.end_eq 1, hcov hS, hcov hS', hS.disjoint 0 1 (by decide), hS'.disjoint 0 1 (by decide),
      Set.disjoint_left.2 ?_, c₁, c₂, hne, hc, ?_⟩
    · rintro _ ⟨p, hp, q, hq, hne, rfl, e⟩ hx
      obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 (hS.carrier_inter.subset ⟨hp, hx⟩)
      obtain ⟨j, t, ht, rfl⟩ :=
        mem_iUnion.1 (hS.carrier_inter.subset ⟨hq, (congrArg (· ∈ rect x y) e).mpr hx⟩)
      obtain ⟨rfl, rfl⟩ := hα i j s hs t ht e.symm
      exact hne rfl
    · rw [crossings_inter_eq hS' hl']
      rintro _ ⟨⟨s, t⟩, ⟨hs, ht, e⟩, rfl⟩
      exact ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl, e, hl'.2 0 1 (by decide) s hs t ht e⟩

/-- Strands whose ends are not crossings have ends with different projections. -/
theorem injective_ends {α : Fin k → ℝ → ℝ × ℝ × ℝ}
    (h : ∀ i j, ∀ s ∈ ({0, 1} : Set ℝ), ∀ t ∈ ({0, 1} : Set ℝ),
      proj (α i s) = proj (α j t) → i = j ∧ s = t) :
    Function.Injective fun p : Fin k × Bool => proj (α p.1 (if p.2 then 1 else 0)) := by
  intro p q hpq
  have := h p.1 q.1 _ (by split_ifs <;> simp) _ (by split_ifs <;> simp) hpq
  refine Prod.ext this.1 ?_
  have h2 := this.2
  cases hp : p.2 <;> cases hq : q.2 <;> simp [hp, hq] at h2 ⊢

/-- The move on tangles in the slab adds a bigon over a round disc. -/
theorem isTangencyMove_slab_iff {n m : ℕ} {T T' : Canon.Tangle n m} :
    T.IsTangencyMove T' ↔ ∃ (R r : ℝ) (z : ℝ × ℝ) (h : IsBound T R) (h' : IsBound T' R) (α α' : _),
      0 < r ∧ Replaces (disc z r) (openDisc z r) (toBox h) (toBox h') α α' ∧ IsBigon α α' := by
  constructor
  · rintro ⟨hT, hT', σ, σ', hA, hσ, hσ', h2, hover⟩
    obtain ⟨R, r, z, h, h', f, f', α, α', hr, hR, hf, hf', -⟩ := exists_replaces hT hT' hA
    have hα (i j) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
        (e : proj (α i s) = proj (α j t)) : i = j ∧ s = t := by
      rcases eq_or_ne i j with rfl | hij
      · exact ⟨rfl, (strandCrossings_self_eq_empty_iff h hf i).1 (hσ i i) hs ht e⟩
      · have := hσ i j
        rw [strandCrossings_eq h hf hij, image_eq_empty] at this
        exact absurd (show (s, t) ∈ crossing α i j from ⟨hs, ht, e⟩) (this ▸ notMem_empty _)
    have hinj (j : Fin 2) := (strandCrossings_self_eq_empty_iff h' hf' j).1 (hσ' j)
    rw [ncard_strandCrossings h' hf' (by decide)] at h2
    have h01 : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 := by decide
    rcases hover with ho | ho <;> rw [strandOver_iff h' hf' (by decide)] at ho
    · refine ⟨R, r, z, h, h', α, α', hr, hR, hα, ⟨hinj, fun i j hij => ?_⟩, h2⟩
      obtain ⟨rfl, rfl⟩ := h01 i j hij
      exact ho
    · let e := Equiv.swap (0 : Fin 2) 1
      refine ⟨R, r, z, h, h', _, _, hr, hR.reindex e, fun i j s hs t ht he => ?_,
        ⟨fun j => hinj (e j), fun i j hij => ?_⟩, ?_⟩
      · have := hα (e i) (e j) s hs t ht he
        exact ⟨e.injective this.1, this.2⟩
      · obtain ⟨rfl, rfl⟩ := h01 i j hij
        exact ho
      · refine (congrArg ncard ?_).trans ((ncard_image_of_injective _ Prod.swap_injective).trans h2)
        ext p
        refine ⟨fun hp => ⟨p.swap, ⟨hp.2.1, hp.1, hp.2.2.symm⟩, p.swap_swap⟩, ?_⟩
        rintro ⟨q, hq, rfl⟩
        exact ⟨hq.2.1, hq.1, hq.2.2.symm⟩
  · rintro ⟨R, r, z, h, h', α, α', hr, hR, hα, hl', h2⟩
    have h01 : ({0, 1} : Set ℝ) ⊆ Icc 0 1 := by simp [insert_subset_iff]
    obtain ⟨σ, f, hσ, hf⟩ := exists_strands h hR.strands
    obtain ⟨σ', f', hσ', hf'⟩ := exists_strands h' hR.strands'
    have hA := agreeOutsideDisc_of_follows hr hR
      (injective_ends fun i j s hs t ht => hα i j s (h01 hs) t (h01 ht)) hσ hσ' hf hf'
    refine ⟨(isGeneric_iff h).2 hR.generic, (isGeneric_iff h').2 hR.generic', σ, σ', hA,
      fun i j => ?_, fun i => (strandCrossings_self_eq_empty_iff h' hf' i).2 (hl'.1 i),
      (ncard_strandCrossings h' hf' (by decide)).trans h2,
      Or.inl ((strandOver_iff h' hf' (by decide)).2 (hl'.2 0 1 (by decide)))⟩
    rcases eq_or_ne i j with rfl | hij
    · exact (strandCrossings_self_eq_empty_iff h hf i).2 fun s hs t ht e => (hα i i s hs t ht e).2
    · rw [strandCrossings_eq h hf hij, image_eq_empty, eq_empty_iff_forall_notMem]
      exact fun p hp => hij (hα i j _ hp.1 _ hp.2.1 hp.2.2).1

/-- **The tangency move over rectangles and over round discs.** Both moves replace two strands
without crossings by a bigon with the same ends. The move on tangles in the slab does so over a
round disc and in one direction, the official move over a rectangle and in both directions. -/
theorem isTangencyMove_iff {n m : ℕ} {T T' : Canon.Tangle n m} {S S' : TangleB a c} :
    (T.IsTangencyMove T' ↔ ∃ (R r : ℝ) (z : ℝ × ℝ) (h : IsBound T R) (h' : IsBound T' R)
      (α α' : Fin 2 → ℝ → ℝ × ℝ × ℝ), 0 < r ∧
        Replaces (disc z r) (openDisc z r) (toBox h) (toBox h') α α' ∧ IsBigon α α') ∧
    (S.IsTangencyMove S' ↔ ∃ (x y : ℝ × ℝ) (α α' : Fin 2 → ℝ → ℝ × ℝ × ℝ), IsBigon α α' ∧
      (Replaces (rect x y) (openRect x y) S S' α α' ∨
        Replaces (rect x y) (openRect x y) S' S α α')) := by
  refine ⟨isTangencyMove_slab_iff, (or_congr addsBigon_iff addsBigon_iff).trans ⟨?_, ?_⟩⟩
  · rintro (⟨x, y, α, α', h, hα⟩ | ⟨x, y, α, α', h, hα⟩)
    exacts [⟨x, y, α, α', hα, Or.inl h⟩, ⟨x, y, α, α', hα, Or.inr h⟩]
  · rintro ⟨x, y, α, α', hα, h | h⟩
    exacts [Or.inl ⟨x, y, α, α', h, hα⟩, Or.inr ⟨x, y, α, α', h, hα⟩]

/-! ### The triple point move -/

/-- Both triples of strands lie in three layers, and every two strands cross once, at inner points.
On each strand the two crossings come in opposite orders in the two triples. -/
def IsTriangle (α α' : Fin 3 → ℝ → ℝ × ℝ × ℝ) : Prop :=
  Layered α ∧ Layered α' ∧ ∃ p p' : Fin 3 → Fin 3 → ℝ,
    (∀ i j, i ≠ j → p i j ∈ Ioo (0 : ℝ) 1 ∧ p' i j ∈ Ioo (0 : ℝ) 1 ∧
      crossing α i j = {(p i j, p j i)} ∧ crossing α' i j = {(p' i j, p' j i)}) ∧
    ∀ i j l, i ≠ j → i ≠ l → j ≠ l → (p i j < p i l ↔ p' i l < p' i j)

/-- The windows of a tangle that fill a rectangle are strands over it. -/
theorem isStrands_of_fills {R : TangleB a c} {x y : ℝ × ℝ} {w : Fin k → Fin a ⊕ Fin c}
    {lo hi : Fin k → ℝ} (hA : StrandWindows.Apart R w lo hi)
    (hF : StrandWindows.Fills R x y w lo hi) {f : Fin k → ℝ → ℝ} {α : Fin k → ℝ → ℝ × ℝ × ℝ}
    (hf : ∀ j, ContinuousOn (f j) (Icc 0 1))
    (hα : ∀ j, Follows (R.comp (w j)) (lo j) (hi j) (f j) (α j)) :
    IsStrands (rect x y) (openRect x y) R α := by
  have hmaps (j : Fin k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : f j t ∈ Icc (lo j) (hi j) :=
    (hα j).image_eq.subset ⟨t, ht, rfl⟩
  have hrim (j : Fin k) {t : ℝ} (ht : t = lo j ∨ t = hi j) :
      proj (R.comp (w j) t) ∈ rect x y \ openRect x y := by
    rcases ht with rfl | rfl
    exacts [hF.lo_mem j, hF.hi_mem j]
  refine ⟨isOpen_Ioo.prod isOpen_Ioo, prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self, hF.subset,
    fun j => ?_, fun j s hs t ht e => ?_, fun j t ht => ?_, fun j => ?_, fun j => ?_,
    fun i j hij => ?_, ?_⟩
  · exact ((R.comp_contDiff _).continuous.comp_continuousOn (hf j)).congr
      fun t ht => ((hα j).apply_eq t ht).symm
  · rw [← (hα j).apply_eq s hs, ← (hα j).apply_eq t ht] at e
    exact (hα j).injOn hs ht (hA.injOn j (hmaps j hs) (hmaps j ht) e)
  · rw [← (hα j).apply_eq t (Ioo_subset_Icc_self ht)]
    exact hF.inner j _ ((hα j).mapsTo ht)
  · rw [← (hα j).apply_eq 0 (left_mem_Icc.2 zero_le_one)]
    exact hrim j ((hα j).mono.imp (fun h => h.2.1) fun h => h.2.1)
  · rw [← (hα j).apply_eq 1 (right_mem_Icc.2 zero_le_one)]
    exact hrim j ((hα j).mono.symm.imp (fun h => h.2.2) fun h => h.2.2)
  · rw [← (hα i).image, ← (hα j).image, Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
    exact hA.ne i j hij s hs t ht e.symm
  · exact hF.carrier_inter.trans (iUnion_congr fun j => (hα j).image)

/-- The crossings of three windows of a tangle as crossings of strands. -/
theorem exists_crossing {R : TangleB a c} {w : Fin 3 → Fin a ⊕ Fin c} {lo hi : Fin 3 → ℝ}
    {q : Fin 3 → Fin 3 → ℝ} {f : Fin 3 → ℝ → ℝ} {α : Fin 3 → ℝ → ℝ × ℝ × ℝ}
    (hα : ∀ j, Follows (R.comp (w j)) (lo j) (hi j) (f j) (α j))
    (hinj : ∀ j, InjOn (fun t => proj (R.comp (w j) t)) (Icc (lo j) (hi j)))
    (hm : ∀ i j, i ≠ j → q i j ∈ Ioo (lo i) (hi i))
    (hq : ∀ i j, i ≠ j → proj (R.comp (w i) (q i j)) = proj (R.comp (w j) (q j i)))
    (hu : ∀ i j, i ≠ j → ∀ s ∈ Icc (lo i) (hi i), ∀ t ∈ Icc (lo j) (hi j),
      proj (R.comp (w i) s) = proj (R.comp (w j) t) → s = q i j ∧ t = q j i)
    (hl : ∀ i j, i < j → (R.comp (w i) (q i j)).2.1 < (R.comp (w j) (q j i)).2.1) :
    Layered α ∧ ∃ P : Fin 3 → Fin 3 → ℝ, ∀ i j, i ≠ j → P i j ∈ Ioo (0 : ℝ) 1 ∧
      f i (P i j) = q i j ∧ crossing α i j = {(P i j, P j i)} := by
  have hmaps (j : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : f j t ∈ Icc (lo j) (hi j) :=
    (hα j).image_eq.subset ⟨t, ht, rfl⟩
  have hu' {i j : Fin 3} (hij : i ≠ j) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (e : proj (α i s) = proj (α j t)) : f i s = q i j ∧ f j t = q j i := by
    rw [← (hα i).apply_eq s hs, ← (hα j).apply_eq t ht] at e
    exact hu i j hij _ (hmaps i hs) _ (hmaps j ht) e
  have hex (i j : Fin 3) : ∃ P, i ≠ j → P ∈ Ioo (0 : ℝ) 1 ∧ f i P = q i j := by
    by_cases hij : i = j
    · exact ⟨0, fun h => absurd hij h⟩
    · obtain ⟨P, hP, e⟩ := (hα i).surjOn (hm i j hij)
      exact ⟨P, fun _ => ⟨hP, e⟩⟩
  choose P hP using hex
  refine ⟨⟨fun j s hs t ht e => ?_, fun i j hij s hs t ht e => ?_⟩, P,
    fun i j hij => ⟨(hP i j hij).1, (hP i j hij).2, ?_⟩⟩
  · have e' : proj (α j s) = proj (α j t) := e
    rw [← (hα j).apply_eq s hs, ← (hα j).apply_eq t ht] at e'
    exact (hα j).injOn hs ht (hinj j (hmaps j hs) (hmaps j ht) e')
  · obtain ⟨h1, h2⟩ := hu' hij.ne hs ht e
    rw [← (hα i).apply_eq s hs, ← (hα j).apply_eq t ht, h1, h2]
    exact hl i j hij
  · have h1 := hP i j hij
    have h2 := hP j i hij.symm
    refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2
      ⟨Ioo_subset_Icc_self h1.1, Ioo_subset_Icc_self h2.1, ?_⟩)
    · obtain ⟨h3, h4⟩ := hu' hij hx.1 hx.2.1 hx.2.2
      exact Prod.ext ((hα i).injOn hx.1 (Ioo_subset_Icc_self h1.1) (h3.trans h1.2.symm))
        ((hα j).injOn hx.2.1 (Ioo_subset_Icc_self h2.1) (h4.trans h2.2.symm))
    · rw [← (hα i).apply_eq _ (Ioo_subset_Icc_self h1.1),
        ← (hα j).apply_eq _ (Ioo_subset_Icc_self h2.1), h1.2, h2.2]
      exact hq i j hij

/-- The official move exchanges the sides of a triangle over a rectangle. -/
theorem isTriplePointMove_rect_iff {S S' : TangleB a c} : S.IsTriplePointMove S' ↔ ∃ x y α α',
    Replaces (rect x y) (openRect x y) S S' α α' ∧ IsTriangle α α' := by
  constructor
  · intro h₀
    obtain ⟨R, R', x, y, w, lo, hi, p, p', hR, hR', hF, hF', h⟩ :=
      TriangleChange.exists_isTriangleChange h₀
    obtain ⟨_, _, hA, -⟩ := h₀
    have hA' := StrandWindows.agreeOutside 0 h.base hF hF'
    choose f hf hfα hf0 hf1 using fun j => exists_follows_comp (R.comp (w j)) (h.base.lt j)
    have hfα' (j : Fin 3) : Follows (R'.comp (w j)) (lo j) (hi j) (f j) (R'.comp (w j) ∘ f j) :=
      ⟨(hfα j).mono, (hfα j).image_eq, fun _ _ => rfl⟩
    obtain ⟨hl, P, hP⟩ := exists_crossing hfα h.injOn h.mem h.proj_eq h.unique h.front
    obtain ⟨hl', P', hP'⟩ := exists_crossing hfα' h.injOn' h.mem' h.proj_eq' h.unique' h.front'
    have hst {R S : TangleB a c} {α : Fin 3 → ℝ → ℝ × ℝ × ℝ} (hR : CurlChange.SameImage R S)
        (h : IsStrands (rect x y) (openRect x y) R α) : IsStrands (rect x y) (openRect x y) S α :=
      { h with
        subset := hR.1 ▸ hR.2.1 ▸ h.subset
        carrier_inter := hR.2.2 ▸ h.carrier_inter }
    refine ⟨x, y, _, _, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1,
      hst hR (isStrands_of_fills (StrandWindows.apart_of_isLocalChange h.base) hF hf hfα),
      hst hR' (isStrands_of_fills (StrandWindows.apart_of_isLocalChange h.base.symm) hF' hf hfα'),
      hR.2.2 ▸ hR'.2.2 ▸ hA'.2.2.2.2.2.2, fun j => ?_, fun j => ?_⟩, hl, hl', P, P',
      fun i j hij => ⟨(hP i j hij).1, (hP' i j hij).1, (hP i j hij).2.2, (hP' i j hij).2.2⟩,
      fun i j l hij hil hjl => ?_⟩
    · exact (StrandWindows.curve_end_eq h.base j (Or.inl (hf0 j))).symm
    · exact (StrandWindows.curve_end_eq h.base j (Or.inr (hf1 j))).symm
    · have hm := (hfα i).strictMonoOn (hf0 i) (h.base.lt i)
      rw [← hm.lt_iff_lt (Ioo_subset_Icc_self (hP i j hij).1) (Ioo_subset_Icc_self (hP i l hil).1),
        ← hm.lt_iff_lt (Ioo_subset_Icc_self (hP' i l hil).1) (Ioo_subset_Icc_self (hP' i j hij).1),
        (hP i j hij).2.1, (hP i l hil).2.1, (hP' i l hil).2.1, (hP' i j hij).2.1]
      exact h.flip i j l hij hil hjl
  · rintro ⟨x, y, α, α', hR, hl, hl', p, p', hp, hflip⟩
    have hin {S : TangleB a c} {β : Fin 3 → ℝ → ℝ × ℝ × ℝ}
        (h : IsStrands (rect x y) (openRect x y) S β) (j : Fin 3) : IsStrandIn x y (β j) :=
      ⟨h.continuousOn j, h.injOn j, h.inner j, h.start_mem j, h.end_mem j⟩
    have hcov {S : TangleB a c} {β : Fin 3 → ℝ → ℝ × ℝ × ℝ}
        (h : IsStrands (rect x y) (openRect x y) S β) : S.carrier ∩ proj ⁻¹' rect x y =
          β 0 '' Icc 0 1 ∪ β 1 '' Icc 0 1 ∪ β 2 '' Icc 0 1 := by
      rw [h.carrier_inter]
      ext p
      simp [Fin.exists_fin_succ, or_assoc]
    have hc {β : Fin 3 → ℝ → ℝ × ℝ × ℝ} {q : Fin 3 → Fin 3 → ℝ} (hl : Layered β)
        (hq : ∀ i j, i ≠ j → crossing β i j = {(q i j, q j i)}) (i j : Fin 3) (hij : i < j) :
        CrossOnceAt (β i '' Icc 0 1) (β j '' Icc 0 1) (β i (q i j)) (β j (q j i)) := by
      obtain ⟨hi, hj, e⟩ := (hq i j hij.ne).superset rfl
      refine ⟨⟨_, hi, rfl⟩, ⟨_, hj, rfl⟩, ⟨e, hl.2 i j hij _ hi _ hj e⟩, ?_⟩
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ e'
      have h1 : (s, t) ∈ crossing β i j := ⟨hs, ht, e'⟩
      rw [hq i j hij.ne] at h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact ⟨rfl, rfl⟩
    have hS := hR.strands
    have hS' := hR.strands'
    have hc₁ := hc hl fun i j hij => (hp i j hij).2.2.1
    have hc₂ := hc hl' fun i j hij => (hp i j hij).2.2.2
    have hm {i j : Fin 3} (hij : i ≠ j) := Ioo_subset_Icc_self (hp i j hij).1
    have hm' {i j : Fin 3} (hij : i ≠ j) := Ioo_subset_Icc_self (hp i j hij).2.1
    exact ⟨x, y, ⟨hR.width_eq, hR.height_eq, hR.generic, hR.generic', hS.subset,
      ⟨_, hS.inner 0 (1 / 2) ⟨by norm_num, by norm_num⟩⟩, hR.carrier_diff⟩,
      α 0, α 1, α 2, α' 0, α' 1, α' 2, hin hS 0, hin hS 1, hin hS 2, hin hS' 0, hin hS' 1,
      hin hS' 2, hR.start_eq 0, hR.end_eq 0, hR.start_eq 1, hR.end_eq 1, hR.start_eq 2,
      hR.end_eq 2, hcov hS, hcov hS', hl.1 0, hl.1 1, hl.1 2, hl'.1 0, hl'.1 1, hl'.1 2,
      p 0 1, hm (by decide), p 0 2, hm (by decide), p' 0 1, hm' (by decide), p' 0 2,
      hm' (by decide), _, _, _, _, _, _, _, _, hc₁ 0 1 (by decide), hc₁ 0 2 (by decide),
      hc₁ 1 2 (by decide), hc₂ 0 1 (by decide), hc₂ 0 2 (by decide), hc₂ 1 2 (by decide),
      hflip 0 1 2 (by decide) (by decide) (by decide)⟩

/-- Strands that cross pairwise once, but not at their ends. -/
theorem exists_crossing_of_ncard {S : TangleB a c} {α : Fin 3 → ℝ → ℝ × ℝ × ℝ}
    (hS : IsStrands V U S α)
    (hin : Function.Injective fun p : Fin 3 × Bool => proj (α p.1 (if p.2 then 1 else 0)))
    (hc : ∀ i j, i < j → (crossing α i j).ncard = 1) : ∃ p : Fin 3 → Fin 3 → ℝ,
      ∀ i j, i ≠ j → p i j ∈ Ioo (0 : ℝ) 1 ∧ crossing α i j = {(p i j, p j i)} := by
  have hex (i j : Fin 3) : ∃ q, i < j → crossing α i j = {q} := by
    by_cases hij : i < j
    · obtain ⟨q, hq⟩ := ncard_eq_one.1 (hc i j hij)
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hij⟩
  choose q hq using hex
  have hswap (i j : Fin 3) {s t : ℝ} (h : (s, t) ∈ crossing α i j) : (t, s) ∈ crossing α j i :=
    ⟨h.2.1, h.1, h.2.2.symm⟩
  let p (i j : Fin 3) : ℝ := if i < j then (q i j).1 else (q j i).2
  have hp (i j : Fin 3) (hij : i ≠ j) : crossing α i j = {(p i j, p j i)} := by
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · simpa only [p, if_pos hlt, if_neg hlt.not_gt] using hq i j hlt
    · simp only [p, if_pos hlt, if_neg hlt.not_gt]
      have h1 := hq j i hlt
      refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 (hswap j i (h1.superset rfl)))
      exact congrArg Prod.swap (h1.subset (hswap i j hx))
  have hend {s : ℝ} (h : s ∈ Icc (0 : ℝ) 1) (h' : s ∉ Ioo (0 : ℝ) 1) :
      ∃ b : Bool, s = if b then 1 else 0 := by
    rcases eq_or_lt_of_le h.1 with rfl | h1
    · exact ⟨false, rfl⟩
    · exact ⟨true, h.2.antisymm (not_lt.1 fun h2 => h' ⟨h1, h2⟩)⟩
  refine ⟨p, fun i j hij => ⟨?_, hp i j hij⟩⟩
  obtain ⟨hs, ht, e⟩ := (hp i j hij).superset rfl
  by_contra hs'
  obtain ⟨b, hb⟩ := hend hs hs'
  have hrim (i : Fin 3) (b : Bool) : proj (α i (if b then 1 else 0)) ∉ U := by
    cases b
    exacts [(hS.start_mem i).2, (hS.end_mem i).2]
  obtain ⟨b', hb'⟩ := hend ht fun ht' => hrim i b (hb ▸ e ▸ hS.inner j _ ht')
  rw [hb, hb'] at e
  exact hij (congrArg Prod.fst (hin (a₁ := (i, b)) (a₂ := (j, b')) e))

/-- The tangle `S` runs through the strand `α` from its start to its end. -/
def RunsForward (S : TangleB a c) (α : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ (x : Fin a ⊕ Fin c) (lo hi : ℝ) (f : ℝ → ℝ),
    (lo < hi ∧ hi < lo + 1 ∧ ∀ i, x = Sum.inl i → 0 ≤ lo ∧ hi ≤ 1) ∧
      Follows (S.comp x) lo hi f α ∧ f 0 = lo

/-- The move on tangles in the slab exchanges the sides of a triangle over a round disc. -/
theorem isTriplePointMove_slab_iff {n m : ℕ} {T T' : Canon.Tangle n m} :
    T.IsTriplePointMove T' ↔ ∃ (R r : ℝ) (z : ℝ × ℝ) (h : IsBound T R) (h' : IsBound T' R)
      (α α' : _), 0 < r ∧ Replaces (disc z r) (openDisc z r) (toBox h) (toBox h') α α' ∧
        IsTriangle α α' ∧ ∀ j, RunsForward (toBox h) (α j) ∧ RunsForward (toBox h') (α' j) := by
  constructor
  · rintro ⟨hT, hT', σ, σ', hA, hσ, hσ', hc, hd⟩
    obtain ⟨R, r, z, h, h', f, f', α, α', hr, hR, hf, hf', hf0⟩ := exists_replaces hT hT' hA
    obtain ⟨z₀, r₀, -, -, -, hS, hS', -, -⟩ := hA
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hf0' (j : Fin 3) : f' j 0 = (σ' j).2.1 := by
      refine (hf' j).mono.elim (fun h => h.2.1) fun hj => ?_
      have e := hR.start_eq j
      rw [← (hf j).apply_eq 0 h0, ← (hf' j).apply_eq 0 h0, hf0, hj.2.1] at e
      have e' := (toBox_curve h' _ _).trans
        ((congrArg (boxMap R) (hd j).1.symm).trans ((toBox_curve h _ _).symm.trans e))
      have hlt := (hS'.1 j).1
      exact absurd (injOn_piece h' (hS'.1 j).2.1 (hS'.1 j).2.2.1 (left_mem_Icc.2 hlt.le)
        (right_mem_Icc.2 hlt.le) e') hlt.ne
    have hl : Layered α := ⟨fun j => (strandCrossings_self_eq_empty_iff h hf j).1 (hσ j),
      fun i j hij => (strandOver_iff h hf hij.ne).1 (hc i j hij).2.2.1⟩
    have hl' : Layered α' := ⟨fun j => (strandCrossings_self_eq_empty_iff h' hf' j).1 (hσ' j),
      fun i j hij => (strandOver_iff h' hf' hij.ne).1 (hc i j hij).2.2.2⟩
    obtain ⟨p, hp⟩ := exists_crossing_of_ncard hR.strands (injective_ends_of_isStrandSystem h hS hf)
      fun i j hij => (ncard_strandCrossings h hf hij.ne).symm.trans (hc i j hij).1
    obtain ⟨p', hp'⟩ := exists_crossing_of_ncard hR.strands'
      (injective_ends_of_isStrandSystem h' hS' hf')
      fun i j hij => (ncard_strandCrossings h' hf' hij.ne).symm.trans (hc i j hij).2.1
    have hm {i j : Fin 3} (hij : i ≠ j) := Ioo_subset_Icc_self (hp i j hij).1
    have hm' {i j : Fin 3} (hij : i ≠ j) := Ioo_subset_Icc_self (hp' i j hij).1
    refine ⟨R, r, z, h, h', α, α', hr, hR, ⟨hl, hl', p, p', fun i j hij =>
      ⟨(hp i j hij).1, (hp' i j hij).1, (hp i j hij).2, (hp' i j hij).2⟩,
      fun i j l hij hil hjl => ?_⟩, fun j => ⟨⟨_, _, _, _,
        ⟨(hS.1 j).1, (hS.1 j).2.1, (hS.1 j).2.2.1⟩, hf j, hf0 j⟩, ⟨_, _, _, _,
        ⟨(hS'.1 j).1, (hS'.1 j).2.1, (hS'.1 j).2.2.1⟩, hf' j, hf0' j⟩⟩⟩
    have hmem (i j : Fin 3) (hij : i ≠ j) :
        (f i (p i j), f j (p j i)) ∈ T.strandCrossings σ i j := by
      rw [strandCrossings_eq h hf hij, (hp i j hij).2, image_singleton]
      rfl
    have hmem' (i j : Fin 3) (hij : i ≠ j) :
        (f' i (p' i j), f' j (p' j i)) ∈ T'.strandCrossings σ' i j := by
      rw [strandCrossings_eq h' hf' hij, (hp' i j hij).2, image_singleton]
      rfl
    rw [← ((hf i).strictMonoOn (hf0 i) (hS.1 i).1).lt_iff_lt (hm hij) (hm hil),
      ← ((hf' i).strictMonoOn (hf0' i) (hS'.1 i).1).lt_iff_lt (hm' hil) (hm' hij)]
    exact (hd i).2 j l hij hil hjl _ (hmem i j hij) _ (hmem i l hil) _ (hmem' i j hij) _
      (hmem' i l hil)
  · rintro ⟨R, r, z, h, h', α, α', hr, hR, ⟨hl, hl', p, p', hp, hflip⟩, hrun⟩
    choose x lo hi f hx hf hf0 using fun j => (hrun j).1
    choose x' lo' hi' f' hx' hf' hf0' using fun j => (hrun j).2
    let σ : Fin 3 → T.Strand := fun j => (x j, lo j, hi j)
    let σ' : Fin 3 → T'.Strand := fun j => (x' j, lo' j, hi' j)
    have hA : T.AgreeOutsideDisc T' σ σ' := agreeOutsideDisc_of_follows hr hR
      (injective_ends fun i j s hs t ht e => by
        have h01 : ({0, 1} : Set ℝ) ⊆ Icc 0 1 := by simp [insert_subset_iff]
        rcases eq_or_ne i j with rfl | hij
        · exact ⟨rfl, hl.1 i (h01 hs) (h01 ht) e⟩
        · have h1 : (s, t) ∈ crossing α i j := ⟨h01 hs, h01 ht, e⟩
          rw [(hp i j hij).2.2.1] at h1
          have h2 := (hp i j hij).1
          rw [← show s = p i j from congrArg Prod.fst h1] at h2
          rcases hs with rfl | rfl
          exacts [absurd h2.1 (lt_irrefl _), absurd h2.2 (lt_irrefl _)]) hx hx' hf hf'
    have hone {i j : Fin 3} (hij : i ≠ j) := (congrArg ncard (hp i j hij).2.2.1).trans
      (ncard_singleton _)
    have hone' {i j : Fin 3} (hij : i ≠ j) := (congrArg ncard (hp i j hij).2.2.2).trans
      (ncard_singleton _)
    refine ⟨(isGeneric_iff h).2 hR.generic, (isGeneric_iff h').2 hR.generic', σ, σ', hA,
      fun i => (strandCrossings_self_eq_empty_iff h hf i).2 (hl.1 i),
      fun i => (strandCrossings_self_eq_empty_iff h' hf' i).2 (hl'.1 i), fun i j hij =>
        ⟨(ncard_strandCrossings h hf hij.ne).trans (hone hij.ne),
          (ncard_strandCrossings h' hf' hij.ne).trans (hone' hij.ne),
          (strandOver_iff h hf hij.ne).2 (hl.2 i j hij),
          (strandOver_iff h' hf' hij.ne).2 (hl'.2 i j hij)⟩,
      fun i => ⟨boxMap_injective h.1 ?_, fun j l hij hil hjl => ?_⟩⟩
    · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      have e := hR.start_eq i
      rw [← (hf i).apply_eq 0 h0, ← (hf' i).apply_eq 0 h0, hf0, hf0'] at e
      exact (toBox_curve h _ _).symm.trans (e.trans (toBox_curve h' _ _))
    · rw [strandCrossings_eq h hf hij, strandCrossings_eq h hf hil, strandCrossings_eq h' hf' hij,
        strandCrossings_eq h' hf' hil, (hp i j hij).2.2.1, (hp i l hil).2.2.1, (hp i j hij).2.2.2,
        (hp i l hil).2.2.2]
      simp only [image_singleton, mem_singleton_iff, forall_eq, Prod.map_apply]
      have hm {i j : Fin 3} (hij : i ≠ j) := Ioo_subset_Icc_self (hp i j hij).1
      have hm' {i j : Fin 3} (hij : i ≠ j) := Ioo_subset_Icc_self (hp i j hij).2.1
      rw [((hf i).strictMonoOn (hf0 i) (hx i).1).lt_iff_lt (hm hij) (hm hil),
        ((hf' i).strictMonoOn (hf0' i) (hx' i).1).lt_iff_lt (hm' hil) (hm' hij)]
      exact hflip i j l hij hil hjl

/-- **The triple point move over rectangles and over round discs.** Both moves exchange the sides of
a triangle of three strands. The move on tangles in the slab does so over a round disc, and both
tangles run through the strands in the same directions. The official move does so over a rectangle,
with no condition on the directions. -/
theorem isTriplePointMove_iff {n m : ℕ} {T T' : Canon.Tangle n m} {S S' : TangleB a c} :
    (T.IsTriplePointMove T' ↔ ∃ (R r : ℝ) (z : ℝ × ℝ) (h : IsBound T R) (h' : IsBound T' R)
      (α α' : Fin 3 → ℝ → ℝ × ℝ × ℝ), 0 < r ∧
        Replaces (disc z r) (openDisc z r) (toBox h) (toBox h') α α' ∧ IsTriangle α α' ∧
          ∀ j, RunsForward (toBox h) (α j) ∧ RunsForward (toBox h') (α' j)) ∧
    (S.IsTriplePointMove S' ↔ ∃ (x y : ℝ × ℝ) (α α' : Fin 3 → ℝ → ℝ × ℝ × ℝ),
      Replaces (rect x y) (openRect x y) S S' α α' ∧ IsTriangle α α') :=
  ⟨isTriplePointMove_slab_iff, isTriplePointMove_rect_iff⟩

end Published3.Links.DiscMoves
