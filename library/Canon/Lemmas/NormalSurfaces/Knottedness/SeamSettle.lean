/-
Removing the settled pairs after the bands at a seam.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CurvePinch
import Canon.Lemmas.NormalSurfaces.Knottedness.SeamBands

/-!
# A least surface after the bands at a seam

The pairs made by the bands at a seam settle along the shore and then carry no class. Without
them the surface costs no more than the old one and has no more points on bridges, in glued
regions and in all, so it is least again.

## Main definitions

* `PatternedComplex.Pattern.IsCornerPoint`: the six points of the surface that are removed.

## Main results

* `PatternedComplex.Pattern.IsSeamBanded.exists_least`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function StateCircles FlagMove

variable {C : PatternedComplex} {P : C.Pattern}

/-- The points of a surface next to a corner at two points on one edge and one seam. -/
def IsCornerPoint (P : C.Pattern) (c t w : Point P.count) : Prop :=
  w = c ∨ w = P.flipPoint c ∨ w = P.gluePoint (P.flipPoint c) ∨
    w = P.flipPoint (P.gluePoint (P.flipPoint c)) ∨ w = t ∨ w = P.flipPoint t

/-- Two kept points on a dart count. -/
theorem two_le_partCount {keep : Point P.count → Prop} {p q : Point P.count} (hp : keep p)
    (hq : keep q) (hne : p ≠ q) (h : q.1 = p.1) : 2 ≤ partCount keep p.1 := by
  classical
  obtain ⟨d, i⟩ := p
  obtain ⟨e, j⟩ := q
  obtain rfl : e = d := h
  refine le_trans ?_ (Finset.card_le_card (s := ({i, j} : Finset (Fin (P.count e))))
    (t := keptNumbers keep e) fun k hk => ?_)
  · rw [Finset.card_pair fun o => hne (by rw [o])]
  · rcases Finset.mem_insert.1 hk with rfl | hk
    · simpa [keptNumbers] using hp
    · obtain rfl := Finset.mem_singleton.1 hk
      simpa [keptNumbers] using hq

open Classical in
/-- Surfaces of no more cost, bridge points, glued points and points rank no higher. -/
theorem rank_le_of_le {Q : C.Pattern} (h : Q.cost ≤ P.cost)
    (h₁ : ∑ d with C.IsBridge d, Q.count d ≤ ∑ d with C.IsBridge d, P.count d)
    (h₂ : ∑ d with C.kind d = .glued, Q.count d ≤ ∑ d with C.kind d = .glued, P.count d)
    (h₃ : ∑ d, Q.count d ≤ ∑ d, P.count d) : Q.rank ≤ P.rank := by
  have := Q.cost_nonneg
  exact Prod.Lex.toLex_mono ⟨by omega, Prod.Lex.toLex_mono ⟨h₁, Prod.Lex.toLex_mono ⟨h₂, h₃⟩⟩⟩

variable {x : Fin C.size} {h : C.IsShoreCorner x} {c t : Point P.count} {W : C.Pattern}
  {σ : Point W.count → Bool} {ι : Point P.count → Point W.count} {q u n : Point W.count}

/-- The settled pair on a seam, seen from both sides. -/
def IsSeamPair (W : C.Pattern) (u v z : Point W.count) : Prop :=
  z = u ∨ z = v ∨ z = W.flipPoint u ∨ z = W.flipPoint v

/-- The removed points: the settled pairs on the seam and at the edge. -/
def IsSettledPoint (W : C.Pattern) (u v a b z : Point W.count) : Prop :=
  IsSeamPair W u v z ∨ W.IsPairCopy a b z

/-- The seam pair lies on the seam. -/
theorem IsSeamBanded.fst_of_seamPair (hW : P.IsSeamBanded h c t W σ ι q u n)
    (ht1 : t.1 = C.rot (C.next x)) {z : Point W.count} (hz : IsSeamPair W u (ι t) z) :
    z.1 = C.rot (C.next x) ∨ z.1 = C.flip (C.rot (C.next x)) := by
  rcases hz with rfl | rfl | rfl | rfl
  exacts [Or.inl hW.fst_u, Or.inl ((hW.fst_ι t).trans ht1),
    Or.inr (by rw [fst_flipPoint, hW.fst_u]), Or.inr (by rw [fst_flipPoint, hW.fst_ι, ht1])]

/-- The seam pair is not seen from another region. -/
theorem IsSeamBanded.gluePoint_of_seamPair (hW : P.IsSeamBanded h c t W σ ι q u n)
    (ht1 : t.1 = C.rot (C.next x)) {z : Point W.count} (hz : IsSeamPair W u (ι t) z) :
    W.gluePoint z = z :=
  W.gluePoint_eq_self (by
    have hkfT : C.kind (C.flip (C.rot (C.next x))) = .lake :=
      (C.kind_eq_of_sameRegion (sameRegion_seam_next x).2.symm).trans h.lake₀
    rcases hW.fst_of_seamPair ht1 hz with e | e <;> rw [e]
    · rw [h.kind_seam]; decide
    · rw [hkfT]; decide)

/-- The seam pair is a part. -/
theorem IsSeamBanded.isPartition_seamPair (hW : P.IsSeamBanded h c t W σ ι q u n)
    (ht1 : t.1 = C.rot (C.next x)) : W.IsPartition (IsSeamPair W u (ι t)) := by
  have hft : W.arc (W.flipPoint u) = W.flipPoint (ι t) := by rw [hW.arc_flip_u, hW.flip_ι]
  have hback : ∀ {z y : Point W.count}, W.arc z = y → W.arc y = z := fun {z y} e =>
    e ▸ W.arc_arc z
  let M : Point W.count → Prop := IsSeamPair W u (ι t)
  have hMg : ∀ z, M z → W.gluePoint z = z := fun z => hW.gluePoint_of_seamPair ht1
  have hMa : ∀ z, M z → M (W.arc z) := by
    rintro z (rfl | rfl | rfl | rfl) <;>
      simp [M, IsSeamPair, hW.arc_u, hft, hback hW.arc_u, hback hft]
  have hMf : ∀ z, M z → M (W.flipPoint z) := by
    rintro z (rfl | rfl | rfl | rfl) <;> simp [M, IsSeamPair, W.flipPoint_flipPoint]
  exact ⟨fun z => ⟨fun e => W.arc_arc z ▸ hMa _ e, hMa z⟩,
    fun z => ⟨fun e => W.flipPoint_flipPoint z ▸ hMf _ e, hMf z⟩,
    fun z => ⟨fun e => (W.gluePoint.injective (hMg _ e)) ▸ e, fun e => (hMg z e).symm ▸ e⟩⟩

/-- The seam pair carries no class. -/
theorem IsSeamBanded.signedCount_seamPair (hW : P.IsSeamBanded h c t W σ ι q u n)
    (ht1 : t.1 = C.rot (C.next x)) (d : Fin C.size) :
    (part (hW.isPartition_seamPair ht1)).signedCount (σ ∘ oldPoint (IsSeamPair W u (ι t))) d =
      0 := by
  have hft : W.arc (W.flipPoint u) = W.flipPoint (ι t) := by rw [hW.arc_flip_u, hW.flip_ι]
  have hback : ∀ {z y : Point W.count}, W.arc z = y → W.arc y = z := fun {z y} e =>
    e ▸ W.arc_arc z
  refine signedCount_part_eq_zero hW.isCoorientation (hW.isPartition_seamPair ht1) ?_ d
  intro y hy
  have key : ∀ {a b : Point W.count}, W.arc a = b → a.1 = b.1 → y = a ∨ y = b →
      (W.arc y).1 = y.1 := fun {a b} e e' o => by
    rcases o with rfl | rfl
    · exact (congrArg Sigma.fst e).trans e'.symm
    · exact (congrArg Sigma.fst (hback e)).trans e'
  have e₁ : u.1 = (ι t).1 := by rw [hW.fst_u, hW.fst_ι, ht1]
  have e₂ : (W.flipPoint u).1 = (W.flipPoint (ι t)).1 := by
    rw [fst_flipPoint, fst_flipPoint, e₁]
  rcases hy with o | o | o | o
  exacts [key hW.arc_u e₁ (Or.inl o), key hW.arc_u e₁ (Or.inr o), key hft e₂ (Or.inl o),
    key hft e₂ (Or.inr o)]

/-- The pair at the edge lies round the edge. -/
theorem IsSeamBanded.fst_of_pairCopy (hW : P.IsSeamBanded h c t W σ ι q u n)
    (hc1 : c.1 = C.flip x) {z : Point W.count} (hz : W.IsPairCopy q (ι c) z) :
    z.1 = C.flip x ∨ z.1 = x ∨ z.1 = C.glue x ∨ z.1 = C.flip (C.glue x) := by
  have dfq : (W.flipPoint q).1 = x := by rw [fst_flipPoint, hW.fst_q.1, C.flip_flip]
  have dfc : (W.flipPoint (ι c)).1 = x := by
    rw [hW.flip_ι, hW.fst_ι, fst_flipPoint, hc1, C.flip_flip]
  rcases hz with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact Or.inl hW.fst_q.1
  · exact Or.inl ((hW.fst_ι c).trans hc1)
  · exact Or.inr (Or.inl dfq)
  · exact Or.inr (Or.inl dfc)
  · exact Or.inr (Or.inr (Or.inl (by rw [fst_gluePoint, dfq])))
  · exact Or.inr (Or.inr (Or.inl (by rw [fst_gluePoint, dfc])))
  · exact Or.inr (Or.inr (Or.inr (by rw [fst_flipPoint, fst_gluePoint, dfq])))
  · exact Or.inr (Or.inr (Or.inr (by rw [fst_flipPoint, fst_gluePoint, dfc])))

/-- The darts at a shore corner that differ by their regions. -/
theorem _root_.NormalSurfaces.Knottedness.PatternedComplex.IsShoreCorner.seam_ne
    (h : C.IsShoreCorner x) :
    (∀ {a b : Fin C.size}, C.kind a = .lake → C.kind b = .glued → a ≠ b) ∧
    C.rot (C.next x) ≠ C.flip (C.glue x) ∧
      C.flip (C.rot (C.next x)) ≠ C.flip (C.glue x) ∧ C.flip (C.rot (C.next x)) ≠ C.flip x := by
  have k := h.kind_glue
  have hkfT : C.kind (C.flip (C.rot (C.next x))) = .lake :=
    (C.kind_eq_of_sameRegion (sameRegion_seam_next x).2.symm).trans h.lake₀
  have hlakeglued : ∀ {a b : Fin C.size}, C.kind a = .lake → C.kind b = .glued → a ≠ b :=
    fun ha hb e => by rw [e, hb] at ha; exact absurd ha (by decide)
  refine ⟨hlakeglued, ?_⟩
  refine ⟨fun e => hlakeglued hkfT k.1 ?_, fun e => hlakeglued h.kind_seam k.1 ?_,
      fun e => hlakeglued h.kind_seam h.glued (C.flip.injective e)⟩
  · rw [e, C.flip_flip]
  · exact C.flip.injective e

open Classical in
/-- Two parts without class leave the signed numbers to the rest. -/
theorem signedCount_compl_eq {U : C.Pattern} {s : Point U.count → Bool}
    {M K : Point U.count → Prop} (hN : U.IsPartition fun z => M z ∨ K z)
    (hdisj : ∀ z, M z → ¬ K z) (d : Fin C.size)
    (hM₀ : ∑ i : Fin (U.count d) with M ⟨d, i⟩, sideSign (s ⟨d, i⟩) = 0)
    (hK₀ : ∑ i : Fin (U.count d) with K ⟨d, i⟩, sideSign (s ⟨d, i⟩) = 0) :
    U.signedCount s d =
      (part hN.compl).signedCount (s ∘ oldPoint fun z => ¬ (M z ∨ K z)) d := by
  let N : Point U.count → Prop := fun z => M z ∨ K z
  refine (signedCount_eq_add hN s d).trans ?_
  have e₀ : (part hN).signedCount (s ∘ oldPoint N) d = 0 := by
    refine (signedCount_part hN s d).trans ?_
    have hK : keptNumbers (count := U.count) N d =
        keptNumbers M d ∪ keptNumbers K d := by
      ext l
      simp [keptNumbers, N]
    refine ((Finset.sum_congr hK fun _ _ => rfl).trans (Finset.sum_union
      (Finset.disjoint_left.2 fun l hl₁ hl₂ => ?_))).trans ?_
    · simp only [keptNumbers, Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
      exact hdisj _ hl₁ hl₂
    · exact (congrArg₂ (· + ·) hM₀ hK₀).trans (add_zero 0)
  exact (congrArg (· + _) e₀).trans (zero_add _)

/-- Two of the removed points lie on each of the six darts. -/
theorem IsSeamBanded.two_le_settled (hW : P.IsSeamBanded h c t W σ ι q u n)
    (hc1 : c.1 = C.flip x) (ht1 : t.1 = C.rot (C.next x)) :
    2 ≤ partCount (IsSettledPoint W u (ι t) q (ι c)) (C.rot (C.next x)) ∧
      2 ≤ partCount (IsSettledPoint W u (ι t) q (ι c)) (C.flip (C.rot (C.next x))) ∧
      2 ≤ partCount (IsSettledPoint W u (ι t) q (ι c)) (C.flip x) ∧
      2 ≤ partCount (IsSettledPoint W u (ι t) q (ι c)) x ∧
      2 ≤ partCount (IsSettledPoint W u (ι t) q (ι c)) (C.glue x) ∧
      2 ≤ partCount (IsSettledPoint W u (ι t) q (ι c)) (C.flip (C.glue x)) := by
  let N : Point W.count → Prop := IsSettledPoint W u (ι t) q (ι c)
  have dfq : (W.flipPoint q).1 = x := by rw [fst_flipPoint, hW.fst_q.1, C.flip_flip]
  have dfc : (W.flipPoint (ι c)).1 = x := by
    rw [hW.flip_ι, hW.fst_ι, fst_flipPoint, hc1, C.flip_flip]
  have hqc : q ≠ ι c := fun e => hW.ne_q c e.symm
  have two : ∀ {a b : Point W.count} {d : Fin C.size}, N a → N b → a ≠ b → a.1 = d → b.1 = d →
      2 ≤ partCount N d := fun ha hb hab e e' =>
    e ▸ two_le_partCount ha hb hab (e'.trans e.symm)
  have hut : u ≠ ι t := fun e => hW.ne_u t e.symm
  have hNT : 2 ≤ partCount N (C.rot (C.next x)) :=
    two (Or.inl (Or.inl rfl)) (Or.inl (Or.inr (Or.inl rfl))) hut hW.fst_u
      ((hW.fst_ι t).trans ht1)
  have hNfT : 2 ≤ partCount N (C.flip (C.rot (C.next x))) :=
    two (Or.inl (Or.inr (Or.inr (Or.inl rfl)))) (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      (W.flipPoint.injective.ne hut) (by rw [fst_flipPoint, hW.fst_u])
      (by rw [fst_flipPoint, hW.fst_ι, ht1])
  have hNa : 2 ≤ partCount N (C.flip x) :=
    two (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) hqc hW.fst_q.1
      ((hW.fst_ι c).trans hc1)
  have hNx : 2 ≤ partCount N x :=
    two (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (W.flipPoint.injective.ne hqc) dfq dfc
  have hge : W.gluePoint (W.flipPoint q) ≠ W.gluePoint (W.flipPoint (ι c)) :=
    W.gluePoint.injective.ne (W.flipPoint.injective.ne hqc)
  have hNe : 2 ≤ partCount N (C.glue x) :=
    two (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hge
      (by rw [fst_gluePoint, dfq]) (by rw [fst_gluePoint, dfc])
  have hNf : 2 ≤ partCount N (C.flip (C.glue x)) :=
    two (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
      (W.flipPoint.injective.ne hge) (by rw [fst_flipPoint, fst_gluePoint, dfq])
      (by rw [fst_flipPoint, fst_gluePoint, dfc])
  exact ⟨hNT, hNfT, hNa, hNx, hNe, hNf⟩

open Classical in
/-- Twelve points less than a surface grown by the disc at the corner: its rank is no higher. -/
theorem rank_compl_le (h : C.IsShoreCorner x) {V : C.Pattern} {N : Point V.count → Prop}
    (hN : V.IsPartition N) (hcount : ∀ e, V.count e = P.count e + h.disc.count e)
    (hcost : V.cost ≤ P.cost + h.disc.cost) {u₀ : Point V.count} (hu₀ : N u₀)
    (hu₀1 : u₀.1 = C.rot (C.next x)) (hNT : 2 ≤ partCount N (C.rot (C.next x)))
    (hNfT : 2 ≤ partCount N (C.flip (C.rot (C.next x)))) (hNa : 2 ≤ partCount N (C.flip x))
    (hNx : 2 ≤ partCount N x) (hNe : 2 ≤ partCount N (C.glue x))
    (hNf : 2 ≤ partCount N (C.flip (C.glue x))) :
    (part hN.compl).rank ≤ P.rank := by
  have k := h.kind_glue
  have hC := h.good
  have hxT : C.flip x ≠ C.rot (C.next x) := fun e => h.not_sameRegion
    (by rw [e]; exact (sameRegion_seam_next x).1.symm)
  have hkfT : C.kind (C.flip (C.rot (C.next x))) = .lake :=
    (C.kind_eq_of_sameRegion (sameRegion_seam_next x).2.symm).trans h.lake₀
  obtain ⟨hlakeglued, hTne⟩ := h.seam_ne
  have hsplit : ∀ e, (part hN.compl).count e + partCount N e =
      P.count e + h.disc.count e := fun e => by
    have := count_eq_add (P := V) (keep := N) e
    have := hcount e
    show partCount (count := V.count) (fun z => ¬ N z) e + partCount (count := V.count) N e = _
    omega
  refine rank_le_of_le ?_ ?_ ?_ ?_
  · have e₁ := cost_eq_add hN
    obtain ⟨e₃, e₄⟩ := h.cost_disc_le
    have hY : 2 * (if C.mark (C.rot (C.next x)) then 1 else 0 : ℤ) ≤ (part hN).cost := by
      by_cases hm : C.mark (C.rot (C.next x)) = true
      · rw [if_pos hm]
        obtain ⟨z, hz⟩ := exists_oldPoint N (p := u₀) hu₀
        have hz1 : z.1 = C.rot (C.next x) := (congrArg Sigma.fst hz).trans hu₀1
        exact hC.two_le_cost (part hN) z (hz1.symm ▸ hm) (hz1.symm ▸ h.kind_seam)
      · rw [if_neg hm]
        simpa using (part hN).cost_nonneg
    rw [← e₄] at e₃
    omega
  · refine Finset.sum_le_sum fun e he => ?_
    have := hsplit e
    have := h.count_bridge (Finset.mem_filter.1 he).2
    omega
  · have e₁ := h.count_glued_le
    have e₂ : 4 ≤ ∑ e with C.kind e = .glued, partCount N e := by
      refine le_trans ?_ (Finset.sum_le_sum_of_subset
        (s := ({x, C.glue x} : Finset (Fin C.size))) fun e he => ?_)
      · rw [Finset.sum_pair ((C.glue_ne_iff x).2 h.glued).symm]
        exact Nat.add_le_add hNx hNe
      · rcases Finset.mem_insert.1 he with rfl | he
        · simp [h.glued]
        · simp [Finset.mem_singleton.1 he, k.1]
    have e₃ : ∑ e with C.kind e = .glued, ((part hN.compl).count e + partCount N e) =
        ∑ e with C.kind e = .glued, (P.count e + h.disc.count e) :=
      Finset.sum_congr rfl fun e _ => hsplit e
    simp only [Finset.sum_add_distrib] at e₃
    omega
  · have e₁ := h.sum_count_disc_le
    have e₂ : 12 ≤ ∑ e, partCount N e := by
      refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg
        (s := ({x, C.glue x, C.rot (C.next x), C.flip (C.rot (C.next x)), C.flip x,
          C.flip (C.glue x)} : Finset (Fin C.size))) fun _ => Nat.zero_le _)
      have hgl : C.flip x ≠ C.flip (C.glue x) := fun e =>
        (C.glue_ne_iff x).2 h.glued (C.flip.injective e).symm
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
        Finset.sum_pair hgl]
      · omega
      all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      · exact ⟨hTne.2.2, hTne.2.1⟩
      · exact ⟨(C.flip_ne _).symm, hxT.symm, hTne.1⟩
      · exact ⟨(hlakeglued h.kind_seam k.1).symm, (hlakeglued hkfT k.1).symm,
          (hlakeglued h.lake₀ k.1).symm, (hlakeglued k.2.2.1 k.1).symm⟩
      · exact ⟨((C.glue_ne_iff x).2 h.glued).symm, (hlakeglued h.kind_seam h.glued).symm,
          (hlakeglued hkfT h.glued).symm, (hlakeglued h.lake₀ h.glued).symm,
          (hlakeglued k.2.2.1 h.glued).symm⟩
    have e₃ : ∑ e, ((part hN.compl).count e + partCount N e) =
        ∑ e, (P.count e + h.disc.count e) :=
      Finset.sum_congr rfl fun e _ => hsplit e
    simp only [Finset.sum_add_distrib] at e₃
    omega

/-- A point of the surface off the six at the corner is not removed. -/
theorem IsSeamBanded.not_settled_ι (hW : P.IsSeamBanded h c t W σ ι q u n)
    {T : Point W.count → Prop}
    (hTf : ∀ z, T (W.flipPoint z) ↔ T z) (hTq : T (W.gluePoint (W.flipPoint q)))
    (hTι : ∀ p, ¬ T (ι p)) {w : Point P.count} (hwc : ¬ P.IsCornerPoint c t w) :
    ¬ IsSettledPoint W u (ι t) q (ι c) (ι w) := by
  have hgι : W.gluePoint (W.flipPoint (ι c)) = ι (P.gluePoint (P.flipPoint c)) := by
    rw [hW.flip_ι, hW.glue_ι]
  have hfgι : W.flipPoint (W.gluePoint (W.flipPoint (ι c))) =
      ι (P.flipPoint (P.gluePoint (P.flipPoint c))) := by
    rw [hgι, hW.flip_ι]
  simp only [IsCornerPoint, not_or] at hwc
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆⟩ := hwc
  have hi : ∀ {p}, w ≠ p → ι w ≠ ι p := fun hne e => hne (hW.injective e)
  rintro (o | o)
  · rcases o with o | o | o | o
    · exact hW.ne_u _ o
    · exact hi w₅ o
    · have := congrArg W.flipPoint o
      rw [hW.flip_ι, W.flipPoint_flipPoint] at this
      exact hW.ne_u _ this
    · rw [hW.flip_ι] at o
      exact hi w₆ o
  · have hnf : ∀ p, ι p ≠ W.flipPoint q := fun p e => by
      have := congrArg W.flipPoint e
      rw [hW.flip_ι, W.flipPoint_flipPoint] at this
      exact hW.ne_q _ this
    have hng : ∀ p, ι p ≠ W.gluePoint (W.flipPoint q) := fun p e => hTι p (e ▸ hTq)
    have hnfg : ∀ p, ι p ≠ W.flipPoint (W.gluePoint (W.flipPoint q)) := fun p e =>
      hTι p (e ▸ (hTf _).2 hTq)
    rcases o with o | o | o | o | o | o | o | o
    · exact hW.ne_q _ o
    · exact hi w₁ o
    · exact hnf _ o
    · rw [hW.flip_ι] at o
      exact hi w₂ o
    · exact hng _ o
    · rw [hgι] at o
      exact hi w₃ o
    · exact hnfg _ o
    · rw [hfgι] at o
      exact hi w₄ o

open Classical in
/-- **Without the settled pairs the surface is least again**, and its curve at the next dart
takes up the curve of `c`. -/
theorem IsSeamBanded.exists_least (hW : P.IsSeamBanded h c t W σ ι q u n)
    (hP : P.IsLeastSurface) (hc1 : c.1 = C.flip x) (ht1 : t.1 = C.rot (C.next x)) :
    ∃ (Q : C.Pattern) (r : Point Q.count), Q.IsLeastSurface ∧ r.1 = C.next x ∧
      ∀ w, P.SameCurve c w → ¬ P.IsCornerPoint c t w →
        ∃ w', Q.SameCurve r w' ∧ w'.1 = w.1 ∧ w' ≠ r := by
  have k := h.kind_glue
  have hC := h.good
  have hxT : C.flip x ≠ C.rot (C.next x) := fun e => h.not_sameRegion
    (by rw [e]; exact (sameRegion_seam_next x).1.symm)
  have hfl : C.SameRegion (C.flip x) (C.flip (C.rot (C.next x))) :=
    (sameRegion_seam_next x).2.symm
  have hkfT : C.kind (C.flip (C.rot (C.next x))) = .lake :=
    (C.kind_eq_of_sameRegion hfl).trans h.lake₀
  have hqc : q ≠ ι c := fun e => hW.ne_q c e.symm
  have hfc : (P.flipPoint c).1 = x := by rw [fst_flipPoint, hc1, C.flip_flip]
  have dfq : (W.flipPoint q).1 = x := by rw [fst_flipPoint, hW.fst_q.1, C.flip_flip]
  have dfc : (W.flipPoint (ι c)).1 = x := by rw [hW.flip_ι, hW.fst_ι, hfc]
  have hgι : W.gluePoint (W.flipPoint (ι c)) = ι (P.gluePoint (P.flipPoint c)) := by
    rw [hW.flip_ι, hW.glue_ι]
  have hfgι : W.flipPoint (W.gluePoint (W.flipPoint (ι c))) =
      ι (P.flipPoint (P.gluePoint (P.flipPoint c))) := by
    rw [hgι, hW.flip_ι]
  obtain ⟨T, hTa, hTf, hTq, hTι⟩ := hW.exists_new
  have hnew : ∀ {z : Point W.count} {p}, T z → z ≠ ι p := fun hz e => hTι _ (e ▸ hz)
  obtain ⟨hu, hw, hs₄, hcost₄, ⟨hPr, hPr₀⟩, hinv, hcurves⟩ :=
    exists_settled_shore hC.spherical hW.isCoorientation (a₀ := q) (a₁ := ι c) hW.fst_q.2.1
      hW.fst_q.2.2 (by rw [hW.fst_ι, hc1, hW.fst_q.1]) (by rw [hW.fst_q.1]; exact h.lake₀)
      (by rw [hW.fst_q.1, C.flip_flip]; exact h.glued)
      (by rw [hW.fst_q.1, C.flip_flip]; exact k.2.2.1) hW.arc_q
      (by
        obtain ⟨p, hp⟩ := hW.arc_rim
        rw [hW.flip_ι, hp]
        intro e
        have := congrArg W.flipPoint e
        rw [hW.flip_ι, W.flipPoint_flipPoint] at this
        exact hW.ne_q _ this)
      (by
        rw [hfgι]
        intro e
        have := (hTa (ι (P.flipPoint (P.gluePoint (P.flipPoint c))))).1
          (by rw [e]; exact (hTf _).2 hTq)
        exact hTι _ this)
      hTa hTf hTq (by rw [hgι]; exact hTι _)
  set V := band hw
  -- the removed points
  let M : Point W.count → Prop := IsSeamPair W u (ι t)
  have hMd : ∀ z, M z → z.1 = C.rot (C.next x) ∨ z.1 = C.flip (C.rot (C.next x)) := fun z =>
    hW.fst_of_seamPair ht1
  have hMW : W.IsPartition M := hW.isPartition_seamPair ht1
  have hPd : ∀ z, W.IsPairCopy q (ι c) z →
      z.1 = C.flip x ∨ z.1 = x ∨ z.1 = C.glue x ∨ z.1 = C.flip (C.glue x) := fun z =>
    hW.fst_of_pairCopy hc1
  obtain ⟨hlakeglued, hTne⟩ := h.seam_ne
  have hdisj : ∀ z, M z → ¬ W.IsPairCopy q (ι c) z := by
    intro z hz hz'
    rcases hMd z hz with o | o <;> rcases hPd z hz' with e | e | e | e <;>
      have e' := o.symm.trans e
    exacts [hxT e'.symm, hlakeglued h.kind_seam h.glued e', hlakeglued h.kind_seam k.1 e',
      hTne.1 e', hTne.2.2 e', hlakeglued hkfT h.glued e', hlakeglued hkfT k.1 e', hTne.2.1 e']
  have hnotg : ∀ z, M z → z.1 ≠ C.glue x := fun z hz e => by
    rcases hMd z hz with o | o
    exacts [hlakeglued h.kind_seam k.1 (o.symm.trans e), hlakeglued hkfT k.1 (o.symm.trans e)]
  have hMV : V.IsPartition M := by
    refine ⟨hinv M hMW.arc hMW.flip (iff_of_false (fun e => ?_) fun e => ?_), hMW.flip, hMW.glue⟩
    · exact hnotg _ e (by rw [fst_gluePoint, dfc])
    · exact hnotg _ e (by rw [fst_gluePoint, dfq])
  let N : Point W.count → Prop := IsSettledPoint W u (ι t) q (ι c)
  have hN : V.IsPartition N := ⟨fun z => or_congr (hMV.arc z) (hPr.arc z),
    fun z => or_congr (hMV.flip z) (hPr.flip z), fun z => or_congr (hMV.glue z) (hPr.glue z)⟩
  -- the new surface
  have hsQ := hs₄.part hN.compl
  have hnQ : ¬ C.IsNull ((part hN.compl).signedCount (σ ∘ oldPoint fun z => ¬ N z)) := by
    intro e
    refine hW.notNull ?_
    have he : ∀ d, V.signedCount σ d =
        (part hN.compl).signedCount (σ ∘ oldPoint fun z => ¬ N z) d := fun d =>
      signedCount_compl_eq (U := V) (M := M) (K := W.IsPairCopy q (ι c)) hN hdisj d
        ((signedCount_part hMW σ d).symm.trans (hW.signedCount_seamPair ht1 d))
        ((signedCount_part hPr σ d).symm.trans (hPr₀ d))
    rw [show W.signedCount σ = V.signedCount σ from rfl, funext he]
    exact e
  obtain ⟨hNT, hNfT, hNa, hNx, hNe, hNf⟩ := hW.two_le_settled hc1 ht1
  have hQle : (part hN.compl).rank ≤ P.rank := rank_compl_le (V := V) h hN hW.count_eq
    (hcost₄.trans hW.cost_le) (u₀ := u) (Or.inl (Or.inl rfl)) hW.fst_u hNT hNfT hNa hNx hNe hNf
  have hQ : (part hN.compl).IsLeastSurface :=
    ⟨⟨_, hsQ, hnQ⟩, fun R s' hs' hn' => hQle.trans (hP.2 R s' hs' hn')⟩
  have hnN : ¬ N n := by
    have hx₁ := h.glued_next
    rintro (o | o)
    · rcases hMd n o with e | e <;> rw [hW.fst_n] at e
      exacts [hlakeglued h.kind_seam hx₁ e.symm, hlakeglued hkfT hx₁ e.symm]
    · rcases hPd n o with e | e | e | e <;> rw [hW.fst_n] at e
      exacts [hlakeglued h.lake₀ hx₁ e.symm, h.next_ne e,
        (h.not_sameRegion_glue (sameRegion_iterate_next 1 x)).1 e,
        hlakeglued k.2.2.1 hx₁ e.symm]
  obtain ⟨r, hr⟩ := exists_oldPoint (fun z => ¬ N z) (p := n) hnN
  refine ⟨part hN.compl, r, hQ, (congrArg Sigma.fst hr).trans hW.fst_n, fun w hw hwc => ?_⟩
  have hwN : ¬ N (ι w) := hW.not_settled_ι hTf hTq hTι hwc
  simp only [IsCornerPoint, not_or] at hwc
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆⟩ := hwc
  obtain ⟨w', hw'⟩ := exists_oldPoint (fun z => ¬ N z) (p := ι w) hwN
  exact ⟨w', (sameCurve_part_iff hN.compl).2 ((congrArg₂ V.SameCurve hr hw').mpr
    (hcurves _ _ (fun e => hnN (Or.inr e)) (fun e => hwN (Or.inr e))
      (hW.sameCurve w hw w₅ w₆))), (congrArg Sigma.fst hw').trans (hW.fst_ι w),
    fun e => hW.ne_n w ((hw'.symm.trans (congrArg _ e)).trans hr)⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
