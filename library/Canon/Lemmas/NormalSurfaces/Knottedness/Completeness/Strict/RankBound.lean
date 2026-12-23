/-
The ranks of the pieces through the purge of a cut.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.LeafList
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.RankedChildren
import Canon.Lemmas.NormalSurfaces.Knottedness.GoodStage
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# The ranks of the pieces through a step

A piece after the purge of a cut is a child of a piece or of a plated prism, a cell from the core
or a plate that receives from the core.  The children of one prism rank no higher together than it,
a plated prism is no larger than the core, and the other two are as few as the darts from the core.
So in one step the ranks gain less than a unit that is polynomial in the potential.

## Main definitions

* `PatternedComplex.rankUnit`: the unit.

## Main results

* `PatternedComplex.IsPlatedCell.pieceRank_le`.
* `PatternedComplex.HasRankedOrigins.pieceRanks_le`.
* `PatternedComplex.Pattern.IsLeafList.pieceRanks_lt`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Finset

open scoped Classical

/-- More than the ranks of pieces can gain in one step from a stage of potential at most `b`. -/
noncomputable def rankUnit : Polynomial ℕ :=
  Polynomial.C (40000000 * (120 * potentialBase + 1) ^ 3) * (Polynomial.X + 1) ^ 3

variable {C C' : PatternedComplex}

/-- The rank of a piece is quadratic in its weight. -/
theorem pieceRank_le_of_weight_le {d : Fin C.size} {n : ℕ} (hw : weight (cellDarts d) ≤ n) :
    C.pieceRank d ≤ 600 * (n + 1) ^ 2 := by
  have h₁ : (bridgeDarts (cellDarts d)).card ≤ weight (cellDarts d) :=
    (card_filter_le _ _).trans (card_le_weight (cellDarts d)).1
  have h₂ := C.card_countedDarts_le d
  have h₃ : chordExcess d ≤ 4 * n := by
    simp only [chordExcess]
    omega
  have h₄ : chordExcess d ^ 2 ≤ (4 * n) ^ 2 := Nat.pow_le_pow_left h₃ 2
  simp only [pieceRank]
  ring_nf at h₄ ⊢
  omega

/-- **A plated cell ranks low**: its weight is linear in the darts of the core. -/
theorem IsPlatedCell.pieceRank_le {d : Fin C.size} (h : C.IsPlatedCell d) :
    C.pieceRank d ≤
      600 * (3 * ({x | C.IsCore x} : Finset (Fin C.size)).card + 13) ^ 2 := by
  have hg : ({x ∈ cellDarts d | C.kind x = .glued} : Finset _).card ≤
      ({x | C.IsCore x} : Finset (Fin C.size)).card :=
    card_le_card_of_injOn C.glue (fun x hx => by
      obtain ⟨hx, hk⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_univ _, h.glue_core x (mem_cellDarts.1 hx) hk⟩)
      C.glue.injective.injOn
  exact pieceRank_le_of_weight_le (h.weight_le.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left 3 hg) 12))

variable {P : C.Pattern}

namespace HasRankedOrigins

variable {rs : List (C.cut P).CapRecord}
  {φ : Fin C'.size → Fin (C.cut P).size ⊕ (C.cut P).CapRecord}
  (h : HasRankedOrigins (P.bundleVerticals P.parallelGaps) rs φ)
  (hrecv : ∀ r ∈ rs, (∀ o ∈ r.out,
      (C.cut P).glue o ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) ∨
    ∀ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).keptDarts rs ∧
      (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
      (C.IsCore (P.origin ((cutEquiv P).symm ((C.cut P).glue o))) ∨
        (r.out.length = 1 ∧
          24 ≤ weight (cellDarts (P.origin ((cutEquiv P).symm ((C.cut P).glue o)))))))
  (hP : P.IsNormal) (hC : C.IsSpherical) (hV : C.IsVertexCapped) (hB : C.IsBridgeless)
  (hsep : C.HasSeparateCaps)
  (hrs : (C.cut P).IsCollapseList (P.bundleVerticals P.parallelGaps) rs)
  (hend : ∀ e, P.IsEndLake e → cutEquiv P (.seg ⟨e, 0⟩) ∉ (C.cut P).keptDarts rs)
include h hrecv hP hC hV hB hsep hrs hend

/-- The children of plated prisms rank no more than a multiple of the darts at the core. -/
theorem sum_platedChildren_le {M : ℕ} (hN : ({x | C.IsCore x} : Finset (Fin C.size)).card ≤ M) :
    ∑ e ∈ {e ∈ C'.cellReps C'.IsRankedPiece | ∃ d, C.IsPlatedCell d ∧ IsRankedChild φ d e},
      C'.pieceRank e ≤ M * (600 * (12 * (M + 2) + 121) ^ 2) := by
  set B := 600 * (12 * (M + 2) + 121) ^ 2
  set S := C'.cellReps C'.IsRankedPiece
  set SP := {e ∈ S | ∃ d, C.IsPlatedCell d ∧ IsRankedChild φ d e}
  have hS : ∀ e ∈ S, C'.IsRankedPiece e := fun e he => (mem_filter.1 he).2.1
  set Q := {d ∈ C.cellReps C.IsPlatedCell | ∃ x, C.cellSetoid d x ∧ C.kind x = .glued}
  have hQ : Q.card ≤ M := (card_le_card_of_forall_subsingleton
    (fun d z => ∃ x, C.cellSetoid d x ∧ C.glue x = z) (fun d hd => by
      obtain ⟨hd, x, hx, hk⟩ := mem_filter.1 hd
      exact ⟨_, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hd).2.1.glue_core x hx hk⟩, x, hx, rfl⟩)
    (by
      rintro z - a ⟨ha, x, hx, rfl⟩ a' ⟨ha', x', hx', hxx⟩
      obtain rfl := C.glue.injective hxx
      exact eq_of_mem_cellReps (mem_filter.1 ha).1 (mem_filter.1 ha').1
        (Setoid.trans' _ hx (Setoid.symm' _ hx')))).trans hN
  have hsub : SP ⊆ Q.biUnion fun d => {e ∈ S | IsRankedChild φ d e} := fun e he => by
    obtain ⟨heS, d, hd, hde⟩ := mem_filter.1 he
    obtain ⟨d', hd', hdd'⟩ := exists_mem_cellReps (fun _ _ => IsPlatedCell.congr) hd
    obtain ⟨u, hu, hdu⟩ := hde
    have hdu' := Setoid.trans' _ (Setoid.symm' _ hdd') hdu
    obtain ⟨-, -, x, -, hex, -, hx, -⟩ := hS e heS
    obtain ⟨w, hwx, huw⟩ := h.exists_origin hu hex
    exact mem_biUnion.2 ⟨d', mem_filter.2 ⟨hd', _, Setoid.trans' _ hdu'
      (cellSetoid_origin_of_cut huw), kind_origin_of_glued (h.kind x w hwx hx.1)⟩,
      mem_filter.2 ⟨heS, u, hu, hdu'⟩⟩
  refine (sum_le_sum_of_subset hsub).trans (le_trans ?_ (Nat.mul_le_mul_right B hQ))
  rw [← smul_eq_mul, ← sum_const]
  refine le_trans (le_of_eq (sum_biUnion fun a ha b hb hab => disjoint_left.2
    fun e he he' => hab ?_)) (sum_le_sum fun d hd => ?_)
  · obtain ⟨-, u, hu, hau⟩ := mem_filter.1 he
    obtain ⟨-, v, hv, hbv⟩ := mem_filter.1 he'
    obtain rfl := Sum.inl.inj (hu.symm.trans hv)
    exact eq_of_mem_cellReps (mem_filter.1 (mem_coe.1 ha)).1 (mem_filter.1 (mem_coe.1 hb)).1
      (Setoid.trans' _ hau (Setoid.symm' _ hbv))
  · have hp := (mem_filter.1 (mem_filter.1 hd).1).2.1
    refine (h.sum_pieceRank_le_and hrecv hP hC hV hB hsep hrs hend hp.not_core).1.trans
      (hp.pieceRank_le.trans ?_)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)

/-- **The ranks gain no more than a multiple of the darts at the core and from it**: with `M` a
bound on both. -/
theorem pieceRanks_le (hw : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120) {M : ℕ}
    (hK : (coreOriginDarts (fun e => P.origin ((cutEquiv P).symm e))
      (P.bundleVerticals P.parallelGaps)).card ≤ M)
    (hN : ({x | C.IsCore x} : Finset (Fin C.size)).card ≤ M) :
    C'.pieceRanks ≤ C.pieceRanks + 3 * (M * (600 * (12 * (M + 2) + 121) ^ 2)) := by
  set K := coreOriginDarts (fun e => P.origin ((cutEquiv P).symm e))
    (P.bundleVerticals P.parallelGaps) with hKdef
  set B := 600 * (12 * (M + 2) + 121) ^ 2 with hBdef
  set S := C'.cellReps C'.IsRankedPiece
  set SR := {e ∈ S | ∃ d, C.IsRankedPiece d ∧ IsRankedChild φ d e}
  set SP := {e ∈ S | ∃ d, C.IsPlatedCell d ∧ IsRankedChild φ d e}
  set SC := {e ∈ S | ∃ u, φ e = .inl u ∧ C.IsCore (P.origin ((cutEquiv P).symm u))}
  set SL := {e ∈ S | ∃ r, φ e = .inr r}
  have hS : ∀ e ∈ S, C'.IsRankedPiece e := fun e he => (mem_filter.1 he).2.1
  have hunion : ∀ s t : Finset (Fin C'.size), ∑ e ∈ s ∪ t, C'.pieceRank e ≤
      ∑ e ∈ s, C'.pieceRank e + ∑ e ∈ t, C'.pieceRank e := fun s t =>
    (Nat.le_add_right _ _).trans_eq sum_union_inter
  have hsplit : C'.pieceRanks ≤ ((∑ e ∈ SR, C'.pieceRank e + ∑ e ∈ SP, C'.pieceRank e) +
      ∑ e ∈ SC, C'.pieceRank e) + ∑ e ∈ SL, C'.pieceRank e := by
    refine (sum_le_sum_of_subset fun e he => ?_).trans ((hunion ((SR ∪ SP) ∪ SC) SL).trans
      (Nat.add_le_add_right ((hunion (SR ∪ SP) SC).trans
        (Nat.add_le_add_right (hunion SR SP) _)) _))
    simp only [mem_union, SR, SP, SC, SL, mem_filter]
    rcases hφ : φ e with u | r
    · by_cases hc : C.IsCore (P.origin ((cutEquiv P).symm u))
      · exact Or.inl (Or.inr ⟨he, u, rfl, hc⟩)
      · have hchild : IsRankedChild φ (P.origin ((cutEquiv P).symm u)) e :=
          ⟨u, hφ, Setoid.refl' _ _⟩
        rcases h.isRankedPiece_or_isPlatedCell hrecv hP hC hV hB hc hchild (hS e he) with hd | hd
        exacts [Or.inl (Or.inl (Or.inl ⟨he, _, hd, hchild⟩)),
          Or.inl (Or.inl (Or.inr ⟨he, _, hd, hchild⟩))]
    · exact Or.inr ⟨he, r, rfl⟩
  -- the children of pieces
  have hR : ∑ e ∈ SR, C'.pieceRank e ≤ C.pieceRanks :=
    (h.sum_pieceRanks_le_and hrecv hP hC hV hB hsep hrs hend).1
  -- the children of plated prisms
  have hPl : ∑ e ∈ SP, C'.pieceRank e ≤ M * B :=
    h.sum_platedChildren_le hrecv hP hC hV hB hsep hrs hend hN
  -- the cells from the core
  have hCo : ∑ e ∈ SC, C'.pieceRank e ≤ M * B := by
    refine le_trans (sum_le_card_nsmul _ _ B fun e he => ?_) ?_
    · obtain ⟨-, u, hu, hc⟩ := mem_filter.1 he
      obtain ⟨w, rfl⟩ := (cutEquiv P).surjective u
      rw [Equiv.symm_apply_apply] at hc
      exact (pieceRank_le_of_weight_le (n := 120) ((h.weight_le e _ hu).trans
        ((hP.weight_cut_le hC hV hB (hw _ hc)).trans (hw _ hc)))).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
    · rw [smul_eq_mul]
      refine Nat.mul_le_mul_right _ ((card_le_card_of_forall_subsingleton
        (fun e u => φ e = .inl u) (fun e he => ?_) ?_).trans hK)
      · obtain ⟨-, u, hu, hc⟩ := mem_filter.1 he
        exact ⟨u, mem_filter.2 ⟨mem_univ _, hc, (h.kept e u hu).2⟩, hu⟩
      · rintro u - a ⟨ha, hau⟩ a' ⟨ha', hau'⟩
        exact eq_of_mem_cellReps (mem_filter.1 ha).1 (mem_filter.1 ha').1
          ((h.cell_old a a' u u hau hau').2 (Setoid.refl' _ _))
  -- the plates
  have hL : ∑ e ∈ SL, C'.pieceRank e ≤ M * B := by
    have hcore : ∀ e ∈ SL, ∀ r, φ e = .inr r →
        r ∈ rs ∧ r.out ≠ [] ∧ ∀ o ∈ r.out, (C.cut P).glue o ∈ K := fun e he r hr => by
      obtain ⟨hmem, -, hout⟩ := h.plate e r hr
      obtain ⟨x, y, hx, hy, hkx, hky, hne⟩ :=
        (hS e (mem_filter.1 he).1).hasTwoGluedRegions
      have hrx := h.plate_congr e x r hr hx
      obtain ⟨u, -, o₀, ho₀, -⟩ := h.exists_glue_plate hrx hkx
      have hlen : r.out.length ≠ 1 := fun hl => hne (h.sameRegion_of_plate hrx hl hkx hky
        (Setoid.trans' _ (Setoid.symm' _ hx) hy))
      refine ⟨hmem, List.ne_nil_of_mem ho₀, fun o ho => ?_⟩
      obtain ⟨-, hp, hc⟩ :=
        (hrecv r hmem).resolve_left (fun hall => hout o ho (hall o ho)) o ho
      exact mem_filter.2 ⟨mem_univ _, hc.resolve_right fun h1 => hlen h1.1, hp⟩
    refine le_trans (sum_le_card_nsmul _ _ B fun e he => ?_) ?_
    · obtain ⟨r, hr⟩ := (mem_filter.1 he).2
      obtain ⟨hmem, -, hall⟩ := hcore e he r hr
      have hlen : r.out.length ≤ M := by
        rw [← List.toFinset_card_of_nodup (hrs.collapsible r hmem).nodup_out]
        exact le_trans (card_le_card_of_injOn (C.cut P).glue
          (fun o ho => hall o (List.mem_toFinset.1 ho)) (C.cut P).glue.injective.injOn) hK
      exact (pieceRank_le_of_weight_le ((h.plate_weight e r hr).1.trans
        (Nat.mul_le_mul_left 12 (show r.out.length + 1 ≤ M + 2 by omega)))).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
    · rw [smul_eq_mul]
      refine Nat.mul_le_mul_right _ ((card_le_card_of_forall_subsingleton
        (fun e u => ∃ r, φ e = .inr r ∧ ∃ o ∈ r.out, (C.cut P).glue o = u) (fun e he => ?_)
        ?_).trans hK)
      · obtain ⟨r, hr⟩ := (mem_filter.1 he).2
        obtain ⟨-, hne, hall⟩ := hcore e he r hr
        exact ⟨_, hall _ (List.head_mem hne), r, hr, _, List.head_mem hne, rfl⟩
      · rintro u - a ⟨ha, r, hr, o, ho, rfl⟩ a' ⟨ha', r', hr', o', ho', hoo⟩
        obtain rfl := (C.cut P).glue.injective hoo
        have hrr : r = r' := by
          by_contra hne
          have : Std.Symm fun r s : (C.cut P).CapRecord => Disjoint r.node s.node :=
            ⟨fun _ _ h => h.symm⟩
          exact disjoint_left.1 (hrs.disjoint.forall (h.plate a r hr).1 (h.plate a' r' hr').1 hne)
            (hrs.out_mem r (h.plate a r hr).1 _ ho).1 (hrs.out_mem r' (h.plate a' r' hr').1 _ ho').1
        subst hrr
        exact eq_of_mem_cellReps (mem_filter.1 ha).1 (mem_filter.1 ha').1
          (h.cell_plate a a' r hr hr')
  omega

end HasRankedOrigins

/-- **The ranks of the pieces gain less than a unit**, through the purge of a cut of a good
stage. -/
theorem Pattern.IsNormal.pieceRanks_lt_of_isPurgedBy (hP : P.IsNormal) (hG : C.IsGoodStage)
    (hw : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120) {b : ℕ} (hμ : C.stagePotential ≤ b)
    {rs : List (C.cut P).CapRecord}
    (hpurge : (C.cut P).IsPurgedBy (P.bundleVerticals P.parallelGaps) rs C')
    (hend : ∀ e, P.IsEndLake e → cutEquiv P (.seg ⟨e, 0⟩) ∉ (C.cut P).keptDarts rs)
    (hrecv : ∀ r ∈ rs, (∀ o ∈ r.out,
        (C.cut P).glue o ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) ∨
      ∀ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).keptDarts rs ∧
        (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
        (C.IsCore (P.origin ((cutEquiv P).symm ((C.cut P).glue o))) ∨
          (r.out.length = 1 ∧
            24 ≤ weight (cellDarts (P.origin ((cutEquiv P).symm ((C.cut P).glue o))))))) :
    C'.pieceRanks < C.pieceRanks + rankUnit.eval b := by
  obtain ⟨φ, hφ⟩ := hpurge.exists_rankedOrigins (hG.spherical.cut P) (hG.steady.cut P)
    (hG.separateCaps.cut hG.steady P) (marksOnSeams_cut hG.marksOnSeams P)
    (hG.closedMarks.cut hG.separateCaps hG.steady P)
  obtain ⟨-, hrs, -⟩ := hpurge
  set M := 120 * (potentialBase * b) with hM
  have hle := hφ.pieceRanks_le hrecv hP hG.spherical hG.capped hG.bridgeless hG.separateCaps hrs
    hend hw (M := M) ((hP.card_coreChildren_le hG.spherical hG.capped hG.bridgeless hw).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hμ)))
    ((card_coreDarts_le hw).trans (Nat.mul_le_mul_left _ (hμ.trans
      (Nat.le_mul_of_pos_left _ ((Nat.le_succ 1).trans two_le_potentialBase)))))
  have h₁ : M + 1 ≤ (120 * potentialBase + 1) * (b + 1) := by
    simp only [M]
    ring_nf
    omega
  have h₂ := Nat.mul_le_mul_left 40000000 (Nat.pow_le_pow_left h₁ 3)
  refine lt_of_le_of_lt hle (Nat.add_lt_add_left ?_ _)
  simp only [rankUnit, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  refine lt_of_lt_of_le ?_ (h₂.trans_eq (by rw [mul_pow, mul_assoc]))
  ring_nf
  omega

/-- **The ranks of the pieces through the purge along a leaf list.** -/
theorem Pattern.IsLeafList.pieceRanks_lt
    {hset : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)}
    {es rs : List (C.cut P).CapRecord} (hl : IsLeafList hset es rs)
    (hG : C.IsGoodStage) (hP : P.IsNormal) (hw : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120)
    {b : ℕ} (hμ : C.stagePotential ≤ b)
    (hpurge : (C.cut P).IsPurgedBy (P.bundleVerticals P.parallelGaps) rs C')
    (hend : ∀ e, P.IsEndLake e → cutEquiv P (.seg ⟨e, 0⟩) ∉ (C.cut P).keptDarts es)
    (harc : ∀ r ∈ es, ∀ o ∈ r.out,
      (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
      ∃ q, cutEquiv P (.along q) = o ∨
        cutEquiv P (.along q) = (C.cut P).next ((C.cut P).next o)) :
    C'.pieceRanks < C.pieceRanks + rankUnit.eval b := by
  have hend' : ∀ e, P.IsEndLake e → cutEquiv P (.seg ⟨e, 0⟩) ∉ (C.cut P).keptDarts rs := by
    intro e he hk
    refine hend e he ?_
    simp only [keptDarts, mem_filter, mem_univ, true_and] at hk ⊢
    exact fun r hr => hk r (hl.subset hr)
  exact hP.pieceRanks_lt_of_isPurgedBy hG hw hμ hpurge hend'
    (hP.receivers_of_isLeafList hG.spherical hG.capped hG.bridgeless hG.steady hl hend' harc)

end NormalSurfaces.Knottedness.PatternedComplex
