/-
Pieces of which only the traces on the boundary are known to be disjoint.
-/
import Canon.Lemmas.NormalSurface.Gluing.Realisation

/-!
# Pieces with disjoint traces

Pieces of compatible numbers whose traces on the boundary of the tetrahedron do not meet have the
traces of disjoint pieces: the flat models are carried onto them by moving first the edges, then
the faces.

## Main results

* `NormalSurfaces.exists_disjoint_pieces_of_traces`: the disjoint pieces.
-/

open Set NormalSurface TetrahedralGluing

namespace NormalSurfaces

/-- The boundary of the tetrahedron meets a set in its parts in the four faces. -/
theorem inter_simplexBoundary_eq_iUnion (W : Set (stdSimplex ℝ (Fin 4))) :
    W ∩ simplexBoundary = ⋃ a, W ∩ faceSet a := by
  ext y
  simp [simplexBoundary, faceSet]

/-- An edge lies on the boundary. -/
theorem edgeOf_subset_simplexBoundary (b c : Fin 4) : edgeOf b c ⊆ simplexBoundary := fun _ hy => by
  obtain ⟨i, hib, hic⟩ := (by decide : ∀ b c : Fin 4, ∃ i, i ≠ b ∧ i ≠ c) b c
  exact ⟨i, hy i hib hic⟩

/-- Pieces with the same trace on the boundary have the same type. -/
theorem eq_of_trace_eq {k l : Fin 10} {D E : Set (stdSimplex ℝ (Fin 4))} (hD : IsPieceOfType k D)
    (hE : IsPieceOfType l E) (h : D ∩ simplexBoundary = E ∩ simplexBoundary) : k = l := by
  refine (by decide : ∀ k l : Fin 10, (∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    arcNumber k a b + arcNumber k a c = arcNumber l a b + arcNumber l a c) → k = l) k l
    fun a b c hab hac hbc => ?_
  have h1 := encard_inter_edgeOf hD hab hac hbc
  rw [← inter_eq_self_of_subset_right (edgeOf_subset_simplexBoundary b c), ← inter_assoc, h,
    inter_assoc, inter_eq_self_of_subset_right (edgeOf_subset_simplexBoundary b c),
    encard_inter_edgeOf hE hab hac hbc] at h1
  exact_mod_cast h1.symm

/-- Pieces with one union of traces have the same traces, type by type. -/
theorem exists_equiv_trace_eq {ι κ : Type*} [Finite ι] [Finite κ]
    {D : ι → Set (stdSimplex ℝ (Fin 4))} {E : κ → Set (stdSimplex ℝ (Fin 4))}
    {k : ι → Fin 10} {l : κ → Fin 10} (hD : ∀ p, IsPieceOfType (k p) (D p))
    (hE : ∀ q, IsPieceOfType (l q) (E q))
    (hd : Pairwise fun p q => Disjoint (D p ∩ simplexBoundary) (D q ∩ simplexBoundary))
    (he : Pairwise fun p q => Disjoint (E p ∩ simplexBoundary) (E q ∩ simplexBoundary))
    (h : (⋃ p, D p ∩ simplexBoundary) = ⋃ q, E q ∩ simplexBoundary) :
    ∃ σ : ι ≃ κ, ∀ p, l (σ p) = k p ∧ E (σ p) ∩ simplexBoundary = D p ∩ simplexBoundary := by
  have hcl : IsClosed simplexBoundary := by
    rw [show simplexBoundary = ⋃ a, faceSet a by ext y; simp [simplexBoundary, faceSet]]
    exact isClosed_iUnion_of_finite fun a =>
      isClosed_eq ((continuous_apply a).comp continuous_subtype_val) continuous_const
  have hcomp : ∀ {m : Fin 10} {Q : Set (stdSimplex ℝ (Fin 4))}, IsPieceOfType m Q →
      IsCompact (Q ∩ simplexBoundary) ∧ IsConnected (Q ∩ simplexBoundary) := fun {m Q} hQ => by
    refine ⟨?_, isConnected_inter_simplexBoundary (isNormalDisc_or_isOctagon hQ)⟩
    obtain ⟨A, B, hcut, -, -⟩ :=
      (isNormalDisc_or_isOctagon hQ).elim IsNormalDisc.isGoodCut IsOctagon.isGoodCut
    exact hcut.disc.isCompact.inter_right hcl
  obtain ⟨σ, hσ⟩ := exists_equiv_image_eq (f := id) (fun p => (hcomp (hD p)).1)
    (fun p => (hcomp (hD p)).2) (fun q => (hcomp (hE q)).1) (fun q => (hcomp (hE q)).2) hd he
    continuousOn_id (injOn_id _) (by rwa [image_id])
  refine ⟨σ, fun p => ?_⟩
  have hp := hσ p
  rw [image_id] at hp
  exact ⟨(eq_of_trace_eq (hD p) (hE _) hp).symm, hp.symm⟩

variable {τ : Type} {x : τ × Fin 10 → ℕ} {t : τ}
  {D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4))}

/-- Pieces with disjoint traces leave a layout of arcs in each face. -/
theorem exists_isArcLayout_traces (hD : ∀ p, IsPieceOfType p.1 (D p))
    (hd : Pairwise fun p q => Disjoint (D p ∩ simplexBoundary) (D q ∩ simplexBoundary))
    (a : Fin 4) :
    ∃ L, IsArcLayout a (fun b => arcSum x (t, a) b) L ∧
      layoutUnion (fun b => arcSum x (t, a) b) L = (⋃ p, D p) ∩ faceSet a := by
  classical
  choose A hA hA0 hAd hAu using fun p => (hD p).exists_trace a
  have hsub : ∀ p b, A p b ⊆ D p ∩ simplexBoundary := fun p b y hy =>
    have h := (hAu p).superset (mem_iUnion.2 ⟨b, hy⟩)
    ⟨h.1, a, h.2⟩
  obtain ⟨L, hL, hLu, -⟩ := exists_isArcLayout (a := a) (n := fun b => arcSum x (t, a) b)
    (ι := {q : (Σ k : Fin 10, Fin (x (t, k))) × Fin 4 // arcNumber q.1.1 a q.2 = 1})
    (fun q => q.1.2) (fun q => A q.1.1 q.1.2) (fun q => hA _ _ q.2)
    (fun q r hqr => by
      dsimp only
      by_cases he : q.1.1 = r.1.1
      · rw [← he]
        exact hAd _ fun hb => hqr (Subtype.ext (Prod.ext he hb))
      · exact (hd he).mono (hsub _ _) (hsub _ _))
    (fun b => by
      rw [← Nat.card_coe_set_eq, Nat.card_congr (β := {p : Σ k : Fin 10, Fin (x (t, k)) //
        arcNumber p.1 a b = 1}) ⟨fun q => ⟨q.1.1.1, by
            have h : q.1.1.2 = b := q.2
            have hq := q.1.2
            rwa [h] at hq⟩, fun p => ⟨⟨(p.1, b), p.2⟩, rfl⟩,
          fun ⟨⟨⟨p, c⟩, hq⟩, hc⟩ => by subst hc; rfl, fun _ => rfl⟩,
        Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma,
        arcSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (arcNumber_le_one k a b) with h | h <;> simp [h])
  refine ⟨L, hL, hLu.trans ?_⟩
  rw [iUnion_inter]
  simp only [hAu]
  ext y
  simp only [mem_iUnion, Subtype.exists, exists_prop, Prod.exists]
  refine ⟨fun ⟨p, b, _, hy⟩ => ⟨p, b, hy⟩, fun ⟨p, b, hy⟩ => ⟨p, b, ?_, hy⟩⟩
  by_contra hb
  rw [hA0 p b hb] at hy
  exact hy

/-- **Disjoint pieces with the traces of pieces that only on the boundary miss one another.** -/
theorem exists_disjoint_pieces_of_traces (hc : IsCompatible x)
    (hoct : ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1) (hD : ∀ p, IsPieceOfType p.1 (D p))
    (hd : Pairwise fun p q => Disjoint (D p ∩ simplexBoundary) (D q ∩ simplexBoundary)) :
    ∃ D' : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
      (∀ p, IsPieceOfType p.1 (D' p)) ∧ Pairwise (fun p q => Disjoint (D' p) (D' q)) ∧
        (⋃ p, D' p ∩ simplexBoundary) = ⋃ p, D p ∩ simplexBoundary := by
  classical
  obtain ⟨E, hE, hEd, -⟩ := exists_layered_pieces hc t hoct
  set Z := ⋃ p, E p with hZ
  set W := ⋃ p, D p with hW
  choose L hL hLu using exists_isArcLayout_pieces hE hEd
  choose M hM hMu using exists_isArcLayout_traces hD hd
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set e := skeletonMap Z W 1 with he
  have hec : ∀ a, ContinuousOn e (faceBoundary a) := fun a =>
    (continuousOn_skeletonMap Z W a).comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => ⟨hone, hy⟩
  have hez : ∀ a, ∀ y ∈ faceBoundary a, ∀ i,
      (e y : Fin 4 → ℝ) i = 0 ↔ (y : Fin 4 → ℝ) i = 0 := by
    intro a y hy i
    obtain ⟨b, c, -, -, hbc, hye⟩ := exists_edge_of_mem_faceBoundary hy
    exact skeletonMap_eq_zero_iff _ _ hbc hone hye i
  have hface : ∀ a, ∃ ψ, IsFaceMap a ψ ∧ EqOn ψ e (faceBoundary a) ∧
      ψ '' (Z ∩ faceSet a) = W ∩ faceSet a := fun a => by
    have hedge : ∀ b c, b ≠ a → c ≠ a → c ≠ b →
        e '' (layoutUnion (fun d => arcSum x (t, a) d) (L a) ∩ edgeOf b c) =
          layoutUnion (fun d => arcSum x (t, a) d) (M a) ∩ edgeOf b c := by
      intro b c hba hca hcb
      have h1 := (hL a).encard_inter_edgeOf hba hca hcb
      have h2 := (hM a).encard_inter_edgeOf hba hca hcb
      rw [hLu, inter_assoc, inter_eq_self_of_subset_right (edgeOf_subset_faceSet hba hca)] at h1 ⊢
      rw [hMu, inter_assoc, inter_eq_self_of_subset_right (edgeOf_subset_faceSet hba hca)] at h2 ⊢
      exact image_skeletonMap_one _ _ hcb.symm (cornerPoint_notMem_iUnion hE)
        (cornerPoint_notMem_iUnion hD) (finite_of_encard_eq_coe h1) (h1.trans h2.symm)
    obtain ⟨ψ, hψ, hψe, hψL⟩ := (hL a).exists_isFaceMap (hM a) (hec a)
      (bijOn_skeletonMap_faceBoundary _ _ hone a) (hez a)
      fun b i hi => (hL a).image_eq_of_boundary (hM a) hedge
        (fun b' c' _ _ hcb y hy z hz => skeletonMap_lt _ _ hcb.symm hone hy hz) hi
    refine ⟨ψ, hψ, hψe, ?_⟩
    rw [← hLu, ← hMu, layoutUnion, layoutUnion]
    simp only [image_iUnion]
    exact iUnion_congr fun b => iUnion_congr fun i => iUnion_congr fun hi => hψL b i hi
  choose ψ hψ hψe hψZ using hface
  obtain ⟨b, hbΨ, hbbij, hbz⟩ := exists_boundaryFamily (K := Unit) (e := fun _ => e)
    (Φ := fun a _ => ψ a) fun a => ⟨fun _ => hψ a,
      (hψ a).continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2, fun _ => hψe a⟩
  obtain ⟨H, hH, -⟩ := exists_homeomorph_extend (ι := Empty)
    (D := fun i => i.elim) (D' := fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    (fun i => i.elim) (fun i => i.elim) (g := fun y => b ((), y))
    ((b.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn) (hbbij ())
    fun i => i.elim
  have hHf : IsFacePreserving H := fun y i => by
    by_cases hy : y ∈ simplexBoundary
    · rw [hH hy]
      exact hbz () y hy i
    · refine ⟨fun h0 => absurd ?_ hy, fun h0 => absurd ⟨i, h0⟩ hy⟩
      obtain ⟨z, hz, hzy⟩ := (hbbij ()).surjOn (show H y ∈ simplexBoundary from ⟨i, h0⟩)
      exact H.injective ((hH hz).trans hzy) ▸ hz
  refine ⟨fun p => H '' E p, fun p => (hE p).image hHf,
    fun p q hpq => disjoint_image_of_injective H.injective (hEd hpq), ?_⟩
  rw [← iUnion_inter, ← iUnion_inter, ← image_iUnion, inter_simplexBoundary_eq_iUnion,
    inter_simplexBoundary_eq_iUnion]
  refine iUnion_congr fun a => ?_
  rw [hHf.image_inter_faceSet, ← hψZ a]
  exact image_congr fun y hy => (hH ⟨a, hy.2⟩).trans (hbΨ a () y hy.2)

end NormalSurfaces
