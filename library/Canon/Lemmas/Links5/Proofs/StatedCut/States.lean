/-
The lifts of a tangle of bands are the compatible states of the pieces of the tangle of its cores.
-/
import Canon.Lemmas.Links5.Proofs.StatedCut.Pieces
import Canon.Lemmas.Links5.Proofs.StatedTangle.ClassEquiv
import Canon.Lemmas.Skein.Cut.Family
import Canon.Lemmas.Skein.Cut.FamilySum
import Canon.Other.Proofs.Skein.QuantumTrace.StateSum

/-!
# Lifts and compatible states

Bands which cross the cuts of a surface vertically are cut into bands of the pieces.  The lifts of
this tangle of bands are the bands of the pieces with states which agree over the cuts and with the
states of the tangle: these are the compatible states of the pieces of the tangle of the cores.

## Main results

* `Links5.IsCutInto.end_eq`: two ends with a common point lie over one segment.
* `Links5.isCutLift_iff`: the lifts and the compatible states.
-/

open Set Canon Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

/-- Two transversals of a system of bands with a common point are the same. -/
theorem transversal_eq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n m : ℕ}
    {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M} (h : IsBandSystem J c a) {k k' : Fin n ⊕ Fin m}
    {t t' s s' : ℝ} (ht : t ∈ KRel.coreDom (n := n) (m := m) k)
    (ht' : t' ∈ KRel.coreDom (n := n) (m := m) k') (hs : s ∈ Icc (-1 : ℝ) 1)
    (hs' : s' ∈ Icc (-1 : ℝ) 1) (e : Sum.elim c a k (t, s) = Sum.elim c a k' (t', s')) (r : ℝ) :
    Sum.elim c a k (t, r) = Sum.elim c a k' (t', r) := by
  rcases k with i | j <;> rcases k' with i' | j'
  · obtain ⟨rfl, -, z, rfl⟩ := h.1.2.2.2.1 i i' t s t' s' (abs_le.2 hs) (abs_le.2 hs') e
    have hper : Function.Periodic (fun u => c i (u, r)) 1 := fun u => h.1.2.1 i u r
    simpa using (hper.int_mul z t).symm
  · exact (disjoint_left.1 h.2.2.2.2.2 ⟨i, t, s, abs_le.2 hs, e⟩
      (mem_iUnion.2 ⟨j', (t', s'), ⟨ht', hs'⟩, rfl⟩)).elim
  · exact (disjoint_left.1 h.2.2.2.2.2 ⟨i', t', s', abs_le.2 hs', e.symm⟩
      (mem_iUnion.2 ⟨j, (t, s), ⟨ht, hs⟩, rfl⟩)).elim
  · obtain ⟨rfl, hp⟩ := h.2.2.2.1 j j' (t, s) ⟨ht, hs⟩ (t', s') ⟨ht', hs'⟩ e
    obtain rfl : t = t' := congrArg Prod.fst hp
    rfl

variable {F F₁ F₂ : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {X : Set F}
  {f : F₁ → F} {f' : F₂ → F} {n m n₁ m₁ n₂ m₂ : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
  {a : Fin m → ℝ × ℝ → F × ℝ} {c₁ : Fin n₁ → ℝ × ℝ → F₁ × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → F₁ × ℝ}
  {c₂ : Fin n₂ → ℝ × ℝ → F₂ × ℝ} {a₂ : Fin m₂ → ℝ × ℝ → F₂ × ℝ}

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- An end of a piece lies over a transversal. -/
theorem IsCutInto.exists_end (h : IsCutInto f c a c₁ a₁) (e : Fin m₁ × Bool) :
    ∃ k, ∃ t ∈ KRel.coreDom (n := n) (m := m) k, ∀ s ∈ Icc (-1 : ℝ) 1,
      Prod.map f id (a₁ e.1 (endParam e.2, s)) = Sum.elim c a k (t, s) := by
  obtain ⟨b, u, v, hb, huv, hbp⟩ := h.arc e.1
  have he := endParam_mem_bandRect e.2 (s := 0) (by simp)
  have ht : endParam e.2 ∈ Icc (0 : ℝ) 1 := he.1
  rcases hb with ⟨i, rfl⟩ | ⟨j, rfl, hu, hv⟩
  · exact ⟨.inl i, u + endParam e.2 * (v - u), trivial, fun s hs => hbp (_, s) ⟨ht, hs⟩⟩
  · refine ⟨.inr j, u + endParam e.2 * (v - u), ⟨?_, ?_⟩, fun s hs => hbp (_, s) ⟨ht, hs⟩⟩ <;>
      nlinarith [ht.1, ht.2]

/-- **Ends with a common point.**  If a point of an end of one piece and a point of an end of
another piece lie over one point, then so do the middle points of the two ends. -/
theorem IsCutInto.end_eq (hp : IsTangleParam (𝓡∂ 2) X c a) (h : IsCutInto f c a c₁ a₁)
    (h' : IsCutInto f' c a c₂ a₂) {e₁ : Fin m₁ × Bool} {e₂ : Fin m₂ × Bool} {p : F₁ × ℝ}
    {q : F₂ × ℝ} (hpe : p ∈ endSegment a₁ e₁) (hqe : q ∈ endSegment a₂ e₂)
    (hpq : Prod.map f id p = Prod.map f' id q) :
    Prod.map f id (a₁ e₁.1 (endParam e₁.2, 0)) = Prod.map f' id (a₂ e₂.1 (endParam e₂.2, 0)) := by
  obtain ⟨s, hs, rfl⟩ := hpe
  obtain ⟨s', hs', rfl⟩ := hqe
  obtain ⟨k, t, ht, hk⟩ := h.exists_end e₁
  obtain ⟨k', t', ht', hk'⟩ := h'.exists_end e₂
  rw [hk 0 (by simp), hk' 0 (by simp)]
  exact transversal_eq hp.1 ht ht' hs hs' ((hk s hs).symm.trans (hpq.trans (hk' s' hs'))) 0

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The identity cuts bands into themselves. -/
theorem isCutInto_id (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) :
    IsCutInto id c a c a :=
  ⟨rfl, fun i => ⟨i, fun _ _ _ => rfl⟩, fun j => ⟨a j, 0, 1, .inr ⟨j, rfl, le_rfl, le_rfl⟩,
    zero_lt_one, fun p _ => by simp⟩⟩

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- **Lifts and compatible states.**  The lifts of a tangle of bands to the pieces are the bands of
the pieces with the compatible states of the tangles of their cores. -/
theorem isCutLift_iff (h : G.IsCompatible T Tp π) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S.punctured × ℝ} {a : Fin m → ℝ × ℝ → S.punctured × ℝ}
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S.punctured) c a)
    (hi : IsInner c (KRel.clampArc a)) (σ : Fin m → Bool → ℤˣ) {n₁ m₁ : Fin G.numPieces → ℕ}
    {c₁ : ∀ k, Fin (n₁ k) → ℝ × ℝ → (G.piece k).punctured × ℝ}
    {a₁ : ∀ k, Fin (m₁ k) → ℝ × ℝ → (G.piece k).punctured × ℝ}
    (hp₁ : ∀ k, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (G.piece k).punctured) (c₁ k) (a₁ k))
    (hi₁ : ∀ k, IsInner (c₁ k) (KRel.clampArc (a₁ k)))
    (hcut : ∀ k, IsCutInto (G.proj k) c a (c₁ k) (a₁ k))
    {T₁ : ∀ k, StatedSurfaceTangle (𝓡∂ 2) (G.piece k).punctured} :
    StatedTangle.IsCutLift (fun k => G.proj k) (StatedTangle.ofParam hp σ) T₁ ↔
      ∃ s ∈ G.compatibleStates ⟨coreTangle hp.isTangleGerm_clampArc hi, fun q => σ q.1 q.2⟩
        fun k => coreTangle (hp₁ k).isTangleGerm_clampArc (hi₁ k),
        (fun k => StatedTangle.ofParam (hp₁ k) fun j b => s k (j, b)) = T₁ := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hcore : ∀ k (e : Fin (m₁ k) × Bool),
      ((coreTangle (hp₁ k).isTangleGerm_clampArc (hi₁ k)).endPoint e).proj =
        a₁ k e.1 (endParam e.2, 0) := fun k e => KRel.clampArc_zero (a₁ k) e.1 _
  have hcore' : ∀ e : Fin m × Bool, ((coreTangle hp.isTangleGerm_clampArc hi).endPoint e).proj =
      a e.1 (endParam e.2, 0) := fun e => KRel.clampArc_zero a e.1 _
  simp only [SurfaceGluing.compatibleStates, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hB, hold, hglue⟩
    have hB' : ∀ k, (T₁ k).1.1 = bandSystemSet (c₁ k) (a₁ k) :=
      fun k => (hB k).trans (hcut k).preimage.symm
    choose σ₁ hσ₁ using fun k => (T₁ k).exists_labels_of_bands_eq (hp₁ k) (hB' k)
    have hmid : ∀ k (e : Fin (m₁ k) × Bool),
        a₁ k e.1 (endParam e.2, 0) ∈ (T₁ k).1.2 (σ₁ k e.1 e.2) := fun k e =>
      hσ₁ k ▸ mem_bandEnds_of_mem_endSegment (σ₁ k) ⟨0, h0, rfl⟩
    refine ⟨fun k q => σ₁ k q.1 q.2, ⟨fun k p k' p' hpp => ?_, fun k p q hpq => ?_⟩,
      funext fun k => Subtype.ext (Prod.ext (hB' k).symm (hσ₁ k).symm)⟩
    · replace hpp : Prod.map (G.proj k) id (a₁ k p.1 (endParam p.2, 0)) =
          Prod.map (G.proj k') id (a₁ k' p'.1 (endParam p'.2, 0)) :=
        hcore k p ▸ hcore k' p' ▸ hpp
      have := (hglue k k' (σ₁ k p.1 p.2) _ _ (congrArg Prod.fst hpp) (congrArg Prod.snd hpp)).1
        (hmid k p)
      exact ((hp₁ k').label_eq_of_mem_bandEnds ⟨0, h0, rfl⟩ (hσ₁ k' ▸ this)).symm
    · replace hpq : Prod.map (G.proj k) id (a₁ k p.1 (endParam p.2, 0)) =
          a q.1 (endParam q.2, 0) := hcore k p ▸ hcore' q ▸ hpq
      have hb : (Prod.map (G.proj k) id (a₁ k p.1 (endParam p.2, 0))).1 ∈
          (𝓡∂ 2).boundary S.punctured := hpq ▸ hp.end_mem q
      exact (hp.label_eq_of_mem_bandEnds ⟨0, h0, hpq.symm⟩
        ((hold k (σ₁ k p.1 p.2) _ hb).1 (hmid k p))).symm
  · rintro ⟨s, ⟨hglue, hold⟩, rfl⟩
    have hends : ∀ {k k'} {e : Fin (m₁ k) × Bool} {e' : Fin (m₁ k') × Bool} {p q},
        p ∈ endSegment (a₁ k) e → q ∈ endSegment (a₁ k') e' →
        Prod.map (G.proj k) id p = Prod.map (G.proj k') id q → s k e = s k' e' :=
      fun {k k' e e'} _ _ he he' hpq => hglue k e k' e'
        ((congrArg (G.thickProj k) (hcore k e)).trans (((hcut k).end_eq hp (hcut k') he he'
          hpq).trans (congrArg (G.thickProj k') (hcore k' e')).symm))
    have hends' : ∀ {k} {e : Fin (m₁ k) × Bool} {e' : Fin m × Bool} {p},
        p ∈ endSegment (a₁ k) e → Prod.map (G.proj k) id p ∈ endSegment a e' →
        s k e = σ e'.1 e'.2 :=
      fun {k e e'} _ he he' => hold k e e'
        ((congrArg (G.thickProj k) (hcore k e)).trans (((hcut k).end_eq hp (isCutInto_id c a) he he'
          rfl).trans (hcore' e').symm))
    have hmem : ∀ {k} {e : Fin (m₁ k) × Bool} {p}, p ∈ endSegment (a₁ k) e →
        p ∈ bandSystemSet (c₁ k) (a₁ k) := by
      rintro k e _ ⟨r, hr, rfl⟩
      exact .inr (mem_iUnion.2 ⟨e.1, _, endParam_mem_bandRect e.2 hr, rfl⟩)
    have key : ∀ k k' l (p : (G.piece k).punctured × ℝ) (q : (G.piece k').punctured × ℝ),
        G.proj k p.1 = G.proj k' q.1 → p.2 = q.2 →
        p ∈ bandEnds (a₁ k) (fun j b => s k (j, b)) l →
        q ∈ bandEnds (a₁ k') (fun j b => s k' (j, b)) l := by
      intro k k' l p q hpq hh hp'
      obtain ⟨e, rfl, he⟩ := mem_bandEnds_iff.1 hp'
      have hpq' : Prod.map (G.proj k) id p = Prod.map (G.proj k') id q := Prod.ext hpq hh
      have hq : q ∈ bandSystemSet (c₁ k') (a₁ k') := by
        rw [(hcut k').preimage, mem_preimage, ← hpq']
        exact (hcut k).preimage.subset (hmem he)
      have hb : p.1 ∈ (𝓡∂ 2).boundary (G.piece k).punctured := by
        obtain ⟨r, hr, rfl⟩ := he
        exact ((hp₁ k).2.1 e.1 _ (endParam_mem e.2) r hr).1
      obtain ⟨e', he'⟩ := (hp₁ k').exists_mem_endSegment hq
        (mem_boundary_thickening.2 ((mem_boundary_piece_iff h).2
          (hpq ▸ (mem_boundary_piece_iff h).1 hb)))
      rw [show s k (e.1, e.2) = s k' (e'.1, e'.2) from hends he he' hpq']
      exact mem_bandEnds_of_mem_endSegment (fun j b => s k' (j, b)) he'
    refine ⟨fun k => (hcut k).preimage, fun k l p hb => ⟨fun hp' => ?_, fun hp' => ?_⟩,
      fun k k' l p q hpq hh => ⟨key k k' l p q hpq hh, key k' k l q p hpq.symm hh.symm⟩⟩
    · replace hp' : p ∈ bandEnds (a₁ k) (fun j b => s k (j, b)) l := hp'
      obtain ⟨e, rfl, he⟩ := mem_bandEnds_iff.1 hp'
      obtain ⟨e', he'⟩ := hp.exists_mem_endSegment ((hcut k).preimage.subset (hmem he))
        (mem_boundary_thickening.2 hb)
      show _ ∈ bandEnds a σ (s k e)
      rw [hends' he he']
      exact mem_bandEnds_of_mem_endSegment σ he'
    · obtain ⟨e', rfl, he'⟩ := mem_bandEnds_iff.1
        (show Prod.map (G.proj k) id p ∈ bandEnds a σ l from hp')
      have hpB : p ∈ bandSystemSet (c₁ k) (a₁ k) := by
        obtain ⟨r, hr, hr'⟩ := he'
        rw [(hcut k).preimage, mem_preimage, ← hr']
        exact .inr (mem_iUnion.2 ⟨e'.1, _, endParam_mem_bandRect e'.2 hr, rfl⟩)
      obtain ⟨e, he⟩ := (hp₁ k).exists_mem_endSegment hpB
        (mem_boundary_thickening.2 ((mem_boundary_piece_iff h).2 (.inl hb)))
      rw [← hends' he he']
      exact mem_bandEnds_of_mem_endSegment (fun j b => s k (j, b)) he

end Links5
