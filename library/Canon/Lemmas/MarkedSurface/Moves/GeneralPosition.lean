/-
Simultaneous general position of a simple diagram with finitely many simple diagrams, by
crosscut moves.
-/
import Canon.Lemmas.MarkedSurface.Moves.LongArc
import Canon.Lemmas.MarkedSurface.Moves.Swap
import Canon.Lemmas.MarkedSurface.SimpleCurves
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Simultaneous general position by crosscut moves

Let `K` be a simple diagram on a marked surface and `Xs` a finite family of simple diagrams.
Suppose that `K` is in general position with every member of `Xs` at its points outside a subset
of an open set `U` without marked points.  Finitely many crosscut moves in discs inside `U` then
lead from `K` to a simple diagram in general position with every member of `Xs`.  The members
with which `K` was in general position from the start stay so along the whole chain, and a given
finite subset of `U` is avoided at the end.

The points of `K` where general position fails for some member, together with the points of the
finite set, form a closed subset of `U`: the *bad set*.  The diagram `K` is a finite disjoint
union of simple closed curves off the marked points and simple arcs between marked points.  On
each of these curves the bad set is covered by finitely many disjoint arcs inside `U` with end
points off all members, unless the curve is a circle inside `U` on which such end points need not
exist.  The arcs are treated one at a time by the long arc lemma
(`MarkedSurface.exists_chain_isGeneralAt_of_isArc`), each chain of moves staying near its
arc.  On a circle inside `U` a swap on a short arc first makes a point off all members, and what
remains of the circle is one long arc.

The swap of an arc inside one planar chart is
`MarkedSurface.exists_isCrosscutMove_isGeneralAt`.

## Main results

* `MarkedSurface.IsGeneralAt.exists_nhds_forall_notMem`: a point of general position off the
  marked points is isolated among the common points.
* `MarkedSurface.exists_chain_inGeneralPosition`: simultaneous general position by a chain of
  crosscut moves.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-! ### General position at a point -/

/-- Near a point of `K` that is not marked, at which `K` is in general position with a closed
set `X`, no other point of `K` lies on `X`. -/
theorem IsGeneralAt.exists_nhds_forall_notMem {K X : Set S} {x : S} (h : IsGeneralAt M K X x)
    (hX : IsClosed X) (hxM : x ∉ M) : ∃ V ∈ 𝓝 x, ∀ y ∈ K ∩ V, y ≠ x → y ∉ X := by
  rcases h with h | ⟨-, e, hxe, hx0, hKe, hLe⟩ | ⟨hxM', -⟩
  · exact ⟨Xᶜ, hX.isOpen_compl.mem_nhds h, fun y hy _ => hy.2⟩
  · refine ⟨e.source, e.open_source.mem_nhds hxe, fun y hy hyx hyX => hyx ?_⟩
    have h1 : e y ∈ {z : ℂ | z.im = 0} ∩ e.target := hKe ▸ mem_image_of_mem e hy
    have h2 : e y ∈ {z : ℂ | z.re = 0} ∩ e.target := hLe ▸ mem_image_of_mem e ⟨hyX, hy.2⟩
    have h3 : e y = 0 := Complex.ext h2.1 h1.1
    exact e.injOn hy.2 hxe (h3.trans hx0.symm)
  · exact absurd hxM' hxM

/-! ### The bad set -/

/-- The points of `K` at which `K` is not in general position with some member of `Xs`, or
which lie in `F`. -/
private def badSet (M : Set S) (Xs : Set (Set S)) (F K : Set S) : Set S :=
  {x | x ∈ K ∧ ((∃ X ∈ Xs, ¬ IsGeneralAt M K X x) ∨ x ∈ F)}

private theorem isClosed_badSet [T2Space S] {Xs : Set (Set S)} {F K : Set S} (hK : IsCompact K)
    (hXs : Xs.Finite) (hXc : ∀ X ∈ Xs, IsClosed X) (hF : F.Finite) :
    IsClosed (badSet M Xs F K) := by
  have hKc : IsClosed K := hK.isClosed
  have h1 : IsClosed {x | x ∈ K ∧ ∃ X ∈ Xs, ¬ IsGeneralAt M K X x} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have hxK : x ∈ K := closure_minimal (fun y hy => hy.1) hKc hx
    refine ⟨hxK, ?_⟩
    by_contra hcon
    have hcon' : ∀ X ∈ Xs, IsGeneralAt M K X x := fun X hX =>
      by_contra fun h => hcon ⟨X, hX, h⟩
    have hev : ∀ᶠ y in 𝓝[K] x, ∀ X ∈ Xs, IsGeneralAt M K X y :=
      (Filter.eventually_all_finite hXs).2 fun X hX => (hcon' X hX).eventually (hXc X hX)
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨y, hy, hyK, X, hX, hnot⟩ := mem_closure_iff_nhds.1 hx _ hev
    exact hnot (hy hyK X hX)
  have h2 : IsClosed (K ∩ F) := hKc.inter hF.isClosed
  have h3 : badSet M Xs F K = {x | x ∈ K ∧ ∃ X ∈ Xs, ¬ IsGeneralAt M K X x} ∪ K ∩ F := by
    ext x
    constructor
    · rintro ⟨hxK, h | h⟩
      · exact Or.inl ⟨hxK, h⟩
      · exact Or.inr ⟨hxK, h⟩
    · rintro (⟨hxK, h⟩ | ⟨hxK, h⟩)
      · exact ⟨hxK, Or.inl h⟩
      · exact ⟨hxK, Or.inr h⟩
  rw [h3]
  exact h1.union h2

/-- Outside a closed set off which two sets agree, the bad set of the second lies in that of the
first. -/
private theorem badSet_diff_subset {Xs : Set (Set S)} {F K K' E : Set S} (hE : IsClosed E)
    (hKK' : K' \ E = K \ E) : badSet M Xs F K' \ E ⊆ badSet M Xs F K := by
  rintro x ⟨⟨hxK', hx⟩, hxE⟩
  have hmem : ∀ y, y ∉ E → (y ∈ K ↔ y ∈ K') := fun y hy =>
    ⟨fun h => ((Set.ext_iff.1 hKK' y).2 ⟨h, hy⟩).1, fun h => ((Set.ext_iff.1 hKK' y).1 ⟨h, hy⟩).1⟩
  have heq : K ∩ Eᶜ = K' ∩ Eᶜ := by
    ext y
    exact ⟨fun h => ⟨(hmem y h.2).1 h.1, h.2⟩, fun h => ⟨(hmem y h.2).2 h.1, h.2⟩⟩
  have hxK : x ∈ K := (hmem x hxE).2 hxK'
  refine ⟨hxK, ?_⟩
  rcases hx with ⟨X, hX, hnot⟩ | hxF
  · exact Or.inl ⟨X, hX, fun hga => hnot (hga.of_inter_eq_left hE.isOpen_compl hxE heq)⟩
  · exact Or.inr hxF

/-! ### Chains of crosscut moves -/

/-- One step of a chain: a crosscut move in a disc inside `U`, whose boundary circle is in
general position with the members of `Ps` and passes through no common point with them, to a
set in general position with the members of `Ps`. -/
private def IsStep (M : Set S) (Ps : Set (Set S)) (U K K' : Set S) : Prop :=
  ∃ B C, IsCrosscutMove M B C K K' ∧ B ⊆ U ∧
    (∀ X ∈ Ps, InGeneralPosition M X C ∧ X ∩ K ∩ C = ∅) ∧ ∀ X ∈ Ps, InGeneralPosition M K' X

private theorem reflTransGen_of_seq {Ps : Set (Set S)} {U E : Set S} (hE : E ⊆ U) {n : ℕ}
    {κ : ℕ → Set S}
    (hstep : ∀ i < n, ∃ B C, IsCrosscutMove M B C (κ i) (κ (i + 1)) ∧ B ⊆ E ∧
      ∀ X ∈ Ps, InGeneralPosition M X C ∧ X ∩ κ i ∩ C = ∅)
    (hgp : ∀ i ≤ n, ∀ X ∈ Ps, InGeneralPosition M (κ i) X) :
    Relation.ReflTransGen (IsStep M Ps U) (κ 0) (κ n) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    refine (ih (fun i hi => hstep i (by omega)) fun i hi => hgp i (by omega)).tail ?_
    obtain ⟨B, C, hm, hB, hC⟩ := hstep n (by omega)
    exact ⟨B, C, hm, hB.trans hE, hC, hgp (n + 1) le_rfl⟩

private theorem exists_seq_of_reflTransGen {Ps : Set (Set S)} {U K K' : Set S}
    (h : Relation.ReflTransGen (IsStep M Ps U) K K') (hK : ∀ X ∈ Ps, InGeneralPosition M K X) :
    ∃ (n : ℕ) (κ : ℕ → Set S), κ 0 = K ∧ κ n = K' ∧
      (∀ i < n, ∃ B C, IsCrosscutMove M B C (κ i) (κ (i + 1)) ∧ B ⊆ U ∧
        ∀ X ∈ Ps, InGeneralPosition M X C ∧ X ∩ κ i ∩ C = ∅) ∧
      ∀ i ≤ n, ∀ X ∈ Ps, InGeneralPosition M (κ i) X := by
  induction h with
  | refl =>
    exact ⟨0, fun _ => K, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun i _ => hK⟩
  | @tail K₁ K₂ _ hstep ih =>
    obtain ⟨n, κ, h0, hn, hs, hg⟩ := ih
    obtain ⟨B, C, hm, hB, hC, hgp⟩ := hstep
    refine ⟨n + 1, fun i => if i ≤ n then κ i else K₂, ?_, ?_, ?_, ?_⟩
    · simp [h0]
    · simp
    · intro i hi
      by_cases hin : i < n
      · have h1 : i ≤ n := hin.le
        have h2 : i + 1 ≤ n := hin
        simp only [h1, h2, if_true]
        exact hs i hin
      · have hin' : i = n := by omega
        subst hin'
        have h2 : ¬ i + 1 ≤ i := by omega
        simp only [le_refl, if_true, h2, if_false]
        rw [hn]
        exact ⟨B, C, hm, hB, hC⟩
    · intro i hi X hX
      by_cases hin : i ≤ n
      · simp only [hin, if_true]
        exact hg i hin X hX
      · simp only [hin, if_false]
        exact hgp X hX

private theorem isSimpleDiagram_of_reflTransGen [T2Space S] {Ps : Set (Set S)} {U K K' : Set S}
    (h : Relation.ReflTransGen (IsStep M Ps U) K K') (hK : IsSimpleDiagram M K) :
    IsSimpleDiagram M K' := by
  induction h with
  | refl => exact hK
  | tail _ hstep ih =>
    obtain ⟨B, C, hm, -⟩ := hstep
    exact hm.isSimpleDiagram ih

private theorem inGeneralPosition_of_reflTransGen {Ps : Set (Set S)} {U K K' : Set S}
    (h : Relation.ReflTransGen (IsStep M Ps U) K K') (hK : ∀ X ∈ Ps, InGeneralPosition M K X) :
    ∀ X ∈ Ps, InGeneralPosition M K' X := by
  induction h with
  | refl => exact hK
  | tail _ hstep _ =>
    obtain ⟨B, C, -, -, -, hgp⟩ := hstep
    exact hgp

/-! ### Intervals -/

/-- A compact set of real numbers inside an open set `O` lies in finitely many pairwise disjoint
compact intervals inside `O` whose end points belong to a given set `D`, if every point of `O`
off the compact set is a limit of points of `D`. -/
private theorem exists_finset_Icc {Z O D : Set ℝ} (hZ : IsCompact Z) (hO : IsOpen O)
    (hZO : Z ⊆ O) (hD : ∀ t ∈ O, t ∉ Z → ∀ ε > 0, ∃ t' ∈ D, |t' - t| < ε) :
    ∃ s : Finset (ℝ × ℝ), (∀ p ∈ s, p.1 < p.2 ∧ p.1 ∈ D ∧ p.2 ∈ D ∧ Icc p.1 p.2 ⊆ O) ∧
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → Disjoint (Icc p.1 p.2) (Icc q.1 q.2)) ∧
      Z ⊆ ⋃ p ∈ s, Icc p.1 p.2 := by
  classical
  -- the components of `O` through the points of `Z`
  obtain ⟨t, ht⟩ := hZ.elim_finite_subcover (fun z : Z => connectedComponentIn O z)
    (fun z => hO.connectedComponentIn) fun z hz =>
      mem_iUnion.2 ⟨⟨z, hz⟩, mem_connectedComponentIn (hZO hz)⟩
  set 𝒢 : Finset (Set ℝ) := t.image fun z : Z => connectedComponentIn O z with h𝒢
  have hcomp : ∀ I ∈ 𝒢, ∃ z ∈ Z, I = connectedComponentIn O z := by
    intro I hI
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hI
    exact ⟨z, z.2, rfl⟩
  have hdisj : ∀ I ∈ 𝒢, ∀ I' ∈ 𝒢, I ≠ I' → Disjoint I I' := by
    intro I hI I' hI' hne
    obtain ⟨z, -, rfl⟩ := hcomp I hI
    obtain ⟨z', -, rfl⟩ := hcomp I' hI'
    refine disjoint_left.2 fun y hy hy' => hne ?_
    rw [connectedComponentIn_eq hy, connectedComponentIn_eq hy']
  have hcover : ∀ z ∈ Z, ∃ I ∈ 𝒢, z ∈ I := by
    intro z hz
    obtain ⟨z', hz', hzz'⟩ := mem_iUnion₂.1 (ht hz)
    exact ⟨_, Finset.mem_image_of_mem _ hz', hzz'⟩
  have hkey : ∀ I ∈ 𝒢, ∃ p : ℝ × ℝ, p.1 < p.2 ∧ p.1 ∈ D ∧ p.2 ∈ D ∧ Icc p.1 p.2 ⊆ I ∧
      Z ∩ I ⊆ Icc p.1 p.2 := by
    intro I hI
    obtain ⟨z, hz, rfl⟩ := hcomp I hI
    set I := connectedComponentIn O z with hIdef
    have hIo : IsOpen I := hO.connectedComponentIn
    have hIO : I ⊆ O := connectedComponentIn_subset O z
    have hIord : I.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
    have hZI : IsCompact (Z ∩ I) := by
      have h1 : Z ∩ I = Z \ ⋃ I' ∈ (𝒢.erase I : Finset (Set ℝ)), I' := by
        ext y
        constructor
        · rintro ⟨hyZ, hyI⟩
          refine ⟨hyZ, fun hy => ?_⟩
          obtain ⟨I', hI', hyI'⟩ := mem_iUnion₂.1 hy
          have hI'' := Finset.mem_erase.1 hI'
          exact disjoint_left.1 (hdisj I hI I' hI''.2 (Ne.symm hI''.1)) hyI hyI'
        · rintro ⟨hyZ, hy⟩
          obtain ⟨I', hI', hyI'⟩ := hcover y hyZ
          by_cases hII' : I' = I
          · exact ⟨hyZ, hII' ▸ hyI'⟩
          · exact absurd (mem_iUnion₂.2 ⟨I', Finset.mem_erase.2 ⟨hII', hI'⟩, hyI'⟩) hy
      rw [h1]
      refine hZ.diff (isOpen_biUnion fun I' hI' => ?_)
      obtain ⟨z', -, rfl⟩ := hcomp I' (Finset.mem_of_mem_erase hI')
      exact hO.connectedComponentIn
    have hne : (Z ∩ I).Nonempty := ⟨z, hz, mem_connectedComponentIn (hZO hz)⟩
    have hs₀ := hZI.sInf_mem hne
    have hs₁ := hZI.sSup_mem hne
    set s₀ := sInf (Z ∩ I) with hs₀def
    set s₁ := sSup (Z ∩ I) with hs₁def
    have hle₀ : ∀ y ∈ Z ∩ I, s₀ ≤ y := fun y hy => csInf_le hZI.bddBelow hy
    have hle₁ : ∀ y ∈ Z ∩ I, y ≤ s₁ := fun y hy => le_csSup hZI.bddAbove hy
    -- a point of `D` just before `s₀`
    obtain ⟨ε₀, hε₀, hb₀⟩ := Metric.isOpen_iff.1 hIo s₀ hs₀.2
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 hIo s₁ hs₁.2
    have hu₀ : s₀ - ε₀ / 2 ∈ I := hb₀ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε₀)]
      exact half_lt_self hε₀)
    have hu₁ : s₁ + ε₁ / 2 ∈ I := hb₁ (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε₁)]
      exact half_lt_self hε₁)
    obtain ⟨c, hcD, hc⟩ := hD _ (hIO hu₀) (fun h => by
      have := hle₀ _ ⟨h, hu₀⟩
      linarith) (ε₀ / 2) (half_pos hε₀)
    obtain ⟨d, hdD, hd⟩ := hD _ (hIO hu₁) (fun h => by
      have := hle₁ _ ⟨h, hu₁⟩
      linarith) (ε₁ / 2) (half_pos hε₁)
    rw [abs_lt] at hc hd
    have hcI : c ∈ I := hb₀ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)
    have hdI : d ∈ I := hb₁ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)
    have hs₀₁ : s₀ ≤ s₁ := hle₀ _ hs₁
    refine ⟨(c, d), by show c < d; linarith, hcD, hdD, hIord.out hcI hdI, fun y hy => ?_⟩
    have h1 := hle₀ y hy
    have h2 := hle₁ y hy
    exact ⟨by show c ≤ y; linarith, by show y ≤ d; linarith⟩
  choose! f hf using hkey
  refine ⟨𝒢.image f, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨z, -, hIz⟩ := hcomp I hI
    exact ⟨(hf I hI).1, (hf I hI).2.1, (hf I hI).2.2.1,
      (hf I hI).2.2.2.1.trans (hIz ▸ connectedComponentIn_subset O z)⟩
  · intro p hp q hq hpq
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨I', hI', rfl⟩ := Finset.mem_image.1 hq
    have hne : I ≠ I' := fun h => hpq (by rw [h])
    exact (hdisj I hI I' hI' hne).mono (hf I hI).2.2.2.1 (hf I' hI').2.2.2.1
  · intro z hz
    obtain ⟨I, hI, hzI⟩ := hcover z hz
    exact mem_iUnion₂.2 ⟨f I, Finset.mem_image_of_mem f hI, (hf I hI).2.2.2.2 ⟨hz, hzI⟩⟩

/-! ### Parametrised curves -/

/-- On a parametrised curve of `K`, near a point that is not marked and at which `K` is in
general position with finitely many closed sets, there are points off all of them. -/
private theorem exists_near_notMem {K : Set S} {𝒳 : Set (Set S)} (h𝒳 : 𝒳.Finite)
    (h𝒳c : ∀ X ∈ 𝒳, IsClosed X) {φ : ℝ → S} (hφ : ContinuousOn φ (Icc 0 1))
    (hφK : φ '' Icc 0 1 ⊆ K)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, φ s = φ t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hM : φ t₀ ∉ M)
    (hga : ∀ X ∈ 𝒳, IsGeneralAt M K X (φ t₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ioo (0 : ℝ) 1, |t - t₀| < ε ∧ ∀ X ∈ 𝒳, φ t ∉ X := by
  have hV : ∀ X ∈ 𝒳, ∃ V ∈ 𝓝 (φ t₀), ∀ y ∈ K ∩ V, y ≠ φ t₀ → y ∉ X := fun X hX =>
    (hga X hX).exists_nhds_forall_notMem (h𝒳c X hX) hM
  choose! V hV hVX using hV
  have hW : (⋂ X ∈ 𝒳, V X) ∈ 𝓝 (φ t₀) := (Filter.biInter_mem h𝒳).2 hV
  have hcont : ContinuousAt φ t₀ := hφ.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
  have hN : φ ⁻¹' (⋂ X ∈ 𝒳, V X) ∩ Ioo 0 1 ∩ Metric.ball t₀ ε ∈ 𝓝 t₀ :=
    Filter.inter_mem (Filter.inter_mem (hcont hW) (Ioo_mem_nhds ht₀.1 ht₀.2))
      (Metric.ball_mem_nhds t₀ hε)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hN
  have ht : t₀ + δ / 2 ∈ Metric.ball t₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  obtain ⟨⟨htV, htI⟩, htε⟩ := hb ht
  refine ⟨t₀ + δ / 2, htI, by rwa [Metric.mem_ball, Real.dist_eq] at htε, fun X hX => ?_⟩
  have hne : φ (t₀ + δ / 2) ≠ φ t₀ := by
    intro h
    rcases hinj _ (Ioo_subset_Icc_self htI) _ (Ioo_subset_Icc_self ht₀) h with h | h | h
    · linarith
    · linarith [ht₀.2, h.2]
    · linarith [ht₀.1, h.2]
  exact hVX X hX _ ⟨hφK (mem_image_of_mem φ (Ioo_subset_Icc_self htI)),
    mem_iInter₂.1 htV X hX⟩ hne

/-- The image of a continuous injective map of the circle is the image of the unit interval
under a continuous map that begins and ends at a given point and is injective otherwise. -/
private theorem exists_param_circle {g : Circle → S} (hg : Continuous g)
    (hginj : Function.Injective g) (w : Circle) :
    ∃ φ : ℝ → S, Continuous φ ∧ φ '' Icc 0 1 = range g ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, φ s = φ t →
        s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧ φ 0 = g w ∧ φ 1 = g w := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨fun t => g (w * Circle.exp (2 * Real.pi * t)),
    hg.comp (continuous_const.mul
      (Circle.exp.continuous.comp (continuous_const.mul continuous_id))),
    ?_, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨t, -, rfl⟩
      exact mem_range_self _
    · rintro _ ⟨z, rfl⟩
      obtain ⟨θ, hθ, hz⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ (w⁻¹ * z))
      have hz' : z = w * Circle.exp θ := by rw [hz, mul_inv_cancel_left]
      by_cases h0 : 0 ≤ θ
      · refine ⟨θ / (2 * Real.pi), ⟨div_nonneg h0 hπ.le, ?_⟩, ?_⟩
        · rw [div_le_one hπ]
          linarith [hθ.2, Real.pi_pos]
        · show g (w * Circle.exp (2 * Real.pi * (θ / (2 * Real.pi)))) = g z
          rw [mul_div_cancel₀ _ hπ.ne', hz']
      · refine ⟨θ / (2 * Real.pi) + 1, ⟨?_, ?_⟩, ?_⟩
        · have : -1 ≤ θ / (2 * Real.pi) := by
            rw [le_div_iff₀ hπ]
            linarith [hθ.1, Real.pi_pos]
          linarith
        · have : θ / (2 * Real.pi) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_le.1 h0).le hπ.le
          linarith
        · show g (w * Circle.exp (2 * Real.pi * (θ / (2 * Real.pi) + 1))) = g z
          rw [mul_add, mul_div_cancel₀ _ hπ.ne', mul_one, Circle.exp_add_two_pi, hz']
  · intro s hs t ht h
    have h1 : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) :=
      mul_left_cancel (hginj h)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have hm' : s = t + m := by
      have : 2 * Real.pi * s = 2 * Real.pi * (t + m) := by rw [hm]; ring
      exact mul_left_cancel₀ hπ.ne' this
    have hm1 : (m : ℝ) ≤ 1 := by linarith [hs.2, ht.1]
    have hm2 : (-1 : ℝ) ≤ m := by linarith [hs.1, ht.2]
    have hm3 : m ≤ 1 := by exact_mod_cast hm1
    have hm4 : -1 ≤ m := by exact_mod_cast hm2
    have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · right; left
      push_cast at hm'
      exact ⟨by linarith [hs.1, ht.2], by linarith [hs.1, ht.2]⟩
    · left
      simpa using hm'
    · right; right
      push_cast at hm'
      exact ⟨by linarith [hs.2, ht.1], by linarith [hs.2, ht.1]⟩
  · show g (w * Circle.exp (2 * Real.pi * 0)) = g w
    rw [mul_zero, Circle.exp_zero, mul_one]
  · show g (w * Circle.exp (2 * Real.pi * 1)) = g w
    rw [mul_one, Circle.exp_two_pi, mul_one]

/-! ### The two tools, in the form in which they are used -/

/-- The long arc lemma, read off for chains and bad sets. -/
private def LongArc (M : Set S) (Xs Ps : Set (Set S)) (F U : Set S) : Prop :=
  ∀ {K W γ : Set S} {c d : S}, IsSimpleDiagram M K → (∀ X ∈ Ps, InGeneralPosition M K X) →
    IsOpen W → Jordan.IsArc γ c d → γ ⊆ K → γ ⊆ U → γ ⊆ W → (∀ X ∈ Xs, c ∉ X) → c ∉ F →
    (∀ X ∈ Xs, d ∉ X) → d ∉ F →
    ∃ K' E, Relation.ReflTransGen (IsStep M Ps U) K K' ∧ IsClosed E ∧ E ⊆ U ∧ E ⊆ W ∧ γ ⊆ E ∧
      K' \ E = K \ E ∧ Disjoint (badSet M Xs F K') E

/-- The swap, read off for one step of a chain: the new arc has a point off all members of
`Xs` and off `F`. -/
private def Swap (M : Set S) (Xs Ps : Set (Set S)) (F U : Set S) : Prop :=
  ∀ {K V γ : Set S} {c d : S}, IsSimpleDiagram M K → (∀ X ∈ Ps, InGeneralPosition M K X) →
    IsOpen V → V ⊆ U → (∃ e : OpenPartialHomeomorph S ℂ, V ⊆ e.source) → Jordan.IsArc γ c d →
    γ ⊆ K → γ ⊆ V → (∀ X ∈ Ps, c ∉ X) → (∀ X ∈ Ps, d ∉ X) →
    ∃ (B K' A : Set S) (s : S), IsStep M Ps U K K' ∧ IsClosed B ∧ B ⊆ V ∧ K ∩ B = γ ∧
      K' \ B = K \ B ∧ Jordan.IsArc A c d ∧ K' ∩ B = A ∧ s ∈ A ∧ s ≠ c ∧ s ≠ d ∧
      (∀ X ∈ Xs, s ∉ X) ∧ s ∉ F

/-! ### Finitely many disjoint arcs -/

/-- Finitely many pairwise disjoint arcs of `K` inside `U`, with end points off all members of
`Xs` and off `F`, are cleaned one after the other by the long arc lemma, off a given closed
set `T`. -/
private theorem exists_reflTransGen_of_arcs [T2Space S] {Xs Ps : Set (Set S)} {F U : Set S}
    (hlong : LongArc M Xs Ps F U) (𝒜 : Finset (Set S)) {K T : Set S}
    (hK : IsSimpleDiagram M K) (hP : ∀ X ∈ Ps, InGeneralPosition M K X) (hT : IsClosed T)
    (h𝒜 : ∀ γ ∈ 𝒜, γ ⊆ K ∧ γ ⊆ U ∧ Disjoint γ T ∧ ∃ c d, Jordan.IsArc γ c d ∧
      (∀ X ∈ Xs, c ∉ X) ∧ c ∉ F ∧ (∀ X ∈ Xs, d ∉ X) ∧ d ∉ F)
    (hdisj : ∀ γ ∈ 𝒜, ∀ γ' ∈ 𝒜, γ ≠ γ' → Disjoint γ γ') :
    ∃ K' E, Relation.ReflTransGen (IsStep M Ps U) K K' ∧ IsClosed E ∧ E ⊆ U ∧ Disjoint E T ∧
      (∀ γ ∈ 𝒜, γ ⊆ E) ∧ K' \ E = K \ E ∧ Disjoint (badSet M Xs F K') E := by
  classical
  induction 𝒜 using Finset.induction_on generalizing K T with
  | empty =>
    exact ⟨K, ∅, Relation.ReflTransGen.refl, isClosed_empty, empty_subset _,
      empty_disjoint _, fun γ hγ => absurd hγ (Finset.notMem_empty γ), rfl, disjoint_empty _⟩
  | insert γ₀ 𝒜 hγ₀ ih =>
    obtain ⟨hγ₀K, hγ₀U, hγ₀T, c, d, harc, hc, hcF, hd, hdF⟩ :=
      h𝒜 γ₀ (Finset.mem_insert_self γ₀ 𝒜)
    have hclosed : IsClosed (T ∪ ⋃ γ ∈ 𝒜, γ) := by
      refine hT.union (isClosed_biUnion_finset fun γ hγ => ?_)
      obtain ⟨-, -, -, c', d', harc', -⟩ := h𝒜 γ (Finset.mem_insert_of_mem hγ)
      exact harc'.isClosed
    have hγ₀W : γ₀ ⊆ (T ∪ ⋃ γ ∈ 𝒜, γ)ᶜ := by
      rintro x hx (hxT | hxA)
      · exact disjoint_left.1 hγ₀T hx hxT
      · obtain ⟨γ, hγ, hxγ⟩ := mem_iUnion₂.1 hxA
        have hne : γ₀ ≠ γ := fun h => hγ₀ (h ▸ hγ)
        exact disjoint_left.1 (hdisj γ₀ (Finset.mem_insert_self _ _) γ
          (Finset.mem_insert_of_mem hγ) hne) hx hxγ
    obtain ⟨K₁, E₁, hchain₁, hE₁c, hE₁U, hE₁W, hγ₀E₁, hdiff₁, hbad₁⟩ :=
      hlong hK hP hclosed.isOpen_compl harc hγ₀K hγ₀U hγ₀W hc hcF hd hdF
    have hK₁ := isSimpleDiagram_of_reflTransGen hchain₁ hK
    have hP₁ := inGeneralPosition_of_reflTransGen hchain₁ hP
    have hγE₁ : ∀ γ ∈ 𝒜, Disjoint γ E₁ := fun γ hγ => disjoint_left.2 fun x hx hxE =>
      hE₁W hxE (Or.inr (mem_iUnion₂.2 ⟨γ, hγ, hx⟩))
    have hmem₁ : ∀ x, x ∉ E₁ → (x ∈ K₁ ↔ x ∈ K) := fun x hx =>
      ⟨fun h => ((Set.ext_iff.1 hdiff₁ x).1 ⟨h, hx⟩).1,
        fun h => ((Set.ext_iff.1 hdiff₁ x).2 ⟨h, hx⟩).1⟩
    obtain ⟨K₂, E₂, hchain₂, hE₂c, hE₂U, hE₂T, hγE₂, hdiff₂, hbad₂⟩ :=
      ih hK₁ hP₁ (hT.union hE₁c) (fun γ hγ => by
        obtain ⟨hγK, hγU, hγT, rest⟩ := h𝒜 γ (Finset.mem_insert_of_mem hγ)
        exact ⟨fun x hx => (hmem₁ x fun hxE => disjoint_left.1 (hγE₁ γ hγ) hx hxE).2 (hγK hx),
          hγU, disjoint_union_right.2 ⟨hγT, hγE₁ γ hγ⟩, rest⟩)
        fun γ hγ γ' hγ' hne =>
          hdisj γ (Finset.mem_insert_of_mem hγ) γ' (Finset.mem_insert_of_mem hγ') hne
    have hmem₂ : ∀ x, x ∉ E₂ → (x ∈ K₂ ↔ x ∈ K₁) := fun x hx =>
      ⟨fun h => ((Set.ext_iff.1 hdiff₂ x).1 ⟨h, hx⟩).1,
        fun h => ((Set.ext_iff.1 hdiff₂ x).2 ⟨h, hx⟩).1⟩
    refine ⟨K₂, E₁ ∪ E₂, hchain₁.trans hchain₂, hE₁c.union hE₂c, union_subset hE₁U hE₂U,
      ?_, ?_, ?_, ?_⟩
    · refine disjoint_union_left.2 ⟨disjoint_left.2 fun x hx hxT => hE₁W hx (Or.inl hxT), ?_⟩
      exact hE₂T.mono_right subset_union_left
    · intro γ hγ
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      · exact hγ₀E₁.trans subset_union_left
      · exact (hγE₂ γ hγ).trans subset_union_right
    · ext x
      constructor
      · rintro ⟨hx, hxE⟩
        have h1 : x ∉ E₁ := fun h => hxE (Or.inl h)
        have h2 : x ∉ E₂ := fun h => hxE (Or.inr h)
        exact ⟨(hmem₁ x h1).1 ((hmem₂ x h2).1 hx), hxE⟩
      · rintro ⟨hx, hxE⟩
        have h1 : x ∉ E₁ := fun h => hxE (Or.inl h)
        have h2 : x ∉ E₂ := fun h => hxE (Or.inr h)
        exact ⟨(hmem₂ x h2).2 ((hmem₁ x h1).2 hx), hxE⟩
    · refine disjoint_left.2 fun x hx hxE => ?_
      by_cases hx2 : x ∈ E₂
      · exact disjoint_left.1 hbad₂ hx hx2
      · have hx1 : x ∈ E₁ := hxE.resolve_right hx2
        exact disjoint_left.1 hbad₁ (badSet_diff_subset hE₂c hdiff₂ ⟨hx, hx2⟩) hx1

/-! ### One curve -/

/-- A parametrised curve of `K` whose two ends are good: its bad points lie in finitely many
disjoint arcs with clean end points inside `U`, which are cleaned one after the other. -/
private theorem exists_reflTransGen_of_curve [T2Space S] {Xs Ps : Set (Set S)} {F U : Set S}
    (hXs : Xs.Finite) (hXc : ∀ X ∈ Xs, IsClosed X) (hF : F.Finite) (hU : IsOpen U)
    (hUM : Disjoint U M)
    (hlong : LongArc M Xs Ps F U) {K T : Set S} (hK : IsSimpleDiagram M K)
    (hP : ∀ X ∈ Ps, InGeneralPosition M K X) (hT : IsClosed T)
    (hbad : badSet M Xs F K ⊆ U) {φ : ℝ → S} (hφ : ContinuousOn φ (Icc 0 1))
    (hφK : φ '' Icc 0 1 ⊆ K)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, φ s = φ t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (hφT : ∀ t ∈ Ioo (0 : ℝ) 1, φ t ∉ T) (h0 : φ 0 ∉ badSet M Xs F K)
    (h1 : φ 1 ∉ badSet M Xs F K) :
    ∃ K' E, Relation.ReflTransGen (IsStep M Ps U) K K' ∧ IsClosed E ∧ E ⊆ U ∧ Disjoint E T ∧
      K' \ E = K \ E ∧ Disjoint (badSet M Xs F K') E ∧ badSet M Xs F K ∩ φ '' Icc 0 1 ⊆ E := by
  classical
  have hbc : IsClosed (badSet M Xs F K) := isClosed_badSet hK.1.isCompact hXs hXc hF
  have hZc : IsCompact (Icc (0 : ℝ) 1 ∩ φ ⁻¹' badSet M Xs F K) :=
    isCompact_Icc.of_isClosed_subset (hφ.preimage_isClosed_of_isClosed isClosed_Icc hbc)
      inter_subset_left
  have hOo : IsOpen (Ioo (0 : ℝ) 1 ∩ φ ⁻¹' U) :=
    (hφ.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hU
  have hZO : Icc (0 : ℝ) 1 ∩ φ ⁻¹' badSet M Xs F K ⊆ Ioo (0 : ℝ) 1 ∩ φ ⁻¹' U := by
    rintro t ⟨ht, htb⟩
    have ht0 : t ≠ 0 := fun h => h0 (h ▸ htb)
    have ht1 : t ≠ 1 := fun h => h1 (h ▸ htb)
    exact ⟨⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩, hbad htb⟩
  have hdense : ∀ t ∈ Ioo (0 : ℝ) 1 ∩ φ ⁻¹' U, t ∉ Icc (0 : ℝ) 1 ∩ φ ⁻¹' badSet M Xs F K →
      ∀ ε > 0, ∃ t' ∈ {t | t ∈ Ioo (0 : ℝ) 1 ∧ (∀ X ∈ Xs, φ t ∉ X) ∧ φ t ∉ F},
        |t' - t| < ε := by
    rintro t ⟨htI, htU⟩ htZ ε hε
    have htK : φ t ∈ K := hφK (mem_image_of_mem φ (Ioo_subset_Icc_self htI))
    have hnb : φ t ∉ badSet M Xs F K := fun h => htZ ⟨Ioo_subset_Icc_self htI, h⟩
    have hga : ∀ X ∈ insert F Xs, IsGeneralAt M K X (φ t) := by
      intro X hX
      rcases hX with rfl | hX
      · exact Or.inl fun h => hnb ⟨htK, Or.inr h⟩
      · by_contra h
        exact hnb ⟨htK, Or.inl ⟨X, hX, h⟩⟩
    have hM : φ t ∉ M := fun h => disjoint_left.1 hUM htU h
    obtain ⟨t', ht'I, ht'ε, ht'X⟩ := exists_near_notMem (hXs.insert F) (fun X hX => by
      rcases hX with rfl | hX
      · exact hF.isClosed
      · exact hXc X hX) hφ hφK hinj htI hM hga hε
    exact ⟨t', ⟨ht'I, fun X hX => ht'X X (mem_insert_of_mem F hX), ht'X F (mem_insert F Xs)⟩,
      ht'ε⟩
  obtain ⟨s, hs, hsdisj, hscover⟩ := exists_finset_Icc hZc hOo hZO hdense
  have hsub : ∀ p ∈ s, Icc p.1 p.2 ⊆ Ioo (0 : ℝ) 1 := fun p hp =>
    (hs p hp).2.2.2.trans inter_subset_left
  have hinj' : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1, φ a = φ b → a = b := by
    intro a ha b hb h
    rcases hinj a (Ioo_subset_Icc_self ha) b (Ioo_subset_Icc_self hb) h with h | h | h
    · exact h
    · linarith [ha.1, h.1]
    · linarith [hb.1, h.2]
  obtain ⟨K', E, hchain, hEc, hEU, hET, h𝒜E, hdiff, hbadE⟩ :=
    exists_reflTransGen_of_arcs hlong (s.image fun p : ℝ × ℝ => φ '' Icc p.1 p.2) hK hP hT
      (by
        intro γ hγ
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hγ
        obtain ⟨hlt, hp1, hp2, hpO⟩ := hs p hp
        refine ⟨(image_mono ((hsub p hp).trans Ioo_subset_Icc_self)).trans hφK, ?_, ?_, φ p.1,
          φ p.2, ?_, hp1.2.1, hp1.2.2, hp2.2.1, hp2.2.2⟩
        · rintro _ ⟨t, ht, rfl⟩
          exact (hpO ht).2
        · refine disjoint_left.2 fun x hx hxT => ?_
          obtain ⟨t, ht, rfl⟩ := hx
          exact hφT t (hsub p hp ht) hxT
        · exact Jordan.IsArc.of_Icc hlt (hφ.mono ((hsub p hp).trans Ioo_subset_Icc_self))
            fun a ha b hb h => hinj' a (hsub p hp ha) b (hsub p hp hb) h)
      (by
        intro γ hγ γ' hγ' hne
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hγ
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hγ'
        have hpq : p ≠ q := fun h => hne (by rw [h])
        refine disjoint_left.2 fun x hx hx' => ?_
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, hab⟩ := hx'
        have hba := hinj' b (hsub q hq hb) a (hsub p hp ha) hab
        exact disjoint_left.1 (hsdisj p hp q hq hpq) ha (hba ▸ hb))
  refine ⟨K', E, hchain, hEc, hEU, hET, hdiff, hbadE, ?_⟩
  rintro x ⟨hxb, t, ht, rfl⟩
  obtain ⟨p, hp, htp⟩ := mem_iUnion₂.1 (hscover ⟨ht, hxb⟩)
  exact h𝒜E _ (Finset.mem_image_of_mem _ hp) (mem_image_of_mem φ htp)

/-! ### One circle inside `U` -/

/-- A circle of `K` inside `U`: a swap on a short arc makes a point off all members of `Xs` and
off `F`; the rest of the new circle is an arc with end points near that point, which is cleaned
by the long arc lemma. -/
private theorem exists_reflTransGen_of_circle [T2Space S] {Xs Ps : Set (Set S)} {F U : Set S}
    (hXs : Xs.Finite) (hXc : ∀ X ∈ Xs, IsClosed X) (hPs : Ps ⊆ Xs) (hF : F.Finite)
    (hU : IsOpen U) (hUM : Disjoint U M) (hsw : Swap M Xs Ps F U)
    (hlong : LongArc M Xs Ps F U) {K T : Set S} (hK : IsSimpleDiagram M K)
    (hP : ∀ X ∈ Ps, InGeneralPosition M K X) (hT : IsClosed T) {φ : ℝ → S}
    (hφ : ContinuousOn φ (Icc 0 1)) (hφK : φ '' Icc 0 1 ⊆ K)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, φ s = φ t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (h01 : φ 0 = φ 1) (hφU : φ '' Icc 0 1 ⊆ U) (hφT : Disjoint (φ '' Icc 0 1) T) :
    ∃ K' E, Relation.ReflTransGen (IsStep M Ps U) K K' ∧ IsClosed E ∧ E ⊆ U ∧ Disjoint E T ∧
      K' \ E = K \ E ∧ Disjoint (badSet M Xs F K') E ∧ φ '' Icc 0 1 ⊆ E := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ K ∧ φ t ∈ U ∧ φ t ∉ T ∧ φ t ∉ M := fun t ht =>
    ⟨hφK (mem_image_of_mem φ ht), hφU (mem_image_of_mem φ ht),
      fun h => disjoint_left.1 hφT (mem_image_of_mem φ ht) h,
      fun h => disjoint_left.1 hUM (hφU (mem_image_of_mem φ ht)) h⟩
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hx₀K, hx₀U, hx₀T, hx₀M⟩ := hmem (1 / 2) (Ioo_subset_Icc_self hhalf)
  -- a planar chart at the point of parameter `1 / 2`, and a window of parameters around it
  obtain ⟨e, hx₀e⟩ : ∃ e : OpenPartialHomeomorph S ℂ, φ (1 / 2) ∈ e.source := by
    rcases hK.1.unmarked _ hx₀K hx₀M with ⟨e, he, -⟩ | ⟨e, he, -⟩ <;> exact ⟨e, he⟩
  have hVo : IsOpen (e.source ∩ U ∩ Tᶜ) := (e.open_source.inter hU).inter hT.isOpen_compl
  have hcont : ContinuousAt φ (1 / 2) := hφ.continuousAt (Icc_mem_nhds hhalf.1 hhalf.2)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (hcont (hVo.mem_nhds ⟨⟨hx₀e, hx₀U⟩, hx₀T⟩)) (Ioo_mem_nhds hhalf.1 hhalf.2))
  have hball : ∀ t : ℝ, |t - 1 / 2| < ε → φ t ∈ e.source ∩ U ∩ Tᶜ ∧ t ∈ Ioo (0 : ℝ) 1 :=
    fun t ht => hb (by rwa [Metric.mem_ball, Real.dist_eq])
  -- the end points of the short arc, off the members of `Ps`
  have hPsfin : Ps.Finite := hXs.subset hPs
  have hPsc : ∀ X ∈ Ps, IsClosed X := fun X hX => hXc X (hPs hX)
  have hgaP : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X ∈ Ps, IsGeneralAt M K X (φ t) := fun t ht X hX =>
    (hP X hX).isGeneralAt (hmem t ht).1
  have h₁ : |(1 / 2 - ε / 2) - 1 / 2| < ε := by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have h₂ : |(1 / 2 + ε / 2) - 1 / 2| < ε := by
    rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hq : (0 : ℝ) < ε / 4 := by positivity
  obtain ⟨tc, htcI, htc, hcP⟩ := exists_near_notMem hPsfin hPsc hφ hφK hinj (hball _ h₁).2
    (hmem _ (Ioo_subset_Icc_self (hball _ h₁).2)).2.2.2
    (hgaP _ (Ioo_subset_Icc_self (hball _ h₁).2)) hq
  obtain ⟨td, htdI, htd, hdP⟩ := exists_near_notMem hPsfin hPsc hφ hφK hinj (hball _ h₂).2
    (hmem _ (Ioo_subset_Icc_self (hball _ h₂).2)).2.2.2
    (hgaP _ (Ioo_subset_Icc_self (hball _ h₂).2)) hq
  rw [abs_lt] at htc htd
  have hcd : tc < td := by linarith
  have hwin : ∀ t ∈ Icc tc td, φ t ∈ e.source ∩ U ∩ Tᶜ := fun t ht =>
    (hball t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])).1
  have hinjOn : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → (0 < a ∨ b < 1) → InjOn φ (Icc a b) := by
    intro a b ha hb hab s hs t ht h
    rcases hinj s ⟨ha.trans hs.1, hs.2.trans hb⟩ t ⟨ha.trans ht.1, ht.2.trans hb⟩ h with
      h | h | h
    · exact h
    · rcases hab with h' | h'
      · linarith [hs.1, h.1]
      · linarith [ht.2, h.2]
    · rcases hab with h' | h'
      · linarith [ht.1, h.2]
      · linarith [hs.2, h.1]
  have hγ₀ : Jordan.IsArc (φ '' Icc tc td) (φ tc) (φ td) :=
    Jordan.IsArc.of_Icc hcd (hφ.mono (Icc_subset_Icc htcI.1.le htdI.2.le))
      (hinjOn tc td htcI.1.le htdI.2.le (Or.inl htcI.1))
  -- the swap
  obtain ⟨B, K₁, A, s, hstep, hBc, hBV, hKB, hdiffB, hA, hK₁B, hsA, hsc, hsd, hsX, hsF⟩ :=
    hsw hK hP hVo (fun x hx => hx.1.2) ⟨e, fun x hx => hx.1.1⟩ hγ₀
      ((image_mono (Icc_subset_Icc htcI.1.le htdI.2.le)).trans hφK)
      (by rintro _ ⟨t, ht, rfl⟩; exact hwin t ht) hcP hdP
  have hK₁ : IsSimpleDiagram M K₁ := by
    obtain ⟨B', C', hm, -⟩ := hstep
    exact hm.isSimpleDiagram hK
  have hP₁ : ∀ X ∈ Ps, InGeneralPosition M K₁ X := by
    obtain ⟨B', C', -, -, -, h⟩ := hstep
    exact h
  have hmemB : ∀ x, x ∉ B → (x ∈ K₁ ↔ x ∈ K) := fun x hx =>
    ⟨fun h => ((Set.ext_iff.1 hdiffB x).1 ⟨h, hx⟩).1,
      fun h => ((Set.ext_iff.1 hdiffB x).2 ⟨h, hx⟩).1⟩
  -- a piece of the new arc around `s` off all members of `Xs` and off `F`
  obtain ⟨a, ha, hainj, rfl, ha0, ha1⟩ := hA
  obtain ⟨ts, hts, rfl⟩ := hsA
  have hts0 : ts ≠ 0 := fun h => hsc (by rw [h, ha0])
  have hts1 : ts ≠ 1 := fun h => hsd (by rw [h, ha1])
  have htsI : ts ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hts.1 (Ne.symm hts0), lt_of_le_of_ne hts.2 hts1⟩
  have hNo : IsOpen ((⋂ X ∈ Xs, Xᶜ) ∩ Fᶜ) :=
    (hXs.isOpen_biInter fun X hX => (hXc X hX).isOpen_compl).inter hF.isClosed.isOpen_compl
  have hsN : a ts ∈ (⋂ X ∈ Xs, Xᶜ) ∩ Fᶜ := ⟨mem_iInter₂.2 fun X hX => hsX X hX, hsF⟩
  have hconta : ContinuousAt a ts := ha.continuousAt (Icc_mem_nhds htsI.1 htsI.2)
  obtain ⟨η, hη, hbη⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (hconta (hNo.mem_nhds hsN)) (Ioo_mem_nhds htsI.1 htsI.2))
  have hballη : ∀ t : ℝ, |t - ts| < η → a t ∈ (⋂ X ∈ Xs, Xᶜ) ∩ Fᶜ ∧ t ∈ Ioo (0 : ℝ) 1 :=
    fun t ht => hbη (by rwa [Metric.mem_ball, Real.dist_eq])
  have hclean : ∀ t : ℝ, |t - ts| < η → (∀ X ∈ Xs, a t ∉ X) ∧ a t ∉ F := fun t ht =>
    ⟨fun X hX => mem_iInter₂.1 (hballη t ht).1.1 X hX, (hballη t ht).1.2⟩
  have ht₁ : |(ts - η / 2) - ts| < η := by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hη)]
    exact half_lt_self hη
  have ht₂ : |(ts + η / 2) - ts| < η := by
    rw [add_sub_cancel_left, abs_of_pos (half_pos hη)]
    exact half_lt_self hη
  have ht₁I := (hballη _ ht₁).2
  have ht₂I := (hballη _ ht₂).2
  -- the four arcs
  have hA₁ : Jordan.IsArc (a '' Icc 0 (ts - η / 2)) (a 0) (a (ts - η / 2)) :=
    Jordan.IsArc.of_Icc ht₁I.1 (ha.mono (Icc_subset_Icc le_rfl ht₁I.2.le))
      (hainj.mono (Icc_subset_Icc le_rfl ht₁I.2.le))
  have hA₂ : Jordan.IsArc (a '' Icc (ts + η / 2) 1) (a (ts + η / 2)) (a 1) :=
    Jordan.IsArc.of_Icc ht₂I.2 (ha.mono (Icc_subset_Icc ht₂I.1.le le_rfl))
      (hainj.mono (Icc_subset_Icc ht₂I.1.le le_rfl))
  have hQ₁ : Jordan.IsArc (φ '' Icc td 1) (φ td) (φ 1) :=
    Jordan.IsArc.of_Icc htdI.2 (hφ.mono (Icc_subset_Icc htdI.1.le le_rfl))
      (hinjOn td 1 htdI.1.le le_rfl (Or.inl htdI.1))
  have hQ₂ : Jordan.IsArc (φ '' Icc 0 tc) (φ 0) (φ tc) :=
    Jordan.IsArc.of_Icc htcI.1 (hφ.mono (Icc_subset_Icc le_rfl htcI.2.le))
      (hinjOn 0 tc le_rfl htcI.2.le (Or.inr htcI.2))
  have haB : ∀ u ∈ Icc (0 : ℝ) 1, a u ∈ B := fun u hu =>
    (hK₁B ▸ mem_image_of_mem a hu : a u ∈ K₁ ∩ B).2
  -- the old circle meets the disc only in the short arc
  have hQB₁ : ∀ t ∈ Icc td 1, φ t ∈ B → t = td := by
    intro t ht htB
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨htdI.1.le.trans ht.1, ht.2⟩
    obtain ⟨u, hu, hut⟩ : φ t ∈ φ '' Icc tc td := hKB ▸ ⟨(hmem t ht').1, htB⟩
    rcases hinj u ⟨htcI.1.le.trans hu.1, hu.2.trans htdI.2.le⟩ t ht' hut with h | h | h
    · exact le_antisymm (h ▸ hu.2) ht.1
    · linarith [hu.1, htcI.1, h.1]
    · linarith [hu.2, htdI.2, h.1]
  have hQB₂ : ∀ t ∈ Icc 0 tc, φ t ∈ B → t = tc := by
    intro t ht htB
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans htcI.2.le⟩
    obtain ⟨u, hu, hut⟩ : φ t ∈ φ '' Icc tc td := hKB ▸ ⟨(hmem t ht').1, htB⟩
    rcases hinj u ⟨htcI.1.le.trans hu.1, hu.2.trans htdI.2.le⟩ t ht' hut with h | h | h
    · exact le_antisymm ht.2 (h ▸ hu.1)
    · linarith [hu.1, htcI.1, h.1]
    · linarith [hu.2, htdI.2, h.1]
  -- the long arc
  have hint₁ : a '' Icc (ts + η / 2) 1 ∩ φ '' Icc td 1 = {φ td} := by
    ext x
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, t, ht, htu⟩
      have h := hQB₁ t ht (htu ▸ haB u ⟨ht₂I.1.le.trans hu.1, hu.2⟩)
      rw [← htu, h]
      exact rfl
    · intro hx
      rw [mem_singleton_iff] at hx
      rw [hx]
      exact ⟨⟨1, ⟨ht₂I.2.le, le_rfl⟩, ha1⟩, td, ⟨le_rfl, htdI.2.le⟩, rfl⟩
  have hint₂ : (a '' Icc (ts + η / 2) 1 ∪ φ '' Icc td 1) ∩ φ '' Icc 0 tc = {φ 1} := by
    ext x
    constructor
    · rintro ⟨⟨u, hu, rfl⟩ | ⟨t', ht', rfl⟩, t, ht, htu⟩
      · exfalso
        have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨ht₂I.1.le.trans hu.1, hu.2⟩
        have h := hQB₂ t ht (htu ▸ haB u hu')
        rw [h, ← ha0] at htu
        have := hainj ⟨le_rfl, zero_le_one⟩ hu' htu
        linarith [hu.1, ht₂I.1]
      · rcases hinj t' ⟨htdI.1.le.trans ht'.1, ht'.2⟩ t ⟨ht.1, ht.2.trans htcI.2.le⟩ htu.symm
          with h | h | h
        · linarith [ht'.1, ht.2]
        · linarith [ht'.1, htdI.1, h.1]
        · rw [h.1]
          exact rfl
    · intro hx
      rw [mem_singleton_iff] at hx
      rw [hx]
      exact ⟨Or.inr ⟨1, ⟨htdI.2.le, le_rfl⟩, rfl⟩, 0, ⟨le_rfl, htcI.1.le⟩, h01⟩
  have hint₃ : (a '' Icc (ts + η / 2) 1 ∪ φ '' Icc td 1 ∪ φ '' Icc 0 tc) ∩
      a '' Icc 0 (ts - η / 2) = {φ tc} := by
    ext x
    constructor
    · rintro ⟨(⟨u, hu, rfl⟩ | ⟨t', ht', rfl⟩) | ⟨t', ht', rfl⟩, v, hv, hvu⟩
      · exfalso
        have := hainj ⟨hv.1, hv.2.trans ht₁I.2.le⟩ ⟨ht₂I.1.le.trans hu.1, hu.2⟩ hvu
        linarith [hv.2, hu.1]
      · exfalso
        have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.trans ht₁I.2.le⟩
        have h := hQB₁ t' ht' (hvu ▸ haB v hv')
        rw [h, ← ha1] at hvu
        have := hainj hv' ⟨zero_le_one, le_rfl⟩ hvu
        linarith [hv.2, ht₁I.2]
      · have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.trans ht₁I.2.le⟩
        have h := hQB₂ t' ht' (hvu ▸ haB v hv')
        rw [h]
        exact rfl
    · intro hx
      rw [mem_singleton_iff] at hx
      rw [hx]
      exact ⟨Or.inr ⟨tc, ⟨htcI.1.le, le_rfl⟩, rfl⟩, 0, ⟨le_rfl, ht₁I.1.le⟩, ha0⟩
  have hlongarc : Jordan.IsArc (a '' Icc (ts + η / 2) 1 ∪ φ '' Icc td 1 ∪ φ '' Icc 0 tc ∪
      a '' Icc 0 (ts - η / 2)) (a (ts + η / 2)) (a (ts - η / 2)) :=
    (((ha1 ▸ hA₂).union hQ₁ hint₁).union (h01 ▸ hQ₂) hint₂).union (ha0 ▸ hA₁) hint₃
  have hQK₁ : ∀ t ∈ Icc (0 : ℝ) 1, (t ≤ tc ∨ td ≤ t) → φ t ∈ K₁ := by
    intro t ht htt
    by_cases htB : φ t ∈ B
    · rcases htt with h | h
      · rw [hQB₂ t ⟨ht.1, h⟩ htB, ← ha0]
        exact (hK₁B ▸ mem_image_of_mem a ⟨le_rfl, zero_le_one⟩ : a 0 ∈ K₁ ∩ B).1
      · rw [hQB₁ t ⟨h, ht.2⟩ htB, ← ha1]
        exact (hK₁B ▸ mem_image_of_mem a ⟨zero_le_one, le_rfl⟩ : a 1 ∈ K₁ ∩ B).1
    · exact (hmemB _ htB).2 (hmem t ht).1
  have haK₁ : ∀ u ∈ Icc (0 : ℝ) 1, a u ∈ K₁ := fun u hu =>
    (hK₁B ▸ mem_image_of_mem a hu : a u ∈ K₁ ∩ B).1
  have hBV' : ∀ x ∈ B, x ∈ U ∧ x ∉ T := fun x hx => ⟨(hBV hx).1.2, (hBV hx).2⟩
  obtain ⟨K₂, E₂, hchain₂, hE₂c, hE₂U, hE₂T, hlongE, hdiff₂, hbad₂⟩ :=
    hlong hK₁ hP₁ hT.isOpen_compl hlongarc
      (by
        rintro x (((⟨u, hu, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨u, hu, rfl⟩)
        · exact haK₁ u ⟨ht₂I.1.le.trans hu.1, hu.2⟩
        · exact hQK₁ t ⟨htdI.1.le.trans ht.1, ht.2⟩ (Or.inr ht.1)
        · exact hQK₁ t ⟨ht.1, ht.2.trans htcI.2.le⟩ (Or.inl ht.2)
        · exact haK₁ u ⟨hu.1, hu.2.trans ht₁I.2.le⟩)
      (by
        rintro x (((⟨u, hu, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨u, hu, rfl⟩)
        · exact (hBV' _ (haB u ⟨ht₂I.1.le.trans hu.1, hu.2⟩)).1
        · exact (hmem t ⟨htdI.1.le.trans ht.1, ht.2⟩).2.1
        · exact (hmem t ⟨ht.1, ht.2.trans htcI.2.le⟩).2.1
        · exact (hBV' _ (haB u ⟨hu.1, hu.2.trans ht₁I.2.le⟩)).1)
      (by
        rintro x (((⟨u, hu, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨u, hu, rfl⟩)
        · exact (hBV' _ (haB u ⟨ht₂I.1.le.trans hu.1, hu.2⟩)).2
        · exact (hmem t ⟨htdI.1.le.trans ht.1, ht.2⟩).2.2.1
        · exact (hmem t ⟨ht.1, ht.2.trans htcI.2.le⟩).2.2.1
        · exact (hBV' _ (haB u ⟨hu.1, hu.2.trans ht₁I.2.le⟩)).2)
      (hclean _ ht₂).1 (hclean _ ht₂).2 (hclean _ ht₁).1 (hclean _ ht₁).2
  have hmem₂ : ∀ x, x ∉ E₂ → (x ∈ K₂ ↔ x ∈ K₁) := fun x hx =>
    ⟨fun h => ((Set.ext_iff.1 hdiff₂ x).1 ⟨h, hx⟩).1,
      fun h => ((Set.ext_iff.1 hdiff₂ x).2 ⟨h, hx⟩).1⟩
  refine ⟨K₂, B ∪ E₂, (Relation.ReflTransGen.single hstep).trans hchain₂, hBc.union hE₂c,
    union_subset (fun x hx => (hBV' x hx).1) hE₂U, ?_, ?_, ?_, ?_⟩
  · exact disjoint_union_left.2 ⟨disjoint_left.2 fun x hx => (hBV' x hx).2,
      disjoint_left.2 fun x hx hxT => hE₂T hx hxT⟩
  · ext x
    constructor
    · rintro ⟨hx, hxE⟩
      have h1 : x ∉ B := fun h => hxE (Or.inl h)
      have h2 : x ∉ E₂ := fun h => hxE (Or.inr h)
      exact ⟨(hmemB x h1).1 ((hmem₂ x h2).1 hx), hxE⟩
    · rintro ⟨hx, hxE⟩
      have h1 : x ∉ B := fun h => hxE (Or.inl h)
      have h2 : x ∉ E₂ := fun h => hxE (Or.inr h)
      exact ⟨(hmem₂ x h2).2 ((hmemB x h1).2 hx), hxE⟩
  · refine disjoint_left.2 fun x hx hxE => ?_
    by_cases hx2 : x ∈ E₂
    · exact disjoint_left.1 hbad₂ hx hx2
    · have hxB : x ∈ B := hxE.resolve_right hx2
      obtain ⟨hxK₁, hxbad⟩ := badSet_diff_subset hE₂c hdiff₂ ⟨hx, hx2⟩
      obtain ⟨u, hu, rfl⟩ : x ∈ a '' Icc 0 1 := hK₁B ▸ ⟨hxK₁, hxB⟩
      have hu₁ : ts - η / 2 < u := by
        by_contra h
        exact hx2 (hlongE (Or.inr ⟨u, ⟨hu.1, not_lt.1 h⟩, rfl⟩))
      have hu₂ : u < ts + η / 2 := by
        by_contra h
        exact hx2 (hlongE (Or.inl (Or.inl (Or.inl ⟨u, ⟨not_lt.1 h, hu.2⟩, rfl⟩))))
      have hcl := hclean u (by rw [abs_lt]; constructor <;> linarith)
      rcases hxbad with ⟨X, hX, hnot⟩ | hxF
      · exact hnot (Or.inl (hcl.1 X hX))
      · exact hcl.2 hxF
  · rintro _ ⟨t, ht, rfl⟩
    by_cases h1 : t ≤ tc
    · exact Or.inr (hlongE (Or.inl (Or.inr ⟨t, ⟨ht.1, h1⟩, rfl⟩)))
    · by_cases h2 : td ≤ t
      · exact Or.inr (hlongE (Or.inl (Or.inl (Or.inr ⟨t, ⟨h2, ht.2⟩, rfl⟩))))
      · exact Or.inl (hKB ▸ mem_image_of_mem φ ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩ :
          φ t ∈ K ∩ B).2

/-! ### One component curve -/

/-- One component curve `C` of `K`, a simple closed curve off the marked points or a simple arc
between marked points: finitely many crosscut moves near `C`, off a closed set `T` that meets
`C` in marked points only, remove the bad points of `K` on `C` and make no new one. -/
private theorem exists_reflTransGen_of_component [T2Space S] {Xs Ps : Set (Set S)}
    {F U : Set S} (hXs : Xs.Finite) (hXc : ∀ X ∈ Xs, IsClosed X) (hPs : Ps ⊆ Xs)
    (hF : F.Finite) (hU : IsOpen U) (hUM : Disjoint U M) (hsw : Swap M Xs Ps F U)
    (hlong : LongArc M Xs Ps F U) {K T C : Set S} (hK : IsSimpleDiagram M K)
    (hP : ∀ X ∈ Ps, InGeneralPosition M K X) (hT : IsClosed T) (hbad : badSet M Xs F K ⊆ U)
    (hCK : C ⊆ K) (hCT : C ∩ T ⊆ M)
    (hC : (C ∩ M = ∅ ∧ ∃ γ : Circle → S, IsEmbedding γ ∧ range γ = C) ∨
      ∃ γ : unitInterval → S, Continuous γ ∧ range γ = C ∧ γ 0 ∈ M ∧ γ 1 ∈ M ∧
        (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M) ∧
        ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    ∃ K' E, Relation.ReflTransGen (IsStep M Ps U) K K' ∧ IsClosed E ∧ E ⊆ U ∧ Disjoint E T ∧
      K' \ E = K \ E ∧ Disjoint (badSet M Xs F K') E ∧ badSet M Xs F K ∩ C ⊆ E := by
  rcases hC with ⟨hCM, g, hg, rfl⟩ | ⟨γ, hγ, rfl, h0, h1, hint, hinj⟩
  · -- a simple closed curve off the marked points
    have hCT' : Disjoint (range g) T := disjoint_left.2 fun x hx hxT => by
      have h : x ∈ range g ∩ M := ⟨hx, hCT ⟨hx, hxT⟩⟩
      rw [hCM] at h
      exact h
    by_cases hCU : range g ⊆ U
    · obtain ⟨φ, hφ, himg, hinj, hφ0, hφ1⟩ := exists_param_circle hg.continuous hg.injective 1
      rw [← himg] at hCK hCU hCT' ⊢
      obtain ⟨K', E, h1, h2, h3, h4, h5, h6, h7⟩ := exists_reflTransGen_of_circle hXs hXc hPs
        hF hU hUM hsw hlong hK hP hT hφ.continuousOn hCK hinj (hφ0.trans hφ1.symm) hCU hCT'
      exact ⟨K', E, h1, h2, h3, h4, h5, h6, fun x hx => h7 hx.2⟩
    · obtain ⟨x₀, ⟨w, rfl⟩, hx₀U⟩ := not_subset.1 hCU
      obtain ⟨φ, hφ, himg, hinj, hφ0, hφ1⟩ := exists_param_circle hg.continuous hg.injective w
      have hnb : g w ∉ badSet M Xs F K := fun h => hx₀U (hbad h)
      rw [← himg] at hCK hCT' ⊢
      exact exists_reflTransGen_of_curve hXs hXc hF hU hUM hlong hK hP hT hbad
        hφ.continuousOn hCK hinj
        (fun t ht hT' => disjoint_left.1 hCT' (mem_image_of_mem φ (Ioo_subset_Icc_self ht)) hT')
        (hφ0 ▸ hnb) (hφ1 ▸ hnb)
  · -- a simple arc between marked points
    have hπ : ∀ t ∈ Icc (0 : ℝ) 1, (Set.projIcc 0 1 zero_le_one t : ℝ) = t := fun t ht => by
      rw [Set.projIcc_of_mem _ ht]
    have himg : (fun t : ℝ => γ (Set.projIcc 0 1 zero_le_one t)) '' Icc 0 1 = range γ := by
      ext y
      constructor
      · rintro ⟨t, -, rfl⟩
        exact mem_range_self _
      · rintro ⟨t, rfl⟩
        refine ⟨t, t.2, ?_⟩
        show γ (Set.projIcc 0 1 zero_le_one (t : ℝ)) = γ t
        rw [Set.projIcc_val]
    have hnotM : ∀ x ∈ M, x ∉ badSet M Xs F K := fun x hx h =>
      disjoint_left.1 hUM (hbad h) hx
    have hval : ∀ {a b : unitInterval}, a = b → (a : ℝ) = b := fun h => congrArg Subtype.val h
    rw [← himg] at hCK ⊢
    refine exists_reflTransGen_of_curve hXs hXc hF hU hUM hlong hK hP hT hbad
      (hγ.comp continuous_projIcc).continuousOn hCK ?_ ?_ ?_ ?_
    · intro s hs t ht h
      rcases hinj _ _ h with h | h | h
      · left
        have := hval h
        rwa [hπ s hs, hπ t ht] at this
      · right; left
        have h1 := hval h.1
        have h2 := hval h.2
        rw [hπ s hs, Set.Icc.coe_zero] at h1
        rw [hπ t ht, Set.Icc.coe_one] at h2
        exact ⟨h1, h2⟩
      · right; right
        have h1 := hval h.1
        have h2 := hval h.2
        rw [hπ s hs, Set.Icc.coe_one] at h1
        rw [hπ t ht, Set.Icc.coe_zero] at h2
        exact ⟨h1, h2⟩
    · intro t ht htT
      have ht' := Ioo_subset_Icc_self ht
      refine hint (Set.projIcc 0 1 zero_le_one t) (fun h => ?_) (fun h => ?_)
        (hCT ⟨mem_range_self _, htT⟩)
      · have h1 := hval h
        rw [hπ t ht', Set.Icc.coe_zero] at h1
        linarith [ht.1]
      · have h1 := hval h
        rw [hπ t ht', Set.Icc.coe_one] at h1
        linarith [ht.2]
    · show γ (Set.projIcc 0 1 zero_le_one 0) ∉ badSet M Xs F K
      rw [Set.projIcc_left]
      exact hnotM _ h0
    · show γ (Set.projIcc 0 1 zero_le_one 1) ∉ badSet M Xs F K
      rw [Set.projIcc_right]
      exact hnotM _ h1

/-! ### All component curves -/

/-- The component curves of `K` are cleaned one after the other. -/
private theorem exists_reflTransGen_badSet_eq_empty [T2Space S] {Xs Ps : Set (Set S)}
    {F U : Set S} (hXs : Xs.Finite) (hXc : ∀ X ∈ Xs, IsClosed X) (hPs : Ps ⊆ Xs)
    (hF : F.Finite) (hU : IsOpen U) (hUM : Disjoint U M) (hsw : Swap M Xs Ps F U)
    (hlong : LongArc M Xs Ps F U) (𝒟 : Finset (Set S)) {K : Set S}
    (hK : IsSimpleDiagram M K) (hP : ∀ X ∈ Ps, InGeneralPosition M K X)
    (hbad : badSet M Xs F K ⊆ U) (hcover : badSet M Xs F K ⊆ ⋃ C ∈ 𝒟, C)
    (h𝒟K : ∀ C ∈ 𝒟, C ⊆ K) (hpair : ∀ C ∈ 𝒟, ∀ C' ∈ 𝒟, C ≠ C' → C ∩ C' ⊆ M)
    (hshape : ∀ C ∈ 𝒟, (C ∩ M = ∅ ∧ ∃ γ : Circle → S, IsEmbedding γ ∧ range γ = C) ∨
      ∃ γ : unitInterval → S, Continuous γ ∧ range γ = C ∧ γ 0 ∈ M ∧ γ 1 ∈ M ∧
        (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M) ∧
        ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    ∃ K', Relation.ReflTransGen (IsStep M Ps U) K K' ∧ badSet M Xs F K' = ∅ := by
  classical
  induction 𝒟 using Finset.induction_on generalizing K with
  | empty =>
    refine ⟨K, Relation.ReflTransGen.refl, eq_empty_of_forall_notMem fun x hx => ?_⟩
    simpa using hcover hx
  | insert C 𝒟 hC ih =>
    have hclosed : ∀ C' ∈ 𝒟, IsClosed C' := by
      intro C' hC'
      rcases hshape C' (Finset.mem_insert_of_mem hC') with ⟨-, g, hg, rfl⟩ | ⟨γ, hγ, rfl, -⟩
      · exact (isCompact_range hg.continuous).isClosed
      · exact (isCompact_range hγ).isClosed
    have hT : IsClosed (⋃ C' ∈ 𝒟, C') := isClosed_biUnion_finset hclosed
    obtain ⟨K₁, E, hchain, hEc, hEU, hET, hdiff, hbadE, hCE⟩ :=
      exists_reflTransGen_of_component hXs hXc hPs hF hU hUM hsw hlong hK hP hT hbad
        (h𝒟K C (Finset.mem_insert_self C 𝒟))
        (by
          rintro x ⟨hxC, hxT⟩
          obtain ⟨C', hC', hxC'⟩ := mem_iUnion₂.1 hxT
          have hne : C ≠ C' := fun h => hC (h ▸ hC')
          exact hpair C (Finset.mem_insert_self C 𝒟) C' (Finset.mem_insert_of_mem hC') hne
            ⟨hxC, hxC'⟩)
        (hshape C (Finset.mem_insert_self C 𝒟))
    have hsub : badSet M Xs F K₁ ⊆ badSet M Xs F K := fun x hx =>
      badSet_diff_subset hEc hdiff ⟨hx, fun hxE => disjoint_left.1 hbadE hx hxE⟩
    have hmem : ∀ x, x ∉ E → (x ∈ K₁ ↔ x ∈ K) := fun x hx =>
      ⟨fun h => ((Set.ext_iff.1 hdiff x).1 ⟨h, hx⟩).1,
        fun h => ((Set.ext_iff.1 hdiff x).2 ⟨h, hx⟩).1⟩
    obtain ⟨K₂, hchain₂, hempty⟩ := ih (isSimpleDiagram_of_reflTransGen hchain hK)
      (inGeneralPosition_of_reflTransGen hchain hP) (hsub.trans hbad)
      (by
        intro x hx
        obtain ⟨C', hC', hxC'⟩ := mem_iUnion₂.1 (hcover (hsub hx))
        rcases Finset.mem_insert.1 hC' with rfl | hC'
        · exact absurd (hCE ⟨hsub hx, hxC'⟩) fun hxE => disjoint_left.1 hbadE hx hxE
        · exact mem_iUnion₂.2 ⟨C', hC', hxC'⟩)
      (fun C' hC' x hx => (hmem x fun hxE =>
        disjoint_left.1 hET hxE (mem_iUnion₂.2 ⟨C', hC', hx⟩)).2
          (h𝒟K C' (Finset.mem_insert_of_mem hC') hx))
      (fun C₁ h₁ C₂ h₂ hne =>
        hpair C₁ (Finset.mem_insert_of_mem h₁) C₂ (Finset.mem_insert_of_mem h₂) hne)
      fun C' hC' => hshape C' (Finset.mem_insert_of_mem hC')
    exact ⟨K₂, hchain.trans hchain₂, hempty⟩

/-! ### Simultaneous general position -/

/-- The swap in the form of `Swap`. -/
private theorem swap_of_finite [T2Space S] {Xs Ps : Set (Set S)} {F U : Set S} (hXs : Xs.Finite)
    (hXss : ∀ X ∈ Xs, IsSimpleDiagram M X) (hPs : Ps ⊆ Xs) (hF : F.Finite)
    (hUM : Disjoint U M) : Swap M Xs Ps F U := by
  intro K V γ c d hK hP hV hVU hchart hγ hγK hγV hc hd
  obtain ⟨B, C, K', hmove, hBV, hKB, hKC, hXC, hK'P, -, -, s, hs, hsX, hsF⟩ :=
    exists_isCrosscutMove_isGeneralAt hK hXs hXss hPs hP hF hV (hUM.mono_left hVU) hchart hγ hγK
      hγV hc hd isOpen_univ (mem_univ c) (mem_univ d)
  have hcC : c ∈ C := (hKC ▸ mem_insert c {d} : c ∈ K ∩ C).2
  have hdC : d ∈ C := (hKC ▸ mem_insert_of_mem c rfl : d ∈ K ∩ C).2
  refine ⟨B, K', K' ∩ B, s, ⟨B, C, hmove, hBV.trans hVU, fun X hX => ⟨hXC X hX, ?_⟩, hK'P⟩,
    hmove.isDisk.isCompact.isClosed, hBV, hKB, ?_, hmove.isArc_inter_of_inter_eq hKC, rfl,
    ⟨hs.1, hs.2.1⟩, fun h => hs.2.2 (h ▸ hcC), fun h => hs.2.2 (h ▸ hdC), hsX, hsF⟩
  · refine eq_empty_of_forall_notMem fun y hy => ?_
    have hy' : y ∈ K ∩ C := ⟨hy.1.2, hy.2⟩
    rw [hKC] at hy'
    rcases hy' with rfl | rfl
    · exact hc X hX hy.1.1
    · exact hd X hX hy.1.1
  · ext x
    constructor
    · rintro ⟨hx, hxB⟩
      exact ⟨(hmove.mem_iff_of_notMem fun h => hxB h.1).2 hx, hxB⟩
    · rintro ⟨hx, hxB⟩
      exact ⟨(hmove.mem_iff_of_notMem fun h => hxB h.1).1 hx, hxB⟩

/-- The long arc lemma in the form of `LongArc`. -/
private theorem longArc_of_finite [T2Space S] {Xs Ps : Set (Set S)} {F U : Set S}
    (hXs : Xs.Finite) (hXss : ∀ X ∈ Xs, IsSimpleDiagram M X) (hPs : Ps ⊆ Xs) (hF : F.Finite)
    (hU : IsOpen U) (hUM : Disjoint U M) : LongArc M Xs Ps F U := by
  intro K W γ c d hK hP hW hγ hγK hγU hγW hc hcF hd hdF
  obtain ⟨n, κ, E, h0, hEc, hEUW, hγE, hstep, hgp, hdiff, hga, hdisjF⟩ :=
    exists_chain_isGeneralAt_of_isArc hK hXs hXss hPs hP hF hU hUM hW hγ hγK hγU hγW hc hcF hd
      hdF
  refine ⟨κ n, E, h0 ▸ reflTransGen_of_seq (hEUW.trans inter_subset_left) hstep hgp, hEc,
    hEUW.trans inter_subset_left, hEUW.trans inter_subset_right, hγE, hdiff, ?_⟩
  refine disjoint_left.2 fun x hx hxE => ?_
  obtain ⟨hxK, ⟨X, hX, hnot⟩ | hxF⟩ := hx
  · exact hnot (hga X hX x ⟨hxK, hxE⟩)
  · exact disjoint_left.1 hdisjF ⟨hxK, hxE⟩ hxF

/-- **Simultaneous general position by crosscut moves.**  Let `K` be a simple
diagram, `Xs` a finite family of simple diagrams, `Ps ⊆ Xs` those with which `K` is already in
general position, `U` an open set without marked points, `F ⊆ U` a finite set, and suppose that
`K` is in general position with every member of `Xs` at its points outside a subset `Q` of `U`.
Then finitely many crosscut moves in discs inside `U`, the boundary circle of each disc being in
general position with every member of `Ps` and passing through no common point with it, lead
from `K` to a diagram in general position with every member of `Xs` and missing `F`; every
diagram of the chain is in general position with every member of `Ps`.

The points of `K` at which `K` is not in general position with some member, or which lie in
`F`, form a closed set inside `U`.  On each component curve of `K`, a simple closed curve off
the marked points or a simple arc between marked points, this set lies in finitely many
disjoint arcs inside `U` whose end points are off all members and off `F`, unless the curve is a
circle inside `U`; the arcs are treated one after the other by the long arc lemma
(`MarkedSurface.exists_chain_isGeneralAt_of_isArc`).  On a circle inside `U` a swap on a
short arc (`MarkedSurface.exists_isCrosscutMove_isGeneralAt`) first makes a point off all
members, and the rest of the circle is one long arc. -/
theorem exists_chain_inGeneralPosition [T2Space S] {K : Set S} (hK : IsSimpleDiagram M K)
    {Xs Ps : Set (Set S)} (hXs : Xs.Finite) (hXss : ∀ X ∈ Xs, IsSimpleDiagram M X)
    (hPs : Ps ⊆ Xs) (hP : ∀ X ∈ Ps, InGeneralPosition M K X) {F U Q : Set S} (hF : F.Finite)
    (hFU : F ⊆ U) (hU : IsOpen U) (hUM : Disjoint U M) (hQU : Q ⊆ U)
    (hgen : ∀ X ∈ Xs, ∀ x ∈ K, x ∉ Q → IsGeneralAt M K X x) :
    ∃ (n : ℕ) (κ : ℕ → Set S), κ 0 = K ∧
      (∀ i < n, ∃ B C, IsCrosscutMove M B C (κ i) (κ (i + 1)) ∧ B ⊆ U ∧
        ∀ X ∈ Ps, InGeneralPosition M X C ∧ X ∩ κ i ∩ C = ∅) ∧
      (∀ i ≤ n, ∀ X ∈ Ps, InGeneralPosition M (κ i) X) ∧
      (∀ X ∈ Xs, InGeneralPosition M (κ n) X) ∧ Disjoint (κ n) F := by
  have hXc : ∀ X ∈ Xs, IsClosed X := fun X hX => (hXss X hX).1.isCompact.isClosed
  have hbad : badSet M Xs F K ⊆ U := by
    rintro x ⟨hxK, ⟨X, hX, hnot⟩ | hxF⟩
    · exact hQU (by_contra fun hxQ => hnot (hgen X hX x hxK hxQ))
    · exact hFU hxF
  obtain ⟨𝒞, h𝒞fin, h𝒞, hpair, hshape⟩ := hK.1.exists_finite_simple_curves hK.2
  obtain ⟨K', hchain, hempty⟩ := exists_reflTransGen_badSet_eq_empty hXs hXc hPs hF hU hUM
    (swap_of_finite hXs hXss hPs hF hUM) (longArc_of_finite hXs hXss hPs hF hU hUM)
    h𝒞fin.toFinset hK hP hbad
    (by
      intro x hx
      obtain ⟨C, hC, hxC⟩ : x ∈ ⋃₀ 𝒞 := h𝒞 ▸ hx.1
      exact mem_iUnion₂.2 ⟨C, h𝒞fin.mem_toFinset.2 hC, hxC⟩)
    (fun C hC => h𝒞 ▸ subset_sUnion_of_mem (h𝒞fin.mem_toFinset.1 hC))
    (fun C hC C' hC' hne =>
      hpair C (h𝒞fin.mem_toFinset.1 hC) C' (h𝒞fin.mem_toFinset.1 hC') hne)
    fun C hC => hshape C (h𝒞fin.mem_toFinset.1 hC)
  obtain ⟨n, κ, h0, hn, hstep, hgp⟩ := exists_seq_of_reflTransGen hchain hP
  have hK' : IsSimpleDiagram M K' := isSimpleDiagram_of_reflTransGen hchain hK
  refine ⟨n, κ, h0, hstep, hgp, fun X hX => ?_, ?_⟩
  · rw [hn]
    refine inGeneralPosition_of_forall_isGeneralAt hK'.1 (hXss X hX).1 fun x hx => ?_
    by_contra hnot
    have : x ∈ badSet M Xs F K' := ⟨hx, Or.inl ⟨X, hX, hnot⟩⟩
    rw [hempty] at this
    exact this
  · rw [hn]
    refine disjoint_left.2 fun x hx hxF => ?_
    have : x ∈ badSet M Xs F K' := ⟨hx, Or.inr hxF⟩
    rw [hempty] at this
    exact this

end MarkedSurface
