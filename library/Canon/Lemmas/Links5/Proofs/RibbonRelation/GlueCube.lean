/-
Exchanging what a closed ribbon graph shows in the cube of a chart.
-/
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Glue
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube

/-!
# Exchanging the content of a cube

When two graphs show the same below and above the cube of a chart and keep off its sides, what the
first shows in the cube can be exchanged for what the second shows there.

## Main results

* `Links5.RibbonRelation.exists_glue_cube`
-/

universe u v w

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Links5.RibbonRelation

open Canon (ClosedEmbeddedRibbonGraph EmbeddedRibbonGraph ManifoldOrientation TangleEnd)
open Canon.Skein (IsPositiveEmbedding RibbonPicture RibbonPoint closedBox closedBox_subset_columnBox
  columnBox columnBox_subset isCompact_columnBox)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {φ : EuclideanSpace ℝ (Fin 3) → M} {δ : ℝ}

/-- The open cube lies in the closed one. -/
theorem subset_closedBox : {z : EuclideanSpace ℝ (Fin 3) | ∀ k, |z k| < 1} ⊆ closedBox :=
  fun _ hz k => (hz k).le

/-- The graph keeps off the sides of the column of the chart between the heights `±(1 + δ)`, and its
coupons lie in the open cube or off the column. -/
structure KeepsOffSides (φ : EuclideanSpace ℝ (Fin 3) → M) (δ : ℝ)
    (T : EmbeddedRibbonGraph κ Coupon I M) : Prop where
  abs_lt : ∀ z ∈ columnBox (-(1 + δ)) (1 + δ), φ z ∈ (RibbonPicture.ofGraph T).ribbonSet →
    |z 0| < 1 ∧ |z 2| < 1
  coupon : ∀ c, (∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.coupon c p ∈ φ '' {z | ∀ k, |z k| < 1}) ∨
    ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.coupon c p ∉ φ '' columnBox (-(1 + δ)) (1 + δ)

/-- Keeping off the sides of a column keeps off those of a lower one. -/
theorem KeepsOffSides.mono {T : EmbeddedRibbonGraph κ Coupon I M} {δ' : ℝ}
    (h : KeepsOffSides φ δ' T) (hle : δ ≤ δ') : KeepsOffSides φ δ T := by
  have hsub : columnBox (-(1 + δ)) (1 + δ) ⊆ columnBox (-(1 + δ')) (1 + δ') :=
    columnBox_subset (by linarith) (by linarith)
  exact ⟨fun z hz => h.abs_lt z (hsub hz),
    fun c => (h.coupon c).imp_right fun h p hp hm => h p hp (image_mono hsub hm)⟩

variable {T S R : EmbeddedRibbonGraph κ Coupon I M} (hT : KeepsOffSides φ δ T)
  (hS : KeepsOffSides φ δ S)

include hT hS in
/-- A graph with its points and coupons in two that keep off the sides keeps off the sides. -/
theorem KeepsOffSides.of_subset
    (h : ∀ z, φ z ∈ (RibbonPicture.ofGraph R).ribbonSet →
      φ z ∈ (RibbonPicture.ofGraph T).ribbonSet ∨ φ z ∈ (RibbonPicture.ofGraph S).ribbonSet)
    (hc : (RibbonPicture.ofGraph R).coupons ⊆
      (RibbonPicture.ofGraph T).coupons ∪ (RibbonPicture.ofGraph S).coupons) :
    KeepsOffSides φ δ R where
  abs_lt z hz hzR := (h z hzR).elim (hT.abs_lt z hz) (hS.abs_lt z hz)
  coupon c := by
    obtain ⟨G, hG, k, hk⟩ : ∃ G, KeepsOffSides φ δ G ∧
        ((fun p : Icc (0 : ℝ × ℝ) 1 => R.coupon c p), R.label c) ∈
          (RibbonPicture.ofGraph G).coupons :=
      (hc ⟨c, rfl⟩).elim (fun h => ⟨T, hT, h⟩) fun h => ⟨S, hS, h⟩
    have e : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.coupon k p = R.coupon c p := fun p hp =>
      congrFun (congrArg Prod.fst hk) ⟨p, hp⟩
    exact (hG.coupon k).imp (fun h p hp => e p hp ▸ h p hp) fun h p hp => e p hp ▸ h p hp

variable (hag : ∀ d : RibbonPoint κ I M,
    d.framed.proj ∈ φ '' {z ∈ columnBox (-(1 + δ)) (1 + δ) | 1 ≤ |z 1|} →
      (d ∈ (RibbonPicture.ofGraph T).ribbons ↔ d ∈ (RibbonPicture.ofGraph S).ribbons))
  (hR : RibbonPicture.ofGraph R = ((RibbonPicture.ofGraph T).restrict (φ '' closedBox)ᶜ).union
    ((RibbonPicture.ofGraph S).restrict (φ '' closedBox)))

include hT hS hR

/-- A graph put together from two that keep off the sides keeps off the sides. -/
theorem KeepsOffSides.of_union : KeepsOffSides φ δ R := by
  refine hT.of_subset hS (fun z ⟨d, hd, hdz⟩ => ?_) fun c hc => ?_
  · rw [hR] at hd
    exact hd.imp (fun h => ⟨d, h.1, hdz⟩) fun h => ⟨d, h.1, hdz⟩
  · rw [hR] at hc
    exact hc.imp And.left And.left

include hag

/-- Off the open cube the graph put together is the first one. -/
theorem restrict_compl_of_union (hδ : 0 < δ) :
    (RibbonPicture.ofGraph R).restrict (φ '' {z | ∀ k, |z k| < 1})ᶜ =
      (RibbonPicture.ofGraph T).restrict (φ '' {z | ∀ k, |z k| < 1})ᶜ := by
  have hrow : ∀ {G : EmbeddedRibbonGraph κ Coupon I M}, KeepsOffSides φ δ G →
      ∀ d ∈ (RibbonPicture.ofGraph G).ribbons, d.framed.proj ∉ φ '' {z | ∀ k, |z k| < 1} →
        d.framed.proj ∈ φ '' closedBox → (d ∈ (RibbonPicture.ofGraph T).ribbons ↔
          d ∈ (RibbonPicture.ofGraph S).ribbons) := fun hG d hd hn ⟨z, hz, hzd⟩ => by
    have hzC := closedBox_subset_columnBox hδ.le hz
    obtain ⟨h0, h2⟩ := hG.abs_lt z hzC ⟨d, hd, hzd.symm⟩
    refine hag d ⟨z, ⟨hzC, not_lt.1 fun h1 => hn ⟨z, fun k => ?_, hzd⟩⟩, hzd⟩
    fin_cases k
    exacts [h0, h1, h2]
  rw [hR]
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (Set.ext fun c => ⟨?_, ?_⟩)
  · rintro ⟨⟨hd, -⟩ | ⟨hd, hm⟩, hn⟩
    exacts [⟨hd, hn⟩, ⟨(hrow hS d hd hn hm).2 hd, hn⟩]
  · rintro ⟨hd, hn⟩
    by_cases hm : d.framed.proj ∈ φ '' closedBox
    exacts [⟨.inr ⟨(hrow hT d hd hn hm).1 hd, hm⟩, hn⟩, ⟨.inl ⟨hd, hm⟩, hn⟩]
  · rintro ⟨⟨hc, -⟩ | ⟨⟨k, rfl⟩, p, hp⟩, q, hq⟩
    · exact ⟨hc, q, hq⟩
    · exact (hS.coupon k).elim (fun h => absurd (h q q.2) hq)
        fun h => absurd (image_mono (closedBox_subset_columnBox hδ.le) hp) (h p p.2)
  · rintro ⟨⟨k, rfl⟩, q, hq⟩
    exact ⟨.inl ⟨⟨k, rfl⟩, q, (hT.coupon k).elim (fun h => absurd (h q q.2) hq)
      fun h hm => h q q.2 (image_mono (closedBox_subset_columnBox hδ.le) hm)⟩, q, hq⟩

omit hT hS hag hR

/-- **The content of a cube can be exchanged** for that of a graph that shows the same below and
above the cube, where it has finitely many points at each height. -/
theorem exists_glue_cube [FiniteDimensional ℝ E] [T2Space M] {o : ManifoldOrientation I M}
    (hφ : IsPositiveEmbedding o φ) (hδ : 0 < δ)
    {T : ClosedEmbeddedRibbonGraph κ Coupon I M} {S : EmbeddedRibbonGraph κ Coupon I M}
    (hT : KeepsOffSides φ δ T.1) (hS : KeepsOffSides φ δ S)
    (hSf : ∀ i b k, S.endpoint (i, b) = Sum.inr k →
      (S.edge i ((b : ℕ) : ℝ)).proj ∉ φ '' {z | |z 1| < 1 + δ})
    (hX : {z ∈ columnBox (-(1 + δ)) (1 + δ) | |z 1| = 1 + δ / 2 ∧
      φ z ∈ (RibbonPicture.ofGraph S).ribbonSet}.Finite)
    (hag : ∀ d : RibbonPoint κ I M,
      d.framed.proj ∈ φ '' {z ∈ columnBox (-(1 + δ)) (1 + δ) | 1 ≤ |z 1|} →
        (d ∈ (RibbonPicture.ofGraph T.1).ribbons ↔ d ∈ (RibbonPicture.ofGraph S).ribbons)) :
    ∃ R : ClosedEmbeddedRibbonGraph κ Coupon I M, RibbonPicture.ofGraph R.1 =
      ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ).union
        ((RibbonPicture.ofGraph S).restrict (φ '' closedBox)) := by
  have hinj := hφ.1.injective
  set c := 1 + δ / 2 with hc
  set C := columnBox (-(1 + δ)) (1 + δ)
  set U₀ : Set (EuclideanSpace ℝ (Fin 3)) := {z | |z 0| < 1 ∧ |z 1| < c ∧ |z 2| < 1}
  have hU : IsOpen (φ '' U₀) := hφ.1.isOpenMap _ (by
    simp only [U₀, ofPred_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)))
  have hUC : U₀ ⊆ C := fun z hz => ⟨hz.1.le, hz.2.2.le, abs_le.1 (hz.2.1.le.trans (by linarith))⟩
  have hBU : {z : EuclideanSpace ℝ (Fin 3) | ∀ k, |z k| < 1} ⊆ U₀ := fun z hz =>
    ⟨hz 0, (hz 1).trans (by linarith), hz 2⟩
  classical
  set X : Finset M := hX.toFinset.image φ
  have hXmem : ∀ p ∈ (X : Set M), ∃ z ∈ C, |z 1| = c ∧ φ z ∈ (RibbonPicture.ofGraph S).ribbonSet ∧
      φ z = p := fun p hp => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    obtain ⟨h1, h2, h3⟩ := hX.mem_toFinset.1 hz
    exact ⟨z, h1, h2, h3, rfl⟩
  have hinC : ∀ z : EuclideanSpace ℝ (Fin 3), |z 0| < 1 → |z 2| < 1 → |z 1| = c →
      φ z ∈ (RibbonPicture.ofGraph S).ribbonSet → φ z ∈ (X : Set M) := fun z h0 h2 h1 hz =>
    Finset.mem_coe.2 (Finset.mem_image_of_mem φ (hX.mem_toFinset.2
      ⟨⟨h0.le, h2.le, abs_le.1 (h1.le.trans (by linarith))⟩, h1, hz⟩))
  have hclose : ∀ {G : EmbeddedRibbonGraph κ Coupon I M}, KeepsOffSides φ δ G →
      (∀ z ∈ C, |z 1| = c → φ z ∈ (RibbonPicture.ofGraph G).ribbonSet →
        φ z ∈ (RibbonPicture.ofGraph S).ribbonSet) →
      closure ((RibbonPicture.ofGraph G).ribbonSet ∩ φ '' U₀) ∩
        (RibbonPicture.ofGraph G).ribbonSet ⊆ φ '' U₀ ∪ X := by
    rintro G hG hGS p ⟨hp, hpG⟩
    obtain ⟨z, hz, rfl⟩ := closure_minimal (inter_subset_right.trans (image_mono fun z hz =>
      (⟨hz.1.le, hz.2.2.le, abs_le.1 hz.2.1.le⟩ : z ∈ columnBox (-c) c)))
      ((isCompact_columnBox _ _).image hφ.1.continuous).isClosed hp
    have hzC : z ∈ C := columnBox_subset (by linarith) (by linarith) hz
    obtain ⟨h0, h2⟩ := hG.abs_lt z hzC hpG
    rcases (abs_le.2 hz.2.2).lt_or_eq with h1 | h1
    · exact .inl (mem_image_of_mem φ ⟨h0, h1, h2⟩)
    · exact .inr (hinC z h0 h2 h1 (hGS z hzC h1 hpG))
  have hcpn : ∀ {G : EmbeddedRibbonGraph κ Coupon I M}, KeepsOffSides φ δ G → ∀ k,
      (∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.coupon k p ∈ φ '' U₀) ∨
        ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.coupon k p ∉ φ '' U₀ ∪ X := fun hG k =>
    (hG.coupon k).imp (fun h p hp => image_mono hBU (h p hp)) fun h p hp hm =>
      h p hp (hm.elim (fun hm => image_mono hUC hm) fun hm => by
        obtain ⟨z, hz, -, -, hzp⟩ := hXmem _ hm
        exact hzp ▸ mem_image_of_mem φ hz)
  obtain ⟨R, hR⟩ := RibbonPicture.exists_glue T S hU X
    (disjoint_left.2 fun p hp ⟨z, hz, hzp⟩ => by
      obtain ⟨z', -, h1, -, rfl⟩ := hXmem p hp
      exact hz.2.1.ne (hinj hzp ▸ h1))
    (hclose hT fun z hz h1 ⟨d, hd, hdz⟩ => ⟨d, (hag d ⟨z, ⟨hz, by linarith⟩, hdz.symm⟩).1 hd, hdz⟩)
    (hclose hS fun z _ _ h => h) (hcpn hT) (hcpn hS)
    (fun i b k hk hm => hSf i b k hk (hm.elim (fun hm => image_mono (fun z hz =>
      hz.2.1.trans (by linarith)) hm) fun hm => by
        obtain ⟨z, -, h1, -, hzp⟩ := hXmem _ hm
        exact hzp ▸ mem_image_of_mem φ (show |z 1| < 1 + δ by linarith)))
    (fun p hp => by
      obtain ⟨z, hz, h1, hzS, rfl⟩ := hXmem p hp
      refine ⟨φ '' {z | |z 0| < 1 ∧ |z 2| < 1 ∧ 1 < |z 1| ∧ |z 1| < 1 + δ}, hφ.1.isOpenMap _ ?_,
        mem_image_of_mem φ ⟨(hS.abs_lt z hz hzS).1, (hS.abs_lt z hz hzS).2, by linarith,
          by linarith⟩, fun d hd => hag d (image_mono (fun w hw => ?_) hd)⟩
      · simp only [ofPred_and]
        exact (isOpen_lt (by fun_prop) continuous_const).inter
          ((isOpen_lt (by fun_prop) continuous_const).inter
            ((isOpen_lt continuous_const (by fun_prop)).inter
              (isOpen_lt (by fun_prop) continuous_const)))
      · exact ⟨⟨hw.1.le, hw.2.1.le, abs_le.1 hw.2.2.2.le⟩, hw.2.2.1.le⟩)
  refine ⟨R, hR.trans ?_⟩
  have hBC : closedBox ⊆ C := closedBox_subset_columnBox hδ.le
  have hpt : ∀ d : RibbonPoint κ I M, d ∈ (RibbonPicture.ofGraph T.1).ribbons ∨
      d ∈ (RibbonPicture.ofGraph S).ribbons → ((d ∈ (RibbonPicture.ofGraph T.1).ribbons ↔
        d ∈ (RibbonPicture.ofGraph S).ribbons) ∨
          (d.framed.proj ∈ φ '' U₀ ↔ d.framed.proj ∈ φ '' closedBox)) := fun d hd => by
    by_cases hm : d.framed.proj ∈ φ '' C
    · obtain ⟨z, hz, hzd⟩ := hm
      rcases le_or_gt 1 |z 1| with h1 | h1
      · exact .inl (hag d ⟨z, ⟨hz, h1⟩, hzd⟩)
      obtain ⟨h0, h2⟩ : |z 0| < 1 ∧ |z 2| < 1 :=
        hd.elim (fun hd => hT.abs_lt z hz ⟨d, hd, hzd.symm⟩)
          fun hd => hS.abs_lt z hz ⟨d, hd, hzd.symm⟩
      refine .inr (iff_of_true ⟨z, ⟨h0, by linarith, h2⟩, hzd⟩ ⟨z, fun k => ?_, hzd⟩)
      fin_cases k
      exacts [h0.le, h1.le, h2.le]
    · exact .inr (iff_of_false (fun h => hm (image_mono hUC h)) fun h => hm (image_mono hBC h))
  have hcp : ∀ {G : EmbeddedRibbonGraph κ Coupon I M}, KeepsOffSides φ δ G → ∀ k,
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, (G.coupon k p ∈ φ '' U₀ ↔ G.coupon k p ∈ φ '' closedBox) :=
    fun hG k p hp => (hG.coupon k).elim
      (fun h => iff_of_true (image_mono hBU (h p hp)) (image_mono subset_closedBox (h p hp)))
      fun h => iff_of_false (fun hm => h p hp (image_mono hUC hm))
        fun hm => h p hp (image_mono hBC hm)
  refine Prod.ext (Set.ext fun d => ?_) (Set.ext fun k => ?_)
  · have := hpt d
    show (_ ∧ _) ∨ (_ ∧ _) ↔ (_ ∧ _) ∨ (_ ∧ _)
    simp only [mem_compl_iff]
    tauto
  · show (_ ∧ _) ∨ (_ ∧ _) ↔ (_ ∧ _) ∨ (_ ∧ _)
    refine or_congr (and_congr_right ?_) (and_congr_right ?_)
    · rintro ⟨k, rfl⟩
      exact exists_congr fun p => not_congr (hcp hT k p p.2)
    · rintro ⟨k, rfl⟩
      exact exists_congr fun p => hcp hS k p p.2

end Links5.RibbonRelation

end
