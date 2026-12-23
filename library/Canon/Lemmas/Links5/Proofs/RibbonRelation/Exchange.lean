/-
Exchanging the content of a cube for a drawing of a word.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.Arcs
import Canon.Bridge.Proofs.Skein.Ribbon.CouponsShown
import Canon.Lemmas.Links5.Proofs.RibbonRelation.GlueCube
import Canon.Lemmas.Links5.Proofs.RibbonRelation.SameRow
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.RegionClass
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.FramedRealisation
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.RowFraming
import Canon.Other.Proofs.Skein.RibbonSkeinModule

/-!
# Exchanging the content of a cube for a drawing

A closed graph with straight rows below and above the cube of a chart can be changed in the cube so
that it shows there a drawing of any diagram between the rows.

## Main results

* `Links5.RibbonRelation.exists_exchange`
-/

universe u v w

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace Links5.RibbonRelation

open Canon (ClosedEmbeddedRibbonGraph CouponColour EmbeddedRibbonGraph ManifoldOrientation
  SlicedTangle TangleEnd)
open Canon.Skein (GraphAgreesWith IsDrawing IsPositiveEmbedding IsStraightRow RibbonPicture
  RibbonPoint SpacePicture closedBox closedBox_subset_columnBox columnBox columnBox_subset coord
  exists_framed_realisation)
open Canon.Skein.RibbonTangle (IsEnd)
open RibbonSkein.OtherBridge

section Shown

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {T : ClosedEmbeddedRibbonGraph κ Coupon I M}

/-- The part of a graph in a region of the embedded space is the image of what it shows there. -/
theorem restrict_ofGraph_eq_map (hφ : IsPositiveEmbedding o φ) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hc : CouponsShown φ T U) : (RibbonPicture.ofGraph T.1).restrict (φ '' U) =
      ((spacePicture φ T).restrict U).map φ := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (Set.ext fun c => ⟨?_, ?_⟩)
  · rintro ⟨hd, z, hz, hzd⟩
    obtain ⟨d₀, rfl, rfl⟩ := exists_mapPoint hφ ((isDirected_ofGraph T.1).proj d hd) hzd
    exact ⟨d₀, ⟨hd, hz⟩, rfl⟩
  · rintro ⟨d₀, ⟨hd, hz⟩, rfl⟩
    exact ⟨hd, mem_image_of_mem φ hz⟩
  · rintro ⟨⟨k, rfl⟩, p, hp⟩
    choose f hf using fun r : Icc (0 : ℝ × ℝ) 1 => hc k p p.2 hp r r.2
    exact ⟨(f, T.1.label k), ⟨⟨k, Prod.ext (funext fun r => (hf r).symm) rfl⟩, p,
      hφ.1.injective.mem_set_image.1 ((hf p).symm ▸ hp)⟩, Prod.ext (funext hf) rfl⟩
  · rintro ⟨c, ⟨hc, p, hp⟩, rfl⟩
    exact ⟨hc, p, mem_image_of_mem φ hp⟩

end Shown

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {δ : ℝ}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M} {s t : List (TangleEnd V)}
  {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}

/-- **The content of a cube can be exchanged for a drawing** of any diagram between the rows below
and above it. -/
theorem exists_exchange (hφ : IsPositiveEmbedding o φ) (hδ : 0 < δ) {δ' : ℝ} (hle : δ ≤ δ')
    (hT' : KeepsOffSides φ δ' T.1)
    (hs : IsStraightRow (spacePicture φ T) s x (-(1 + δ)) (-1))
    (ht : IsStraightRow (spacePicture φ T) t x' 1 (1 + δ))
    (d : SlicedTangle V (CouponColour V) s t) :
    ∃ (P : SpacePicture V (CouponColour V)) (R : ClosedEmbeddedRibbonGraph V (CouponColour V) I M),
      IsDrawing P d ∧
        GraphAgreesWith φ ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ) P R ∧
        KeepsOffSides φ δ' R.1 ∧
        (RibbonPicture.ofGraph R.1).restrict (φ '' {z | ∀ k, |z k| < 1})ᶜ =
          (RibbonPicture.ofGraph T.1).restrict (φ '' {z | ∀ k, |z k| < 1})ᶜ := by
  have hinj := hφ.1.injective
  have hT := hT'.mono hle
  have hc : CouponsShown φ T (columnBox (-(1 + δ)) (1 + δ)) := fun c p hp hm p' hp' =>
    (hT.coupon c).elim (fun h => image_subset_range _ _ (h p' hp')) fun h => absurd hm (h p hp)
  have hlo : columnBox (-(1 + δ)) (-1) ⊆ columnBox (-(1 + δ)) (1 + δ) :=
    columnBox_subset le_rfl (by linarith)
  have hhi : columnBox 1 (1 + δ) ⊆ columnBox (-(1 + δ)) (1 + δ) :=
    columnBox_subset (by linarith) le_rfl
  obtain ⟨W, hW, hW2, hW0, hWP⟩ := (hs.restrict le_rfl le_rfl Subset.rfl).exists_framing hφ
    (restrict_ofGraph_eq_map hφ (hc.mono hlo)) Subset.rfl
    (fun i k m => (Fin.cast T.2 m).elim0) (by linarith)
  obtain ⟨W', hW', hW2', hW0', hWP'⟩ := (ht.restrict le_rfl le_rfl Subset.rfl).exists_framing hφ
    (restrict_ofGraph_eq_map hφ (hc.mono hhi)) Subset.rfl
    (fun i k m => (Fin.cast T.2 m).elim0) (by linarith)
  obtain ⟨S₀, hS₀, hbox, hS₀e, hSW, hSW', -⟩ := exists_framed_realisation d hδ hs.strictMono
    hs.abs_lt ht.strictMono ht.abs_lt W hW hW2 hW0 W' hW' hW2' hW0'
  set S := S₀.map hφ.2.1 hinj fun z => (hφ.bijective_mfderiv z).1
  have hSmap : RibbonPicture.ofGraph S = (RibbonPicture.ofGraph S₀).map φ :=
    S₀.ofGraph_map hφ.2.1 hinj fun z => (hφ.bijective_mfderiv z).1
  have hSmem : ∀ d₀ : RibbonPoint V (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      mapPoint φ d₀ ∈ (RibbonPicture.ofGraph S).ribbons ↔
        d₀ ∈ (RibbonPicture.ofGraph S₀).ribbons := fun d₀ => by
    rw [hSmap]
    exact Set.ext_iff.1 (congrArg Prod.fst (RibbonPicture.preimage_map hinj
      (fun z => (hφ.bijective_mfderiv z).1) (RibbonPicture.ofGraph S₀))) d₀
  have hSset : ∀ z, φ z ∈ (RibbonPicture.ofGraph S).ribbonSet →
      z ∈ (RibbonPicture.ofGraph S₀).ribbonSet := fun z ⟨e, he, hez⟩ => by
    obtain ⟨e₀, rfl, rfl⟩ := exists_mapPoint hφ ((isDirected_ofGraph S).proj e he) hez.symm
    exact ⟨e₀, (hSmem e₀).1 he, rfl⟩
  have hcases : ∀ {z : EuclideanSpace ℝ (Fin 3)}, z ∈ columnBox (-(1 + δ)) (1 + δ) → 1 ≤ |z 1| →
      z ∈ columnBox (-(1 + δ)) (-1) ∨ z ∈ columnBox 1 (1 + δ) := fun {z} hz h1 =>
    (le_abs'.1 h1).imp (fun h => ⟨hz.1, hz.2.1, hz.2.2.1, h⟩) fun h => ⟨hz.1, hz.2.1, h, hz.2.2.2⟩
  have hSk : KeepsOffSides φ δ' S := by
    refine ⟨fun z _ hz => ⟨(hbox z (.inl (hSset z hz))).1, (hbox z (.inl (hSset z hz))).2.2⟩,
      fun c => .inl fun p hp => ⟨S₀.coupon c p, fun k => ?_, rfl⟩⟩
    obtain ⟨h0, h1, h2⟩ := hS₀.coupon_mem injective_id ⟨c, rfl⟩ ⟨p, hp⟩
    fin_cases k
    · exact h0
    · refine h1.lt_of_ne fun h1 => ?_
      have hm : S₀.coupon c p ∈ columnBox (-(1 + δ)) (1 + δ) :=
        ⟨h0.le, h2.le, abs_le.1 (h1.le.trans (by linarith))⟩
      rcases hcases hm h1.ge with hm | hm
      · exact hS₀.below.coupons.subset ⟨⟨c, rfl⟩, ⟨p, hp⟩, hm⟩
      · exact hS₀.above.coupons.subset ⟨⟨c, rfl⟩, ⟨p, hp⟩, hm⟩
    · exact h2
  have hSf : ∀ i b k, S.endpoint (i, b) = Sum.inr k →
      (S.edge i ((b : ℕ) : ℝ)).proj ∉ φ '' {z | |z 1| < 1 + δ} := fun i b k hk ⟨z, hz, hze⟩ => by
    obtain rfl : z = (S₀.edge i ((b : ℕ) : ℝ)).proj := hinj hze
    exact (hS₀e i b k hk).not_lt hz
  have hX : {z ∈ columnBox (-(1 + δ)) (1 + δ) | |z 1| = 1 + δ / 2 ∧
      φ z ∈ (RibbonPicture.ofGraph S).ribbonSet}.Finite := by
    refine ((finite_range fun j => !₂[x j, -(1 + δ / 2), 0]).union
      (finite_range fun j => !₂[x' j, 1 + δ / 2, 0])).subset fun z ⟨hz, h1, hzS⟩ => ?_
    refine (hcases hz (by linarith)).imp (fun hm => ?_) fun hm => ?_
    · obtain ⟨j, hj⟩ := hS₀.below.exists_place (hSset z hzS) hm
      rw [abs_of_neg (by linarith [hm.2.2.2])] at h1
      exact ⟨j, by rw [hj, ← h1, neg_neg]⟩
    · obtain ⟨j, hj⟩ := hS₀.above.exists_place (hSset z hzS) hm
      rw [abs_of_pos (by linarith [hm.2.2.1])] at h1
      exact ⟨j, by rw [hj, ← h1]⟩
  have hkey : ∀ d₀ : RibbonPoint V (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      d₀.framed.proj ∈ columnBox (-(1 + δ)) (1 + δ) → 1 ≤ |d₀.framed.proj 1| →
        (d₀ ∈ (spacePicture φ T).ribbons ↔ d₀ ∈ (RibbonPicture.ofGraph S₀).ribbons) := by
    intro d₀ hz h1
    have hTd := isDirected_spacePicture hinj T
    have hSd := isDirected_ofGraph S₀
    rcases hcases hz h1 with hm | hm
    · have hv : ∀ j, ∀ w ∈ Icc (-(1 + δ)) (-1), ∀ p ∈ (spacePicture φ T).ribbons,
          ∀ q ∈ (RibbonPicture.ofGraph S₀).ribbons, p.framed.proj = !₂[x j, w, 0] →
            q.framed.proj = !₂[x j, w, 0] → (p.framed.2 : EuclideanSpace ℝ (Fin 3)) = q.framed.2 :=
        fun j w hw p hp q hq hpz hqz => (hWP j w hw p ⟨hp, hpz ▸ hs.mem_columnBox j hw⟩ hpz).trans
          (hSW j w hw q hq hqz).symm
      exact ⟨fun hd => mem_ribbons_of_row hs hS₀.below hTd hSd hv hd hm,
        fun hd => mem_ribbons_of_row hS₀.below hs hSd hTd (fun j w hw p hp q hq hpz hqz =>
          (hv j w hw q hq p hp hqz hpz).symm) hd hm⟩
    · have hv : ∀ j, ∀ w ∈ Icc 1 (1 + δ), ∀ p ∈ (spacePicture φ T).ribbons,
          ∀ q ∈ (RibbonPicture.ofGraph S₀).ribbons, p.framed.proj = !₂[x' j, w, 0] →
            q.framed.proj = !₂[x' j, w, 0] → (p.framed.2 : EuclideanSpace ℝ (Fin 3)) = q.framed.2 :=
        fun j w hw p hp q hq hpz hqz => (hWP' j w hw p ⟨hp, hpz ▸ ht.mem_columnBox j hw⟩ hpz).trans
          (hSW' j w hw q hq hqz).symm
      exact ⟨fun hd => mem_ribbons_of_row ht hS₀.above hTd hSd hv hd hm,
        fun hd => mem_ribbons_of_row hS₀.above ht hSd hTd (fun j w hw p hp q hq hpz hqz =>
          (hv j w hw q hq p hp hqz hpz).symm) hd hm⟩
  have hrow : ∀ d' : RibbonPoint V I M,
      d'.framed.proj ∈ φ '' {z ∈ columnBox (-(1 + δ)) (1 + δ) | 1 ≤ |z 1|} →
        (d' ∈ (RibbonPicture.ofGraph T.1).ribbons ↔ d' ∈ (RibbonPicture.ofGraph S).ribbons) := by
    rintro d' ⟨z, ⟨hz, h1⟩, hzd⟩
    constructor
    · intro hd
      obtain ⟨d₀, rfl, rfl⟩ := exists_mapPoint hφ ((isDirected_ofGraph T.1).proj d' hd) hzd
      exact (hSmem d₀).2 ((hkey d₀ hz h1).1 hd)
    · intro hd
      obtain ⟨d₀, rfl, rfl⟩ := exists_mapPoint hφ ((isDirected_ofGraph S).proj d' hd) hzd
      exact (hkey d₀ hz h1).2 ((hSmem d₀).1 hd)
  have hB : closedBox ⊆ columnBox (-(1 + δ)) (1 + δ) := closedBox_subset_columnBox hδ.le
  obtain ⟨R, hR⟩ := exists_glue_cube hφ hδ hT (hSk.mono hle) hSf hX hrow
  refine ⟨(RibbonPicture.ofGraph S₀).restrict closedBox, R, hS₀.isDrawing, ⟨?_, ?_, ?_⟩,
    hT'.of_union hSk hR, restrict_compl_of_union hT (hSk.mono hle) hrow hR hδ⟩
  · refine disjoint_left.2 fun z hz hzB => ?_
    rcases hz with ⟨e, he, rfl⟩ | hz
    · exact he.2 hzB
    · obtain ⟨_, ⟨⟨c, rfl⟩, p, hp⟩, q, rfl⟩ := mem_iUnion₂.1 hz
      exact (hT.coupon c).elim (fun h => hp (image_mono subset_closedBox (h p p.2)))
        fun h => h q q.2 (image_mono hB hzB)
  · rw [hR, hSmap, RibbonPicture.restrict_map, hinj.preimage_image]
  · rintro e ⟨he, hm⟩ h1
    have hne : ∀ {a : TangleEnd V}, IsEnd e a → coord 1 e.direction ≠ 0 := fun {a} ha => by
      obtain ⟨-, ha⟩ := ha
      revert ha
      cases a.2
      exacts [fun h => h.ne, fun h => h.ne']
    rcases hcases (hB hm) h1.ge with hm | hm
    · obtain ⟨j, -, -, -, hj, -⟩ := hS₀.below.straight e he hm
      exact hne hj
    · obtain ⟨j, -, -, -, hj, -⟩ := hS₀.above.straight e he hm
      exact hne hj

end Links5.RibbonRelation

end
