/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Complement
import Canon.Lemmas.Supplements.GraphHQFT.Unique.ArcCollar
import Canon.Lemmas.Supplements.GraphHQFT.Unique.CollarChange
import Canon.Lemmas.Supplements.GraphHQFT.Unique.SeamBoxes
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.JunctionBox

/-!
# Collars of the seam of a composite along the arcs

In a composite of coloured cobordisms the seam has collars on both sides that fit together smoothly
and run along the framed arcs of both graphs.

## Main results

* `Supplements.GraphHQFT.exists_framedSeam`: the collars.
-/

open Set Topology Filter Function Manifold StableMappingClass RibbonGraphB HQFT CategoryTheory
open MonoidalCategory TensorCat ShortProofs.SurgeryHQFT FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

section Graph

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  {V : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {c : EuclideanHalfSpace 1 × N → V.W} {ι : N → V.W}

theorem framing_eq_empty {w : V.W} (hw : w ∉ Γ.support) : framing Γ w = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, r, _, ht, h, _⟩ => hw (h ▸ .inr (mem_iUnion.2
    ⟨r, mem_image_of_mem _ ⟨rfl, ht, rfl⟩⟩))

/-- Away from the ends of the arcs a collar has nothing to run along. -/
theorem eventually_carriesAt_of_notMem (hc : Continuous c) (hι : ∀ y, c (halfLineMk 0, y) = ι y)
    {n : N} (hn : ι n ∉ Γ.support) : ∀ᶠ p in 𝓝 (halfLineMk 0, n),
      CarriesAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) (levelwise (endFraming ι Γ)) (framing Γ) c p := by
  have h₁ : ∀ᶠ p in 𝓝 (halfLineMk 0, n), c p ∉ Γ.support :=
    hc.continuousAt.eventually_mem (Γ.isClosed_support.isOpen_compl.mem_nhds (by rwa [hι]))
  have h₂ : Continuous fun p : EuclideanHalfSpace 1 × N => (halfLineMk 0, p.2) := by fun_prop
  filter_upwards [h₁, (h₂.tendsto (halfLineMk 0, n)).eventually h₁] with p h₃ h₄
  rw [hι] at h₄
  have h₅ : levelwise (endFraming ι Γ) p = ∅ := eq_empty_of_forall_notMem fun v hv =>
    (framing_eq_empty h₄).subset hv.2
  exact (congrArg _ h₅).trans ((image_empty _).trans (framing_eq_empty h₃).symm)

end Graph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q : ColouredCobordism L N} {K : P.Composite R Q} {a : M.marks}

/-- A framed line along the middle line of an inserted coupon runs along that of the box that the
seam divides at half its height. -/
theorem passage_line (J : K.JunctionBox a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {d : ℝ → Q.space.W}
    (h : Q.graph.rise (.inr (K.junction a).coupon) (1 / 2, t) 0 = d 0 ∧
      SameRay ℝ (velocity (Q.graph.rise (.inr (K.junction a).coupon) (1 / 2, t))) (velocity d)) :
    d 0 = J.passage (1 / 2, t, 0) ∧
      SameRay ℝ (velocity d) (velocity fun z => J.passage (1 / 2, t, z)) := by
  obtain ⟨h₁, h₂⟩ := J.coupon_square (1 / 2) (by norm_num) t ht
  rw [J.place_half] at h₁ h₂
  have h₃ := J.coupon_strip t ht
  have h₄ : (fun z => J.coupon (1 / 2, t, z)) =ᶠ[𝓝 0] fun z => J.passage (1 / 2, t, z) :=
    eventually_of_mem (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos) h₃
  have h₅ : (velocity fun z => J.coupon (1 / 2, t, z)) =
      velocity fun z => J.passage (1 / 2, t, z) :=
    congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => D 1) h₄.mfderiv_eq
  rw [h₅] at h₂
  refine ⟨h.1.symm.trans (h₁.symm.trans (h₃ 0 (by norm_num))), h.2.symm.trans h₂ fun h₆ => ?_⟩
  exact ((Q.graph.isThick_coupon (K.junction a).coupon).velocity_ne_zero (a := (1 / 2, t))
    (mem_box ht) h₆).elim

/-- **Collars of the seam along the arcs**: they fit together smoothly and run along the framed arcs
of both parts. -/
theorem exists_framedSeam (K : P.Composite R Q) :
    ∃ (c₀ : EuclideanHalfSpace 1 × P.bare.xBase₁.M → P.space.W)
      (c₁ : EuclideanHalfSpace 1 × P.bare.xBase₁.M → R.space.W),
      (IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c₀ ∧ Injective c₀ ∧
        (∀ y, c₀ (halfLineMk 0, y) = P.space.incl₁ y) ∧
        ∀ p, CarriesAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1))
          (levelwise (endFraming P.space.incl₁ P.graph)) (framing P.graph) c₀ p) ∧
      (IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c₁ ∧ Injective c₁ ∧
        (∀ y, c₁ (halfLineMk 0, y) =
          R.space.incl₀ ((P.target.toDiffeomorph.symm.trans R.source.toDiffeomorph) y)) ∧
        ∀ p, CarriesAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) (levelwise (endFraming (fun y =>
          R.space.incl₀ ((P.target.toDiffeomorph.symm.trans R.source.toDiffeomorph) y)) R.graph))
            (framing R.graph) c₁ p) ∧
      ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
        (seamMap K.toManifoldGluing c₀ c₁) (0, y) := by
  let J : ∀ a, K.JunctionBox a := fun a => (K.exists_junctionBox a univ_mem).choose
  let τ := P.target.toDiffeomorph
  classical
  let D : P.bare.xBase₁.M → ℝ × ℝ × ℝ → Q.space.W := fun n =>
    if h : τ.symm n ∈ M.marks then (J ⟨_, h⟩).passage else fun _ => K.j₀ (P.space.incl₁ n)
  have hDJ : ∀ a : M.marks, D (τ a) = (J a).passage := fun a => by
    have h : τ.symm (τ a) = a := τ.symm_apply_apply a
    have h' : τ.symm (τ a) ∈ M.marks := h.symm ▸ a.2
    exact (dif_pos h').trans (congrArg (fun b => (J b).passage) (Subtype.ext h))
  let A : Set P.bare.xBase₁.M := range fun a : M.marks => τ a
  have hA : A.Finite := haveI := M.finite_marks.to_subtype; finite_range _
  have hmid : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ box := mem_box (by norm_num)
  obtain ⟨c₀, c₁, ⟨hc₀, hi₀, h₀⟩, ⟨hc₁, hi₁, h₁⟩, hs, hq⟩ := exists_seamCollars
    K.toManifoldGluing hA (D := D) (by
      rintro _ ⟨a, rfl⟩
      rw [hDJ]
      obtain ⟨O, -, hbO, -, hl⟩ := FurtherTheorems.GraphHQFT.exists_isLocalDiffeomorphAt
        (J a).isThick_passage
      exact hl _ (hbO _ hmid fun _ h => h.elim)) (by
      rintro _ ⟨a, rfl⟩
      rw [hDJ]
      exact (passage_line (J a) (t := 1 / 2) (by norm_num) ⟨rfl, .refl _⟩).1.symm.trans
        (K.junction a).coupon_mid) (by
      rintro _ ⟨a, rfl⟩
      rw [hDJ]
      exact (J a).mem_range.filter_mono (nhds_le_nhdsSet hmid))
  -- both collars run along the arcs near the seam
  have hv₀ : ∀ n, ∀ᶠ p in 𝓝 (halfLineMk 0, n), CarriesAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1))
      (levelwise (endFraming P.space.incl₁ P.graph)) (framing P.graph) c₀ p := fun n => by
    by_cases hn : n ∈ A
    · obtain ⟨q, hqs, hqn, hqD⟩ := hq n hn
      obtain ⟨a, rfl⟩ := hn
      rw [hDJ] at hqD
      refine eventually_carriesAt_arc (FurtherTheorems.GraphHQFT.isPiece_left K.toManifoldGluing)
        hc₀ hi₀ h₀ (hqs.mdifferentiableAt (by simp)) hqn (J a).isThick_passage (σ := -1)
        (by norm_num) ?_ (r := (P.target.tip a).1) (e := (P.target.tip a).2)
        (P.target.apply_mark a).symm fun u hu => ?_
      · have h₂ : Tendsto (fun p : EuclideanHalfSpace 1 × P.bare.xBase₁.M =>
            (-halfLineCoord p.1, p.2)) (𝓝 (halfLineMk 0, τ a)) (𝓝 (0, τ a)) := by
          have h₃ : Continuous fun p : EuclideanHalfSpace 1 × P.bare.xBase₁.M =>
              (-halfLineCoord p.1, p.2) :=
            (continuous_halfLineCoord.comp continuous_fst).neg.prodMk continuous_snd
          refine h₃.tendsto' _ _ (Prod.ext ?_ rfl)
          rw [halfLineCoord_mk_of_nonneg le_rfl, neg_zero]
        filter_upwards [h₂.eventually hqD] with p hp
        rw [seamMap, if_pos (neg_nonpos.2 (halfLineCoord_nonneg p.1)), neg_neg, halfLineMk_coord]
          at hp
        rw [neg_one_mul]
        exact hp
      · have ht : 1 / 2 + -1 * u ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
        obtain ⟨t, ht', h⟩ := (K.junction a).bottom_eq _ ht
        exact ⟨t, ht', passage_line (J a) ⟨ht.1, ht.2.trans (by norm_num)⟩
          (d := fun z => K.j₀ (P.graph.arc (P.target.tip a).1 (1 / 2, t, z))) h⟩
    · refine eventually_carriesAt_of_notMem hc₀.contMDiff.continuous h₀ fun h => hn ?_
      refine ⟨⟨τ.symm n, (P.target.mem_marks _).1 ?_⟩, τ.apply_symm_apply n⟩
      exact (congrArg (fun n => P.space.incl₁ n ∈ P.graph.support) (τ.apply_symm_apply n)).mpr h
  have hv₁ : ∀ n, ∀ᶠ p in 𝓝 (halfLineMk 0, n), CarriesAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1))
      (levelwise (endFraming (fun y =>
        R.space.incl₀ ((τ.symm.trans R.source.toDiffeomorph) y)) R.graph)) (framing R.graph) c₁ p :=
    fun n => by
    by_cases hn : n ∈ A
    · obtain ⟨q, hqs, hqn, hqD⟩ := hq n hn
      obtain ⟨a, rfl⟩ := hn
      rw [hDJ] at hqD
      refine eventually_carriesAt_arc (FurtherTheorems.GraphHQFT.isPiece_right K.toManifoldGluing)
        hc₁ hi₁ h₁ (hqs.mdifferentiableAt (by simp)) hqn (J a).isThick_passage (σ := 1)
        (by norm_num) ?_ (r := (R.source.tip a).1) (e := (R.source.tip a).2) ?_ fun u hu => ?_
      · have h₂ : Tendsto (fun p : EuclideanHalfSpace 1 × P.bare.xBase₁.M =>
            (halfLineCoord p.1, p.2)) (𝓝 (halfLineMk 0, τ a)) (𝓝 (0, τ a)) := by
          have h₃ : Continuous fun p : EuclideanHalfSpace 1 × P.bare.xBase₁.M =>
              (halfLineCoord p.1, p.2) :=
            (continuous_halfLineCoord.comp continuous_fst).prodMk continuous_snd
          exact h₃.tendsto' _ _ (Prod.ext (halfLineCoord_mk_of_nonneg le_rfl) rfl)
        filter_upwards [h₂.eventually hqD] with p hp
        rw [seamMap_of_nonneg h₀ h₁ (halfLineCoord_nonneg p.1), halfLineMk_coord] at hp
        rw [one_mul]
        exact hp
      · exact (R.source.apply_mark a).symm.trans (congrArg (fun m => R.space.incl₀
          (R.source.toDiffeomorph m)) (τ.symm_apply_apply a).symm)
      · have ht : 1 / 2 + 1 * u ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        obtain ⟨t, ht', h⟩ := (K.junction a).top_eq _ ht
        exact ⟨t, ht', passage_line (J a) ⟨le_trans (by norm_num) ht.1, ht.2⟩
          (d := fun z => K.j₁ (R.graph.arc (R.source.tip a).1 (1 / 2, t, z))) h⟩
    · refine eventually_carriesAt_of_notMem hc₁.contMDiff.continuous h₁ fun h => hn ?_
      exact ⟨⟨τ.symm n, (R.source.mem_marks _).1 h⟩, τ.apply_symm_apply n⟩
  obtain ⟨d₀, ε₀, hε₀, hd₀, hj₀, hV₀, hcd₀⟩ := exists_collar_carriesAt hc₀ hi₀ hv₀
  obtain ⟨d₁, ε₁, hε₁, hd₁, hj₁, hV₁, hcd₁⟩ := exists_collar_carriesAt hc₁ hi₁ hv₁
  have hz : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  refine ⟨d₀, d₁, ⟨hd₀, hj₀, fun y => (hcd₀ _ (hz.trans_lt hε₀)).trans (h₀ y), hV₀⟩,
    ⟨hd₁, hj₁, fun y => (hcd₁ _ (hz.trans_lt hε₁)).trans (h₁ y), hV₁⟩, fun y => ?_⟩
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hs y) ?_
  have h₂ : ∀ᶠ p : ℝ × P.bare.xBase₁.M in 𝓝 (0, y), |p.1| < min ε₀ ε₁ :=
    ((continuous_abs.comp continuous_fst).continuousAt (x := ((0 : ℝ), y))).eventually_lt_const
      (by simp [hε₀, hε₁])
  filter_upwards [h₂] with p hp
  have h₃ : halfLineCoord (halfLineMk (-p.1)) < ε₀ := by
    rw [halfLineCoord_mk]
    exact max_lt ((neg_le_abs _).trans_lt (hp.trans_le (min_le_left _ _))) hε₀
  have h₄ : halfLineCoord (halfLineMk p.1) < ε₁ := by
    rw [halfLineCoord_mk]
    exact max_lt ((le_abs_self _).trans_lt (hp.trans_le (min_le_right _ _))) hε₁
  rw [seamMap, seamMap, hcd₀ _ h₃, hcd₁ _ h₄]

end Supplements.GraphHQFT
