/-
The interior of a 3-manifold bounded by tori, with the tori as its end.
-/
import Canon.Lemmas.Duality.Oriented.EndLagrangian
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Manifold3.BoundaryTori
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Boundary tori as an end of the interior

A collar of the boundary of a compact 3-manifold `M` bounded by `k` tori gives an open embedding
of `ℝ × V` in the interior of `M`, `V` the disjoint union of the `k` tori, with closed sublevel
sets and compact complement of the negative half; the height is the logit of the collar
coordinate.  Pushing `M` along the collar sends it into its interior and the tori onto a slice.

## Main results

* `Manifold3.BoundaryTori.exists_end_interior`
-/

open Set Topology AlgebraicTopology
open scoped Manifold ContDiff unitInterval

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

/-- **The boundary tori are an end of the interior**, and the manifold retreats into the interior
carrying the tori onto a slice of the end, homotopic to the identity. -/
theorem BoundaryTori.exists_end_interior {k : ℕ} (τ : BoundaryTori M k)
    (W : TopologicalSpace.Opens M) (hW : (W : Set M) = ((𝓡∂ 3).boundary M)ᶜ) :
    ∃ (β : C(ℝ × (Fin k × (Circle × Circle)), W)) (s : C(M, W)),
      IsOpenEmbedding β ∧
      (∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ))) ∧ IsCompact (End.band β)ᶜ ∧
      (∀ v, s (τ.torus v.1 v.2) = End.slice β (-1) v) ∧
      (ContinuousMap.id M).Homotopic
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(W, M)).comp s) := by
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.isTopologicalManifold_of_forall_exists_chart fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  obtain ⟨c, hc, hc0, hcY, hop⟩ := TopManifold.exists_boundaryCollar hM
  have hbd : TopManifold.boundary 3 M = (𝓡∂ 3).boundary M :=
    TopManifold.boundary_eq_modelBoundary
  -- the disjoint union of the tori is the boundary
  let e₀ : Fin k × (Circle × Circle) → TopManifold.boundary 3 M := fun v =>
    ⟨τ.torus v.1 v.2, hbd ▸ τ.iUnion_range ▸ mem_iUnion.2 ⟨v.1, mem_range_self _⟩⟩
  have he₀c : Continuous e₀ :=
    (continuous_prod_of_discrete_left.2 fun i => (τ.isEmbedding i).continuous).subtype_mk _
  have he₀i : Function.Injective e₀ := fun v w h => by
    have h' : τ.torus v.1 v.2 = τ.torus w.1 w.2 := congrArg Subtype.val h
    have hi : v.1 = w.1 := by
      by_contra hne
      exact Set.disjoint_left.1 (τ.disjoint hne) (mem_range_self v.2) ⟨w.2, h'.symm⟩
    obtain ⟨i, a⟩ := v
    obtain ⟨j, b⟩ := w
    obtain rfl : i = j := hi
    exact Prod.ext rfl ((τ.isEmbedding i).injective h')
  have he₀s : Function.Surjective e₀ := fun ⟨x, hx⟩ => by
    rw [hbd, ← τ.iUnion_range] at hx
    obtain ⟨i, a, rfl⟩ := mem_iUnion.1 hx
    exact ⟨(i, a), rfl⟩
  let e : Fin k × (Circle × Circle) ≃ₜ TopManifold.boundary 3 M :=
    he₀c.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e₀ ⟨he₀i, he₀s⟩)
  have hemb : IsEmbedding fun p : ℝ × (Fin k × (Circle × Circle)) =>
      (c (e p.2, unitInterval.sigmoid p.1) : M) :=
    hc.isEmbedding.comp (Homeomorph.prodComm _ _ |>.isEmbedding.comp
      (isEmbedding_sigmoid.prodMap e.isEmbedding))
  -- the parts of the collar, seen in the coordinate of the end
  have himg : ∀ A : Set ℝ,
      (fun p : ℝ × (Fin k × (Circle × Circle)) => (c (e p.2, unitInterval.sigmoid p.1) : M)) ''
        (A ×ˢ univ) = c '' {q | (q.2 : ℝ) ∈ Real.sigmoid '' A} := by
    intro A
    ext x
    constructor
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩
      exact ⟨_, ⟨p.1, hp, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨t, ht, htq⟩, rfl⟩
      refine ⟨(t, e.symm q.1), ⟨ht, mem_univ _⟩, ?_⟩
      show c (e (e.symm q.1), unitInterval.sigmoid t) = c q
      rw [e.apply_symm_apply,
        show unitInterval.sigmoid t = q.2 from Subtype.ext htq]
  have hopen : ∀ a : ℝ, IsOpen (c '' {q | (q.2 : ℝ) < a ∧ (q.2 : ℝ) < 1}) := fun a => by
    obtain ⟨O, hO, hOq⟩ := hc.isInducing.isOpen_iff.1
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const :
        IsOpen {q : TopManifold.boundary 3 M × I | (q.2 : ℝ) < a})
    have : c '' {q | (q.2 : ℝ) < a ∧ (q.2 : ℝ) < 1} = O ∩ c '' {q | (q.2 : ℝ) < 1} := by
      rw [show {q : TopManifold.boundary 3 M × I | (q.2 : ℝ) < a ∧ (q.2 : ℝ) < 1} =
        c ⁻¹' O ∩ {q | (q.2 : ℝ) < 1} by rw [hOq]; rfl, image_preimage_inter]
    rw [this]
    exact hO.inter hop
  have hmemW : ∀ x, x ∈ W ↔ x ∉ TopManifold.boundary 3 M := fun x => by
    rw [← SetLike.mem_coe, hW, hbd, mem_compl_iff]
  have hpos : ∀ q, c q ∈ W ↔ 0 < (q.2 : ℝ) := fun q => by
    rw [hmemW]
    constructor
    · intro h
      refine lt_of_le_of_ne q.2.2.1 fun hq => h ?_
      obtain ⟨y, t⟩ := q
      obtain rfl : t = 0 := Subtype.ext hq.symm
      rw [hc0]
      exact y.2
    · intro h hb
      exact h.ne' (congrArg Subtype.val (hcY q.1 q.2 hb))
  have hin : ∀ p : ℝ × (Fin k × (Circle × Circle)),
      c (e p.2, unitInterval.sigmoid p.1) ∈ W := fun p => (hpos _).2 (Real.sigmoid_pos _)
  let β : C(ℝ × (Fin k × (Circle × Circle)), W) :=
    ⟨fun p => ⟨c (e p.2, unitInterval.sigmoid p.1), hin p⟩,
      hemb.continuous.subtype_mk _⟩
  have hβimg : ∀ A : Set ℝ, Subtype.val '' (β '' (A ×ˢ univ)) =
      c '' {q | (q.2 : ℝ) ∈ Real.sigmoid '' A} := fun A => by
    rw [image_image]
    exact himg A
  -- pushing into the interior
  let r : I := unitInterval.sigmoid (-1)
  obtain ⟨G, hGc, hGout⟩ := TopManifold.exists_collarPush_map hc hop
    ⟨fun p => ⟨max (p.1 : ℝ) ((p.2 : ℝ) * r), le_max_of_le_left p.1.2.1,
      max_le p.1.2.2 (mul_le_one₀ p.2.2.2 r.2.1 r.2.2)⟩, by fun_prop⟩
    (fun s => Subtype.ext (max_eq_left (mul_le_one₀ s.2.2 r.2.1 r.2.2)))
  have hG : ∀ x, G (x, 1) ∈ W := fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨⟨y, t⟩, rfl⟩ := hx
      rw [hGc, hpos]
      show 0 < max (t : ℝ) (((1 : I) : ℝ) * r)
      refine lt_max_of_lt_right ?_
      rw [Set.Icc.coe_one, one_mul]
      exact Real.sigmoid_pos (-1)
    · rw [hGout x hx, hmemW]
      exact fun hb => hx ⟨(⟨x, hb⟩, 0), hc0 _⟩
  let s : C(M, W) := ⟨fun x => ⟨G (x, 1), hG x⟩, (by fun_prop : Continuous _).subtype_mk _⟩
  refine ⟨β, s, ?_, fun a => ?_, ?_, fun v => Subtype.ext ?_, ⟨
    { toFun := fun q => G (q.2, q.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => ?_
      map_one_left := fun x => rfl }⟩⟩
  · refine IsOpenEmbedding.of_comp _ W.2.isOpenEmbedding_subtypeVal ⟨hemb, ?_⟩
    have : range (Subtype.val ∘ β) = (W : Set M) ∩ c '' {q | (q.2 : ℝ) < 1} := by
      rw [← image_univ, image_comp, ← univ_prod_univ, hβimg, image_univ, Real.range_sigmoid]
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨(hpos q).2 hq.1, q, hq.2, rfl⟩
      · rintro ⟨hx, q, hq, rfl⟩
        exact ⟨q, ⟨(hpos q).1 hx, hq⟩, rfl⟩
    exact (congrArg IsOpen this).mpr (W.2.inter hop)
  · have : β '' (Iic a ×ˢ univ) =
        Subtype.val ⁻¹' (c '' {q | (q.2 : ℝ) ≤ Real.sigmoid a}) := by
      refine (preimage_image_eq _ Subtype.val_injective).symm.trans ?_
      rw [hβimg]
      ext ⟨x, hx⟩
      simp only [mem_preimage, mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨q, ⟨t, ht, htq⟩, rfl⟩
        exact ⟨q, htq ▸ Real.sigmoid_le ht, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        have h0 : (q.2 : ℝ) ∈ range Real.sigmoid := by
          rw [Real.range_sigmoid]
          exact ⟨(hpos q).1 hx, hq.trans_lt (Real.sigmoid_lt_one a)⟩
        obtain ⟨t, ht⟩ := h0
        exact ⟨q, ⟨t, Real.sigmoid_le_iff.1 (ht ▸ hq), ht⟩, rfl⟩
    rw [this]
    refine IsClosed.preimage continuous_subtype_val (hc.isClosedMap _ ?_)
    exact isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  · rw [IsEmbedding.subtypeVal.isCompact_iff]
    have : Subtype.val '' (End.band β)ᶜ =
        (c '' {q | (q.2 : ℝ) < Real.sigmoid 0 ∧ (q.2 : ℝ) < 1})ᶜ := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩ ⟨q, hq, hqy⟩
        have hq0 : 0 < (q.2 : ℝ) := (hpos q).1 (hqy ▸ y.2)
        obtain ⟨t, ht⟩ : (q.2 : ℝ) ∈ range Real.sigmoid := by
          rw [Real.range_sigmoid]
          exact ⟨hq0, hq.2⟩
        have : (y : M) ∈ Subtype.val '' (β '' (Iio 0 ×ˢ univ)) := by
          rw [hβimg]
          exact ⟨q, ⟨t, Real.sigmoid_lt_iff.1 (ht ▸ hq.1), ht⟩, hqy⟩
        obtain ⟨y', hy', heq⟩ := this
        exact hy (Subtype.ext heq ▸ hy')
      · intro hx
        have hxW : x ∈ W := (hmemW x).2 fun hb => hx
          ⟨(⟨x, hb⟩, 0), ⟨by simp, by simp⟩, hc0 _⟩
        refine ⟨⟨x, hxW⟩, fun hy => hx ?_, rfl⟩
        have : x ∈ Subtype.val '' (β '' (Iio 0 ×ˢ univ)) := ⟨_, hy, rfl⟩
        rw [hβimg] at this
        obtain ⟨q, ⟨t, ht, htq⟩, rfl⟩ := this
        exact ⟨q, ⟨htq ▸ Real.sigmoid_lt ht, htq ▸ Real.sigmoid_lt_one t⟩, rfl⟩
    rw [this]
    exact (hopen _).isClosed_compl.isCompact
  · show G (τ.torus v.1 v.2, 1) = c (e v, unitInterval.sigmoid (-1))
    have h1 : τ.torus v.1 v.2 = c (e v, 0) := (hc0 (e v)).symm
    rw [h1, hGc]
    refine congrArg (fun t => c (e v, t)) (Subtype.ext ?_)
    show max ((0 : I) : ℝ) (((1 : I) : ℝ) * r) = r
    simp [r.2.1]
  · show G (x, 0) = x
    by_cases hx : x ∈ range c
    · obtain ⟨⟨y, t⟩, rfl⟩ := hx
      rw [hGc]
      refine congrArg (fun t => c (y, t)) (Subtype.ext ?_)
      show max ((t : I) : ℝ) (((0 : I) : ℝ) * r) = t
      simp [t.2.1]
    · exact hGout x hx 0

end Manifold3
