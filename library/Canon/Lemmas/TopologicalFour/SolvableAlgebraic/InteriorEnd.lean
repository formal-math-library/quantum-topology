/-
The interior of a compact manifold as a manifold with an end over its boundary.
-/
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.CollarRestriction
import Canon.TopManifold.Orientation
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The interior with its collar end

A collar of the boundary, with its height written as a sigmoid of a real number, is an end of
the interior.  It can be taken inside a collar that misses a given compact subset of the
interior, and collapsing that collar sends the end onto the boundary by the projection.

## Main results

* `TopologicalFour.SolvableAlgebraic.exists_interiorEnd`.
-/

open Set Topology
open scoped unitInterval
open TopManifold

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

variable {n : ℕ} [NeZero n] {M W : Type} [TopologicalSpace M] [TopologicalSpace W] [CompactSpace W]

/-- **The end of the interior.**  For a compact manifold `W` with boundary the image of `i` and a
compact set `K` off the boundary there are an end `β` of the interior, closed below every height
and compact outside, a map `r` of `W` which sends `β (t, v)` to `i v` and fixes the boundary, a
closed set `C` containing the boundary and the end and missing `K`, and a homotopy of `r` to the
identity which moves no point into `K`. -/
theorem exists_interiorEnd (hW : IsTopologicalManifold n W) (i : C(M, W)) (hi : IsEmbedding i)
    (hr : range i = boundary n W) {K : Set W} (hK : IsCompact K)
    (hKb : Disjoint K (boundary n W)) :
    ∃ (β : C(ℝ × M, ↥(manifoldInterior n W))) (r : C(W, W)) (C : Set W),
      IsOpenEmbedding β ∧ (∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ))) ∧
      (∀ a : ℝ, IsCompact (β '' (Iio a ×ˢ univ))ᶜ) ∧ (∀ p, r (β p : W) = i p.2) ∧
      (∀ v, r (i v) = i v) ∧ IsClosed C ∧ Disjoint C K ∧ range i ⊆ C ∧ (∀ p, (β p : W) ∈ C) ∧
      ∃ R : C(W × I, W), (∀ x, R (x, 0) = r x) ∧ (∀ x, R (x, 1) = x) ∧
        ∀ x s, R (x, s) ∈ K → x ∈ K := by
  have := hW.t2Space
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar hW
  have hYc : IsClosed (boundary n W) :=
    isClosed_boundary_of_forall_exists_chart fun x => hW.exists_halfSpace_chart x
  have : CompactSpace (boundary n W) := isCompact_iff_compactSpace.1 hYc.isCompact
  -- a height below `K`
  obtain ⟨ε, hε, hε1, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ q, k q ∈ K → ε < q.2 := by
    have hc : IsCompact (k ⁻¹' K) := hk.isCompact_preimage hK
    rcases (k ⁻¹' K).eq_empty_or_nonempty with h | h
    · exact ⟨1 / 2, by norm_num, by norm_num, fun q hq => (h.le hq).elim⟩
    obtain ⟨q₀, hq₀, hmin⟩ := hc.exists_isMinOn h
      (continuous_subtype_val.comp continuous_snd).continuousOn
    have hpos : 0 < (q₀.2 : ℝ) := q₀.2.2.1.lt_of_ne fun h0 => by
      have h2 : q₀.2 = 0 := Subtype.ext h0.symm
      have h3 : k (q₀.1, 0) ∈ K := h2 ▸ hq₀
      rw [hk0] at h3
      exact Set.disjoint_left.1 hKb h3 q₀.1.2
    refine ⟨min (q₀.2 / 2) (1 / 2), by positivity, by
      linarith [min_le_right ((q₀.2 : ℝ) / 2) (1 / 2)], fun q hq => ?_⟩
    have h1 : (q₀.2 : ℝ) ≤ q.2 := hmin hq
    linarith [min_le_left ((q₀.2 : ℝ) / 2) (1 / 2)]
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ = ε := ⟨ε / 2, by positivity, by ring⟩
  have hδ1 : δ < 1 := by linarith
  -- the end
  let e : M ≃ₜ boundary n W := hi.toHomeomorph.trans (Homeomorph.setCongr hr)
  have he : ∀ v, (e v : W) = i v := fun v => rfl
  have hlt : ∀ t : ℝ, δ * Real.sigmoid t < δ := fun t =>
    mul_lt_of_lt_one_right hδ (Real.sigmoid_lt_one t)
  let ht : ℝ → I := fun t => ⟨δ * Real.sigmoid t, mul_nonneg hδ.le (Real.sigmoid_nonneg t),
    ((hlt t).trans hδ1).le⟩
  have htc : Continuous ht := by fun_prop
  have htpos : ∀ t, (0 : ℝ) < ht t := fun t => mul_pos hδ (Real.sigmoid_pos t)
  have htmono : StrictMono fun t => (ht t : ℝ) := fun a b h =>
    mul_lt_mul_of_pos_left (Real.sigmoid_strictMono h) hδ
  have htsurj : ∀ r : ℝ, 0 < r → r < δ → ∃ t, (ht t : ℝ) = r := fun r h0 h1 => by
    obtain ⟨t, hT⟩ : r / δ ∈ range Real.sigmoid := by
      rw [Real.range_sigmoid]
      exact ⟨by positivity, (div_lt_one hδ).2 h1⟩
    exact ⟨t, by show δ * Real.sigmoid t = r; rw [hT]; field_simp⟩
  have hX : ∀ p : ℝ × M, k (e p.2, ht p.1) ∈ manifoldInterior n W := fun p _ hb =>
    (htpos p.1).ne' (congrArg Subtype.val (hkY _ _ hb))
  let β : C(ℝ × M, ↥(manifoldInterior n W)) :=
    ⟨fun p => ⟨k (e p.2, ht p.1), hX p⟩, by fun_prop⟩
  have hemb : IsEmbedding β := by
    refine IsEmbedding.codRestrict ?_ _ hX
    have h1 : IsEmbedding ht := IsEmbedding.of_comp (f := ht) (g := Subtype.val) htc
      continuous_subtype_val ((Homeomorph.mulLeft₀ δ hδ.ne').isEmbedding.comp
        (Real.sigmoid_strictMono.isEmbedding_of_ordConnected
          (Real.range_sigmoid ▸ ordConnected_Ioo)))
    exact hk.isEmbedding.comp ((e.isEmbedding.prodMap h1).comp
      (Homeomorph.prodComm ℝ M).isEmbedding)
  -- the part of the end below a height
  have himage : ∀ a : ℝ, β '' (Iio a ×ˢ univ) = Subtype.val ⁻¹' (k '' {q | (q.2 : ℝ) < ht a}) ∧
      β '' (Iic a ×ˢ univ) = Subtype.val ⁻¹' (k '' {q | (q.2 : ℝ) ≤ ht a}) := by
    intro a
    have hinv : ∀ (x : ↥(manifoldInterior n W)) q, k q = x → (q.2 : ℝ) < δ →
        ∃ t v, (ht t : ℝ) = q.2 ∧ β (t, v) = x := by
      intro x q hq hlt'
      obtain ⟨t, hT⟩ := htsurj q.2 (q.2.2.1.lt_of_ne fun h0 => x.2 (by
        rw [← hq, show q = (q.1, (0 : I)) from Prod.ext rfl (Subtype.ext h0.symm), hk0]
        exact q.1.2)) hlt'
      refine ⟨t, e.symm q.1, hT, Subtype.ext ?_⟩
      show k (e (e.symm q.1), ht t) = x
      rw [e.apply_symm_apply, show ht t = q.2 from Subtype.ext hT]
      exact hq
    constructor
    · ext x
      constructor
      · rintro ⟨p, ⟨hp, -⟩, rfl⟩
        exact ⟨_, htmono hp, rfl⟩
      · rintro ⟨q, hq, hx⟩
        obtain ⟨t, v, hT, rfl⟩ := hinv x q hx (lt_trans hq (hlt a))
        exact ⟨(t, v), ⟨htmono.lt_iff_lt.1 (show (ht t : ℝ) < ht a by rw [hT]; exact hq),
          mem_univ v⟩, rfl⟩
    · ext x
      constructor
      · rintro ⟨p, ⟨hp, -⟩, rfl⟩
        exact ⟨_, htmono.monotone hp, rfl⟩
      · rintro ⟨q, hq, hx⟩
        obtain ⟨t, v, hT, rfl⟩ := hinv x q hx (lt_of_le_of_lt hq (hlt a))
        exact ⟨(t, v), ⟨htmono.le_iff_le.1 (show (ht t : ℝ) ≤ ht a by rw [hT]; exact hq),
          mem_univ v⟩, rfl⟩
  have hclosedk : ∀ b : ℝ, IsClosed (k '' {q | (q.2 : ℝ) ≤ b}) := fun b =>
    hk.isClosedMap _ (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
  -- the collapse
  let c : I → ℝ := fun t => max 0 (min t (2 * (t - δ)))
  have hct : ∀ t, c t ≤ t := fun t => max_le t.2.1 (min_le_left _ _)
  have hc0 : ∀ t : I, (t : ℝ) ≤ δ → c t = 0 := fun t ht =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hc1 : ∀ t : I, 2 * δ ≤ t → c t = t := fun t ht => by
    show max 0 (min (t : ℝ) (2 * (t - δ))) = t
    rw [min_eq_left (by linarith), max_eq_right t.2.1]
  have hφ : ∀ p : I × I, p.2 * (p.1 : ℝ) + (1 - p.2) * c p.1 ∈ Icc 0 (p.1 : ℝ) := fun p =>
    ⟨add_nonneg (mul_nonneg p.2.2.1 p.1.2.1)
      (mul_nonneg (sub_nonneg.2 p.2.2.2) (le_max_left _ _)), by
      nlinarith [mul_le_mul_of_nonneg_left (hct p.1) (sub_nonneg.2 p.2.2.2)]⟩
  obtain ⟨G, hGk, hGout⟩ := exists_collarPush_map hk hop
    ⟨fun p => ⟨p.2 * (p.1 : ℝ) + (1 - p.2) * c p.1, (hφ p).1, (hφ p).2.trans p.1.2.2⟩, by
      fun_prop⟩ fun s => Subtype.ext (by
        show (s : ℝ) * ((1 : I) : ℝ) + (1 - s) * c 1 = ((1 : I) : ℝ)
        rw [hc1 1 hε1.le]
        ring)
  refine ⟨β, G.comp ⟨fun x => (x, 0), by fun_prop⟩, k '' {q | (q.2 : ℝ) ≤ δ}, ⟨hemb, ?_⟩,
    fun a => ?_, fun a => ?_, fun p => ?_, fun v => ?_, hclosedk δ, ?_, ?_, fun p => ?_, G,
    fun x => rfl, fun x => ?_, fun x s hs => ?_⟩
  · have h : range β = Subtype.val ⁻¹' (k '' {q | (q.2 : ℝ) < δ}) := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨_, hlt p.1, rfl⟩
      · rintro ⟨q, hq, hx⟩
        obtain ⟨t, hT⟩ := htsurj q.2 (q.2.2.1.lt_of_ne fun h0 => x.2 (by
          rw [← hx, show q = (q.1, (0 : I)) from Prod.ext rfl (Subtype.ext h0.symm), hk0]
          exact q.1.2)) hq
        refine ⟨(t, e.symm q.1), Subtype.ext ?_⟩
        show k (e (e.symm q.1), ht t) = x
        rw [e.apply_symm_apply, show ht t = q.2 from Subtype.ext hT]
        exact hx
    rw [h]
    exact (isOpen_image_collar_lt hk hop hδ1.le).preimage continuous_subtype_val
  · rw [(himage a).2]
    exact (hclosedk _).preimage continuous_subtype_val
  · rw [(himage a).1, IsEmbedding.subtypeVal.isCompact_iff, ← preimage_compl,
      Subtype.image_preimage_coe]
    have h : manifoldInterior n W ∩ (k '' {q | (q.2 : ℝ) < ht a})ᶜ =
        (k '' {q | (q.2 : ℝ) < ht a})ᶜ :=
      inter_eq_right.2 fun x hx _ hb => hx ⟨(⟨x, hb⟩, 0), htpos a, hk0 _⟩
    rw [h]
    exact (isOpen_image_collar_lt hk hop ((hlt a).trans hδ1).le).isClosed_compl.isCompact
  · show G (k (e p.2, ht p.1), 0) = i p.2
    rw [hGk, ← he, ← hk0]
    congr 2
    refine Subtype.ext ?_
    show ((0 : I) : ℝ) * _ + (1 - ((0 : I) : ℝ)) * c (ht p.1) = ((0 : I) : ℝ)
    rw [hc0 _ (hlt p.1).le]
    simp
  · show G (i v, 0) = i v
    rw [← he, ← hk0, hGk, hk0]
    refine (congrArg (fun r => k (e v, r)) (Subtype.ext ?_)).trans (hk0 _)
    show ((0 : I) : ℝ) * _ + (1 - ((0 : I) : ℝ)) * c 0 = ((0 : I) : ℝ)
    rw [hc0 0 hδ.le]
    simp
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ hmem
    linarith [hεK q hmem, show (q.2 : ℝ) ≤ δ from hq]
  · rintro _ ⟨v, rfl⟩
    exact ⟨(e v, 0), hδ.le, hk0 _⟩
  · exact ⟨_, (hlt p.1).le, rfl⟩
  · by_cases hx : x ∈ range k
    · obtain ⟨q, rfl⟩ := hx
      rw [hGk]
      refine congrArg (fun r => k (q.1, r)) (Subtype.ext ?_)
      show ((1 : I) : ℝ) * q.2 + (1 - ((1 : I) : ℝ)) * c q.2 = q.2
      simp
    · exact hGout x hx 1
  · by_cases hx : x ∈ range k
    · obtain ⟨q, rfl⟩ := hx
      rw [hGk] at hs
      have h1 := hεK _ hs
      have h2 := (hφ (q.2, s)).2
      have h3 : (s : ℝ) * q.2 + (1 - s) * c q.2 = q.2 := by
        rw [hc1 q.2 (h1.le.trans h2)]
        ring
      convert hs using 2
      exact Prod.ext rfl (Subtype.ext h3.symm)
    · rwa [hGout x hx s] at hs

end TopologicalFour.SolvableAlgebraic
