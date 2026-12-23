/-
The transverse Markov theorem for polygonal links: continuation in families.
-/
import Canon.Lemmas.PLMarkov.Transverse.Steps
import Canon.Lemmas.PLMarkov.Continuation

/-!
# Transverse sawteeth in continuous families

Transversality, general position, acyclicity and being unshaded are open conditions on
admissible links, transverse sawtooth steps continue to nearby links, and nearby braided links
are related by every transverse Markov relation.

* `PolyLink.ContFamily.exists_vertices`: the edges of a family as moving pairs of vertices.
* `PolyLink.TMarkovRel.exists_pos_forall_rel`, `PolyLink.ContFamily.eventually_tRel`: nearby
  braided links are related.
* `PolyLink.eventually_not_shades`, `PolyLink.ContFamily.eventually_admissible`,
  `PolyLink.ContFamily.eventually_unshaded`: the open conditions.
* `PolyLink.IsTransSawtooth.eventually`: a transverse sawtooth with moving apexes continues.
* `PolyLink.TResolves.eventually`: a resolution continues to related resolutions of nearby links.
-/

open Set Filter Topology Knot

namespace PolyLink

variable {n : ℕ}

/-! ### Nearby braided links -/

/-- **Links near a braided link are braided and related to it.** -/
theorem TMarkovRel.exists_pos_forall_rel {E : PolyLink n → PolyLink n → Prop}
    (hE : TMarkovRel E) {R : PolyLink n} (hR : R.Braided) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R' : PolyLink n, (∀ i, (R' i).length = (R i).length) →
      (∀ (i : Fin n) (j : ℕ) (h : j < (R i).length) (h' : j < (R' i).length),
        dist ((R' i)[j]) ((R i)[j]) < ε) → R'.Braided ∧ E R R' := by
  classical
  set k : Fin n → ℕ := fun i => (R i).length with hk
  have hk3 : ∀ i, 3 ≤ k i := hR.embedded.three_le
  have hRv : ofVertices k R.vertex = R := ofVertices_vertex R
  have hemb : Reidemeister.IsEmbedded (shapeNext k) R.vertex := by
    have h := hR.embedded
    rw [← hRv] at h
    exact (embedded_ofVertices_iff.1 h).2
  have hopen : IsOpen ({u : (Σ i, Fin (k i)) → R3 | Reidemeister.IsEmbedded (shapeNext k) u} ∩
      ⋂ a, {u | 0 < cross2 (u a) (u (shapeNext k a)) ∧
        0 < contactIncrement (u a) (u (shapeNext k a))}) := by
    refine (Reidemeister.isOpen_setOf_isEmbedded (shapeNext_injective k)).inter ?_
    refine isOpen_iInter_of_finite fun a => ?_
    refine (isOpen_lt (f := fun _ => (0 : ℝ)) continuous_const ?_).inter
      (isOpen_lt (f := fun _ => (0 : ℝ)) continuous_const ?_)
    · exact continuous_cross2 (continuous_apply a) (continuous_apply (shapeNext k a))
    · show Continuous fun u : (Σ i, Fin (k i)) → R3 =>
        u (shapeNext k a) 2 - u a 2 + cross2 (u a) (u (shapeNext k a))
      exact (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp
        (continuous_apply (shapeNext k a))).sub ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp
        (continuous_apply a))).add
        (continuous_cross2 (continuous_apply a) (continuous_apply (shapeNext k a)))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen R.vertex ⟨hemb, mem_iInter.2 fun a => by
    have he : (R.vertex a, R.vertex (shapeNext k a)) ∈ (ofVertices k R.vertex).edges :=
      mem_edges_ofVertices.2 ⟨a, rfl⟩
    rw [hRv] at he
    exact ⟨hR.positive _ he, hR.transverse _ he⟩⟩
  have hgood : ∀ u, (∀ b, dist (u b) (R.vertex b) < δ) → (ofVertices k u).Braided ∧
      Reidemeister.IsEmbedded (shapeNext k) u := by
    intro u hu
    obtain ⟨h1, h2'⟩ := hball (Metric.mem_ball.2 ((dist_pi_lt_iff hδ).2 hu))
    have h2 := mem_iInter.1 h2'
    refine ⟨⟨embedded_ofVertices_iff.2 ⟨hk3, h1⟩, fun e he => ?_, fun e he => ?_⟩, h1⟩ <;>
      obtain ⟨a, rfl⟩ := mem_edges_ofVertices.1 he
    · exact (h2 a).1
    · exact (h2 a).2
  refine ⟨δ, hδ, fun R' hlen hdist => ?_⟩
  set w : (Σ i, Fin (k i)) → R3 := fun p =>
    (R' p.1)[p.2.val]'(by rw [hlen]; exact p.2.isLt) with hw
  have h1 : ofVertices k w = R' := by
    funext i
    apply List.ext_getElem
    · simp [ofVertices, hlen, hk]
    · intro j h1 h2
      simp [ofVertices, hw]
  have hdw : ∀ b, dist (w b) (R.vertex b) < δ := fun ⟨i, j⟩ =>
    hdist i j.val j.isLt (by rw [hlen]; exact j.isLt)
  have key : ∀ S : Finset (Σ i, Fin (k i)),
      E R (ofVertices k fun b => if b ∈ S then w b else R.vertex b) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa [hRv] using hE.refl hR
    | insert a S ha ih =>
      set u : (Σ i, Fin (k i)) → R3 := fun b => if b ∈ S then w b else R.vertex b with hu
      have hmix : ∀ b, dist (u b) (R.vertex b) < δ := fun b => by
        by_cases hb : b ∈ S
        · simpa [hu, hb] using hdw b
        · simpa [hu, hb] using hδ
      have hupd : (fun b => if b ∈ insert a S then w b else R.vertex b) =
          Function.update u a (w a) := by
        funext b
        by_cases hb : b = a
        · subst hb
          simp
        · simp [hu, Finset.mem_insert, hb]
      rw [hupd]
      have hslide : Reidemeister.Slide (shapeNext k) u (Function.update u a (w a)) := by
        refine ⟨a, w a, rfl, fun τ hτ => (hgood _ fun b => ?_).2⟩
        by_cases hb : b = a
        · subst hb
          simp only [Function.update_self]
          exact Metric.mem_ball.1 ((convex_ball (R.vertex b) δ) (Metric.mem_ball.2 (hmix b))
            (Metric.mem_ball.2 (hdw b)) (by linarith [hτ.2]) hτ.1 (by ring))
        · rw [Function.update_of_ne hb]
          exact hmix b
      have hw' : (ofVertices k (Function.update u a (w a))).Braided := (hgood _ fun b => by
        by_cases hb : b = a
        · subst hb
          simpa using hdw b
        · rw [Function.update_of_ne hb]
          exact hmix b).1
      obtain ⟨i, A, V, V', B, l, h2, h3, h4, h5⟩ := exists_slide_data hk3 hslide
      set X : PolyLink n := Function.update (ofVertices k u) i (A :: V' :: B :: l) with hX
      have hrot : X.Rot (ofVertices k (Function.update u a (w a))) := by
        intro i'
        by_cases hi' : i' = i
        · subst hi'
          rw [hX, Function.update_self]
          exact h3.symm
        · rw [hX, Function.update_of_ne hi', h4 i' hi']
      have hXb : X.Braided := hrot.symm.braided hw'
      exact hE.trans ih (hE.trans
        (hE.slide (hgood u hmix).1 hXb ⟨i, A, V, V', B, l, h2, h5, rfl⟩) (hE.rot hXb hrot))
  have hfin := key Finset.univ
  simp only [Finset.mem_univ, if_true] at hfin
  rw [h1] at hfin
  exact ⟨h1 ▸ (hgood w hdw).1, hfin⟩

section Family

variable {X : Type*} [TopologicalSpace X] {Q : X → PolyLink n} {p₀ : X}

/-- In a continuous family, the links near a braided one are braided and related to it. -/
theorem ContFamily.eventually_tRel {E : PolyLink n → PolyLink n → Prop} (hE : TMarkovRel E)
    (hQ : ContFamily Q) (hR : (Q p₀).Braided) :
    ∀ᶠ p in 𝓝 p₀, (Q p).Braided ∧ E (Q p₀) (Q p) := by
  obtain ⟨ε, hε, hball⟩ := hE.exists_pos_forall_rel hR
  filter_upwards [hQ.eventually_dist_lt p₀ hε] with p hp
  exact hball (Q p) (fun i => (hQ i).1 p p₀) fun i j h h' => hp i j h h'

/-- **The edges of a family.** The edges of a continuous family of links are moving pairs of
consecutive vertices, and different vertices of an embedded member are at different places. -/
theorem ContFamily.exists_vertices (hQ : ContFamily Q) (p₀ : X) :
    ∃ (ι : Type) (_ : Fintype ι) (next : ι → ι) (v : ι → X → R3), Function.Injective next ∧
      (∀ a, Continuous (v a)) ∧ (∀ p, (Q p).edges = range fun a => (v a p, v (next a) p)) ∧
      ∀ p, (Q p).Embedded → Function.Injective fun a => v a p := by
  set k : Fin n → ℕ := fun i => (Q p₀ i).length with hk
  have hQv : ∀ p, Q p = ofVertices k fun a => (Q p a.1).getD a.2.val 0 := by
    intro p
    funext i
    apply List.ext_getElem
    · simp [ofVertices, hk, (hQ i).1 p p₀]
    · intro j h1 h2
      simp [ofVertices, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  refine ⟨Σ i, Fin (k i), inferInstance, shapeNext k, fun a p => (Q p a.1).getD a.2.val 0,
    shapeNext_injective k, fun a => (hQ a.1).2 a.2.val, fun p => ?_, fun p hp => ?_⟩
  · ext e
    rw [hQv p, mem_edges_ofVertices, mem_range]
    exact exists_congr fun a => eq_comm
  · rw [hQv p] at hp
    exact (embedded_ofVertices_iff.1 hp).2.injective

/-- Transversality is open. -/
theorem ContFamily.eventually_transverse (hQ : ContFamily Q) (h : (Q p₀).Transverse) :
    ∀ᶠ p in 𝓝 p₀, (Q p).Transverse := by
  obtain ⟨ι, _, next, v, -, hv, he, -⟩ := hQ.exists_vertices p₀
  have h0 : ∀ a, ∀ᶠ p in 𝓝 p₀, 0 < contactIncrement (v a p) (v (next a) p) := fun a => by
    refine Continuous.tendsto ?_ p₀ |>.eventually (lt_mem_nhds (h _ (he p₀ ▸ mem_range_self a)))
    exact (((PiLp.continuous_apply 2 _ 2).comp (hv (next a))).sub
      ((PiLp.continuous_apply 2 _ 2).comp (hv a))).add (continuous_cross2 (hv a) (hv (next a)))
  filter_upwards [eventually_all.2 h0] with p hp e hep
  rw [he p] at hep
  obtain ⟨a, rfl⟩ := hep
  exact hp a

/-- General position with respect to the axis is open. -/
theorem ContFamily.eventually_axisGeneric (hQ : ContFamily Q) (h : (Q p₀).AxisGeneric) :
    ∀ᶠ p in 𝓝 p₀, (Q p).AxisGeneric := by
  obtain ⟨ι, _, next, v, -, hv, he, -⟩ := hQ.exists_vertices p₀
  have h0 : ∀ a, ∀ᶠ p in 𝓝 p₀, cross2 (v a p) (v (next a) p) ≠ 0 := fun a =>
    (continuous_cross2 (hv a) (hv (next a))).continuousAt.eventually_ne
      (h _ (he p₀ ▸ mem_range_self a))
  filter_upwards [eventually_all.2 h0] with p hp e hep
  rw [he p] at hep
  obtain ⟨a, rfl⟩ := hep
  exact hp a

/-- **Not shading is open.** In a continuous family, two negative edges of an admissible member
the first of which does not shade the second do so in no nearby member. -/
theorem eventually_not_shades {ι : Type} {next : ι → ι}
    {v : ι → X → R3} (hnext : Function.Injective next) (hv : ∀ a, Continuous (v a))
    (he : ∀ p, (Q p).edges = range fun a => (v a p, v (next a) p))
    (hinj : ∀ p, (Q p).Embedded → Function.Injective fun a => v a p)
    (hemb : (Q p₀).Embedded) (hT : (Q p₀).Transverse) {a b : ι}
    (ha : cross2 (v a p₀) (v (next a) p₀) < 0) (hb : cross2 (v b p₀) (v (next b) p₀) < 0)
    (h : ¬ Shades (v a p₀, v (next a) p₀) (v b p₀, v (next b) p₀)) :
    ∀ᶠ p in 𝓝 p₀, ¬ Shades (v a p, v (next a) p) (v b p, v (next b) p) := by
  have hmem : ∀ c p, (v c p, v (next c) p) ∈ (Q p).edges := fun c p => he p ▸ mem_range_self c
  have hrise : ∀ c, cross2 (v c p₀) (v (next c) p₀) < 0 →
      ∀ᶠ p in 𝓝 p₀, cross2 (v c p) (v (next c) p) ≠ 0 ∧ v c p 2 < v (next c) p 2 := fun c hc =>
    ((continuous_cross2 (hv c) (hv (next c))).continuousAt.eventually_ne hc.ne).and
      (((PiLp.continuous_apply 2 _ 2).comp (hv c)).continuousAt.eventually_lt
        ((PiLp.continuous_apply 2 _ 2).comp (hv (next c))).continuousAt
        (hT.height_lt (U := (v c p₀, v (next c) p₀)) ⟨hmem c p₀, hc⟩))
  by_cases hab : a = b
  · subst hab
    filter_upwards [hrise a ha] with p hp
    exact not_shades_self hp.1 hp.2
  by_cases hba : next a = b
  · filter_upwards [hrise a ha, hrise b hb] with p hpa hpb
    exact not_shades_of_above hpb.1 hpb.2 hpa.2 (Or.inl (show v (next a) p = v b p by rw [hba]))
  by_cases hab' : next b = a
  · filter_upwards [hrise a ha, hrise b hb] with p hpa hpb
    exact not_shades_of_below hpb.1 hpb.2 hpa.2 (Or.inl (show v (next b) p = v a p by rw [hab']))
  -- the two edges are disjoint
  have hi := hinj p₀ hemb
  have hne : (v a p₀, v (next a) p₀) ≠ (v b p₀, v (next b) p₀) := fun h' =>
    hab (hi (Prod.mk.inj h').1)
  have hdisj : ∀ x ∈ segment ℝ (v a p₀) (v (next a) p₀),
      x ∉ segment ℝ (v b p₀) (v (next b) p₀) := by
    intro x hx hx'
    obtain ⟨h1, h2⟩ := hemb.inter _ (hmem a p₀) _ (hmem b p₀) hne x hx hx'
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hab (hi (h1.symm.trans h2))
    · exact hab' (hi (h1.symm.trans h2)).symm
    · exact hba (hi (h1.symm.trans h2))
    · exact hab (hnext (hi (h1.symm.trans h2)))
  set K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K,
      ¬ Coincides (AffineMap.lineMap (v b p) (v (next b) p) y.1)
        (AffineMap.lineMap (v a p) (v (next a) p) y.2.2) y.2.1 := by
    refine hKc.eventually_forall_of_forall_eventually fun y hy => ?_
    have hcl : IsClosed {z : X × (ℝ × ℝ × ℝ) |
        Coincides (AffineMap.lineMap (v b z.1) (v (next b) z.1) z.2.1)
          (AffineMap.lineMap (v a z.1) (v (next a) z.1) z.2.2.2) z.2.2.1} := by
      have c1 : ∀ c : ι, Continuous fun z : X × (ℝ × ℝ × ℝ) => v c z.1 :=
        fun c => (hv c).comp continuous_fst
      have hU : Continuous fun z : X × (ℝ × ℝ × ℝ) =>
          (AffineMap.lineMap (v b z.1) (v (next b) z.1) z.2.1 : R3) :=
        (c1 b).lineMap (c1 (next b)) (by fun_prop)
      have hV : Continuous fun z : X × (ℝ × ℝ × ℝ) =>
          (AffineMap.lineMap (v a z.1) (v (next a) z.1) z.2.2.2 : R3) :=
        (c1 a).lineMap (c1 (next a)) (by fun_prop)
      exact (isClosed_eq ((PiLp.continuous_apply 2 _ 2).comp hV)
        ((PiLp.continuous_apply 2 _ 2).comp hU)).inter
        ((isClosed_eq ((PiLp.continuous_apply 2 _ 0).comp hV)
          ((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul
            ((PiLp.continuous_apply 2 _ 0).comp hU))).inter
        (isClosed_eq ((PiLp.continuous_apply 2 _ 1).comp hV)
          ((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul
            ((PiLp.continuous_apply 2 _ 1).comp hU))))
    refine hcl.isOpen_compl.mem_nhds (show ¬ _ from fun hco => ?_)
    obtain ⟨ht, hσ, hs⟩ := hy
    rcases hσ.2.lt_or_eq with hlt | heq
    · exact h ⟨y.1, ht, y.2.1, ⟨hσ.1, hlt⟩, _, lineMap_mem_segment ℝ _ _ hs, hco⟩
    · obtain ⟨h2, h0, h1⟩ := hco
      simp only [heq, one_mul] at h0 h1
      refine hdisj _ (lineMap_mem_segment ℝ _ _ hs) ?_
      rw [ext3 h0 h1 h2]
      exact lineMap_mem_segment ℝ _ _ ht
  filter_upwards [hev] with p hp
  rintro ⟨t, ht, σ, hσ, x, hx, hco⟩
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  exact hp (t, σ, s) ⟨ht, ⟨hσ.1, hσ.2.le⟩, hs⟩ hco

/-- The negative edges of nearby members come from negative edges. -/
theorem ContFamily.eventually_neg_of_neg {ι : Type} [Fintype ι] {next : ι → ι} {v : ι → X → R3}
    (hv : ∀ a, Continuous (v a)) (he : ∀ p, (Q p).edges = range fun a => (v a p, v (next a) p))
    (hg : (Q p₀).AxisGeneric) :
    ∀ᶠ p in 𝓝 p₀, ∀ U ∈ (Q p).negEdges,
      ∃ a, U = (v a p, v (next a) p) ∧ cross2 (v a p₀) (v (next a) p₀) < 0 := by
  have hpos : ∀ a, 0 < cross2 (v a p₀) (v (next a) p₀) →
      ∀ᶠ p in 𝓝 p₀, 0 < cross2 (v a p) (v (next a) p) := fun a ha =>
    (continuous_cross2 (hv a) (hv (next a))).tendsto p₀ |>.eventually (lt_mem_nhds ha)
  filter_upwards [eventually_all.2 fun a => eventually_all.2 (hpos a)] with p hp U hU
  obtain ⟨a, rfl⟩ := he p ▸ hU.1
  refine ⟨a, rfl, ?_⟩
  rcases lt_or_gt_of_ne (hg _ (he p₀ ▸ mem_range_self a)) with h1 | h1
  · exact h1
  · exact absurd (hp a h1) (not_lt.2 hU.2.le)

/-- **Being admissible is open.** -/
theorem ContFamily.eventually_admissible (hQ : ContFamily Q) (h : (Q p₀).Admissible) :
    ∀ᶠ p in 𝓝 p₀, (Q p).Admissible := by
  obtain ⟨ι, _, next, v, hnext, hv, he, hinj⟩ := hQ.exists_vertices p₀
  obtain ⟨rank, hrank⟩ := h.acyclic
  have hns : ∀ a b, cross2 (v a p₀) (v (next a) p₀) < 0 → cross2 (v b p₀) (v (next b) p₀) < 0 →
      ¬ Shades (v a p₀, v (next a) p₀) (v b p₀, v (next b) p₀) →
      ∀ᶠ p in 𝓝 p₀, ¬ Shades (v a p, v (next a) p) (v b p, v (next b) p) := fun a b =>
    eventually_not_shades hnext hv he hinj h.embedded h.transverse
  filter_upwards [hQ.eventually_embedded h.embedded, hQ.eventually_transverse h.transverse,
    hQ.eventually_axisGeneric h.axisGeneric, ContFamily.eventually_neg_of_neg hv he h.axisGeneric,
    eventually_all.2 fun a => eventually_all.2 fun b =>
      eventually_all.2 fun ha => eventually_all.2 fun hb => eventually_all.2 (hns a b ha hb)]
    with p hp hpT hpg hneg hshade
  refine ⟨hp, hpT, hpg, Function.extend (fun a => (v a p, v (next a) p))
    (fun a => rank (v a p₀, v (next a) p₀)) (fun _ => 0), fun U hU V hV hVU => ?_⟩
  obtain ⟨a, rfl, ha⟩ := hneg U hU
  obtain ⟨b, rfl, hb⟩ := hneg V hV
  have hi : Function.Injective fun a => (v a p, v (next a) p) := fun c d hcd =>
    hinj p hp (Prod.mk.inj hcd).1
  rw [hi.extend_apply, hi.extend_apply]
  refine hrank _ ⟨he p₀ ▸ mem_range_self a, ha⟩ _ ⟨he p₀ ▸ mem_range_self b, hb⟩ ?_
  by_contra hsh
  exact hshade b a hb ha hsh hVU

/-- **Being unshaded is open.** -/
theorem ContFamily.eventually_unshaded (hQ : ContFamily Q) (hemb : (Q p₀).Embedded)
    (hT : (Q p₀).Transverse) (hg : (Q p₀).AxisGeneric) {i : Fin n} {A B : X → R3}
    {l : X → List R3} (hA : Continuous A)
    (hrot : ∀ p, (Q p i).IsRotated (A p :: B p :: l p)) (hneg : cross2 (A p₀) (B p₀) < 0)
    (h : (Q p₀).Unshaded (A p₀, B p₀)) : ∀ᶠ p in 𝓝 p₀, (Q p).Unshaded (A p, B p) := by
  obtain ⟨ι, _, next, v, hnext, hv, he, hinj⟩ := hQ.exists_vertices p₀
  obtain ⟨c, hc⟩ : (A p₀, B p₀) ∈ range fun a => (v a p₀, v (next a) p₀) :=
    he p₀ ▸ mem_edges_of_isRotated (hrot p₀)
  obtain ⟨hc1, hc2⟩ := Prod.mk.inj hc
  rw [← hc1, ← hc2] at hneg h
  have hfar : ∀ a, a ≠ c → ∀ᶠ p in 𝓝 p₀, v a p ≠ A p := fun a ha => by
    have hne : v a p₀ ≠ A p₀ := fun h' => ha (hinj p₀ hemb (h'.trans hc1.symm))
    exact ((hv a).continuousAt.prodMk_nhds hA.continuousAt).eventually
      ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds
        (show (v a p₀, A p₀) ∈ {z : R3 × R3 | z.1 = z.2}ᶜ from hne))
  have hns : ∀ a, cross2 (v a p₀) (v (next a) p₀) < 0 →
      ∀ᶠ p in 𝓝 p₀, ¬ Shades (v a p, v (next a) p) (v c p, v (next c) p) := fun a ha =>
    eventually_not_shades hnext hv he hinj hemb hT ha hneg
      (h _ ⟨he p₀ ▸ mem_range_self a, ha⟩)
  filter_upwards [ContFamily.eventually_neg_of_neg hv he hg,
    eventually_all.2 fun a => eventually_all.2 (hns a),
    eventually_all.2 fun a => eventually_all.2 (hfar a)] with p hn hs hf V hV
  have hUc : (A p, B p) = (v c p, v (next c) p) := by
    obtain ⟨d, hd⟩ : (A p, B p) ∈ range fun a => (v a p, v (next a) p) :=
      he p ▸ mem_edges_of_isRotated (hrot p)
    obtain rfl : d = c := by
      by_contra hne
      exact hf d hne (Prod.mk.inj hd).1
    exact hd.symm
  obtain ⟨a, rfl, ha⟩ := hn V hV
  rw [hUc]
  exact hs a ha

/-- **Continuation of a transverse sawtooth with moving apexes.** -/
theorem IsTransSawtooth.eventually (hQ : ContFamily Q) {i : Fin n} {A B : X → R3}
    {l : X → List R3} (hA : Continuous A) (hB : Continuous B) (hl : ContList l)
    (hrot : ∀ p, (Q p i).IsRotated (A p :: B p :: l p))
    {ts : List ((X → R3) × ℝ)} {D : X → R3} (hts : ∀ f ∈ ts, Continuous f.1) (hD : Continuous D)
    (hemb : (Q p₀).Embedded) (hneg : cross2 (A p₀) (B p₀) < 0)
    (h : IsTransSawtooth (Q p₀) (A p₀) (B p₀) (ts.map fun f => (f.1 p₀, f.2)) (D p₀)) :
    ∀ᶠ p in 𝓝 p₀, IsTransSawtooth (Q p) (A p) (B p) (ts.map fun f => (f.1 p, f.2)) (D p) := by
  have key : ∀ (ts : List ((X → R3) × ℝ)), (∀ f ∈ ts, Continuous f.1) → ∀ Y : X → R3,
      Continuous Y →
      (∀ T ∈ sawTeeth (A p₀) (B p₀) (Y p₀) (ts.map fun f => (f.1 p₀, f.2)) (D p₀),
        0 < contactIncrement T.1 T.2.1 ∧ 0 < contactIncrement T.2.1 T.2.2) →
      ∀ᶠ p in 𝓝 p₀, ∀ T ∈ sawTeeth (A p) (B p) (Y p) (ts.map fun f => (f.1 p, f.2)) (D p),
        0 < contactIncrement T.1 T.2.1 ∧ 0 < contactIncrement T.2.1 T.2.2 := by
    have hI : ∀ {f g : X → R3}, Continuous f → Continuous g →
        Continuous fun p => contactIncrement (f p) (g p) := fun hf hg =>
      (((PiLp.continuous_apply 2 _ 2).comp hg).sub ((PiLp.continuous_apply 2 _ 2).comp hf)).add
        (continuous_cross2 hf hg)
    intro ts
    induction ts with
    | nil =>
      intro _ Y hY h
      simp only [List.map_nil, sawTeeth, List.mem_singleton, forall_eq] at h ⊢
      exact ((hI hY hD).tendsto p₀ |>.eventually (lt_mem_nhds h.1)).and
        ((hI hD hB).tendsto p₀ |>.eventually (lt_mem_nhds h.2))
    | cons f ts ih =>
      intro hts Y hY h
      simp only [List.map_cons, sawTeeth, List.forall_mem_cons] at h ⊢
      have hy : Continuous fun p => AffineMap.lineMap (A p) (B p) f.2 :=
        hA.lineMap hB continuous_const
      have hf := hts f List.mem_cons_self
      exact (((hI hY hf).tendsto p₀ |>.eventually (lt_mem_nhds h.1.1)).and
        ((hI hf hy).tendsto p₀ |>.eventually (lt_mem_nhds h.1.2))).and
        (ih (fun g hg => hts g (List.mem_cons_of_mem _ hg)) _ hy h.2)
  filter_upwards [IsSawtooth.eventually hQ hA hB hl hrot hts hD hemb hneg h.isSawtooth,
    key ts hts A hA h.transverse] with p h1 h2
  exact ⟨h1, h2⟩

/-- **Continuation of a step.** -/
theorem TStep.eventually (hQ : ContFamily Q) (hadm : (Q p₀).Admissible) {R₀ : PolyLink n}
    (h : (Q p₀).TStep R₀) :
    ∃ R : X → PolyLink n, ContFamily R ∧ R p₀ = R₀ ∧ ∀ᶠ p in 𝓝 p₀, (Q p).TStep (R p) := by
  obtain ⟨i, A₀, B₀, l₀, ts, D, hrot, hneg, hsaw, hun, rfl⟩ := h
  obtain ⟨A, B, l, hA, hB, hl, rfl, rfl, rfl, hrotp⟩ := (hQ i).exists_isRotated hrot
  refine ⟨fun p => Function.update (Q p) i (A p :: (sawInner (A p) (B p) ts D ++ B p :: l p)),
    hQ.update_sawInner i hA hB hl ts D, rfl, ?_⟩
  have hts : ∀ f ∈ ts.map fun a => ((fun _ : X => a.1), a.2), Continuous f.1 := by
    intro f hf
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
    exact continuous_const
  have hmap : ∀ p : X,
      ((ts.map fun a => ((fun _ : X => a.1), a.2)).map fun f => (f.1 p, f.2)) = ts := fun p => by
    simp [List.map_map, Function.comp_def]
  have hev := IsTransSawtooth.eventually hQ hA hB hl hrotp hts
    (continuous_const : Continuous fun _ : X => D) hadm.embedded hneg (by rwa [hmap])
  have hneg_ev : ∀ᶠ p in 𝓝 p₀, cross2 (A p) (B p) < 0 :=
    (continuous_cross2 hA hB).tendsto p₀ |>.eventually (gt_mem_nhds hneg)
  filter_upwards [hev, hneg_ev,
    hQ.eventually_unshaded hadm.embedded hadm.transverse hadm.axisGeneric hA hrotp hneg hun]
    with p h1 h2 h3
  rw [hmap] at h1
  exact ⟨i, A p, B p, l p, ts, D, hrotp p, h2, h1, h3, rfl⟩

/-- **Continuation of a resolution.** In a continuous family, a resolution of an admissible
member gives related resolutions of the nearby members. -/
theorem TResolves.eventually {E : PolyLink n → PolyLink n → Prop} (hE : TMarkovRel E)
    (hQ : ContFamily Q) (hadm : (Q p₀).Admissible) {R₀ : PolyLink n}
    (h : (Q p₀).TResolves R₀) :
    ∀ᶠ p in 𝓝 p₀, (Q p).Admissible ∧ ∃ R, (Q p).TResolves R ∧ E R₀ R := by
  have key : ∀ {P : PolyLink n}, Relation.ReflTransGen TStep P R₀ → ∀ Q : X → PolyLink n,
      ContFamily Q → Q p₀ = P → P.Admissible → ∃ R : X → PolyLink n, ContFamily R ∧
        R p₀ = R₀ ∧ ∀ᶠ p in 𝓝 p₀, Relation.ReflTransGen TStep (Q p) (R p) := by
    intro P hP
    induction hP using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro Q hQ hQ0 _
      exact ⟨Q, hQ, hQ0, Eventually.of_forall fun p => Relation.ReflTransGen.refl⟩
    | head hstep _ ih =>
      intro Q hQ hQ0 hadm
      subst hQ0
      obtain ⟨Q₁, hQ₁, hQ₁0, hev₁⟩ := TStep.eventually hQ hadm hstep
      obtain ⟨R, hR, hR0, hev⟩ := ih Q₁ hQ₁ hQ₁0 (hstep.admissible hadm)
      refine ⟨R, hR, hR0, ?_⟩
      filter_upwards [hev₁, hev] with p h1 h2
      exact Relation.ReflTransGen.head h1 h2
  obtain ⟨R, hR, rfl, hev⟩ := key h.1 Q hQ rfl hadm
  filter_upwards [hev, hQ.eventually_admissible hadm, hR.eventually_tRel hE (h.braided hadm)]
    with p h1 h2 h3
  exact ⟨h2, R p, ⟨h1, h3.1.positive⟩, h3.2⟩

end Family

end PolyLink
