import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreEdges
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.CurveSubcomplex

/-!
# Half edges of cores

A subcomplex made of graphs in disjoint tubes, each run in a given direction, consists of edges
and vertices. The halves of the edges from the middle to the later vertex are disjoint and hold
every vertex. Off them the singular field is a positive multiple of the given direction along the
graph.

## Main results

* `Canon.ShiftedTube.exists_halfEdges`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

namespace SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] {T T' : SmoothTriangulation n M}

/-- The weight off some vertices vanishes exactly on the simplices they span. -/
theorem offWeight_compl_eq_zero_iff (C : Finset (Fin T.numVertices)) (q : M) :
    T.offWeight Cᶜ q = 0 ↔ q ∈ T.simplex C := by
  classical
  set y := (T.homeo.symm q).1
  obtain ⟨s, -, hy⟩ := mem_iUnion₂.1 (T.homeo.symm q).2
  rw [offWeight, Finset.sum_eq_zero_iff_of_nonneg fun v _ => hy.1.1 v]
  constructor
  · exact fun h => ⟨T.homeo.symm q,
      ⟨hy.1, fun v hv => h v (Finset.mem_compl.2 hv)⟩, T.homeo.apply_symm_apply q⟩
  · rintro ⟨x, hx, rfl⟩ v hv
    simpa [y] using hx.2 v (Finset.mem_compl.1 hv)

end SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  [Nonempty M] {ι : Type*} [Finite ι]

namespace ShiftedTube

variable {T : SmoothTriangulation 3 M} {C : Finset (Fin T.numVertices)} {S : ι → ShiftedTube M}

omit [T2Space M] in
private theorem mem_openSimplexImage_line {a b : Fin T.numVertices} (hab : a ≠ b)
    (he : {a, b} ∈ T.complex.faces) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    T.extend (AffineMap.lineMap (Pi.single a 1 : Fin T.numVertices → ℝ) (Pi.single b 1) x) ∈
      T.openSimplexImage {a, b} := by
  have hm := lineMap_single_mem_closedSimplex (a := a) (b := b) (Ioo_subset_Icc_self hx)
  refine ⟨⟨_, mem_iUnion₂.2 ⟨_, he, hm⟩⟩, ⟨hm, fun v hv => ?_⟩, (T.extend_apply _).symm⟩
  rcases Finset.mem_insert.1 hv with rfl | hv
  · simp [AffineMap.lineMap_apply_module, hab]
    linarith [hx.2]
  · rw [Finset.mem_singleton] at hv
    subst hv
    simp [AffineMap.lineMap_apply_module, Ne.symm hab, hx.1]

omit [T2Space M] in
private theorem mem_openSimplexImage_vertex (v : Fin T.numVertices) :
    T.extend (Pi.single v 1) ∈ T.openSimplexImage {v} := by
  have hm : (Pi.single v 1 : Fin T.numVertices → ℝ) ∈ closedSimplex {v} :=
    ⟨single_mem_stdSimplex _ v, fun w hw => by simp [Finset.mem_singleton.not.1 hw]⟩
  exact ⟨⟨_, mem_iUnion₂.2 ⟨_, T.complex.singleton_mem v, hm⟩⟩, ⟨hm, by simp⟩,
    (T.extend_apply _).symm⟩

omit [T2Space M] in
private theorem image_segment_eq {a b : Fin T.numVertices} (hab : a ≠ b) :
    T.extend '' segment ℝ (simplexBarycentre {a, b}) (Pi.single b 1) =
      T.extend ∘ (fun x =>
        AffineMap.lineMap (Pi.single a 1 : Fin T.numVertices → ℝ) (Pi.single b 1) x) ''
        Icc (1 / 2 : ℝ) 1 := by
  set l := AffineMap.lineMap (k := ℝ) (Pi.single a 1 : Fin T.numVertices → ℝ) (Pi.single b 1)
  rw [image_comp, ← segment_eq_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  change _ = T.extend '' (l '' segment ℝ (1 / 2 : ℝ) 1)
  rw [image_segment, AffineMap.lineMap_apply_one]
  refine congrArg (fun z => T.extend '' segment ℝ z (Pi.single b (1 : ℝ))) (funext fun v => ?_)
  simp only [l, AffineMap.lineMap_apply_module, simplexBarycentre]
  rcases eq_or_ne v a with rfl | hva
  · simp [hab, Finset.card_pair hab]
    norm_num
  rcases eq_or_ne v b with rfl | hvb
  · simp [Ne.symm hab, Finset.card_pair hab]
  · simp [hva, hvb]

omit [T2Space M] [Nonempty M] in
/-- A point on the simplices spanned by some vertices is in the open simplex of a face of them. -/
private theorem exists_mem_openSimplexImage {q : M} (hq : q ∈ T.simplex C) :
    ∃ u ∈ T.complex.faces, u ⊆ C ∧ q ∈ T.openSimplexImage u := by
  classical
  obtain ⟨x, hx, rfl⟩ := hq
  obtain ⟨u₀, hu₀, hxu⟩ := mem_iUnion₂.1 x.2
  let u := Finset.univ.filter fun v => x.1 v ≠ 0
  have hxu' : x.1 ∈ openSimplex u := ⟨⟨hxu.1, fun v hv => by simpa [u] using hv⟩,
    fun v hv => (hxu.1.1 v).lt_of_ne' (Finset.mem_filter.1 hv).2⟩
  have hune : u.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hxu.1.2
    rw [Finset.sum_eq_zero fun v _ => hxu'.1.2 v (by simp [h])] at this
    exact zero_ne_one this
  exact ⟨u, (T.complex.isRelLowerSet_faces hu₀).2
    (fun v hv => by_contra fun h => (Finset.mem_filter.1 hv).2 (hxu.2 v h)) hune,
    fun v hv => by_contra fun h => (Finset.mem_filter.1 hv).2 (hx.2 v h), ⟨x, hxu', rfl⟩⟩

omit [T2Space M] in
private theorem eq_extend_single {v : Fin T.numVertices} {q : M}
    (hq : q ∈ T.openSimplexImage {v}) : q = T.extend (Pi.single v 1) := by
  obtain ⟨x, hx, rfl⟩ := hq
  rw [← T.extend_apply]
  refine congrArg T.extend (funext fun w => ?_)
  rcases eq_or_ne w v with rfl | hw
  · have := hx.1.1.2
    rw [Finset.sum_eq_single w (fun z _ hz => hx.1.2 z (by simp [hz])) (by simp)] at this
    simp [this]
  · simp [hw, hx.1.2 w (by simp [hw])]

omit [T2Space M] in
private theorem exists_eq_line {a b : Fin T.numVertices} (hab : a ≠ b) {q : M}
    (hq : q ∈ T.openSimplexImage {a, b}) : ∃ x ∈ Ioo (0 : ℝ) 1, q =
      T.extend (AffineMap.lineMap (Pi.single a 1 : Fin T.numVertices → ℝ) (Pi.single b 1) x) := by
  obtain ⟨x, hx, rfl⟩ := hq
  have hx' := hx.1.1.2
  rw [← Finset.sum_subset (Finset.subset_univ {a, b}) fun v _ hv => hx.1.2 v hv,
    Finset.sum_pair hab] at hx'
  have ha := hx.2 a (by simp)
  have hb := hx.2 b (by simp)
  refine ⟨x.1 b, ⟨hb, by linarith⟩, ?_⟩
  rw [← T.extend_apply]
  refine congrArg T.extend (funext fun v => ?_)
  rcases eq_or_ne v a with rfl | hva
  · simp [AffineMap.lineMap_apply_module, hab]
    linarith
  rcases eq_or_ne v b with rfl | hvb
  · simp [AffineMap.lineMap_apply_module, hab.symm]
  · simp [AffineMap.lineMap_apply_module, hva, hvb, hx.1.2 v (by simp [hva, hvb])]

private theorem exists_oriented_time
    (hdisj : ∀ i j p q, ‖p.2‖ < 1 → ‖q.2‖ < 1 → (S i).tube p = (S j).tube q → i = j)
    (hC : T.simplex C = ⋃ i, range fun t => (S i).tube (t, (S i).curve t))
    {s : ι → ℝ} (hs : ∀ i, s i ≠ 0) {e : Finset (Fin T.numVertices)} (heT : e ∈ T.complex.faces)
    (heC : e ⊆ C) (hcard : e.card = 2) :
    ∃ (a b : Fin T.numVertices) (i : ι) (τ : ℝ → ℝ), e = {a, b} ∧ a ≠ b ∧ Continuous τ ∧
      StrictMonoOn (fun x => s i * τ x) (Icc 0 1) ∧ |τ 1 - τ 0| < 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (S i).tube (τ x, (S i).curve (τ x)) =
        T.extend (AffineMap.lineMap (Pi.single a 1 : Fin T.numVertices → ℝ) (Pi.single b 1) x)) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, ∃ (d : ℝ) (σ : ℂ), 0 < s i * d ∧
        HasStrictDerivAt (S i).curve σ (τ x) ∧
        (mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 3) T.extend (closedSimplex e)
            (AffineMap.lineMap (Pi.single a 1 : Fin T.numVertices → ℝ) (Pi.single b 1) x)
            (Pi.single b 1 - Pi.single a 1 : Fin T.numVertices → ℝ) : (EuclideanSpace ℝ (Fin 3))) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube (τ x, (S i).curve (τ x)) (d, d • σ) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard
  have hsub : a ∈ C ∧ b ∈ C := by simpa [Finset.insert_subset_iff] using heC
  obtain ⟨i, τ, hτc, hτi, hlen, hval, hder⟩ :=
    exists_edge_time hdisj hC hab heT hsub.1 hsub.2
  have hmul : InjOn (fun x => s i * τ x) (Icc 0 1) := fun x hx y hy h =>
    hτi hx hy (mul_left_cancel₀ (hs i) h)
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  rcases (continuous_const.mul hτc).continuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hmul with
    hmon | hanti
  · refine ⟨a, b, i, τ, rfl, hab, hτc, hmon, hlen, hval, fun x hx => ?_⟩
    obtain ⟨d, σ, hd, hσ, e'⟩ := hder x hx
    have := hmon h0 h1 one_pos
    simp only [Pi.mul_apply] at this
    refine ⟨d, σ, ?_, hσ, e'⟩
    exact pos_of_mul_pos_left (b := (τ 1 - τ 0) ^ 2)
      (by nlinarith [mul_pos (show 0 < s i * (τ 1 - τ 0) by linarith) hd]) (sq_nonneg _)
  · have hflip : ∀ x : ℝ,
        AffineMap.lineMap (Pi.single b 1 : Fin T.numVertices → ℝ) (Pi.single a 1) x =
        AffineMap.lineMap (Pi.single a 1 : Fin T.numVertices → ℝ) (Pi.single b 1) (1 - x) :=
      fun x => (AffineMap.lineMap_apply_one_sub _ _ _).symm
    have hI : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → 1 - x ∈ Icc (0 : ℝ) 1 := fun h =>
      ⟨by linarith [h.2], by linarith [h.1]⟩
    refine ⟨b, a, i, fun x => τ (1 - x), Finset.pair_comm _ _, hab.symm,
      hτc.comp (by fun_prop), fun x hx y hy h => hanti (hI hy) (hI hx) (by linarith),
      by simpa [abs_sub_comm] using hlen, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hflip]
      exact hval _ (hI hx)
    · obtain ⟨d, σ, hd, hσ, e'⟩ := hder (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have := hanti h0 h1 one_pos
      simp only [Pi.mul_apply] at this
      refine ⟨-d, σ, ?_, hσ, ?_⟩
      · exact pos_of_mul_pos_left (b := (τ 1 - τ 0) ^ 2)
          (by nlinarith [mul_pos (show 0 < -(s i * (τ 1 - τ 0)) by linarith) hd]) (sq_nonneg _)
      rw [hflip, show (Pi.single a 1 - Pi.single b 1 : Fin T.numVertices → ℝ) =
          -(Pi.single b 1 - Pi.single a 1) by simp]
      refine (map_neg _ _).trans ((congrArg Neg.neg e').trans ?_)
      refine (map_neg _ _).symm.trans (congrArg _ ?_)
      show -((d, d • σ) : ℝ × ℂ) = (-d, (-d) • σ)
      simp

/-- The edges of a subcomplex made of graphs in disjoint tubes, each run with a sign: the halves
from the middle of an edge to its later vertex hold each vertex once and are disjoint, and at the
other points of the subcomplex the section has a strict derivative and the singular field is a
positive multiple of the signed vector along the graph. -/
theorem exists_halfEdges
    (hdisj : ∀ i j p q, ‖p.2‖ < 1 → ‖q.2‖ < 1 → (S i).tube p = (S j).tube q → i = j)
    (hO : ∀ q, T.offWeight Cᶜ q = 0 ↔ ∃ i t, (S i).tube (t, (S i).curve t) = q)
    {s : ι → ℝ} (hs : ∀ i, s i ≠ 0) :
    ∃ v : {e // e ∈ T.complex.faces ∧ e ⊆ C ∧ e.card = 2} → Fin T.numVertices,
      Injective v ∧ (∀ e, v e ∈ e.1) ∧ (∀ w ∈ C, ∃ e, v e = w) ∧
      Pairwise (fun e e' => Disjoint
        (T.extend '' segment ℝ (simplexBarycentre e.1) (Pi.single (v e) 1))
        (T.extend '' segment ℝ (simplexBarycentre e'.1) (Pi.single (v e') 1))) ∧
      (∀ e, ∃ (i : ι) (l u : ℝ), 0 < s i * (u - l) ∧ |u - l| < 1 ∧
        (S i).tube (u, (S i).curve u) = T.extend (Pi.single (v e) 1) ∧
        T.extend '' segment ℝ (simplexBarycentre e.1) (Pi.single (v e) 1) =
          (fun t => (S i).tube (t, (S i).curve t)) '' uIcc l u) ∧
      ∀ q, T.offWeight Cᶜ q = 0 →
        (∀ e, q ∉ T.extend '' segment ℝ (simplexBarycentre e.1) (Pi.single (v e) 1)) →
          ∃ (i : ι) (t : ℝ) (σ : ℂ) (κ : ℝ), 0 < κ ∧ (S i).tube (t, (S i).curve t) = q ∧
            HasStrictDerivAt (S i).curve σ t ∧
            (s i • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube (t, (S i).curve t) (1, σ) :
                (EuclideanSpace ℝ (Fin 3))) =
              κ • (T.stiefelField q : (EuclideanSpace ℝ (Fin 3))) := by
  classical
  let G : ι → ℝ → M := fun i t => (S i).tube (t, (S i).curve t)
  have hC : T.simplex C = ⋃ i, range (G i) := by
    ext q
    rw [← T.offWeight_compl_eq_zero_iff, hO]
    simp [G]
  choose A B I τ heAB hAB hτc hmono hlen hval hder using
    fun e : {e // e ∈ T.complex.faces ∧ e ⊆ C ∧ e.card = 2} =>
      exists_oriented_time hdisj hC hs e.2.1 e.2.2.1 e.2.2.2
  have hseg : ∀ e, T.extend '' segment ℝ (simplexBarycentre e.1) (Pi.single (B e) 1) =
      T.extend ∘ (fun x => AffineMap.lineMap (Pi.single (A e) 1 : Fin T.numVertices → ℝ)
        (Pi.single (B e) 1) x) '' Icc (1 / 2 : ℝ) 1 := fun e => by
    rw [heAB e]; exact image_segment_eq (hAB e)
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have hopen : ∀ e, ∀ x ∈ Ioo (0 : ℝ) 1, T.extend (AffineMap.lineMap
      (Pi.single (A e) 1 : Fin T.numVertices → ℝ) (Pi.single (B e) 1) x) ∈
        T.openSimplexImage e.1 := fun e x hx =>
    (heAB e).symm ▸ mem_openSimplexImage_line (hAB e) (heAB e ▸ e.2.1) hx
  have hlast : ∀ e, G (I e) (τ e 1) = T.extend (Pi.single (B e) 1) := fun e =>
    (hval e 1 h1).trans (by simp)
  have hper : ∀ i (k : ℤ) t, G i (t + k) = G i t := fun i k t => by
    simpa using ((S i).periodic_tube_curve.int_mul k) t
  have hn : ∀ i t, ‖((t, (S i).curve t) : ℝ × ℂ).2‖ < 1 := fun i t =>
    ((S i).norm_curve_le t).trans_lt (by norm_num)
  have hGinj : ∀ i j t t', G i t = G j t' → i = j ∧ ∃ k : ℤ, t' = t + k := fun i j t t' h => by
    obtain rfl := hdisj _ _ _ _ (hn i t) (hn j t') h
    exact ⟨rfl, ((S i).tube_eq_imp _ _ (hn i t) (hn i t') h).2⟩
  -- times shortly before the last vertex are inside the edge
  have hbefore : ∀ e, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      G (I e) (τ e 1 - δ / s (I e)) ∈ T.openSimplexImage e.1 := fun e => by
    have hlt := hmono e h0 h1 one_pos
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hlt)] with δ hδ
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Ioo zero_le_one
      (f := fun x => s (I e) * τ e x) (continuous_const.mul (hτc e)).continuousOn
      (show s (I e) * τ e 1 - δ ∈ Ioo _ _ from ⟨by linarith [hδ.2], by linarith [hδ.1]⟩)
    have hτx : τ e x = τ e 1 - δ / s (I e) := by
      refine mul_left_cancel₀ (hs (I e)) (hxe.trans ?_)
      rw [mul_sub, mul_div_cancel₀ _ (hs _)]
    rw [← hτx, show G (I e) (τ e x) = _ from hval e x (Ioo_subset_Icc_self hx)]
    exact hopen e x hx
  have hvinj : Injective B := fun e e' h => by
    obtain ⟨hI, k, hk⟩ := hGinj _ _ _ _ ((hlast e).trans (h ▸ (hlast e').symm))
    obtain ⟨δ, h₁, h₂⟩ := ((hbefore e).and (hbefore e')).exists
    rw [hk, ← hI, add_sub_right_comm, hper] at h₂
    exact Subtype.ext (Triangulation.eq_of_mem_openSimplexImage_of_mem _ h₁ h₂)
  have hcard : ∀ u ∈ T.complex.faces, u ⊆ C → u.card = 1 ∨ u.card = 2 := fun u hu huC => by
    have h₁ := (T.complex.isRelLowerSet_faces hu).1.card_pos
    have h₂ := card_le_two_of_subset hdisj hO hu huC
    omega
  have hvsurj : ∀ w ∈ C, ∃ e, B e = w := fun w hw => by
    have hwC : T.extend (Pi.single w 1) ∈ T.simplex C := by
      obtain ⟨x, hx, hxe⟩ := mem_openSimplexImage_vertex (T := T) w
      exact ⟨x, closedSimplex_mono (Finset.singleton_subset_iff.2 hw) hx.1, hxe⟩
    rw [hC] at hwC
    obtain ⟨i, t₀, ht₀⟩ := mem_iUnion.1 hwC
    set g : ℝ → M := fun δ => G i (t₀ - δ / s i) with hg
    have hgc : Continuous g := (S i).continuous_tube.comp ((by fun_prop : Continuous fun δ : ℝ =>
      t₀ - δ / s i).prodMk ((S i).exists_lipschitz.choose_spec.continuous.comp (by fun_prop)))
    have habs : 0 < |s i| := abs_pos.2 (hs i)
    -- small positive times give no vertex, so a point of an open edge
    have hnov : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v : Fin T.numVertices, g δ ≠ T.extend (Pi.single v 1) := by
      refine eventually_all.2 fun v => ?_
      have hset : ∀ δ δ', δ ∈ Ioo 0 |s i| → δ' ∈ Ioo 0 |s i| → g δ = g δ' → δ = δ' := by
        intro δ δ' hδ hδ' h
        obtain ⟨-, k, hk⟩ := hGinj _ _ _ _ h
        have hk0 : (k : ℝ) = (δ - δ') / s i := by rw [sub_div]; linarith
        have : |(k : ℝ)| < 1 := by
          rw [hk0, abs_div, div_lt_one habs, abs_lt]
          constructor <;> linarith [hδ.1, hδ.2, hδ'.1, hδ'.2]
        have hk1 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
        rw [hk1, Int.cast_zero, eq_comm, div_eq_zero_iff] at hk0
        exact sub_eq_zero.1 (hk0.resolve_right (hs i))
      by_cases hex : ∃ δ₀ ∈ Ioo 0 |s i|, g δ₀ = T.extend (Pi.single v 1)
      · obtain ⟨δ₀, hδ₀, h₀⟩ := hex
        filter_upwards [Ioo_mem_nhdsGT hδ₀.1] with δ hδ he
        exact hδ.2.ne (hset δ δ₀ ⟨hδ.1, hδ.2.trans hδ₀.2⟩ hδ₀ (he.trans h₀.symm))
      · filter_upwards [Ioo_mem_nhdsGT habs] with δ hδ he
        exact hex ⟨δ, hδ, he⟩
    have hopen' : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ∃ e : {e // e ∈ T.complex.faces ∧ e ⊆ C ∧ e.card = 2}, g δ ∈ T.openSimplexImage e.1 := by
      filter_upwards [hnov] with δ hδ
      obtain ⟨u, huf, huC, hgu⟩ := exists_mem_openSimplexImage (T := T) (C := C) (q := g δ)
        (by rw [hC]; exact mem_iUnion.2 ⟨i, _, rfl⟩)
      rcases hcard u huf huC with h₁ | h₂
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h₁
        exact absurd (eq_extend_single hgu) (hδ v)
      · exact ⟨⟨u, huf, huC, h₂⟩, hgu⟩
    obtain ⟨e, he⟩ := frequently_exists.1 hopen'.frequently
    obtain ⟨x₀, hx₀, hx₀g⟩ : g 0 ∈ G (I e) ∘ τ e '' Icc 0 1 := by
      refine ((isCompact_Icc.image ((S (I e)).continuous_tube.comp ((hτc e).prodMk
        ((S (I e)).exists_lipschitz.choose_spec.continuous.comp (hτc e))))).isClosed
        ).mem_of_frequently_of_tendsto (he.mono fun δ hδ => ?_)
        ((hgc.tendsto 0).mono_left nhdsWithin_le_nhds)
      rw [heAB e] at hδ
      obtain ⟨x, hx, hxq⟩ := exists_eq_line (hAB e) hδ
      exact ⟨x, Ioo_subset_Icc_self hx, (hval e x (Ioo_subset_Icc_self hx)).trans hxq.symm⟩
    have hg0 : g 0 = T.extend (Pi.single w 1) := by simp [g, ← ht₀, G]
    obtain rfl : I e = i := (hGinj _ _ _ _ hx₀g).1
    by_contra! hne
    have hx00 : x₀ = 0 := by
      by_contra h0'
      rcases hx₀.2.lt_or_eq with h₁ | h₁
      · have := Triangulation.eq_of_mem_openSimplexImage_of_mem _
          (hopen e x₀ ⟨hx₀.1.lt_of_ne' h0', h₁⟩)
          ((show T.extend (Pi.single w 1) = _ from
            (hx₀g.trans hg0).symm.trans (hval e x₀ hx₀)) ▸ mem_openSimplexImage_vertex w)
        simpa [this] using e.2.2.2
      · subst h₁
        have hB : T.extend (Pi.single (B e) 1) = T.extend (Pi.single w 1) :=
          (hlast e).symm.trans (hx₀g.trans hg0)
        exact hne e (Finset.singleton_inj.1 (Triangulation.eq_of_mem_openSimplexImage_of_mem _
          (mem_openSimplexImage_vertex (B e)) (hB ▸ mem_openSimplexImage_vertex w)))
    subst hx00
    obtain ⟨k, hk⟩ := (hGinj _ _ _ _ hx₀g).2
    simp only [zero_div, sub_zero] at hk
    have hlen' : s (I e) * τ e 1 - s (I e) * τ e 0 < |s (I e)| := by
      rw [← mul_sub]
      exact (le_abs_self _).trans_lt
        ((abs_mul _ _).trans_lt (mul_lt_of_lt_one_right habs (hlen e)))
    obtain ⟨δ, hδe, hδ⟩ :=
      (he.and_eventually (Ioo_mem_nhdsGT (sub_pos.2 hlen'))).exists
    rw [heAB e] at hδe
    obtain ⟨x, hx, hxq⟩ := exists_eq_line (hAB e) hδe
    obtain ⟨-, m, hm⟩ := hGinj _ _ _ _ ((hval e x (Ioo_subset_Icc_self hx)).trans hxq.symm)
    have hx0 := hmono e h0 (Ioo_subset_Icc_self hx) hx.1
    have hx1 := hmono e (Ioo_subset_Icc_self hx) h1 hx.2
    beta_reduce at hx0 hx1
    have hdiff : s (I e) * τ e x - s (I e) * τ e 0 = s (I e) * ((k - m : ℤ) : ℝ) - δ := by
      rw [← mul_sub, show τ e x - τ e 0 = ((k - m : ℤ) : ℝ) - δ / s (I e) by push_cast; linarith,
        mul_sub, mul_div_cancel₀ _ (hs _)]
    have hpos : 0 < s (I e) * ((k - m : ℤ) : ℝ) := by linarith [hδ.1]
    have hone : (1 : ℝ) ≤ |((k - m : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs fun h => by rw [h] at hpos; simp at hpos
    have : |s (I e)| ≤ s (I e) * ((k - m : ℤ) : ℝ) := by
      rw [← abs_of_pos hpos, abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _) hone
    linarith [hδ.2]
  have hend : ∀ e x, x ∈ Icc (1 / 2 : ℝ) 1 → T.extend (AffineMap.lineMap
      (Pi.single (A e) 1 : Fin T.numVertices → ℝ) (Pi.single (B e) 1) x) ∈
        T.openSimplexImage e.1 ∨ T.extend (AffineMap.lineMap
      (Pi.single (A e) 1 : Fin T.numVertices → ℝ) (Pi.single (B e) 1) x) ∈
        T.openSimplexImage {B e} := fun e x hx => by
    rcases hx.2.lt_or_eq with h | rfl
    · exact Or.inl (hopen e x ⟨by linarith [hx.1], h⟩)
    · exact Or.inr (by simpa using mem_openSimplexImage_vertex (T := T) (B e))
  refine ⟨B, hvinj, fun e => by simp [heAB e], hvsurj, fun e e' hne => ?_, fun e => ?_, ?_⟩
  · show Disjoint _ _
    rw [hseg, hseg, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    simp only [Function.comp_apply] at hyx
    have hcard2 := e.2.2.2
    have hcard2' := e'.2.2.2
    rcases hend e x hx with h | h <;> rcases hend e' y hy with h' | h' <;>
      rw [hyx] at h' <;> have := Triangulation.eq_of_mem_openSimplexImage_of_mem _ h h'
    · exact hne (Subtype.ext this)
    · simp [this] at hcard2
    · simp [← this] at hcard2'
    · exact hne (hvinj (Finset.singleton_inj.1 this))
  · have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hm' := hmono e h12 h1 (by norm_num)
    beta_reduce at hm'
    have hmem : ∀ x ∈ Icc (1 / 2 : ℝ) 1, τ e x ∈ uIcc (τ e (1 / 2)) (τ e 1) := fun x hx => by
      have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
      have hm₁ := (hmono e).monotoneOn h12 hx01 hx.1
      have hm₂ := (hmono e).monotoneOn hx01 h1 hx.2
      beta_reduce at hm₁ hm₂
      rcases lt_or_gt_of_ne (hs (I e)) with hneg | hpos
      · exact mem_uIcc.2 (Or.inr ⟨by nlinarith, by nlinarith⟩)
      · exact mem_uIcc.2 (Or.inl ⟨by nlinarith, by nlinarith⟩)
    refine ⟨I e, τ e (1 / 2), τ e 1, by linarith, ?_, hlast e, ?_⟩
    · have hm := hmono e h0 h12 (by norm_num)
      beta_reduce at hm
      have hlen' := (abs_mul (s (I e)) (τ e 1 - τ e 0)).le
      rw [abs_of_pos (by linarith : 0 < s (I e) * (τ e 1 - τ e 0))] at hlen'
      refine lt_of_mul_lt_mul_left (a := |s (I e)|) ?_ (abs_nonneg _)
      rw [← abs_mul, abs_of_pos (by linarith), mul_one]
      nlinarith [mul_lt_mul_of_pos_left (hlen e) (abs_pos.2 (hs (I e)))]
    · rw [hseg e]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨τ e x, hmem x hx, hval e x ⟨by linarith [hx.1], hx.2⟩⟩
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨x, hx, rfl⟩ := intermediate_value_uIcc (hτc e).continuousOn ht
        rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
        exact ⟨x, hx, (hval e x ⟨by linarith [hx.1], hx.2⟩).symm⟩
  intro q hq hout
  obtain ⟨u, huf, huC, hqu⟩ :=
    exists_mem_openSimplexImage ((T.offWeight_compl_eq_zero_iff C q).1 hq)
  rcases hcard u huf huC with h₁ | h₂
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 h₁
    obtain ⟨e, rfl⟩ := hvsurj w (huC (by simp))
    exact absurd ⟨_, right_mem_segment ℝ _ _, (eq_extend_single hqu).symm⟩ (hout e)
  obtain ⟨e, rfl⟩ : ∃ e : {e // e ∈ T.complex.faces ∧ e ⊆ C ∧ e.card = 2}, e.1 = u :=
    ⟨⟨u, huf, huC, h₂⟩, rfl⟩
  rw [heAB e] at hqu
  obtain ⟨r, hr01, rfl⟩ := exists_eq_line (hAB e) hqu
  have hr2 : r < 1 / 2 := by
    by_contra! h
    exact hout e ((hseg e).symm ▸ ⟨r, ⟨h, hr01.2.le⟩, rfl⟩)
  obtain ⟨d, σ, hsd, hσ, hd⟩ := hder e r hr01
  have hab := hAB e
  set c := r * (1 - r) * (1 - 2 * r)
  have hc : 0 < c := mul_pos (mul_pos hr01.1 (sub_pos.2 hr01.2)) (by linarith)
  have hd0 : d ≠ 0 := fun h => by simp [h] at hsd
  refine ⟨I e, τ e r, σ, s (I e) / (d * c), ?_, hval e r (Ioo_subset_Icc_self hr01), hσ, ?_⟩
  · rw [show s (I e) / (d * c) = (s (I e) * d) / (d ^ 2 * c) by field_simp]
    positivity
  set y : Fin T.numVertices → ℝ :=
    AffineMap.lineMap (Pi.single (A e) 1 : Fin T.numVertices → ℝ) (Pi.single (B e) 1) r with hy
  have hyA : y (A e) = 1 - r := by simp [y, AffineMap.lineMap_apply_module, hab]
  have hyB : y (B e) = r := by simp [y, AffineMap.lineMap_apply_module, hab.symm]
  have hy0 : ∀ v, v ≠ A e → v ≠ B e → y v = 0 := fun v ha hb => by
    simp [y, AffineMap.lineMap_apply_module, ha, hb]
  have hyt : y ∈ closedSimplex e.1 :=
    heAB e ▸ lineMap_single_mem_closedSimplex (Ioo_subset_Icc_self hr01)
  have hfield : simplexField y = c • (Pi.single (B e) 1 - Pi.single (A e) 1 :
      Fin T.numVertices → ℝ) := funext fun v => by
    have hsq : ∑ j, y j ^ 2 = (1 - r) ^ 2 + r ^ 2 := by
      rw [Finset.sum_eq_add (A e) (B e) hab (fun z _ hz => by simp [hy0 z hz.1 hz.2])
        (by simp) (by simp), hyA, hyB]
    rw [simplexField, hsq]
    rcases eq_or_ne v (A e) with rfl | hva
    · simp [hab, hyA, c]
      ring
    rcases eq_or_ne v (B e) with rfl | hvb
    · simp [hab.symm, hyB, c]
      ring
    · simp [hva, hvb, hy0 v hva hvb]
  have hst : (T.stiefelField (T.extend y) : (EuclideanSpace ℝ (Fin 3))) = mfderivWithin
      𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 3)
      T.extend (closedSimplex e.1) y (simplexField y) := by
    have h := SmoothTriangulation.pushField_homeo T.isParallel_simplexField huf
      ⟨y, mem_iUnion₂.2 ⟨_, huf, hyt⟩⟩ hyt
    rw [← T.extend_apply] at h
    exact h
  rw [hst, hfield]
  let dT : ℝ × ℂ →L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S (I e)).tube (τ e r, (S (I e)).curve (τ e r))
  let L : (Fin T.numVertices → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
    mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 3) T.extend (closedSimplex e.1) y
  show s (I e) • dT (1, σ) = (s (I e) / (d * c)) •
    L (c • (Pi.single (B e) 1 - Pi.single (A e) 1 : Fin T.numVertices → ℝ))
  rw [map_smul, show L (Pi.single (B e) 1 - Pi.single (A e) 1 : Fin T.numVertices → ℝ) =
      dT (d, d • σ) from hd, smul_smul,
    show s (I e) / (d * c) * c = s (I e) / d by field_simp,
    show ((d, d • σ) : ℝ × ℂ) = d • ((1, σ) : ℝ × ℂ) by simp, map_smul, smul_smul,
    div_mul_cancel₀ _ hd0]

end ShiftedTube

end Canon

end
