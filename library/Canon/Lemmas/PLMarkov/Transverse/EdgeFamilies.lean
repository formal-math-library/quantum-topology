/-
The transverse Markov theorem for polygonal links: open conditions on the edges of a family.
-/
import Canon.Lemmas.PLMarkov.Transverse.Families

/-!
# The edges of a continuous family of polygonal links

The edges of a continuous family of polygonal links keep their incidences, so every open
condition on edges, or on the edges not consecutive with a given one, is open in the family.

* `PolyLink.ContFamily.eventually_forall_edges`, `PolyLink.ContFamily.eventually_forall_ne`: open
  conditions on the edges, and on the edges other than a given one.
* `PolyLink.Farther`, `PolyLink.isOpen_setOf_farther`: the metric clause of short edges.
* `PolyLink.ContFamily.eventually_offAxis`, `PolyLink.ContFamily.eventually_shortEdges`.
* `PolyLink.eventually_not_shades_of_disjoint`: shades between disjoint moving segments.
-/

open Set Filter Topology Knot

noncomputable section

namespace PolyLink

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

/-- The increment depends continuously on the points. -/
theorem continuous_contactIncrement {f g : X → R3} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun p => contactIncrement (f p) (g p) := by
  have hc : ∀ {h : X → R3}, Continuous h → Continuous fun p => h p 2 := fun hh =>
    (PiLp.continuous_apply 2 _ 2).comp hh
  exact ((hc hg).sub (hc hf)).add (continuous_cross2 hf hg)

/-- The family of the links of a fixed shape is continuous. -/
theorem contFamily_ofVertices (k : Fin n → ℕ) : ContFamily (ofVertices k) := by
  intro i
  refine ⟨fun v w => by simp [ofVertices], fun j => ?_⟩
  by_cases hj : j < k i
  · have h : (fun v => (ofVertices k v i).getD j 0) = fun v => v ⟨i, ⟨j, hj⟩⟩ := by
      funext v
      simp [ofVertices, List.getD_eq_getElem?_getD, hj]
    rw [h]
    exact continuous_apply _
  · have h : (fun v => (ofVertices k v i).getD j 0) = fun _ => (0 : R3) := by
      funext v
      simp [ofVertices, List.getD_eq_getElem?_getD, hj]
    rw [h]
    exact continuous_const

/-- A continuous family of links has the form `ofVertices k (v p)` with continuous vertices. -/
theorem ContFamily.exists_ofVertices {Q : X → PolyLink n} (hQ : ContFamily Q) (p₀ : X) :
    ∃ v : X → (Σ i, Fin (Q p₀ i).length) → R3, Continuous v ∧
      ∀ p, ofVertices (fun i => (Q p₀ i).length) (v p) = Q p := by
  refine ⟨fun p a => (Q p a.1).getD a.2 0, continuous_pi fun a => (hQ a.1).2 a.2, fun p => ?_⟩
  funext i
  apply List.ext_getElem
  · simp [ofVertices, (hQ i).1 p p₀]
  · intro j h1 h2
    simp [ofVertices, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- **The edges of a family near an embedded member.**  They are given by finitely many
continuous functions, distinct at that member, and consecutive edges stay consecutive. -/
theorem ContFamily.exists_edgeIndex {Q : X → PolyLink n} (hQ : ContFamily Q) {p₀ : X}
    (hemb : (Q p₀).Embedded) :
    ∃ (ι : Type) (_ : Finite ι) (e : ι → X → R3 × R3), (∀ a, Continuous (e a)) ∧
      (∀ p, (Q p).edges = range fun a => e a p) ∧ (Function.Injective fun a => e a p₀) ∧
      ∀ a b, (e a p₀).2 = (e b p₀).1 → ∀ p, (e a p).2 = (e b p).1 := by
  obtain ⟨ι, _, next, v, -, hv, he, hinj⟩ := hQ.exists_vertices p₀
  refine ⟨ι, inferInstance, fun a p => (v a p, v (next a) p),
    fun a => (hv a).prodMk (hv _), he, fun a b h => hinj p₀ hemb (congrArg Prod.fst h),
    fun a b h p => ?_⟩
  have hab : next a = b := hinj p₀ hemb h
  simp only [hab]

/-- A continuously moving edge of a family keeps its index. -/
theorem eventually_eq_index {ι : Type} [Finite ι] {e : ι → X → R3 × R3}
    (he : ∀ a, Continuous (e a)) {p₀ : X} (hinj : Function.Injective fun a => e a p₀)
    {U : X → R3 × R3} (hU : Continuous U) (hmem : ∀ᶠ p in 𝓝 p₀, U p ∈ range fun a => e a p)
    {a₀ : ι} (h₀ : e a₀ p₀ = U p₀) : ∀ᶠ p in 𝓝 p₀, e a₀ p = U p := by
  have key : ∀ a, ∀ᶠ p in 𝓝 p₀, e a p = U p → a = a₀ := by
    intro a
    by_cases ha : a = a₀
    · exact Eventually.of_forall fun _ _ => ha
    · have hne : e a p₀ ≠ U p₀ := fun h => ha (hinj (h.trans h₀.symm))
      exact Eventually.mono ((isOpen_ne_fun (he a) hU).mem_nhds hne) fun p hp h => absurd h hp
  filter_upwards [eventually_all.2 key, hmem] with p hp hm
  obtain ⟨a, ha⟩ := hm
  exact hp a ha ▸ ha

/-- Two continuously moving edges of a family that agree at an embedded member agree nearby. -/
theorem ContFamily.eventually_eq_of_mem_edges {Q : X → PolyLink n} (hQ : ContFamily Q) {p₀ : X}
    (hemb : (Q p₀).Embedded) {U V : X → R3 × R3} (hU : Continuous U) (hV : Continuous V)
    (hmemU : ∀ᶠ p in 𝓝 p₀, U p ∈ (Q p).edges) (hmemV : ∀ᶠ p in 𝓝 p₀, V p ∈ (Q p).edges)
    (h : U p₀ = V p₀) : ∀ᶠ p in 𝓝 p₀, U p = V p := by
  obtain ⟨ι, _, e, he, hedges, hinj, -⟩ := hQ.exists_edgeIndex hemb
  obtain ⟨a₀, ha₀⟩ : U p₀ ∈ range fun a => e a p₀ := hedges p₀ ▸ hmemU.self_of_nhds
  filter_upwards [eventually_eq_index he hinj hU (hmemU.mono fun p hp => hedges p ▸ hp) ha₀,
    eventually_eq_index he hinj hV (hmemV.mono fun p hp => hedges p ▸ hp) (ha₀.trans h)]
    with p h1 h2
  exact h1.symm.trans h2

/-- **Open conditions on the edges of a family.** -/
theorem ContFamily.eventually_forall_edges {Q : X → PolyLink n} (hQ : ContFamily Q) {p₀ : X}
    (hemb : (Q p₀).Embedded) {O : Set (X × (R3 × R3))} (hO : IsOpen O)
    (h : ∀ e ∈ (Q p₀).edges, (p₀, e) ∈ O) :
    ∀ᶠ p in 𝓝 p₀, ∀ e ∈ (Q p).edges, (p, e) ∈ O := by
  obtain ⟨ι, _, e, he, hedges, -, -⟩ := hQ.exists_edgeIndex hemb
  have key : ∀ a, ∀ᶠ p in 𝓝 p₀, (p, e a p) ∈ O := fun a =>
    (continuous_id.prodMk (he a)).continuousAt
      (hO.mem_nhds (h _ (by rw [hedges]; exact ⟨a, rfl⟩)))
  filter_upwards [eventually_all.2 key] with p hp U hU
  rw [hedges] at hU
  obtain ⟨a, rfl⟩ := hU
  exact hp a

/-- **Open conditions on the edges other than a given one.**  The incidences with the given edge
persist. -/
theorem ContFamily.eventually_forall_ne {Q : X → PolyLink n} (hQ : ContFamily Q) {p₀ : X}
    (hemb : (Q p₀).Embedded) {U : X → R3 × R3} (hU : Continuous U)
    (hmem : ∀ p, U p ∈ (Q p).edges) {O : Set (X × (R3 × R3))} (hO : IsOpen O)
    (h : ∀ e ∈ (Q p₀).edges, e ≠ U p₀ →
      e.2 = (U p₀).1 ∨ (U p₀).2 = e.1 ∨ (p₀, e) ∈ O) :
    ∀ᶠ p in 𝓝 p₀, ∀ e ∈ (Q p).edges, e ≠ U p →
      e.2 = (U p).1 ∨ (U p).2 = e.1 ∨ (p, e) ∈ O := by
  obtain ⟨ι, _, e, he, hedges, hinj, hcons⟩ := hQ.exists_edgeIndex hemb
  obtain ⟨a₀, ha₀⟩ : U p₀ ∈ range fun a => e a p₀ := by rw [← hedges]; exact hmem p₀
  have hev := eventually_eq_index he hinj hU
    (Eventually.of_forall fun p => by rw [← hedges]; exact hmem p) ha₀
  have key : ∀ a, ∀ᶠ p in 𝓝 p₀, e a p ≠ e a₀ p →
      (e a p).2 = (e a₀ p).1 ∨ (e a₀ p).2 = (e a p).1 ∨ (p, e a p) ∈ O := by
    intro a
    by_cases ha : a = a₀
    · exact Eventually.of_forall fun p hp => absurd (ha ▸ rfl) hp
    · rcases h _ (by rw [hedges]; exact ⟨a, rfl⟩)
        (fun h' => ha (hinj (h'.trans ha₀.symm))) with h1 | h1 | h1
      · exact Eventually.of_forall fun p _ =>
          Or.inl (hcons a a₀ (h1.trans (congrArg Prod.fst ha₀).symm) p)
      · exact Eventually.of_forall fun p _ =>
          Or.inr (Or.inl (hcons a₀ a ((congrArg Prod.snd ha₀).trans h1) p))
      · exact Eventually.mono ((continuous_id.prodMk (he a)).continuousAt (hO.mem_nhds h1))
          fun p hp _ => Or.inr (Or.inr hp)
  filter_upwards [eventually_all.2 key, hev] with p hp hp' V hV hne
  rw [hedges] at hV
  obtain ⟨a, rfl⟩ := hV
  rw [← hp'] at hne ⊢
  exact hp a hne

/-- The vertices of the links near a link without vertices on the axis are off the axis. -/
theorem ContFamily.eventually_offAxis {Q : X → PolyLink n} (hQ : ContFamily Q) {p₀ : X}
    (hemb : (Q p₀).Embedded) (ho : (Q p₀).OffAxis) : ∀ᶠ p in 𝓝 p₀, (Q p).OffAxis := by
  have hO : IsOpen {w : X × (R3 × R3) | w.2.1 0 ≠ 0 ∨ w.2.1 1 ≠ 0} :=
    (isOpen_ne_fun ((PiLp.continuous_apply 2 _ 0).comp continuous_snd.fst) continuous_const).union
      (isOpen_ne_fun ((PiLp.continuous_apply 2 _ 1).comp continuous_snd.fst) continuous_const)
  have h : ∀ e ∈ (Q p₀).edges, (p₀, e) ∈ {w : X × (R3 × R3) | w.2.1 0 ≠ 0 ∨ w.2.1 1 ≠ 0} := by
    rintro e ⟨i, hi⟩
    exact ho i _ (fst_mem_of_mem_edgeList hi)
  filter_upwards [hQ.eventually_forall_edges hemb hO h] with p hp i v hv
  obtain ⟨w, hw⟩ := exists_mem_edges_of_mem hv
  exact hp _ hw

/-! ### Short edges -/

/-- The segments are farther apart than the sum of their lengths. -/
def Farther (U V : R3 × R3) : Prop :=
  ∀ x ∈ segment ℝ U.1 U.2, ∀ y ∈ segment ℝ V.1 V.2, dist U.1 U.2 + dist V.1 V.2 < dist x y

/-- The relation `Farther` is symmetric. -/
theorem Farther.symm {U V : R3 × R3} (h : Farther U V) : Farther V U := fun x hx y hy => by
  rw [add_comm, dist_comm x y]
  exact h y hy x hx

/-- The pairs of segments farther apart than the sum of their lengths form an open set. -/
theorem isOpen_setOf_farther : IsOpen {z : (R3 × R3) × (R3 × R3) | Farther z.1 z.2} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have h : ∀ᶠ w in 𝓝 z, ∀ st ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      dist w.1.1 w.1.2 + dist w.2.1 w.2.2 <
        dist (AffineMap.lineMap w.1.1 w.1.2 st.1) (AffineMap.lineMap w.2.1 w.2.2 st.2) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun st hst => ?_
    refine IsOpen.mem_nhds (isOpen_lt ?_ ?_) ?_
    · fun_prop
    · simp only [AffineMap.lineMap_apply_module]
      fun_prop
    · exact hz _ (segment_eq_image_lineMap ℝ z.1.1 z.1.2 ▸ ⟨st.1, hst.1, rfl⟩)
        _ (segment_eq_image_lineMap ℝ z.2.1 z.2.2 ▸ ⟨st.2, hst.2, rfl⟩)
  filter_upwards [h] with w hw x hx y hy
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  exact hw (s, t) ⟨hs, ht⟩

/-- A part of a segment is farther from whatever the segment is farther from. -/
theorem Farther.mono {U V U' : R3 × R3} (h : Farther U V) (h₁ : U'.1 ∈ segment ℝ U.1 U.2)
    (h₂ : U'.2 ∈ segment ℝ U.1 U.2) : Farther U' V := by
  intro x hx y hy
  have hsub := (convex_segment U.1 U.2).segment_subset h₁ h₂
  have hd : dist U'.1 U'.2 ≤ dist U.1 U.2 := by
    rw [segment_eq_image_lineMap] at h₁ h₂
    obtain ⟨s, hs, hs'⟩ := h₁
    obtain ⟨t, ht, ht'⟩ := h₂
    rw [← hs', ← ht', dist_lineMap_lineMap]
    refine mul_le_of_le_one_left dist_nonneg ?_
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  linarith [h x (hsub hx) y hy]

/-- The links near a link with short edges have short edges. -/
theorem ContFamily.eventually_shortEdges {Q : X → PolyLink n} (hQ : ContFamily Q) {p₀ : X}
    (hemb : (Q p₀).Embedded) (hS : (Q p₀).ShortEdges) : ∀ᶠ p in 𝓝 p₀, (Q p).ShortEdges := by
  obtain ⟨ι, _, e, he, hedges, hinj, hcons⟩ := hQ.exists_edgeIndex hemb
  have hmem : ∀ (p : X) (a : ι), e a p ∈ (Q p).edges := fun p a => by rw [hedges]; exact ⟨a, rfl⟩
  have hz : ∀ k : Fin 3, Continuous fun q : R3 => q k := fun k => PiLp.continuous_apply 2 _ k
  have key : ∀ ab : ι × ι, ∀ᶠ p in 𝓝 p₀, e ab.1 p ≠ e ab.2 p →
      cross2 (e ab.1 p).1 (e ab.1 p).2 ≤ 0 → cross2 (e ab.2 p).1 (e ab.2 p).2 ≤ 0 →
      (e ab.1 p).2 = (e ab.2 p).1 ∨ (e ab.2 p).2 = (e ab.1 p).1 ∨
        (e ab.1 p).2 2 < (e ab.2 p).1 2 ∨ (e ab.2 p).2 2 < (e ab.1 p).1 2 ∨
          Farther (e ab.1 p) (e ab.2 p) := by
    rintro ⟨a, b⟩
    by_cases hab : a = b
    · exact Eventually.of_forall fun p hp => absurd (hab ▸ rfl) hp
    have hne : e a p₀ ≠ e b p₀ := fun h => hab (hinj h)
    have hc : ∀ c, Continuous fun p => cross2 (e c p).1 (e c p).2 := fun c =>
      continuous_cross2 (he c).fst (he c).snd
    rcases lt_or_ge 0 (cross2 (e a p₀).1 (e a p₀).2) with h | ha
    · exact Eventually.mono ((hc a).continuousAt (Ioi_mem_nhds h)) fun p hp _ h' _ =>
        absurd h' (not_le.2 hp)
    rcases lt_or_ge 0 (cross2 (e b p₀).1 (e b p₀).2) with h | hb
    · exact Eventually.mono ((hc b).continuousAt (Ioi_mem_nhds h)) fun p hp _ _ h' =>
        absurd h' (not_le.2 hp)
    rcases hS _ (hmem p₀ a) _ (hmem p₀ b) hne ha hb with h | h | h | h | h
    · exact Eventually.of_forall fun p _ _ _ => Or.inl (hcons a b h p)
    · exact Eventually.of_forall fun p _ _ _ => Or.inr (Or.inl (hcons b a h p))
    · exact Eventually.mono
        ((isOpen_lt ((hz 2).comp (he a).snd) ((hz 2).comp (he b).fst)).mem_nhds h)
        fun p hp _ _ _ => Or.inr (Or.inr (Or.inl hp))
    · exact Eventually.mono
        ((isOpen_lt ((hz 2).comp (he b).snd) ((hz 2).comp (he a).fst)).mem_nhds h)
        fun p hp _ _ _ => Or.inr (Or.inr (Or.inr (Or.inl hp)))
    · exact Eventually.mono (((he a).prodMk (he b)).continuousAt (isOpen_setOf_farther.mem_nhds h))
        fun p hp _ _ _ => Or.inr (Or.inr (Or.inr (Or.inr hp)))
  filter_upwards [eventually_all.2 key] with p hp U hU V hV
  rw [hedges] at hU hV
  obtain ⟨a, rfl⟩ := hU
  obtain ⟨b, rfl⟩ := hV
  exact hp (a, b)

/-! ### Shades -/

/-- Two continuously moving segments that are disjoint and do not shade each other stay so as to
shades. -/
theorem eventually_not_shades_of_disjoint {U V : X → R3 × R3} (hU : Continuous U) (hV : Continuous V)
    {p₀ : X} (hdisj : ∀ x ∈ segment ℝ (U p₀).1 (U p₀).2, x ∉ segment ℝ (V p₀).1 (V p₀).2)
    (h : ¬ Shades (V p₀) (U p₀)) : ∀ᶠ p in 𝓝 p₀, ¬ Shades (V p) (U p) := by
  have key : ∀ᶠ p in 𝓝 p₀, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
      ¬ Coincides (AffineMap.lineMap (U p).1 (U p).2 w.1)
        (AffineMap.lineMap (V p).1 (V p).2 w.2.1) w.2.2 := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
      fun w hw => ?_
    have hc : Continuous fun z : X × (ℝ × ℝ × ℝ) =>
        coincidenceDefect (AffineMap.lineMap (U z.1).1 (U z.1).2 z.2.1)
          (AffineMap.lineMap (V z.1).1 (V z.1).2 z.2.2.1) z.2.2.2 := by
      simp only [coincidenceDefect, AffineMap.lineMap_apply_module, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      fun_prop
    have h0 : coincidenceDefect (AffineMap.lineMap (U p₀).1 (U p₀).2 w.1)
        (AffineMap.lineMap (V p₀).1 (V p₀).2 w.2.1) w.2.2 ≠ 0 := by
      rw [Ne, coincidenceDefect_eq_zero]
      intro hco
      have hy : AffineMap.lineMap (V p₀).1 (V p₀).2 w.2.1 ∈ segment ℝ (V p₀).1 (V p₀).2 :=
        segment_eq_image_lineMap ℝ (V p₀).1 (V p₀).2 ▸ ⟨_, hw.2.1, rfl⟩
      rcases hw.2.2.2.eq_or_lt with hs | hs
      · refine hdisj (AffineMap.lineMap (U p₀).1 (U p₀).2 w.1)
          (segment_eq_image_lineMap ℝ (U p₀).1 (U p₀).2 ▸ ⟨_, hw.1, rfl⟩) ?_
        have heq : AffineMap.lineMap (U p₀).1 (U p₀).2 w.1 =
            (AffineMap.lineMap (V p₀).1 (V p₀).2 w.2.1 : R3) := by
          obtain ⟨e2, e0, e1⟩ := hco
          rw [hs, one_mul] at e0 e1
          ext k
          fin_cases k
          · exact e0.symm
          · exact e1.symm
          · exact e2.symm
        rw [heq]
        exact hy
      · exact h ⟨w.1, hw.1, w.2.2, ⟨hw.2.2.1, hs⟩, _, hy, hco⟩
    exact Eventually.mono ((isOpen_ne_fun hc continuous_const).mem_nhds (x := (p₀, w)) h0)
      fun z hz hco => hz (coincidenceDefect_eq_zero.2 hco)
  filter_upwards [key] with p hp
  rintro ⟨t, ht, σ, hσ, x, hx, hco⟩
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  exact hp (t, s, σ) ⟨ht, hs, hσ.1, hσ.2.le⟩ hco

/-- Two different edges of an embedded link are disjoint unless consecutive. -/
theorem Embedded.disjoint_or_consecutive {Q : PolyLink n} (hQ : Q.Embedded) {U V : R3 × R3}
    (hU : U ∈ Q.edges) (hV : V ∈ Q.edges) (hne : U ≠ V) :
    V.2 = U.1 ∨ U.2 = V.1 ∨ ∀ x ∈ segment ℝ U.1 U.2, x ∉ segment ℝ V.1 V.2 := by
  by_cases h : ∀ x ∈ segment ℝ U.1 U.2, x ∉ segment ℝ V.1 V.2
  · exact Or.inr (Or.inr h)
  push Not at h
  obtain ⟨x, hx, hx'⟩ := h
  obtain ⟨h1, h2⟩ := hQ.inter U hU V hV hne x hx hx'
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exfalso
    obtain ⟨i, hi⟩ := hU
    obtain ⟨j, hj⟩ := hV
    have hUV : U.1 = V.1 := h1.symm.trans h2
    have hij : i = j := by
      by_contra hij
      exact hQ.disjoint i j hij _ (fst_mem_of_mem_edgeList hi)
        (hUV ▸ fst_mem_of_mem_edgeList hj)
    subst hij
    refine hne (Prod.ext hUV ?_)
    have e1 := ((mem_edgeList_iff_formPerm (hQ.nodup i)).1 hi).2
    have e2 := ((mem_edgeList_iff_formPerm (hQ.nodup i)).1 hj).2
    rw [← e1, ← e2, hUV]
  · exact Or.inl (h2.symm.trans h1)
  · exact Or.inr (Or.inl (h1.symm.trans h2))
  · exfalso
    obtain ⟨i, hi⟩ := hU
    obtain ⟨j, hj⟩ := hV
    have hUV : U.2 = V.2 := h1.symm.trans h2
    have hij : i = j := by
      by_contra hij
      exact hQ.disjoint i j hij _ (snd_mem_of_mem_edgeList hi)
        (hUV ▸ snd_mem_of_mem_edgeList hj)
    subst hij
    refine hne (Prod.ext ?_ hUV)
    have e1 := ((mem_edgeList_iff_formPerm (hQ.nodup i)).1 hi).2
    have e2 := ((mem_edgeList_iff_formPerm (hQ.nodup i)).1 hj).2
    exact (Q i).formPerm.injective (e1.trans (hUV.trans e2.symm))

end PolyLink
