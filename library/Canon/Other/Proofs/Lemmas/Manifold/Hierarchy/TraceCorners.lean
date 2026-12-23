import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageTraces
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.TraceCircle
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.TraceOrder
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Logic.Relation

/-!
# The corners that normal traces cut off

With disc pieces and normal traces the trace of a stage on a triangle consists of arcs that join
two sides, nested at each corner, and the rim of a piece in a tetrahedron is a chain of such arcs.

## Main results

* `Canon.Chartwise.IsStageChain.exists_mem_edge`
* `Canon.Chartwise.IsStageChain.existsUnique_partner`
* `Canon.Chartwise.IsStageChain.partner_between`
* `Canon.Chartwise.IsStageChain.reflTransGen_arePartners`
-/

open Set Metric Topology Geometry
open scoped Manifold ContDiff unitInterval

namespace Canon.Chartwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N}
  {K : SimplicialComplex ℝ E} {φ : E → N} {h : ℕ → N → ℝ} {g : ℕ → N → Circle}
  {n i j k : ℕ} {s T : Finset E}

omit [FiniteDimensional ℝ E] in
/-- The points of the sides of a triangle are those of the segments of two of its vertices. -/
private lemma exists_side_iff (h3 : s.card = 3) (z : E) :
    (∃ p ∈ s, z ∈ convexHull ℝ (↑(s.erase p) : Set E)) ↔
      ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ z ∈ segment ℝ p q := by
  constructor
  · rintro ⟨v, hv, hz⟩
    obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.1
      (show (s.erase v).card = 2 by rw [Finset.card_erase_of_mem hv, h3])
    rw [he, Finset.coe_pair, convexHull_pair] at hz
    exact ⟨p, Finset.mem_of_mem_erase (he.symm ▸ Finset.mem_insert_self p {q} : p ∈ s.erase v),
      q, Finset.mem_of_mem_erase
        (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q) : q ∈ s.erase v),
      hpq, hz⟩
  · rintro ⟨p, hp, q, hq, hpq, hz⟩
    obtain ⟨r, hr, hr'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({p, q} : Finset E).card < s.card by
        rw [h3, Finset.card_pair hpq]; norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr'
    refine ⟨r, hr, segment_subset_convexHull (Finset.mem_coe.2 (Finset.mem_erase.2
      ⟨Ne.symm hr'.1, hp⟩)) (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨Ne.symm hr'.2, hq⟩)) hz⟩

omit [FiniteDimensional ℝ E] in
/-- The three segments of a triangle. -/
private lemma segment_cases {p q r u v z : E}
    (hu : u ∈ ({p, q, r} : Finset E))
    (hv : v ∈ ({p, q, r} : Finset E)) (huv : u ≠ v)
    (hz : z ∈ segment ℝ u v) :
    z ∈ segment ℝ p q ∨ z ∈ segment ℝ q r ∨ z ∈ segment ℝ p r := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  have hz' : z ∈ segment ℝ v u := segment_symm ℝ u v ▸ hz
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> subst hu hv <;>
    first
      | exact absurd rfl huv
      | exact Or.inl hz
      | exact Or.inl hz'
      | exact Or.inr (Or.inl hz)
      | exact Or.inr (Or.inl hz')
      | exact Or.inr (Or.inr hz)
      | exact Or.inr (Or.inr hz')

omit [FiniteDimensional ℝ E] in
/-- An edge with a zero in a face belongs to the face. -/
private lemma edge_subset {f : E → ℝ} (hf : IsTransverseTo K f)
    {t : Finset E} (ht : t ∈ K.faces) (h2 : t.card = 2) (hs : s ∈ K.faces)
    {z : E} (h0 : f z = 0)
    (hzt : z ∈ convexHull ℝ (t : Set E))
    (hzs : z ∈ convexHull ℝ (s : Set E)) : t ⊆ s := by
  have hz := K.inter_subset_convexHull ht hs ⟨hzt, hzs⟩
  rw [← Finset.coe_inter] at hz
  by_contra hts
  obtain ⟨v, hv⟩ : (t ∩ s).Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact ⟨z, hz⟩
  have hlt : (t ∩ s).card < t.card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun e =>
      hts (e ▸ Finset.inter_subset_right)⟩)
  obtain ⟨v', hv'⟩ := Finset.card_eq_one.1 (show (t ∩ s).card = 1 by
    have := Finset.card_pos.2 ⟨v, hv⟩; omega)
  rw [hv', Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hz
  subst hz
  refine hf.apply_vertex_ne_zero (K.down_closed ht (Finset.singleton_subset_iff.2 ?_)
    (Finset.singleton_nonempty _)) h0
  exact (Finset.mem_inter.1 (hv'.symm ▸ Finset.mem_singleton_self z : z ∈ t ∩ s)).1

/-- An arc of a trace, run from one of its side points to the other. -/
private lemma exists_run {f : E → ℝ} (hf : IsTransverseTo K f)
    (hd : IsSmoothNear K f) (hs : s ∈ K.faces) (h3 : s.card = 3) {a : E}
    (ha : a ∈ {z | f z = 0} ∩ convexHull ℝ (s : Set E))
    (haside : ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ a ∈ segment ℝ p q) :
    ∃ γ : C(I, E), Function.Injective γ ∧ γ 0 = a ∧
      range γ = connectedComponentIn
        ({z | f z = 0} ∩ convexHull ℝ (s : Set E)) a ∧
      ∀ t, (∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ γ t ∈ segment ℝ p q) ↔ t = 0 ∨ t = 1 := by
  have haC := mem_connectedComponentIn ha
  obtain ⟨p, hp, hap⟩ := (exists_side_iff h3 a).2 haside
  rcases hf.component hd hs h3 ha with ⟨e, he⟩ | ⟨-, hoff⟩
  swap
  · exact absurd hap (hoff a haC p hp)
  have hev : ∀ τ : I, (∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ (e τ).1 ∈ segment ℝ p q) ↔ τ = 0 ∨ τ = 1 :=
    fun τ => by
      rw [← exists_side_iff h3, he]
      exact or_congr ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
        ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
  have hrange : ∀ ρ : I ≃ₜ I, range (fun t => (e (ρ t)).1) = connectedComponentIn
      ({z | f z = 0} ∩ convexHull ℝ (s : Set E)) a := by
    intro ρ
    refine Subset.antisymm (range_subset_iff.2 fun t => (e _).2) fun z hz => ?_
    exact ⟨ρ.symm (e.symm ⟨z, hz⟩), by simp⟩
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ : I ≃ₜ I, (e (ρ 0)).1 = a ∧ ∀ t, (ρ t = 0 ∨ ρ t = 1) ↔
      t = 0 ∨ t = 1 := by
    rcases (hev (e.symm ⟨a, haC⟩)).1 (by rw [e.apply_symm_apply]; exact haside) with h0 | h1
    · exact ⟨Homeomorph.refl _, by simp [← h0], fun t => Iff.rfl⟩
    · refine ⟨unitInterval.symmHomeomorph, ?_, fun t => ?_⟩
      · show (e (unitInterval.symm 0)).1 = a
        rw [unitInterval.symm_zero, ← h1, e.apply_symm_apply]
      · show unitInterval.symm t = 0 ∨ unitInterval.symm t = 1 ↔ _
        rw [← unitInterval.symm_one, unitInterval.symm_inj, unitInterval.symm_one,
          ← unitInterval.symm_zero, unitInterval.symm_inj, unitInterval.symm_zero, or_comm]
  refine ⟨⟨fun t => (e (ρ t)).1, continuous_subtype_val.comp (e.continuous.comp ρ.continuous)⟩,
    fun t t' htt' => ρ.injective (e.injective (Subtype.ext htt')), hρ0, hrange ρ, fun t => ?_⟩
  rw [← hρ t]
  exact hev _

/-- Partners are the two ends of an arc. -/
private lemma exists_run_to {H : ℕ → E → ℝ} {hj : ℕ} {a b : E}
    (hf : IsTransverseTo K (H hj)) (hd : IsSmoothNear K (H hj)) (hs : s ∈ K.faces) (h3 : s.card = 3)
    (hab : ArePartners H hj s a b) :
    ∃ γ : C(I, E), Function.Injective γ ∧ γ 0 = a ∧ γ 1 = b ∧
      range γ = connectedComponentIn
        ({z | H hj z = 0} ∩ convexHull ℝ (s : Set E)) a ∧
      ∀ t, (∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ γ t ∈ segment ℝ p q) ↔ t = 0 ∨ t = 1 := by
  obtain ⟨hne, hb, haside, hbside⟩ := hab
  obtain ⟨γ, hi, h0, hr, hend⟩ :=
    exists_run hf hd hs h3 (connectedComponentIn_nonempty_iff.1 ⟨b, hb⟩) haside
  obtain ⟨t, rfl⟩ := hr.ge hb
  refine ⟨γ, hi, h0, ?_, hr, hend⟩
  rcases (hend t).1 hbside with rfl | rfl
  · exact absurd h0.symm hne
  · rfl

namespace IsStageChain

/-- Every component of a trace on a triangle reaches an edge. -/
theorem exists_mem_edge [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hc : IsStageChain O h g n) (hKO : φ '' K.space ⊆ O) (hm : IsMeshed K φ h n)
    (hD : HasDiscPieces K (fun i => h i ∘ φ) n) (hj : j ∈ Finset.Icc 1 n) (hs : s ∈ K.faces)
    (h3 : s.card = 3)
    {x : E}
    (hx : x ∈ {z | h j (φ z) = 0} ∩ convexHull ℝ (s : Set E)) :
    ∃ a ∈ connectedComponentIn
        ({z | h j (φ z) = 0} ∩ convexHull ℝ (s : Set E)) x,
      ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ a ∈ segment ℝ p q := by
  obtain ⟨y, hy, hp⟩ := hc.exists_mem_side hKO hm hD hj hs h3 hx
  simp only [← Finset.coe_erase] at hp
  exact ⟨y, hy, (exists_side_iff h3 y).1 hp⟩

/-- Every piece in a tetrahedron reaches an edge. -/
theorem exists_mem_edge_tetrahedron [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hc : IsStageChain O h g n) (hKO : φ '' K.space ⊆ O)
    (hm : IsMeshed K φ h n) (hD : HasDiscPieces K (fun i => h i ∘ φ) n) (hj : j ∈ Finset.Icc 1 n)
    (hT : T ∈ K.faces)
    (h4 : T.card = 4) {x : E}
    (hx : x ∈ {z | h j (φ z) = 0} ∩ convexHull ℝ (T : Set E)) :
    ∃ a ∈ connectedComponentIn
        ({z | h j (φ z) = 0} ∩ convexHull ℝ (T : Set E)) x,
      ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ a ∈ segment ℝ p q := by
  obtain ⟨e, he⟩ := hD j hj T hT h4 x hx
  set y := e ⟨1, by simp⟩
  obtain ⟨v, hv, hyv⟩ := (he ⟨1, by simp⟩).2 (by simp)
  rw [← Finset.coe_erase] at hyv
  have hy := connectedComponentIn_subset _ _ y.2
  have h3 : (T.erase v).card = 3 := by rw [Finset.card_erase_of_mem hv, h4]
  have hs : T.erase v ∈ K.faces := K.down_closed hT (Finset.erase_subset v T)
    (Finset.card_pos.1 (by omega))
  obtain ⟨a, ha, p, hp, q, hq, hpq, hapq⟩ := hc.exists_mem_edge hKO hm hD hj hs h3
    (x := y.1) ⟨hy.1, hyv⟩
  refine ⟨a, ?_, p, Finset.mem_of_mem_erase hp, q, Finset.mem_of_mem_erase hq, hpq, hapq⟩
  exact (connectedComponentIn_eq y.2).ge (connectedComponentIn_mono _
    (inter_subset_inter_right _ (convexHull_mono (Finset.coe_subset.2 (T.erase_subset v)))) ha)

/-- A zero on a side of a triangle has exactly one partner. -/
theorem existsUnique_partner (hc : IsStageChain O h g n) (hm : IsMeshed K φ h n)
    (hj : j ∈ Finset.Icc 1 n) (hs : s ∈ K.faces) (h3 : s.card = 3)
    {p q a : E} (hp : p ∈ s) (hq : q ∈ s) (hne : p ≠ q)
    (ha : a ∈ {z | h j (φ z) = 0} ∩ segment ℝ p q) :
    ∃! b, ArePartners (fun i => h i ∘ φ) j s a b := by
  have hf := hm.isTransverseTo j hj
  have haT : a ∈ {z | h j (φ z) = 0} ∩ convexHull ℝ (s : Set E) :=
    ⟨ha.1, segment_subset_convexHull (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) ha.2⟩
  have haside : ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ a ∈ segment ℝ p q := ⟨p, hp, q, hq, hne, ha.2⟩
  obtain ⟨γ, hi, h0, hr, hend⟩ :=
    exists_run hf (hm.isSmoothNear hc (Finset.mem_Icc.1 hj).2) hs h3 haT haside
  refine ⟨γ 1, ⟨fun e => zero_ne_one (hi (h0.trans e)), hr.subset (mem_range_self 1), haside,
    (hend 1).2 (Or.inr rfl)⟩, fun b hab => ?_⟩
  obtain ⟨t, rfl⟩ := hr.ge hab.2.1
  rcases (hend t).1 hab.2.2.2 with rfl | rfl
  · exact absurd h0.symm hab.1
  · rfl

/-- Partners are joined by an arc, the component of their trace. -/
theorem exists_arc (hc : IsStageChain O h g n) (hm : IsMeshed K φ h n) (hj : j ∈ Finset.Icc 1 n)
    (hs : s ∈ K.faces) (h3 : s.card = 3) {a b : E}
    (hab : ArePartners (fun i => h i ∘ φ) j s a b) :
    ∃ γ : C(I, E), Function.Injective γ ∧
      range γ = connectedComponentIn
        ({z | h j (φ z) = 0} ∩ convexHull ℝ (s : Set E)) a ∧
      γ 0 = a ∧ γ 1 = b := by
  obtain ⟨γ, hi, h0, h1, hr, -⟩ :=
    exists_run_to (hm.isTransverseTo j hj) (hm.isSmoothNear hc (Finset.mem_Icc.1 hj).2) hs h3 hab
  exact ⟨γ, hi, hr, h0, h1⟩

omit [FiniteDimensional ℝ E] in
/-- With normal traces the partner of a zero on a side lies on exactly one of the other sides. -/
theorem _root_.Canon.Chartwise.IsMeshed.partner_mem_side (hm : IsMeshed K φ h n)
    (hN : HasNormalTraces K (fun i => h i ∘ φ) n) (hj : j ∈ Finset.Icc 1 n) {p q r : E}
    (hs : ({p, q, r} : Finset E) ∈ K.faces) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) {a b : E} (ha : a ∈ segment ℝ p q)
    (hab : ArePartners (fun i => h i ∘ φ) j {p, q, r} a b) :
    (b ∈ segment ℝ p r ∧ b ∉ segment ℝ q r) ∨ (b ∈ segment ℝ q r ∧ b ∉ segment ℝ p r) := by
  have h3 : ({p, q, r} : Finset E).card = 3 :=
    Finset.card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩
  have hnot : b ∉ segment ℝ p q := fun hb => hab.1 (hN j hj _ hs h3 p (by simp) q (by simp) hpq a
    ⟨hab.eq_zero.1, ha⟩ b hb hab.2.1).symm
  have hone : b ∈ segment ℝ p r → b ∉ segment ℝ q r := fun h1 h2 => by
    have hf := hm.isTransverseTo j hj
    have hqf : ({q, r} : Finset E) ∈ K.faces :=
      K.down_closed hs (by simp) (Finset.insert_nonempty _ _)
    have hpf : ({p, r} : Finset E) ∈ K.faces :=
      K.down_closed hs (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)
    rw [← convexHull_pair, ← Finset.coe_pair] at h1 h2
    have := edge_subset hf hpf (Finset.card_pair hpr) hqf hab.eq_zero.2 h1 h2
      (Finset.mem_insert_self p {r})
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    exacts [hpq h, hpr h]
  obtain ⟨u, hu, v, hv, huv, hb⟩ := hab.2.2.2
  rcases segment_cases hu hv huv hb with h' | h' | h'
  · exact absurd h' hnot
  · exact Or.inr ⟨h', fun hb' => hone hb' h'⟩
  · exact Or.inl ⟨h', hone h'⟩

/-- **Nesting at a corner**: of two arcs from one side to two others, the one starting nearer a
corner across which the other turns ends on the other side of this corner, nearer it. -/
theorem partner_between (hc : IsStageChain O h g n) (hm : IsMeshed K φ h n)
    (hN : HasNormalTraces K (fun i => h i ∘ φ) n) (hi : i ∈ Finset.Icc 1 n)
    (hk : k ∈ Finset.Icc 1 n)
    {p q r : E}
    (hs : ({p, q, r} : Finset E) ∈ K.faces) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) {a a₂ b b₂ : E} (ha₂ : a₂ ∈ segment ℝ p q)
    (ha : a ∈ segment ℝ p a₂) (hne : a ≠ a₂) (hab : ArePartners (fun i => h i ∘ φ) i {p, q, r} a b)
    (hab₂ : ArePartners (fun i => h i ∘ φ) k {p, q, r} a₂ b₂) (hb₂ : b₂ ∈ segment ℝ p r) :
    b ∈ segment ℝ p r ∧ b ∈ segment ℝ p b₂ ∧ b ≠ b₂ := by
  have h3 : ({p, q, r} : Finset E).card = 3 :=
    Finset.card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩
  set s' : Finset E := {p, q, r}
  have hsub : segment ℝ p a₂ ⊆ segment ℝ p q :=
    (convex_segment p q).segment_subset (left_mem_segment ℝ p q) ha₂
  have hsub₂ : segment ℝ p b₂ ⊆ segment ℝ p r :=
    (convex_segment p r).segment_subset (left_mem_segment ℝ p r) hb₂
  -- the two arcs have no common point
  have hdisj : ∀ z,
      z ∈ connectedComponentIn
        ({y | h i (φ y) = 0} ∩ convexHull ℝ (s' : Set E)) a →
      z ∈ connectedComponentIn
        ({y | h k (φ y) = 0} ∩ convexHull ℝ (s' : Set E)) a₂ → False := by
    intro z hz hz₂
    rcases lt_trichotomy i k with hlt | rfl | hlt
    · exact disjoint_left.1 (hc.disjoint_edge hlt (Finset.mem_Icc.1 hk).2)
        (connectedComponentIn_subset _ _ hz).1 (connectedComponentIn_subset _ _ hz₂).1
    · refine hne (hN i hi s' hs h3 p (by simp [s']) q (by simp [s']) hpq a₂
        ⟨hab₂.eq_zero.1, ha₂⟩ a (hsub ha) ?_)
      exact ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz₂).symm).le
        (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, hz⟩))
    · exact disjoint_left.1 (hc.disjoint_edge hlt (Finset.mem_Icc.1 hi).2)
        (connectedComponentIn_subset _ _ hz₂).1 (connectedComponentIn_subset _ _ hz).1
  obtain ⟨γ, -, hγ0, hγ1, hγr, -⟩ :=
    exists_run_to (hm.isTransverseTo i hi) (hm.isSmoothNear hc (Finset.mem_Icc.1 hi).2) hs h3 hab
  obtain ⟨δ, hδi, hδ0, hδ1, hδr, hδend⟩ :=
    exists_run_to (hm.isTransverseTo k hk) (hm.isSmoothNear hc (Finset.mem_Icc.1 hk).2) hs h3 hab₂
  have hbb : b ≠ b₂ := by
    rintro rfl
    exact hdisj b hab.2.1 hab₂.2.1
  have hnotpq : b ∉ segment ℝ p q := fun hb => hab.1 (hN i hi s' hs h3 p (by simp [s']) q
    (by simp [s']) hpq a ⟨hab.eq_zero.1, hsub ha⟩ b hb hab.2.1).symm
  suffices hmem : b ∈ segment ℝ a₂ p ∪ segment ℝ p b₂ by
    rcases hmem with hb | hb
    · exact absurd (hsub (segment_symm ℝ a₂ p ▸ hb)) hnotpq
    · exact ⟨hsub₂ hb, hb, hbb⟩
  by_contra hout
  have hset : ({q, p, r} : Set E) = (s' : Set _) := by
    simp [s', Set.insert_comm]
  have hind : AffineIndependent ℝ
      ((↑) : ({q, p, r} : Finset E) → E) := by
    rw [show ({q, p, r} : Finset E) = s' from Finset.insert_comm q p {r}]
    exact K.indep hs
  have hmaps : ∀ (l : ℕ) (c : E) (π : C(I, E)),
      range π = connectedComponentIn
        ({y | h l (φ y) = 0} ∩ convexHull ℝ (s' : Set E)) c →
      MapsTo (IccExtend zero_le_one π) (Icc 0 1) (convexHull ℝ {q, p, r}) := fun l c π hπ t ht => by
    rw [hset, IccExtend_of_mem _ _ ht]
    exact (connectedComponentIn_subset _ _ (hπ.subset (mem_range_self _))).2
  obtain ⟨t, ht, t', ht', he⟩ := exists_meet_of_separated hpq.symm hqr hpr hind
    (u := IccExtend zero_le_one δ) (v := IccExtend zero_le_one γ)
    δ.continuous.Icc_extend'.continuousOn
    (fun x hx y hy hxy => by
      rw [IccExtend_of_mem _ _ hx, IccExtend_of_mem _ _ hy] at hxy
      exact congrArg Subtype.val (hδi hxy))
    (hmaps k a₂ δ hδr)
    (fun t ht => by
      rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self ht)]
      have hno := fun u (hu : u ∈ s') v (hv : v ∈ s') (huv : u ≠ v)
          (hm' : δ ⟨t, Ioo_subset_Icc_self ht⟩ ∈ segment ℝ u v) =>
        ((hδend _).1 ⟨u, hu, v, hv, huv, hm'⟩).elim
          (fun e => ht.1.ne' (congrArg Subtype.val e)) fun e => ht.2.ne (congrArg Subtype.val e)
      exact ⟨hno q (by simp [s']) p (by simp [s']) hpq.symm,
        hno p (by simp [s']) r (by simp [s']) hpr, hno q (by simp [s']) r (by simp [s']) hqr⟩)
    (by
      rw [IccExtend_left, show δ ⟨0, _⟩ = a₂ from hδ0]
      exact segment_symm ℝ p q ▸ ha₂)
    (by
      rw [IccExtend_right, show δ ⟨1, _⟩ = b₂ from hδ1]
      exact hb₂)
    γ.continuous.Icc_extend'.continuousOn (hmaps i a γ hγr)
    (by
      rw [IccExtend_right, show γ ⟨1, _⟩ = b from hγ1]
      obtain ⟨u, hu, v, hv, huv, hb⟩ := hab.2.2.2
      rcases segment_cases hu hv huv hb with h' | h' | h'
      · exact Or.inl (segment_symm ℝ p q ▸ h')
      · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inl h'))
    (by
      rw [IccExtend_left, IccExtend_left, IccExtend_right, show δ ⟨0, _⟩ = a₂ from hδ0,
        show δ ⟨1, _⟩ = b₂ from hδ1, show γ ⟨0, _⟩ = a from hγ0]
      exact Or.inl (segment_symm ℝ p a₂ ▸ ha))
    (by
      rw [IccExtend_left, IccExtend_right, IccExtend_right, show δ ⟨0, _⟩ = a₂ from hδ0,
        show δ ⟨1, _⟩ = b₂ from hδ1, show γ ⟨1, _⟩ = b from hγ1]
      exact hout)
  rw [IccExtend_of_mem _ _ ht, IccExtend_of_mem _ _ ht'] at he
  exact hdisj _ (he ▸ hγr.subset (mem_range_self _)) (hδr.subset (mem_range_self _))

/-- The rim of a piece is a chain of arcs: its zeros on edges are linked by partners. -/
theorem reflTransGen_arePartners (hc : IsStageChain O h g n) (hm : IsMeshed K φ h n)
    (hD : HasDiscPieces K (fun i => h i ∘ φ) n) (hj : j ∈ Finset.Icc 1 n) (hT : T ∈ K.faces)
    (h4 : T.card = 4)
    {a b : E}
    (ha : ∃ t ∈ K.faces, t.card = 2 ∧ a ∈ convexHull ℝ (t : Set E))
    (hb : ∃ t ∈ K.faces, t.card = 2 ∧ b ∈ convexHull ℝ (t : Set E))
    (hab : b ∈ connectedComponentIn
      ({z | h j (φ z) = 0} ∩ convexHull ℝ (T : Set E)) a) :
    Relation.ReflTransGen
      (fun x y => ∃ s ∈ K.faces, s.card = 3 ∧ s ⊆ T ∧ ArePartners (fun i => h i ∘ φ) j s x y)
      a b := by
  have hf := hm.isTransverseTo j hj
  have hd := hm.isSmoothNear hc (Finset.mem_Icc.1 hj).2
  set R := fun x y => ∃ s ∈ K.faces, s.card = 3 ∧ s ⊆ T ∧ ArePartners (fun i => h i ∘ φ) j s x y
  set Z := {z : E | h j (φ z) = 0}
  have haT := connectedComponentIn_nonempty_iff.1 ⟨b, hab⟩
  obtain ⟨e, he⟩ := hD j hj T hT h4 a haT
  set M : Set E := (fun z : closedBall (0 : ℂ) 1 => (e z).1) '' {z | ‖z.1‖ = 1}
  have hM : ∀ z ∈ connectedComponentIn (Z ∩ convexHull ℝ (T : Set _)) a,
      (∃ v ∈ T, z ∈ convexHull ℝ ((T : Set E) \ {v})) → z ∈ M := fun z hz hzf =>
    ⟨e.symm ⟨z, hz⟩, (he _).1 (by rw [e.apply_symm_apply]; exact hzf),
      congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)⟩
  have hMc : IsPreconnected M := by
    have hsph : IsPreconnected {z : closedBall (0 : ℂ) 1 | ‖z.1‖ = 1} := by
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      convert isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (0 : ℂ) 1 using 1
      ext z
      exact ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ mem_sphere_zero_iff_norm.2 hw, fun hz =>
        ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩⟩
    exact hsph.image _ (continuous_subtype_val.comp e.continuous).continuousOn
  have herase : ∀ v ∈ T, T.erase v ∈ K.faces ∧ (T.erase v).card = 3 := fun v hv => by
    have h3 : (T.erase v).card = 3 := by rw [Finset.card_erase_of_mem hv, h4]
    exact ⟨K.down_closed hT (T.erase_subset v) (Finset.card_pos.1 (by omega)), h3⟩
  -- a zero on an edge in a face of the tetrahedron is on a side of it
  have hedge : ∀ v ∈ T, ∀ z, h j (φ z) = 0 →
      (∃ t ∈ K.faces, t.card = 2 ∧ z ∈ convexHull ℝ (t : Set E)) →
      z ∈ convexHull ℝ (↑(T.erase v) : Set E) →
      ∃ p ∈ T.erase v, ∃ q ∈ T.erase v, p ≠ q ∧ z ∈ segment ℝ p q := by
    rintro v hv z h0 ⟨t, ht, ht2, hzt⟩ hz
    have hsub := edge_subset hf ht ht2 (herase v hv).1 h0 hzt hz
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 ht2
    rw [Finset.coe_pair, convexHull_pair] at hzt
    exact ⟨p, hsub (by simp), q, hsub (by simp), hpq, hzt⟩
  -- two side points of one trace arc are equal or partners
  have hlink : ∀ v ∈ T, ∀ z w y, h j (φ z) = 0 → h j (φ w) = 0 →
      z ∈ connectedComponentIn (Z ∩ convexHull ℝ (↑(T.erase v) : Set _)) y →
      w ∈ connectedComponentIn (Z ∩ convexHull ℝ (↑(T.erase v) : Set _)) y →
      (∃ t ∈ K.faces, t.card = 2 ∧ z ∈ convexHull ℝ (t : Set E)) →
      (∃ t ∈ K.faces, t.card = 2 ∧ w ∈ convexHull ℝ (t : Set E)) →
      Relation.ReflTransGen R a w → Relation.ReflTransGen R a z := by
    intro v hv z w y hz0 hw0 hz hw hze hwe hr
    rcases eq_or_ne z w with rfl | hne
    · exact hr
    refine hr.tail ⟨T.erase v, (herase v hv).1, (herase v hv).2, T.erase_subset v, hne.symm,
      ?_, hedge v hv w hw0 hwe (connectedComponentIn_subset _ _ hw).2,
      hedge v hv z hz0 hze (connectedComponentIn_subset _ _ hz).2⟩
    exact (connectedComponentIn_eq hw).le hz
  let 𝒞 : Set (Set E) := ⋃ v ∈ T,
    connectedComponentIn (Z ∩ convexHull ℝ (↑(T.erase v) : Set _)) ''
      (Z ∩ convexHull ℝ (↑(T.erase v) : Set _))
  have h𝒞 : 𝒞.Finite := Set.Finite.biUnion T.finite_toSet fun v hv =>
    hf.finite_components hd (herase v hv).1 (herase v hv).2
  have h𝒞c : ∀ C ∈ 𝒞, IsClosed C := by
    intro C hC
    obtain ⟨v, hv, y, hy, rfl⟩ := mem_iUnion₂.1 hC
    refine closure_subset_iff_isClosed.1 ((isPreconnected_connectedComponentIn.closure
      ).subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hy))
      (closure_minimal (connectedComponentIn_subset _ _) ?_))
    rw [inter_comm]
    exact (hd.continuousOn.mono (K.convexHull_subset_space (herase v hv).1)
      ).preimage_isClosed_of_isClosed
      ((T.erase v).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed isClosed_singleton
  let Good : Set E → Prop := fun C => ∃ z ∈ C,
    (∃ t ∈ K.faces, t.card = 2 ∧ z ∈ convexHull ℝ (t : Set E)) ∧
      Relation.ReflTransGen R a z
  have hcover : ∀ z ∈ M, ∃ v ∈ T, z ∈ Z ∩ convexHull ℝ (↑(T.erase v) : Set _) ∧
      connectedComponentIn (Z ∩ convexHull ℝ (↑(T.erase v) : Set _)) z ∈ 𝒞 := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨v, hv, hv'⟩ := (he w).2 hw
    rw [← Finset.coe_erase] at hv'
    have hz := (connectedComponentIn_subset _ _ (e w).2).1
    exact ⟨v, hv, ⟨hz, hv'⟩, mem_iUnion₂.2 ⟨v, hv, _, ⟨hz, hv'⟩, rfl⟩⟩
  have hfront : ∀ z, z ∈ connectedComponentIn (Z ∩ convexHull ℝ (T : Set _)) a →
      (∃ t ∈ K.faces, t.card = 2 ∧ z ∈ convexHull ℝ (t : Set E)) →
      z ∈ M := by
    rintro z hz ⟨t, ht, ht2, hzt⟩
    have hsub := edge_subset hf ht ht2 hT (connectedComponentIn_subset _ _ hz).1 hzt
      (connectedComponentIn_subset _ _ hz).2
    obtain ⟨v, hv, hvt⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show t.card < T.card by omega)
    exact hM z hz ⟨v, hv, convexHull_mono
      (show (t : Set _) ⊆ (T : Set _) \ {v} from fun u hu =>
        ⟨hsub hu, by rintro rfl; exact hvt hu⟩) hzt⟩
  have hbGood : ∃ C ∈ 𝒞, b ∈ C ∧ Good C := by
    by_contra! hbad
    obtain ⟨z, hzM, ⟨C, ⟨hC, hCg⟩, hzC⟩, C', ⟨hC', hC'g⟩, hzC'⟩ :=
      isPreconnected_closed_iff.1 hMc (⋃₀ {C ∈ 𝒞 | Good C}) (⋃₀ {C ∈ 𝒞 | ¬ Good C})
        (by
          rw [sUnion_eq_biUnion]
          exact (h𝒞.subset fun C hC => hC.1).isClosed_biUnion fun C hC => h𝒞c C hC.1)
        (by
          rw [sUnion_eq_biUnion]
          exact (h𝒞.subset fun C hC => hC.1).isClosed_biUnion fun C hC => h𝒞c C hC.1)
        (fun z hz => by
          obtain ⟨v, -, hzv, hC⟩ := hcover z hz
          by_cases hg : Good (connectedComponentIn (Z ∩ convexHull ℝ (↑(T.erase v) : Set _)) z)
          · exact Or.inl ⟨_, ⟨hC, hg⟩, mem_connectedComponentIn hzv⟩
          · exact Or.inr ⟨_, ⟨hC, hg⟩, mem_connectedComponentIn hzv⟩)
        (by
          have haM := hfront a (mem_connectedComponentIn haT) ha
          obtain ⟨v, -, hav, hC⟩ := hcover a haM
          exact ⟨a, haM, _, ⟨hC, a, mem_connectedComponentIn hav, ha, .refl⟩,
            mem_connectedComponentIn hav⟩)
        (by
          have hbM := hfront b hab hb
          obtain ⟨v, -, hbv, hC⟩ := hcover b hbM
          exact ⟨b, hbM, _, ⟨hC, hbad _ hC (mem_connectedComponentIn hbv)⟩,
            mem_connectedComponentIn hbv⟩)
    obtain ⟨v, hv, y, -, rfl⟩ := mem_iUnion₂.1 hC
    obtain ⟨v', hv', y', -, rfl⟩ := mem_iUnion₂.1 hC'
    rcases eq_or_ne v v' with rfl | hvv
    · exact hC'g (((connectedComponentIn_eq hzC').trans (connectedComponentIn_eq hzC).symm) ▸ hCg)
    obtain ⟨w, hw, hwe, hwr⟩ := hCg
    have hzv := connectedComponentIn_subset _ _ hzC
    have hzv' := connectedComponentIn_subset _ _ hzC'
    have hze : ∃ t ∈ K.faces, t.card = 2 ∧
        z ∈ convexHull ℝ (t : Set E) := by
      have hz := K.inter_subset_convexHull (herase v hv).1 (herase v' hv').1 ⟨hzv.2, hzv'.2⟩
      rw [← Finset.coe_inter] at hz
      have heq : T.erase v ∩ T.erase v' = (T.erase v).erase v' := by
        rw [Finset.inter_erase, Finset.inter_eq_left.2 (T.erase_subset v)]
      rw [heq] at hz
      have hc2 : ((T.erase v).erase v').card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hvv.symm, hv'⟩), (herase v hv).2]
      exact ⟨_, K.down_closed hT ((Finset.erase_subset _ _).trans (T.erase_subset v))
        (Finset.card_pos.1 (by omega)), hc2, hz⟩
    exact hC'g ⟨z, hzC', hze, hlink v hv z w y hzv.1 (connectedComponentIn_subset _ _ hw).1
      hzC hw hze hwe hwr⟩
  obtain ⟨C, hC, hbC, w, hw, hwe, hwr⟩ := hbGood
  obtain ⟨v, hv, y, -, rfl⟩ := mem_iUnion₂.1 hC
  exact hlink v hv b w y (connectedComponentIn_subset _ _ hbC).1
    (connectedComponentIn_subset _ _ hw).1 hbC hw hb hwe hwr

end IsStageChain

end Canon.Chartwise
