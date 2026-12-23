/-
A finite complex subdivided at a point of an edge.
-/
import Canon.Lemmas.Triangulation.Realization

/-!
# Subdividing edges of a finite complex

A point inside an edge becomes a vertex when each face on that edge is cut in two along it.  The
realisations are the same, and a set of edges becomes a set of edges with the same points.  So any
finitely many points on a set of edges can be made vertices.

## Main definitions and results

* `AbstractSimplicialComplex.splitEdge`: the subdivided complex, on one vertex more.
* `AbstractSimplicialComplex.exists_homeomorph_splitEdge`: it has the same realisation.
* `AbstractSimplicialComplex.exists_edges_refinement`: finitely many points become vertices.
-/

open Set Finset Topology

noncomputable section

namespace AbstractSimplicialComplex

variable {ι : Type} [DecidableEq ι]

/-- The vertices of the old face that a new face lies in. -/
def spread (a b : ι) (s : Finset (Option ι)) : Finset ι :=
  if none ∈ s then s.eraseNone ∪ {a, b} else s.eraseNone

variable {a b : ι}

theorem mem_spread_of_some_mem {s : Finset (Option ι)} {i : ι} (h : some i ∈ s) :
    i ∈ spread a b s := by
  unfold spread
  split <;> simp [h]

theorem spread_mono {s t : Finset (Option ι)} (h : s ⊆ t) : spread a b s ⊆ spread a b t := by
  intro i hi
  unfold spread at hi ⊢
  by_cases hs : none ∈ s
  · rw [if_pos hs] at hi
    rw [if_pos (h hs)]
    simp only [Finset.mem_union, mem_eraseNone] at hi ⊢
    exact hi.imp (@h _) id
  · rw [if_neg hs, mem_eraseNone] at hi
    exact mem_spread_of_some_mem (h hi)

theorem spread_nonempty {s : Finset (Option ι)} (h : s.Nonempty) :
    (spread a b s).Nonempty := by
  obtain ⟨o, ho⟩ := h
  rcases o with _ | i
  · exact ⟨a, by rw [spread, if_pos ho]; simp⟩
  · exact ⟨i, mem_spread_of_some_mem ho⟩

variable (K : AbstractSimplicialComplex ι) (hab : a ≠ b) (he : ({a, b} : Finset ι) ∈ K.faces)

/-- The complex subdivided on the edge `{a, b}`, the new vertex being `none`: no face keeps both
ends of the edge. -/
def splitEdge : AbstractSimplicialComplex (Option ι) where
  faces := {s | s.Nonempty ∧ ¬ {a, b} ⊆ s.eraseNone ∧ spread a b s ∈ K.faces}
  isRelLowerSet_faces := fun {s} hs => ⟨hs.1, fun t hts ht => ⟨ht,
    fun h => hs.2.1 (h.trans fun i hi => mem_eraseNone.2 (hts (mem_eraseNone.1 hi))),
    (K.isRelLowerSet_faces hs.2.2).2 (spread_mono hts) (spread_nonempty ht)⟩⟩
  singleton_mem := by
    intro o
    refine ⟨Finset.singleton_nonempty o, fun h => ?_, ?_⟩
    · have ha := mem_eraseNone.1 (h (Finset.mem_insert_self a _))
      have hb := mem_eraseNone.1 (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      rw [Finset.mem_singleton] at ha hb
      exact hab (Option.some_injective _ (ha.trans hb.symm))
    · rcases o with _ | i
      · convert he using 1
        ext j
        simp [spread]
      · convert K.singleton_mem i using 1
        ext j
        simp [spread]

/-- The new edges inside a set of edges. -/
def splitEdges (S : Set (Finset ι)) : Set (Finset (Option ι)) :=
  {s | s ∈ (K.splitEdge hab he).faces ∧ s.card = 2 ∧ ∃ u ∈ S, spread a b s ⊆ u}

/-- Disjoint sets of edges stay disjoint. -/
theorem disjoint_splitEdges {S S' : Set (Finset ι)} (hS : ∀ u ∈ S, u.card = 2)
    (hS' : ∀ u ∈ S', u.card = 2) (h : Disjoint S S') :
    Disjoint (K.splitEdges hab he S) (K.splitEdges hab he S') := by
  rw [Set.disjoint_left] at h ⊢
  rintro s ⟨-, h2, u, hu, hsu⟩ ⟨-, -, v, hv, hsv⟩
  have hcard : 2 ≤ (spread a b s).card := by
    by_cases hn : none ∈ s
    · rw [← Finset.card_pair hab]
      exact Finset.card_le_card (by simp [spread, hn])
    · rw [spread, if_neg hn, Finset.card_eraseNone_of_not_mem hn, h2]
  have eu := Finset.eq_of_subset_of_card_le hsu ((hS u hu).trans_le hcard)
  have ev := Finset.eq_of_subset_of_card_le hsv ((hS' v hv).trans_le hcard)
  exact h hu ((eu.symm.trans ev).symm ▸ hv)

/-- A face of at most two vertices inside an edge lies in a new edge inside it. -/
theorem exists_splitEdges_superset {S : Set (Finset ι)} {u : Finset ι} (hu : u ∈ S)
    (huf : u ∈ K.faces) (hu2 : u.card = 2) {s : Finset (Option ι)}
    (hs : s ∈ (K.splitEdge hab he).faces) (hsu : spread a b s ⊆ u) :
    ∃ s' ∈ K.splitEdges hab he S, s ⊆ s' := by
  have mem : ∀ t : Finset (Option ι), t.Nonempty → ¬ ({a, b} : Finset ι) ⊆ t.eraseNone →
      spread a b t ⊆ u → t ∈ (K.splitEdge hab he).faces := fun t h h' h'' =>
    ⟨h, h', (K.isRelLowerSet_faces huf).2 h'' (spread_nonempty h)⟩
  suffices ∃ t, s ⊆ t ∧ t.card = 2 ∧ ¬ ({a, b} : Finset ι) ⊆ t.eraseNone ∧ spread a b t ⊆ u by
    obtain ⟨t, h₁, h₂, h₃, h₄⟩ := this
    exact ⟨t, ⟨mem t (Finset.card_pos.1 (h₂ ▸ Nat.two_pos)) h₃ h₄, h₂, u, hu, h₄⟩, h₁⟩
  by_cases hn : none ∈ s
  · have habu : ({a, b} : Finset ι) ⊆ u :=
      (show ({a, b} : Finset ι) ⊆ spread a b s by simp [spread, hn]).trans hsu
    have hu_eq : ({a, b} : Finset ι) = u :=
      Finset.eq_of_subset_of_card_le habu (hu2.trans_le (Finset.card_pair hab).ge)
    obtain ⟨c, hc, hc'⟩ : ∃ c ∈ u, s ⊆ {none, some c} := by
      by_cases hc : ∃ c, some c ∈ s
      · obtain ⟨c, hc⟩ := hc
        refine ⟨c, hsu (mem_spread_of_some_mem hc), fun o ho => ?_⟩
        rcases o with _ | d
        · simp
        · refine Finset.mem_insert_of_mem (Finset.mem_singleton.2 (congrArg some ?_))
          by_contra hdc
          refine hs.2.1 fun j hj => mem_eraseNone.2 ?_
          have hd' := hsu (mem_spread_of_some_mem (a := a) (b := b) ho)
          have hc' := hsu (mem_spread_of_some_mem (a := a) (b := b) hc)
          rw [← hu_eq] at hc' hd'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc' hd' hj
          grind
      · push Not at hc
        refine ⟨a, habu (Finset.mem_insert_self a _), fun o ho => ?_⟩
        rcases o with _ | d
        · simp
        · exact absurd ho (hc d)
    refine ⟨{none, some c}, hc', Finset.card_pair (by simp), fun h => hab ?_, ?_⟩
    · have ha := mem_eraseNone.1 (h (Finset.mem_insert_self a _))
      have hb := mem_eraseNone.1 (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      simp at ha hb
      rw [ha, hb]
    · intro j hj
      simp [spread] at hj
      rcases hj with h | h | h <;> rw [h]
      · exact habu (Finset.mem_insert_self _ _)
      · exact habu (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact hc
  · have hsub : s ⊆ u.image some := fun o ho => by
      rcases o with _ | i
      · exact absurd ho hn
      · exact Finset.mem_image_of_mem _ (hsu (mem_spread_of_some_mem ho))
    by_cases hu_eq : u = {a, b}
    · obtain ⟨c, hc⟩ : ∃ c, s = {some c} := by
        obtain ⟨o, ho⟩ := hs.1
        rcases o with _ | c
        · exact absurd ho hn
        refine ⟨c, Finset.eq_singleton_iff_unique_mem.2 ⟨ho, fun o' ho' => ?_⟩⟩
        rcases o' with _ | d
        · exact absurd ho' hn
        by_contra hne
        refine hs.2.1 fun j hj => mem_eraseNone.2 ?_
        have h1 := hsu (mem_spread_of_some_mem (a := a) (b := b) ho)
        have h2 := hsu (mem_spread_of_some_mem (a := a) (b := b) ho')
        rw [hu_eq] at h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 hj
        grind
      subst hc
      refine ⟨{none, some c}, by simp, Finset.card_pair (by simp), fun h => hab ?_, ?_⟩
      · have ha := mem_eraseNone.1 (h (Finset.mem_insert_self a _))
        have hb := mem_eraseNone.1 (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
        simp at ha hb
        rw [ha, hb]
      · intro j hj
        simp [spread] at hj
        have hc' := hsu (mem_spread_of_some_mem (Finset.mem_singleton_self (some c)))
        rw [hu_eq] at hc' ⊢
        rcases hj with h | h | h <;> rw [h]
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · exact hc'
    · refine ⟨u.image some, hsub, (Finset.card_image_of_injective _
        (Option.some_injective _)).trans hu2, fun h => hu_eq ?_, ?_⟩
      · refine (Finset.eq_of_subset_of_card_le (fun j hj => ?_)
          (hu2.trans_le (Finset.card_pair hab).ge)).symm
        simpa using h hj
      · intro j hj
        simpa [spread] using hj

variable [Fintype ι]

/-- **A complex subdivided at a point of an edge has the same realisation**, the point is the new
vertex, the others stay, and sets of edges keep their points. -/
theorem exists_homeomorph_splitEdge (x : K.stdRealization)
    (hx : (x : ι → ℝ) ∈ closedFace ({a, b} : Finset ι)) (ha : (x : ι → ℝ) a ≠ 0)
    (hb : (x : ι → ℝ) b ≠ 0) :
    ∃ h : (K.splitEdge hab he).stdRealization ≃ₜ K.stdRealization,
      h ((K.splitEdge hab he).vertex none) = x ∧
      (∀ i, h ((K.splitEdge hab he).vertex (some i)) = K.vertex i) ∧
      (∀ (f : (K.splitEdge hab he).stdRealization) (i : ι),
        (h f : ι → ℝ) i = (f : Option ι → ℝ) (some i) + (f : Option ι → ℝ) none * (x : ι → ℝ) i) ∧
      ∀ S : Set (Finset ι), (∀ u ∈ S, u ∈ K.faces ∧ u.card = 2) →
        h '' {y : (K.splitEdge hab he).stdRealization | ∃ s ∈ K.splitEdges hab he S, (y : Option ι → ℝ) ∈ closedFace s} =
          {y : K.stdRealization | ∃ u ∈ S, (y : ι → ℝ) ∈ closedFace u} := by
  set p : ι → ℝ := (x : ι → ℝ)
  have hp0 : ∀ i, 0 ≤ p i := hx.1.1
  have hpo : ∀ i, i ≠ a → i ≠ b → p i = 0 := fun i h₁ h₂ => hx.2 i (by simp [h₁, h₂])
  have hsum : ∑ i, p i = 1 := hx.1.2
  have hpa : 0 < p a := (hp0 a).lt_of_ne' ha
  have hpb : 0 < p b := (hp0 b).lt_of_ne' hb
  let φ : (Option ι → ℝ) → ι → ℝ := fun f i => f (some i) + f none * p i
  let τ : (ι → ℝ) → ℝ := fun y => min (y a / p a) (y b / p b)
  let ψ : (ι → ℝ) → Option ι → ℝ := fun y o => o.elim (τ y) fun i => y i - τ y * p i
  have hφc : Continuous φ := by fun_prop
  have hψc : Continuous ψ := continuous_pi fun o => by
    cases o <;> simp only [ψ, τ, Option.elim] <;> fun_prop
  have hφ : ∀ {s f}, f ∈ closedFace s → φ f ∈ closedFace (spread a b s) := by
    intro s f hf
    refine ⟨⟨fun i => add_nonneg (hf.1.1 _) (mul_nonneg (hf.1.1 _) (hp0 i)), ?_⟩, fun i hi => ?_⟩
    · show ∑ i, (f (some i) + f none * p i) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one]
      have := hf.1.2
      rw [Fintype.sum_option] at this
      linarith
    · have hsi : f (some i) = 0 := hf.2 _ fun h => hi (mem_spread_of_some_mem h)
      by_cases hn : none ∈ s
      · have : p i = 0 := hpo i (fun e => hi (by simp [spread, hn, e]))
          fun e => hi (by simp [spread, hn, e])
        simp [φ, hsi, this]
      · simp [φ, hsi, hf.2 none hn]
  have hψ : ∀ {u : Finset ι} {y}, u ∈ K.faces → y ∈ closedFace u →
      ∃ s ∈ (K.splitEdge hab he).faces, spread a b s ⊆ u ∧ ψ y ∈ closedFace s := by
    intro u y hu hy
    have hτ : 0 ≤ τ y :=
      le_min (div_nonneg (hy.1.1 a) hpa.le) (div_nonneg (hy.1.1 b) hpb.le)
    have hτa : τ y * p a ≤ y a := (le_div_iff₀ hpa).1 (min_le_left _ _)
    have hτb : τ y * p b ≤ y b := (le_div_iff₀ hpb).1 (min_le_right _ _)
    let s : Finset (Option ι) := Finset.univ.filter fun o => ψ y o ≠ 0
    have hys : ψ y ∈ closedFace s := by
      refine ⟨⟨fun o => ?_, ?_⟩, fun o ho => by simpa [s] using ho⟩
      · rcases o with _ | i
        · exact hτ
        · show 0 ≤ y i - τ y * p i
          by_cases h₁ : i = a
          · subst h₁; linarith
          by_cases h₂ : i = b
          · subst h₂; linarith
          rw [hpo i h₁ h₂, mul_zero, sub_zero]
          exact hy.1.1 i
      · rw [Fintype.sum_option]
        show τ y + ∑ i, (y i - τ y * p i) = 1
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hy.1.2]
        ring
    have hne : s.Nonempty := by
      by_contra h
      have h' : ∀ o, ψ y o = 0 := fun o => hys.2 o fun ho => h ⟨o, ho⟩
      have h1 := hys.1.2
      simp [h'] at h1
    have habu : none ∈ s → a ∈ u ∧ b ∈ u := fun h => by
      have hpos : 0 < τ y := hτ.lt_of_ne' (by simpa [s, ψ] using h)
      exact ⟨mem_of_mem_closedFace_of_ne_zero hy (by nlinarith),
        mem_of_mem_closedFace_of_ne_zero hy (by nlinarith)⟩
    have hsu : spread a b s ⊆ u := by
      intro i hi
      by_cases hn : none ∈ s
      · simp only [spread, if_pos hn, Finset.mem_union, mem_eraseNone, Finset.mem_insert,
          Finset.mem_singleton] at hi
        rcases hi with hi | rfl | rfl
        · by_cases h₁ : i = a
          · exact h₁ ▸ (habu hn).1
          by_cases h₂ : i = b
          · exact h₂ ▸ (habu hn).2
          refine mem_of_mem_closedFace_of_ne_zero hy ?_
          simpa [s, ψ, hpo i h₁ h₂] using hi
        · exact (habu hn).1
        · exact (habu hn).2
      · simp only [spread, if_neg hn, mem_eraseNone] at hi
        have h0 : τ y = 0 := by simpa [s, ψ] using hn
        refine mem_of_mem_closedFace_of_ne_zero hy ?_
        simpa [s, ψ, h0] using hi
    refine ⟨s, ⟨hne, fun h => ?_, (K.isRelLowerSet_faces hu).2 hsu (spread_nonempty hne)⟩,
      hsu, hys⟩
    have h₁ := mem_eraseNone.1 (h (Finset.mem_insert_self a _))
    have h₂ := mem_eraseNone.1 (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
    replace h₁ := (Finset.mem_filter.1 h₁).2
    replace h₂ := (Finset.mem_filter.1 h₂).2
    simp only [ψ, Option.elim] at h₁ h₂
    rcases min_choice (y a / p a) (y b / p b) with e | e
    · exact h₁ (by rw [show τ y = y a / p a from e, div_mul_cancel₀ _ ha, sub_self])
    · exact h₂ (by rw [show τ y = y b / p b from e, div_mul_cancel₀ _ hb, sub_self])
  let h : (K.splitEdge hab he).stdRealization ≃ₜ K.stdRealization :=
    { toFun := fun f => ⟨φ f, by
        obtain ⟨s, hs, hf⟩ := mem_iUnion₂.mp f.2
        exact closedFace_subset_realization _ hs.2.2 (hφ hf)⟩
      invFun := fun y => ⟨ψ y, by
        obtain ⟨u, hu, hy⟩ := mem_iUnion₂.mp y.2
        obtain ⟨s, hs, -, hys⟩ := hψ hu hy
        exact closedFace_subset_realization _ hs hys⟩
      left_inv := fun f => Subtype.ext (by
        obtain ⟨s, hs, hf⟩ := mem_iUnion₂.mp f.2
        have hτ : τ (φ f) = (f : Option ι → ℝ) none := by
          have e₁ : φ f a / p a = (f : Option ι → ℝ) (some a) / p a + (f : Option ι → ℝ) none := by
            simp only [φ]; field_simp
          have e₂ : φ f b / p b = (f : Option ι → ℝ) (some b) / p b + (f : Option ι → ℝ) none := by
            simp only [φ]; field_simp
          show min (φ f a / p a) (φ f b / p b) = _
          rw [e₁, e₂, min_add_add_right]
          have h0 : (f : Option ι → ℝ) (some a) = 0 ∨ (f : Option ι → ℝ) (some b) = 0 := by
            by_contra hne
            push Not at hne
            refine hs.2.1 fun j hj => mem_eraseNone.2 ?_
            rcases Finset.mem_insert.1 hj with rfl | hj
            · exact mem_of_mem_closedFace_of_ne_zero hf hne.1
            · rw [Finset.mem_singleton.1 hj]
              exact mem_of_mem_closedFace_of_ne_zero hf hne.2
          have n₁ := div_nonneg (hf.1.1 (some a)) hpa.le
          have n₂ := div_nonneg (hf.1.1 (some b)) hpb.le
          rcases h0 with h0 | h0 <;> simp [h0, n₁, n₂]
        funext o
        rcases o with _ | i
        · exact hτ
        · show φ f i - τ (φ f) * p i = _
          rw [hτ]; simp [φ])
      right_inv := fun y => Subtype.ext (funext fun i => by simp [φ, ψ])
      continuous_toFun := by exact (hφc.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by exact (hψc.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨h, Subtype.ext (funext fun i => ?_), fun i => Subtype.ext (funext fun j => ?_),
    fun _ _ => rfl, fun S hS => ?_⟩
  · show φ _ i = p i
    simp [φ, coe_vertex]
  · show φ _ j = _
    simp [φ, coe_vertex, Pi.single_apply]
  · ext y
    constructor
    · rintro ⟨f, ⟨s, ⟨hs, -, u, hu, hsu⟩, hf⟩, rfl⟩
      exact ⟨u, hu, closedFace_mono hsu (hφ hf)⟩
    · rintro ⟨u, hu, hy⟩
      obtain ⟨s, hs, hsu, hys⟩ := hψ (hS u hu).1 hy
      obtain ⟨s', hs', hss⟩ :=
        K.exists_splitEdges_superset hab he hu (hS u hu).1 (hS u hu).2 hs hsu
      exact ⟨h.symm y, ⟨s', hs', closedFace_mono hss hys⟩, h.apply_symm_apply y⟩

/-- **Finitely many points on a set of edges can be made vertices**, keeping the points of two
disjoint sets of edges, and any property `M` of the subdivision that a split of one edge keeps. -/
theorem exists_edges_refinement {R T : Set (Finset ι)}
    (hRT : ∀ u ∈ R ∪ T, u ∈ K.faces ∧ u.card = 2) (hd : Disjoint R T)
    {P : Set K.stdRealization} (hP : P.Finite)
    (hPR : P ⊆ {y : K.stdRealization | ∃ u ∈ R, (y : ι → ℝ) ∈ closedFace u})
    (M : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (L : AbstractSimplicialComplex κ),
      (L.stdRealization ≃ₜ K.stdRealization) → Set (Finset κ) → Set (Finset κ) → Prop)
    (hbase : M ι K (Homeomorph.refl _) R T)
    (hstep : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (L : AbstractSimplicialComplex κ)
      (h : L.stdRealization ≃ₜ K.stdRealization) (R' T' : Set (Finset κ)), M κ L h R' T' →
      ∀ (a b : κ) (hab : a ≠ b) (he : ({a, b} : Finset κ) ∈ L.faces) (x : L.stdRealization),
        (x : κ → ℝ) ∈ closedFace ({a, b} : Finset κ) → (x : κ → ℝ) a ≠ 0 → (x : κ → ℝ) b ≠ 0 →
        ∀ g : (L.splitEdge hab he).stdRealization ≃ₜ L.stdRealization,
          (∀ (f : (L.splitEdge hab he).stdRealization) (i : κ), (g f : κ → ℝ) i =
            (f : Option κ → ℝ) (some i) + (f : Option κ → ℝ) none * (x : κ → ℝ) i) →
          M (Option κ) (L.splitEdge hab he) (g.trans h) (L.splitEdges hab he R')
            (L.splitEdges hab he T')) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (L : AbstractSimplicialComplex κ)
      (h : L.stdRealization ≃ₜ K.stdRealization) (R' T' : Set (Finset κ)),
      M κ L h R' T' ∧ (∀ u ∈ R' ∪ T', u ∈ L.faces ∧ u.card = 2) ∧ Disjoint R' T' ∧
      h '' {y : L.stdRealization | ∃ u ∈ R', (y : κ → ℝ) ∈ closedFace u} =
        {y : K.stdRealization | ∃ u ∈ R, (y : ι → ℝ) ∈ closedFace u} ∧
      h '' {y : L.stdRealization | ∃ u ∈ T', (y : κ → ℝ) ∈ closedFace u} =
        {y : K.stdRealization | ∃ u ∈ T, (y : ι → ℝ) ∈ closedFace u} ∧
      range K.vertex ∪ P ⊆ range fun k => h (L.vertex k) := by
  induction P, hP using Set.Finite.induction_on with
  | empty =>
    exact ⟨ι, inferInstance, inferInstance, K, Homeomorph.refl _, R, T, hbase, hRT, hd,
      Set.image_id' _,
      Set.image_id' _, by rw [Set.union_empty]; exact subset_rfl⟩
  | @insert z P _ _ ih =>
    obtain ⟨κ, hκ, hκ', L, h, R', T', hM, hRT', hd', hR, hT, hV⟩ :=
      ih fun y hy => hPR (Set.mem_insert_of_mem z hy)
    obtain ⟨w, ⟨u, hu, hwu⟩, hwz⟩ := hR.symm.subset (hPR (Set.mem_insert z P))
    by_cases hv : ∃ k, h (L.vertex k) = z
    · exact ⟨κ, hκ, hκ', L, h, R', T', hM, hRT', hd', hR, hT, Set.union_subset
        ((Set.subset_union_left).trans hV) (Set.insert_subset hv
          ((Set.subset_union_right).trans hV))⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (hRT' u (.inl hu)).2
    have hne : ∀ {c d : κ}, ({a, b} : Finset κ) = {c, d} → (w : κ → ℝ) c ≠ 0 := by
      intro c d hcd h0
      refine hv ⟨d, (congrArg h (Subtype.ext ?_)).trans hwz⟩
      rw [hcd] at hwu
      funext k
      rw [coe_vertex, Pi.single_apply]
      have hsum := hwu.1.2
      have hz : ∀ k, k ≠ d → (w : κ → ℝ) k = 0 := fun k hk => by
        by_cases hkc : k = c
        · rw [hkc, h0]
        · exact hwu.2 k (by simp [hkc, hk])
      split_ifs with hk
      · rw [Finset.sum_eq_single d (fun k _ hk => hz k hk) (by simp)] at hsum
        rw [hk, hsum]
      · exact (hz k hk).symm
    have he := (hRT' _ (.inl hu)).1
    obtain ⟨g, hg0, hg1, hgf, hgS⟩ := L.exists_homeomorph_splitEdge hab he w hwu
      (hne rfl) (hne (Finset.pair_comm a b))
    refine ⟨Option κ, inferInstance, inferInstance, L.splitEdge hab he, g.trans h,
      L.splitEdges hab he R', L.splitEdges hab he T', hstep κ L h R' T' hM a b hab he w hwu
        (hne rfl) (hne (Finset.pair_comm a b)) g hgf, ?_, ?_, ?_, ?_, ?_⟩
    · rintro s (hs | hs) <;> exact ⟨hs.1, hs.2.1⟩
    · exact L.disjoint_splitEdges hab he (fun s hs => (hRT' s (.inl hs)).2)
        (fun s hs => (hRT' s (.inr hs)).2) hd'
    · show (h ∘ g) '' _ = _
      rw [Set.image_comp, hgS R' fun s hs => hRT' s (.inl hs), hR]
    · show (h ∘ g) '' _ = _
      rw [Set.image_comp, hgS T' fun s hs => hRT' s (.inr hs), hT]
    · rintro y (hy | rfl | hy)
      · obtain ⟨k, rfl⟩ := hV (.inl hy)
        exact ⟨some k, congrArg h (hg1 k)⟩
      · exact ⟨none, (congrArg h hg0).trans hwz⟩
      · obtain ⟨k, rfl⟩ := hV (.inr hy)
        exact ⟨some k, congrArg h (hg1 k)⟩

end AbstractSimplicialComplex

end
