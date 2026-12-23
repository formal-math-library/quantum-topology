/-
The ends of a surface are the pairs of neighbouring cusps.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.ArcCusps
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.CapArc
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.EndSides
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Exceptional

/-!
# The chords of the ends

The arcs that cut off the ends of a surface join neighbouring cusps of its universal cover, and all
pairs of neighbours are joined by them.

## Main results

* `StatementNotions.OpenModuli.IsCuspedCover.joins_iff_exists_isLiftedArc`
* `StatementNotions.OpenModuli.chords_ends`
-/

open Filter Topology Set FareySet Manifold
open scoped unitInterval ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

namespace IsCuspedCover

variable {S W E X G C : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  [MulAction G X] {P : Set W} {p : E → {x : W // x ∉ P}} {q : X → W} {e : E → X} {j : S → W}
  {cusp : C → Filter E} {k : X → C} (h : IsCuspedCover (G := G) p q e j cusp k)

include h

/-- The lifts of an arc run from cusp to cusp. -/
theorem exists_isLiftedArc {γ : Arcs P} (hγ : ∀ t, γ.1 (toUnitInterval t) ∉ P) {f : C(I, X)}
    (hf : ∀ t, q (f t) = γ.1 t) : ∃ u, IsLiftedArc p cusp γ.1 u (k (f 0)) (k (f 1)) := by
  have h1 : ∀ t, ∃ v, e v = f (toUnitInterval t) := fun t => by
    have : f (toUnitInterval t) ∈ range e := by
      rw [h.range_eq, mem_preimage, hf]
      exact hγ t
    exact this
  choose u hu using h1
  have hlim : ∀ {F : Filter (Ioo (0 : ℝ) 1)} {t : I}, Tendsto toUnitInterval F (𝓝 t) →
      γ.1 t ∈ P → Tendsto u F (cusp (k (f t))) := fun {F t} ht hP =>
    Tendsto.mono_right (tendsto_comap_iff.2 (((f.continuous.tendsto t).comp ht).congr fun t =>
      (hu t).symm)) ((h.comap_le_iff _ (by rwa [hf]) _).2 rfl)
  exact ⟨u, (h.isOpenEmbedding.isInducing.continuous_iff).2
    ((f.continuous.comp continuous_toUnitInterval).congr fun t => (hu t).symm),
    fun t => by rw [← h.proj_eq, hu, hf], hlim tendsto_toUnitInterval_zero γ.2.1,
    hlim tendsto_toUnitInterval_one γ.2.2⟩

/-- The pairs of cusps of a class are those of the lifts of an arc that has this class in the large
surface. -/
theorem joins_iff_exists_isLiftedArc [CircularOrder C] [MulAction G C] [SimplyConnectedSpace E]
    [SimplyConnectedSpace X] [T2Space W] [CompactSpace W] {ι' : Type*}
    (T : IdealTriangulation G p cusp ι') {γ : Arcs P} (hγ : ∀ t, γ.1 (toUnitInterval t) ∉ P)
    {A : ArcClass ((𝓡∂ 2).boundary S)} {hj : Continuous j} {hjP : MapsTo j ((𝓡∂ 2).boundary S) P}
    (hA : ArcClass.map ⟨j, hj⟩ hjP A = .mk γ) {x y : C} :
    Joins q j k A x y ↔ ∃ u, IsLiftedArc p cusp γ.1 u x y := by
  have hqc := h.isQuotientCoveringMap.isCoveringMap
  obtain ⟨γ', rfl⟩ := ZerothHomotopy.mk_surjective A
  obtain ⟨z, hz⟩ := h.isQuotientCoveringMap.surjective (j (γ'.1 0))
  obtain ⟨f', hf', -⟩ := hqc.exists_path_lifts (h.arcMap γ').1 z hz.symm
  obtain ⟨z, hz⟩ := h.isQuotientCoveringMap.surjective (γ.1 0)
  obtain ⟨f, hf, -⟩ := hqc.exists_path_lifts γ.1 z hz.symm
  obtain ⟨g, h0, h1⟩ := h.exists_smul_eq_of_mk_eq_mk T (γ := h.arcMap γ') (congrFun hf')
    (congrFun hf) hA
  rw [h.joins_mk_iff T (congrFun hf')]
  constructor
  · rintro ⟨g', rfl, rfl⟩
    have hX := h.isQuotientCoveringMap.toContinuousConstSMul
    have h2 : ∀ t, γ.1 t ∈ P → g • k (f' t) = k (f t) →
        k ((g' * g⁻¹) • f t) = g' • k (f' t) := fun t ht hk => by
      rw [h.cusp_smul T _ (by rwa [show q (f t) = γ.1 t from congrFun hf t]), ← hk, mul_smul,
        inv_smul_smul]
    rw [← h2 0 γ.2.1 h0, ← h2 1 γ.2.2 h1]
    exact h.exists_isLiftedArc hγ (f := ⟨fun t => (g' * g⁻¹) • f t, by fun_prop⟩) fun t =>
      (h.isQuotientCoveringMap.map_smul _).trans (congrFun hf t)
  · rintro ⟨u', hu'⟩
    obtain ⟨u, hu⟩ := h.exists_isLiftedArc hγ (congrFun hf)
    obtain ⟨g', -, rfl, rfl⟩ := T.exists_smul_eq_of_isLiftedArc hu hu'
    exact ⟨g' * g, by rw [mul_smul, h0], by rw [mul_smul, h1]⟩

end IsCuspedCover

/-- The pairs of neighbours, in both orders. -/
theorem mem_sides_iff {C : Type*} [CircularOrder C] {x y : C} :
    s(x, y) ∈ sides C ↔ x ≠ y ∧ ((∀ z, ¬ sbtw x z y) ∨ ∀ z, ¬ sbtw y z x) := by
  constructor
  · rintro ⟨u, v, huv, hne, hz⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 huv
    exacts [⟨hne, .inl hz⟩, ⟨hne.symm, .inr hz⟩]
  · rintro ⟨hne, hz | hz⟩
    exacts [⟨x, y, rfl, hne, hz⟩, ⟨y, x, Sym2.eq_swap, hne.symm, hz⟩]

/-- **The chords of the ends** of a surface are the pairs of neighbours. -/
theorem chords_ends {ι : Type} [Finite ι] {M : CappedSurface ι} {S E X G C κ κ' : Type*}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [MulAction G E] [MulAction G X] [CircularOrder C] [MulAction G C]
    [SimplyConnectedSpace E] [SimplyConnectedSpace X] {p : E → {x : M.carrier // x ∉ M.free}}
    {q : X → M.carrier} {e : E → X} {j : S → M.carrier} {cusp : C → Filter E} {k : X → C}
    (h : IsCuspedCover (G := G) p q e j cusp k) (T : IdealTriangulation G p cusp κ')
    {hj : Continuous j} {hjf : MapsTo j ((𝓡∂ 2).boundary S) M.free} {c : κ → Strip S}
    (hc : ∀ i, ∃ A ∈ arcClasses c, ∃ r, ArcClass.map ⟨j, hj⟩ hjf A = .mk (M.capArc i r))
    (hc' : ∀ A ∈ arcClasses c, ∃ i r, ArcClass.map ⟨j, hj⟩ hjf A = .mk (M.capArc i r) ∨
      ArcClass.map ⟨j, hj⟩ hjf A.reverse = .mk (M.capArc i r)) :
    chords q j k (arcClasses c) = sides C := by
  let r₀ : Ici (1 : ℝ) := ⟨5 / 4, by norm_num⟩
  have hγ : ∀ i (t : I) (x : EuclideanHalfSpace 2), x.1 = !₂[5 / 4 * Real.sin (Real.pi * t),
      5 / 4 * Real.cos (Real.pi * t)] → (M.capArc i r₀).1 t = M.cap i x := fun i t x hx =>
    congrArg (M.cap i) (Subtype.ext hx.symm)
  have hoff : ∀ i t, (M.capArc i r₀).1 (toUnitInterval t) ∉ M.free := fun i t ht => by
    have h1 : 5 / 4 * Real.sin (Real.pi * t) = 0 := (M.cap_mem_free.1 ht).1
    have h2 : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos t.2.1) (mul_lt_of_lt_one_right Real.pi_pos t.2.2)
    exact (mul_pos (by norm_num) h2).ne' h1
  have key : ∀ {A i r}, ArcClass.map ⟨j, hj⟩ hjf A = .mk (M.capArc i r) → ∀ {x y},
      Joins q j k A x y ↔ ∃ u, IsLiftedArc p cusp (M.capArc i r₀).1 u x y := fun {A i r} hA =>
    h.joins_iff_exists_isLiftedArc T (hoff i) (hA.trans (M.mk_capArc i r r₀))
  ext s
  induction s using Sym2.ind with
  | _ x y =>
    have hxy : s(x, y) ∈ chords q j k (arcClasses c) ↔ x ≠ y ∧ ∃ A ∈ arcClasses c,
        Joins q j k A x y := by
      constructor
      · rintro ⟨u, v, huv, hne, A, hA, h1⟩
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 huv
        exacts [⟨hne, A, hA, h1⟩, ⟨hne.symm, _, reverse_mem_arcClasses hA, joins_reverse.2 h1⟩]
      · exact fun ⟨hne, A, hA, h1⟩ => ⟨x, y, rfl, hne, A, hA, h1⟩
    rw [hxy, mem_sides_iff]
    constructor
    · rintro ⟨-, A, hA, h1⟩
      refine (neighbours_iff_end M T x y).2 ?_
      obtain ⟨i, r, h2 | h2⟩ := hc' A hA
      · obtain ⟨u, hu⟩ := (key h2).1 h1
        exact ⟨i, _, hγ i, u, .inl hu⟩
      · obtain ⟨u, hu⟩ := (key h2).1 (joins_reverse.2 h1)
        exact ⟨i, _, hγ i, u, .inr hu⟩
    · intro hne
      refine ⟨hne.1, ?_⟩
      obtain ⟨i, γ, hγ', u, hu⟩ := (neighbours_iff_end M T x y).1 hne
      obtain rfl : γ = (M.capArc i r₀).1 := funext fun t => hγ' t _ rfl
      obtain ⟨A, hA, r, h1⟩ := hc i
      rcases hu with hu | hu
      · exact ⟨A, hA, (key h1).2 ⟨u, hu⟩⟩
      · exact ⟨_, reverse_mem_arcClasses hA, joins_reverse.2 ((key h1).2 ⟨u, hu⟩)⟩

end StatementNotions.OpenModuli
