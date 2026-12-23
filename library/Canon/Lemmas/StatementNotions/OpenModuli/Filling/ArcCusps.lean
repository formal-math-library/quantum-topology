/-
The classes of arcs of a surface are the pairs of cusps up to the deck group.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.ArcPairs
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.CutFilling

/-!
# Arcs and pairs of cusps

The lifts of an arc between boundary points of a surface to the universal cover run from one cusp to
another. Two arcs have the same class exactly when their pairs of cusps differ by a deck
transformation, and every pair occurs.

## Main definitions

* `StatementNotions.OpenModuli.Joins`: the pairs of cusps of a class of arcs.

## Main results

* `StatementNotions.OpenModuli.IsCuspedCover.mk_eq_mk_iff`
* `StatementNotions.OpenModuli.IsCuspedCover.existsUnique_joins`
-/

open Filter Topology Set FareySet Manifold
open scoped unitInterval ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {S W E X G C : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  [MulAction G X] {P : Set W} {p : E → {x : W // x ∉ P}} {q : X → W} {e : E → X} {j : S → W}
  {cusp : C → Filter E} {k : X → C}

/-- The arcs of the class `A` have lifts from the cusp `x` to the cusp `y`. -/
def Joins (q : X → W) (j : S → W) (k : X → C) (A : ArcClass ((𝓡∂ 2).boundary S)) (x y : C) : Prop :=
  ∃ (γ : Arcs ((𝓡∂ 2).boundary S)) (f : C(I, X)), .mk γ = A ∧ (∀ t, q (f t) = j (γ.1 t)) ∧
    k (f 0) = x ∧ k (f 1) = y

/-- The pairs of different cusps that are joined by arcs of the classes in `A`. -/
def chords (q : X → W) (j : S → W) (k : X → C) (A : Set (ArcClass ((𝓡∂ 2).boundary S))) :
    Set (Sym2 C) :=
  {s | ∃ x y, s = s(x, y) ∧ x ≠ y ∧ ∃ a ∈ A, Joins q j k a x y}

variable (C) in
/-- The pairs of neighbours. -/
def sides [CircularOrder C] : Set (Sym2 C) :=
  {s | ∃ x y, s = s(x, y) ∧ x ≠ y ∧ ∀ z, ¬ sbtw x z y}

omit [TopologicalSpace W] in
/-- The reversed arcs join the cusps in the other order. -/
theorem joins_reverse {A : ArcClass ((𝓡∂ 2).boundary S)} {x y : C} :
    Joins q j k A.reverse x y ↔ Joins q j k A y x := by
  have key : ∀ {A : ArcClass ((𝓡∂ 2).boundary S)} {x y : C}, Joins q j k A x y →
      Joins q j k A.reverse y x := by
    rintro _ _ _ ⟨γ, f, rfl, hf, rfl, rfl⟩
    exact ⟨ArcClass.reversePath γ, f.comp ⟨σ, unitInterval.continuous_symm⟩, rfl, fun t => hf _,
      by simp, by simp⟩
  exact ⟨fun h => by simpa [ArcClass.reverse_reverse] using key h, key⟩

omit [TopologicalSpace W] in
/-- The pairs of the arcs of a family of strips. -/
theorem mem_chords_arcClasses {ι : Type*} {κ : ι → Strip S} {x y : C} :
    s(x, y) ∈ chords q j k (arcClasses κ) ↔
      x ≠ y ∧ ∃ i, Joins q j k (.mk (κ i).arc) x y ∨ Joins q j k (.mk (κ i).arc) y x := by
  constructor
  · rintro ⟨u, v, huv, hne, a, ha, hj⟩
    obtain ⟨i, rfl | rfl⟩ := mem_iUnion.1 ha
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 huv
      exacts [⟨hne, i, .inl hj⟩, ⟨hne.symm, i, .inr hj⟩]
    · rw [joins_reverse] at hj
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 huv
      exacts [⟨hne, i, .inr hj⟩, ⟨hne.symm, i, .inl hj⟩]
  · rintro ⟨hne, i, h | h⟩
    · exact ⟨x, y, rfl, hne, _, mem_iUnion.2 ⟨i, .inl rfl⟩, h⟩
    · exact ⟨x, y, rfl, hne, _, mem_iUnion.2 ⟨i, .inr rfl⟩, joins_reverse.2 h⟩

omit [TopologicalSpace W] in
/-- The middle line of a lift of a strip lifts the arc of the strip. -/
theorem StripLift.apply_zero {ι : Type*} {κ : ι → Strip S} {δ : I} (l : StripLift q j κ δ) (t : I) :
    q (l.2.1 (0, (t : ℝ))) = j ((κ l.1).arc.1 t) := by
  rw [l.2.2, StripLift.arc_projIcc, projIcc_val]

omit [TopologicalSpace W] in
/-- The ends of a lift of a strip are cusps joined by its arc. -/
theorem StripLift.joins {ι : Type*} {κ : ι → Strip S} {δ : I} (l : StripLift q j κ δ) :
    Joins q j k (.mk (κ l.1).arc) (k (l.2.1 (0, 0))) (k (l.2.1 (0, 1))) :=
  ⟨_, ⟨fun t => l.2.1 (0, (t : ℝ)), by fun_prop⟩, rfl, l.apply_zero, rfl, rfl⟩

namespace IsCuspedCover

variable [CircularOrder C] [MulAction G C] [SimplyConnectedSpace E] {ι' : Type*}
  (h : IsCuspedCover (G := G) p q e j cusp k) (T : IdealTriangulation G p cusp ι')

include h T

/-- Arcs of one class have the same pairs of cusps. -/
theorem exists_smul_eq_of_mk_eq_mk {γ γ' : Arcs P} {f f' : C(I, X)} (hf : ∀ t, q (f t) = γ.1 t)
    (hf' : ∀ t, q (f' t) = γ'.1 t) (hγ : (.mk γ : ArcClass P) = .mk γ') :
    ∃ g : G, g • k (f 0) = k (f' 0) ∧ g • k (f 1) = k (f' 1) := by
  have hqc := h.isQuotientCoveringMap.isCoveringMap
  have hX := h.isQuotientCoveringMap.toContinuousConstSMul
  obtain ⟨Γ⟩ : Joined γ γ' := Quotient.exact hγ
  let H : C(I × I, W) := ⟨fun z => (Γ z.1).1 z.2, by fun_prop⟩
  let L := hqc.liftHomotopy H f fun t => by simp [H, hf]
  have hL0 : ∀ t, L (0, t) = f t := fun t => hqc.liftHomotopy_zero _ _ _ _
  have hL : ∀ s t, q (L (s, t)) = (Γ s).1 t := fun s t =>
    congrFun (hqc.liftHomotopy_lifts _ _ _) (s, t)
  have hL1 : ∀ t, q (L (1, t)) = γ'.1 t := fun t => by rw [hL, Γ.target]
  obtain ⟨g, hg⟩ := h.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1
    ((hf' 0).trans (hL1 0).symm)
  have hg' : ∀ t, f' t = g • L (1, t) := fun t => by
    refine (congrFun (hqc.eq_of_comp_eq (g₁ := fun t => g • L (1, t)) (g₂ := f') (by fun_prop)
      f'.continuous (funext fun t => ?_) 0 hg) t).symm
    simp only [Function.comp_apply, hf', ← hL1]
    exact h.isQuotientCoveringMap.map_smul g
  have key : ∀ t, (∀ s, (Γ s).1 t ∈ P) → g • k (f t) = k (f' t) := fun t ht => by
    have h1 : ∀ s, q (L (s, t)) ∈ P := fun s => hL s t ▸ ht s
    rw [hg', h.cusp_smul T g (h1 1), ← hL0]
    refine congrArg _ ((h.eq_iff _ _ (h1 0) (h1 1)).2 ⟨⟨⟨fun s => L (s, t), by fun_prop⟩, rfl, rfl⟩,
      h1⟩)
  exact ⟨g, key 0 fun s => (Γ s).2.1, key 1 fun s => (Γ s).2.2⟩

/-- Arcs with the same pairs of cusps have the same class. -/
theorem mk_eq_mk_of_smul_eq [SimplyConnectedSpace X] {γ γ' : Arcs P} {f f' : C(I, X)}
    (hf : ∀ t, q (f t) = γ.1 t) (hf' : ∀ t, q (f' t) = γ'.1 t) {g : G} (h0 : g • k (f 0) = k (f' 0))
    (h1 : g • k (f 1) = k (f' 1)) : (.mk γ : ArcClass P) = .mk γ' := by
  have hqc := h.isQuotientCoveringMap.isCoveringMap
  have hX := h.isQuotientCoveringMap.toContinuousConstSMul
  have hf0 : ∀ t, γ.1 t ∈ P → q (f t) ∈ P := fun t ht => hf t ▸ ht
  have hf0' : ∀ t, γ'.1 t ∈ P → q (f' t) ∈ P := fun t ht => hf' t ▸ ht
  have hg : ∀ t, q (g • f t) = q (f t) := fun t => h.isQuotientCoveringMap.map_smul g
  let F : Arcs (q ⁻¹' P) := ⟨⟨fun t => g • f t, by fun_prop⟩, by
    simpa [hg] using hf0 0 γ.2.1, by simpa [hg] using hf0 1 γ.2.2⟩
  let F' : Arcs (q ⁻¹' P) := ⟨f', hf0' 0 γ'.2.1, hf0' 1 γ'.2.2⟩
  have key : ∀ t, γ.1 t ∈ P → γ'.1 t ∈ P → g • k (f t) = k (f' t) →
      JoinedIn (q ⁻¹' P) (F.1 t) (F'.1 t) := fun t ht ht' hk => by
    rw [← h.cusp_smul T g (hf0 t ht)] at hk
    exact (h.eq_iff _ _ ((hg t).symm ▸ hf0 t ht) (hf0' t ht')).1 hk
  have h2 := congrArg (ArcClass.map ⟨q, hqc.continuous⟩ (mapsTo_preimage q P))
    (ArcClass.mk_eq_mk_of_joinedIn (key 0 γ.2.1 γ'.2.1 h0) (key 1 γ.2.2 γ'.2.2 h1))
  simp only [ArcClass.map_mk] at h2
  convert! h2 using 2
  · exact Subtype.ext (ContinuousMap.ext fun t => (hf t).symm.trans (hg t).symm)
  · exact Subtype.ext (ContinuousMap.ext fun t => (hf' t).symm)

omit [CircularOrder C] [MulAction G C] [SimplyConnectedSpace E] T in
/-- The arcs of `S` are arcs of `W`. -/
def arcMap (γ : Arcs ((𝓡∂ 2).boundary S)) : Arcs P :=
  ⟨⟨fun t => j (γ.1 t), h.isOpenEmbedding_surface.continuous.comp γ.1.continuous⟩,
    (h.mem_iff _).2 γ.2.1, (h.mem_iff _).2 γ.2.2⟩

/-- The pairs of cusps of an arc. -/
theorem joins_mk_iff [SimplyConnectedSpace X] {γ : Arcs ((𝓡∂ 2).boundary S)} {f : C(I, X)}
    (hf : ∀ t, q (f t) = j (γ.1 t)) {x y : C} :
    Joins q j k (.mk γ) x y ↔ ∃ g : G, g • k (f 0) = x ∧ g • k (f 1) = y := by
  have hX := h.isQuotientCoveringMap.toContinuousConstSMul
  constructor
  · rintro ⟨γ', f', hγ, hf', rfl, rfl⟩
    exact h.exists_smul_eq_of_mk_eq_mk T (γ := h.arcMap γ) (γ' := h.arcMap γ') hf hf'
      (congrArg (ArcClass.map ⟨j, h.isOpenEmbedding_surface.continuous⟩ fun x hx =>
        (h.mem_iff x).2 hx) hγ.symm)
  · rintro ⟨g, rfl, rfl⟩
    refine ⟨γ, ⟨fun t => g • f t, by fun_prop⟩, rfl, fun t => ?_, ?_, ?_⟩
    · rw [← hf]
      exact h.isQuotientCoveringMap.map_smul g
    · exact h.cusp_smul T g (by rw [hf, h.mem_iff]; exact γ.2.1)
    · exact h.cusp_smul T g (by rw [hf, h.mem_iff]; exact γ.2.2)

/-- The pairs of cusps of a class of arcs are translates of each other. -/
theorem exists_smul_eq_of_joins [SimplyConnectedSpace X] {A : ArcClass ((𝓡∂ 2).boundary S)}
    {x y x' y' : C} (hA : Joins q j k A x y) (hA' : Joins q j k A x' y') :
    ∃ g : G, g • x = x' ∧ g • y = y' := by
  obtain ⟨γ, f, rfl, hf, rfl, rfl⟩ := hA
  exact (h.joins_mk_iff T hf).1 hA'

/-- **Every pair of cusps belongs to one class of arcs.** -/
theorem existsUnique_joins [SimplyConnectedSpace X] (x y : C) : ∃! A, Joins q j k A x y := by
  have hqc := h.isQuotientCoveringMap.isCoveringMap
  obtain ⟨a, s, hs, ha, rfl⟩ := h.exists_eq x
  obtain ⟨b, t, ht, hb, rfl⟩ := h.exists_eq y
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨f⟩ := PathConnectedSpace.joined a b
    let γ : Arcs P := ⟨⟨fun t => q (f t), hqc.continuous.comp f.continuous⟩, by
      simpa [ha, h.mem_iff] using hs, by simpa [hb, h.mem_iff] using ht⟩
    obtain ⟨A, hA⟩ := h.bijective_map.2 (.mk γ)
    obtain ⟨γ', rfl⟩ := ZerothHomotopy.mk_surjective A
    obtain ⟨z, hz⟩ := h.isQuotientCoveringMap.surjective (j (γ'.1 0))
    obtain ⟨f', hf', -⟩ := hqc.exists_path_lifts (h.arcMap γ').1 z hz.symm
    obtain ⟨g, h0, h1⟩ := h.exists_smul_eq_of_mk_eq_mk T (γ := h.arcMap γ') (f' := f)
      (congrFun hf') (fun t => rfl) hA
    refine ⟨.mk γ', (h.joins_mk_iff T (congrFun hf')).2 ⟨g, ?_, ?_⟩⟩
    · simpa using h0
    · simpa using h1
  · rintro _ _ ⟨γ, f, rfl, hf, h0, h1⟩ ⟨γ', f', rfl, hf', h0', h1'⟩
    refine h.bijective_map.1 (h.mk_eq_mk_of_smul_eq T (γ := h.arcMap γ) (γ' := h.arcMap γ') hf hf'
      (g := 1) ?_ ?_)
    · rw [one_smul, h0, h0']
    · rw [one_smul, h1, h1']

omit [CircularOrder C] [MulAction G C] [SimplyConnectedSpace E] T in
/-- Every class of arcs joins two cusps. -/
theorem exists_joins (A : ArcClass ((𝓡∂ 2).boundary S)) : ∃ x y, Joins q j k A x y := by
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective A
  obtain ⟨z, hz⟩ := h.isQuotientCoveringMap.surjective (j (γ.1 0))
  obtain ⟨f, hf, -⟩ := h.isQuotientCoveringMap.isCoveringMap.exists_path_lifts (h.arcMap γ).1 z
    hz.symm
  exact ⟨_, _, γ, f, rfl, congrFun hf, rfl, rfl⟩

/-- The constant arcs join the cusps with themselves. -/
theorem mem_constantArcs_iff [SimplyConnectedSpace X] {A : ArcClass ((𝓡∂ 2).boundary S)} :
    A ∈ constantArcs ((𝓡∂ 2).boundary S) ↔ ∃ x, Joins q j k A x x := by
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨z, hz⟩ := h.isQuotientCoveringMap.surjective (j b)
    exact ⟨k z, _, .const I z, rfl, fun _ => hz, rfl, rfl⟩
  · rintro ⟨x, hx⟩
    obtain ⟨z, s, hs, hz, rfl⟩ := h.exists_eq x
    exact ⟨⟨s, hs⟩, (h.existsUnique_joins T (k z) (k z)).unique
      ⟨_, .const I z, rfl, fun _ => hz, rfl, rfl⟩ hx⟩

/-- A set of classes is determined by its chords if it contains the constant arcs and the reversed
arcs. -/
theorem chords_subset_iff [SimplyConnectedSpace X] {A A' : Set (ArcClass ((𝓡∂ 2).boundary S))}
    (hA : constantArcs _ ⊆ A') (hr : ∀ a ∈ A', a.reverse ∈ A') :
    chords q j k A ⊆ chords q j k A' ↔ A ⊆ A' := by
  refine ⟨fun hs a ha => ?_, fun hs _ ⟨x, y, e, hne, a, ha, hj⟩ => ⟨x, y, e, hne, a, hs ha, hj⟩⟩
  obtain ⟨x, y, hj⟩ := h.exists_joins a
  by_cases hxy : x = y
  · exact hA ((h.mem_constantArcs_iff T).2 ⟨x, by rwa [← hxy] at hj⟩)
  obtain ⟨u, v, e, -, a', ha', hj'⟩ := hs ⟨x, y, rfl, hxy, a, ha, hj⟩
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 e
  · rwa [(h.existsUnique_joins T x y).unique hj hj']
  · rw [(h.existsUnique_joins T x y).unique hj (joins_reverse.2 hj')]
    exact hr a' ha'

section Strips

variable [SimplyConnectedSpace X] {ι : Type*} {κ : ι → Strip S} {δ : I} {x y : C}

/-- The cusps joined by the arc of a strip are the ends of a lift of the strip. -/
theorem exists_stripLift_of_joins {i : ι} (hi : Joins q j k (.mk (κ i).arc) x y) :
    ∃ l : StripLift q j κ δ, l.1 = i ∧ k (l.2.1 (0, 0)) = x ∧ k (l.2.1 (0, 1)) = y := by
  obtain ⟨z, hz⟩ := h.isQuotientCoveringMap.surjective (j ((κ i).toFun (stripPoint δ (0, 0))))
  obtain ⟨l, rfl, -⟩ := h.exists_stripLift i hz
  obtain ⟨g, rfl, rfl⟩ :=
    (h.joins_mk_iff T (f := ⟨fun t => l.2.1 (0, (t : ℝ)), by fun_prop⟩) l.apply_zero).1 hi
  exact h.exists_smul_stripLift T g l

/-- The pairs of ends of the lifts of strips are the chords of their arcs. -/
theorem wallPairs_eq (κ : ι → Strip S) (δ : I) :
    wallPairs (fun l : StripLift q j κ δ => k (l.2.1 (0, 0))) (fun l => k (l.2.1 (0, 1))) =
      chords q j k (arcClasses κ) ∪ sides C := by
  ext s
  induction s using Sym2.ind with
  | _ x y =>
    rw [mem_union, mem_chords_arcClasses]
    constructor
    · rintro ⟨u, v, huv, hne, ⟨l, h1⟩ | h1⟩
      · refine Or.inl ⟨fun e => hne ?_, l.1, ?_⟩
        · subst e
          obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 huv <;> rfl
        · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 (h1.trans huv.symm)
          exacts [.inl l.joins, .inr l.joins]
      · exact Or.inr ⟨u, v, huv, hne, h1⟩
    · rintro (⟨hne, i, h1 | h1⟩ | ⟨u, v, huv, hne, h1⟩)
      · obtain ⟨l, -, h2, h3⟩ := h.exists_stripLift_of_joins T (δ := δ) h1
        exact ⟨x, y, rfl, hne, Or.inl ⟨l, congrArg₂ _ h2 h3⟩⟩
      · obtain ⟨l, -, h2, h3⟩ := h.exists_stripLift_of_joins T (δ := δ) h1
        exact ⟨x, y, rfl, hne, Or.inl ⟨l, (congrArg₂ _ h2 h3).trans Sym2.eq_swap⟩⟩
      · exact ⟨u, v, huv, hne, Or.inr h1⟩

end Strips

end IsCuspedCover

end StatementNotions.OpenModuli
