/-
The skew-adjacency matrix counts the ends of arcs that are immediately clockwise of each other.
-/
import Canon.Lemmas.RefinedNotions.Surface.CornerAngle
import Canon.Lemmas.Skein.EdgeClass.SideCurve
import Canon.Lemmas.Surface.HalfEdge
import Canon.Skein.Muller.Cluster
import Canon.Surface.IdealTriangulation.SkewAdjacency

/-!
# The skew-adjacency matrix of Muller, from the ends of the arcs

Muller reads the skew-adjacency matrix of a triangulation off the arcs and the orientation of the
surface: it counts, with signs, the pairs of ends of arcs of which one is immediately clockwise of
the other at a marked point.  `Surface.IdealTriangulation.skewAdjacency` counts corners of
triangles.  For a triangulation of an oriented marked surface the two counts agree: the ends at a
marked point are separated by the corners of the triangles there.

## Main results

* `RefinedNotions.exists_isImmediatelyClockwise_iff`: one end is immediately clockwise of another
  exactly when they are the two ends at a corner of a triangle;
* `RefinedNotions.skewAdjacency_eq_sum_isImmediatelyClockwise`: the skew-adjacency matrix is the signed
  count of the ends that are immediately clockwise of each other.
-/

open Set Filter Topology Relation
open scoped Manifold ContDiff

namespace RefinedNotions

open Surface Skein Skein.MullerSkein Skein.MullerSkein.IsQuantumBracelet

/-- **Neighbours in a chain.**  The corners `c` of a chain with the successor relation `r` separate
ends: the end `s c` before the corner and the end `e c` after it.  Then one end is the next one
after another exactly when they are the two ends at a corner. -/
theorem next_iff_exists_corner {C X : Type*} {r : C → C → Prop} {s e : C → X} {lt : X → X → Prop}
    (hasymm : ∀ x y, lt x y → ¬ lt y x) (hse : ∀ c d, ReflTransGen r c d → lt (s c) (e d))
    (hnext : ∀ c d, r c d → s d = e c) (hsurj : ∀ x, ∃ c, x = s c ∨ x = e c)
    (htotal : ∀ c d x y, x = s c ∨ x = e c → y = s d ∨ y = e d → lt x y →
      ReflTransGen r c d ∨ ReflTransGen r d c) (x y : X) :
    (lt x y ∧ ∀ w, ¬ (lt x w ∧ lt w y)) ↔ ∃ c, x = s c ∧ y = e c := by
  have hirr : ∀ x, ¬ lt x x := fun x h => hasymm x x h h
  have hss : ∀ {c d}, TransGen r c d → lt (s c) (s d) := fun {c d} h => by
    obtain ⟨d', h1, h2⟩ := TransGen.tail'_iff.1 h
    rw [hnext _ _ h2]
    exact hse _ _ h1
  have hee : ∀ {c d}, TransGen r c d → lt (e c) (e d) := fun {c d} h => by
    obtain ⟨c', h1, h2⟩ := TransGen.head'_iff.1 h
    rw [← hnext _ _ h1]
    exact hse _ _ h2
  have hes : ∀ {c d}, TransGen r c d → e c = s d ∨ lt (e c) (s d) := fun {c d} h => by
    obtain ⟨c', h1, h2⟩ := TransGen.head'_iff.1 h
    rw [← hnext _ _ h1]
    rcases reflTransGen_iff_eq_or_transGen.1 h2 with rfl | h3
    · exact Or.inl rfl
    · exact Or.inr (hss h3)
  have hcmp : ∀ {c d x y}, x = s c ∨ x = e c → y = s d ∨ y = e d → lt x y →
      c = d ∨ TransGen r c d ∨ TransGen r d c := fun {c d x y} hx hy h => by
    rcases htotal c d x y hx hy h with h1 | h1 <;>
      rcases reflTransGen_iff_eq_or_transGen.1 h1 with h2 | h2
    exacts [Or.inl h2.symm, Or.inr (Or.inl h2), Or.inl h2, Or.inr (Or.inr h2)]
  constructor
  · rintro ⟨hxy, hno⟩
    have key : ∀ c, x = s c → ∃ c, x = s c ∧ y = e c := by
      rintro c rfl
      refine ⟨c, rfl, ?_⟩
      obtain ⟨d, hd⟩ := hsurj y
      rcases hcmp (Or.inl rfl) hd hxy with rfl | h3 | h3
      · exact hd.resolve_left fun h => hirr _ (h ▸ hxy)
      · rcases hd with rfl | rfl
        · exact (hes h3).elim Eq.symm fun h4 => absurd ⟨hse c c .refl, h4⟩ (hno (e c))
        · exact absurd ⟨hse c c .refl, hee h3⟩ (hno (e c))
      · rcases hd with rfl | rfl
        · exact absurd (hss h3) (hasymm _ _ hxy)
        · exact (hes h3).elim (fun h4 => absurd (h4 ▸ hxy) (hirr _)) fun h4 =>
            absurd h4 (hasymm _ _ hxy)
    obtain ⟨c, rfl | rfl⟩ := hsurj x
    · exact key c rfl
    · obtain ⟨d, hd⟩ := hsurj y
      rcases hcmp (Or.inr rfl) hd hxy with rfl | h3 | h3
      · rcases hd with rfl | rfl
        exacts [absurd (hse c c .refl) (hasymm _ _ hxy), absurd hxy (hirr _)]
      · obtain ⟨c', h1, -⟩ := TransGen.head'_iff.1 h3
        exact key c' (hnext _ _ h1).symm
      · rcases hd with rfl | rfl
        exacts [absurd (hse _ _ h3.to_reflTransGen) (hasymm _ _ hxy),
          absurd (hee h3) (hasymm _ _ hxy)]
  · rintro ⟨c, rfl, rfl⟩
    refine ⟨hse c c ReflTransGen.refl, fun w ⟨h1, h2⟩ => ?_⟩
    obtain ⟨d, hd⟩ := hsurj w
    rcases hcmp (Or.inl rfl) hd h1 with rfl | h3 | h3
    · rcases hd with rfl | rfl
      exacts [hirr _ h1, hirr _ h2]
    · rcases hd with rfl | rfl
      · rcases hes h3 with h4 | h4
        exacts [hirr _ (h4 ▸ h2), hasymm _ _ h2 h4]
      · exact hasymm _ _ h2 (hee h3)
    · rcases hd with rfl | rfl
      · exact hasymm _ _ h1 (hss h3)
      · rcases hes h3 with h4 | h4
        exacts [hirr _ (h4 ▸ h1), hasymm _ _ h1 h4]

variable {F E : Type*} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {U : TopologicalSpace.Opens S} {T : IdealTriangulation U F E}
  {o : Manifold.Orientation (𝓡∂ 2) S} {p : S}

/-- The curve `γ` over `[0, 1]` *parametrises the edge* `e` of the triangulation as an arc of the
surface: it is smooth up to its two ends, where its velocity is not zero, and on `(0, 1)` it passes
exactly once through every point of the edge, and through no other point. -/
structure IsEdgeArc (T : IdealTriangulation U F E) (e : E) (γ : ℝ → S) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1)
  mfderivWithin_zero : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) 0 ≠ 0
  mfderivWithin_one : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) 1 ≠ 0
  injOn : InjOn γ (Ioo 0 1)
  image_eq : γ '' Ioo 0 1 = Subtype.val '' T.edgeSet e

/-- The end `x` of one of the arcs `γ` lies *clockwise* of the end `y`: they are at one point, and
there the first is clockwise to the second for the orientation of the surface.  The ends of the arc
`γ i` are `(i, false)`, at its start, and `(i, true)`, at its end. -/
def IsClockwise (o : Manifold.Orientation (𝓡∂ 2) S) (γ : E → ℝ → S) (x y : E × Bool) : Prop :=
  endGerm (γ x.1) x.2 0 = endGerm (γ y.1) y.2 0 ∧
    crossingPairing.IsClockwiseEnd o (endGerm (γ x.1) x.2 0) (endGerm (γ x.1) x.2)
      (endGerm (γ y.1) y.2)

/-- The end `x` of one of the arcs `γ` is *immediately clockwise* of the end `y`: it lies clockwise
of `y`, and no end of one of the arcs lies between them. -/
def IsImmediatelyClockwise (o : Manifold.Orientation (𝓡∂ 2) S) (γ : E → ℝ → S)
    (x y : E × Bool) : Prop :=
  IsClockwise o γ x y ∧ ∀ w, ¬ (IsClockwise o γ x w ∧ IsClockwise o γ w y)

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- An arc starts at the marked point at the corner at which it starts. -/
theorem RunsAlong.tendsto {f : F} {k : Fin 3} {b : Bool} {g : ℝ → S} (h : RunsAlong T f k b g)
    (hlim : Tendsto (fun x : idealTriangle => (T.faceMap f x : S))
      (comap (fun x : idealTriangle => (x : Fin 3 → ℝ) (if b then k + 1 else k)) (𝓝 1)) (𝓝 p)) :
    Tendsto g (𝓝[>] 0) (𝓝 p) := by
  intro V hV
  obtain ⟨η, hη, hsub⟩ := (hasBasis_comap_apply_idealTriangle _).tendsto_left_iff.1 hlim V hV
  show ∀ᶠ s in 𝓝[>] (0 : ℝ), g s ∈ V
  filter_upwards [h.eventually_exists hη] with s ⟨x, _, hx, e⟩
  exact e ▸ hsub hx

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Both ends of an arc are immersed curves. -/
theorem IsEdgeArc.endGerm {e : E} {γ : ℝ → S} (h : IsEdgeArc T e γ) (b : Bool) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (endGerm γ b) (Icc 0 1) ∧
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (endGerm γ b) (Icc 0 1) 0 ≠ 0 := by
  cases b
  · exact ⟨h.smooth, h.mfderivWithin_zero⟩
  · have h1 : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => 1 - s) (Icc 0 1) :=
      (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn
    have h4 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (IsQuantumBracelet.endGerm γ true) (Icc 0 1) :=
      h.smooth.comp h2 h1
    refine ⟨h4, fun h3 => h.mfderivWithin_one ?_⟩
    have e1 : IsQuantumBracelet.endGerm γ true ∘ (fun s => 1 - s) = γ := by
      ext s
      simp [IsQuantumBracelet.endGerm]
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have h5 := mfderivWithin_comp_of_eq (x := (1 : ℝ)) (y := (0 : ℝ))
      ((h4 0 h01).mdifferentiableWithinAt (by simp)) ((h2 1 h11).mdifferentiableWithinAt (by simp))
      h1 (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one 1 h11))
      (sub_self 1)
    rw [e1] at h5
    exact h5.trans ((congrArg (fun L => ContinuousLinearMap.comp L _) h3).trans
      (ContinuousLinearMap.zero_comp _))

/-- **The ends of arcs and the corners of triangles.**  In a triangulation of an oriented marked
surface, one end of an arc is immediately clockwise of another one exactly when there is a triangle
with a corner at which the first runs along the side that starts there and the second along the side
that ends there. -/
theorem exists_isImmediatelyClockwise_iff (hT : IsTriangulation o T) (hfin : ((U : Set S)ᶜ).Finite)
    {γ : E → ℝ → S} (hγ : ∀ e, IsEdgeArc T e (γ e)) :
    ∃ s e : F × Fin 3 → E × Bool, (∀ c, (s c).1 = T.side c.1 c.2) ∧
      (∀ c, (e c).1 = T.side c.1 (c.2 + 2)) ∧ Function.Injective s ∧
      ∀ x y, IsImmediatelyClockwise o γ x y ↔ ∃ c, x = s c ∧ y = e c := by
  obtain ⟨-, hbd, hvert, ⟨o', ho, hs⟩, -, hT2, hcpt⟩ := hT
  obtain ⟨P, hPU, hPeq, hPlim⟩ := T.exists_vertexPoint hfin
  have hrun : ∀ (f : F) (k : Fin 3), ∃ b₀, ∀ b,
      RunsAlong T f k (xor b₀ b) (endGerm (γ (T.side f k)) b) := fun f k =>
    exists_runsAlong ((hγ _).smooth.continuousOn.mono Ioo_subset_Icc_self) (hγ _).injOn
      (hγ _).image_eq
  choose b₀ hb₀ using hrun
  set s : F × Fin 3 → E × Bool := fun c => (T.side c.1 c.2, b₀ c.1 c.2) with hsdef
  set e : F × Fin 3 → E × Bool := fun c => (T.side c.1 (c.2 + 2), !b₀ c.1 (c.2 + 2)) with hedef
  have hsr : ∀ c, RunsAlong T c.1 c.2 false (endGerm (γ (s c).1) (s c).2) := fun c => by
    simpa using hb₀ c.1 c.2 (b₀ c.1 c.2)
  have her : ∀ c, RunsAlong T c.1 (c.2 + 2) true (endGerm (γ (e c).1) (e c).2) := fun c => by
    simpa using hb₀ c.1 (c.2 + 2) (!b₀ c.1 (c.2 + 2))
  have hsinj : Function.Injective s := fun c d h => by
    by_contra hne
    have h1 := (hsr c).opposite (f' := d.1) (l := d.2) hne (congrArg Prod.fst h)
    rw [h] at h1
    exact absurd (h1.unique (hsr d)) (by simp)
  have hpt : ∀ (x : E × Bool) (f : F) (k : Fin 3) (b : Bool),
      RunsAlong T f k b (endGerm (γ x.1) x.2) →
        endGerm (γ x.1) x.2 0 = P (f, if b then k + 1 else k) := fun x f k b h => by
    have h1 := ((hγ x.1).endGerm x.2).1.continuousOn 0 (left_mem_Icc.2 zero_le_one)
    rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at h1
    exact tendsto_nhds_unique (h1.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
      (h.tendsto (hPlim (f, if b then k + 1 else k)))
  have e1 (k : Fin 3) : k + 2 + 1 = k := by
    rw [add_assoc]
    exact add_zero _
  have hspt : ∀ c, endGerm (γ (s c).1) (s c).2 0 = P c := fun c => hpt _ _ _ _ (hsr c)
  have hept : ∀ c, endGerm (γ (e c).1) (e c).2 0 = P c := fun c => by
    simpa only [if_true, e1] using hpt _ _ _ _ (her c)
  have hsurj : ∀ x, ∃ c, x = s c ∨ x = e c := by
    rintro ⟨i, b⟩
    obtain ⟨f, k, rfl⟩ := T.side_surjective i
    by_cases h : b = b₀ f k
    · exact ⟨(f, k), Or.inl (by rw [h])⟩
    · have e2 : k + 1 + 2 = k := by rw [add_assoc]; exact add_zero _
      exact ⟨(f, k + 1), Or.inr (by simp only [hedef, e2, Bool.eq_not.2 h])⟩
  have hxpt : ∀ c x, x = s c ∨ x = e c → endGerm (γ x.1) x.2 0 = P c := by
    rintro c x (rfl | rfl)
    exacts [hspt c, hept c]
  have hangle : ∀ c, ∃ G : E × Bool → ℝ → ℝ,
      (∀ x y, endGerm (γ x.1) x.2 0 = P c → endGerm (γ y.1) y.2 0 = P c →
        (crossingPairing.IsClockwiseEnd o (P c) (endGerm (γ x.1) x.2) (endGerm (γ y.1) y.2) ↔
          ∀ᶠ r in 𝓝[>] (0 : ℝ), G x r < G y r)) ∧
      ∀ d, ReflTransGen (fun p q => CornerGlued T.side q p) c d →
        ∀ᶠ r in 𝓝[>] (0 : ℝ), G (s c) r < G (e d) r := by
    intro c
    obtain ⟨ψ, hψ, h0, -, hW, δ, ε, hδ, hε, hchart⟩ :=
      exists_isOrientedHalfDisc_extChartAt o (hbd (hPU c)) univ_mem
    obtain ⟨z, hz, hzψ, hzW⟩ := hψ.exists_coord
    have hG : ∀ x : E × Bool, ∃ G : ℝ → ℝ, endGerm (γ x.1) x.2 0 = P c →
        ∃ w, HasAngle ψ z (endGerm (γ x.1) x.2) G w := fun x => by
      by_cases hx : endGerm (γ x.1) x.2 0 = P c
      · obtain ⟨h1, h2⟩ := (hγ x.1).endGerm x.2
        obtain ⟨G, w, h⟩ := exists_hasAngle hψ h0 hW hz hzψ hzW h1 hx h2
        exact ⟨G, fun _ => ⟨w, h⟩⟩
      · exact ⟨0, fun h => absurd h hx⟩
    choose G hG using hG
    refine ⟨G, fun x y hx hy => ?_, fun d h => ?_⟩
    · obtain ⟨w, hw⟩ := hG x hx
      obtain ⟨w', hw'⟩ := hG y hy
      exact isClockwiseEnd_iff_eventually_lt hψ h0 hδ hε hchart hzψ hw hw'
    · have hlim : ∀ e : F × Fin 3, T.vertex e.1 e.2 = T.vertex c.1 c.2 →
          Tendsto (fun x : idealTriangle => (T.faceMap e.1 x : S))
            (comap (fun x : idealTriangle => (x : Fin 3 → ℝ) e.2) (𝓝 1)) (𝓝 (P c)) := fun e he =>
        (hPeq e c).2 he ▸ hPlim e
      have hcd : P d = P c := ((hPeq _ _).2 (T.vertex_eq_of_reflTransGen h)).symm
      obtain ⟨w, hw⟩ := hG _ (hspt c)
      obtain ⟨w', hw'⟩ := hG _ ((hept d).trans hcd)
      rcases reflTransGen_iff_eq_or_transGen.1 h with rfl | h1
      · exact eventually_lt_of_corner hψ h0 hW hz hzψ hzW (hPU _) (hvert _) hlim hs
          (fun q _ => ho q) hw hw' (hsr _) (her _)
      · refine eventually_lt_of_transGen hψ h0 hW hz hzψ hzW (hPU c) (hvert _) hlim hs
          (fun q _ => ho q) h1 hw hw' (hsr c) fun η hη => ?_
        exact ((her d).eventually_exists hη).mono fun s ⟨x, _, hx, e⟩ =>
          ⟨x, by simpa only [if_true, e1] using hx, e⟩
  refine ⟨s, e, fun c => rfl, fun c => rfl, hsinj, fun x y => ?_⟩
  refine next_iff_exists_corner (r := fun p q => CornerGlued T.side q p) (fun x y h h' => ?_)
    (fun c d h => ?_) (fun c d h => ?_) hsurj (fun c d x y hx hy h => ?_) x y
  · obtain ⟨c, hc⟩ := hsurj x
    have hx := hxpt c x hc
    have hy := h.1.symm.trans hx
    obtain ⟨G, hG, -⟩ := hangle c
    have h1 := (hG x y hx hy).1 (hx ▸ h.2)
    have h2 := (hG y x hy hx).1 (hy ▸ h'.2)
    obtain ⟨r, h3, h4⟩ := (h1.and h2).exists
    exact lt_asymm h3 h4
  · have hcd : P d = P c := ((hPeq _ _).2 (T.vertex_eq_of_reflTransGen h)).symm
    obtain ⟨G, hG, hG'⟩ := hangle c
    refine ⟨(hspt c).trans (hcd.symm.trans (hept d).symm), ?_⟩
    rw [hspt c]
    exact (hG _ _ (hspt c) ((hept d).trans hcd)).2 (hG' d h)
  · have h1 := (hsr d).opposite (f' := c.1) (l := c.2 + 2) h.1 h.2
    have h2 := hb₀ c.1 (c.2 + 2) (b₀ d.1 d.2)
    rw [← h.2] at h2
    have h3 := h1.unique h2
    refine Prod.ext h.2 ?_
    show b₀ d.1 d.2 = !b₀ c.1 (c.2 + 2)
    revert h3
    cases b₀ d.1 d.2 <;> cases b₀ c.1 (c.2 + 2) <;> simp
  · exact T.reflTransGen_cornerGlued_total
      ((hPeq _ _).1 ((hxpt c x hx).symm.trans (h.1.trans (hxpt d y hy))))

open Classical in
/-- **The skew-adjacency matrix of Muller.**  Let `T` be a triangulation of an oriented surface with
finitely many marked points, and `γ i` the arcs of `T`.  The entry of the skew-adjacency matrix at
the arcs `i` and `j` is the sum, over the pairs of an end of `i` and an end of `j`, of `1` when the
end of `j` is immediately clockwise of the end of `i`, of `-1` when the end of `i` is immediately
clockwise of the end of `j`, and of `0` otherwise. -/
theorem skewAdjacency_eq_sum_isImmediatelyClockwise [Fintype F] [DecidableEq E]
    (hT : IsTriangulation o T) (hfin : ((U : Set S)ᶜ).Finite) {γ : E → ℝ → S}
    (hγ : ∀ e, IsEdgeArc T e (γ e)) (i j : E) :
    T.skewAdjacency i j = ∑ b : Bool, ∑ b' : Bool,
      ((if IsImmediatelyClockwise o γ (j, b') (i, b) then 1 else 0) -
        (if IsImmediatelyClockwise o γ (i, b) (j, b') then 1 else 0)) := by
  obtain ⟨s, e, hs, he, hinj, h⟩ := exists_isImmediatelyClockwise_iff hT hfin hγ
  have key (i j : E) : ∑ b : Bool, ∑ b' : Bool,
      (if IsImmediatelyClockwise o γ (j, b') (i, b) then (1 : ℤ) else 0) =
        ∑ f, ∑ k : Fin 3, if T.side f k = i ∧ T.side f (k + 1) = j then (1 : ℤ) else 0 := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', Finset.sum_boole, Finset.sum_boole]
    congr 1
    have e1 (k : Fin 3) : k + 1 + 2 = k := by
      rw [add_assoc]
      exact add_zero _
    have e2 (k : Fin 3) : k + 2 + 1 = k := by
      rw [add_assoc]
      exact add_zero _
    refine (Finset.card_bij (fun q _ => ((e (q.1, q.2 + 1)).2, (s (q.1, q.2 + 1)).2))
      (fun q hq => ?_) (fun q hq q' hq' hqq => ?_) fun p hp => ?_).symm
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hq
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (h _ _).2 ⟨(q.1, q.2 + 1),
        Prod.ext ?_ rfl, Prod.ext ?_ rfl⟩⟩
      · rw [hs, ← h2]
      · rw [he, ← h1, e1]
    · have h1 : s (q.1, q.2 + 1) = s (q'.1, q'.2 + 1) := by
        refine Prod.ext ?_ (Prod.mk.inj hqq).2
        rw [hs, hs, (Finset.mem_filter.1 hq).2.2, (Finset.mem_filter.1 hq').2.2]
      have h2 := Prod.mk.inj (hinj h1)
      exact Prod.ext h2.1 (add_right_cancel h2.2)
    · obtain ⟨c, h1, h2⟩ := (h _ _).1 (Finset.mem_filter.1 hp).2
      refine ⟨(c.1, c.2 + 2), Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (he c).symm.trans (congrArg Prod.fst h2).symm, ?_⟩, ?_⟩
      · simp only [e2]
        exact (hs c).symm.trans (congrArg Prod.fst h1).symm
      · simp only [e2]
        rw [← h1, ← h2]
  rw [IdealTriangulation.skewAdjacency, Surface.skewAdjacency, Matrix.of_apply]
  simp only [Finset.sum_sub_distrib]
  rw [key i j, Finset.sum_comm (s := (Finset.univ : Finset Bool)), key j i]

end RefinedNotions
