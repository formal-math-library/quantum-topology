/-
Moves of numbered diagrams do not change which basepoints lie in one region.
-/
import Canon.Lemmas.Links5.Proofs.LinkDiagram.HandleslideRegions
import Canon.Lemmas.Links5.Proofs.LinkDiagram.Steps

/-!
# Regions and moves

Every move of numbered diagrams keeps the further points off the circles, and a further point stays
in the lower and in the upper region of its basepoints.

## Main definitions

* `Links5.KeepsRegions`: a map keeps the regions of a family of circles.
* `Links5.InRegion`: a further point lies in the region of a basepoint.

## Main results

* `Links5.regions_of_isMove`: moves keep the regions.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Links5

open FloerAnalysis FloerAnalysis.Link

section Families

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {n m : ℕ}
  {γ : Fin n → Circle → S} {γ' : Fin m → Circle → S'}

/-- The map `f` keeps the regions of a family of circles: it carries points off the circles of `γ`
to points off those of `γ'`, and two of them in one region to points in one region. -/
def KeepsRegions (γ : Fin n → Circle → S) (γ' : Fin m → Circle → S') (f : S → S') (A : Set S) :
    Prop :=
  ∀ x ∈ A, x ∉ ⋃ i, range (γ i) → f x ∉ ⋃ i, range (γ' i) ∧
    ∀ y ∈ A, y ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ x →
      f y ∈ connectedComponentIn (⋃ i, range (γ' i))ᶜ (f x)

omit [TopologicalSpace S] [TopologicalSpace S'] in
/-- A map which carries circles to circles carries their points to their points. -/
theorem iUnion_eq_of_range_eq {f : S → S'}
    (h : range (fun i => range (f ∘ γ i)) = range (range ∘ γ')) :
    f '' (⋃ i, range (γ i)) = ⋃ i, range (γ' i) := by
  rw [image_iUnion, ← sUnion_range, ← sUnion_range]
  simp only [← range_comp]
  exact congrArg sUnion h

/-- A homeomorphism which carries the circles to the circles keeps the regions. -/
theorem keepsRegions_of_homeomorph (f : S ≃ₜ S')
    (h : f '' (⋃ i, range (γ i)) = ⋃ i, range (γ' i)) (A : Set S) : KeepsRegions γ γ' f A := by
  intro x _ hx
  refine ⟨fun hfx => hx ?_, fun y _ hy => ?_⟩
  · rw [← h] at hfx
    obtain ⟨z, hz, hzx⟩ := hfx
    exact f.injective hzx ▸ hz
  · have := f.image_connectedComponentIn (s := (⋃ i, range (γ i))ᶜ) (mem_compl hx)
    rw [image_compl_eq f.bijective, h] at this
    exact this ▸ mem_image_of_mem f hy

/-- Maps which keep regions compose. -/
theorem KeepsRegions.comp {S'' : Type*} [TopologicalSpace S''] {k : ℕ} {γ'' : Fin k → Circle → S''}
    {f : S → S'} {g : S' → S''} {A : Set S} (hf : KeepsRegions γ γ' f A)
    (hg : KeepsRegions γ' γ'' g (f '' A)) : KeepsRegions γ γ'' (g ∘ f) A := fun x hx hx' =>
  ⟨(hg _ (mem_image_of_mem f hx) (hf x hx hx').1).1, fun y hy hyx =>
    (hg _ (mem_image_of_mem f hx) (hf x hx hx').1).2 _ (mem_image_of_mem f hy)
      ((hf x hx hx').2 y hy hyx)⟩

end Families

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n m : ℕ}
  {γ : Fin n → Circle → S} {γ' : Fin m → Circle → S} {A : Set S}

/-- The ends of an isotopy of circles have the same regions at the points which it avoids. -/
theorem keepsRegions_of_isotopy [CompactSpace S] (hA : IsClosed A)
    (h : IsSmoothCircleIsotopy A γ γ') : KeepsRegions γ γ' id A := by
  obtain ⟨D, -, -, -, hD, h1⟩ := BP.exists_diffeotopy_of_isSmoothCircleIsotopy hA isCompact_univ
    (subset_univ _) h
  have hk := keepsRegions_of_homeomorph (γ := γ) (γ' := γ') (D 1).toHomeomorph (by
    rw [image_iUnion, ← sUnion_range, ← sUnion_range]
    exact congrArg sUnion h1) A
  intro x hx hx'
  have h := hk x hx hx'
  have e : ∀ x ∈ A, (D 1).toHomeomorph x = x := fun x hx => hD 1 x hx
  rw [e x hx] at h
  exact ⟨h.1, fun y hy hyx => e y hy ▸ h.2 y hy hyx⟩

/-- A handleslide keeps the regions at the points which it avoids. -/
theorem keepsRegions_of_handleslide (hγ : ∀ i, Continuous (γ i))
    (hd : Pairwise fun i j => Disjoint (range (γ' i)) (range (γ' j)))
    (h : IsSmoothHandleslide A γ γ') : KeepsRegions γ γ' id A := by
  intro x hx hx'
  refine ⟨fun hx'' => ?_, fun y hy hyx =>
    mem_connectedComponentIn_of_handleslide hγ hd h hx hy hx' hyx⟩
  have := mem_connectedComponentIn_of_handleslide hγ hd h hx hx hx'
    (mem_connectedComponentIn hx')
  exact connectedComponentIn_subset _ _ this hx''

/-- A stabilisation keeps the regions off its point. -/
theorem keepsRegions_of_stabilisation {S' : Type*} [TopologicalSpace S'] {γ' : Fin m → Circle → S'}
    (hγ : ∀ i, Continuous (γ i)) (f : OpenPartialHomeomorph S S') {p : S} {a : Fin m}
    (hp : p ∉ ⋃ i, range (γ i)) (hf : f.source = {p}ᶜ) (ha : Disjoint f.target (range (γ' a)))
    (h : range (range ∘ γ') = insert (range (γ' a)) (range fun i => range (f ∘ γ i)))
    (hA : p ∉ A) : KeepsRegions γ γ' f A := by
  have := ChartedSpace.locallyConnectedSpace ℂ S
  have key : ∀ x, x ≠ p → x ∉ ⋃ i, range (γ i) → f x ∉ ⋃ i, range (γ' i) := by
    intro x hxp hx hfx
    have hxs : x ∈ f.source := hf ▸ hxp
    obtain ⟨j, hj⟩ := mem_iUnion.1 hfx
    have hj' : range (γ' j) ∈ range (range ∘ γ') := ⟨j, rfl⟩
    rw [h] at hj'
    rcases hj' with hj' | ⟨i, hi⟩
    · exact disjoint_left.1 ha (f.map_source hxs) (hj' ▸ hj)
    · rw [← hi] at hj
      obtain ⟨u, hu⟩ := hj
      refine hx (mem_iUnion.2 ⟨i, u, f.injOn ?_ hxs hu⟩)
      rw [hf]
      exact fun h' => hp (mem_iUnion.2 ⟨i, u, h'⟩)
  have hne : ∀ x ∈ A, x ≠ p := fun x hx h => hA (h ▸ hx)
  refine fun x hx hx' => ⟨key x (hne x hx) hx', fun y hy hyx => ?_⟩
  have hO : IsOpen (⋃ i, range (γ i))ᶜ :=
    (isClosed_iUnion_of_finite fun i => (isCompact_range (hγ i)).isClosed).isOpen_compl
  have hc : IsPreconnected (connectedComponentIn (⋃ i, range (γ i))ᶜ x \ {p}) :=
    Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by rw [Complex.rank_real_complex]; norm_num)
      hO.connectedComponentIn isPreconnected_connectedComponentIn
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_singleton p)
  refine (hc.image f (f.continuousOn.mono ?_)).subset_connectedComponentIn
    (mem_image_of_mem f ⟨mem_connectedComponentIn hx', hne x hx⟩) ?_
    (mem_image_of_mem f ⟨hyx, hne y hy⟩)
  · rw [hf]
    exact fun z hz => hz.2
  · rintro _ ⟨z, hz, rfl⟩
    exact key z hz.2 (connectedComponentIn_subset _ _ hz.1)

end Surface

section Numbered

variable {k : ℕ} {P Q : LinkPointed k}

/-- The further point `j` lies in the region of the basepoint `i` among those of the circles `γ`. -/
def InRegion (P : LinkPointed k) {d : ℕ} (γ : Fin d → Circle → P.D.Surface) (i j : Fin k) : Prop :=
  P.z j ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ (P.w i)

/-- The marked points of a numbered diagram. -/
def marked (P : LinkPointed k) : Set P.D.Surface := range P.D.w ∪ range P.z

/-- The basepoints are marked. -/
theorem w_mem_marked (P : LinkPointed k) (i : Fin k) : P.w i ∈ marked P :=
  Or.inl (P.range_w ▸ mem_range_self i)

/-- The further points are marked. -/
theorem z_mem_marked (P : LinkPointed k) (i : Fin k) : P.z i ∈ marked P := Or.inr (mem_range_self i)

/-- Matching maps carry the marked points to the marked points. -/
theorem image_marked {f : P.D.Surface → Q.D.Surface} (h : P.Matches Q f) :
    f '' marked P = marked Q := by
  rw [marked, image_union, h.image_range_w, h.image_range_z, marked]

/-- The basepoints are off the circles. -/
theorem w_notMem (P : LinkPointed k) (i : Fin k) :
    P.w i ∉ (⋃ i, range (P.D.lower i)) ∪ ⋃ j, range (P.D.upper j) := by
  obtain ⟨m, hm⟩ := P.range_w ▸ mem_range_self i
  exact hm ▸ P.D.w_notMem m

/-- A map which matches the basepoints and keeps the regions of a family keeps the relation between
basepoints and further points. -/
theorem KeepsRegions.inRegion {d d' : ℕ} {γ : Fin d → Circle → P.D.Surface}
    {γ' : Fin d' → Circle → Q.D.Surface} {f : P.D.Surface → Q.D.Surface} (hm : P.Matches Q f)
    (h : KeepsRegions γ γ' f (marked P)) (hw : ∀ i, P.w i ∉ ⋃ i, range (γ i)) {i j : Fin k}
    (hij : InRegion P γ i j) : InRegion Q γ' i j := by
  have := (h _ (w_mem_marked P i) (hw i)).2 _ (z_mem_marked P j) hij
  rwa [(hm i).1, (hm j).2] at this

/-- The lower circles are continuous. -/
theorem continuous_lower (D : PointedDiagram) (i : Fin D.d) : Continuous (D.lower i) :=
  (D.lower_isSmoothEmbedding i).contMDiff.continuous

/-- The upper circles are continuous. -/
theorem continuous_upper (D : PointedDiagram) (i : Fin D.d) : Continuous (D.upper i) :=
  (D.upper_isSmoothEmbedding i).contMDiff.continuous

/-- The marked points are a closed set. -/
theorem isClosed_marked (P : LinkPointed k) : IsClosed (marked P) :=
  ((finite_range _).union (finite_range _)).isClosed

/-- Moves other than destabilisations keep the regions. -/
theorem exists_keepsRegions
    (h : P.AreDiffeomorphic Q ∨ P.IsIsotopic Q ∨ P.IsHandleslide Q ∨ P.IsStabilisation Q) :
    ∃ f : P.D.Surface → Q.D.Surface, P.Matches Q f ∧
      KeepsRegions P.D.lower Q.D.lower f (marked P) ∧
      KeepsRegions P.D.upper Q.D.upper f (marked P) := by
  rcases h with ⟨e, ⟨-, hl, hu, -⟩, hm⟩ | ⟨e, hm, hl, hu⟩ | ⟨e, hm, h⟩ | h
  · exact ⟨e, hm, keepsRegions_of_homeomorph e.toHomeomorph (iUnion_eq_of_range_eq hl) _,
      keepsRegions_of_homeomorph e.toHomeomorph (iUnion_eq_of_range_eq hu) _⟩
  · have he : ∀ {d : ℕ} (γ : Fin d → Circle → P.D.Surface),
        KeepsRegions γ (fun i => e ∘ γ i) e (marked P) := fun γ =>
      keepsRegions_of_homeomorph e.toHomeomorph (iUnion_eq_of_range_eq rfl) _
    have hA := isClosed_marked Q
    refine ⟨e, hm, (he _).comp (g := id) ?_, (he _).comp (g := id) ?_⟩
    · rw [image_marked hm]
      exact keepsRegions_of_isotopy hA hl
    · rw [image_marked hm]
      exact keepsRegions_of_isotopy hA hu
  · have he : ∀ {d : ℕ} (γ : Fin d → Circle → P.D.Surface),
        KeepsRegions γ (fun i => e ∘ γ i) e (marked P) := fun γ =>
      keepsRegions_of_homeomorph e.toHomeomorph (iUnion_eq_of_range_eq rfl) _
    rcases h with ⟨hl, hu⟩ | ⟨hu, hl⟩
    · refine ⟨e, hm, keepsRegions_of_homeomorph e.toHomeomorph (iUnion_eq_of_range_eq hl) _,
        (he _).comp (g := id) ?_⟩
      rw [image_marked hm]
      exact keepsRegions_of_handleslide (fun i => e.continuous.comp (continuous_upper _ i))
        Q.D.upper_disjoint hu
    · refine ⟨e, hm, (he _).comp (g := id) ?_,
        keepsRegions_of_homeomorph e.toHomeomorph (iUnion_eq_of_range_eq hu) _⟩
      rw [image_marked hm]
      exact keepsRegions_of_handleslide (fun i => e.continuous.comp (continuous_lower _ i))
        Q.D.lower_disjoint hl
  · obtain ⟨p, a, b, c, f, hp, -, hs, ht, -, -, -, hl, hu, hm⟩ := h
    have hpm : p ∉ marked P := fun h => hp (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)
    refine ⟨f, hm, keepsRegions_of_stabilisation (continuous_lower _) f (a := a)
      (fun h => hp (Or.inl (Or.inl (Or.inl h)))) hs ?_ hl hpm,
      keepsRegions_of_stabilisation (continuous_upper _) f (a := b)
      (fun h => hp (Or.inl (Or.inl (Or.inr h)))) hs ?_ hu hpm⟩
    · rw [ht]
      exact disjoint_compl_left.mono_right subset_union_left
    · rw [ht]
      exact disjoint_compl_left.mono_right subset_union_right

/-- The relation between basepoints and further points of a family whose regions hold one basepoint
each is reflected by a map which keeps it. -/
theorem inRegion_of_keepsRegions {d d' : ℕ} {γ : Fin d → Circle → P.D.Surface}
    {γ' : Fin d' → Circle → Q.D.Surface} {f : P.D.Surface → Q.D.Surface} (hm : P.Matches Q f)
    (h : KeepsRegions γ γ' f (marked P)) (hz : ∀ i, P.z i ∉ ⋃ i, range (γ i))
    (hw' : ∀ i, Q.w i ∉ ⋃ i, range (γ' i))
    (hP : ∀ p ∉ ⋃ i, range (γ i), ∃ m, P.D.w m ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ p)
    (hQ : ∀ p ∉ ⋃ i, range (γ' i), ∃! m, Q.D.w m ∈ connectedComponentIn (⋃ i, range (γ' i))ᶜ p)
    {i j : Fin k} (hij : InRegion Q γ' i j) : InRegion P γ i j := by
  obtain ⟨m, hm'⟩ := hP (P.z j) (hz j)
  obtain ⟨i', hi'⟩ := P.range_w.symm ▸ mem_range_self m
  rw [← hi'] at hm'
  have h1 : Q.w i' ∈ connectedComponentIn (⋃ i, range (γ' i))ᶜ (Q.z j) := by
    have := (h _ (z_mem_marked P j) (hz j)).2 _ (w_mem_marked P i') hm'
    rwa [(hm i').1, (hm j).2] at this
  have h2 : Q.w i ∈ connectedComponentIn (⋃ i, range (γ' i))ᶜ (Q.z j) := by
    rw [← connectedComponentIn_eq hij]
    exact mem_connectedComponentIn (hw' i)
  have hii : i' = i := by
    obtain ⟨a, ha⟩ := Q.range_w ▸ mem_range_self i'
    obtain ⟨b, hb⟩ := Q.range_w ▸ mem_range_self i
    rw [← ha] at h1
    rw [← hb] at h2
    refine Q.w_injective (ha.symm.trans ((congrArg Q.D.w ?_).trans hb))
    exact (hQ _ (connectedComponentIn_subset _ _ hij)).unique h1 h2
  rw [InRegion, ← connectedComponentIn_eq (hii ▸ hm')]
  exact mem_connectedComponentIn (hz j)

/-- **Moves and regions.**  A move keeps the further points off the circles and the relation between
basepoints and further points in one region. -/
theorem regions_of_isMove (h : P.IsMove Q)
    (hz : ∀ i, P.z i ∉ (⋃ i, range (P.D.lower i)) ∪ ⋃ j, range (P.D.upper j)) :
    (∀ i, Q.z i ∉ (⋃ i, range (Q.D.lower i)) ∪ ⋃ j, range (Q.D.upper j)) ∧
      (∀ i j, InRegion P P.D.lower i j → InRegion Q Q.D.lower i j) ∧
      ∀ i j, InRegion P P.D.upper i j → InRegion Q Q.D.upper i j := by
  have hgood : (P.AreDiffeomorphic Q ∨ P.IsIsotopic Q ∨ P.IsHandleslide Q ∨ P.IsStabilisation Q) ∨
      Q.IsStabilisation P := by
    rcases h with h | h | h | h | h
    exacts [.inl (.inl h), .inl (.inr (.inl h)), .inl (.inr (.inr (.inl h))),
      .inl (.inr (.inr (.inr h))), .inr h]
  rcases hgood with h | h
  · obtain ⟨f, hm, hl, hu⟩ := exists_keepsRegions h
    refine ⟨fun i => ?_, fun i j => hl.inRegion hm fun i h => w_notMem P i (Or.inl h),
      fun i j => hu.inRegion hm fun i h => w_notMem P i (Or.inr h)⟩
    rintro (h | h)
    · exact (hl _ (z_mem_marked P i) fun h => hz i (Or.inl h)).1 ((hm i).2.symm ▸ h)
    · exact (hu _ (z_mem_marked P i) fun h => hz i (Or.inr h)).1 ((hm i).2.symm ▸ h)
  · obtain ⟨f, hm, hl, hu⟩ := exists_keepsRegions (Or.inr (Or.inr (Or.inr h)))
    obtain ⟨p, a, b, c, f, hp, -, -, -, -, -, -, hcl, hcu, hm'⟩ := h
    have hoff : ∀ i, Q.z i ∉ (⋃ i, range (Q.D.lower i)) ∪ ⋃ j, range (Q.D.upper j) := by
      have key : ∀ {d d' : ℕ} {γ : Fin d → Circle → Q.D.Surface}
          {γ' : Fin d' → Circle → P.D.Surface} {C : Set P.D.Surface} (i : Fin k),
          range (range ∘ γ') = insert C (range fun i => range (f ∘ γ i)) →
          Q.z i ∈ ⋃ i, range (γ i) → P.z i ∈ ⋃ i, range (γ' i) := by
        intro d d' γ γ' C i h1 h2
        obtain ⟨j, u, hu⟩ := mem_iUnion.1 h2
        have : range (f ∘ γ j) ∈ range (range ∘ γ') := h1 ▸ mem_insert_of_mem _ ⟨j, rfl⟩
        obtain ⟨j', hj'⟩ := this
        refine mem_iUnion.2 ⟨j', hj'.symm.subset ⟨u, ?_⟩⟩
        exact (congrArg f hu).trans (hm' i).2
      rintro i (h | h)
      · exact hz i (Or.inl (key i hcl h))
      · exact hz i (Or.inr (key i hcu h))
    exact ⟨hoff, fun i j => inRegion_of_keepsRegions hm hl (fun i h => hoff i (Or.inl h))
      (fun i h => w_notMem P i (Or.inl h)) (fun p hp => (Q.D.lower_component p hp).exists)
      P.D.lower_component, fun i j => inRegion_of_keepsRegions hm hu (fun i h => hoff i (Or.inr h))
      (fun i h => w_notMem P i (Or.inr h)) (fun p hp => (Q.D.upper_component p hp).exists)
      P.D.upper_component⟩

end Numbered

end Links5
