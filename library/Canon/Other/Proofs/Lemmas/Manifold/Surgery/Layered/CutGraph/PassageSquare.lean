import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Pairs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.StepSquare

/-!
# A step between two curves does not depend on the rest

Two steps from a curve `a` to a curve `b`, in systems which keep the curves of `K`, agree up to
classes exact in `K` and `a` and in `K` and `b`, provided that `a` and `b` cross once or separate
the complement of `K` together: their rests are linked off the two curves, on each side
separately in the second case.

## Main results

* `CutVertex.isPreconnected_compl_sUnion`
* `CutVertex.exists_passageSquare`
-/

noncomputable section

open Set Function Relation CategoryTheory
open scoped Manifold ContDiff

namespace Canon.CutVertex

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {n : ℕ} {x y : CutVertex n F} {i : Fin n} {K : Set (Set F)}

/-- A system with the curves `K`, a step away from another, the curve `a` replaced by `b`. -/
private structure IsStepFrom (K : Set (Set F)) (a b : Set F) (l : Fin n) (u v : CutVertex n F) :
    Prop where
  step : IsStepAt l u v
  left : (u.curve l).range = a
  right : (v.curve l).range = b
  subset_left : K ⊆ u.ranges
  subset_right : K ⊆ v.ranges

/-- The places of the kept curves, of the changed one and of those in a given set. -/
private def sidePlaces (K : Set (Set F)) (B : Set F) (l : Fin n) (u : CutVertex n F) :
    Set (Fin n) :=
  {j | (u.curve j).range ∈ K ∨ j = l ∨ (u.curve j).range ⊆ B}

/-- The rests of steps from `a` to `b` have a part in `A`, a system there which any other system
of `A` may replace. -/
private def IsSide (n : ℕ) (K : Set (Set F)) (a b A B : Set F) : Prop :=
  ∀ ⦃l : Fin n⦄ ⦃u v : CutVertex n F⦄, IsStepFrom K a b l u v →
    ∀ ⦃m : ℕ⦄ (e : Fin m ≃ {j : Fin n // j ∉ sidePlaces K B l u}),
      IsSystemIn A (fun k => u.curve (e k)) ∧
      A ⊆ (⋃ j ∈ sidePlaces K B l u, (u.curve j).range)ᶜ ∧
      A ⊆ (⋃ j ∈ sidePlaces K B l u, (v.curve j).range)ᶜ ∧
      ∀ ⦃k : ℕ⦄ (w : Fin k → SimpleClosedCurve (𝓡 2) F), IsSystemIn A w →
        IsSystemIn (⋃ j ∈ sidePlaces K B l u, (u.curve j).range)ᶜ w ∧
          IsSystemIn (⋃ j ∈ sidePlaces K B l u, (v.curve j).range)ᶜ w

/-- A curve has more than one point. -/
theorem ncard_range_ne_one (c : SimpleClosedCurve (𝓡 2) F) : c.range.ncard ≠ 1 := fun h => by
  obtain ⟨p, hp⟩ := ncard_eq_one.1 h
  have h0 : c 0 = p := hp.subset ⟨0, rfl⟩
  have h1 : c (1 / 2) = p := hp.subset ⟨_, rfl⟩
  have := c.injOn_Ico 0 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (h0.trans h1.symm)
  norm_num at this

/-- The changed curves of a step differ. -/
theorem IsStepAt.range_ne (h : IsStepAt i x y) : (x.curve i).range ≠ (y.curve i).range := by
  rintro he
  rcases h with h | h
  · exact disjoint_left.1 h.1 ⟨0, rfl⟩ (he.subset ⟨0, rfl⟩)
  · have := h.1.2
    rw [← he, inter_self] at this
    exact ncard_range_ne_one _ this

/-- The curve changed by a step between systems containing given curves is none of them. -/
theorem IsStepAt.range_notMem (h : IsStepAt i x y) (hy : K ⊆ y.ranges) :
    (x.curve i).range ∉ K := fun hK => by
  obtain ⟨j, hj⟩ := hy hK
  rcases eq_or_ne j i with rfl | hji
  · exact h.range_ne hj.symm
  · exact hji (x.injective_range_curve ((h.range_eq_of_ne hji).trans hj))

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] in
/-- Off curves of a system the surface is connected. -/
theorem isPreconnected_compl_sUnion (hx : K ⊆ x.ranges) :
    IsPreconnected (⋃₀ K)ᶜ := by
  rw [← biUnion_eq_sUnion hx]
  exact x.isCutSystem.isPreconnected_compl _

/-- One side: the part of the rest in it is replaced by that of another rest. -/
private theorem exists_square_side (o : ManifoldOrientation (𝓡 2) F) {a b A B : Set F}
    (hA : IsOpen A) (hAc : IsPreconnected A) (hside : IsSide n K a b A B) {x' y' : CutVertex n F}
    {i' : Fin n} (hq : IsStepFrom K a b i x y) (hq' : IsStepFrom K a b i' x' y') :
    ∃ (z z' : CutVertex n F) (h : IsStepAt i z z') (α : x ⟶ z) (β : y ⟶ z'),
      IsStepFrom K a b i z z' ∧ IsExactIn (insert a K) α ∧ IsExactIn (insert b K) β ∧
      α ≫ ofStep h.isStep = ofStep hq.step.isStep ≫ β ∧
      (∀ j, (x.curve j).range ⊆ B → (x.curve j).range ∈ z.ranges) ∧
      ∀ j, j ∉ sidePlaces K B i' x' → (x'.curve j).range ∈ z.ranges := by
  classical
  set S := sidePlaces K B i x
  set S' := sidePlaces K B i' x'
  let e : Fin (Fintype.card {j : Fin n // j ∉ S}) ≃ {j : Fin n // j ∉ S} :=
    (Fintype.equivFin _).symm
  let e' : Fin (Fintype.card {j : Fin n // j ∉ S'}) ≃ {j : Fin n // j ∉ S'} :=
    (Fintype.equivFin _).symm
  obtain ⟨hrest', -, -, -⟩ := hside hq' e'
  obtain ⟨hrest, hVx, hVy, hcomp⟩ := hside hq e
  -- the parts of the rests in the side are equally large
  have hcard : Fintype.card {j : Fin n // j ∉ S'} = Fintype.card {j : Fin n // j ∉ S} :=
    le_antisymm (le_of_isSystemIn o x _ e (hcomp _ hrest').1)
      (le_of_isSystemIn o x' _ e' ((hside hq' e').2.2.2 _ hrest).1)
  let w : Fin (Fintype.card {j : Fin n // j ∉ S}) → SimpleClosedCurve (𝓡 2) F :=
    fun k => x'.curve (e' (Fin.cast hcard.symm k))
  have hw : IsSystemIn A w := by
    refine ⟨fun k => hrest'.subset _, fun k k' hk => hrest'.disjoint fun h =>
      hk (Fin.cast_injective _ h), ?_⟩
    rw [show (⋃ k, (w k).range) = ⋃ k, (x'.curve (e' k)).range from
      (finCongr hcard.symm).surjective.iUnion_comp fun k => (x'.curve (e' k)).range]
    exact hrest'.isPreconnected
  obtain ⟨z, z', hzz, α, β, hα, hβ, heq, hzs, hz'i, hze⟩ := exists_stepSquare o hq.step
    hq.subset_left hq.subset_right (s := S) (.inr (.inl rfl)) (fun j hj => .inl hj) e hVx hVy
    (fun v hv => (hcomp v hv).1) (fun v hv => (hcomp v hv).2)
    (reflTransGen_isSystemLink o hA hAc hrest hw)
  rw [hq.left] at hα
  rw [hq.right] at hβ
  refine ⟨z, z', hzz, α, β, ⟨hzz, ?_, hz'i.trans hq.right, fun T hT => ?_, fun T hT => ?_⟩, hα, hβ,
    heq, fun j hj => ⟨j, hzs j (.inr (.inr hj))⟩,
    fun j hj => ⟨e (Fin.cast hcard (e'.symm ⟨j, hj⟩)), ?_⟩⟩
  · rw [hzs i (.inr (.inl rfl)), hq.left]
  · exact hα.subset_ranges.2 (.inr hT)
  · exact hβ.subset_ranges.2 (.inr hT)
  · show (z.curve _).range = _
    rw [hze]
    simp [w]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The curves of the side places are the kept ones, the changed one and those in the set. -/
private lemma compl_sidePlaces {a b B : Set F} {l : Fin n} {u v : CutVertex n F}
    (q : IsStepFrom K a b l u v) (haB : ¬ a ⊆ B) :
    (⋃ j ∈ sidePlaces K B l u, (u.curve j).range)ᶜ =
        ((⋃₀ K)ᶜ \ a) \ ⋃₀ {T ∈ u.ranges | T ⊆ B} ∧
      (⋃ j ∈ sidePlaces K B l u, (v.curve j).range)ᶜ =
        ((⋃₀ K)ᶜ \ b) \ ⋃₀ {T ∈ u.ranges | T ⊆ B} := by
  have hw : ∀ w : CutVertex n F, (∀ j, j ≠ l → (u.curve j).range = (w.curve j).range) →
      K ⊆ w.ranges → (w.curve l).range ∉ K →
      (⋃ j ∈ sidePlaces K B l u, (w.curve j).range)ᶜ =
        ((⋃₀ K)ᶜ \ (w.curve l).range) \ ⋃₀ {T ∈ u.ranges | T ⊆ B} := by
    intro w hkeep hKw hlK
    ext p
    simp only [mem_compl_iff, mem_iUnion, mem_sdiff, mem_sUnion, mem_ofPred_eq, not_exists,
      exists_prop, not_and]
    refine ⟨fun h => ⟨⟨fun T hT hp => ?_, h l (.inr (.inl rfl))⟩, fun T ⟨hT, hTB⟩ hp => ?_⟩,
      fun ⟨⟨hK, hl⟩, hB⟩ j hj hp => ?_⟩
    · obtain ⟨j, rfl⟩ := hKw hT
      refine h j (.inl ?_) hp
      rwa [hkeep j fun e => hlK (e ▸ hT)]
    · obtain ⟨j, rfl⟩ := hT
      have hjl : j ≠ l := fun e => haB (q.left ▸ e ▸ hTB)
      exact h j (.inr (.inr hTB)) (hkeep j hjl ▸ hp)
    · rcases eq_or_ne j l with rfl | hjl
      · exact hl hp
      rw [← hkeep j hjl] at hp
      rcases hj with hjK | rfl | hjB
      exacts [hK _ hjK hp, hjl rfl, hB _ ⟨⟨j, rfl⟩, hjB⟩ hp]
  refine ⟨?_, ?_⟩
  · rw [← q.left]
    exact hw u (fun _ _ => rfl) q.subset_left (q.step.range_notMem q.subset_right)
  · rw [← q.right]
    exact hw v (fun j hj => q.step.range_eq_of_ne hj) q.subset_right
      (q.step.symm.range_notMem q.subset_left)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The rest of a step lies off both curves. -/
private lemma rest_subset {a b : Set F} {l : Fin n} {u v : CutVertex n F}
    (q : IsStepFrom K a b l u v) {j : Fin n} (hjK : (u.curve j).range ∉ K) (hjl : j ≠ l) :
    (u.curve j).range ⊆ ((⋃₀ K)ᶜ \ a) \ b := by
  refine fun p hp => ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨T, hT, hpT⟩
    obtain ⟨j', rfl⟩ := q.subset_left hT
    exact disjoint_left.1 (u.isCutSystem.1 (i := j) (j := j') fun e => hjK (by rw [e]; exact hT))
      hp hpT
  · rw [← q.left]
    exact disjoint_left.1 (u.isCutSystem.1 hjl) hp
  · rw [← q.right]
    exact disjoint_left.1 (v.isCutSystem.1 hjl) (q.step.range_eq_of_ne hjl ▸ hp)

/-- Off two curves crossing once the whole is a side. -/
private lemma isSide_of_meetsOnce (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (hU : IsOpen (⋃₀ K)ᶜ) (ha : a.range ⊆ (⋃₀ K)ᶜ)
    (hb : b.range ⊆ (⋃₀ K)ᶜ) (ht : a.IsTransverse b) (h1 : (a.range ∩ b.range).ncard = 1) :
    IsSide n K a.range b.range (((⋃₀ K)ᶜ \ a.range) \ b.range) ∅ := by
  intro l u v q m e
  have haB : ¬ a.range ⊆ ∅ := fun h => h ⟨0, rfl⟩
  obtain ⟨hu, hv⟩ := compl_sidePlaces q haB
  have hZ : ⋃₀ {T ∈ u.ranges | T ⊆ ∅} = ∅ := sUnion_eq_empty.2 fun T hT => subset_empty_iff.1 hT.2
  rw [hZ, sdiff_empty] at hu hv
  have hx := (isSystemIn_compl u (sidePlaces K ∅ l u) e).isPreconnected
  rw [hu] at hx
  have hWu : (⋃ k, (u.curve (e k)).range) ⊆ ((⋃₀ K)ᶜ \ a.range) \ b.range :=
    iUnion_subset fun k =>
      rest_subset q (fun h => (e k).2 (.inl h)) fun h => (e k).2 (.inr (.inl h))
  have hWc : IsClosed (⋃ k, (u.curve (e k)).range) :=
    isClosed_iUnion_of_finite fun k => (u.curve (e k)).isCompact_range.isClosed
  refine ⟨⟨fun k => (subset_iUnion (fun k => (u.curve (e k)).range) k).trans hWu,
    fun k k' hk => u.isCutSystem.1 fun h => hk (e.injective (Subtype.ext h)), ?_⟩, ?_, ?_,
    fun k w hw => ⟨?_, ?_⟩⟩
  · rw [Set.sdiff_sdiff_comm, Set.sdiff_sdiff_comm (s := (⋃₀ K)ᶜ) (t := a.range)]
    exact isPreconnected_diff_diff_of_meetsOnce o (hU.sdiff hWc)
      (subset_sdiff.2 ⟨ha, disjoint_left.2 fun p hp hpW => (hWu hpW).1.2 hp⟩)
      (subset_sdiff.2 ⟨hb, disjoint_left.2 fun p hp hpW => (hWu hpW).2 hp⟩) ht h1
      (by rwa [Set.sdiff_sdiff_comm])
  · rw [hu]; exact sdiff_subset
  · rw [hv]; exact sdiff_subset_sdiff_left sdiff_subset
  · rw [hu]
    refine ⟨fun i => (hw.subset i).trans sdiff_subset, hw.disjoint, ?_⟩
    simpa using isPreconnected_diff_of_subset_curves ((hU.sdiff a.isCompact_range.isClosed).sdiff
      (isClosed_iUnion_of_finite fun i => (w i).isCompact_range.isClosed)) (fun _ : Unit => b)
      (by rw [iUnion_const, Set.sdiff_sdiff_comm]; exact hw.isPreconnected) (empty_subset _)
  · rw [hv]
    refine ⟨fun i => (hw.subset i).trans (sdiff_subset_sdiff_left sdiff_subset), hw.disjoint, ?_⟩
    simpa using isPreconnected_diff_of_subset_curves ((hU.sdiff b.isCompact_range.isClosed).sdiff
      (isClosed_iUnion_of_finite fun i => (w i).isCompact_range.isClosed)) (fun _ : Unit => a)
      (by
        rw [iUnion_const, Set.sdiff_sdiff_comm, Set.sdiff_sdiff_comm (s := (⋃₀ K)ᶜ)]
        exact hw.isPreconnected) (empty_subset _)

/-- Off two curves which separate together each of the two parts is a side. -/
private lemma isSide_of_parts (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (hU : IsOpen (⋃₀ K)ᶜ) (ha : a.range ⊆ (⋃₀ K)ᶜ)
    (hb : b.range ⊆ (⋃₀ K)ᶜ) (hab : Disjoint a.range b.range) {A B : Set F} (hA : IsOpen A)
    (hB : IsOpen B) (hAB : Disjoint A B) (hcov : A ∪ B = ((⋃₀ K)ᶜ \ a.range) \ b.range)
    (hbA : b.range ⊆ closure A) (hbB : b.range ⊆ closure B) :
    IsSide n K a.range b.range A B := by
  intro l u v q m e
  have hAs : A ⊆ ((⋃₀ K)ᶜ \ a.range) \ b.range := hcov ▸ subset_union_left
  have hBs : B ⊆ ((⋃₀ K)ᶜ \ a.range) \ b.range := hcov ▸ subset_union_right
  have haB : ¬ a.range ⊆ B := fun h => (hBs (h ⟨0, rfl⟩)).1.2 ⟨0, rfl⟩
  obtain ⟨hu, hv⟩ := compl_sidePlaces q haB
  set Z := ⋃₀ {T ∈ u.ranges | T ⊆ B}
  have hZB : Z ⊆ B := sUnion_subset fun T hT => hT.2
  have hfin : {T ∈ u.ranges | T ⊆ B}.Finite := (finite_range _).subset fun T hT => hT.1
  have hZc : IsClosed Z := by
    rw [show Z = ⋃ T ∈ {T ∈ u.ranges | T ⊆ B}, T from sUnion_eq_biUnion]
    refine hfin.isClosed_biUnion fun T hT => ?_
    obtain ⟨j, rfl⟩ := hT.1
    exact (u.curve j).isCompact_range.isClosed
  set W := ⋃ k, (u.curve (e k)).range
  have hWc : IsClosed W :=
    isClosed_iUnion_of_finite fun k => (u.curve (e k)).isCompact_range.isClosed
  have hWA : W ⊆ A := iUnion_subset fun k => by
    have hsub := rest_subset q (fun h => (e k).2 (.inl h)) fun h => (e k).2 (.inr (.inl h))
    rcases (isConnected_range (u.curve (e k)).contMDiff_toFun.continuous).isPreconnected
      |>.subset_or_subset hA hB hAB (hcov ▸ hsub) with h | h
    exacts [h, absurd (.inr (.inr h)) (e k).2]
  have hUa : IsPreconnected ((((⋃₀ K)ᶜ \ a.range) \ Z) \ W) :=
    hu ▸ (isSystemIn_compl u (sidePlaces K B l u) e).isPreconnected
  have hb0 : b 0 ∈ b.range := ⟨0, rfl⟩
  -- both parts are connected off the rest
  have hoff : b.range ⊆ (((⋃₀ K)ᶜ \ a.range) \ Z) \ W := fun p hp =>
    ⟨⟨⟨hb hp, fun h => disjoint_left.1 hab h hp⟩, fun h => (hBs (hZB h)).2 hp⟩,
      fun h => (hAs (hWA h)).2 hp⟩
  have hclW : b.range ⊆ (Z ∪ W)ᶜ := fun p hp h => h.elim (hoff hp).1.2 (hoff hp).2
  have hclA : b.range ⊆ closure (A \ (Z ∪ W)) := fun p hp => by
    rw [Set.sdiff_eq, inter_comm]
    exact (hZc.union hWc).isOpen_compl.inter_closure ⟨hclW hp, hbA hp⟩
  have hclB : b.range ⊆ closure (B \ (Z ∪ W)) := fun p hp => by
    rw [Set.sdiff_eq, inter_comm]
    exact (hZc.union hWc).isOpen_compl.inter_closure ⟨hclW hp, hbB hp⟩
  have hne : ∀ S : Set F, b.range ⊆ closure S → S.Nonempty := fun S h =>
    closure_nonempty_iff.1 ⟨_, h hb0⟩
  have hparts : IsPreconnected (A \ (Z ∪ W)) ∧ IsPreconnected (B \ (Z ∪ W)) := by
    set T := (((⋃₀ K)ᶜ \ a.range) \ Z) \ W
    have hTo : IsOpen T := ((hU.sdiff a.isCompact_range.isClosed).sdiff hZc).sdiff hWc
    have hsep : ¬ IsPreconnected (T \ b.range) := fun hc => by
      obtain ⟨p, hpA, hp⟩ := hne _ hclA
      obtain ⟨p', hpB, hp'⟩ := hne _ hclB
      have hcov' : T \ b.range ⊆ A ∪ B := fun r hr => hcov ▸ ⟨hr.1.1.1, hr.2⟩
      rcases hc.subset_or_subset hA hB hAB hcov' with h | h
      · exact disjoint_left.1 hAB
          (h ⟨⟨⟨(hBs hpB).1, fun k => hp' (.inl k)⟩, fun k => hp' (.inr k)⟩, (hBs hpB).2⟩) hpB
      · exact disjoint_left.1 hAB hpA
          (h ⟨⟨⟨(hAs hpA).1, fun k => hp (.inl k)⟩, fun k => hp (.inr k)⟩, (hAs hpA).2⟩)
    obtain ⟨f, hf, hfb, hfT⟩ := exists_annularBand_subset o hTo hoff
    subst hfb
    obtain ⟨A', B', -, -, hA'c, hB'c, -, hun, -, -, -, -⟩ :=
      exists_parts_of_not_isPreconnected_diff hTo hUa hsep hf (fun _ => rfl) hfT
    have hsplit : T \ (hf.parallel 0).range = A \ (Z ∪ W) ∪ B \ (Z ∪ W) := by
      ext r
      simp only [T, mem_sdiff, mem_union, not_or]
      constructor
      · rintro ⟨⟨⟨hr, hrZ⟩, hrW⟩, hrb⟩
        exact (hcov.superset ⟨hr, hrb⟩).imp (fun h => ⟨h, hrZ, hrW⟩) fun h => ⟨h, hrZ, hrW⟩
      · rintro (⟨hr, hrZ, hrW⟩ | ⟨hr, hrZ, hrW⟩)
        exacts [⟨⟨⟨(hAs hr).1, hrZ⟩, hrW⟩, (hAs hr).2⟩, ⟨⟨⟨(hBs hr).1, hrZ⟩, hrW⟩, (hBs hr).2⟩]
    rw [hun.symm] at hsplit
    -- each of two connected sets lies in one part, so they are the two parts
    have key : ∀ P Q : Set F, IsPreconnected P → IsPreconnected Q →
        P ∪ Q = A \ (Z ∪ W) ∪ B \ (Z ∪ W) → P ⊆ A → Q ⊆ B →
        IsPreconnected (A \ (Z ∪ W)) ∧ IsPreconnected (B \ (Z ∪ W)) := by
      intro P Q hP hQ he hPA hQB
      have h₁ : P = A \ (Z ∪ W) := subset_antisymm
        (fun r hr => (he.subset (.inl hr)).elim id fun h => (disjoint_left.1 hAB (hPA hr) h.1).elim)
        fun r hr => (he.superset (.inl hr)).elim id fun h => (disjoint_left.1 hAB hr.1 (hQB h)).elim
      have h₂ : Q = B \ (Z ∪ W) := subset_antisymm
        (fun r hr =>
          (he.subset (.inr hr)).elim (fun h => (disjoint_left.1 hAB h.1 (hQB hr)).elim) id)
        fun r hr =>
          (he.superset (.inr hr)).elim (fun h => (disjoint_left.1 hAB (hPA h) hr.1).elim) id
      exact ⟨h₁ ▸ hP, h₂ ▸ hQ⟩
    have hcase : ∀ P : Set F, IsPreconnected P → P ⊆ A \ (Z ∪ W) ∪ B \ (Z ∪ W) → P ⊆ A ∨ P ⊆ B :=
      fun P hP h => hP.subset_or_subset hA hB hAB
        (h.trans (union_subset_union sdiff_subset sdiff_subset))
    rcases hcase A' hA'c (hsplit ▸ subset_union_left) with h | h <;>
      rcases hcase B' hB'c (hsplit ▸ subset_union_right) with h' | h'
    · obtain ⟨r, hr⟩ := hne _ hclB
      exact (disjoint_left.1 hAB
        ((hsplit.superset (.inr hr)).elim (fun k => h k) fun k => h' k) hr.1).elim
    · exact key A' B' hA'c hB'c hsplit h h'
    · exact key B' A' hB'c hA'c (by rw [union_comm]; exact hsplit) h' h
    · obtain ⟨r, hr⟩ := hne _ hclA
      exact (disjoint_left.1 hAB hr.1
        ((hsplit.superset (.inl hr)).elim (fun k => h k) fun k => h' k)).elim
  have hAW : A \ (Z ∪ W) = A \ W := by
    ext r
    simp only [mem_sdiff, mem_union, not_or]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun k => disjoint_left.1 hAB h.1 (hZB k), h.2⟩⟩
  have hBW : B \ (Z ∪ W) = B \ Z := by
    ext r
    simp only [mem_sdiff, mem_union, not_or]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun k => disjoint_left.1 hAB (hWA k) h.1⟩⟩
  rw [hBW] at hclB
  have hAZ : A ⊆ ((⋃₀ K)ᶜ \ a.range) \ Z := fun p hp =>
    ⟨(hAs hp).1, fun h => disjoint_left.1 hAB hp (hZB h)⟩
  have hAv : A ⊆ ((⋃₀ K)ᶜ \ b.range) \ Z := fun p hp =>
    ⟨⟨(hAs hp).1.1, (hAs hp).2⟩, (hAZ hp).2⟩
  refine ⟨⟨fun k => (subset_iUnion (fun k => (u.curve (e k)).range) k).trans hWA,
    fun k k' hk => u.isCutSystem.1 fun h => hk (e.injective (Subtype.ext h)), hAW ▸ hparts.1⟩,
    hu ▸ hAZ, hv ▸ hAv, fun k w hw => ?_⟩
  set Ww := ⋃ i, (w i).range
  have hWwc : IsClosed Ww := isClosed_iUnion_of_finite fun i => (w i).isCompact_range.isClosed
  have hWwA : Ww ⊆ A := iUnion_subset hw.subset
  have hclw : b.range ⊆ closure (A \ Ww) := fun p hp => by
    rw [Set.sdiff_eq, inter_comm]
    exact hWwc.isOpen_compl.inter_closure ⟨fun h => (hAs (hWwA h)).2 hp, hbA hp⟩
  have hua : IsPreconnected ((((⋃₀ K)ᶜ \ a.range) \ Z) \ Ww) := by
    have h₁ : IsPreconnected (A \ Ww ∪ b.range) :=
      hw.isPreconnected.subset_closure subset_union_left (union_subset subset_closure hclw)
    have h₂ : IsPreconnected (B \ Z ∪ b.range) :=
      (hBW ▸ hparts.2).subset_closure subset_union_left (union_subset subset_closure hclB)
    convert h₁.union (b 0) (.inr hb0) (.inr hb0) h₂ using 1
    ext r
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨⟨hr, hrZ⟩, hrw⟩
      by_cases hrb : r ∈ b.range
      · exact .inl (.inr hrb)
      · exact (hcov.superset ⟨hr, hrb⟩).imp (fun h => .inl ⟨h, hrw⟩) fun h => .inl ⟨h, hrZ⟩
    · rintro ((⟨hr, hrw⟩ | hrb) | (⟨hr, hrZ⟩ | hrb))
      exacts [⟨hAZ hr, hrw⟩, ⟨(hoff hrb).1, fun h => (hAs (hWwA h)).2 hrb⟩,
        ⟨⟨(hBs hr).1, hrZ⟩, fun h => disjoint_left.1 hAB (hWwA h) hr⟩,
        ⟨(hoff hrb).1, fun h => (hAs (hWwA h)).2 hrb⟩]
  refine ⟨⟨fun i => (hw.subset i).trans (hu ▸ hAZ), hw.disjoint, hu ▸ hua⟩,
    ⟨fun i => (hw.subset i).trans (hv ▸ hAv), hw.disjoint, ?_⟩⟩
  -- the rests of the one curve are rests of the other
  have hsep : ¬ IsPreconnected ((((⋃₀ K)ᶜ \ Z) \ a.range) \ b.range) := fun hc => by
    obtain ⟨p, hpA⟩ := hne _ hbA
    obtain ⟨p', hpB, hp'⟩ := hne _ hclB
    rcases hc.subset_or_subset hA hB hAB
      (fun r hr => hcov ▸ ⟨⟨hr.1.1.1, hr.1.2⟩, hr.2⟩) with h | h
    · exact disjoint_left.1 hAB (h ⟨⟨⟨(hBs hpB).1.1, hp'⟩, (hBs hpB).1.2⟩, (hBs hpB).2⟩) hpB
    · exact disjoint_left.1 hAB hpA (h ⟨⟨⟨(hAs hpA).1.1, (hAZ hpA).2⟩, (hAs hpA).1.2⟩, (hAs hpA).2⟩)
  have hP6 := isPreconnected_diff_iUnion_of_separating_pair o (hU.sdiff hZc)
    (subset_sdiff.2 ⟨ha, disjoint_left.2 fun p hp h => (hBs (hZB h)).1.2 hp⟩)
    (subset_sdiff.2 ⟨hb, disjoint_left.2 fun p hp h => (hoff hp).1.2 h⟩) hab
    (by
      rw [Set.sdiff_sdiff_comm, ← hv]
      exact v.isCutSystem.isPreconnected_compl _)
    hsep w (fun i => disjoint_left.2 fun p hp h => (hAs (hw.subset i h)).1.2 hp)
    (fun i => disjoint_left.2 fun p hp h => (hAs (hw.subset i h)).2 hp)
    (by rw [Set.sdiff_sdiff_comm (s := (⋃₀ K)ᶜ)]; exact hua)
  rw [hv, Set.sdiff_sdiff_comm (s := (⋃₀ K)ᶜ) (t := b.range)]
  exact hP6

/-- A step between systems with the same curves as those of another is that step up to
renumbering. -/
private lemma exists_renumber_square
    (o : ManifoldOrientation (𝓡 2) F) {a b : Set F} {x' y' : CutVertex n F} {i' : Fin n}
    (q : IsStepFrom K a b i x y) (q' : IsStepFrom K a b i' x' y')
    (hsub : ∀ j, (x'.curve j).range ∈ x.ranges) :
    ∃ (α : x ⟶ x') (β : y ⟶ y'), IsExactIn (insert a K) α ∧ IsExactIn (insert b K) β ∧
      α ≫ ofStep q'.step.isStep = ofStep q.step.isStep ≫ β := by
  choose p hp using hsub
  have hinj : Injective p := fun j k h =>
    x'.injective_range_curve ((hp j).symm.trans (h ▸ hp k))
  set σ : Equiv.Perm (Fin n) := (Equiv.ofBijective p (Finite.injective_iff_bijective.1 hinj)).symm
  have hσ : ∀ k, (x.curve k).range = (x'.curve (σ k)).range := fun k => by
    obtain ⟨j, rfl⟩ := (Finite.injective_iff_bijective.1 hinj).2 k
    simp only [σ, Equiv.ofBijective_symm_apply_apply]
    exact hp j
  have hσi : σ i = i' := x'.injective_range_curve
    ((hσ i).symm.trans (q.left.trans q'.left.symm))
  have hσy : ∀ k, (y.curve k).range = (y'.curve (σ k)).range := fun k => by
    rcases eq_or_ne k i with rfl | hk
    · rw [hσi, q.right, q'.right]
    · rw [← q.step.range_eq_of_ne hk, hσ,
        q'.step.range_eq_of_ne fun h => hk (σ.injective (h.trans hσi.symm))]
  have rx : x.IsRenumbering x' := ⟨σ, hσ⟩
  have ry : y.IsRenumbering y' := ⟨σ, hσy⟩
  subst hσi
  refine ⟨ofStep rx.isStep, ofStep ry.isStep,
    .renumber rx (insert_subset ⟨i, q.left⟩ q.subset_left)
      (insert_subset ⟨σ i, q'.left⟩ q'.subset_left),
    .renumber ry (insert_subset ⟨i, q.right⟩ q.subset_right)
      (insert_subset ⟨σ i, q'.right⟩ q'.subset_right), ?_⟩
  exact ofStep_comp_isotopy o σ (IsIsotopicToIdIn.id (U := univ)).isCompactlyIsotopicToId
    (fun j => by rw [image_id, hσ]) (fun j => by rw [image_id, hσy]) q.step q'.step _ _

/-- Two steps from one curve to another which keep the curves `K` agree up to classes exact in `K`
and the one or the other curve, if the curves cross once or separate the rest together. -/
theorem exists_passageSquare (o : ManifoldOrientation (𝓡 2) F) {x' y' : CutVertex n F} {i' : Fin n}
    (h : IsStepAt i x y) (h' : IsStepAt i' x' y') (hx : K ⊆ x.ranges) (hy : K ⊆ y.ranges)
    (hx' : K ⊆ x'.ranges) (hy' : K ⊆ y'.ranges) (ha : (x'.curve i').range = (x.curve i).range)
    (hb : (y'.curve i').range = (y.curve i).range)
    (hsep : Disjoint (x.curve i).range (y.curve i).range →
      ¬ IsPreconnected (((⋃₀ K)ᶜ \ (x.curve i).range) \ (y.curve i).range)) :
    ∃ (α : x ⟶ x') (β : y ⟶ y'), IsExactIn (insert (x.curve i).range K) α ∧
      IsExactIn (insert (y.curve i).range K) β ∧
      α ≫ ofStep h'.isStep = ofStep h.isStep ≫ β := by
  have q : IsStepFrom K (x.curve i).range (y.curve i).range i x y := ⟨h, rfl, rfl, hx, hy⟩
  have q' : IsStepFrom K (x.curve i).range (y.curve i).range i' x' y' := ⟨h', ha, hb, hx', hy'⟩
  have hU : IsOpen (⋃₀ K)ᶜ := isOpen_compl_sUnion hx
  have hoff : ∀ {u : CutVertex n F} {l : Fin n}, K ⊆ u.ranges → (u.curve l).range ∉ K →
      (u.curve l).range ⊆ (⋃₀ K)ᶜ := fun {u l} hu hl p hp ⟨T, hT, hpT⟩ => by
    obtain ⟨j, rfl⟩ := hu hT
    exact disjoint_left.1 (u.isCutSystem.1 (i := l) (j := j) fun e => hl (by rw [e]; exact hT))
      hp hpT
  have haK := hoff hx (h.range_notMem hy)
  have hbK := hoff hy (h.symm.range_notMem hx)
  rcases h.imp id id with hd | hs
  · -- the parts on the two sides
    have hsep := hsep hd.1
    have hUa : IsPreconnected ((⋃₀ K)ᶜ \ (x.curve i).range) := by
      have := isPreconnected_compl_sUnion (x := x) (K := insert (x.curve i).range K)
        (insert_subset ⟨i, rfl⟩ hx)
      rwa [sUnion_insert, compl_union, inter_comm, ← Set.sdiff_eq] at this
    obtain ⟨f, hf, hfb, hfU⟩ := exists_annularBand_subset o
      (hU.sdiff (x.curve i).isCompact_range.isClosed) (subset_sdiff.2 ⟨hbK, hd.1.symm⟩)
    obtain ⟨A, B, hA, hB, hAc, hBc, hAB, hcov, -, -, hbA, hbB⟩ :=
      exists_parts_of_not_isPreconnected_diff (hU.sdiff (x.curve i).isCompact_range.isClosed) hUa
        hsep hf (fun t => congrFun (congrArg SimpleClosedCurve.toFun hfb) t) hfU
    have hsideA := isSide_of_parts (n := n) o hU haK hbK hd.1 hA hB hAB hcov hbA hbB
    have hsideB := isSide_of_parts (n := n) o hU haK hbK hd.1 hB hA hAB.symm
      (by rw [union_comm]; exact hcov) hbB hbA
    obtain ⟨z, z', hz, α, β, qz, hα, hβ, heq, -, hin₁⟩ := exists_square_side o hA hAc hsideA q q'
    obtain ⟨v, v', hv, α₂, β₂, qv, hα₂, hβ₂, heq₂, hkeep, hin₂⟩ :=
      exists_square_side o hB hBc hsideB qz q'
    have hall : ∀ j, (x'.curve j).range ∈ v.ranges := fun j => by
      by_cases hjK : (x'.curve j).range ∈ K
      · exact qv.subset_left hjK
      rcases eq_or_ne j i' with rfl | hji
      · exact ⟨i, qv.left.trans ha.symm⟩
      by_cases hjA : (x'.curve j).range ⊆ A
      · obtain ⟨k, hk⟩ := hin₁ j (by
          rintro (h₁ | h₁ | h₁)
          exacts [hjK h₁, hji h₁,
            disjoint_left.1 hAB (hjA ⟨0, rfl⟩) (h₁ ⟨0, rfl⟩)])
        rw [← hk]
        exact hkeep k (hk.trans_subset hjA)
      · exact hin₂ j (by rintro (h₁ | h₁ | h₁); exacts [hjK h₁, hji h₁, hjA h₁])
    obtain ⟨α₃, β₃, hα₃, hβ₃, heq₃⟩ := exists_renumber_square o qv q' hall
    exact ⟨α ≫ α₂ ≫ α₃, β ≫ β₂ ≫ β₃, hα.comp (hα₂.comp hα₃), hβ.comp (hβ₂.comp hβ₃), by
      rw [Category.assoc, Category.assoc, heq₃, ← Category.assoc α₂, heq₂,
        Category.assoc (ofStep qz.step.isStep), ← Category.assoc α, heq, Category.assoc]⟩
  · have hside := isSide_of_meetsOnce (n := n) o hU haK hbK hs.1.1 hs.1.2
    have hA : IsOpen (((⋃₀ K)ᶜ \ (x.curve i).range) \ (y.curve i).range) :=
      (hU.sdiff (x.curve i).isCompact_range.isClosed).sdiff (y.curve i).isCompact_range.isClosed
    have hUa : IsPreconnected ((⋃₀ K)ᶜ \ (x.curve i).range) := by
      have := isPreconnected_compl_sUnion (x := x) (K := insert (x.curve i).range K)
        (insert_subset ⟨i, rfl⟩ hx)
      rwa [sUnion_insert, compl_union, inter_comm, ← Set.sdiff_eq] at this
    obtain ⟨z, z', hz, α, β, qz, hα, hβ, heq, -, hin⟩ := exists_square_side o hA
      (isPreconnected_diff_diff_of_meetsOnce o hU haK hbK hs.1.1 hs.1.2 hUa) hside q q'
    have hall : ∀ j, (x'.curve j).range ∈ z.ranges := fun j => by
      by_cases hjK : (x'.curve j).range ∈ K
      · exact qz.subset_left hjK
      rcases eq_or_ne j i' with rfl | hji
      · exact ⟨i, qz.left.trans ha.symm⟩
      exact hin j (by rintro (h₁ | h₁ | h₁); exacts [hjK h₁, hji h₁, h₁ ⟨0, rfl⟩])
    obtain ⟨α₃, β₃, hα₃, hβ₃, heq₃⟩ := exists_renumber_square o qz q' hall
    exact ⟨α ≫ α₃, β ≫ β₃, hα.comp hα₃, hβ.comp hβ₃, by
      rw [Category.assoc, heq₃, ← Category.assoc, heq, Category.assoc]⟩

end Canon.CutVertex
