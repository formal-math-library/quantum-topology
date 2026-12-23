/-
Levels of a function on a surface all of whose circles bound discs.
-/
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Manifold3.Sweep.SuperlevelExtension
import Canon.Lemmas.Surface.PlaneChartsDomain
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# A level all of whose circles bound discs

Let each of the finitely many disjoint circles of a regular level of a function on a connected
space with plane charts bound an embedded disc.  Then disjoint ones of these discs cover the
level, the rest of the space is connected and lies on one side of it, so either every map to the
circle lifts on the superlevel set or each that lifts there lifts everywhere.

## Main results

* `Manifold3.Sweep.exists_discs_cover`: disjoint discs covering the circles.
* `Manifold3.Sweep.hasLift_dichotomy`: the two cases.
-/

open Set Metric Filter Topology Function

noncomputable section

namespace Manifold3.Sweep

/-- A continuous injection of the closed unit disc. -/
structure IsEmbeddedDisc {X : Type*} [TopologicalSpace X] (g : ℂ → X) : Prop where
  /-- It is continuous on the disc. -/
  continuousOn : ContinuousOn g (closedBall 0 1)
  /-- It is injective on the disc. -/
  injOn : InjOn g (closedBall 0 1)

namespace IsEmbeddedDisc

variable {X : Type*} [TopologicalSpace X] {g : ℂ → X}

/-- The open disc is open in a space with plane charts. -/
theorem isOpen_image_ball (hg : IsEmbeddedDisc g)
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (ℝ × ℝ), x ∈ φ.source) :
    IsOpen (g '' ball 0 1) :=
  Brouwer.isOpen_image_of_injOn_of_charts (E := ℂ) (F := ℝ × ℝ) (by simp)
    (fun z => ⟨OpenPartialHomeomorph.refl ℂ, mem_univ z⟩) hX isOpen_ball
    (hg.continuousOn.mono ball_subset_closedBall) (hg.injOn.mono ball_subset_closedBall)

/-- The closed disc is compact. -/
theorem isCompact_image (hg : IsEmbeddedDisc g) : IsCompact (g '' closedBall 0 1) :=
  (isCompact_closedBall _ _).image_of_continuousOn hg.continuousOn

/-- The closed disc is preconnected. -/
theorem isPreconnected_image (hg : IsEmbeddedDisc g) : IsPreconnected (g '' closedBall 0 1) :=
  (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ hg.continuousOn

/-- The closed disc is in the closure of the open one. -/
theorem mem_closure_image_ball (hg : IsEmbeddedDisc g) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    g z ∈ closure (g '' ball 0 1) := by
  refine ContinuousWithinAt.mem_closure_image
    ((hg.continuousOn z (mem_closedBall_zero_iff.2 hz)).mono ball_subset_closedBall) ?_
  rw [closure_ball _ one_ne_zero]
  exact mem_closedBall_zero_iff.2 hz

/-- The rim is not in the interior of the disc. -/
theorem notMem_interior (hg : IsEmbeddedDisc g) [T2Space X]
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (ℝ × ℝ), x ∈ φ.source) {z : ℂ} (hz : ‖z‖ = 1) :
    g z ∉ interior (g '' closedBall 0 1) := fun h => by
  set O := interior (g '' closedBall 0 1)
  have hO : O ⊆ g '' closedBall 0 1 := interior_subset
  have hopen : IsOpen (invFunOn g (closedBall 0 1) '' O) :=
    Brouwer.isOpen_image_of_injOn_of_charts (E := ℝ × ℝ) (F := ℂ) (by simp) hX
      (fun z => ⟨OpenPartialHomeomorph.refl ℂ, mem_univ z⟩) isOpen_interior
      ((Jordan.continuousOn_invFunOn (isCompact_closedBall _ _) hg.continuousOn hg.injOn).mono hO)
      fun a ha b hb hab => by rw [← invFunOn_eq (hO ha), hab, invFunOn_eq (hO hb)]
  have hsub : invFunOn g (closedBall 0 1) '' O ⊆ closedBall 0 1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact invFunOn_mem (hO hy)
  have hmem := interior_maximal hsub hopen ⟨g z, h, rfl⟩
  rw [interior_closedBall _ one_ne_zero,
    hg.injOn.leftInvOn_invFunOn (mem_closedBall_zero_iff.2 hz.le), mem_ball_zero_iff] at hmem
  exact hmem.ne hz

end IsEmbeddedDisc

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A preconnected set off the rim of a disc is inside it or off it. -/
theorem subset_ball_or_disjoint 
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (ℝ × ℝ), x ∈ φ.source) {D : ℂ → X} (hD : IsEmbeddedDisc D) {S : Set X}
    (hS : IsPreconnected S) (hrim : Disjoint S (D '' sphere 0 1)) :
    S ⊆ D '' ball 0 1 ∨ Disjoint S (D '' closedBall 0 1) := by
  refine (hS.subset_or_subset (hD.isOpen_image_ball hX) hD.isCompact_image.isClosed.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) fun x hx => ?_).imp id
      subset_compl_iff_disjoint_right.1
  refine or_iff_not_imp_right.2 fun h => ?_
  obtain ⟨z, hz, rfl⟩ := not_not.1 h
  rcases (mem_closedBall.1 hz).lt_or_eq with h' | h'
  · exact mem_image_of_mem D (mem_ball.2 h')
  · exact absurd (mem_image_of_mem D (mem_sphere.2 h')) (disjoint_left.1 hrim hx)

omit [T2Space X] in
/-- The rim of a disc is preconnected. -/
theorem isPreconnected_rim {D : ℂ → X} (hD : IsEmbeddedDisc D) : IsPreconnected (D '' sphere 0 1) :=
  (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1).image _
    (hD.continuousOn.mono sphere_subset_closedBall)

omit [T2Space X] in
/-- The rim of a disc is the disc less its open disc. -/
theorem image_closedBall_diff {D : ℂ → X} (hD : IsEmbeddedDisc D) :
    D '' closedBall 0 1 \ D '' ball 0 1 = D '' sphere 0 1 := by
  rw [← closedBall_sdiff_ball, hD.injOn.image_sdiff, inter_eq_right.2 ball_subset_closedBall]

/-- Disjoint sets, each the rim of a disc, are covered by disjoint discs with such rims. -/
theorem exists_discs_cover 
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (ℝ × ℝ), x ∈ φ.source) {𝒦 : Set (Set X)} (hfin : 𝒦.Finite)
    (hK : ∀ K ∈ 𝒦, ∃ D, IsEmbeddedDisc D ∧ D '' sphere 0 1 = K) (hd : 𝒦.PairwiseDisjoint id) :
    ∃ 𝒟 : Set (ℂ → X), 𝒟.Finite ∧ (∀ D ∈ 𝒟, IsEmbeddedDisc D ∧ D '' sphere 0 1 ∈ 𝒦) ∧
      𝒟.PairwiseDisjoint (fun D => D '' closedBall 0 1) ∧
      ∀ K ∈ 𝒦, ∃ D ∈ 𝒟, K ⊆ D '' closedBall 0 1 := by
  induction 𝒦, hfin using Set.Finite.induction_on with
  | empty => exact ⟨∅, finite_empty, by simp, by simp, by simp⟩
  | @insert K 𝒦 hKn _ ih =>
    obtain ⟨𝒟, hfin, h𝒟, hdis, hcov⟩ := ih (fun L hL => hK L (mem_insert_of_mem K hL))
      (hd.subset (subset_insert K 𝒦))
    obtain ⟨D, hD, hDK⟩ := hK K (mem_insert K 𝒦)
    have hconn : IsPreconnected K := hDK ▸ isPreconnected_rim hD
    have hoff : ∀ D' ∈ 𝒟, Disjoint K (D' '' sphere 0 1) := fun D' hD' =>
      hd (mem_insert K 𝒦) (mem_insert_of_mem K (h𝒟 D' hD').2) fun h => hKn (h ▸ (h𝒟 D' hD').2)
    by_cases hin : ∃ D' ∈ 𝒟, K ⊆ D' '' ball 0 1
    · obtain ⟨D', hD', hKD'⟩ := hin
      refine ⟨𝒟, hfin, fun E hE => ⟨(h𝒟 E hE).1, mem_insert_of_mem K (h𝒟 E hE).2⟩, hdis, ?_⟩
      rintro L (rfl | hL)
      exacts [⟨D', hD', hKD'.trans (image_mono ball_subset_closedBall)⟩, hcov L hL]
    push Not at hin
    have hout : ∀ D' ∈ 𝒟, Disjoint K (D' '' closedBall 0 1) := fun D' hD' =>
      (subset_ball_or_disjoint hX (h𝒟 D' hD').1 hconn (hoff D' hD')).resolve_left (hin D' hD')
    have hrimD : ∀ D' ∈ 𝒟, Disjoint (D' '' sphere 0 1) (D '' sphere 0 1) := fun D' hD' =>
      hDK ▸ (hoff D' hD').symm
    set 𝒟' := {D' ∈ 𝒟 | Disjoint (D' '' sphere 0 1) (D '' closedBall 0 1)}
    refine ⟨insert D 𝒟', (hfin.subset (sep_subset _ _)).insert D, ?_, ?_, ?_⟩
    · rintro E (rfl | hE)
      exacts [⟨hD, hDK ▸ mem_insert K 𝒦⟩, ⟨(h𝒟 E hE.1).1, mem_insert_of_mem K (h𝒟 E hE.1).2⟩]
    · refine (hdis.subset (sep_subset _ _)).insert fun D' hD' _ => ?_
      refine ((subset_ball_or_disjoint hX (h𝒟 D' hD'.1).1 hD.isPreconnected_image
        hD'.2.symm).resolve_left fun h => hin D' hD'.1 ?_)
      rw [← hDK]
      exact (image_mono sphere_subset_closedBall).trans h
    · rintro L (rfl | hL)
      · exact ⟨D, mem_insert D 𝒟', hDK ▸ image_mono sphere_subset_closedBall⟩
      obtain ⟨D', hD', hLD'⟩ := hcov L hL
      by_cases hkeep : Disjoint (D' '' sphere 0 1) (D '' closedBall 0 1)
      · exact ⟨D', mem_insert_of_mem D ⟨hD', hkeep⟩, hLD'⟩
      · have hrim : D' '' sphere 0 1 ⊆ D '' ball 0 1 :=
          (subset_ball_or_disjoint hX hD (isPreconnected_rim (h𝒟 D' hD').1)
            (hrimD D' hD')).resolve_right hkeep
        have hdisc : D' '' closedBall 0 1 ⊆ D '' ball 0 1 := by
          refine (subset_ball_or_disjoint hX hD (h𝒟 D' hD').1.isPreconnected_image
            (by rw [hDK]; exact (hout D' hD').symm)).resolve_right fun h => ?_
          have hne : (D' '' sphere 0 1).Nonempty :=
            (NormedSpace.sphere_nonempty.2 zero_le_one).image _
          obtain ⟨y, hy⟩ := hne
          exact disjoint_left.1 h (image_mono sphere_subset_closedBall hy)
            (image_mono ball_subset_closedBall (hrim hy))
        exact ⟨D, mem_insert D 𝒟', (hLD'.trans hdisc).trans (image_mono ball_subset_closedBall)⟩

omit [T2Space X] in
/-- Of two closed sets with preconnected union and non-empty preconnected intersection each is
preconnected. -/
theorem isPreconnected_left_of_union {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hu : IsPreconnected (A ∪ B)) (hi : IsPreconnected (A ∩ B)) : IsPreconnected A := by
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcov hne hne'
  by_contra hno
  have key : ∀ {t t'}, IsClosed t → IsClosed t' → A ⊆ t ∪ t' → (A ∩ t').Nonempty →
      (A ∩ t).Nonempty → ¬(A ∩ (t ∩ t')).Nonempty → ¬Disjoint (A ∩ B) t' := by
    intro t t' ht ht' hcov hne' hne hno hdisj
    obtain ⟨x, -, h1, h2⟩ := isPreconnected_closed_iff.1 hu (A ∩ t ∪ B) (A ∩ t')
      ((hA.inter ht).union hB) (hA.inter ht') (by
        rintro x (hx | hx)
        · exact (hcov hx).imp (fun h => Or.inl ⟨hx, h⟩) fun h => ⟨hx, h⟩
        · exact Or.inl (Or.inr hx))
      (let ⟨x, hx⟩ := hne; ⟨x, Or.inl hx.1, Or.inl hx⟩)
      (let ⟨x, hx⟩ := hne'; ⟨x, Or.inl hx.1, hx⟩)
    rcases h1 with h1 | h1
    · exact hno ⟨x, h1.1, h1.2, h2.2⟩
    · exact disjoint_left.1 hdisj ⟨h2.1, h1⟩ h2.2
  obtain ⟨u, hu1, hu2⟩ := not_disjoint_iff.1
    (key ht' ht (union_comm t t' ▸ hcov) hne hne' (inter_comm t t' ▸ hno))
  obtain ⟨v, hv1, hv2⟩ := not_disjoint_iff.1 (key ht ht' hcov hne' hne hno)
  obtain ⟨x, hx, hxt⟩ := isPreconnected_closed_iff.1 hi t t' ht ht'
    (inter_subset_left.trans hcov) ⟨u, hu1, hu2⟩ ⟨v, hv1, hv2⟩
  exact hno ⟨x, hx.1, hxt⟩

variable {𝒟 : Set (ℂ → X)}

/-- The complement of the open discs of finitely many disjoint discs in a connected surface is
preconnected. -/
theorem isPreconnected_compl_openDiscs [PreconnectedSpace X] 
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (ℝ × ℝ), x ∈ φ.source)
    (hfin : 𝒟.Finite) (hD : ∀ D ∈ 𝒟, IsEmbeddedDisc D)
    (hd : 𝒟.PairwiseDisjoint fun D => D '' closedBall 0 1) :
    IsPreconnected (⋃ D ∈ 𝒟, D '' ball 0 1)ᶜ := by
  induction 𝒟, hfin using Set.Finite.induction_on with
  | empty => simpa using isPreconnected_univ
  | @insert D 𝒟 hDn hfin ih =>
    have hDm := hD D (mem_insert D 𝒟)
    have ih' := ih (fun E hE => hD E (mem_insert_of_mem D hE)) (hd.subset (subset_insert D 𝒟))
    have hcl : IsClosed (⋃ E ∈ 𝒟, E '' ball 0 1)ᶜ :=
      (isOpen_biUnion fun E hE =>
        (hD E (mem_insert_of_mem D hE)).isOpen_image_ball hX).isClosed_compl
    have hsub : D '' closedBall 0 1 ⊆ (⋃ E ∈ 𝒟, E '' ball 0 1)ᶜ := by
      rw [subset_compl_iff_disjoint_right, disjoint_iUnion₂_right]
      exact fun E hE => (hd (mem_insert D 𝒟) (mem_insert_of_mem D hE)
        fun h => hDn (h ▸ hE)).mono_right (image_mono ball_subset_closedBall)
    rw [biUnion_insert, compl_union, inter_comm, ← sdiff_eq]
    refine isPreconnected_left_of_union (B := D '' closedBall 0 1)
      (hcl.sdiff (hDm.isOpen_image_ball hX)) hDm.isCompact_image.isClosed ?_ ?_
    · rw [show (⋃ E ∈ 𝒟, E '' ball 0 1)ᶜ \ D '' ball 0 1 ∪ D '' closedBall 0 1 =
        (⋃ E ∈ 𝒟, E '' ball 0 1)ᶜ from ?_]
      · exact ih'
      refine Subset.antisymm (union_subset sdiff_subset hsub) fun x hx => ?_
      by_cases h : x ∈ D '' ball 0 1
      · exact Or.inr (image_mono ball_subset_closedBall h)
      · exact Or.inl ⟨hx, h⟩
    · rw [sdiff_inter_right_comm, inter_eq_right.2 hsub, image_closedBall_diff hDm]
      exact isPreconnected_rim hDm

/-- A lift off finitely many disjoint open discs extends over the surface. -/
theorem hasLift_univ_of_compl_openDiscs 
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (ℝ × ℝ), x ∈ φ.source) {c : X → Circle} (hc : Continuous c)
    (hfin : 𝒟.Finite) (hD : ∀ D ∈ 𝒟, IsEmbeddedDisc D)
    (hd : 𝒟.PairwiseDisjoint fun D => D '' closedBall 0 1)
    (hlift : HasLift c (⋃ D ∈ 𝒟, D '' ball 0 1)ᶜ) : HasLift c univ := by
  induction 𝒟, hfin using Set.Finite.induction_on with
  | empty => simpa using hlift
  | @insert D 𝒟 hDn hfin ih =>
    have hDm := hD D (mem_insert D 𝒟)
    refine ih (fun E hE => hD E (mem_insert_of_mem D hE)) (hd.subset (subset_insert D 𝒟)) ?_
    have hcl : IsClosed (⋃ E ∈ 𝒟, E '' ball 0 1)ᶜ :=
      (isOpen_biUnion fun E hE =>
        (hD E (mem_insert_of_mem D hE)).isOpen_image_ball hX).isClosed_compl
    have hsub : D '' closedBall 0 1 ⊆ (⋃ E ∈ 𝒟, E '' ball 0 1)ᶜ := by
      rw [subset_compl_iff_disjoint_right, disjoint_iUnion₂_right]
      exact fun E hE => (hd (mem_insert D 𝒟) (mem_insert_of_mem D hE)
        fun h => hDn (h ▸ hE)).mono_right (image_mono ball_subset_closedBall)
    rw [biUnion_insert, compl_union, inter_comm, ← sdiff_eq] at hlift
    refine (HasLift.union (hcl.sdiff (hDm.isOpen_image_ball hX)) hDm.isCompact_image.isClosed ?_
      hlift (hasLift_image_convex (isCompact_closedBall _ _) (convex_closedBall _ _)
        hDm.continuousOn hDm.injOn hc.continuousOn)).mono fun x hx => ?_
    · rw [sdiff_inter_right_comm, inter_eq_right.2 hsub, image_closedBall_diff hDm]
      exact isPreconnected_rim hDm
    · by_cases h : x ∈ D '' ball 0 1
      · exact Or.inr (image_mono ball_subset_closedBall h)
      · exact Or.inl ⟨hx, h⟩

/-- A map lifts on disjoint discs. -/
theorem hasLift_discs {c : X → Circle} (hc : Continuous c)
    (hfin : 𝒟.Finite) (hD : ∀ D ∈ 𝒟, IsEmbeddedDisc D)
    (hd : 𝒟.PairwiseDisjoint fun D => D '' closedBall 0 1) :
    HasLift c (⋃ D ∈ 𝒟, D '' closedBall 0 1) := by
  induction 𝒟, hfin using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert D 𝒟 hDn hfin ih =>
    have hDm := hD D (mem_insert D 𝒟)
    rw [biUnion_insert]
    refine HasLift.union hDm.isCompact_image.isClosed
      (hfin.isClosed_biUnion fun E hE => (hD E (mem_insert_of_mem D hE)).isCompact_image.isClosed)
      ?_ (hasLift_image_convex (isCompact_closedBall _ _) (convex_closedBall _ _)
        hDm.continuousOn hDm.injOn hc.continuousOn)
      (ih (fun E hE => hD E (mem_insert_of_mem D hE)) (hd.subset (subset_insert D 𝒟)))
    have hdj : Disjoint (D '' closedBall 0 1) (⋃ E ∈ 𝒟, E '' closedBall 0 1) :=
      disjoint_iUnion₂_right.2 fun E hE => hd (mem_insert D 𝒟) (mem_insert_of_mem D hE)
        fun h => hDn (h ▸ hE)
    rw [hdj.inter_eq]
    exact isPreconnected_empty

/-- Let the level `a` be finitely many rims of discs at whose points the surface has one piece
above and one below.  Either every map lifts on the superlevel set or a map that lifts there lifts
on the whole surface. -/
theorem hasLift_dichotomy [PreconnectedSpace X] 
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (ℝ × ℝ), x ∈ φ.source) {f : X → ℝ}
    (hf : Continuous f) {a : ℝ} {𝒦 : Set (Set X)} (hfin : 𝒦.Finite)
    (hK : ∀ K ∈ 𝒦, ∃ D, IsEmbeddedDisc D ∧ D '' sphere 0 1 = K) (hd : 𝒦.PairwiseDisjoint id)
    (hlevel : ⋃₀ 𝒦 = {x | f x = a})
    (hup : ∀ x, f x = a → HasOnePiece f x) (hdown : ∀ x, f x = a → HasOnePiece (fun y => -f y) x) :
    (∀ c : X → Circle, Continuous c → HasLift c {x | a ≤ f x}) ∨
      ∀ c : X → Circle, Continuous c → HasLift c {x | a ≤ f x} → HasLift c univ := by
  obtain ⟨𝒟, h𝒟fin, h𝒟, hdis, hcov⟩ := exists_discs_cover hX hfin hK hd
  have hDm : ∀ D ∈ 𝒟, IsEmbeddedDisc D := fun D hD => (h𝒟 D hD).1
  set C := (⋃ D ∈ 𝒟, D '' ball 0 1)ᶜ
  have hlev : ∀ x, f x = a → ∃ D ∈ 𝒟, x ∈ D '' closedBall 0 1 := fun x hx => by
    obtain ⟨K, hK𝒦, hxK⟩ := hlevel.ge hx
    obtain ⟨D, hD, hKD⟩ := hcov K hK𝒦
    exact ⟨D, hD, hKD hxK⟩
  -- about a point of the level off the open discs
  have hlocal : ∀ x ∈ C, f x = a → ∃ D ∈ 𝒟, ∃ U, IsOpen U ∧ x ∈ U ∧
      x ∈ D '' sphere 0 1 ∧ U ∩ {y | f y = a} ⊆ D '' sphere 0 1 ∧ U ∩ Cᶜ ⊆ D '' ball 0 1 := by
    intro x hxC hxa
    obtain ⟨D, hD, hxD⟩ := hlev x hxa
    have hxr : x ∈ D '' sphere 0 1 := image_closedBall_diff (hDm D hD) ▸
      ⟨hxD, fun h => hxC (mem_biUnion hD h)⟩
    set O := (⋃ K ∈ 𝒦 \ {D '' sphere 0 1}, K)ᶜ ∩ (⋃ E ∈ 𝒟 \ {D}, E '' closedBall 0 1)ᶜ
    have hcK : ∀ K ∈ 𝒦, IsClosed K := fun K hK𝒦 => by
      obtain ⟨E, hE, rfl⟩ := hK K hK𝒦
      exact ((isCompact_sphere _ _).image_of_continuousOn
        (hE.continuousOn.mono sphere_subset_closedBall)).isClosed
    refine ⟨D, hD, O, ((hfin.sdiff).isClosed_biUnion fun K hK' => hcK K hK'.1).isOpen_compl.inter
      ((h𝒟fin.sdiff).isClosed_biUnion fun E hE =>
        (hDm E hE.1).isCompact_image.isClosed).isOpen_compl,
      ⟨?_, ?_⟩, hxr, ?_, ?_⟩
    · simp only [mem_compl_iff, mem_iUnion₂, not_exists]
      exact fun K hK' hxK => disjoint_left.1 (hd hK'.1 (h𝒟 D hD).2 hK'.2) hxK hxr
    · simp only [mem_compl_iff, mem_iUnion₂, not_exists]
      exact fun E hE hxE => disjoint_left.1 (hdis hE.1 hD hE.2) hxE hxD
    · rintro y ⟨hy, hya⟩
      obtain ⟨K, hK𝒦, hyK⟩ := hlevel.ge hya
      by_cases h : K = D '' sphere 0 1
      · exact h ▸ hyK
      · exact absurd (mem_biUnion (show K ∈ 𝒦 \ {D '' sphere 0 1} from ⟨hK𝒦, h⟩) hyK) hy.1
    · rintro y ⟨hy, hyC⟩
      obtain ⟨E, hE, hyE⟩ := mem_iUnion₂.1 (not_not.1 hyC)
      by_cases h : E = D
      · exact h ▸ hyE
      · exact absurd (mem_biUnion (show E ∈ 𝒟 \ {D} from ⟨hE, h⟩)
          (image_mono ball_subset_closedBall hyE)) hy.2
  let side : Bool → Set X := fun b => if b then {y | a ≤ f y} else {y | f y ≤ a}
  let Op : Bool → Set X := fun b => ⋃₀ {N | IsOpen N ∧ C ∩ N ⊆ side b}
  have hOp : ∀ b, IsOpen (Op b) := fun b => isOpen_sUnion fun N hN => hN.1
  have hcover : C ⊆ Op true ∪ Op false := by
    intro x hxC
    rcases lt_trichotomy (f x) a with h | h | h
    · exact Or.inr ⟨{y | f y < a}, ⟨isOpen_lt hf continuous_const, fun y hy =>
        show f y ≤ a from le_of_lt (show f y < a from hy.2)⟩, h⟩
    · obtain ⟨D, hD, U, hU, hxU, hxr, hUL, -⟩ := hlocal x hxC h
      obtain ⟨N, P, hN, hxN, hNU, hP, hPU, hNP⟩ := hup x h U (hU.mem_nhds hxU)
      obtain ⟨N', P', hN', hxN', hN'U, hP', hP'U, hN'P'⟩ := hdown x h U (hU.mem_nhds hxU)
      obtain ⟨z, hz, hxz⟩ := hxr
      have hclo := (hDm D hD).mem_closure_image_ball (mem_sphere_zero_iff_norm.1 hz).le
      rw [hxz] at hclo
      obtain ⟨y, hyN, hyD⟩ :=
        mem_closure_iff.1 hclo (N ∩ N') (hN.inter hN') ⟨hxN, hxN'⟩
      have hya : f y ≠ a := fun hya => by
        have := hUL ⟨hNU hyN.1, hya⟩
        rw [← image_closedBall_diff (hDm D hD)] at this
        exact this.2 hyD
      have hinside : ∀ S, IsPreconnected S → S ⊆ U → (∀ z ∈ S, f z ≠ a) → y ∈ S →
          S ⊆ Cᶜ := fun S hS hSU hSa hyS => by
        refine ((subset_ball_or_disjoint hX (hDm D hD) hS (disjoint_left.2 fun z hz hzr => ?_)
          ).resolve_right fun hdj => disjoint_left.1 hdj hyS (image_mono ball_subset_closedBall hyD)
          ).trans fun z hz hzC => hzC (mem_biUnion hD hz)
        exact hSa z hz (hlevel.le ⟨_, (h𝒟 D hD).2, hzr⟩)
      rcases lt_or_gt_of_ne hya with hlt | hgt
      · refine Or.inl ⟨N', ⟨hN', fun w hw => ?_⟩, hxN'⟩
        show a ≤ f w
        by_contra hwa
        exact hinside P' hP' (fun z hz => (hP'U hz).1)
          (fun z hz => by have := (hP'U hz).2; simp only [h, neg_lt_neg_iff] at this; exact this.ne)
          (hN'P' ⟨hyN.2, show -f x < -f y by rw [h]; linarith⟩)
          (hN'P' ⟨hw.2, show -f x < -f w by rw [h]; linarith⟩) hw.1
      · refine Or.inr ⟨N, ⟨hN, fun w hw => ?_⟩, hxN⟩
        show f w ≤ a
        by_contra hwa
        exact hinside P hP (fun z hz => (hPU hz).1)
          (fun z hz => ((show f x < f z from (hPU hz).2).trans_le' h.ge).ne')
          (hNP ⟨hyN.1, show f x < f y by rw [h]; linarith⟩)
          (hNP ⟨hw.2, show f x < f w by rw [h]; linarith⟩) hw.1
    · exact Or.inl ⟨{y | a < f y}, ⟨isOpen_lt continuous_const hf, fun y hy =>
        show a ≤ f y from le_of_lt (show a < f y from hy.2)⟩, h⟩
  have hnot : ¬(C ∩ (Op true ∩ Op false)).Nonempty := by
    rintro ⟨x, hxC, ⟨N, hN, hxN⟩, N', hN', hxN'⟩
    have hxa : f x = a := le_antisymm (hN'.2 ⟨hxC, hxN'⟩) (hN.2 ⟨hxC, hxN⟩)
    obtain ⟨D, hD, U, hU, hxU, hxr, hUL, hUC⟩ := hlocal x hxC hxa
    obtain ⟨z, hz, hxz⟩ := hxr
    refine (hDm D hD).notMem_interior hX (mem_sphere_zero_iff_norm.1 hz)
      (hxz.symm ▸ mem_interior.2 ⟨U ∩ N ∩ N', fun y hy => ?_, (hU.inter hN.1).inter hN'.1,
        ⟨hxU, hxN⟩, hxN'⟩)
    by_cases hyC : y ∈ C
    · exact image_mono sphere_subset_closedBall
        (hUL ⟨hy.1.1, le_antisymm (hN'.2 ⟨hyC, hy.2⟩) (hN.2 ⟨hyC, hy.1.2⟩)⟩)
    · exact image_mono ball_subset_closedBall (hUC ⟨hy.1.1, hyC⟩)
  have hC : IsPreconnected C := isPreconnected_compl_openDiscs hX h𝒟fin hDm hdis
  by_cases hpos : (C ∩ Op true).Nonempty
  · refine Or.inr fun c hc hl =>
      hasLift_univ_of_compl_openDiscs hX hc h𝒟fin hDm hdis (hl.mono fun x hx => ?_)
    have hempty : ¬(C ∩ Op false).Nonempty := fun h =>
      hnot (hC _ _ (hOp true) (hOp false) hcover hpos h)
    obtain ⟨N, hN, hxN⟩ := (hcover hx).resolve_right fun h => hempty ⟨x, hx, h⟩
    exact hN.2 ⟨hx, hxN⟩
  · refine Or.inl fun c hc => (hasLift_discs hc h𝒟fin hDm hdis).mono fun x (hx : a ≤ f x) => ?_
    rcases hx.eq_or_lt with h | h
    · obtain ⟨D, hD, hxD⟩ := hlev x h.symm
      exact mem_biUnion hD hxD
    · by_cases hxC : x ∈ C
      · obtain ⟨N, hN, hxN⟩ := (hcover hxC).resolve_left fun h' => hpos ⟨x, hxC, h'⟩
        exact absurd (hN.2 ⟨hxC, hxN⟩) (not_le.2 h)
      · obtain ⟨E, hE, hxE⟩ := mem_iUnion₂.1 (not_not.1 hxC)
        exact mem_biUnion hE (image_mono ball_subset_closedBall hxE)

end Manifold3.Sweep
