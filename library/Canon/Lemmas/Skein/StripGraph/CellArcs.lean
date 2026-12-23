/-
Disjoint smooth arcs in a cell of a surface with given pairs of ends.
-/
import Canon.Lemmas.Skein.StripGraph.Arc
import Canon.Lemmas.Skein.StripGraph.Cells
import Canon.Lemmas.Skein.StripGraph.Chords
import Canon.TemperleyLieb.Diagram

/-!
# Planar systems of arcs in a cell

Finitely many points of the boundary of a closed cell of a surface are paired so that no two
pairs are linked, and at each of them there are coordinates in which the open cell is the left
half plane.  The chords of the pairs in the parameter disc are disjoint, so they have disjoint
convex neighbourhoods; their traces in the open cell are connected open sets, and in each of them
the two points are joined by an arc which is straight in the coordinates near its ends.

The pairs of a planar diagram on the two ends of a strip are not linked: disjoint pieces of the
boundary loop of the rectangle join the points of two of them.

## Main results

* `Skein.IsLocalArc.union`: a regular arc away from a closed set stays one after adding it.
* `Skein.exists_cell_arcs`: the arcs.
* `Skein.StripGraph.diagram_unlinked`: the diagrams of a strip are unlinked.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Skein

/-- A regular arc away from a closed set stays one when the closed set is added. -/
theorem IsLocalArc.union {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [T2Space X] {A R : Set X} {y : X} (h : IsLocalArc I A y) (hA : IsClosed A)
    (hR : IsClosed R) (hyA : y ∈ A) (hy : y ∉ R) : IsLocalArc I (A ∪ R) y := by
  obtain ⟨U, γ, hU, hyU, hγ, hreg, hinj, him⟩ := h
  obtain ⟨t, ht, rfl⟩ : y ∈ γ '' Ioo (-1) 1 := him ▸ ⟨hyA, hyU⟩
  obtain ⟨a, ha, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
    (isOpen_Ioo.mem_nhds ht) (hγ.continuous.continuousAt.preimage_mem_nhds
      (hR.isOpen_compl.mem_nhds hy)))
  rw [Real.closedBall_eq_Icc] at hsub
  set K := Icc (-1 : ℝ) 1 ∩ (Ioo (t - a) (t + a))ᶜ
  have hK : IsClosed (γ '' K) :=
    ((isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl).image hγ.continuous).isClosed
  have hI : Icc (t - a) (t + a) ⊆ Ioo (-1 : ℝ) 1 := fun s hs => (hsub hs).1
  refine isLocalArc_of_union ha (R := R ∪ A ∩ (U ∩ (γ '' K)ᶜ)ᶜ) hγ.continuous.continuousOn
    hγ.contMDiffOn (fun s hs => hreg s (hI (Ioo_subset_Icc_self hs)))
    (hinj.mono (hI.trans Ioo_subset_Icc_self))
    (hR.union (hA.inter (hU.inter hK.isOpen_compl).isClosed_compl)) ?_ ?_
  · rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ (hsR | ⟨-, hs'⟩)
    · exact (hsub (Ioo_subset_Icc_self hs)).2 hsR
    · refine hs' ⟨?_, ?_⟩
      · exact (him ▸ mem_image_of_mem γ (hI (Ioo_subset_Icc_self hs)) : γ s ∈ A ∩ U).2
      · rintro ⟨s', hs'K, he⟩
        obtain rfl := hinj hs'K.1 (Ioo_subset_Icc_self (hI (Ioo_subset_Icc_self hs))) he
        exact hs'K.2 hs
  · refine Subset.antisymm ?_ (union_subset ?_ (union_subset subset_union_right
      (inter_subset_left.trans subset_union_left)))
    · rintro x (hx | hx)
      · by_cases hxU : x ∈ U ∩ (γ '' K)ᶜ
        · obtain ⟨s, hs, rfl⟩ : x ∈ γ '' Ioo (-1) 1 := him ▸ ⟨hx, hxU.1⟩
          refine Or.inl ⟨s, ?_, rfl⟩
          by_contra hsI
          exact hxU.2 ⟨s, ⟨Ioo_subset_Icc_self hs, fun h => hsI (Ioo_subset_Icc_self h)⟩, rfl⟩
        · exact Or.inr (Or.inr ⟨hx, hxU⟩)
      · exact Or.inr (Or.inl hx)
    · rintro _ ⟨s, hs, rfl⟩
      exact Or.inl (him ▸ mem_image_of_mem γ (hI hs) : γ s ∈ A ∩ U).1

/-- In a finite disjoint family of closed preconnected sets the component of a point is the set
containing it. -/
theorem connectedComponentIn_iUnion_eq {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {A : ι → Set X} (hA : ∀ i, IsClosed (A i)) (hc : ∀ i, IsPreconnected (A i))
    (hdisj : ∀ i j, A i = A j ∨ Disjoint (A i) (A j)) {i : ι} {x : X} (hx : x ∈ A i) :
    connectedComponentIn (⋃ j, A j) x = A i := by
  refine Subset.antisymm ?_ ((hc i).subset_connectedComponentIn hx (subset_iUnion A i))
  intro y hy
  by_contra hyi
  let R := ⋃ j ∈ {j | A j ≠ A i}, A j
  have hR : IsClosed R := (Set.toFinite _).isClosed_biUnion fun j _ => hA j
  have hsub : connectedComponentIn (⋃ j, A j) x ⊆ A i ∪ R := by
    refine (connectedComponentIn_subset _ _).trans fun z hz => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    by_cases he : A j = A i
    · exact Or.inl (he ▸ hj)
    · exact Or.inr (mem_biUnion (show j ∈ {j | A j ≠ A i} from he) hj)
  have hyR : y ∈ R := (hsub hy).resolve_left hyi
  obtain ⟨z, -, hzi, hzR⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
    (A i) R (hA i) hR hsub
    ⟨x, mem_connectedComponentIn (mem_iUnion.2 ⟨i, hx⟩), hx⟩ ⟨y, hy, hyR⟩
  obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hzR
  exact Set.disjoint_left.1 ((hdisj j i).resolve_left hj) hzj hzi

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- **Arcs in a cell.**  Points of the boundary of a cell, paired without links, with
coordinates in which the open cell is the left half plane, are joined in pairs by disjoint arcs
of the open cell which are regular inside and radii of the coordinates near their ends. -/
theorem exists_cell_arcs {φ : ℂ → F} (hφ : ContinuousOn φ (closedBall 0 1))
    (hinj : InjOn φ (closedBall 0 1)) {ι : Type*} [Finite ι] {p : ι → F}
    (hp : ∀ i, p i ∈ φ '' closedBall 0 1) (hpo : ∀ i, p i ∉ φ '' ball 0 1)
    (hpinj : Function.Injective p) {f : ι → ι} (hff : ∀ i, f (f i) = i) (hfne : ∀ i, f i ≠ i)
    {u : ℂ} (hu : ‖u‖ = 1) {key : ι → ℝ}
    (hkey : ∀ i, key i = (u * Function.invFunOn φ (closedBall 0 1) (p i)).arg)
    (hnc : ∀ i j, j ≠ i → j ≠ f i →
      0 < (key j - key i) * (key j - key (f i)) * ((key (f j) - key i) * (key (f j) - key (f i))))
    {E : ι → OpenPartialHomeomorph F ℂ}
    (hE : ∀ i, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (E i) (E i).source)
    (hE' : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i).symm (E i).target)
    (h0 : ∀ i, (0 : ℂ) ∈ (E i).target) (hEp : ∀ i, (E i).symm 0 = p i)
    (hside : ∀ i, ∀ z ∈ (E i).target, (E i).symm z ∈ φ '' ball 0 1 ↔ z.re < 0) :
    ∃ A : ι → Set F, (∀ i, IsCompact (A i) ∧ IsPreconnected (A i)) ∧
      (∀ i, p i ∈ A i ∧ p (f i) ∈ A i ∧ A i ⊆ φ '' ball 0 1 ∪ {p i, p (f i)}) ∧
      (∀ i j, A i = A j ∨ Disjoint (A i) (A j)) ∧
      (∀ y ∈ ⋃ i, A i, y ∈ φ '' ball 0 1 → IsLocalArc (𝓡 2) (⋃ i, A i) y) ∧
      ∃ δ > 0, ∀ i, ball (0 : ℂ) δ ⊆ (E i).target ∧
        (⋃ j, A j) ∩ (E i).symm '' ball 0 δ =
          (E i).symm '' ((fun x : ℝ => (x : ℂ)) '' Ioc (-δ) 0) := by
  set χ := Function.invFunOn φ (closedBall (0 : ℂ) 1)
  have hχc : ContinuousOn χ (φ '' closedBall 0 1) :=
    Jordan.continuousOn_invFunOn (isCompact_closedBall 0 1) hφ hinj
  have hn : ∀ i, ‖χ (p i)‖ = 1 := fun i => by
    refine le_antisymm (mem_closedBall_zero_iff.1 (Function.invFunOn_mem (hp i)))
      (not_lt.1 fun h => hpo i ⟨_, mem_ball_zero_iff.2 h, Function.invFunOn_eq (hp i)⟩)
  have hχinj : ∀ i j, χ (p i) = χ (p j) → i = j := fun i j h =>
    hpinj (by rw [← Function.invFunOn_eq (hp i), ← Function.invFunOn_eq (hp j)]
              exact congrArg φ h)
  let S : ι → Set ℂ := fun i => segment ℝ (χ (p i)) (χ (p (f i)))
  have hSf : ∀ i, S (f i) = S i := fun i => by simp only [S, hff, segment_symm]
  have hS : ∀ i j, j ≠ i → j ≠ f i → Disjoint (S i) (S j) := fun i j h1 h2 =>
    disjoint_segment_of_unlinked hu (hn i) (hn (f i)) (hn j) (hn (f j))
      (fun h => hfne i (hχinj _ _ h).symm) (by simpa only [← hkey] using hnc i j h1 h2)
  have hScomp : ∀ i, IsCompact (S i) := fun i => by
    simp only [S, segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ q : ι × ι, q.2 ≠ q.1 → q.2 ≠ f q.1 →
      Disjoint (thickening η (S q.1)) (thickening η (S q.2)) := by
    refine eventually_all.2 fun q => ?_
    by_cases h : q.2 ≠ q.1 ∧ q.2 ≠ f q.1
    · obtain ⟨η, hη, hd⟩ :=
        (hS q.1 q.2 h.1 h.2).exists_thickenings (hScomp q.1) (hScomp q.2).isClosed
      filter_upwards [Ioo_mem_nhdsGT hη] with η' hη' _ _
      exact hd.mono (thickening_mono hη'.2.le _) (thickening_mono hη'.2.le _)
    · exact Eventually.of_forall fun η h1 h2 => absurd ⟨h1, h2⟩ h
  obtain ⟨η, hηd, hη⟩ : ∃ η : ℝ, (∀ q : ι × ι, q.2 ≠ q.1 → q.2 ≠ f q.1 →
      Disjoint (thickening η (S q.1)) (thickening η (S q.2))) ∧ 0 < η :=
    (hev.and self_mem_nhdsWithin).exists
  let U : ι → Set F := fun i => φ '' (thickening η (S i) ∩ ball 0 1)
  have hUf : ∀ i, U (f i) = U i := fun i => by simp only [U, hSf]
  have hUball : ∀ i, U i ⊆ φ '' ball 0 1 := fun i => image_mono inter_subset_right
  have hUiff : ∀ i x, x ∈ φ '' ball 0 1 → (x ∈ U i ↔ χ x ∈ thickening η (S i)) := by
    rintro i _ ⟨z, hz, rfl⟩
    rw [show χ (φ z) = z from hinj.leftInvOn_invFunOn (ball_subset_closedBall hz)]
    constructor
    · rintro ⟨w, hw, he⟩
      obtain rfl := hinj (ball_subset_closedBall hw.2) (ball_subset_closedBall hz) he
      exact hw.1
    · exact fun h => ⟨z, ⟨h, hz⟩, rfl⟩
  have hUo : ∀ i, IsOpen (U i) := fun i => by
    have : U i = φ '' ball 0 1 ∩ χ ⁻¹' thickening η (S i) := Subset.antisymm
      (fun x hx => ⟨hUball i hx, (hUiff i x (hUball i hx)).1 hx⟩)
      fun x hx => (hUiff i x hx.1).2 hx.2
    rw [this]
    exact (hχc.mono (image_mono ball_subset_closedBall)).isOpen_inter_preimage
      (isOpen_image_ball hφ hinj) isOpen_thickening
  have hUc : ∀ i, IsPreconnected (U i) := fun i =>
    (((convex_segment _ _).thickening η).inter (convex_ball _ _)).isPreconnected.image _
      (hφ.mono (inter_subset_right.trans ball_subset_closedBall))
  -- coordinates that see only the neighbourhood of their chord
  have hr : ∀ i, ∃ r > 0, ∀ z ∈ ball (0 : ℂ) r, z ∈ (E i).target →
      (E i).symm z ∈ φ '' ball 0 1 → (E i).symm z ∈ U i := by
    intro i
    obtain ⟨V, hV, hpV, hVsub⟩ := mem_nhdsWithin.1 ((hχc _ (hp i)).preimage_mem_nhdsWithin
      (isOpen_thickening.mem_nhds (self_subset_thickening hη (S i) (left_mem_segment ℝ _ _))))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (((E i).continuousAt_symm (h0 i)).preimage_mem_nhds
      (hV.mem_nhds (by rw [hEp]; exact hpV)))
    exact ⟨r, hr, fun z hz _ hzo => (hUiff i _ hzo).2
      (hVsub ⟨hball hz, image_mono ball_subset_closedBall hzo⟩)⟩
  choose r hr0 hrU using hr
  let e : ι → OpenPartialHomeomorph F ℂ := fun i =>
    ((E i).symm.restrOpen (ball 0 (r i)) isOpen_ball).symm
  have harc : ∀ i, ∃ B : Set F, Jordan.IsArc B (p i) (p (f i)) ∧
      B ⊆ U i ∪ {p i, p (f i)} ∧ (∀ y ∈ B, y ∈ U i → IsLocalArc (𝓡 2) B y) ∧
      ∃ δ > 0, ball (0 : ℂ) δ ⊆ (E i).target ∧ ball (0 : ℂ) δ ⊆ (E (f i)).target ∧
        B ∩ (E i).symm '' ball 0 δ = (E i).symm '' ((fun x : ℝ => (x : ℂ)) '' Ioc (-δ) 0) ∧
        B ∩ (E (f i)).symm '' ball 0 δ =
          (E (f i)).symm '' ((fun x : ℝ => (x : ℂ)) '' Ioc (-δ) 0) := by
    intro i
    have hs : ∀ j, U j = U i → ∀ z ∈ (e j).target, (e j).symm z ∈ U i ↔ z.re < 0 := by
      intro j hj z hz
      change (E j).symm z ∈ U i ↔ _
      rw [← hj]
      exact ⟨fun h => (hside j z hz.1).1 (hUball j h), fun h =>
        hrU j z hz.2 hz.1 ((hside j z hz.1).2 h)⟩
    obtain ⟨B, hB, hBsub, hBloc, δ, hδ, hδe, hδf, hBe, hBf⟩ :=
      exists_isArc_straight_ends (hUo i) (hUc i) (e := e i) (f := e (f i))
        ((hE i).mono fun x hx => hx.1) ((hE' i).mono fun z hz => hz.1)
        ((hE (f i)).mono fun x hx => hx.1) ((hE' (f i)).mono fun z hz => hz.1)
        ⟨h0 i, mem_ball_self (hr0 i)⟩ ⟨h0 (f i), mem_ball_self (hr0 (f i))⟩
        (hs i rfl) (hs (f i) (hUf i)) (fun h => hfne i
          (hpinj ((hEp (f i)).symm.trans (h.symm.trans (hEp i)))))
    have hep : ∀ j, (e j).symm 0 = p j := hEp
    rw [hep, hep] at hB hBsub
    exact ⟨B, hB, hBsub, hBloc, δ, hδ, fun z hz => (hδe hz).1, fun z hz => (hδf hz).1, hBe, hBf⟩
  choose B hB hBsub hBloc δ hδ hδe hδf hBe hBf using harc
  -- one arc for each pair
  obtain ⟨n, ⟨idx⟩⟩ := Finite.exists_equiv_fin ι
  let rep : ι → ι := fun i => if idx i ≤ idx (f i) then i else f i
  have hrep : ∀ i, rep i = i ∨ rep i = f i := fun i => by
    simp only [rep]; split_ifs <;> simp
  have hrepf : ∀ i, rep (f i) = rep i := fun i => by
    simp only [rep, hff]
    split_ifs with h1 h2 h2
    · exact idx.injective (le_antisymm h1 h2)
    · rfl
    · rfl
    · exact absurd (le_of_not_ge h1) h2
  let A : ι → Set F := fun i => B (rep i)
  have hAf : ∀ i, A (f i) = A i := fun i => by simp only [A, hrepf]
  have hAB : ∀ i, p i ∈ A i ∧ p (f i) ∈ A i ∧ A i ⊆ U i ∪ {p i, p (f i)} := by
    intro i
    rcases hrep i with h | h <;> simp only [A, h]
    · exact ⟨(hB i).left_mem, (hB i).right_mem, hBsub i⟩
    · have h1 := hBsub (f i)
      have h2 := (hB (f i)).right_mem
      rw [hff] at h1 h2
      exact ⟨h2, (hB (f i)).left_mem, by rwa [hUf, pair_comm] at h1⟩
  have hAcl : ∀ i, IsCompact (A i) ∧ IsPreconnected (A i) := fun i =>
    ⟨(hB _).isCompact, (hB _).isPreconnected⟩
  have hAd : ∀ i j, j ≠ i → j ≠ f i → Disjoint (A i) (A j) := by
    intro i j hji hjfi
    rw [Set.disjoint_left]
    intro x hxi hxj
    have h1 : f j ≠ i := fun h => hjfi (by rw [← h, hff])
    have h2 : f j ≠ f i := fun h => hji (by rw [← hff j, h, hff])
    rcases (hAB i).2.2 hxi with hUi | hi <;> rcases (hAB j).2.2 hxj with hUj | hj
    · obtain ⟨z, hz, rfl⟩ := hUi
      obtain ⟨w, hw, he⟩ := hUj
      obtain rfl := hinj (ball_subset_closedBall hw.2) (ball_subset_closedBall hz.2) he
      exact Set.disjoint_left.1 (hηd (i, j) hji hjfi) hz.1 hw.1
    · rcases hj with rfl | rfl <;> exact hpo _ (hUball i hUi)
    · rcases hi with rfl | rfl <;> exact hpo _ (hUball j hUj)
    · rcases hi with rfl | rfl <;> rcases hj with hj | hj <;> have hj' := hpinj hj <;>
        first
          | exact hji hj'.symm
          | exact hjfi hj'.symm
          | exact h1 hj'.symm
          | exact h2 hj'.symm
  have hrest : ∀ i, ∃ R : Set F, IsClosed R ∧ Disjoint (A i) R ∧ ⋃ j, A j = A i ∪ R := by
    intro i
    refine ⟨⋃ j ∈ {j | j ≠ i ∧ j ≠ f i}, A j,
      (Set.toFinite _).isClosed_biUnion fun j _ => (hAcl j).1.isClosed,
      disjoint_iUnion₂_right.2 fun j hj => hAd i j hj.1 hj.2, Subset.antisymm ?_
        (union_subset (subset_iUnion A i) (iUnion₂_subset fun j _ => subset_iUnion A j))⟩
    refine iUnion_subset fun j => ?_
    by_cases h : j ≠ i ∧ j ≠ f i
    · exact (subset_biUnion_of_mem (u := A) (show j ∈ {j | j ≠ i ∧ j ≠ f i} from h)).trans
        subset_union_right
    · obtain rfl | rfl : j = i ∨ j = f i := by tauto
      · exact subset_union_left
      · rw [hAf]; exact subset_union_left
  refine ⟨A, hAcl, fun i => ⟨(hAB i).1, (hAB i).2.1,
    (hAB i).2.2.trans (union_subset_union_left _ (hUball i))⟩, fun i j => ?_, ?_, ?_⟩
  · by_cases h : j ≠ i ∧ j ≠ f i
    · exact Or.inr (hAd i j h.1 h.2)
    · obtain rfl | rfl : j = i ∨ j = f i := by tauto
      · exact Or.inl rfl
      · exact Or.inl (hAf i).symm
  · intro y hy hyo
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    obtain ⟨R, hR, hdR, heq⟩ := hrest i
    have hyU : y ∈ U (rep i) := by
      refine (hBsub (rep i) hi).resolve_right ?_
      rintro (rfl | rfl) <;> exact hpo _ hyo
    rw [heq]
    exact (hBloc _ y hi hyU).union (hAcl i).1.isClosed hR hi (Set.disjoint_left.1 hdR hi)
  · have hev' : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i, ball (0 : ℂ) d ⊆ (E i).target ∧
        (⋃ j, A j) ∩ (E i).symm '' ball 0 d =
          (E i).symm '' ((fun x : ℝ => (x : ℂ)) '' Ioc (-d) 0) := by
      refine eventually_all.2 fun i => ?_
      obtain ⟨R, hR, hdR, heq⟩ := hrest i
      obtain ⟨d₀, hd₀, hd₀t, hd₀R, hd₀A⟩ : ∃ d₀ > 0, ball (0 : ℂ) d₀ ⊆ (E i).target ∧
          (∀ z ∈ ball (0 : ℂ) d₀, (E i).symm z ∉ R) ∧
          A i ∩ (E i).symm '' ball 0 d₀ =
            (E i).symm '' ((fun x : ℝ => (x : ℂ)) '' Ioc (-d₀) 0) := by
        obtain ⟨D, hD, hDt, hDA⟩ : ∃ D > 0, ball (0 : ℂ) D ⊆ (E i).target ∧
            A i ∩ (E i).symm '' ball 0 D =
              (E i).symm '' ((fun x : ℝ => (x : ℂ)) '' Ioc (-D) 0) := by
          rcases hrep i with h | h
          · exact ⟨δ i, hδ i, hδe i, by simpa only [A, h] using hBe i⟩
          · have h1 := hBf (f i)
            have h2 := hδf (f i)
            rw [hff] at h1 h2
            exact ⟨δ (f i), hδ _, h2, by simpa only [A, h] using h1⟩
        obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1
          (((E i).continuousAt_symm (h0 i)).preimage_mem_nhds (hR.isOpen_compl.mem_nhds
            (by rw [hEp]; exact Set.disjoint_left.1 hdR (hAB i).1)))
        refine ⟨min d D, lt_min hd hD, (ball_subset_ball (min_le_right _ _)).trans hDt,
          fun z hz => hball (ball_subset_ball (min_le_left _ _) hz), Subset.antisymm ?_ ?_⟩
        · rintro _ ⟨hx, z, hz, rfl⟩
          have hzD := ball_subset_ball (min_le_right d D) hz
          obtain ⟨_, ⟨s, hs, rfl⟩, hsz⟩ :=
            hDA.subset ⟨hx, mem_image_of_mem _ hzD⟩
          obtain rfl := (E i).symm.injOn (hDt (by
            rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
            exact ⟨hs.1, by linarith [hs.2]⟩)) (hDt hzD) hsz
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
          exact ⟨_, ⟨s, ⟨hz.1, hs.2⟩, rfl⟩, rfl⟩
        · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
          refine ⟨(hDA.superset ⟨_, ⟨s, ⟨?_, hs.2⟩, rfl⟩, rfl⟩).1, _, ?_, rfl⟩
          · linarith [hs.1, min_le_right d D]
          · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
            exact ⟨hs.1, by linarith [hs.2, lt_min hd hD]⟩
      filter_upwards [Ioo_mem_nhdsGT hd₀] with d hd
      refine ⟨(ball_subset_ball hd.2.le).trans hd₀t, Subset.antisymm ?_ ?_⟩
      · rintro _ ⟨hx, z, hz, rfl⟩
        have hz₀ := ball_subset_ball hd.2.le hz
        rw [heq] at hx
        obtain ⟨_, ⟨s, hs, rfl⟩, hsz⟩ :=
          hd₀A.subset ⟨hx.resolve_right (hd₀R z hz₀), mem_image_of_mem _ hz₀⟩
        obtain rfl := (E i).symm.injOn (hd₀t (by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨hs.1, by linarith [hs.2]⟩)) (hd₀t hz₀) hsz
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
        exact ⟨_, ⟨s, ⟨hz.1, hs.2⟩, rfl⟩, rfl⟩
      · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        refine ⟨mem_iUnion.2 ⟨i, (hd₀A.superset ⟨_, ⟨s, ⟨?_, hs.2⟩, rfl⟩, rfl⟩).1⟩, _, ?_, rfl⟩
        · linarith [hs.1, hd.2]
        · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨hs.1, by linarith [hs.2, hd.1]⟩
    obtain ⟨d, hd, hd0⟩ := (hev'.and self_mem_nhdsWithin).exists
    exact ⟨d, hd0, hd⟩

/-- Disjoint path connected subsets of the closed rectangle join the pairs of a loop of its
boundary which are not linked. -/
theorem exists_disjoint_joins {γ : ℝ → ℝ × ℝ} (hγ : Continuous γ) (h06 : γ 0 = γ 6)
    (hinj : InjOn γ (Ico 0 6)) {a b c d : ℝ} (ha : a ∈ Ioo (0 : ℝ) 6) (hb : b ∈ Ioo (0 : ℝ) 6)
    (hc : c ∈ Ioo (0 : ℝ) 6) (hd : d ∈ Ioo (0 : ℝ) 6)
    (h : 0 < (c - a) * (c - b) * ((d - a) * (d - b))) :
    ∃ K L : Set (ℝ × ℝ), IsPathConnected K ∧ IsPathConnected L ∧ K ⊆ range γ ∧ L ⊆ range γ ∧
      Disjoint K L ∧ γ a ∈ K ∧ γ b ∈ K ∧ γ c ∈ L ∧ γ d ∈ L := by
  wlog hab : a ≤ b generalizing a b
  · obtain ⟨K, L, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := this hb ha (by linarith) (le_of_not_ge hab)
    exact ⟨K, L, h1, h2, h3, h4, h5, h7, h6, h8, h9⟩
  wlog hcd : c ≤ d generalizing c d
  · obtain ⟨K, L, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := this hd hc (by linarith) (le_of_not_ge hcd)
    exact ⟨K, L, h1, h2, h3, h4, h5, h6, h7, h9, h8⟩
  have hpc : ∀ {p q : ℝ}, p ≤ q → IsPathConnected (γ '' Icc p q) := fun h =>
    ((convex_Icc _ _).isPathConnected (nonempty_Icc.2 h)).image hγ
  have hout : ∀ {p q : ℝ}, 0 ≤ p → q ≤ 6 → IsPathConnected (γ '' Icc 0 p ∪ γ '' Icc q 6) :=
    fun hp hq => (hpc hp).union (hpc hq)
      ⟨γ 0, ⟨0, left_mem_Icc.2 hp, rfl⟩, 6, right_mem_Icc.2 hq, h06.symm⟩
  have hdis : ∀ {p q r s : ℝ}, 0 ≤ p → q < r → s < 6 →
      Disjoint (γ '' Icc p q) (γ '' Icc r s) := fun hp hqr hs => by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have := hinj ⟨by linarith [hy.1, hx.1, hx.2], by linarith [hy.2]⟩
      ⟨hp.trans hx.1, by linarith [hx.2, hy.1, hy.2]⟩ he
    linarith [hx.2, hy.1]
  have hdis' : ∀ {p q r s : ℝ}, 0 ≤ p → p < q → r < s → q ≤ r → s ≤ 6 → r < 6 →
      Disjoint (γ '' Icc q r) (γ '' Icc 0 p ∪ γ '' Icc s 6) := fun hp hpq hrs hqr hs hr => by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ (⟨y, hy, he⟩ | ⟨y, hy, he⟩)
    · have := hinj ⟨hy.1, by linarith [hy.2, hx.1, hx.2]⟩ ⟨by linarith [hx.1], hx.2.trans_lt hr⟩ he
      linarith [hx.1, hy.2]
    · rcases hy.2.lt_or_eq with hy6 | hy6
      · have := hinj ⟨by linarith [hy.1, hx.1, hx.2], hy6⟩
          ⟨by linarith [hx.1], hx.2.trans_lt hr⟩ he
        linarith [hx.2, hy.1]
      · rw [hy6, ← h06] at he
        have := hinj ⟨le_rfl, by norm_num⟩ ⟨by linarith [hx.1], hx.2.trans_lt hr⟩ he
        linarith [hx.1]
  have hsub : ∀ s : Set ℝ, γ '' s ⊆ range γ := fun s => image_subset_range γ s
  obtain ⟨ha0, ha6⟩ := ha
  obtain ⟨hb0, hb6⟩ := hb
  obtain ⟨hc0, hc6⟩ := hc
  obtain ⟨hd0, hd6⟩ := hd
  have hne : c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp at h
  rcases hne.1.lt_or_gt with hca | hac
  · rcases hne.2.2.1.lt_or_gt with hda | had
    · exact ⟨_, _, hpc hab, hpc hcd, hsub _, hsub _, (hdis hc0.le hda hb6).symm,
        ⟨a, ⟨le_rfl, hab⟩, rfl⟩, ⟨b, ⟨hab, le_rfl⟩, rfl⟩, ⟨c, ⟨le_rfl, hcd⟩, rfl⟩,
        ⟨d, ⟨hcd, le_rfl⟩, rfl⟩⟩
    · have hbd : b < d := by
        by_contra hdb
        have h1 : 0 < (c - a) * (c - b) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
        have h2 : (d - a) * (d - b) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [not_lt.1 hdb])
        nlinarith
      exact ⟨_, _, hpc hab, hout hc0.le hd6.le, hsub _, union_subset (hsub _) (hsub _),
        hdis' hc0.le hca hbd hab hd6.le hb6, ⟨a, ⟨le_rfl, hab⟩, rfl⟩, ⟨b, ⟨hab, le_rfl⟩, rfl⟩,
        Or.inl ⟨c, ⟨hc0.le, le_rfl⟩, rfl⟩, Or.inr ⟨d, ⟨le_rfl, hd6.le⟩, rfl⟩⟩
  · rcases hne.2.1.lt_or_gt with hcb | hbc
    · have hdb : d < b := by
        by_contra hdb
        have h1 : (c - a) * (c - b) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
        have h2 : 0 ≤ (d - a) * (d - b) :=
          mul_nonneg (by linarith) (by linarith [not_lt.1 hdb])
        nlinarith
      exact ⟨_, _, hout ha0.le hb6.le, hpc hcd, union_subset (hsub _) (hsub _), hsub _,
        (hdis' ha0.le hac hdb hcd hb6.le hd6).symm, Or.inl ⟨a, ⟨ha0.le, le_rfl⟩, rfl⟩,
        Or.inr ⟨b, ⟨le_rfl, hb6.le⟩, rfl⟩, ⟨c, ⟨le_rfl, hcd⟩, rfl⟩, ⟨d, ⟨hcd, le_rfl⟩, rfl⟩⟩
    · exact ⟨_, _, hpc hab, hpc hcd, hsub _, hsub _, hdis ha0.le hbc hd6,
        ⟨a, ⟨le_rfl, hab⟩, rfl⟩, ⟨b, ⟨hab, le_rfl⟩, rfl⟩, ⟨c, ⟨le_rfl, hcd⟩, rfl⟩,
        ⟨d, ⟨hcd, le_rfl⟩, rfl⟩⟩

namespace StripGraph

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The pairs of a planar diagram on the two ends of a strip are not linked on the boundary
circle of the strip. -/
theorem diagram_unlinked [T2Space F] {nV nE : ℕ} (G : StripGraph F nV nE) (colour : Fin nE → ℕ)
    (e : Fin nE) (D : TemperleyLiebB.Diagram (colour e) (colour e)) {φ : ℂ → F}
    (hφ : ContinuousOn φ (closedBall 0 1)) (hinj : InjOn φ (closedBall 0 1))
    (him : φ '' closedBall 0 1 = G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1))
    (him' : φ '' ball 0 1 = G.strip e '' (Ioo 0 1 ×ˢ Ioo (-1) 1))
    {key : Fin (colour e) ⊕ Fin (colour e) → ℝ}
    (hkey : ∀ i, key i =
      (1 * Function.invFunOn φ (closedBall 0 1) (G.diagramPoint colour e i)).arg)
    {x y : Fin (colour e) ⊕ Fin (colour e)} (hyx : y ≠ x) (hyfx : y ≠ D.1 x) :
    0 < (key y - key x) * (key y - key (D.1 x)) *
      ((key (D.1 y) - key x) * (key (D.1 y) - key (D.1 x))) := by
  obtain ⟨hff, hfne, hplanar⟩ := D.2
  set χ := Function.invFunOn φ (closedBall (0 : ℂ) 1)
  -- the loop around the rectangle
  let γ : ℝ → ℝ × ℝ := fun u =>
    (max 0 (min 1 (min (u - 2) (6 - u))), max (-1) (min 1 (min (u - 1) (4 - u))))
  have hγ : Continuous γ := by fun_prop
  have hγR : range γ ⊆ Icc 0 1 ×ˢ Icc (-1) 1 := by
    rintro _ ⟨u, rfl⟩
    exact ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
      le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have h06 : γ 0 = γ 6 := by norm_num [γ]
  have hb1 : ∀ u ∈ Icc (0 : ℝ) 2, γ u = (0, u - 1) := fun u hu => by
    obtain ⟨h1, h2⟩ := hu
    simp only [γ, Prod.mk.injEq]
    rw [min_eq_left (by linarith : u - 2 ≤ 6 - u), min_eq_right (by linarith : u - 2 ≤ 1),
      max_eq_left (by linarith : u - 2 ≤ 0), min_eq_left (by linarith : u - 1 ≤ 4 - u),
      min_eq_right (by linarith : u - 1 ≤ 1), max_eq_right (by linarith : -1 ≤ u - 1)]
    exact ⟨rfl, rfl⟩
  have hb2 : ∀ u ∈ Icc (2 : ℝ) 3, γ u = (u - 2, 1) := fun u hu => by
    obtain ⟨h1, h2⟩ := hu
    simp only [γ, Prod.mk.injEq]
    rw [min_eq_left (by linarith : u - 2 ≤ 6 - u), min_eq_right (by linarith : u - 2 ≤ 1),
      max_eq_right (by linarith : 0 ≤ u - 2),
      min_eq_left (le_min (by linarith) (by linarith) : (1 : ℝ) ≤ min (u - 1) (4 - u)),
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    exact ⟨rfl, rfl⟩
  have hb3 : ∀ u ∈ Icc (3 : ℝ) 5, γ u = (1, 4 - u) := fun u hu => by
    obtain ⟨h1, h2⟩ := hu
    simp only [γ, Prod.mk.injEq]
    rw [min_eq_left (le_min (by linarith) (by linarith) : (1 : ℝ) ≤ min (u - 2) (6 - u)),
      max_eq_right (zero_le_one' ℝ), min_eq_right (by linarith : 4 - u ≤ u - 1),
      min_eq_right (by linarith : 4 - u ≤ 1), max_eq_right (by linarith : -1 ≤ 4 - u)]
    exact ⟨rfl, rfl⟩
  have hb4 : ∀ u ∈ Icc (5 : ℝ) 6, γ u = (6 - u, -1) := fun u hu => by
    obtain ⟨h1, h2⟩ := hu
    simp only [γ, Prod.mk.injEq]
    rw [min_eq_right (by linarith : 6 - u ≤ u - 2), min_eq_right (by linarith : 6 - u ≤ 1),
      max_eq_right (by linarith : 0 ≤ 6 - u), min_eq_right (by linarith : 4 - u ≤ u - 1),
      min_eq_right (by linarith : 4 - u ≤ 1), max_eq_left (by linarith : 4 - u ≤ -1)]
    exact ⟨rfl, rfl⟩
  let back : ℝ × ℝ → ℝ := fun q =>
    if q.1 = 0 then q.2 + 1 else if q.1 = 1 then 4 - q.2 else if q.2 = 1 then q.1 + 2 else 6 - q.1
  have hinv : LeftInvOn back γ (Ico 0 6) := by
    intro u hu
    obtain ⟨hu0, hu6⟩ := hu
    rcases le_or_gt u 2 with h2 | h2
    · rw [hb1 u ⟨hu0, h2⟩]; simp [back]
    rcases lt_or_ge u 3 with h3 | h3
    · rw [hb2 u ⟨h2.le, h3.le⟩]
      simp only [back]
      rw [if_neg (by linarith), if_neg (by linarith), if_pos trivial]
      ring
    rcases le_or_gt u 5 with h5 | h5
    · rw [hb3 u ⟨h3, h5⟩]; simp [back]
    · rw [hb4 u ⟨h5.le, hu6.le⟩]
      simp only [back]
      rw [if_neg (by linarith), if_neg (by linarith), if_neg (by norm_num)]
      ring
  -- the points on the loop
  let w : Fin (colour e) ⊕ Fin (colour e) → ℝ :=
    Sum.elim (fun k => 1 + cableCentre _ k) fun k => 4 - cableCentre _ k
  have hw : ∀ i, w i ∈ Ioo (0 : ℝ) 6 := by
    rintro (k | k) <;> obtain ⟨h1, h2⟩ := cableCentre_mem_Ioo k <;>
      simp only [w, Sum.elim_inl, Sum.elim_inr] <;> constructor <;> linarith
  have hγw : ∀ i, G.strip e (γ (w i)) = G.diagramPoint colour e i := by
    rintro (k | k) <;> obtain ⟨h1, h2⟩ := cableCentre_mem_Ioo k
    · simp [w, hb1 (1 + cableCentre _ k) ⟨by linarith, by linarith⟩, diagramPoint, endPoint]
    · simp [w, hb3 (4 - cableCentre _ k) ⟨by linarith, by linarith⟩, diagramPoint, endPoint]
  have hwmono : ∀ i j, w i < w j →
      TemperleyLiebB.boundaryPos i < TemperleyLiebB.boundaryPos j := by
    rintro (k | k) (l | l) h <;> simp only [w, Sum.elim_inl, Sum.elim_inr] at h <;>
      simp only [TemperleyLiebB.boundaryPos] <;>
      obtain ⟨h1, h2⟩ := cableCentre_mem_Ioo k <;> obtain ⟨h3, h4⟩ := cableCentre_mem_Ioo l
    · exact (strictMono_cableCentre _).lt_iff_lt.1 (by linarith)
    · omega
    · linarith
    · have := (strictMono_cableCentre (colour e)).lt_iff_lt.1
        (show cableCentre _ l < cableCentre _ k by linarith)
      have := Fin.lt_def.1 this
      omega
  have hwinj : Function.Injective w := fun i j h => by
    have hp : G.diagramPoint colour e i = G.diagramPoint colour e j := by rw [← hγw, ← hγw, h]
    exact G.diagramPoint_injective colour e hp
  -- on the loop the pairs are not linked
  have hins : ∀ s t r : ℝ, r ≠ s → r ≠ t →
      ((r - s) * (r - t) < 0 ↔ (s < r ∧ r < t) ∨ (t < r ∧ r < s)) := by
    intro s t r h1 h2
    rcases h1.lt_or_gt with h1 | h1 <;> rcases h2.lt_or_gt with h2 | h2
    · exact iff_of_false (mul_pos_of_neg_of_neg (by linarith) (by linarith)).le.not_gt
        (by rintro (h | h) <;> linarith)
    · exact iff_of_true (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (Or.inr ⟨h2, h1⟩)
    · exact iff_of_true (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (Or.inl ⟨h1, h2⟩)
    · exact iff_of_false (mul_pos (by linarith) (by linarith)).le.not_gt
        (by rintro (h | h) <;> linarith)
  have hfyx : D.1 y ≠ x := fun h => hyfx (by rw [← h, hff])
  have hfyfx : D.1 y ≠ D.1 x := fun h => hyx (by rw [← hff y, h, hff])
  have hwpos : 0 < (w y - w x) * (w y - w (D.1 x)) *
      ((w (D.1 y) - w x) * (w (D.1 y) - w (D.1 x))) := by
    have hP := hins _ _ _ (hwinj.ne hyx) (hwinj.ne hyfx)
    have hQ := hins _ _ _ (hwinj.ne hfyx) (hwinj.ne hfyfx)
    have hno : ∀ i j, w i < w j → w j < w (D.1 i) → w (D.1 i) < w (D.1 j) → False :=
      fun i j h1 h2 h3 => hplanar i j (hwmono _ _ h1) (hwmono _ _ h2) (hwmono _ _ h3)
    have h1 := mul_ne_zero (sub_ne_zero.2 (hwinj.ne hyx)) (sub_ne_zero.2 (hwinj.ne hyfx))
    have h2 := mul_ne_zero (sub_ne_zero.2 (hwinj.ne hfyx)) (sub_ne_zero.2 (hwinj.ne hfyfx))
    rcases h1.lt_or_gt with h1 | h1 <;> rcases h2.lt_or_gt with h2 | h2
    · exact mul_pos_of_neg_of_neg h1 h2
    · exfalso
      have hi := hP.1 h1
      have ho := mt hQ.2 h2.le.not_gt
      push Not at ho
      rcases hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rcases lt_or_gt_of_ne (hwinj.ne hfyx) with hc | hc
        · exact hno (D.1 y) x hc (by rwa [hff]) (by rwa [hff])
        · exact hno x y ha hb ((ho.1 hc).lt_of_ne' (hwinj.ne hfyfx))
      · rcases lt_or_gt_of_ne (hwinj.ne hfyfx) with hc | hc
        · exact hno (D.1 y) (D.1 x) hc (by rwa [hff]) (by rw [hff, hff]; exact hb)
        · exact hno (D.1 x) y ha (by rwa [hff])
            (by rw [hff]; exact (ho.2 hc).lt_of_ne' (hwinj.ne hfyx))
    · exfalso
      have hi := hQ.1 h2
      have ho := mt hP.2 h1.le.not_gt
      push Not at ho
      rcases hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rcases lt_or_gt_of_ne (hwinj.ne hyx) with hc | hc
        · exact hno y x hc ha hb
        · exact hno x (D.1 y) ha hb (by rw [hff]; exact (ho.1 hc).lt_of_ne' (hwinj.ne hyfx))
      · rcases lt_or_gt_of_ne (hwinj.ne hyfx) with hc | hc
        · exact hno y (D.1 x) hc ha (by rwa [hff])
        · exact hno (D.1 x) (D.1 y) ha (by rwa [hff])
            (by rw [hff, hff]; exact (ho.2 hc).lt_of_ne' (hwinj.ne hyx))
    · exact mul_pos h1 h2
  -- hence they are not linked on the circle
  obtain ⟨K, L, hK, hL, hKγ, hLγ, hKL, hxK, hfxK, hyL, hfyL⟩ :=
    exists_disjoint_joins hγ h06 hinv.injOn (hw x) (hw (D.1 x)) (hw y) (hw (D.1 y)) hwpos
  have hsd : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, G.strip e q ∈ φ '' closedBall 0 1 :=
    fun q hq => him ▸ mem_image_of_mem _ hq
  have hT : ContinuousOn (fun q => χ (G.strip e q)) (Icc 0 1 ×ˢ Icc (-1) 1) :=
    (Jordan.continuousOn_invFunOn (isCompact_closedBall 0 1) hφ hinj).comp
      (G.contMDiffOn_strip e).continuousOn hsd
  have hTinj : InjOn (fun q => χ (G.strip e q)) (Icc 0 1 ×ˢ Icc (-1) 1) := by
    intro q hq q' hq' h
    refine (G.strip_injective e e q hq q' hq' ?_).2
    rw [← Function.invFunOn_eq (hsd q hq), ← Function.invFunOn_eq (hsd q' hq')]
    exact congrArg φ h
  have hmem : ∀ i, G.diagramPoint colour e i ∈ φ '' closedBall 0 1 := fun i => by
    rw [← hγw]
    exact hsd _ (hγR (mem_range_self _))
  have hn : ∀ i, ‖χ (G.diagramPoint colour e i)‖ = 1 := by
    intro i
    refine le_antisymm (mem_closedBall_zero_iff.1 (Function.invFunOn_mem (hmem i)))
      (not_lt.1 fun h => ?_)
    have hin : G.diagramPoint colour e i ∈ φ '' ball 0 1 :=
      ⟨_, mem_ball_zero_iff.2 h, Function.invFunOn_eq (hmem i)⟩
    rw [him', ← hγw] at hin
    obtain ⟨q, hq, hqe⟩ := hin
    have h' := (G.strip_injective e e q (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq) _
      (hγR (mem_range_self _)) hqe).2
    have h1 := hq.1
    rw [h'] at h1
    rcases i with k | k <;> obtain ⟨h2, h3⟩ := cableCentre_mem_Ioo k <;>
      simp only [w, Sum.elim_inl, Sum.elim_inr] at h1
    · simp [hb1 (1 + cableCentre _ k) ⟨by linarith, by linarith⟩] at h1
    · simp [hb3 (4 - cableCentre _ k) ⟨by linarith, by linarith⟩] at h1
  have hkinj : Function.Injective key := fun i j h => by
    refine G.diagramPoint_injective colour e ?_
    rw [← Function.invFunOn_eq (hmem i), ← Function.invFunOn_eq (hmem j)]
    refine congrArg φ ?_
    change χ _ = χ _
    simp only [hkey, one_mul] at h
    rw [← Complex.norm_mul_exp_arg_mul_I (χ _), ← Complex.norm_mul_exp_arg_mul_I
      (χ (G.diagramPoint colour e j)), h, hn, hn]
  refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (Ne.symm (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.2 (hkinj.ne hyx)) (sub_ne_zero.2 (hkinj.ne hyfx)))
    (mul_ne_zero (sub_ne_zero.2 (hkinj.ne hfyx)) (sub_ne_zero.2 (hkinj.ne hfyfx)))))
  simp only [hkey] at h
  have hmemT : ∀ {S : Set (ℝ × ℝ)} i, γ (w i) ∈ S →
      χ (G.diagramPoint colour e i) ∈ (fun q => χ (G.strip e q)) '' S := fun i hi =>
    ⟨_, hi, congrArg χ (hγw i)⟩
  have hball : ∀ {S : Set (ℝ × ℝ)}, S ⊆ range γ →
      (fun q => χ (G.strip e q)) '' S ⊆ closedBall 0 1 := fun hS =>
    image_subset_iff.2 fun q hq => Function.invFunOn_mem (hsd q (hγR (hS hq)))
  obtain ⟨z, hzK, hzL⟩ := inter_nonempty_of_linked norm_one (hn x) (hn _) (hn y) (hn _) h
    (hK.image' (hT.mono (hKγ.trans hγR))) (hL.image' (hT.mono (hLγ.trans hγR)))
    (hball hKγ) (hball hLγ) (hmemT x hxK) (hmemT _ hfxK) (hmemT y hyL) (hmemT _ hfyL)
  obtain ⟨q, hq, rfl⟩ := hzK
  obtain ⟨q', hq', he⟩ := hzL
  obtain rfl := hTinj (hγR (hLγ hq')) (hγR (hKγ hq)) he
  exact Set.disjoint_left.1 hKL hq hq'

end StripGraph

end Skein
