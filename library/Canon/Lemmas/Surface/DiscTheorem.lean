/-
The disc theorem on a connected surface: two systems of discs and points of the same size are
exchanged by a homeomorphism of the surface.  Surfaces of the same type are homeomorphic.
-/
import Canon.Surface.Basic
import Canon.Lemmas.Surface.Homogeneous
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Jordan.DiscNormal

/-!
# The disc theorem on a connected surface

Let `M` be a connected Hausdorff space all of whose points are planar (a connected surface
without boundary).  A *disc* of `M` is the image of the open unit disc under an open embedding
of the plane into `M`; its closure is the image of the closed unit disc.

* `Surface.exists_homeomorph_discs`: two systems of `n` discs with pairwise disjoint closures,
  each with a finite set of points off the closed discs, the two point sets of the same size,
  are exchanged by a homeomorphism of `M`.
* `Surface.nonempty_homeomorph_compl_discs`: hence what is left of `M` after removing `n` open
  discs with pairwise disjoint closures and `p` points off them does not depend on the discs and
  the points.
* `Surface.nonempty_homeomorph_of_isOfType`: two spaces of the same type `(g, n, p)` are
  homeomorphic, and `Surface.isOfType_iff_nonempty_homeomorph`: a space has type `(g, n, p)`
  exactly when it is homeomorphic to a given space of that type.

The proof shrinks the discs of the first system radially inside their charts, moves the centres
and the points by homogeneity (`Surface.exists_homeomorph_map_family`), and straightens the
images of the small discs inside the charts of the second system.  The last step rests on the
planar statement `Jordan.exists_homeomorph_image_ball`, a consequence of the Schoenflies
theorem: an embedded closed disc inside a round disc is carried onto a smaller round disc by a
homeomorphism of the plane supported in the round disc.
-/

open Topology Set Metric

namespace Surface

universe u

variable {M : Type u} [TopologicalSpace M]

/-- **Commuting local modifications.**  Let `K j` be a finite family of subsets of a space and
`T j` homeomorphisms such that `T j` carries a subset `A j` of `K j` onto a subset `B j` of
`K j` and fixes every `K i` with `i ≠ j` and a further set `Q` pointwise.  Then one
homeomorphism carries each `A j` onto `B j` and fixes `Q` pointwise. -/
theorem exists_homeomorph_forall_image_eq {ι : Type*} [Finite ι] {Q : Set M} {K A B : ι → Set M}
    (hA : ∀ j, A j ⊆ K j) (hB : ∀ j, B j ⊆ K j) (T : ι → M ≃ₜ M)
    (hT : ∀ j, T j '' A j = B j) (hTK : ∀ i j, i ≠ j → ∀ m ∈ K i, T j m = m)
    (hTQ : ∀ j, ∀ q ∈ Q, T j q = q) :
    ∃ h : M ≃ₜ M, (∀ j, h '' A j = B j) ∧ ∀ q ∈ Q, h q = q := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ h : M ≃ₜ M, (∀ j ∈ s, h '' A j = B j) ∧
      (∀ j, j ∉ s → ∀ m ∈ K j, h m = m) ∧ ∀ q ∈ Q, h q = q := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl M, fun j hj => absurd hj (Finset.notMem_empty j),
        fun _ _ _ _ => rfl, fun _ _ => rfl⟩
    | insert a s ha ih =>
      obtain ⟨h, h1, h2, h3⟩ := ih
      refine ⟨h.trans (T a), fun j hj => ?_, fun j hj m hm => ?_, fun q hq => ?_⟩
      · have hcomp : ⇑(h.trans (T a)) '' A j = T a '' (h '' A j) :=
          (image_image (T a) h (A j)).symm
        rw [hcomp]
        rcases Finset.mem_insert.1 hj with rfl | hjs
        · have hfixA : h '' A j = A j := by
            have : ∀ m ∈ A j, h m = id m := fun m hm => h2 j ha m (hA j hm)
            rw [image_congr this, image_id]
          rw [hfixA, hT j]
        · rw [h1 j hjs]
          have hja : j ≠ a := fun h' => ha (h' ▸ hjs)
          have : ∀ m ∈ B j, T a m = id m := fun m hm => hTK j a hja m (hB j hm)
          rw [image_congr this, image_id]
      · rw [Finset.mem_insert, not_or] at hj
        rw [Homeomorph.trans_apply, h2 j hj.2 m hm]
        exact hTK j a hj.1 m hm
      · rw [Homeomorph.trans_apply, h3 q hq]
        exact hTQ a q hq
  obtain ⟨h, h1, -, h3⟩ := key Finset.univ
  exact ⟨h, fun j => h1 j (Finset.mem_univ j), h3⟩

variable [T2Space M]

/-- An embedded closed disc inside the open round disc of radius `R` of the Euclidean plane is
carried onto the round disc of radius `r < R` by a homeomorphism of the plane that is the
identity outside the round disc of radius `R`. -/
theorem exists_homeomorph_image_ball_euclidean {γ : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2)} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hc : ContinuousOn γ (closedBall 0 1)) (hinj : InjOn γ (closedBall 0 1))
    (hR : MapsTo γ (closedBall 0 1) (ball 0 R)) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      (∀ z, R ≤ ‖z‖ → Ψ z = z) ∧ Ψ '' (γ '' ball 0 1) = ball 0 r := by
  set e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr with he
  have hmem : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 →
      e z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    rwa [e.norm_map]
  obtain ⟨Ψ, hfix, himg⟩ := Jordan.exists_homeomorph_image_ball
    (γ := fun z => e.symm (γ (e z))) hr hrR
    (e.symm.continuous.comp_continuousOn (hc.comp e.continuous.continuousOn hmem))
    (fun z hz w hw hzw => e.injective (hinj (hmem z hz) (hmem w hw) (e.symm.injective hzw)))
    (fun z hz => by
      have := hR (hmem z hz)
      rw [mem_ball_zero_iff] at this ⊢
      rwa [e.symm.norm_map])
  refine ⟨(e.symm.toHomeomorph.trans Ψ).trans e.toHomeomorph, fun z hz => ?_, ?_⟩
  · have h1 : Ψ (e.symm z) = e.symm z := hfix _ (by rwa [e.symm.norm_map])
    change e (Ψ (e.symm z)) = z
    rw [h1, e.apply_symm_apply]
  · have h1 : (fun z : ℂ => e.symm (γ (e z))) '' ball 0 1 = e.symm '' (γ '' ball 0 1) := by
      have h2 : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 = e '' ball (0 : ℂ) 1 := by
        rw [e.image_ball, map_zero]
      rw [h2, image_image, image_image]
    rw [h1] at himg
    have h3 : ⇑((e.symm.toHomeomorph.trans Ψ).trans e.toHomeomorph) =
        fun z => e (Ψ (e.symm z)) := rfl
    rw [h3, ← image_image (fun z => e z) (fun z => Ψ (e.symm z)),
      ← image_image (fun z => Ψ z) (fun z => e.symm z), himg, e.image_ball, map_zero]

/-- **Reshaping a disc inside a chart.**  Let `D` be an open embedding of the plane into a
Hausdorff space, `Q` a closed set disjoint from the image of the closed unit disc, and `γ` an
embedding of the closed unit disc into itself.  Then a homeomorphism of the space that fixes `Q`
pointwise carries the image under `D` of the embedded open disc onto the image of the round open
disc of any radius `r` with `0 < r ≤ 1`. -/
theorem exists_homeomorph_image_chart_ball {D : EuclideanSpace ℝ (Fin 2) → M}
    (hD : IsOpenEmbedding D) {Q : Set M} (hQ : IsClosed Q)
    (hdisj : Disjoint (D '' closedBall 0 1) Q)
    {γ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hc : ContinuousOn γ (closedBall 0 1)) (hinj : InjOn γ (closedBall 0 1))
    (hmaps : MapsTo γ (closedBall 0 1) (closedBall 0 1)) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ T : M ≃ₜ M, T '' (D '' (γ '' ball 0 1)) = D '' ball 0 r ∧ ∀ q ∈ Q, T q = q := by
  -- the closed set `Q` stays off a slightly larger closed disc
  obtain ⟨ε, hε, hεQ⟩ : ∃ ε : ℝ, 0 < ε ∧ Disjoint (D '' closedBall 0 (1 + ε)) Q := by
    have hU : IsOpen (D ⁻¹' Qᶜ) := hQ.isOpen_compl.preimage hD.continuous
    have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ D ⁻¹' Qᶜ :=
      fun v hv hq => disjoint_left.1 hdisj ⟨v, hv, rfl⟩ hq
    obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall 0 1).exists_cthickening_subset_open hU hsub
    rw [cthickening_closedBall hδ.le zero_le_one, add_comm] at hδsub
    refine ⟨δ, hδ, disjoint_left.2 ?_⟩
    rintro _ ⟨v, hv, rfl⟩ hq
    exact hδsub hv hq
  obtain ⟨Ψ, hfix, himg⟩ := exists_homeomorph_image_ball_euclidean hr
    (by linarith : r < 1 + ε) hc hinj
    (fun v hv => closedBall_subset_ball (by linarith) (hmaps hv))
  have hfix' : ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 + ε) → Ψ x = x := by
    intro x hx
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact hfix x hx.le
  refine ⟨transplantHomeomorph hD Ψ (isCompact_closedBall 0 (1 + ε)) hfix', ?_, fun q hq => ?_⟩
  · have key : ∀ X : Set (EuclideanSpace ℝ (Fin 2)),
        transplantHomeomorph hD Ψ (isCompact_closedBall 0 (1 + ε)) hfix' '' (D '' X) =
          D '' (Ψ '' X) := by
      intro X
      rw [image_image, image_image]
      exact image_congr fun x _ => transplantHomeomorph_apply hD Ψ _ hfix' x
    rw [key, himg]
  · exact transplantHomeomorph_of_notMem hD Ψ _ hfix' fun hm => disjoint_left.1 hεQ hm hq

/-- **Reshaping a system of discs.**  Let `D j` be finitely many open embeddings of the plane
into a Hausdorff space whose closed unit discs are pairwise disjoint, `P` a finite set off the
closed discs, and `γ j` embeddings of the closed unit disc into itself.  Then one homeomorphism
of the space that fixes `P` pointwise carries, for every `j`, the image under `D j` of the
embedded open disc `γ j` onto the image of the round open disc of radius `r j`, for any radii
with `0 < r j ≤ 1`. -/
theorem exists_homeomorph_image_chart_balls {n : ℕ}
    {D : Fin n → EuclideanSpace ℝ (Fin 2) → M} (hD : ∀ j, IsOpenEmbedding (D j))
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    {P : Set M} (hPfin : P.Finite) (hP : ∀ j, Disjoint (D j '' closedBall 0 1) P)
    {γ : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hc : ∀ j, ContinuousOn (γ j) (closedBall 0 1)) (hinj : ∀ j, InjOn (γ j) (closedBall 0 1))
    (hmaps : ∀ j, MapsTo (γ j) (closedBall 0 1) (closedBall 0 1)) {r : Fin n → ℝ}
    (hr : ∀ j, 0 < r j) (hr1 : ∀ j, r j ≤ 1) :
    ∃ T : M ≃ₜ M, (∀ j, T '' (D j '' (γ j '' ball 0 1)) = D j '' ball 0 (r j)) ∧
      ∀ q ∈ P, T q = q := by
  have hex : ∀ j, ∃ T : M ≃ₜ M, T '' (D j '' (γ j '' ball 0 1)) = D j '' ball 0 (r j) ∧
      ∀ q ∈ (⋃ i ∈ {i : Fin n | i ≠ j}, D i '' closedBall 0 1) ∪ P, T q = q := by
    intro j
    refine exists_homeomorph_image_chart_ball (hD j) ?_ ?_ (hc j) (hinj j) (hmaps j)
      (hr j) (hr1 j)
    · exact ((Set.toFinite _).isClosed_biUnion fun i _ =>
        ((isCompact_closedBall 0 1).image (hD i).continuous).isClosed).union hPfin.isClosed
    · exact disjoint_union_right.2
        ⟨disjoint_iUnion₂_right.2 fun i hi => hdisj (Ne.symm hi), hP j⟩
  choose T hT hTfix using hex
  refine exists_homeomorph_forall_image_eq (K := fun j => D j '' closedBall 0 1) ?_ ?_ T hT
    ?_ ?_
  · intro j
    refine image_mono ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hmaps j (ball_subset_closedBall hv)
  · intro j
    exact image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (hr1 j)))
  · intro i j hij m hm
    exact hTfix j m (Or.inl (mem_biUnion (show i ∈ {i : Fin n | i ≠ j} from hij) hm))
  · intro j q hq
    exact hTfix j q (Or.inr hq)

/-- **The disc theorem.**  In a connected Hausdorff space all of whose points are planar, let
`D j` and `D' j` be two systems of `n` open embeddings of the plane, each with pairwise
disjoint closed unit discs, and `P`, `P'` finite sets with the same number of points, off the
closed discs of the first and of the second system.  Then a homeomorphism of the space carries
the `j`-th open disc of the first system onto the `j`-th open disc of the second, for every
`j`, and `P` onto `P'`. -/
theorem exists_homeomorph_discs [ConnectedSpace M] (hM : ∀ x : M, IsPlanarAt x) {n : ℕ}
    {D D' : Fin n → EuclideanSpace ℝ (Fin 2) → M} (hD : ∀ j, IsOpenEmbedding (D j))
    (hD' : ∀ j, IsOpenEmbedding (D' j))
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    (hdisj' : Pairwise fun i j => Disjoint (D' i '' closedBall 0 1) (D' j '' closedBall 0 1))
    {P P' : Finset M} (hP : ∀ j, Disjoint (D j '' closedBall 0 1) (P : Set M))
    (hP' : ∀ j, Disjoint (D' j '' closedBall 0 1) (P' : Set M)) (hcard : P.card = P'.card) :
    ∃ h : M ≃ₜ M, (∀ j, h '' (D j '' ball 0 1) = D' j '' ball 0 1) ∧
      h '' (P : Set M) = P' := by
  have h0 : ∀ j, D j 0 ∈ D j '' closedBall 0 1 := fun j =>
    ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  have h0' : ∀ j, D' j 0 ∈ D' j '' closedBall 0 1 := fun j =>
    ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  -- a homeomorphism moving the centres to the centres and the points to the points
  let e : ↥P ≃ ↥P' := Finset.equivOfCardEq hcard
  have hx : Function.Injective (Sum.elim (fun j => D j 0) (fun q : ↥P => (q : M))) := by
    refine Function.Injective.sumElim (fun i j hij => ?_) Subtype.val_injective
      (fun j q hjq => ?_)
    · by_contra hne
      exact disjoint_left.1 (hdisj hne) (h0 i) (hij ▸ h0 j)
    · exact disjoint_left.1 (hP j) (h0 j) (hjq ▸ Finset.mem_coe.2 q.2)
  have hy : Function.Injective
      (Sum.elim (fun j => D' j 0) (fun q : ↥P => ((e q : ↥P') : M))) := by
    refine Function.Injective.sumElim (fun i j hij => ?_)
      (Subtype.val_injective.comp e.injective) (fun j q hjq => ?_)
    · by_contra hne
      exact disjoint_left.1 (hdisj' hne) (h0' i) (hij ▸ h0' j)
    · exact disjoint_left.1 (hP' j) (h0' j) (hjq ▸ Finset.mem_coe.2 (e q).2)
  obtain ⟨h₂, hh₂⟩ := exists_homeomorph_map_family hM (Fin n ⊕ ↥P) _ _ hx hy
  have hc₂ : ∀ j, h₂ (D j 0) = D' j 0 := fun j => hh₂ (Sum.inl j)
  have hp₂ : ∀ q : ↥P, h₂ (q : M) = (e q : M) := fun q => hh₂ (Sum.inr q)
  have hP₂ : h₂ '' (P : Set M) = P' := by
    ext m
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [hp₂ ⟨a, ha⟩]
      exact (e ⟨a, ha⟩).2
    · intro hm
      refine ⟨(e.symm ⟨m, hm⟩ : M), (e.symm ⟨m, hm⟩).2, ?_⟩
      rw [hp₂ (e.symm ⟨m, hm⟩), e.apply_symm_apply]
  -- radii so small that the small discs of the first system land in the discs of the second
  have hρ : ∀ j, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ, h₂ (D j v) ∈ D' j '' ball 0 1 := by
    intro j
    have hU : IsOpen ((fun v => h₂ (D j v)) ⁻¹' (D' j '' ball 0 1)) :=
      ((hD' j).isOpenMap _ isOpen_ball).preimage (h₂.continuous.comp (hD j).continuous)
    have h0U : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        (fun v => h₂ (D j v)) ⁻¹' (D' j '' ball 0 1) := by
      rw [mem_preimage, hc₂ j]
      exact ⟨0, mem_ball_self one_pos, rfl⟩
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU 0 h0U
    refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _, fun v hv => ?_⟩
    exact hεU (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)) hv)
  choose ρ hρ0 hρ1 hρU using hρ
  -- shrink the discs of the first system
  obtain ⟨h₁, hh₁, hh₁P⟩ := exists_homeomorph_image_chart_balls hD hdisj P.finite_toSet hP
    (γ := fun _ => id) (fun _ => continuousOn_id) (fun _ => injOn_id _) (fun _ => mapsTo_id _)
    hρ0 hρ1
  -- the small discs read in the charts of the second system
  set γ : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun j v => Function.invFun (D' j) (h₂ (D j (ρ j • v))) with hγ
  have hspec : ∀ j, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      D' j (γ j v) = h₂ (D j (ρ j • v)) ∧ γ j v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro j v hv
    have hv' : ρ j • v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (ρ j) := by
      rw [mem_closedBall_zero_iff] at hv ⊢
      rw [norm_smul, Real.norm_of_nonneg (hρ0 j).le]
      exact mul_le_of_le_one_right (hρ0 j).le hv
    obtain ⟨w, hw, hwe⟩ := hρU j _ hv'
    have h1 : D' j (γ j v) = h₂ (D j (ρ j • v)) := Function.invFun_eq ⟨w, hwe⟩
    refine ⟨h1, ?_⟩
    have h2 : γ j v = w := (hD' j).injective (h1.trans hwe.symm)
    rw [h2]
    exact hw
  have hγc : ∀ j, ContinuousOn (γ j) (closedBall 0 1) := by
    intro j
    refine (hD' j).isInducing.continuousOn_iff.2 ?_
    refine ContinuousOn.congr (f := fun v => h₂ (D j (ρ j • v))) ?_
      (fun v hv => (hspec j v hv).1)
    exact (h₂.continuous.comp
      ((hD j).continuous.comp (continuous_const_smul (ρ j)))).continuousOn
  have hγinj : ∀ j, InjOn (γ j) (closedBall 0 1) := by
    intro j v hv w hw hvw
    have h1 : h₂ (D j (ρ j • v)) = h₂ (D j (ρ j • w)) := by
      rw [← (hspec j v hv).1, ← (hspec j w hw).1, hvw]
    exact smul_right_injective _ (hρ0 j).ne' ((hD j).injective (h₂.injective h1))
  have hγmaps : ∀ j, MapsTo (γ j) (closedBall 0 1) (closedBall 0 1) :=
    fun j v hv => ball_subset_closedBall (hspec j v hv).2
  have hγimg : ∀ j, D' j '' (γ j '' ball 0 1) = h₂ '' (D j '' ball 0 (ρ j)) := by
    intro j
    have h1 : ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ j) = (fun v => ρ j • v) '' ball 0 1 := by
      rw [image_smul, _root_.smul_ball (hρ0 j).ne', smul_zero, Real.norm_of_nonneg (hρ0 j).le,
        mul_one]
    rw [h1, image_image, image_image, image_image]
    exact image_congr fun v hv => (hspec j v (ball_subset_closedBall hv)).1
  -- straighten them
  obtain ⟨T, hT, hTP⟩ := exists_homeomorph_image_chart_balls hD' hdisj' P'.finite_toSet hP'
    hγc hγinj hγmaps (r := fun _ => 1) (fun _ => one_pos) (fun _ => le_rfl)
  refine ⟨h₁.trans (h₂.trans T), fun j => ?_, ?_⟩
  · have hcomp : ⇑(h₁.trans (h₂.trans T)) '' (D j '' ball 0 1) =
        T '' (h₂ '' (h₁ '' (D j '' ball 0 1))) := by
      rw [image_image T, image_image (fun x => T (h₂ x))]
      rfl
    have h1 := hh₁ j
    rw [image_id] at h1
    rw [hcomp, h1, ← hγimg j, hT j]
  · have hcomp : ⇑(h₁.trans (h₂.trans T)) '' (P : Set M) = T '' (h₂ '' (h₁ '' (P : Set M))) := by
      rw [image_image T, image_image (fun x => T (h₂ x))]
      rfl
    have h1 : h₁ '' (P : Set M) = P := by
      have : ∀ m ∈ (P : Set M), h₁ m = id m := fun m hm => hh₁P m hm
      rw [image_congr this, image_id]
    have h2 : T '' (P' : Set M) = P' := by
      have : ∀ m ∈ (P' : Set M), T m = id m := fun m hm => hTP m hm
      rw [image_congr this, image_id]
    rw [hcomp, h1, hP₂, h2]

/-- In a connected Hausdorff space all of whose points are planar, what is left after removing
`n` open discs with pairwise disjoint closures and a finite set of points off the closed discs
depends, up to homeomorphism, only on `n` and on the number of points. -/
theorem nonempty_homeomorph_compl_discs [ConnectedSpace M] (hM : ∀ x : M, IsPlanarAt x) {n : ℕ}
    {D D' : Fin n → EuclideanSpace ℝ (Fin 2) → M} (hD : ∀ j, IsOpenEmbedding (D j))
    (hD' : ∀ j, IsOpenEmbedding (D' j))
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    (hdisj' : Pairwise fun i j => Disjoint (D' i '' closedBall 0 1) (D' j '' closedBall 0 1))
    {P P' : Finset M} (hP : ∀ j, Disjoint (D j '' closedBall 0 1) (P : Set M))
    (hP' : ∀ j, Disjoint (D' j '' closedBall 0 1) (P' : Set M)) (hcard : P.card = P'.card) :
    Nonempty (↥((⋃ j, D j '' ball 0 1) ∪ (P : Set M))ᶜ ≃ₜ
      ↥((⋃ j, D' j '' ball 0 1) ∪ (P' : Set M))ᶜ) := by
  obtain ⟨h, hh, hhP⟩ := exists_homeomorph_discs hM hD hD' hdisj hdisj' hP hP' hcard
  have himg : h '' ((⋃ j, D j '' ball 0 1) ∪ (P : Set M)) =
      (⋃ j, D' j '' ball 0 1) ∪ (P' : Set M) := by
    rw [image_union, image_iUnion, hhP, iUnion_congr hh]
  refine ⟨h.subtype fun m => ?_⟩
  rw [mem_compl_iff, mem_compl_iff, ← himg, h.injective.mem_set_image]

/-- **The type determines the surface.**  Two spaces of the same type `(g, n, p)` are
homeomorphic: a connected orientable surface of finite type is determined up to homeomorphism by
its genus, the number of its boundary circles and the number of its punctures. -/
theorem nonempty_homeomorph_of_isOfType {S S' : Type*} [TopologicalSpace S]
    [TopologicalSpace S'] {g n p : ℕ} (h : IsOfType S g n p) (h' : IsOfType S' g n p) :
    Nonempty (S ≃ₜ S') := by
  obtain ⟨D, P, hD, hdisj, hP, hcard, ⟨e⟩⟩ := h
  obtain ⟨D', P', hD', hdisj', hP', hcard', ⟨e'⟩⟩ := h'
  have : ConnectedSpace (standard g) :=
    isConnected_iff_connectedSpace.1 (StandardModel.isPathConnected_carrier g).isConnected
  obtain ⟨f⟩ := nonempty_homeomorph_compl_discs
    (show ∀ x : standard g, IsPlanarAt x from fun x => StandardModel.exists_chart g x)
    hD hD' hdisj hdisj' hP hP' (hcard.trans hcard'.symm)
  exact ⟨(e.trans f).trans e'.symm⟩

/-- A space has type `(g, n, p)` exactly when it is homeomorphic to a given space of type
`(g, n, p)`. -/
theorem isOfType_iff_nonempty_homeomorph {S S₀ : Type*} [TopologicalSpace S]
    [TopologicalSpace S₀] {g n p : ℕ} (h₀ : IsOfType S₀ g n p) :
    IsOfType S g n p ↔ Nonempty (S ≃ₜ S₀) :=
  ⟨fun h => nonempty_homeomorph_of_isOfType h h₀, fun ⟨e⟩ => h₀.of_homeomorph e.symm⟩

end Surface
