import Canon.Other.Proofs.Lemmas.Manifold.BallEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Disc
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RegularOnCompact
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs

/-!
# The disc theorem for topological discs

Where `0`-handles can be straightened, two finite families of disjoint topological discs with the
same orientations in a connected oriented three-manifold correspond under an orientation-preserving
homeomorphism. A straightened `0`-handle makes a disc smooth at its centre, the disc theorem for
germs carries one family to the other near the centres, and squeezing each disc inside its image
spreads the agreement over the closed discs.

## Main results

* `exists_disc_subset`: discs of either orientation in an open set;
* `exists_homeomorph_eqOn_discs`: the disc theorem.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

open Smoothing

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [ConnectedSpace M]

/-- A homeomorphism fixed outside a closed disc preserves either orientation. -/
theorem isTopologicallyOrientationPreserving_of_fixed_off_disc {i : E → M}
    (hi : IsOpenEmbedding i) {q : M ≃ₜ M} {b : ℝ} (hq : ∀ y ∉ i '' closedBall 0 b, q y = y)
    (o : ManifoldOrientation (𝓡 3) M) : IsTopologicallyOrientationPreserving o o q := by
  obtain ⟨v, hv⟩ : ∃ v : E, v ∉ closedBall 0 b := by
    by_contra! h
    exact NormedSpace.unbounded_univ ℝ E (isBounded_closedBall.subset fun v _ => h v)
  have hx : i v ∉ i '' closedBall 0 b := fun ⟨w, hw, h⟩ => hv (hi.injective h ▸ hw)
  refine isTopologicallyOrientationPreserving_of_at q.continuous q.injective (x := i v) ?_
  refine ((isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
    (isOrientationPreserving_id o)).at (i v)).congr ?_
  exact eventually_of_mem
    (((isCompact_closedBall (0 : E) b).image hi.continuous).isClosed.isOpen_compl.mem_nhds hx)
    fun y hy => (hq y hy).symm

omit [T2Space M] [ConnectedSpace M] in
/-- Homeomorphisms that move one of finitely many sets within itself and fix the others combine
into one. -/
theorem exists_homeomorph_eqOn_each {k : Type*} [Finite k] (C : k → Set M) (f : k → M ≃ₜ M)
    (ho : ∀ s, ∀ o : ManifoldOrientation (𝓡 3) M, IsTopologicallyOrientationPreserving o o (f s))
    (hmaps : ∀ s, MapsTo (f s) (C s) (C s)) (hfix : ∀ s t, t ≠ s → EqOn (f s) id (C t)) :
    ∃ q : M ≃ₜ M,
      (∀ o : ManifoldOrientation (𝓡 3) M, IsTopologicallyOrientationPreserving o o q) ∧
      ∀ s, EqOn q (f s) (C s) := by
  classical
  have := Fintype.ofFinite k
  suffices h : ∀ S : Finset k, ∃ q : M ≃ₜ M,
      (∀ o : ManifoldOrientation (𝓡 3) M, IsTopologicallyOrientationPreserving o o q) ∧
      ∀ s, (s ∈ S → EqOn q (f s) (C s)) ∧ (s ∉ S → EqOn q id (C s)) by
    obtain ⟨q, hq, hqs⟩ := h Finset.univ
    exact ⟨q, hq, fun s => (hqs s).1 (Finset.mem_univ s)⟩
  intro S
  induction S using Finset.induction with
  | empty =>
    exact ⟨Homeomorph.refl M, fun o => isTopologicallyOrientationPreserving_of_mdifferentiable
      mdifferentiable_id (isOrientationPreserving_id o), fun s => ⟨by simp, fun _ _ _ => rfl⟩⟩
  | insert a S ha ih =>
    obtain ⟨q, hq, hqs⟩ := ih
    refine ⟨(f a).trans q, fun o => (hq o).homeomorph_trans (ho a o),
      fun s => ⟨fun hs x hx => ?_, fun hs x hx => ?_⟩⟩
    · show q (f a x) = f s x
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact (hqs s).2 ha (hmaps s hx)
      · rw [hfix a s (fun e => ha (e ▸ hs)) hx]
        exact (hqs s).1 hs hx
    · rw [Finset.mem_insert, not_or] at hs
      show q (f a x) = x
      rw [hfix a s hs.1 hx]
      exact (hqs s).2 hs.2 hx

/-- A disc is squeezed to a concentric smaller one by a homeomorphism fixing a closed set away
from it. -/
theorem exists_homeomorph_squeeze {i : E → M} (hi : IsOpenEmbedding i) {A : Set M}
    (hA : IsClosed A) (hd : Disjoint (i '' closedBall 0 1) A) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ q : M ≃ₜ M,
      (∀ o : ManifoldOrientation (𝓡 3) M, IsTopologicallyOrientationPreserving o o q) ∧
      (∀ v ∈ closedBall (0 : E) 1, q (i v) = i (ε • v)) ∧ EqOn q id A := by
  obtain ⟨c, hc, hcA⟩ := (isCompact_closedBall (0 : E) 1).exists_cthickening_subset_open
    (hA.isOpen_compl.preimage hi.continuous)
    fun v hv => disjoint_left.1 hd (mem_image_of_mem i hv)
  rw [cthickening_closedBall hc.le zero_le_one] at hcA
  obtain ⟨ρ, hρin, hρout⟩ := exists_radialContraction (n := 3) (a := 1) (b := c + 1) zero_le_one
    (by linarith) hε hε1
  obtain ⟨q, hq, hqfix⟩ := exists_homeomorph_extend hi ρ.toHomeomorph
    (isCompact_closedBall 0 (c + 1)) hρout
  exact ⟨q, isTopologicallyOrientationPreserving_of_fixed_off_disc hi hqfix,
    fun v hv => (hq v).trans (congrArg i (hρin v hv)),
    fun y hy => hqfix y fun ⟨v, hv, h⟩ => hcA hv (show i v ∈ A from h ▸ hy)⟩

omit [ConnectedSpace M] in
/-- Where `0`-handles can be straightened, a disc becomes smooth at its centre by a homeomorphism
fixed outside its closed unit part. -/
theorem exists_homeomorph_regular_centre (H : HandleStraightens 0) {i : E → M}
    (hi : IsOpenEmbedding i) :
    ∃ h : M ≃ₜ M, (∀ y ∉ i '' closedBall 0 1, h y = y) ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (h ∘ i) 0 := by
  set c := chartAt E (i 0)
  obtain ⟨φ, hφ, hφe, hφU, hφ0⟩ := exists_modelSpace_embedding_subset (E := E)
    ((c.open_source.preimage hi.continuous).inter isOpen_ball) (x := (0 : E))
    ⟨mem_chart_source E (i 0), mem_ball_self one_pos⟩
  have hψ : IsOpenEmbedding (i ∘ φ) := hi.comp hφe
  have hsrc : ∀ v, i (φ v) ∈ c.source := fun v => (hφU (mem_range_self v)).1
  have hg : IsOpenEmbedding fun v => c (i (φ v)) := by
    refine ((hψ.toOpenPartialHomeomorph _).trans c).isOpenEmbedding ?_
    ext v
    simpa [OpenPartialHomeomorph.trans_source] using hsrc v
  obtain ⟨g', hg', hrange, ⟨K, hK, hKeq⟩, hcore⟩ := H _ hg fun v hv =>
    absurd hv (by simp [handleEnd])
  let r : E ≃ₜ E := hg'.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr hrange).trans hg.isEmbedding.toHomeomorph.symm)
  have hr : ∀ v, c (i (φ (r v))) = g' v := fun v =>
    congrArg Subtype.val (hg.isEmbedding.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hrange (hg'.isEmbedding.toHomeomorph v)))
  obtain ⟨h, hh, hfix⟩ := exists_homeomorph_extend hψ r hK fun v hv =>
    hg.injective ((hr v).trans (hKeq hv))
  refine ⟨h, fun y hy => hfix y fun ⟨v, _, hv⟩ => hy ⟨φ v, ?_, hv⟩, ?_⟩
  · exact ball_subset_closedBall (hφU (mem_range_self v)).2
  have h0 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g' 0 := hcore (by simp [handleCore])
  have hin : ((h ∘ i) ∘ φ) 0 ∈ c.source := by
    show h (i (φ 0)) ∈ c.source
    rw [← comp_apply (f := i), hh]
    exact hsrc _
  have hcomp : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ((h ∘ i) ∘ φ) 0 := by
    refine (isLocalDiffeomorphAt_of_mem_atlas (chart_mem_atlas E (i 0)) hin).of_comp
      ((h.continuous.comp (hi.continuous.comp hφe.continuous)).continuousAt)
      (h0.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_))
    show c (h ((i ∘ φ) v)) = g' v
    rw [hh]
    exact hr v
  simpa [hφ0] using (hφ 0).of_comp_right hcomp

/-- Finitely many disjoint discs become smooth at their centres together. -/
theorem exists_homeomorph_regular_centres (H : HandleStraightens 0) {k : Type*} [Finite k]
    {i : k → E → M} (hi : ∀ s, IsOpenEmbedding (i s))
    (hd : Pairwise fun s t => Disjoint (i s '' closedBall 0 1) (i t '' closedBall 0 1)) :
    ∃ h : M ≃ₜ M,
      (∀ o : ManifoldOrientation (𝓡 3) M, IsTopologicallyOrientationPreserving o o h) ∧
      ∀ s, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (h ∘ i s) 0 := by
  choose f hf hfd using fun s => exists_homeomorph_regular_centre H (hi s)
  obtain ⟨h, ho, hh⟩ := exists_homeomorph_eqOn_each (fun s => i s '' closedBall 0 1) f
    (fun s o => isTopologicallyOrientationPreserving_of_fixed_off_disc (hi s) (hf s) o)
    (fun s x hx => by_contra fun h => by
      rw [(f s).injective (hf s _ h)] at h
      exact h hx)
    fun s t hst x hx => hf s x (disjoint_left.1 (hd hst) hx)
  refine ⟨h, ho, fun s => (hfd s).congr_of_eventuallyEq ?_⟩
  exact eventually_of_mem (closedBall_mem_nhds (0 : E) one_pos) fun v hv =>
    hh s (mem_image_of_mem (i s) hv)

/-- Finitely many disjoint discs are squeezed together. -/
theorem exists_homeomorph_squeeze_discs {k : Type*} [Finite k] {i : k → E → M}
    (hi : ∀ s, IsOpenEmbedding (i s))
    (hd : Pairwise fun s t => Disjoint (i s '' closedBall 0 1) (i t '' closedBall 0 1))
    {ε : k → ℝ} (hε : ∀ s, 0 < ε s) (hε1 : ∀ s, ε s ≤ 1) :
    ∃ q : M ≃ₜ M,
      (∀ o : ManifoldOrientation (𝓡 3) M, IsTopologicallyOrientationPreserving o o q) ∧
      ∀ s, ∀ v ∈ closedBall (0 : E) 1, q (i s v) = i s (ε s • v) := by
  choose f ho hf hfix using fun s => exists_homeomorph_squeeze (hi s)
    (A := ⋃ (t) (_ : t ≠ s), i t '' closedBall 0 1)
    (isClosed_iUnion_of_finite fun t => isClosed_iUnion_of_finite fun _ =>
      ((isCompact_closedBall (0 : E) 1).image (hi t).continuous).isClosed)
    (disjoint_iUnion₂_right.2 fun t ht => hd ht.symm) (hε s) (hε1 s)
  obtain ⟨q, hq, hqs⟩ := exists_homeomorph_eqOn_each (fun s => i s '' closedBall 0 1) f ho
    (fun s => by
      rintro _ ⟨v, hv, rfl⟩
      rw [hf s v hv]
      refine mem_image_of_mem _ ?_
      rw [mem_closedBall_zero_iff] at hv ⊢
      rw [norm_smul, Real.norm_of_nonneg (hε s).le]
      exact mul_le_one₀ (hε1 s) (norm_nonneg _) hv)
    fun s t ht x hx => hfix s (mem_iUnion₂.2 ⟨t, ht, hx⟩)
  exact ⟨q, hq, fun s v hv => (hqs s (mem_image_of_mem _ hv)).trans (hf s v hv)⟩

/-- The disc theorem, where `0`-handles can be straightened: in a connected oriented three-manifold
two finite families of disjoint topological discs, each pair both preserving or both reversing
orientation, correspond under an orientation-preserving homeomorphism. -/
theorem exists_homeomorph_eqOn_discs (H : HandleStraightens 0) (o : ManifoldOrientation (𝓡 3) M)
    {k : Type*} [Finite k] (i j : k → E → M) (hi : ∀ s, IsOpenEmbedding (i s))
    (hj : ∀ s, IsOpenEmbedding (j s))
    (hor : ∀ s,
      IsTopologicallyOrientationPreserving (standardOrientation 3) o (i s) ∧
          IsTopologicallyOrientationPreserving (standardOrientation 3) o (j s) ∨
        IsTopologicallyOrientationPreserving (standardOrientation 3) (-o) (i s) ∧
          IsTopologicallyOrientationPreserving (standardOrientation 3) (-o) (j s))
    (hdi : Pairwise fun s t => Disjoint (i s '' closedBall 0 1) (i t '' closedBall 0 1))
    (hdj : Pairwise fun s t => Disjoint (j s '' closedBall 0 1) (j t '' closedBall 0 1)) :
    ∃ e : M ≃ₜ M, IsTopologicallyOrientationPreserving o o e ∧
      ∀ s, EqOn (e ∘ i s) (j s) (closedBall 0 1) := by
  obtain ⟨a, hao, had⟩ := exists_homeomorph_regular_centres H hi hdi
  obtain ⟨b, hbo, hbd⟩ := exists_homeomorph_regular_centres H hj hdj
  -- the two germs of a pair made positive by one linear isometry
  have hsmooth : ∀ {h : M ≃ₜ M} {f : E → M} {o' : ManifoldOrientation (𝓡 3) M},
      (∀ o : ManifoldOrientation (𝓡 3) M, IsTopologicallyOrientationPreserving o o h) →
      IsTopologicallyOrientationPreserving (standardOrientation 3) o' f →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (h ∘ f) 0 →
      PreservesOrientationAt (standardOrientation 3) o' (h ∘ f) 0 := fun hh hf hl =>
    ((hh _).homeomorph_comp hf).preservesOrientation (hl.mdifferentiableAt (by simp))
      (bijective_differential hl (by simp))
  have key : ∀ s, ∃ R : E ≃ₗᵢ[ℝ] E,
      PreservesOrientationAt (standardOrientation 3) o (a ∘ i s ∘ R) 0 ∧
        PreservesOrientationAt (standardOrientation 3) o (b ∘ j s ∘ R) 0 := by
    intro s
    rcases hor s with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨.refl ℝ E, hsmooth hao h₁ (had s), hsmooth hbo h₂ (hbd s)⟩
    · refine ⟨PuncturedSum.reflect 2, ?_⟩
      have hR := (PuncturedSum.reflect 2).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
      have aux : ∀ {h : M ≃ₜ M} {f : E → M}, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (h ∘ f) 0 →
          PreservesOrientationAt (standardOrientation 3) (-o) (h ∘ f) 0 →
          PreservesOrientationAt (standardOrientation 3) o (h ∘ f ∘ PuncturedSum.reflect 2) 0 := by
        intro h f hl hp
        have h0 : PuncturedSum.reflect 2 (0 : E) = 0 := map_zero _
        exact PreservesOrientationAt.comp (g := h ∘ f) (o' := -standardOrientation 3)
          (by rw [h0]; exact preservesOrientationAt_neg_left_iff.2 hp)
          (isOrientationPreserving_reflect 2 0)
          (by rw [h0]; exact hl.mdifferentiableAt (by simp))
          ((hR 0).mdifferentiableAt (by simp))
      exact ⟨aux (had s) (hsmooth hao h₁ (had s)), aux (hbd s) (hsmooth hbo h₂ (hbd s))⟩
  choose R hRa hRb using key
  have hloc : ∀ {h : M ≃ₜ M} {f : E → M} (R : E ≃ₗᵢ[ℝ] E),
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (h ∘ f) 0 →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (h ∘ f ∘ R) 0 := fun {h f} R hl =>
    (R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph 0).comp (g := h ∘ f)
      (hg := by
        show IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (h ∘ f) (R 0)
        rwa [map_zero])
  have hcentre : ∀ {i : k → E → M} (h : M ≃ₜ M) (R : k → E ≃ₗᵢ[ℝ] E),
      Pairwise (fun s t => Disjoint (i s '' closedBall 0 1) (i t '' closedBall 0 1)) →
      Injective fun s => (h ∘ i s ∘ R s) 0 := fun h R hd s t e => by
    by_contra hne
    refine disjoint_left.1 (hd hne) ⟨0, mem_closedBall_self zero_le_one, rfl⟩
      ⟨0, mem_closedBall_self zero_le_one, (h.injective ?_).symm⟩
    simpa using e
  obtain ⟨g, hg, hgs⟩ := exists_isCompactlyIsotopicToId_germs (n := 3) (o := o)
    (p := euclideanOrientation 3) (by norm_num) (fun s => hloc (R s) (had s))
    (fun s => hloc (R s) (hbd s)) hRa hRb (hcentre a R hdi) (hcentre b R hdj)
  have hgo : IsOrientationPreserving o o g := hg.isOrientationPreserving
  obtain ⟨Φ, -, -, -, hΦ, -⟩ := hg
  let G : M ≃ₜ M := (Φ 1).toHomeomorph
  have hG : ∀ x, G x = g x := fun x => congrFun hΦ x
  have hGo : IsTopologicallyOrientationPreserving o o G := by
    rw [show (G : M → M) = g from funext hG]
    exact isTopologicallyOrientationPreserving_of_mdifferentiable
      (hΦ ▸ (Φ 1).mdifferentiable (by simp)) hgo
  let e₀ : M ≃ₜ M := (a.trans G).trans b.symm
  have he₀ : IsTopologicallyOrientationPreserving o o e₀ :=
    (hbo o).homeomorph_symm.homeomorph_trans (hGo.homeomorph_trans (hao o))
  have hnear : ∀ s, ∀ᶠ v in 𝓝 (0 : E), e₀ (i s v) = j s v := by
    intro s
    have h : ∀ᶠ v in 𝓝 (0 : E), (g ∘ (a ∘ i s ∘ R s)) ((R s).symm v) =
        (b ∘ j s ∘ R s) ((R s).symm v) :=
      ((R s).symm.continuous.tendsto' 0 0 (map_zero _)).eventually (hgs s)
    filter_upwards [h] with v hv
    show b.symm (G (a (i s v))) = j s v
    rw [hG, b.symm_apply_eq]
    simpa using hv
  choose ε hε hε1 hεeq using fun s => show ∃ ε, 0 < ε ∧ ε ≤ 1 ∧
      ∀ v ∈ closedBall (0 : E) ε, e₀ (i s v) = j s v by
    obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hnear s)
    exact ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _,
      fun v hv => hsub (closedBall_subset_closedBall (min_le_left _ _) hv)⟩
  obtain ⟨q, hqo, hq⟩ := exists_homeomorph_squeeze_discs hi hdi hε hε1
  obtain ⟨q', hq'o, hq'⟩ := exists_homeomorph_squeeze_discs hj hdj hε hε1
  refine ⟨(q.trans e₀).trans q'.symm,
    (hq'o o).homeomorph_symm.homeomorph_trans (he₀.homeomorph_trans (hqo o)), fun s v hv => ?_⟩
  show q'.symm (e₀ (q (i s v))) = j s v
  have hmem : ε s • v ∈ closedBall (0 : E) (ε s) := by
    rw [mem_closedBall_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg (hε s).le]
    exact mul_le_of_le_one_right (hε s).le hv
  rw [q'.symm_apply_eq, hq s v hv, hq' s v hv]
  exact hεeq s _ hmem

omit [T2Space M] [ConnectedSpace M] in
/-- A nonempty open set contains a disc of either orientation. -/
theorem exists_disc_subset (o : ManifoldOrientation (𝓡 3) M) {U : Set M} (hU : IsOpen U) {x : M}
    (hx : x ∈ U) : ∃ i : E → M, IsOpenEmbedding i ∧ range i ⊆ U ∧
      IsTopologicallyOrientationPreserving (standardOrientation 3) o i := by
  let V : TopologicalSpace.Opens M := ⟨U, hU⟩
  obtain ⟨i, hi, -⟩ := exists_isOrientedDisc (m := 2) (o.restrict V) (x := (⟨x, hx⟩ : V))
    BoundarylessManifold.isInteriorPoint
  refine ⟨Subtype.val ∘ i, hU.isOpenEmbedding_subtypeVal.comp hi.isOpenEmbedding,
    range_subset_iff.2 fun v => (i v).2, isTopologicallyOrientationPreserving_of_mdifferentiable
      (((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)).comp
        (hi.isLocalDiffeomorph.mdifferentiable (by simp))) fun v => ?_⟩
  exact PreservesOrientationAt.comp (g := (Subtype.val : V → M))
    (ManifoldOrientation.isOrientationPreserving_restrict o V (i v)) (hi.preservesOrientationAt v)
    (((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)) _)
    ((hi.isLocalDiffeomorph.mdifferentiable (by simp)) v)

end Canon

end
