/-
The variation of the sum over all connected graphs is a multiple of the square of the curvature.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.Variation
import Canon.Lemmas.StatementNotions.AxelrodSinger.LoopStokes

/-!
# The variation of the sum over all connected graphs

Along a polar family with diagonal values the sum of the graph integrals over all connected
trivalent graphs of a degree, those with edges from a vertex to itself included, changes by a
number times the time integral of the square of the curvature of the one-form of the family.  The
number depends only on the Lie algebra with its form and on the degree.  No contraction is asked
to vanish.

## Main results

* `StatementNotions.AxelrodSinger.IsLoopFamily.isFullFaceValue_faceAngularForms`: the full faces.
* `StatementNotions.AxelrodSinger.IsLoopFamily.sum_sub_eq`: the variation for one bundle.
* `StatementNotions.AxelrodSinger.exists_total_variation`: the variation.
-/

open Set Filter MeasureTheory Module Manifold Jacobi Jacobi.PointClusters Jacobi.Diagram
open Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology Interval Classical
open Manifold3.KKT (BlockMap pieceBox pieceWeight IsPieceSupported IsSmoothOnTuples)

noncomputable section

namespace StatementNotions.AxelrodSinger

section Bundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {B : LinearMap.BilinForm ℝ E} {o : Manifold.Orientation (𝓡 3) M}
  {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
  {Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {b : Basis (Fin (finrank ℝ E)) ℝ E}

omit [CompactSpace M] [FiniteDimensional ℝ E] in
/-- **The full faces** give the coefficients of the graphs times the square of the curvature. -/
theorem IsLoopFamily.isFullFaceValue_faceAngularForms {m : ℕ} [NeZero m]
    (h : IsLoopFamily Θ B τ α Ω ρ) (hd : IsFamilyData o τ α)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (ξ : Fin (finrank ℝ E))
    {f₀ : E3 → M} {z : Fin m → M} {ε : ℝ} {φ : (Fin m → M) → ℝ} {U : Set M} {s : M → P.E}
    (he : IsEndParametrisation o f₀) (hε : IsRadius f₀ 1 z ε) (hε2 : ε ≤ 1 / 2)
    (hz : ∀ v, z v ≠ f₀ 0)
    (hzU : ∀ v, ∀ u ∈ Metric.closedBall (placeCentre f₀ (z v)) ε, placeMap f₀ (z v) u ∈ U)
    (hs : IsParallelSection Θ U s) (hφs : IsSmoothOnTuples φ)
    (hφK : IsPieceSupported f₀ z ε φ) {f : BlockMap (place f₀ z)} (hf : f.IsFullFace) (t : ℝ) :
    IsFullFaceValue (f := f) o f₀ z ε φ (faceAngularForms f₀ z f τ α) faceAnomalyCoefficient
      (curvatureSquareForm α t) t := by
  intro D hD _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  have hloop := (Vacuum.isLoopFree_iff D).1 hD
  have hk : 2 ≤ k + 1 := by
    by_contra hlt
    exact hloop (0, 0) (Fin.ext (by omega))
  have hW := Manifold3.KKT.tsupport_pieceWeight he le_rfl hε hφK
  have hγ := h.hasLoopShape_pairFaceForms f he le_rfl hε hz hzU (fun _ _ => Iff.rfl)
    (fun _ hx => Manifold3.KKT.mem_closedBall_of_mem_pieceBox hx) hs hd hb {t}
  have hint := ((h.integrable_colourFace hd (ι := Unit) (f₀ := fun _ => f₀) (z := fun _ => z)
    (ε := fun _ => ε) (w := fun _ => φ) (U := fun _ => U) (s := fun _ => s) (J := {t})
    (fun _ => he) (fun _ => hε) (fun _ => hε2) (fun _ => hz) (fun _ => hzU) (fun _ => hs)
    (fun _ => hφs) (fun _ => hφK) isCompact_singleton D (⇑b) (fun _ => ξ) ()
    (hf.nontrivial hk)).1 t rfl).congr (faceDensity_colouringForms_ae_eq_of_full hγ.colour rfl hW.2
      hD hf (c := fun _ => ξ) fun _ => rfl)
  exact graphFace_faceAngularForms f hf.first_some he le_rfl hε hz (fun _ _ => Iff.rfl)
    (fun _ hx => Manifold3.KKT.mem_closedBall_of_mem_pieceBox hx) hd hD t hW.2 hint

end Bundle

section Sum

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {B : LinearMap.BilinForm ℝ E} {o : Manifold.Orientation (𝓡 3) M}
  {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
  {Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {b : Basis (Fin (finrank ℝ E)) ℝ E} {n : ℕ}

/-- **The variation of the sum over all connected graphs** for one bundle and orthonormal
basis. -/
theorem IsLoopFamily.sum_sub_eq (h : IsLoopFamily Θ B τ α Ω ρ) (hd : IsFamilyData o τ α)
    (hBs : ∀ x y, B x y = B y x) (hinv : IsInvariantUnderAdjointAction I G B)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) {t₀ t₁ : ℝ}
    {J₀ J₁ : Diagram (Fin (2 * (n + 1))) Empty → ℝ}
    (h₀ : ∀ D, D.Connected → IsGraphIntegral I o D B (familySlice Ω t₀) (J₀ D))
    (h₁ : ∀ D, D.Connected → IsGraphIntegral I o D B (familySlice Ω t₁) (J₁ D)) :
    ∑ᶠ D ∈ {D : Diagram (Fin (2 * (n + 1))) Empty | D.Connected}, J₁ D -
        ∑ᶠ D ∈ {D : Diagram (Fin (2 * (n + 1))) Empty | D.Connected}, J₀ D =
      -(∑ D ∈ Vacuum.connected (2 * (n + 1)),
        colourWeight I G D B b * faceAnomalyCoefficient D) *
        ∫ t in t₀..t₁, Manifold.integral (𝓡 3) o (curvatureSquareForm α t) := by
  have := Vacuum.finite_diagram (2 * (n + 1))
  set S : Finset (Diagram (Fin (2 * (n + 1))) Empty) :=
    (Set.toFinite {D : Diagram (Fin (2 * (n + 1))) Empty | D.Connected}).toFinset
  have hS : ∀ D, D ∈ S ↔ D.Connected := fun D => Set.Finite.mem_toFinset _
  have hSl : S.filter (fun D => D.IsLoopFree) = Vacuum.connected (2 * (n + 1)) := by
    ext D
    rw [Finset.mem_filter, hS, Vacuum.mem_connected, and_comm]
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _),
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), ← Finset.sum_sub_distrib]
  obtain ⟨q, hq⟩ : ∃ q : M → P.E, ∀ y, P.proj (q y) = y := P.surjective_proj.hasRightInverse
  choose U s hs hrange using fun z : Fin (2 * (n + 1)) → M =>
    exists_isParallelSection_finite Θ (finite_range z) hq
  obtain ⟨N, f₀, z, ε, w, he, hz, hzU, hw1, hws, hwK⟩ :
      ∃ (N : ℕ) (f₀ : Fin N → E3 → M) (z : Fin N → Fin (2 * (n + 1)) → M) (ε : Fin N → ℝ)
        (w : Fin N → (Fin (2 * (n + 1)) → M) → ℝ),
        (∀ k, IsEndParametrisation o (f₀ k) ∧ IsRadius (f₀ k) 1 (z k) (ε k) ∧ ε k ≤ 1 / 2) ∧
        (∀ k v, z k v ≠ f₀ k 0) ∧
        (∀ k v, ∀ u ∈ Metric.closedBall (placeCentre (f₀ k) (z k v)) (ε k),
          placeMap (f₀ k) (z k v) u ∈ U (z k)) ∧
        (∀ x, ∑ k, w k x = 1) ∧ (∀ k, IsSmoothOnTuples (w k)) ∧
        ∀ k, IsPieceSupported (f₀ k) (z k) (ε k) (w k) := by
    rcases isEmpty_or_nonempty M with hM | hM
    · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0,
        fun k => k.elim0, fun x => isEmptyElim (x 0), fun k => k.elim0, fun k => k.elim0⟩
    exact exists_pieces_within o (fun z _ => U z)
      fun z v => (hs z).1.mem_nhds (hrange z ⟨v, rfl⟩)
  rw [h.sum_sub_eq_full (f₀ := f₀) (z := z) (ε := ε) (w := w) hd hBs hinv hb (fun k => (he k).1)
    (fun k => (he k).2.1) (fun k => (he k).2.2) hz hzU (fun k => hs (z k)) hw1 hws hwK
    isCompact_uIcc (even_two_mul _) Subset.rfl hS (fun D hD => h₀ D ((hS D).1 hD))
    (fun D hD => h₁ D ((hS D).1 hD))
    (fun k f _ => h.hasLoopShape_pairFaceForms f (he k).1 le_rfl (he k).2.1 (hz k) (hzU k)
      (fun _ _ => Iff.rfl) (fun _ hx => Manifold3.KKT.mem_closedBall_of_mem_pieceBox hx) (hs (z k))
      hd hb _)
    (coef := faceAnomalyCoefficient)
    (fun t => (isSmoothForm_curvatureSquareForm hd.smooth_form t).continuousInCharts)
    (fun k _ hne f hf t _ D hD => h.isFullFaceValue_faceAngularForms hd hb hne.some (he k).1
      (he k).2.1 (he k).2.2 (hz k) (hzU k) (hs (z k)) (hws k) (hwK k) hf t D
      (Finset.mem_filter.1 hD).2 ((hS D).1 (Finset.mem_filter.1 hD).1)), hSl]

end Sum

/-- **The variation of the sum over all connected graphs.**  For a Lie algebra with a form and a
degree `l` there is one number `K` such that along every polar family with diagonal values, for
every group with this Lie algebra and invariant inner product and every flat bundle, the sum over
all connected graphs changes by `K` times the time integral of the square of the curvature of the
one-form of the family. -/
theorem exists_total_variation {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Module.Finite ℝ 𝔤]
    (B : LinearMap.BilinForm ℝ 𝔤) (l : ℕ) :
    ∃ K : ℝ, ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Type) [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
      [LieGroup 𝓘(ℝ, E) ∞ G] (e : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ 𝔤)
      (B₀ : LinearMap.BilinForm ℝ E),
      (∀ x y : E, B₀ x y = B (e x) (e y)) →
      (B₀.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B₀ x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B₀) →
      ∀ (X : FramedFlatBundle 𝓘(ℝ, E) G)
        (τ : ℝ → (p : X.manifold.carrier) →
          EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
        (α : ℝ × X.manifold.carrier →
          ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (Ω : ℝ → X.bundle.E → X.bundle.E →
          (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
            [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
        (ρ : ℝ × X.bundle.E →
          (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
        (J₀ J₁ : Diagram (Fin (2 * l)) Empty → ℝ),
        IsFamilyData X.manifold.orientation τ α →
        IsLoopFamily (⟨X.form, X.mem_connections, X.isFlat⟩ :
          X.bundle.flatConnections 𝓘(ℝ, E) (𝓡 X.dim) X.isSmooth) B₀ τ α Ω ρ →
        (∀ D, D.Connected →
          IsGraphIntegral 𝓘(ℝ, E) X.manifold.orientation D B₀ (familySlice Ω 0) (J₀ D)) →
        (∀ D, D.Connected →
          IsGraphIntegral 𝓘(ℝ, E) X.manifold.orientation D B₀ (familySlice Ω 1) (J₁ D)) →
        (namingCount l : ℝ)⁻¹ * ∑ᶠ D ∈ {D : Diagram (Fin (2 * l)) Empty | D.Connected}, J₁ D -
            (namingCount l : ℝ)⁻¹ * ∑ᶠ D ∈ {D : Diagram (Fin (2 * l)) Empty | D.Connected}, J₀ D =
          K * ∫ t in (0 : ℝ)..1,
            Manifold.integral (𝓡 3) X.manifold.orientation (curvatureSquareForm α t) := by
  cases l with
  | zero =>
    refine ⟨0, fun E _ _ _ G _ _ _ _ _ _ e B₀ _ _ X τ α Ω ρ J₀ J₁ _ _ _ _ => ?_⟩
    have hempty : {D : Diagram (Fin (2 * 0)) Empty | D.Connected} = ∅ :=
      Set.eq_empty_of_forall_notMem fun D hD => by
        obtain ⟨v | l⟩ := hD.1
        · exact v.elim0
        · exact l.elim
    rw [hempty, finsum_mem_empty, finsum_mem_empty]
    ring
  | succ n =>
    obtain ⟨a, ha⟩ := exists_algebraWeight B (2 * (n + 1))
    refine ⟨-((namingCount (n + 1) : ℝ)⁻¹ * ∑ D ∈ Vacuum.connected (2 * (n + 1)),
      a D * faceAnomalyCoefficient D),
      fun E _ _ _ G _ _ _ _ _ _ e B₀ hB₀ hB X τ α Ω ρ J₀ J₁ hd h h₀ h₁ => ?_⟩
    obtain ⟨b, hb, hw⟩ := ha E G e B₀ hB₀ hB.1 hB.2.1
    rw [← mul_sub, h.sum_sub_eq hd (fun x y => hB.1.eq x y) hB.2.2 hb h₀ h₁]
    simp only [hw]
    ring

end StatementNotions.AxelrodSinger

end
