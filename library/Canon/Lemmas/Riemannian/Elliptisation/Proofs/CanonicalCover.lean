/-
Closed three-manifolds whose points are neck centres or cap points.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Chart
import Canon.Lemmas.Riemannian.Elliptisation.ProjectiveSpaceForm
import Canon.Lemmas.Riemannian.Elliptisation.Proofs.IrreducibleCovering
import Canon.Lemmas.Riemannian.Surgery.Existence.CanonicalNeighbourhood

/-!
# Manifolds whose points are neck centres or cap points

A closed three-manifold in which every point has a neck or a cap as canonical neighbourhood is
covered by finitely many of them; in the charts `neckChart` these are the data of
`NecksCaps.isSphericalSpaceForm_of_necks_of_finite_or_isIrreducible`, as good necks that meet are
graphs over each other
(`exists_neckChart_graphs`).

* `Riemannian.Surgery.collar_of_cap`: the collar beyond the neck that bounds a cap.
* `Riemannian.Surgery.exists_isSphericalSpaceForm_of_lifted_necks`: the same when only an
  injective image of a part of the manifold carries the metric and the necks.
* `Riemannian.Surgery.exists_isSphericalSpaceForm_of_neck_or_cap`: with finite fundamental group
  the manifold is a spherical space form once `ε` is small.
-/

open Bundle Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- The closed models of the two kinds of caps: the sphere and the projective space. -/
private abbrev CapModel : Bool → Type
  | false => sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  | true => FinRealProjectiveSpace 3

private instance : ∀ b, TopologicalSpace (CapModel b)
  | false => inferInstanceAs (TopologicalSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  | true => inferInstanceAs (TopologicalSpace (FinRealProjectiveSpace 3))

private instance : ∀ b, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (CapModel b)
  | false =>
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  | true => inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3)) (FinRealProjectiveSpace 3))

private instance : ∀ b, IsManifold (𝓡 3) ∞ (CapModel b)
  | false => inferInstanceAs (IsManifold (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  | true => inferInstanceAs (IsManifold (𝓡 3) ∞ (FinRealProjectiveSpace 3))

private instance : ∀ b, T2Space (CapModel b)
  | false => inferInstanceAs (T2Space (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  | true => inferInstanceAs (T2Space (FinRealProjectiveSpace 3))

private instance : ∀ b, CompactSpace (CapModel b)
  | false => inferInstanceAs (CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  | true => inferInstanceAs (CompactSpace (FinRealProjectiveSpace 3))

private instance : ∀ b, PathConnectedSpace (CapModel b)
  | false => isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  | true =>
    have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
    (FinRealProjectiveSpace.surjective_proj 3).pathConnectedSpace
      (FinRealProjectiveSpace.continuous_proj 3)

/-- The collar up to height one beyond the middle of the neck that bounds a cap. -/
theorem collar_of_cap {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M]
    [IsManifold (𝓡 3) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {ε Q : ℝ} {φ : Space 3 → M} {K : Set M} (hφ : IsNeck g ε Q φ) (hε2 : ε < 2)
    (hout : Disjoint (φ '' {y ∈ shell 3 ε⁻¹ | 1 < ‖y‖}) K) (hrim : φ '' sphere 0 1 ⊆ K) :
    NecksCaps.IsProductBetween (sphere (0 : Space 3) 1) (neckChart ε 0 φ '' univ ×ˢ Icc 0 1)
        (φ '' sphere 0 1) (range fun v => neckChart ε 0 φ (v, 1)) ∧
      K ∩ neckChart ε 0 φ '' univ ×ˢ Icc 0 1 = φ '' sphere 0 1 ∧
      ∀ v, neckChart ε 0 φ (v, 1) ∉ K := by
  have hε := hφ.quality_pos
  have hc := hφ.isOpenEmbedding_neckChart hε2 0
  have hA : (range fun v => neckChart ε 0 φ (v, 0)) = φ '' sphere 0 1 := by
    simp [neckChart, neckHeight, image_eq_range]
  have hpos : ∀ v t, 0 < t → neckChart ε 0 φ (v, t) ∉ K := fun v t ht hK => by
    refine disjoint_left.1 hout
      ⟨_, ⟨exp_neckHeight_smul_mem_shell hε 0 t v, ?_⟩, rfl⟩ hK
    rw [norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.one_lt_exp_iff, neckHeight, sub_zero]
    exact mul_pos (by positivity) (Real.arctan_pos.2 (by positivity))
  have hP := NecksCaps.isProductBetween_band hc.continuous hc.injective
    (u := fun _ => 0) (w := fun _ => 1) continuous_const continuous_const fun _ => one_pos
  have hset : {q : sphere (0 : Space 3) 1 × ℝ | q.2 ∈ Icc (0 : ℝ) 1} = univ ×ˢ Icc 0 1 := by
    ext q; simp
  rw [hset, hA] at hP
  refine ⟨hP, subset_antisymm ?_ fun z hz => ⟨hrim hz, hP.left_subset hz⟩,
    fun v => hpos v 1 one_pos⟩
  rintro _ ⟨hK, ⟨v, t⟩, ⟨-, ht⟩, rfl⟩
  rcases ht.1.eq_or_lt with rfl | h0
  · exact hA.subset (mem_range_self v)
  · exact absurd hK (hpos v t h0)

/-- **Necks of one manifold seen in another.**  Let `j` carry the part `U` of the closed connected
three-manifold `X` injectively into a manifold with a metric, and let every point of `X` be in the
middle of a chart that `j` carries to the chart of a good neck, or in a cap off its rim, the rim a
slice at height `1` or `-1` of such a chart.  With finite fundamental group, or if it is
irreducible, `X` is a spherical space form. -/
theorem exists_isSphericalSpaceForm_of_lifted_necks :
    ∃ ε₀ > 0, ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace (Space 3) X] [IsManifold (𝓡 3) ∞ X]
      {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      (ε : ℝ), 0 < ε → ε ≤ ε₀ → ∀ (U : Set X) (j : X → M), InjOn j U →
      (∀ z : X, ∃ (Q : ℝ) (φ : Space 3 → M) (c : sphere (0 : Space 3) 1 × ℝ → X),
        IsNeck g ε Q φ ∧ IsOpenEmbedding c ∧ (∀ q, c q ∈ U ∧ j (c q) = neckChart ε 0 φ q) ∧
        (z ∈ c '' univ ×ˢ Ioo (-1) 1 ∨ ∃ body, ∃ s ∈ ({-1, 1} : Set ℝ),
          z ∈ body \ (range fun v => c (v, s)) ∧
          (NecksCaps.IsBallWith (Space 3) body (range fun v => c (v, s)) ∨
            NecksCaps.IsPuncturedWith (FinRealProjectiveSpace 3) (Space 3) body
              (range fun v => c (v, s))))) →
      ∀ m : X, Finite (FundamentalGroup X m) ∨ Manifold3.IsIrreducible X →
        IsSphericalSpaceForm 3 X := by
  classical
  obtain ⟨ε₀, hε₀, hgraphs⟩ :=
    exists_neckChart_graphs.{u} (L := 4) (η := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨ε₀, hε₀, ?_⟩
  intro X _ _ _ _ _ _ M _ _ _ _ g ε hε hεε U j hj hdata m hm
  choose Q φ c hφ hc hcU hkind using hdata
  -- a cap with rim a slice, and the open sets
  let IsCap : X → Set X → ℝ → Prop := fun x body s =>
    NecksCaps.IsBallWith (Space 3) body (range fun v => c x (v, s)) ∨
      NecksCaps.IsPuncturedWith (FinRealProjectiveSpace 3) (Space 3) body
        (range fun v => c x (v, s))
  have hopen : ∀ {x : X} {body : Set X} {s : ℝ}, IsCap x body s →
      IsOpen (body \ range fun v => c x (v, s)) := fun {x body s} h => by
    rcases h with h | h
    exacts [h.isPuncturedWith_sphere.exists_isOpenEmbedding_sdiff.1,
      h.exists_isOpenEmbedding_sdiff.1]
  let W : X → Set X := fun x => c x '' univ ×ˢ Ioo (-1) 1 ∪
    ⋃ (body : Set X) (s ∈ ({-1, 1} : Set ℝ)) (_ : IsCap x body s),
      body \ range fun v => c x (v, s)
  have hWo : ∀ x, IsOpen (W x) := fun x =>
    ((hc x).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).union
      (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
        isOpen_iUnion fun h => hopen h)
  have hxW : ∀ x, x ∈ W x := fun x => by
    rcases hkind x with h | ⟨body, s, hs, hx, h⟩
    · exact Or.inl h
    · exact Or.inr (by simp only [mem_iUnion]; exact ⟨body, s, hs, h, hx⟩)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo
    fun x _ => mem_iUnion.2 ⟨x, hxW x⟩
  let I₁ := {p : {x // x ∈ t} × Set X × ℝ // p.2.2 ∈ ({-1, 1} : Set ℝ) ∧
    NecksCaps.IsBallWith (Space 3) p.2.1 (range fun v => c p.1.1 (v, p.2.2))}
  let I₂ := {p : {x // x ∈ t} × Set X × ℝ // p.2.2 ∈ ({-1, 1} : Set ℝ) ∧
    NecksCaps.IsPuncturedWith (FinRealProjectiveSpace 3) (Space 3) p.2.1
      (range fun v => c p.1.1 (v, p.2.2))}
  let Q' : I₁ ⊕ I₂ → Type := fun i => CapModel i.isRight
  let body : I₁ ⊕ I₂ → Set X := Sum.elim (fun p => p.1.2.1) fun p => p.1.2.1
  let rim : I₁ ⊕ I₂ → Set X :=
    Sum.elim (fun p => range fun v => c p.1.1.1 (v, p.1.2.2))
      fun p => range fun v => c p.1.1.1 (v, p.1.2.2)
  refine NecksCaps.isSphericalSpaceForm_of_necks_of_finite_or_isIrreducible
    (c := fun x : {x // x ∈ t} => c x.1)
    (fun x => hc x.1) ?_ (Q := Q') (body := body) (rim := rim) ?_ ?_ ?_ ?_
    (hm.imp_left fun h => ⟨m, h⟩)
  · rintro i k ⟨_, ⟨⟨v, s⟩, ⟨-, hs⟩, rfl⟩, ⟨w, t'⟩, ⟨-, ht'⟩, he⟩
    have he' : neckChart ε 0 (φ i.1) (w, t') = neckChart ε 0 (φ k.1) (v, s) := by
      rw [← (hcU i.1 _).2, ← (hcU k.1 _).2, he]
    obtain ⟨hsub, hgr⟩ := hgraphs g ε _ _ _ _ 0 0 hεε (hφ i.1) (hφ k.1)
      (by norm_num) (by norm_num) (w, t') (v, s) (abs_le.2 ⟨ht'.1, ht'.2⟩)
      ((abs_le.2 ⟨hs.1, hs.2⟩).trans (by norm_num)) he'
    refine ⟨?_, fun r hr => ?_⟩
    · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
      obtain ⟨q', hq'⟩ := hsub q ((abs_le.2 ⟨hq.1, hq.2⟩).trans (by norm_num))
      exact ⟨q', hj (hcU _ _).1 (hcU _ _).1 (by rw [(hcU _ _).2, (hcU _ _).2, hq'])⟩
    obtain ⟨u, -, hosc, hu⟩ := hgr r (by rcases hr with rfl | rfl <;> norm_num)
    refine ⟨u, ?_, fun v w => (hosc v w).trans_lt (by norm_num)⟩
    refine hj.image_eq_image_iff (range_subset_iff.2 fun v => (hcU _ _).1)
      (range_subset_iff.2 fun v => (hcU _ _).1) |>.1 ?_
    simp only [← range_comp, Function.comp_def, (hcU _ _).2]
    exact hu
  · rintro (p | p)
    exacts [p.2.2.isPuncturedWith_sphere, p.2.2]
  · rintro (p | p)
    exacts [⟨p.1.1, p.1.2.2, p.2.1, rfl⟩, ⟨p.1.1, p.1.2.2, p.2.1, rfl⟩]
  · intro z
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (ht (mem_univ z))
    rcases hzx with hzx | hzx
    · exact Or.inl ⟨⟨x, hx⟩, hzx⟩
    · simp only [mem_iUnion] at hzx
      obtain ⟨K, s, hs, hK | hK, hz⟩ := hzx
      exacts [Or.inr ⟨Sum.inl ⟨(⟨x, hx⟩, K, s), hs, hK⟩, hz⟩,
        Or.inr ⟨Sum.inr ⟨(⟨x, hx⟩, K, s), hs, hK⟩, hz⟩]
  · rintro (i | i)
    · exact isSphericalSpaceForm_sphere 3
    · exact isSphericalSpaceForm_projectiveSpace 3

/-- **A closed three-manifold with finite fundamental group in which every point is a neck centre
or a cap point is a spherical space form**, once the necks are good enough. -/
theorem exists_isSphericalSpaceForm_of_neck_or_cap :
    ∃ ε₀ > 0, ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      (ε C : ℝ), 0 < ε → ε ≤ ε₀ → (∀ x, IsNeckCentre g ε x ∨ IsCapPoint g ε C x) →
      ∀ m : M, Finite (FundamentalGroup M m) → IsSphericalSpaceForm 3 M := by
  obtain ⟨ε₀, hε₀, hlift⟩ := exists_isSphericalSpaceForm_of_lifted_necks.{u}
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, ?_⟩
  intro M _ _ _ _ _ _ g ε C hε hεε hcn m hm
  have hε2 : ε < 2 := by linarith [hεε.trans (min_le_right _ _)]
  refine hlift g ε hε (hεε.trans (min_le_left _ _)) univ id (injOn_id _) (fun z => ?_) m (.inl hm)
  rcases hcn z with ⟨Q, φ, hφ, y, hy, hyz⟩ | ⟨K, Q, φ, hφ, hzK, hK, -, hout, -⟩
  · exact ⟨Q, φ, _, hφ, hφ.isOpenEmbedding_neckChart hε2 0, fun q => ⟨trivial, rfl⟩,
      Or.inl ⟨(⟨y, mem_sphere_zero_iff_norm.2 hy⟩, 0), ⟨trivial, by norm_num⟩, by
        simp [neckChart, neckHeight, hyz]⟩⟩
  refine ⟨Q, φ, _, hφ, hφ.isOpenEmbedding_neckChart hε2 0, fun q => ⟨trivial, rfl⟩, Or.inr ?_⟩
  obtain ⟨hP, hi, hnot⟩ := collar_of_cap hφ hε2 hout (hK.elim (·.rim_subset) (·.rim_subset))
  refine ⟨K ∪ neckChart ε 0 φ '' univ ×ˢ Icc 0 1, 1, Or.inr rfl, ⟨Or.inl (interior_subset hzK),
    fun ⟨v, hv⟩ => hnot v (Set.mem_of_eq_of_mem hv (interior_subset hzK))⟩, ?_⟩
  exact hK.imp (·.union_product hP hi) (·.union_product hP hi)

end Riemannian.Surgery

end
