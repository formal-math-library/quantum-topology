/-
The fold of a solid torus bounded by the preimage of a set.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Basic
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Delete
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Folded solid tori

In a double let a solid torus be bounded by the preimage of a set of the manifold, and let a
bicollar of that preimage have a fibre fixed by the flip.  Then the flip keeps the solid torus,
and its fold is a closed region on one side of the set, into which paths of the region with ends
in the set can be pushed.

## Main results

* `LowDimensionalTopology.Doubling.flip_image_tube`: the flip keeps the solid torus.
* `LowDimensionalTopology.Doubling.exists_region_of_tube`: the region.
-/

noncomputable section

open Set Metric Topology Function
open scoped unitInterval

namespace LowDimensionalTopology.Doubling

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [T2Space M] (D : Doubling X M)
  {a : Set X} {f : Circle × ℂ → M} (hf : IsOpenEmbedding f)
  (hfa : f '' (univ ×ˢ sphere 0 1) = D.fold ⁻¹' a)

include hf hfa

omit [T2Space M] in
/-- Off the preimage the solid torus is its open part. -/
theorem tube_sdiff_preimage :
    f '' (univ ×ˢ closedBall 0 1) \ D.fold ⁻¹' a = f '' (univ ×ˢ ball 0 1) := by
  rw [← hfa, ← image_sdiff hf.injective]
  congr 1
  ext p
  simp only [mem_sdiff, mem_prod, mem_univ, true_and, mem_closedBall_zero_iff,
    mem_sphere_zero_iff_norm, mem_ball_zero_iff]
  exact ⟨fun h => h.1.lt_of_ne h.2, fun h => ⟨h.le, h.ne⟩⟩

/-- Two open connected sets off the preimage, one being the open solid torus, are nested when
they meet. -/
theorem subset_tube_of_preconnected {s : Set M} (hs : IsPreconnected s)
    (hsA : Disjoint s (D.fold ⁻¹' a)) (hne : (s ∩ f '' (univ ×ˢ ball 0 1)).Nonempty) :
    s ⊆ f '' (univ ×ˢ ball 0 1) := by
  have hV : IsClosed (f '' (univ ×ˢ closedBall (0 : ℂ) 1)) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hf.continuous).isClosed
  refine hs.subset_left_of_subset_union (hf.isOpenMap _ (isOpen_univ.prod isOpen_ball))
    hV.isOpen_compl (disjoint_compl_right.mono_left
      (image_mono (prod_mono_right ball_subset_closedBall))) (fun y hy => ?_) hne
  by_cases hyV : y ∈ f '' (univ ×ˢ closedBall (0 : ℂ) 1)
  · exact .inl ((D.tube_sdiff_preimage hf hfa).le ⟨hyV, disjoint_left.1 hsA hy⟩)
  · exact .inr hyV

variable {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] {e : Z × ℝ → M}
  (he : IsOpenEmbedding e) (hea : range (fun z => e (z, 0)) = D.fold ⁻¹' a)
  (z₀ : Z) (hz₀ : ∀ t, D.flip (e (z₀, t)) = e (z₀, t))

include he hea hz₀

/-- The flip keeps the solid torus. -/
theorem flip_image_tube :
    D.flip '' (f '' (univ ×ˢ closedBall 0 1)) = f '' (univ ×ˢ closedBall 0 1) := by
  set U : Set M := f '' (univ ×ˢ ball 0 1) with hUdef
  set A : Set M := D.fold ⁻¹' a with hAdef
  have hU : IsPreconnected U :=
    (isPreconnected_univ.prod (convex_ball (0 : ℂ) 1).isPreconnected).image _
      hf.continuous.continuousOn
  have hUA : Disjoint U A := disjoint_left.2 fun y hy => ((D.tube_sdiff_preimage hf hfa).ge hy).2
  -- a fixed point in the open solid torus
  obtain ⟨t₀, ht₀⟩ : ∃ t, e (z₀, t) ∈ U := by
    have hzero : e (z₀, 0) ∈ closure U := by
      have : e (z₀, 0) ∈ f '' (univ ×ˢ sphere 0 1) := hfa.ge (hea.le ⟨z₀, rfl⟩)
      refine image_closure_subset_closure_image hf.continuous
        (image_mono ?_ this)
      rw [closure_prod_eq, closure_univ, closure_ball _ one_ne_zero]
      exact prod_mono_right sphere_subset_closedBall
    obtain ⟨y, ⟨⟨z, t⟩, rfl⟩, hy⟩ := mem_closure_iff.1 hzero _ he.isOpen_range ⟨_, rfl⟩
    have ht : t ≠ 0 := fun h0 => disjoint_left.1 hUA hy (hea.le ⟨z, by simp [h0]⟩)
    let J : Set ℝ := if 0 < t then Ioi 0 else Iio 0
    have hJ : IsPreconnected J ∧ t ∈ J ∧ (0 : ℝ) ∉ J := by
      simp only [J]
      split_ifs with h
      · exact ⟨isPreconnected_Ioi, h, lt_irrefl (0 : ℝ)⟩
      · exact ⟨isPreconnected_Iio, lt_of_le_of_ne (le_of_not_gt h) ht, lt_irrefl (0 : ℝ)⟩
    refine ⟨t, D.subset_tube_of_preconnected hf hfa ((isPreconnected_univ.prod hJ.1).image e
      he.continuous.continuousOn) (disjoint_left.2 ?_)
      ⟨_, mem_image_of_mem e ⟨mem_univ z, hJ.2.1⟩, hy⟩ (mem_image_of_mem e ⟨mem_univ z₀, hJ.2.1⟩)⟩
    rintro _ ⟨⟨z', t'⟩, ⟨-, ht'⟩, rfl⟩ hA
    obtain ⟨z'', hz''⟩ := hea.ge hA
    exact hJ.2.2 (by rwa [show (0 : ℝ) = t' from congrArg Prod.snd (he.injective hz'')])
  have hA : D.flip '' A = A := by
    refine Subset.antisymm (image_subset_iff.2 fun y hy => ?_) fun y hy =>
      ⟨D.flip y, ?_, D.flip_flip y⟩
    · show D.fold (D.flip y) ∈ a
      rwa [D.fold_flip]
    · show D.fold (D.flip y) ∈ a
      rwa [D.fold_flip]
  have hUU : D.flip '' U ⊆ U := D.subset_tube_of_preconnected hf hfa
    (hU.image _ D.flip.continuous.continuousOn)
    (disjoint_left.2 fun _ ⟨y, hy, hyy⟩ hA' => disjoint_left.1 hUA hy (by
      subst hyy
      rw [mem_preimage, D.fold_flip] at hA'
      exact hA'))
    ⟨_, ⟨_, ht₀, hz₀ t₀⟩, ht₀⟩
  have hU' : D.flip '' U = U := hUU.antisymm fun y hy =>
    ⟨D.flip y, hUU ⟨y, hy, rfl⟩, D.flip_flip y⟩
  rw [show f '' (univ ×ˢ closedBall (0 : ℂ) 1) = U ∪ A by
    rw [hUdef, ← hfa, ← image_union, ← prod_union, ball_union_sphere], image_union, hU', hA]

variable [T2Space X]

/-- **The fold of a solid torus.**  It is a closed region beside the set into which its paths with
ends in the set can be pushed. -/
theorem exists_region_of_tube : ∃ K : Set X, IsClosed K ∧ a ⊆ K ∧ IsOpen (K \ a) ∧
    a ⊆ closure (K \ a) ∧ ¬ a ⊆ interior K ∧
    (∀ x ∈ K, ∃ b ∈ a, ∃ η : Path x b, ∀ t, η t ∈ K) ∧
    ∀ b b', b ∈ a → b' ∈ a → ∀ ζ : Path b b', (∀ t, ζ t ∈ K) →
      ∃ ζ' : Path b b', (∀ t, ζ' t ∈ a) ∧ ζ.Homotopic ζ' := by
  have hV := D.flip_image_tube hf hfa he hea z₀ hz₀
  set V : Set M := f '' (univ ×ˢ closedBall 0 1) with hVdef
  set K : Set X := D.fold '' V
  have hpre : D.fold ⁻¹' K = V := by
    refine Subset.antisymm ?_ fun y hy => mem_image_of_mem _ hy
    rintro y ⟨y', hy', h⟩
    obtain ⟨b, x, rfl⟩ := D.exists_copy y
    obtain ⟨b', x', rfl⟩ := D.exists_copy y'
    rw [D.fold_copy, D.fold_copy] at h
    subst h
    by_cases hb : b' = b
    · exact hb ▸ hy'
    · rw [← hV]
      exact ⟨_, hy', by rw [D.flip_copy, Bool.eq_not.2 (Ne.symm hb)]⟩
  have hKV : ∀ {x}, x ∈ K → D.copy false x ∈ V := fun {x} hx =>
    hpre.le (show D.fold (D.copy false x) ∈ K by rwa [D.fold_copy])
  have haA : ∀ {x}, x ∈ a → D.copy false x ∈ f '' (univ ×ˢ sphere 0 1) := fun {x} hx =>
    hfa.ge (show D.fold (D.copy false x) ∈ a by rwa [D.fold_copy])
  have hsub : f '' (univ ×ˢ sphere 0 1) ⊆ V := image_mono (prod_mono_right sphere_subset_closedBall)
  have haK : a ⊆ K := fun x hx => ⟨_, hsub (haA hx), D.fold_copy false x⟩
  have hsdiff : K \ a = D.copy false ⁻¹' (f '' (univ ×ˢ ball 0 1)) := by
    rw [← D.tube_sdiff_preimage hf hfa]
    ext x
    simp only [mem_sdiff, mem_preimage, D.fold_copy]
    exact and_congr_left fun _ => ⟨hKV, fun h => ⟨_, h, D.fold_copy false x⟩⟩
  refine ⟨K, (((isCompact_univ.prod (isCompact_closedBall _ _)).image hf.continuous).image
    D.fold.continuous).isClosed, haK,
    hsdiff ▸ (hf.isOpenMap _ (isOpen_univ.prod isOpen_ball)).preimage (D.copy false).continuous,
    fun x hx => ?_, fun hint => ?_, fun x hx => ?_, fun b b' hb hb' ζ hζ => ?_⟩
  · obtain ⟨p, hp, hpx⟩ := haA hx
    have hcl : f p ∈ closure (f '' (univ ×ˢ ball 0 1)) := by
      refine image_closure_subset_closure_image hf.continuous (mem_image_of_mem _ ?_)
      rw [closure_prod_eq, closure_univ, closure_ball _ one_ne_zero]
      exact ⟨mem_univ _, sphere_subset_closedBall hp.2⟩
    rw [← D.fold_copy false x, ← hpx]
    refine closure_mono ?_ (image_closure_subset_closure_image D.fold.continuous
      (mem_image_of_mem _ hcl))
    rintro _ ⟨y, hy, rfl⟩
    have hy' := (D.tube_sdiff_preimage hf hfa).ge hy
    exact ⟨mem_image_of_mem _ hy'.1, hy'.2⟩
  · have hopen : IsOpen V := by
      refine isOpen_iff_mem_nhds.2 fun y hy => ?_
      by_cases hyA : y ∈ D.fold ⁻¹' a
      · refine Filter.mem_of_superset ((isOpen_interior.preimage D.fold.continuous).mem_nhds
          (hint hyA)) ?_
        exact (preimage_mono interior_subset).trans hpre.le
      · exact Filter.mem_of_superset ((hf.isOpenMap _ (isOpen_univ.prod isOpen_ball)).mem_nhds
          ((D.tube_sdiff_preimage hf hfa).le ⟨hy, hyA⟩))
          (image_mono (prod_mono_right ball_subset_closedBall))
    have hball : IsClopen (closedBall (0 : ℂ) 1) := by
      refine ⟨isClosed_closedBall, ?_⟩
      have h := (hopen.preimage hf.continuous).preimage
        (Continuous.prodMk_right (X := Circle) (Y := ℂ) 1)
      rw [hVdef, hf.injective.preimage_image] at h
      simpa using h
    rcases isClopen_iff.1 hball with h | h
    · exact (nonempty_closedBall.2 zero_le_one).ne_empty h
    · exact absurd (h.ge (mem_univ (2 : ℂ))) (by simp)
  · obtain ⟨⟨z, w⟩, ⟨-, hw⟩, hwx⟩ := hKV hx
    have hw' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
    let g : I → Circle × ℂ := fun t => (z, (1 - (t : ℝ) : ℝ) • w + (t : ℝ) • 1)
    have hg : ∀ t, g t ∈ (univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1 := fun t =>
      ⟨mem_univ _, (convex_closedBall (0 : ℂ) 1) hw (by simp) (sub_nonneg.2 t.2.2) t.2.1
        (sub_add_cancel _ _)⟩
    have hg1 : D.fold (f (g 1)) ∈ a :=
      hfa.le ⟨g 1, ⟨mem_univ _, by simp [g]⟩, rfl⟩
    refine ⟨_, hg1, ⟨⟨fun t => D.fold (f (g t)),
      D.fold.continuous.comp (hf.continuous.comp (by fun_prop))⟩, ?_, rfl⟩,
      fun t => mem_image_of_mem _ (mem_image_of_mem _ (hg t))⟩
    show D.fold (f (g 0)) = x
    simp [g, hwx, D.fold_copy]
  · choose p hp hpζ using fun t => hKV (hζ t)
    have hpc : Continuous p :=
      hf.continuous_iff.2 (((D.copy false).continuous.comp ζ.continuous).congr fun t =>
        (hpζ t).symm)
    have hend : ∀ t {x}, ζ t = x → x ∈ a → ‖(p t).2‖ = 1 := fun t x ht hx => by
      obtain ⟨q, hq, hqx⟩ := haA hx
      rw [← ht, ← hpζ] at hqx
      rw [← hf.injective hqx]
      exact mem_sphere_zero_iff_norm.1 hq.2
    let w₀ : Circle := ⟨(p 0).2, mem_sphere_zero_iff_norm.2 (hend 0 ζ.source hb)⟩
    let w₁ : Circle := ⟨(p 1).2, mem_sphere_zero_iff_norm.2 (hend 1 ζ.target hb')⟩
    let θ : Path w₀ w₁ := PathConnectedSpace.somePath w₀ w₁
    let G : I → I → Circle × ℂ := fun l t =>
      ((p t).1, (1 - (l : ℝ) : ℝ) • (p t).2 + (l : ℝ) • (θ t : ℂ))
    have hGc : Continuous fun z : I × I => G z.1 z.2 := by fun_prop
    let ζ' : Path b b' :=
      ⟨⟨fun t => D.fold (f (G 1 t)), D.fold.continuous.comp (hf.continuous.comp (by fun_prop))⟩,
        by simp [G, w₀, hpζ, D.fold_copy], by simp [G, w₁, hpζ, D.fold_copy]⟩
    refine ⟨ζ', fun t => hfa.le ⟨G 1 t, ⟨mem_univ _, by simp [G, Circle.norm_coe]⟩, rfl⟩,
      Canon.homotopic_of_square (fun l t => D.fold (f (G l t)))
        (D.fold.continuous.comp (hf.continuous.comp hGc))
        (fun t => by simp [G, hpζ, D.fold_copy]) (fun t => rfl) (fun l => ?_) fun l => ?_⟩
    · simp only [G, θ.source, w₀]
      rw [← add_smul, sub_add_cancel, one_smul, Prod.mk.eta, hpζ, D.fold_copy, ζ.source]
    · simp only [G, θ.target, w₁]
      rw [← add_smul, sub_add_cancel, one_smul, Prod.mk.eta, hpζ, D.fold_copy, ζ.target]

end LowDimensionalTopology.Doubling

end
