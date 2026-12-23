import Canon.Manifold3.TorusDecomposition.Proofs.FamilyOrientable
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Setting
import Canon.Manifold3.TorusDecomposition.Proofs.PieceManifold

/-!
# Segments off a vertical collar

When a set of tori is vertical in a collar of another that it meets in circles, the components of
its part off the band of the collar are open in that part.

* `NormalSurfaces.TorusUniqueness.level_of_mem_ends`: a connected set in the ends lies in one.
* `NormalSurfaces.TorusUniqueness.exists_isOpen_subset_segment`: the components are open.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open Manifold3 (IsTorusDecomposition)

namespace NormalSurfaces.TorusUniqueness

variable {M : Type} [TopologicalSpace M] {S B : Set M} {c : ↥S × ℝ → M}

/-- A point of the collar is off the open band exactly from the heights one and minus one on. -/
theorem mem_cutSet_iff_one_le_abs (hc : IsOpenEmbedding c) (p : ↥S × ℝ) :
    c p ∈ cutSet c ↔ 1 ≤ |p.2| := by
  rw [mem_compl_iff, hc.injective.mem_set_image, ← not_lt, not_iff_not]
  exact abs_lt.symm

/-- A line of a vertical collar runs in one segment beyond either end. -/
theorem mem_segment_of_outerLine (hc : IsOpenEmbedding c) (hv : IsVertical c B) {q : ↥S}
    (hq : (q : M) ∈ B) {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : 1 ≤ s * t) :
    c (q, t) ∈ connectedComponentIn (B ∩ cutSet c) (c (q, s)) := by
  have hu : IsPreconnected {u : ℝ | 1 ≤ s * u} := by
    refine isPreconnected_iff_ordConnected.2 ⟨fun a (ha : 1 ≤ s * a) b (hb : 1 ≤ s * b) x hx => ?_⟩
    show 1 ≤ s * x
    rcases hs with rfl | rfl <;> linarith [hx.1, hx.2]
  refine ((isPreconnected_singleton.prod hu).image c
    hc.continuous.continuousOn).subset_connectedComponentIn
      ⟨(q, s), ⟨rfl, by rcases hs with rfl | rfl <;> norm_num⟩, rfl⟩ ?_ ⟨(q, t), ⟨rfl, ht⟩, rfl⟩
  rintro _ ⟨⟨_, u⟩, ⟨rfl, hu'⟩, rfl⟩
  refine ⟨(hv _ u).2 hq, (mem_cutSet_iff_one_le_abs hc _).2 ?_⟩
  rcases hs with rfl | rfl <;> simp only [mem_ofPred_eq, one_mul, neg_mul] at hu'
  exacts [hu'.trans (le_abs_self u), hu'.trans (neg_le_abs u)]

/-- A continuous family of points of the ends over a connected space lies in one end. -/
theorem level_of_mem_ends {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    (hc : IsOpenEmbedding c) {f : Z → M} (hf : Continuous f)
    (hm : ∀ z, f z ∈ c '' {p | p.2 = 1 ∨ p.2 = -1}) {z₀ : Z} {q : ↥S} {s : ℝ}
    (h₀ : c (q, s) = f z₀) (z : Z) : f z ∈ c '' {p | p.2 = s} := by
  have : Nonempty (↥S × ℝ) := ⟨(q, s)⟩
  let k := hc.toOpenPartialHomeomorph c
  have hk : ∀ p, k.symm (c p) = p := fun p => k.left_inv (mem_univ p)
  have hlev : Continuous fun z => (k.symm (f z)).2 := continuous_snd.comp
    (k.continuousOn_symm.comp_continuous hf fun z => by
      rw [hc.toOpenPartialHomeomorph_target]
      exact image_subset_range _ _ (hm z))
  obtain ⟨p, hp, hpe⟩ := hm z
  refine ⟨p, ?_, hpe⟩
  obtain ⟨p₀, hp₀, hp₀e⟩ := hm z₀
  obtain rfl : p₀ = (q, s) := hc.injective (hp₀e.trans h₀.symm)
  by_contra hne
  obtain ⟨w, hw⟩ := intermediate_value_univ₂ (f := fun z => (k.symm (f z)).2 * s) (g := fun _ => 0)
    (a := z) (b := z₀) (hlev.mul continuous_const) continuous_const
    (by
      show (k.symm (f z)).2 * s ≤ 0
      rw [← hpe, hk]
      rcases hp with h | h <;> rcases hp₀ with h' | h' <;> simp_all)
    (by
      show 0 ≤ (k.symm (f z₀)).2 * s
      rw [← hp₀e, hk]
      exact mul_self_nonneg _)
  obtain ⟨p', hp', hp'e⟩ := hm w
  rw [← hp'e, hk] at hw
  rcases hp' with h | h <;> rcases hp₀ with h' | h' <;> simp_all

variable [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]

/-- **The components of the part off the band are open in it.** -/
theorem exists_isOpen_subset_segment {𝒮 : Set (Set M)} (h𝒮 : IsTorusDecomposition (𝓡∂ 3) 𝒮)
    (ht : IsTransverse S (⋃₀ 𝒮)) (hc : IsOpenEmbedding c)
    (hv : IsVertical c (⋃₀ 𝒮)) {y : M} (hy : y ∈ ⋃₀ 𝒮 ∩ cutSet c) :
    ∃ V, IsOpen V ∧ y ∈ V ∧
      V ∩ (⋃₀ 𝒮 ∩ cutSet c) ⊆ connectedComponentIn (⋃₀ 𝒮 ∩ cutSet c) y := by
  have hband := isClosed_band ht.isCompact_left hc
  by_cases hyb : y ∈ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}
  · obtain ⟨⟨q, s⟩, hs, rfl⟩ := hyb
    have hs' : (1 : ℝ) ≤ |s| := (mem_cutSet_iff_one_le_abs hc (q, s)).1 hy.2
    have hs1 : s = 1 ∨ s = -1 := (abs_eq zero_le_one).1 (le_antisymm (abs_le.2 hs) hs')
    have hqB : (q : M) ∈ ⋃₀ 𝒮 := (hv q s).1 hy.1
    -- the circle through the common point
    obtain ⟨⟨X⟩, hcirc⟩ := ht.exists_crossing
    obtain ⟨γ, hγ, ⟨z₀, hz₀⟩, hsub⟩ := hcirc (q : M) ⟨q.2, hqB⟩
    have hcap : S ∩ ⋃₀ 𝒮 ∩ Canon.manifoldInterior 3 M = S ∩ ⋃₀ 𝒮 :=
      inter_eq_left.2 fun x hx => mem_manifoldInterior (ht.subset_left hx.1)
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 (X.isClopen_of_mem_circlesIn ht.hasPlaneCharts
      (c := range γ) ⟨γ, hγ, rfl, hsub.trans hcap.ge⟩).isOpen
    let W : Set M := c '' {p | (p.1 : M) ∈ U ∧ 0 < s * p.2}
    refine ⟨W, hc.isOpenMap _ ((hU.preimage
      (continuous_subtype_val.comp continuous_fst)).inter
        (isOpen_lt continuous_const (continuous_const.mul continuous_snd))),
      ⟨(q, s), ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · exact hUeq.ge (show (⟨(q : M), hcap.ge ⟨q.2, hqB⟩⟩ : ↥(S ∩ ⋃₀ 𝒮 ∩ _)) ∈
        Subtype.val ⁻¹' range γ from ⟨z₀, hz₀⟩)
    · show 0 < s * s
      rcases hs1 with rfl | rfl <;> norm_num
    rintro _ ⟨⟨⟨q', t⟩, ⟨hq'U, ht'⟩, rfl⟩, hB', hY'⟩
    simp only at hq'U ht'
    have hq'B : (q' : M) ∈ ⋃₀ 𝒮 := (hv q' t).1 hB'
    obtain ⟨z, hz⟩ := hUeq.le
      (show (⟨(q' : M), hcap.ge ⟨q'.2, hq'B⟩⟩ : ↥(S ∩ ⋃₀ 𝒮 ∩ _)) ∈ Subtype.val ⁻¹' U from hq'U)
    simp only at hz
    -- along the circle and along the line
    have hcircle : c (q', s) ∈ connectedComponentIn (⋃₀ 𝒮 ∩ cutSet c) (c (q, s)) := by
      refine (isPreconnected_range (hc.continuous.comp (by fun_prop :
        Continuous fun w => ((⟨γ w, (hsub ⟨w, rfl⟩).1⟩ : ↥S), s)))).subset_connectedComponentIn
          ⟨z₀, congrArg (fun x => c (x, s)) (Subtype.ext hz₀)⟩ ?_
          ⟨z, congrArg (fun x => c (x, s)) (Subtype.ext hz)⟩
      rintro _ ⟨w, rfl⟩
      exact ⟨(hv _ s).2 (hsub ⟨w, rfl⟩).2, (mem_cutSet_iff_one_le_abs hc _).2 hs'⟩
    rw [connectedComponentIn_eq hcircle]
    refine mem_segment_of_outerLine hc hv hq'B hs1 ?_
    have := (mem_cutSet_iff_one_le_abs hc (q', t)).1 hY'
    rwa [← abs_of_pos ht', abs_mul, le_antisymm (abs_le.2 hs) hs', one_mul]
  -- off the closed band the set is open in the tori
  have := (Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    (manifoldInterior_sUnion_tori (TorusFamily.finite h𝒮) (TorusFamily.pairwiseDisjoint h𝒮)
      fun _ => TorusFamily.isIncompressibleTorus_of_mem h𝒮)).locallyPathConnectedSpace
  let y' : ↥(⋃₀ 𝒮) := ⟨y, hy.1⟩
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.1
    ((hband.isOpen_compl.preimage continuous_subtype_val).connectedComponentIn (x := y'))
  have hy' : y' ∈ (Subtype.val ⁻¹' (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1})ᶜ : Set ↥(⋃₀ 𝒮)) := hyb
  refine ⟨V, hV, hVeq.ge (mem_connectedComponentIn hy'), ?_⟩
  rintro z ⟨hzV, hzB⟩
  refine (isPreconnected_connectedComponentIn.image _
    continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨y', mem_connectedComponentIn hy', rfl⟩ ?_
      ⟨⟨z, hzB.1⟩, hVeq.le hzV, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w.2, fun ⟨p, hp, he⟩ => connectedComponentIn_subset _ _ hw
    ⟨p, Ioo_subset_Icc_self hp, he⟩⟩

end NormalSurfaces.TorusUniqueness
