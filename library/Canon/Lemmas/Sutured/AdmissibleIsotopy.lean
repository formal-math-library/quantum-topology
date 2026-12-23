/-
The upper circles of a balanced diagram are isotopic to admissible ones.
-/
import Canon.Lemmas.FloerAnalysis.ISO.RelativeAdmissible
import Canon.Lemmas.Sutured.FloerDataExists
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram

/-!
# Admissibility by isotopy

Juhász's Proposition: the upper circles of a balanced diagram can be isotoped, by an isotopy of
the surface with compact support, so that the diagram becomes admissible.  More generally one
system of circles becomes admissible with finitely many others at once, and the isotopy can fix a
compact set that separates nothing, such as a disc.  Finitely many slits from the boundary meet
every component of the surface cut along any of the systems; their ends are base points, the
isotopy fixes the slits, and so the base points stay in regions that reach the boundary.

## Main results

* `Sutured.isPreconnected_sdiff_of_slit`: a slit inside a connected neighbourhood that it does not
  disconnect does not disconnect an open set.
* `Sutured.BalancedDiagram.exists_slits`: the slits and their ends.
* `Sutured.BalancedDiagram.exists_admissible_isotopy_of_families`: the isotopy for several systems.
* `Sutured.BalancedDiagram.exists_admissible_isotopy`: the isotopy of a diagram.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open Manifold3 (circleSet IsAdmissibleDiagram)

noncomputable section

namespace Sutured

/-- A closed set inside an open set `V` of a preconnected set `W` does not disconnect `W` when it
does not disconnect `V`. -/
theorem isPreconnected_sdiff_of_slit {X : Type*} [TopologicalSpace X] {W V K : Set X}
    (hW : IsPreconnected W) (hV : IsOpen V) (hK : IsClosed K) (hKV : K ∩ W ⊆ V) (hVW : V ⊆ W)
    (hVK : IsPreconnected (V \ K)) : IsPreconnected (W \ K) := by
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → W \ K ⊆ u ∪ v → ((W \ K) ∩ u).Nonempty →
      ((W \ K) ∩ v).Nonempty → V \ K ⊆ u → ((W \ K) ∩ (u ∩ v)).Nonempty := by
    intro u v hu hv huv hne_u hne_v hVu
    obtain ⟨x, hxW, hx⟩ := hW (u ∩ Kᶜ ∪ V) (v ∩ Kᶜ) ((hu.inter hK.isOpen_compl).union hV)
      (hv.inter hK.isOpen_compl)
      (fun x hx => by
        by_cases hxK : x ∈ K
        · exact Or.inl (Or.inr (hKV ⟨hxK, hx⟩))
        · exact (huv ⟨hx, hxK⟩).imp (fun h => Or.inl ⟨h, hxK⟩) fun h => ⟨h, hxK⟩)
      (hne_u.mono fun x hx => ⟨hx.1.1, Or.inl ⟨hx.2, hx.1.2⟩⟩)
      (hne_v.mono fun x hx => ⟨hx.1.1, hx.2, hx.1.2⟩)
    obtain ⟨hu' | hV', hv', hxK⟩ := hx
    · exact ⟨x, ⟨hxW, hxK⟩, hu'.1, hv'⟩
    · exact ⟨x, ⟨hxW, hxK⟩, hVu ⟨hV', hxK⟩, hv'⟩
  intro u v hu hv huv hne_u hne_v
  by_contra h
  have hVd : V \ K ⊆ W \ K := sdiff_subset_sdiff_left hVW
  have hor : V \ K ⊆ u ∨ V \ K ⊆ v := by
    exact isPreconnected_iff_subset_of_disjoint.1 hVK u v hu hv (hVd.trans huv)
      (not_nonempty_iff_eq_empty.1 fun hne => h (hne.mono (inter_subset_inter_left _ hVd)))
  rcases hor with hVu | hVv
  · exact h (key u v hu hv huv hne_u hne_v hVu)
  · obtain ⟨x, hx, hxv, hxu⟩ := key v u hv hu (union_comm u v ▸ huv) hne_v hne_u hVv
    exact h ⟨x, hx, hxu, hxv⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace BalancedDiagram

variable (D : BalancedDiagram γ)

/-- The points off `A` in the components of its complement that reach the boundary of the
surface. -/
def reachingPoints (A : Set D.Surface) : Set D.Surface :=
  {p | p ∉ A ∧
    (closure (D.inclusion '' connectedComponentIn Aᶜ p) ∩ (𝓡∂ 3).boundary M).Nonempty}

/-- **Slits.**  Let a compact set hold some circles and let the compact preconnected set `P` miss
it and separate no connected open set.  There are slits from the boundary off the compact set,
with base points at their ends, that with `P` separate no component of the complement of a closed
part of the compact set, meet every such component that reaches the boundary, and keep the base
points in regions that reach the boundary of every set they miss. -/
theorem exists_slits {A₀ P : Set D.Surface} (hA₀ : IsCompact A₀) (hP : IsCompact P)
    (hPp : IsPreconnected P)
    (hPsep : ∀ W : Set D.Surface, IsOpen W → IsPreconnected W → P ⊆ W → IsPreconnected (W \ P))
    (hPA : Disjoint P A₀) :
    ∃ Z b : Set D.Surface, IsClosed Z ∧ b ⊆ Z ∧ b ⊆ closure (Z ∪ P)ᶜ ∧ Disjoint Z A₀ ∧
      (∀ A ⊆ A₀, IsClosed A → ∀ y,
        IsPreconnected (connectedComponentIn Aᶜ y \ (Z ∪ P))) ∧
      (∀ A ⊆ A₀, ∀ x,
        (closure (D.inclusion '' connectedComponentIn Aᶜ x) ∩ (𝓡∂ 3).boundary M).Nonempty →
        ∃ y ∈ b, y ∈ connectedComponentIn Aᶜ x) ∧
      ∀ A : Set D.Surface, Disjoint Z A → b ⊆ D.reachingPoints A := by
  classical
  have : T2Space D.Surface := D.t2Space_surface
  have : SecondCountableTopology D.Surface := D.secondCountableTopology_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  set Γ : Set M := (𝓡∂ 3).boundary M ∩ D.height ⁻¹' {0}
  have hΓ : IsCompact Γ :=
    ((ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).inter
      (isClosed_singleton.preimage D.isGradientLike.2.1.continuous)).isCompact
  have hΓC : ∀ q ∈ Γ, (D.inclusion '' A₀)ᶜ ∈ 𝓝 q := fun q hq =>
    (hA₀.image D.isEmbedding.continuous).isClosed.isOpen_compl.mem_nhds fun ⟨x, _, hx⟩ =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1
      (hx ▸ (D.range_inclusion.subset (mem_range_self x)).1) hq.1
  choose U hU hqU hUC hUc K₀ hrest using fun q : Γ => D.exists_slit_surface q.2.1 q.2.2 (hΓC q q.2)
  obtain ⟨s, hs⟩ := hΓ.elim_finite_subcover U hU
    fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, hqU ⟨q, hq⟩⟩
  obtain ⟨N, hN, hNd⟩ := (s.finite_toSet.image ((↑) : Γ → M)).t2_separation
  -- the slits, in disjoint neighbourhoods
  choose V hV hqV hVN hVc K hK hKV hKc hKb hVKc y hy hyc using fun q : Γ =>
    D.exists_slit_surface q.2.1 q.2.2 (N := N q ∩ (U q \ D.inclusion '' P))
      (Filter.inter_mem ((hN q).2.mem_nhds (hN q).1)
        (((hU q).sdiff (hP.image D.isEmbedding.continuous).isClosed).mem_nhds
          ⟨hqU q, fun ⟨x, _, hx⟩ => ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q.1).1
            (hx ▸ (D.range_inclusion.subset (mem_range_self x)).1) q.2.1⟩))
  set R := range D.inclusion
  choose z hz using fun q => (hy q).2
  set Zq : Γ → Set D.Surface := fun q => D.inclusion ⁻¹' K q
  set Z : Set D.Surface := ⋃ q ∈ s, Zq q
  set b : Set D.Surface := z '' (s : Set Γ)
  have hZq : ∀ q, IsClosed (Zq q) := fun q => (hK q).isClosed.preimage D.isEmbedding.continuous
  have himg : ∀ A : Set M, D.inclusion '' (D.inclusion ⁻¹' A) = A ∩ R := fun A =>
    image_preimage_eq_inter_range
  have hpre : ∀ {A : Set M}, IsPreconnected (A ∩ R) → IsPreconnected (D.inclusion ⁻¹' A) :=
    fun {A} h => D.isEmbedding.isInducing.isPreconnected_image.1 ((himg A).symm ▸ h)
  have hUoff : ∀ q, Disjoint (D.inclusion ⁻¹' U q) (A₀) :=
    fun q => disjoint_left.2 fun x hx hxc => hUC q hx ⟨x, hxc, rfl⟩
  have hVU : ∀ q, V q ⊆ U q := fun q => (hVN q).trans (inter_subset_right.trans sdiff_subset)
  have hVP : ∀ q, Disjoint (D.inclusion ⁻¹' V q) P := fun q => disjoint_left.2 fun x hx hxP =>
    (hVN q hx).2.2 (mem_image_of_mem _ hxP)
  have hZV : ∀ q, Zq q ⊆ D.inclusion ⁻¹' V q := fun q x hx => hKV q ⟨hx, x, rfl⟩
  have hzZ : ∀ q, z q ∈ Zq q := fun q => show D.inclusion (z q) ∈ K q from (hz q).symm ▸ (hy q).1
  have hZd : ∀ q ∈ s, ∀ q' ∈ s, q ≠ q' →
      Disjoint (D.inclusion ⁻¹' V q) (D.inclusion ⁻¹' V q') := fun q hq q' hq' hne =>
    ((hNd (mem_image_of_mem _ hq) (mem_image_of_mem _ hq') fun h => hne (Subtype.ext h)).mono
      ((hVN q).trans inter_subset_left) ((hVN q').trans inter_subset_left)).preimage _
  have hZoff : Disjoint Z (A₀) := by
    simp only [Z, disjoint_iUnion_left]
    exact fun q _ => (hUoff q).mono_left ((hZV q).trans (preimage_mono (hVU q)))
  -- every component without one family has a slit
  have hmeet : ∀ A : Set D.Surface, A ⊆ A₀ → ∀ x,
      (closure (D.inclusion '' connectedComponentIn Aᶜ x) ∩ (𝓡∂ 3).boundary M).Nonempty →
      ∃ y ∈ b, y ∈ connectedComponentIn Aᶜ x := by
    rintro A hA x ⟨p, hp, hpb⟩
    have hpΓ : p ∈ Γ := ⟨hpb, closure_minimal (t := D.height ⁻¹' {0})
      (image_subset_iff.2 fun w _ => (D.range_inclusion.subset (mem_range_self w)).2)
      (isClosed_singleton.preimage D.isGradientLike.2.1.continuous) hp⟩
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hs hpΓ)
    obtain ⟨_, hwU, w, hw, rfl⟩ := mem_closure_iff.1 hp _ (hU q) hpq
    refine ⟨z q, mem_image_of_mem _ hq, ?_⟩
    rw [connectedComponentIn_eq hw]
    exact (hpre (hUc q)).subset_connectedComponentIn (show w ∈ D.inclusion ⁻¹' U q from
      hwU) (fun a ha haA => disjoint_left.1 (hUoff q) ha (hA haA))
      (preimage_mono (hVU q) (hZV q (hzZ q)))
  have hZc : IsClosed Z := s.finite_toSet.isClosed_biUnion fun q _ => hZq q
  have hT : ∀ A ⊆ A₀, IsClosed A → ∀ y,
      IsPreconnected (connectedComponentIn Aᶜ y \ (Z ∪ P)) := by
    intro A hA hAc y₀
    set T := connectedComponentIn Aᶜ y₀
    have hZT : IsPreconnected (T \ Z) := by
      suffices h : ∀ t : Finset Γ, t ⊆ s → IsPreconnected (T \ ⋃ q ∈ t, Zq q) from h s subset_rfl
      intro t
      induction t using Finset.induction with
      | empty => intro _; simpa using isPreconnected_connectedComponentIn
      | insert q t hqt ih =>
        intro hts
        have hq : q ∈ s := hts (Finset.mem_insert_self q t)
        have hts' : t ⊆ s := (Finset.subset_insert q t).trans hts
        rw [Finset.set_biUnion_insert, union_comm, ← Set.sdiff_sdiff]
        by_cases hT' : (D.inclusion ⁻¹' V q ∩ T).Nonempty
        · obtain ⟨x, hxV, hxT⟩ := hT'
          have hVT : D.inclusion ⁻¹' V q ⊆ T := by
            rw [show T = connectedComponentIn Aᶜ x from connectedComponentIn_eq hxT]
            exact (hpre (hVc q)).subset_connectedComponentIn hxV fun a ha haA =>
              disjoint_left.1 (hUoff q) (hVU q ha) (hA haA)
          refine isPreconnected_sdiff_of_slit (V := D.inclusion ⁻¹' V q) (ih hts') ?_ (hZq q)
            (fun a ha => hZV q ha.1) (fun a ha => ⟨hVT ha, fun h => ?_⟩) ?_
          · exact (hV q).preimage D.isEmbedding.continuous
          · obtain ⟨q', hq', haq'⟩ := mem_iUnion₂.1 h
            exact disjoint_left.1 (hZd q hq q' (hts' hq') fun e => hqt (e ▸ hq')) ha (hZV q' haq')
          · refine D.isEmbedding.isInducing.isPreconnected_image.1 ?_
            rw [image_sdiff_preimage, himg]
            exact hVKc q
        · rw [sdiff_eq_self_iff_disjoint.2]
          · exact ih hts'
          exact disjoint_left.2 fun a ha haT => hT' ⟨a, hZV q ha, haT.1⟩
    rw [← Set.sdiff_sdiff]
    by_cases hPT : (P ∩ T).Nonempty
    · obtain ⟨x, hxP, hxT⟩ := hPT
      refine hPsep _ (hAc.isOpen_compl.connectedComponentIn.sdiff hZc) hZT fun z hz => ⟨?_, ?_⟩
      · rw [show T = connectedComponentIn Aᶜ x from connectedComponentIn_eq hxT]
        exact hPp.subset_connectedComponentIn hxP
          (fun z hz hzc => disjoint_left.1 hPA hz (hA hzc)) hz
      · intro hzZ
        obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hzZ
        exact disjoint_left.1 (hVP q) (hZV q hzq) hz
    · rwa [sdiff_eq_self_iff_disjoint.2]
      exact disjoint_left.2 fun z hz hzT => hPT ⟨z, hz, hzT.1⟩
  have hbc : b ⊆ closure (Z ∪ P)ᶜ := by
    rintro _ ⟨q, hq, rfl⟩
    rw [D.isEmbedding.isInducing.closure_eq_preimage_closure_image, mem_preimage, hz]
    refine closure_mono ?_ (hyc q)
    rintro _ ⟨⟨hpV, x, rfl⟩, hpK⟩
    refine ⟨x, fun hx => ?_, rfl⟩
    obtain ⟨q', hq', hxq'⟩ := mem_iUnion₂.1
      (hx.resolve_right fun hxP => disjoint_left.1 (hVP q) hpV hxP)
    rcases eq_or_ne q q' with rfl | hne
    · exact hpK hxq'
    · exact disjoint_left.1 (hZd q hq q' hq' hne) hpV (hZV q' hxq')
  have hbZ : b ⊆ Z := by
    rintro _ ⟨q, hq, rfl⟩
    exact mem_iUnion₂.2 ⟨q, hq, hzZ q⟩
  -- the base points are in regions that reach the boundary
  have hbA : ∀ A : Set D.Surface, Disjoint Z A → b ⊆ D.reachingPoints A := by
    rintro A hA _ ⟨q, hq, rfl⟩
    refine ⟨fun h => disjoint_left.1 hA (hbZ ⟨q, hq, rfl⟩) h,
      (hKb q).mono (inter_subset_inter_left _ (closure_mono ?_))⟩
    rw [← himg]
    exact image_mono ((hpre (hKc q)).subset_connectedComponentIn (hzZ q) fun a ha haA =>
      disjoint_left.1 hA (mem_iUnion₂.2 ⟨q, hq, ha⟩) haA)
  exact ⟨Z, b, hZc, hbZ, hbc, hZoff, hT, hmeet, hbA⟩

/-- Let systems of circles on the surface of a balanced diagram be such that every component of
the complement of each reaches the boundary, and let the compact preconnected set `P` miss them
and separate no connected open set.  An isotopy of compact support that fixes `P` carries the
last system to one that crosses all the others transversally and is admissible with each of them,
in either order, relative to the regions that reach the boundary. -/
theorem exists_admissible_isotopy_of_families {σ : Type*} [Finite σ] {n : ℕ}
    {a : σ → Fin n → Circle → D.Surface} {c : Fin n → Circle → D.Surface}
    (ha : ∀ k i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a k i))
    (had : ∀ k, Pairwise fun i j => Disjoint (range (a k i)) (range (a k j)))
    (har : ∀ k, ∀ p ∉ circleSet (a k), p ∈ D.reachingPoints (circleSet (a k)))
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hcr : ∀ p ∉ circleSet c, p ∈ D.reachingPoints (circleSet c))
    {P : Set D.Surface} (hP : IsCompact P) (hPp : IsPreconnected P)
    (hPsep : ∀ W : Set D.Surface, IsOpen W → IsPreconnected W → P ⊆ W → IsPreconnected (W \ P))
    (hPa : ∀ k, Disjoint P (circleSet (a k))) (hPc : Disjoint P (circleSet c)) :
    ∃ L : Set D.Surface, IsCompact L ∧
      ∃ Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (P ∪ Lᶜ),
        ∀ k, HeegaardFloer.CurveFamily.Crosses (a k) (fun j => Φ.map 1 ∘ c j) ∧
          IsAdmissibleDiagram univ (a k) (fun j => Φ.map 1 ∘ c j)
            (D.reachingPoints (circleSet (a k) ∪ circleSet fun j => Φ.map 1 ∘ c j)) ∧
          IsAdmissibleDiagram univ (fun j => Φ.map 1 ∘ c j) (a k)
            (D.reachingPoints (circleSet (fun j => Φ.map 1 ∘ c j) ∪ circleSet (a k))) := by
  classical
  have : T2Space D.Surface := D.t2Space_surface
  have : SecondCountableTopology D.Surface := D.secondCountableTopology_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  set A₀ : Set D.Surface := (⋃ k, circleSet (a k)) ∪ circleSet c
  have hclosedc : IsClosed (circleSet c) :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (hc i).isEmbedding.continuous).isClosed
  have hA₀ : IsCompact A₀ := (isCompact_iUnion fun k => isCompact_iUnion fun i =>
      isCompact_range (ha k i).isEmbedding.continuous).union
    (isCompact_iUnion fun i => isCompact_range (hc i).isEmbedding.continuous)
  obtain ⟨Z, b, hZc, hbZ, hbc, hZoff, hT, hmeet, hbA⟩ := D.exists_slits hA₀ hP hPp hPsep
    (disjoint_union_right.2 ⟨disjoint_iUnion_right.2 hPa, hPc⟩)
  obtain ⟨L, hL, Φ, hΦ⟩ := FloerAnalysis.Isotopy.exists_ambientIsotopy_admissible
    ha had hc hcd (hZc.union hP.isClosed) (hbZ.trans subset_union_left) hbc
    (fun k => disjoint_union_left.2 ⟨hZoff.mono_right ((subset_iUnion (fun k => circleSet (a k))
      k).trans subset_union_left), hPa k⟩)
    (disjoint_union_left.2 ⟨hZoff.mono_right subset_union_right, hPc⟩)
    (fun y _ => hT _ subset_union_right hclosedc y)
    (fun k x hx => hmeet _ ((subset_iUnion (fun k => circleSet (a k)) k).trans subset_union_left) x
      (har k x hx).2)
    (fun x hx => hmeet _ subset_union_right x (hcr x hx).2)
  refine ⟨L, hL, Φ.restrict (union_subset_union_left _ subset_union_right), fun k => ?_⟩
  obtain ⟨hx, h1, h2⟩ := hΦ k
  set c' := fun j => Φ.map 1 ∘ c j
  have hcZ : Disjoint Z (circleSet c') := by
    refine disjoint_left.2 fun x hx hxc => ?_
    obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hxc
    have h := (Φ.map 1).injective (Φ.map_eq_self 1 _ (Or.inl (Or.inl hx)))
    exact disjoint_left.1 hZoff hx (Or.inr (mem_iUnion.2 ⟨j, u, h.symm⟩))
  have hoff : Disjoint Z (circleSet (a k) ∪ circleSet c') := disjoint_union_right.2
    ⟨hZoff.mono_right ((subset_iUnion (fun k => circleSet (a k)) k).trans subset_union_left), hcZ⟩
  exact ⟨hx, fun φ hφ => h1 φ ⟨hφ.1, fun y hy => hφ.2.1 y (hbA _ hoff hy), hφ.2.2⟩,
    fun φ hφ => h2 φ ⟨hφ.1, fun y hy => hφ.2.1 y (hbA _ (union_comm _ _ ▸ hoff) hy), hφ.2.2⟩⟩

/-- Every balanced diagram becomes admissible by an isotopy of its surface with compact support,
applied to the upper circles: then the circles cross transversally, every component of the
surface without the new upper circles reaches the boundary, and a periodic domain that vanishes
in the regions that reach the boundary and is nowhere negative is zero. -/
theorem exists_admissible_isotopy :
    ∃ L : Set D.Surface, IsCompact L ∧ ∃ Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ,
      HeegaardFloer.CurveFamily.Crosses D.lower (fun j => Φ.map 1 ∘ D.upper j) ∧
      (∀ p ∉ circleSet (fun j => Φ.map 1 ∘ D.upper j),
        (closure (D.inclusion '' connectedComponentIn
          (circleSet fun j => Φ.map 1 ∘ D.upper j)ᶜ p) ∩ (𝓡∂ 3).boundary M).Nonempty) ∧
      IsAdmissibleDiagram univ D.lower (fun j => Φ.map 1 ∘ D.upper j)
        {p | p ∉ circleSet D.lower ∪ circleSet (fun j => Φ.map 1 ∘ D.upper j) ∧
          (closure (D.inclusion '' connectedComponentIn
            (circleSet D.lower ∪ circleSet fun j => Φ.map 1 ∘ D.upper j)ᶜ p) ∩
              (𝓡∂ 3).boundary M).Nonempty} := by
  obtain ⟨L, hL, Φ, hΦ⟩ := D.exists_admissible_isotopy_of_families (a := fun _ : Unit => D.lower)
    (fun _ => D.lower_isSmoothEmbedding) (fun _ => D.lower_pairwise_disjoint)
    (fun _ p hp => ⟨hp, D.lower_reaches p hp⟩) D.upper_isSmoothEmbedding D.upper_pairwise_disjoint
    (fun p hp => ⟨hp, D.upper_reaches p hp⟩) isCompact_empty isPreconnected_empty
    (fun W _ hW _ => by simpa using hW) (fun _ => empty_disjoint _) (empty_disjoint _)
  refine ⟨L, hL, Φ.restrict subset_union_right, (hΦ ()).1, fun p hp =>
    D.reaches_isotoped hL (Φ.restrict subset_union_right) hp, (hΦ ()).2.1⟩

end BalancedDiagram

end Sutured

end
