/-
Isotopies of pointed Heegaard diagrams are isotopies of the Heegaard surface.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Isotopy
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.IsotopyHomotopic
import Canon.Manifold3.HeegaardMove

/-!
# Isotopies of pointed Heegaard diagrams and isotopies of the surface

An isotopy of pointed Heegaard diagrams is a continuous family of disjoint circles off the
basepoints.  Every piece of the surface without the circles holds a basepoint, so no circle is
null-homotopic off the basepoints, and for smooth circles such a family exists exactly when a smooth
isotopy of the surface that fixes the basepoints carries the circles onto the new ones.

## Main results

* `Manifold3.exists_isDiagramIsotopy_iff`
-/

open FloerAnalysis.Isotopy (AmbientIsotopy)
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {ι : S → M} {n k : ℕ} {c c' : Fin n → Circle → S} {w : Fin k → S}

/-- A circle of a family is not null-homotopic off the basepoints if every piece of the surface
without the circles holds a basepoint. -/
theorem not_loopHomotopic_of_component (hι : IsEmbedding ι)
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hw : ∀ x ∈ range ι \ circleSet fun i => ι ∘ c i, ∃! j,
      ι (w j) ∈ connectedComponentIn (range ι \ circleSet fun i => ι ∘ c i) x)
    {U : Opens S} (hU : ∀ j, w j ∉ U) {i : Fin n} (hi : ∀ u, c i u ∈ U) (x : U) :
    ¬ Surface.LoopHomotopic (FloerAnalysis.MOV.unitLoop fun u => (⟨c i u, hi u⟩ : U))
      fun _ => x := by
  intro h
  obtain ⟨Δ, hΔ, hK, hdis, hcl⟩ := FloerAnalysis.MOV.exists_disc_of_loopHomotopic_const
    (FloerTheory.AbsoluteGrading.isSmoothEmbedding_codRestrict (hc i) hi) h
  have hr : Subtype.val '' (range fun u => (⟨c i u, hi u⟩ : U)) = range (c i) := by
    rw [← range_comp]
    rfl
  have hK' : IsClosed (Subtype.val '' Δ ∪ range (c i)) := by
    rw [← hr, ← image_union]
    exact (hK.image continuous_subtype_val).isClosed
  have hΔ' : IsOpen (Subtype.val '' Δ) := U.isOpen.isOpenMap_subtype_val Δ hΔ
  have hne : (Subtype.val '' Δ).Nonempty :=
    (closure_nonempty_iff.1 ((range_nonempty _).mono hcl)).image _
  obtain ⟨p, hp, hpc⟩ := (FloerAnalysis.dense_compl_iUnion_range
    (FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding hc hd)).inter_open_nonempty _ hΔ' hne
  have hset : (circleSet fun i => ι ∘ c i) = ι '' ⋃ i, range (c i) := by
    simp only [circleSet, range_comp, image_iUnion]
  have hpM : ι p ∈ range ι \ circleSet fun i => ι ∘ c i := by
    refine ⟨mem_range_self p, fun hp' => hpc ?_⟩
    rw [hset] at hp'
    exact (hι.injective.mem_set_image).1 hp'
  obtain ⟨j, hj, -⟩ := hw (ι p) hpM
  set C := connectedComponentIn (range ι \ circleSet fun i => ι ∘ c i) (ι p) with hC
  have hCr : C ⊆ range ι \ circleSet fun i => ι ∘ c i := connectedComponentIn_subset _ _
  have hpre : IsPreconnected (ι ⁻¹' C) := by
    rw [← hι.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset (hCr.trans sdiff_subset)]
    exact isPreconnected_connectedComponentIn
  have hoff : ι ⁻¹' C ⊆ Subtype.val '' Δ := by
    refine hpre.subset_left_of_subset_union hΔ' hK'.isOpen_compl
      (disjoint_left.2 fun y hy hy' => hy' (Or.inl hy)) ?_ ⟨p, mem_connectedComponentIn hpM, hp⟩
    intro y hy
    by_cases hyK : y ∈ Subtype.val '' Δ ∪ range (c i)
    · refine hyK.imp id fun hyr => absurd ?_ (hCr hy).2
      rw [hset]
      exact mem_image_of_mem ι (mem_iUnion_of_mem i hyr)
    · exact Or.inr hyK
  obtain ⟨y, -, hy⟩ := hoff hj
  exact hU j (hy ▸ y.2)

/-- A continuous isotopy of smooth circles off the basepoints gives a smooth one. -/
theorem isSmoothCircleIsotopy_of_isCircleIsotopy (hι : IsEmbedding ι)
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hc' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' i))
    (hd' : Pairwise fun i j => Disjoint (range (c' i)) (range (c' j)))
    (hw : ∀ x ∈ range ι \ circleSet fun i => ι ∘ c i, ∃! j,
      ι (w j) ∈ connectedComponentIn (range ι \ circleSet fun i => ι ∘ c i) x)
    (h : IsCircleIsotopy (range ι) (range (ι ∘ w)) (fun i => ι ∘ c i) fun i => ι ∘ c' i) :
    FloerAnalysis.IsSmoothCircleIsotopy (range w) c c' := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  let U : Opens S := ⟨(range w)ᶜ, (finite_range w).isClosed.isOpen_compl⟩
  have hmem : ∀ i p, ∃ x : U, ι x = F i p := fun i p => by
    obtain ⟨⟨x, hx⟩, hp⟩ := ((ht p.1).1 i).2 ⟨p.2, rfl⟩
    refine ⟨⟨x, fun ⟨j, hj⟩ => hp ⟨j, ?_⟩⟩, hx⟩
    rw [comp_apply, hj, hx]
  choose G hG using hmem
  have hGc : ∀ i, Continuous (G i) := fun i => by
    rw [Topology.IsInducing.subtypeVal.continuous_iff, hι.continuous_iff]
    exact (hF i).congr fun p => (hG i p).symm
  have hGr : ∀ i t, ι '' (range fun u => (G i (t, u) : S)) = range fun u => F i (t, u) :=
    fun i t => by
      rw [← range_comp]
      exact congrArg range (funext fun u => hG i (t, u))
  have h0' : ∀ i, (range fun u => (G i (0, u) : S)) = range (c i) := fun i =>
    hι.injective.image_injective (by rw [hGr, h0, range_comp])
  have h1' : ∀ i, (range fun u => (G i (1, u) : S)) = range (c' i) := fun i =>
    hι.injective.image_injective (by rw [hGr, h1, range_comp])
  have hU : ∀ i u, c i u ∈ U := fun i u => by
    obtain ⟨v, hv⟩ := (h0' i).symm.subset (mem_range_self u)
    exact hv ▸ (G i (0, v)).2
  have hU' : ∀ i u, c' i u ∈ U := fun i u => by
    obtain ⟨v, hv⟩ := (h1' i).symm.subset (mem_range_self u)
    exact hv ▸ (G i (1, v)).2
  have hinj : ∀ i t, Injective fun u => G i (t, u) := fun i t u v huv =>
    ((ht t).1 i).1.injective (by simpa only [hG] using congrArg (fun x : U => ι x) huv)
  have hval : ∀ {a : Circle → U} {b : Circle → S} (hb : ∀ u, b u ∈ U),
      (range fun u => (a u : S)) = range b → range a = range fun u => (⟨b u, hb u⟩ : U) :=
    fun hb hab => Subtype.val_injective.image_injective (by
      rw [← range_comp, ← range_comp]
      exact hab)
  have hdU : ∀ {b : Fin n → Circle → S} (hb : ∀ i u, b i u ∈ U),
      (Pairwise fun i j => Disjoint (range (b i)) (range (b j))) →
        Pairwise fun i j => Disjoint (range fun u => (⟨b i u, hb i u⟩ : U))
          (range fun u => (⟨b j u, hb j u⟩ : U)) := fun hb hb' i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact disjoint_left.1 (hb' hij) (mem_range_self u) ⟨v, congrArg Subtype.val hv⟩
  obtain ⟨H, hH, hH0, hH1, hHt⟩ := FloerAnalysis.MOV.isSmoothCircleIsotopy_of_homotopy
    (fun i => FloerTheory.AbsoluteGrading.isSmoothEmbedding_codRestrict (hc i) (hU i)) (hdU hU hd)
    (fun i => FloerTheory.AbsoluteGrading.isSmoothEmbedding_codRestrict (hc' i) (hU' i)) (hdU hU' hd')
    (fun i x => not_loopHomotopic_of_component (U := U) hι hc hd hw
      (fun j hj => (show w j ∉ range w from hj) (mem_range_self j)) (hU i) x)
    fun i => ⟨G i, hGc i, hinj i 0, hinj i 1, hval (hU i) (h0' i), hval (hU' i) (h1' i)⟩
  have hrr : ∀ {m : ℕ} (a : Fin m → Circle → U), (range fun i => range fun u => (a i u : S)) =
      image Subtype.val '' range fun i => range (a i) := fun a => by
    rw [← range_comp]
    exact congrArg range (funext fun i => range_comp Subtype.val (a i))
  refine ⟨fun i p => H i p, fun i => contMDiff_subtype_val.comp (hH i), ?_, ?_, fun t hts =>
    ⟨fun i => ⟨FloerTheory.AbsoluteGrading.isSmoothEmbedding_coe_comp ((hHt t hts).1 i).1, ?_⟩,
      fun i j hij => ?_⟩⟩
  · rw [hrr fun i u => H i (0, u), hH0]
    exact (hrr fun i u => (⟨c i u, hU i u⟩ : U)).symm
  · rw [hrr fun i u => H i (1, u), hH1]
    exact (hrr fun i u => (⟨c' i u, hU' i u⟩ : U)).symm
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ hu
    exact (H i (t, u)).2 hu
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact disjoint_left.1 ((hHt t hts).2 hij) (mem_range_self u) ⟨v, Subtype.ext hv⟩

omit [RiemannSurface S] in
/-- A smooth isotopy of the surface that fixes the basepoints moves the circles by an isotopy. -/
theorem exists_isCircleIsotopy_of_ambientIsotopy (hι : IsEmbedding ι)
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hw : ∀ i j, w j ∉ range (c i)) (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (range w))
    (h : (range fun i => Φ.map 1 '' range (c i)) = range (range ∘ c')) :
    ∃ σ : Equiv.Perm (Fin n), IsCircleIsotopy (range ι) (range (ι ∘ w)) (fun i => ι ∘ c i)
      fun i => ι ∘ c' (σ i) := by
  choose σ hσ using fun i => h.subset (mem_range_self i)
  have hσi : Injective σ := fun i j hij => by_contra fun hne => by
    have he := (hσ i).symm.trans ((congrArg (range ∘ c') hij).trans (hσ j))
    exact (range_nonempty (c i)).ne_empty (disjoint_self.1
      ((hd hne).mono_right ((Φ.map 1).injective.image_injective he).le))
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi),
    fun i p => ι (Φ.map p.1 (c i p.2)), fun i => hι.continuous.comp (Φ.contMDiff_map.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((hc i).contMDiff.continuous.comp continuous_snd))), fun i => ?_, fun i => ?_,
    fun t => ⟨fun i => ⟨hι.comp ((Φ.map t).toHomeomorph.isEmbedding.comp (hc i).isEmbedding), ?_⟩,
      fun i j hij => ?_⟩⟩
  · simp [Φ.map_zero, comp_def]
  · show _ = range (ι ∘ c' (σ i))
    rw [range_comp ι, show range (c' (σ i)) = _ from hσ i, ← range_comp, ← range_comp]
    simp [comp_def]
  · rintro _ ⟨u, rfl⟩
    exact ⟨mem_range_self _, fun ⟨j, hj⟩ => hw i j ⟨u, (Φ.map t).injective (hι.injective
      (hj.symm.trans (congrArg ι (Φ.map_eq_self t _ (mem_range_self j)).symm)))⟩⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact disjoint_left.1 (hd hij) (mem_range_self u)
      ⟨v, (Φ.map t).injective (hι.injective hv)⟩

/-- The numbering of the circles of a pointed Heegaard diagram is immaterial. -/
theorem IsPointedHeegaardDiagram.comp_perm [T2Space M] {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
    (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w) (σ τ : Equiv.Perm (Fin (g + k - 1))) :
    IsPointedHeegaardDiagram g k H₁ H₂ (fun i => α (σ i)) (fun i => β (τ i)) w := by
  have hset : ∀ (γ : Fin (g + k - 1) → Circle → M) (ρ : Equiv.Perm (Fin (g + k - 1))),
      (circleSet fun i => γ (ρ i)) = circleSet γ := fun γ ρ =>
    ρ.surjective.iUnion_comp fun i => range (γ i)
  exact
    { isHeegaardSplitting := h.isHeegaardSplitting
      lower_isEmbedding := fun i => h.lower_isEmbedding (σ i)
      upper_isEmbedding := fun i => h.upper_isEmbedding (τ i)
      lower_subset := fun i => h.lower_subset (σ i)
      upper_subset := fun i => h.upper_subset (τ i)
      lower_disjoint := fun i j hij => h.lower_disjoint (σ.injective.ne hij)
      upper_disjoint := fun i j hij => h.upper_disjoint (τ.injective.ne hij)
      lower_bounds := fun i => h.lower_bounds (σ i)
      upper_bounds := fun i => h.upper_bounds (τ i)
      transverse := by simpa only [hset] using h.transverse
      basepoint_pos := h.basepoint_pos
      basepoint_injective := h.basepoint_injective
      basepoint_mem := by simpa only [hset] using h.basepoint_mem
      lower_component := by simpa only [hset] using h.lower_component
      upper_component := by simpa only [hset] using h.upper_component }

/-- **Isotopies of pointed Heegaard diagrams are isotopies of the surface.**  Two pointed diagrams
of smooth circles on a Heegaard surface are isotopic, up to the numbering of the circles, exactly
when there are two smooth isotopies of the surface that fix the basepoints, one carrying the lower
circles to the new lower circles and one the upper circles to the new upper circles. -/
theorem exists_isDiagramIsotopy_iff [T2Space M] [CompactSpace S] {g : ℕ} {H₁ H₂ : Set M}
    (hι : IsEmbedding ι) (hr : range ι = H₁ ∩ H₂) {α β α' β' : Fin (g + k - 1) → Circle → S}
    (hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α i))
    (hβ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (β i))
    (hα' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α' i))
    (hβ' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (β' i))
    (h : IsPointedHeegaardDiagram g k H₁ H₂ (fun i => ι ∘ α i) (fun i => ι ∘ β i) (ι ∘ w))
    (h' : IsPointedHeegaardDiagram g k H₁ H₂ (fun i => ι ∘ α' i) (fun i => ι ∘ β' i) (ι ∘ w)) :
    (∃ σ τ : Equiv.Perm (Fin (g + k - 1)), IsDiagramIsotopy g k H₁ H₂ (ι ∘ w)
        (fun i => ι ∘ α i, fun i => ι ∘ β i) (fun i => ι ∘ α' (σ i), fun i => ι ∘ β' (τ i))) ↔
      ∃ Φ Ψ : AmbientIsotopy 𝓘(ℝ, ℂ) (range w),
        (range fun i => Φ.map 1 '' range (α i)) = range (range ∘ α') ∧
          (range fun i => Ψ.map 1 '' range (β i)) = range (range ∘ β') := by
  have hdis : ∀ {γ : Fin (g + k - 1) → Circle → S},
      (Pairwise fun i j => Disjoint (range (ι ∘ γ i)) (range (ι ∘ γ j))) →
        Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)) := fun {γ} hγ i j hij => by
    have h : Disjoint (range (ι ∘ γ i)) (range (ι ∘ γ j)) := hγ hij
    rw [range_comp, range_comp] at h
    exact (disjoint_image_iff hι.injective).1 h
  constructor
  · rintro ⟨σ, τ, -, -, hA, hB⟩
    have key : ∀ {γ γ' : Fin (g + k - 1) → Circle → S} (ρ : Equiv.Perm (Fin (g + k - 1))),
        FloerAnalysis.IsSmoothCircleIsotopy (range w) γ (fun i => γ' (ρ i)) →
          ∃ Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (range w),
            (range fun i => Φ.map 1 '' range (γ i)) = range (range ∘ γ') := fun ρ hγ => by
      obtain ⟨D, hD, hD', hD0, hfix, hcarry⟩ :=
        FloerAnalysis.BP.exists_diffeotopy_of_isSmoothCircleIsotopy (finite_range w).isClosed
          isCompact_univ (subset_univ _) hγ
      exact ⟨⟨D, hD, hD', hD0, hfix⟩, hcarry.trans (ρ.surjective.range_comp (range ∘ _))⟩
    rw [← hr] at hA hB
    obtain ⟨Φ, hΦ⟩ := key σ (isSmoothCircleIsotopy_of_isCircleIsotopy hι hα (hdis h.lower_disjoint)
      (fun i => hα' (σ i)) (fun i j hij => hdis h'.lower_disjoint (σ.injective.ne hij))
      (by rw [hr]; exact h.lower_component) hA)
    obtain ⟨Ψ, hΨ⟩ := key τ (isSmoothCircleIsotopy_of_isCircleIsotopy hι hβ (hdis h.upper_disjoint)
      (fun i => hβ' (τ i)) (fun i j hij => hdis h'.upper_disjoint (τ.injective.ne hij))
      (by rw [hr]; exact h.upper_component) hB)
    exact ⟨Φ, Ψ, hΦ, hΨ⟩
  · rintro ⟨Φ, Ψ, hΦ, hΨ⟩
    have hoff : ∀ {γ : Fin (g + k - 1) → Circle → S} i j, ι (w j) ∉ (circleSet fun i => ι ∘ γ i) →
        w j ∉ range (γ i) := fun i j hj ⟨u, hu⟩ =>
      hj (mem_iUnion_of_mem i ⟨u, congrArg ι hu⟩)
    obtain ⟨σ, hA⟩ := exists_isCircleIsotopy_of_ambientIsotopy hι hα (hdis h.lower_disjoint)
      (fun i j => hoff i j fun hj => (h.basepoint_mem j).2 (Or.inl hj)) Φ hΦ
    obtain ⟨τ, hB⟩ := exists_isCircleIsotopy_of_ambientIsotopy hι hβ (hdis h.upper_disjoint)
      (fun i j => hoff i j fun hj => (h.basepoint_mem j).2 (Or.inr hj)) Ψ hΨ
    exact ⟨σ, τ, h, h'.comp_perm σ τ, hr ▸ hA, hr ▸ hB⟩

end Manifold3
