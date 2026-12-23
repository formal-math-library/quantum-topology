import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.TorusBands
import Canon.Lemmas.Links3.Proofs.Manifold3.CutBands

/-!
# Three-manifolds cut along bands of tori

The proofs on cyclic surgery cut a manifold along finitely many disjoint tori with the help of
bicollars, `Manifold3.CyclicSurgery.bandCut`.  The results are those of the official cutting
`Manifold3.IsCutAlong` along the union of the tori.
-/

open Set Topology Function

namespace Published3.Links

variable {M : Type} [TopologicalSpace M] [T2Space M] {ι : Type} [Finite ι]

/-- **Cutting along tori.**  For finitely many disjoint embedded tori `t i` in a Hausdorff space,
the subset `X` is the space cut along their union exactly when it is what disjoint bicollars of the
tori leave off their open bands. -/
theorem isCutAlong_iff_exists_bandCut {t : ι → Circle × Circle → M} (ht : ∀ i, IsEmbedding (t i))
    (hd : Pairwise fun i j => Disjoint (range (t i)) (range (t j))) {X : Set M} :
    Manifold3.IsCutAlong (⋃ i, range (t i)) X ↔ ∃ b : ι → (Circle × Circle) × ℝ → M,
      (∀ i, IsOpenEmbedding (b i)) ∧ (Pairwise fun i j => Disjoint (range (b i)) (range (b j))) ∧
        (∀ i k, b i (k, 0) = t i k) ∧ X = Manifold3.CyclicSurgery.bandCut b := by
  let f : (Σ _ : ι, Circle × Circle) → ↥(⋃ i, range (t i)) := fun a =>
    ⟨t a.1 a.2, mem_iUnion.2 ⟨a.1, mem_range_self a.2⟩⟩
  have hfi : Injective f := by
    rintro ⟨i, k⟩ ⟨j, l⟩ h
    have h' : t i k = t j l := congrArg Subtype.val h
    obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (hd hij) ⟨k, rfl⟩ ⟨l, h'.symm⟩
    rw [(ht i).injective h']
  have hfs : Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨i, k, rfl⟩ := mem_iUnion.1 hy
    exact ⟨⟨i, k⟩, rfl⟩
  have hfc : Continuous f := (continuous_sigma fun i => (ht i).continuous).subtype_mk _
  let φ : (Σ _ : ι, Circle × Circle) ≃ₜ ↥(⋃ i, range (t i)) :=
    hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩)
  have hφ : ∀ i k, (φ ⟨i, k⟩ : M) = t i k := fun i k => rfl
  -- bands with the values of a collar leave the same set
  have hcut : ∀ (b : ι → (Circle × Circle) × ℝ → M) (c : ↥(⋃ i, range (t i)) × ℝ → M),
      (∀ i k s, c (φ ⟨i, k⟩, s) = b i (k, s)) →
        (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ = Manifold3.CyclicSurgery.bandCut b := by
    intro b c hbc
    refine congrArg compl (Subset.antisymm ?_ (iUnion_subset fun i => ?_))
    · rintro _ ⟨⟨x, s⟩, hs, rfl⟩
      obtain ⟨⟨i, k⟩, rfl⟩ := φ.surjective x
      exact mem_iUnion.2 ⟨i, (k, s), hs, (hbc i k s).symm⟩
    · rintro _ ⟨⟨k, s⟩, hs, rfl⟩
      exact ⟨(φ ⟨i, k⟩, s), hs, hbc i k s⟩
  constructor
  · rintro ⟨c, hc, h0, -, rfl⟩
    refine ⟨fun i p => c (φ ⟨i, p.1⟩, p.2), fun i => ?_, fun i j hij => ?_, fun i k => ?_,
      hcut _ c fun i k s => rfl⟩
    · exact hc.comp ((φ.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk).prodMap .id)
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      exact hij (congrArg Sigma.fst (φ.injective (congrArg Prod.fst (hc.injective hq)))).symm
    · exact (h0 _).trans (hφ i k)
  · rintro ⟨b, hb, hbd, hb0, rfl⟩
    let g : (Σ _ : ι, (Circle × Circle) × ℝ) → M := fun a => b a.1 a.2
    have hg : IsOpenEmbedding g := .of_continuous_injective_isOpenMap
      (continuous_sigma fun i => (hb i).continuous)
      (by
        rintro ⟨i, p⟩ ⟨j, q⟩ h
        have h' : b i p = b j q := h
        obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (hbd hij) ⟨p, rfl⟩ ⟨q, h'.symm⟩
        rw [(hb i).injective h'])
      (isOpenMap_sigma.2 fun i => (hb i).isOpenMap)
    let c : ↥(⋃ i, range (t i)) × ℝ → M :=
      g ∘ ((φ.symm.prodCongr (Homeomorph.refl ℝ)).trans Homeomorph.sigmaProdDistrib)
    have hcb : ∀ i k s, c (φ ⟨i, k⟩, s) = b i (k, s) := fun i k s => by
      simp [c, g, Homeomorph.sigmaProdDistrib]
    rw [← hcut b c hcb]
    refine isCutAlong_cutSet (isCompact_iUnion fun i => isCompact_range (ht i).continuous)
      (hg.comp (Homeomorph.isOpenEmbedding _)) fun x => ?_
    obtain ⟨⟨i, k⟩, rfl⟩ := φ.surjective x
    exact (hcb i k 0).trans ((hb0 i k).trans (hφ i k).symm)

/-- **Cutting along bands of tori.**  What is left off the open bands about finitely many disjoint
tori is the space cut along the union of the tori. -/
theorem isCutAlong_bandCut {b : ι → (Circle × Circle) × ℝ → M}
    (hb : Manifold3.CyclicSurgery.IsTorusBands b) :
    Manifold3.IsCutAlong (⋃ i, range fun k => b i (k, 0)) (Manifold3.CyclicSurgery.bandCut b) := by
  have hsub : ∀ i, (range fun k => b i (k, 0)) ⊆ range (b i) := fun i =>
    range_subset_iff.2 fun k => mem_range_self (k, 0)
  exact (isCutAlong_iff_exists_bandCut
    (fun i => (hb.isOpenEmbedding i).isEmbedding.comp (isEmbedding_prodMkLeft 0))
    fun i j hij => (hb.pairwise_disjoint hij).mono (hsub i) (hsub j)).2
      ⟨b, hb.isOpenEmbedding, hb.pairwise_disjoint, fun _ _ => rfl, rfl⟩

end Published3.Links
