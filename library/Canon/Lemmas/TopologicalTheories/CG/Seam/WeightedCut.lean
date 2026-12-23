/-
Weighted signatures of a cover of a manifold with a seam.
-/
import Canon.Lemmas.CassonGordon.Signature.Cut
import Canon.Lemmas.CassonGordon.Signature.InducedPiece
import Canon.Lemmas.CassonGordon.Signature.TubePush
import Canon.Lemmas.TopologicalTheories.CG.Seam.LiftedDeformation
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Seam

/-!
# Weighted signatures of a cover cut along a seam

Let a finite abelian group act on a closed oriented manifold over a space with a seam, by maps
over the identity, the projection being a covering over the collar only.  A slide of the collar
lifts and pushes the preimage of a band into that of the first piece, so each weighted signature
is the sum of those of the parts over the open pieces; branch points off the collar do not matter.

## Main results

* `FarTopology.CG.signatureOn_weighted_of_seam`: two pieces.
* `FarTopology.CG.signatureOn_weighted_classesIn_iUnion`: disjoint invariant open sets.
-/

open scoped Pointwise unitInterval
open Set Function Topology AlgebraicTopology

noncomputable section

namespace FarTopology.CG

variable {G : Type} [CommGroup G] [Fintype G] {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [CompactSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  {O : singularChain Y 4 → Y → Prop}

omit [Fintype G] [ContinuousConstSMul G Y] [T2Space Y] [CompactSpace Y] [TopologicalSpace Y] in
/-- Preimages under an invariant map are invariant. -/
theorem smul_preimage_of_invariant {X : Type*} {q : Y → X} (hqt : ∀ (a : G) y, q (a • y) = q y)
    (a : G) (A : Set X) : a • (q ⁻¹' A) = q ⁻¹' A := by
  ext y
  rw [mem_smul_set_iff_inv_smul_mem, mem_preimage, mem_preimage, hqt]

omit [Fintype G] in
/-- **A weighted signature on disjoint invariant open sets is additive.** -/
theorem signatureOn_weighted_classesIn_iUnion (hO : IsOrientation O)
    (hg : ∀ a : G, MapsOrientation ((Homeomorph.smul a : Y ≃ₜ Y) : C(Y, Y)) O O)
    {w : MonoidAlgebra ℚ G} (hw : w.mapDomain (·⁻¹) = w) {ι : Type} [Fintype ι] {U : ι → Set Y}
    (hU : ∀ i, IsOpen (U i)) (hd : Pairwise (onFun Disjoint U))
    (hinv : ∀ i, ∀ a : G, a • U i = U i) :
    ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G Y 2) w).signatureOn
        (classesIn (⋃ i, U i) 2) =
      ∑ i, ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G Y 2) w).signatureOn
        (classesIn (U i) 2) := by
  have := Oriented.finiteDimensional_middle hO (by norm_num) (rfl : 2 + 2 = 4)
  rw [classesIn_iUnion_of_pairwise_disjoint hU hd]
  refine LinearMap.BilinForm.signatureOn_iSup_of_orthogonal
    (LinearMap.BilinForm.weighted_isSymm (Oriented.selfPairing_isSymm hO (k := 2) rfl ⟨1, rfl⟩)
      (Oriented.selfPairing_cohomologyRep hO hg rfl) hw) fun i i' hii' x hx y hy => ?_
  exact Oriented.selfPairing_eq_zero_of_disjoint hO rfl (hU i') (hd hii') hx
    ((cohomologyRep G Y 2).asAlgebraHom_mem_of_invariant (fun a z hz => by
      have h := cohomologyRep_mem_classesIn a hz
      rwa [hinv i' a] at h) w hy)

omit [Fintype G] in
/-- **A weighted signature is additive along a seam.**  The projection need only be a covering
over the collar. -/
theorem signatureOn_weighted_of_seam {X M : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace M] [CompactSpace M] (S : Rho.Seam X M) (q : C(Y, X))
    (hq : IsCoveringMapOn q (range S.collar)) (hqt : ∀ (a : G) y, q (a • y) = q y)
    (hO : IsOrientation O)
    (hg : ∀ a : G, MapsOrientation ((Homeomorph.smul a : Y ≃ₜ Y) : C(Y, Y)) O O)
    {w : MonoidAlgebra ℚ G} (hu : IsUnit w) (hw : w.mapDomain (·⁻¹) = w) :
    ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G Y 2) w).signatureOn ⊤ =
      ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G Y 2) w).signatureOn
          (classesIn (q ⁻¹' S.Bᶜ) 2) +
        ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G Y 2) w).signatureOn
          (classesIn (q ⁻¹' S.Aᶜ) 2) := by
  set g : ℝ → ℝ := fun s => s + 2 * max 0 (min 1 (2 - |s|)) with hgdef
  have hgc : Continuous g := by fun_prop
  have hg2 : ∀ s, 2 ≤ |s| → g s = s := fun s hs => by
    simp only [hgdef]
    rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
    ring
  set K : Set X := S.collar '' (Icc (-2) 2 ×ˢ univ) with hKdef
  have hK : IsClosed K :=
    ((isCompact_Icc.prod isCompact_univ).image S.collar.continuous).isClosed
  let P : C(I × X, X) :=
    (S.push g hgc hg2).comp ⟨fun p => ((p.1 : ℝ), p.2), by fun_prop⟩
  have hU : ∀ t, ∀ x ∈ range S.collar, P (t, x) ∈ range S.collar := by
    rintro t _ ⟨⟨s, m⟩, rfl⟩
    exact ⟨_, (S.pushFun_collar g t s m).symm⟩
  have hsupp : ∀ t, ∀ x ∉ K, P (t, x) = x := fun t x hx => by
    by_cases hc : x ∈ range S.collar
    · obtain ⟨⟨s, m⟩, rfl⟩ := hc
      have hs : 2 ≤ |s| := le_of_not_gt fun h =>
        hx ⟨(s, m), ⟨⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩, trivial⟩, rfl⟩
      exact (S.pushFun_collar g t s m).trans (by simp [hg2 s hs])
    · exact S.pushFun_of_notMem g t hc
  obtain ⟨h, hh, hP⟩ := exists_homotopic_id_lift q S.isOpenEmbedding.isOpen_range hK
    (image_subset_range _ _) hq P (fun x => S.push_zero hgc hg2 x) hsupp hU
  have hmaps : MapsTo h (q ⁻¹' (S.collar '' (Ioo (-1 : ℝ) 1 ×ˢ univ))) (q ⁻¹' S.Bᶜ) := by
    rintro y ⟨⟨s, m⟩, ⟨hs, -⟩, hy⟩
    show q (h y) ∈ S.Bᶜ
    rw [hP, ← hy, show P (1, S.collar (s, m)) = S.collar (g s, m) from
      (S.push_one_collar hgc hg2 s m), mem_compl_iff, S.mem_B, not_le]
    have : (1 : ℝ) ≤ 2 - |s| := by linarith [abs_lt.2 ⟨hs.1, hs.2⟩]
    simp only [hgdef, min_eq_left this, max_eq_right (zero_le_one' ℝ)]
    linarith [hs.1]
  have hcov : q ⁻¹' S.Bᶜ ∪ q ⁻¹' S.Aᶜ ∪ q ⁻¹' (S.collar '' (Ioo (-1 : ℝ) 1 ×ˢ univ)) = univ :=
    eq_univ_of_forall fun y => by
      by_cases hA : q y ∈ S.A
      · by_cases hB : q y ∈ S.B
        · obtain ⟨m, hm⟩ := S.inter ⟨hA, hB⟩
          exact Or.inr ⟨(0, m), ⟨⟨by norm_num, one_pos⟩, trivial⟩, hm⟩
        · exact Or.inl (Or.inl hB)
      · exact Or.inl (Or.inr hA)
  have hdisj : Disjoint (q ⁻¹' S.Bᶜ) (q ⁻¹' S.Aᶜ) := disjoint_left.2 fun y hB hA =>
    (S.union.symm.subset (mem_univ (q y))).elim hA hB
  exact Oriented.signatureOn_weighted_of_cut hO hg (by norm_num) rfl (⟨1, rfl⟩ : Even 2) hu hw
    (S.isClosed_B.isOpen_compl.preimage q.continuous)
    (S.isClosed_A.isOpen_compl.preimage q.continuous)
    ((S.isOpenEmbedding.isOpenMap _ (isOpen_Ioo.prod isOpen_univ)).preimage q.continuous)
    hcov hdisj (fun a => smul_preimage_of_invariant hqt a _)
    (fun a => smul_preimage_of_invariant hqt a _)
    fun b hb hbA _ => mem_coboundariesOn_of_homotopic hb hbA hh hmaps

end FarTopology.CG
