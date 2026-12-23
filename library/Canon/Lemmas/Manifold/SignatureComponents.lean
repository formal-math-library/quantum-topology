/-
The signature of a closed 4-manifold is the sum of those of its open and closed pieces.
-/
import Canon.AlgebraicTopology.RelativeSum
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.Inertia.CommonPullback
import Canon.Lemmas.Inertia.Pi
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.RelativeCohomology.TriadCup
import Canon.Lemmas.SingularCohomology.RealFinite

/-!
# Additivity of the signature over components

Let a closed oriented 4-manifold `W` be the union of finitely many disjoint open subsets `U i`.
The sum of the images of fundamental cycles of the pieces is a fundamental cycle of `W`, and the
restriction of cocycles to the pieces is surjective; so the intersection form of `W` and the
orthogonal sum of those of the pieces have a common pull-back.

## Main results

* `Manifold.IsSignature.eq_sum_restrictOpens`: the signature of `W` is the sum of the signatures
  of the pieces.
-/

open AlgebraicTopology TopologicalSpace
open scoped Manifold

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]
  [T2Space W] [CompactSpace W] [BoundarylessManifold J W]

/-- A piece of a finite open partition is open and closed. -/
theorem isClopen_of_pairwise_disjoint {X ι : Type*} [TopologicalSpace X] (U : ι → Opens X)
    (hd : Pairwise fun i j => Disjoint (U i : Set X) (U j)) (hc : ∀ x, ∃ i, x ∈ U i) (i : ι) :
    IsClopen (U i : Set X) := by
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx => ?_), (U i).2⟩
  obtain ⟨j, hj⟩ := hc x
  exact ⟨U j, Set.subset_compl_iff_disjoint_right.2 (hd fun h => hx (h ▸ hj)), (U j).2, hj⟩

/-- Relative cocycles on finitely many disjoint open and closed pieces are the restrictions of one
relative cocycle of the whole space. -/
theorem exists_forall_relativeCocycleMap_eq {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A]
    [Module R A] {Y : Type} [TopologicalSpace Y] {ι : Type*} [Fintype ι] {X : ι → Type}
    [∀ i, TopologicalSpace (X i)] {n : ℕ} (f : ∀ i, C(X i, Y))
    (hf : ∀ i, Topology.IsEmbedding (f i)) (hcl : ∀ i, IsClopen (Set.range (f i)))
    (hd : Pairwise fun i j => Disjoint (Set.range (f i)) (Set.range (f j))) {S : ∀ i, Set (X i)}
    {T : Set Y} (hmaps : ∀ i, Set.MapsTo (f i) (S i) T) (hsub : ∀ i, f i ⁻¹' T ⊆ S i)
    (φ : ∀ i, relativeCocycles R (X i) A (S i) n) :
    ∃ ψ : relativeCocycles R Y A T n,
      ∀ i, relativeCocycleMap R A n (f i) (hmaps i) ψ = φ i := by
  classical
  refine ⟨∑ i, relativeCocycleExtend R A n (f i) (hf i) (hcl i) (hsub i) (φ i), fun j => ?_⟩
  rw [map_sum, Finset.sum_eq_single j (fun i _ hij => ?_)
    (fun h => absurd (Finset.mem_univ j) h)]
  · exact Subtype.ext (singularCochainMap_singularCochainExtend (R := R) n (f j) (hf j).injective _)
  refine Subtype.ext (funext fun σ => singularCochainExtend_apply_of_not_exists (R := R) n (f i) _ _
    fun ⟨τ, hτ⟩ => ?_)
  obtain ⟨s₀⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
  have h := congrArg (fun ρ => SingularSimplex.toMap ρ s₀) hτ
  simp only [toMap_toSSet_map] at h
  exact Set.disjoint_left.1 (hd hij) (Set.mem_range_self _) ⟨_, h.symm⟩

/-- **The signature of a closed oriented 4-manifold is the sum of the signatures of finitely many
disjoint open pieces which cover it.** -/
theorem IsSignature.eq_sum_restrictOpens {o : Orientation J W} {ι : Type*} [Fintype ι]
    (U : ι → Opens W) (hd : Pairwise fun i j => Disjoint (U i : Set W) (U j))
    (hc : ∀ x, ∃ i, x ∈ U i) {s : ℤ} (hs : IsSignature 1 o s) {t : ι → ℤ}
    (ht : ∀ i, IsSignature 1 (o.restrictOpens (U i)) (t i)) : s = ∑ i, t i := by
  classical
  have hclopen := isClopen_of_pairwise_disjoint U hd hc
  have : ∀ i, CompactSpace (U i) := fun i =>
    isCompact_iff_compactSpace.1 (hclopen i).1.isCompact
  choose z Qi hz hQi hti using fun i => isSignature_iff_exists_sigPos_sub_sigNeg.1 (ht i)
  have hempty : J.boundary W = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  have hemptyU : ∀ i, J.boundary (U i) = ∅ := fun i =>
    ModelWithCorners.Boundaryless.boundary_eq_empty
  let f : ∀ i, C(U i, W) := fun i => ⟨Subtype.val, continuous_subtype_val⟩
  have hf : ∀ i, Topology.IsEmbedding (f i) := fun i => Topology.IsEmbedding.subtypeVal
  have hrange : ∀ i, Set.range (f i) = U i := fun i => Subtype.range_val
  have hfcl : ∀ i, IsClopen (Set.range (f i)) := fun i => by rw [hrange]; exact hclopen i
  set zW : singularChain W (2 * 1 + 2 * 1) := ∑ i, singularChainPush _ (f i) (z i) with hzW
  have hzWF : IsFundamentalCycle o zW := by
    refine isFundamentalCycle_iff.2 ⟨?_, ?_, fun x hx => ?_⟩
    · obtain ⟨z₀, -, h₀, -⟩ := isSignature_iff_exists_sigPos_sub_sigNeg.1 hs
      exact h₀.1
    · rw [hzW, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn _ (f i)
        (fun y (hy : y ∈ J.boundary (U i)) => absurd hy (by rw [hemptyU]; exact id)) (hz i).2.1
    · obtain ⟨i, hi⟩ := hc x
      have hpush := IsLocalCycleAt.push (o := o.restrictOpens (U i)) (o' := o) (hz i).1 (f i)
          (x := (⟨x, hi⟩ : U i))
        BoundarylessManifold.isInteriorPoint hx
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
        (o.restrictOpens_preserves (U i) ⟨x, hi⟩)
        (fun y h => Subtype.ext h) ((isFundamentalCycle_iff.1 (hz i)).2.2 _
          BoundarylessManifold.isInteriorPoint)
      refine hpush.of_homologousRel ⟨0, ∑ j ∈ Finset.univ.erase i, singularChainPush _ (f j) (z j),
        Submodule.sum_mem _ fun j hj => singularChainPush_mem_singularChainsIn_of_forall _ (f j)
          (T := {x}ᶜ) (fun y (hy : (y : W) = x) => Set.disjoint_left.1 (hd
              (Finset.ne_of_mem_erase hj))
            y.2 (hy ▸ hi)) (z j), ?_⟩
      rw [map_zero, hzW, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      abel
  obtain ⟨Q, hQ⟩ := IntersectionForm.exists_quadraticForm_of_boundary_mem
    (S := J.boundary W) (m := 2 * 1) (z := zW) hzWF.2.1
  rw [hs.eq_of_compactSpace (isSignature_iff_exists_sigPos_sub_sigNeg.2 ⟨zW, Q, hzWF, hQ, rfl⟩)]
  have : FiniteDimensional ℝ (relativeCohomology ℝ W ℝ (J.boundary W) (2 * 1)) := by
    rw [hempty]
    exact finiteDimensional_relativeCohomology_empty_of_compactSpace J W 1
  have : ∀ i, FiniteDimensional ℝ (relativeCohomology ℝ (U i) ℝ (J.boundary (U i)) (2 * 1)) :=
    fun i => by
      rw [hemptyU]
      exact finiteDimensional_relativeCohomology_empty_of_compactSpace J (U i) 1
  have hsub : ∀ i, f i ⁻¹' J.boundary W ⊆ J.boundary (U i) := fun i => by simp [hempty]
  have hmaps : ∀ i, Set.MapsTo (f i) (J.boundary (U i)) (J.boundary W) := fun i => by
    rw [hemptyU]
    exact Set.mapsTo_empty _ _
  rw [Finset.sum_congr rfl fun i _ => hti i]
  have key := @QuadraticForm.sigPos_sub_sigNeg_eq_sum ι _
    (fun i => relativeCohomology ℝ (U i) ℝ (J.boundary (U i)) (2 * 1)) _ _ _ Qi
    (relativeCocycles ℝ W ℝ (J.boundary W) (2 * 1))
    (relativeCohomology ℝ W ℝ (J.boundary W) (2 * 1)) _ _ _ _ _ Q (Submodule.mkQ _)
    (fun i => (Submodule.mkQ _).comp (relativeCocycleMap ℝ ℝ (2 * 1) (f i) (hmaps i)))
    (Submodule.mkQ_surjective _)
  refine key (fun a => ?_) fun φ => ?_
  · choose φ hφ using fun i => Submodule.Quotient.mk_surjective _ (a i)
    obtain ⟨ψ, hψ⟩ := exists_forall_relativeCocycleMap_eq f hf hfcl
      (fun i j hij => by simpa only [hrange] using hd hij) hmaps hsub φ
    exact ⟨ψ, funext fun j => (congrArg Submodule.Quotient.mk (hψ j)).trans (hφ j)⟩
  rw [Submodule.mkQ_apply, hQ, hzW, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (linearCombination_singularCochainMap_eq (R := ℝ) _ (f i) _ (z i)).symm.trans ?_
  rw [singularCochainMap_cochainCup]
  exact (hQi i (relativeCocycleMap ℝ ℝ (2 * 1) (f i) (hmaps i) φ)).symm

end Manifold

end
