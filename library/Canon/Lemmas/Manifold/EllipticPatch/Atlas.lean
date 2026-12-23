/-
Finite atlases of patches and the local Sobolev size of smooth sections.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.Geometry.Manifold.DifferentialOperator
import Canon.Lemmas.Analysis.EllipticTorus.Compact
import Canon.Lemmas.Manifold.EllipticPatch.LocalCoeff

/-!
# Finite atlases of patches

A closed manifold is covered by finitely many patches with a subordinate partition of unity.  The
size of order `k` of a smooth section is the sum over the patches of the norms of order `k` of
the coefficients of its pieces.  Sequences bounded in one order have subsequences that are Cauchy
one order below.

## Main definitions

* `EllipticPatch.Atlas`: the patches and the partition of unity.
* `EllipticPatch.Atlas.Fits`: the preferred trivialisations cover the patches.
* `EllipticPatch.Atlas.size`: the local Sobolev size.

## Main results

* `EllipticPatch.exists_atlas_of_patches`, `EllipticPatch.exists_atlas`: existence of atlases.
* `EllipticPatch.Atlas.exists_subseq_cauchy`: the selection theorem of Rellich.
-/

open Bundle Set Function EllipticTorus Filter Manifold
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace EllipticPatch

/-- Finitely many patches with centres and a subordinate partition of unity. -/
structure Atlas (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] where
  /-- The number of patches. -/
  card : ℕ
  /-- The centres, whose preferred trivialisations are used. -/
  center : Fin card → M
  /-- The patches. -/
  patch : Fin card → Patch n M
  /-- The weights. -/
  weight : Fin card → C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯
  /-- The weights have compact support in the patches. -/
  tsupport_subset : ∀ i, tsupport (weight i) ⊆ (patch i).chart.source
  /-- The weights sum to one. -/
  sum_eq_one : ∀ x, ∑ i, weight i x = 1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [CompactSpace M] [T2Space M]

/-- An atlas made of members of a given family of patches around all points. -/
theorem exists_atlas_of_patches [IsManifold (𝓡 n) ∞ M] (P : M → Patch n M)
    (hP : ∀ p, p ∈ (P p).chart.source) :
    ∃ A : Atlas n M, ∀ i, A.patch i = P (A.center i) := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p => (P p).chart.source)
    (fun p => (P p).chart.open_source) fun x _ => mem_iUnion.2 ⟨x, hP x⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n)
    isClosed_univ (fun i : Fin t.card => (P (t.equivFin.symm i)).chart.source)
    (fun i => (P _).chart.open_source) fun x hx => by
      obtain ⟨p, hp, hx'⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨t.equivFin ⟨p, hp⟩, by simpa using hx'⟩
  refine ⟨⟨t.card, fun i => t.equivFin.symm i, fun i => P (t.equivFin.symm i), fun i => f i,
    hf, fun x => ?_⟩, fun i => rfl⟩
  rw [← finsum_eq_sum_of_fintype]
  exact f.sum_eq_one (mem_univ x)

/-- An atlas whose patches lie in given neighbourhoods of their centres. -/
theorem exists_atlas [IsManifold (𝓡 n) ∞ M] (O : M → Set M) (hO : ∀ p, O p ∈ 𝓝 p) :
    ∃ A : Atlas n M, ∀ i, (A.patch i).chart.source ⊆ O (A.center i) := by
  choose P hpP hPO using fun p => exists_patch (n := n) p (hO p)
  obtain ⟨A, hA⟩ := exists_atlas_of_patches P hpP
  exact ⟨A, fun i => hA i ▸ hPO _⟩

variable {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- The preferred trivialisations of the bundle at the centres cover the patches. -/
def Atlas.Fits (A : Atlas n M) (F : Type*) [TopologicalSpace F] (V : M → Type*)
    [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] : Prop :=
  ∀ i, (A.patch i).chart.source ⊆ (trivializationAt F V (A.center i)).baseSet

omit [∀ x, Module ℝ (V x)] [T2Space M] in
/-- A section multiplied by a weight is supported in the patch. -/
theorem supportedIn_smulFun (P : Patch n M) (f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hf : tsupport f ⊆ P.chart.source) (s : contMDiffSections (𝓡 n) 𝕜 F V) :
    P.SupportedIn (contMDiffSections.smulFun f s).1 :=
  ⟨tsupport f, (isClosed_tsupport _).isCompact, hf, fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]⟩

/-- The piece of a section in a patch. -/
def Atlas.piece (A : Atlas n M) (i : Fin A.card) (s : contMDiffSections (𝓡 n) 𝕜 F V) :
    contMDiffSections (𝓡 n) 𝕜 F V :=
  contMDiffSections.smulFun (A.weight i) s

omit [∀ x, Module ℝ (V x)] [CompactSpace M] [T2Space M] in
/-- The pieces sum to the section. -/
theorem Atlas.sum_piece (A : Atlas n M) (s : contMDiffSections (𝓡 n) 𝕜 F V) :
    ∑ i, A.piece i s = s := by
  refine Subtype.ext (funext fun x => ?_)
  simp only [Atlas.piece, Submodule.coe_sum, Finset.sum_apply, contMDiffSections.smulFun_apply,
    ← Finset.sum_smul, ← RCLike.ofReal_sum, A.sum_eq_one, RCLike.ofReal_one, one_smul]

variable [FiniteDimensional 𝕜 F] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- The coefficients of a piece. -/
def Atlas.pieceCoeffs (A : Atlas n M) (i : Fin A.card) (s : contMDiffSections (𝓡 n) 𝕜 F V) :
    (Fin n → ℤ) → CoordSpace 𝕜 F :=
  (A.patch i).coeffs 𝕜 (trivializationAt F V (A.center i)) (A.piece i s).1

/-- The size of order `k` of a smooth section in the atlas. -/
def Atlas.size (A : Atlas n M) (k : ℤ) (s : contMDiffSections (𝓡 n) 𝕜 F V) : ℝ≥0∞ :=
  ∑ i, sobNorm k (A.pieceCoeffs i s)

variable {A : Atlas n M} (hA : A.Fits F V)
include hA

/-- The coefficients of the pieces are additive. -/
theorem Atlas.pieceCoeffs_add (i : Fin A.card) (s t : contMDiffSections (𝓡 n) 𝕜 F V) :
    A.pieceCoeffs i (s + t) = A.pieceCoeffs i s + A.pieceCoeffs i t := by
  simp only [Atlas.pieceCoeffs, Atlas.piece, map_add, Submodule.coe_add]
  exact (A.patch i).coeffs_add (hA i) (contMDiffSections.smulFun (A.weight i) s).2
    (supportedIn_smulFun _ _ (A.tsupport_subset i) s) (contMDiffSections.smulFun (A.weight i) t).2
    (supportedIn_smulFun _ _ (A.tsupport_subset i) t)

/-- The coefficients of the pieces of a difference. -/
theorem Atlas.pieceCoeffs_sub (i : Fin A.card) (s t : contMDiffSections (𝓡 n) 𝕜 F V) :
    A.pieceCoeffs i (s - t) = A.pieceCoeffs i s - A.pieceCoeffs i t := by
  rw [eq_sub_iff_add_eq, ← Atlas.pieceCoeffs_add hA, sub_add_cancel]

/-- The sizes are subadditive. -/
theorem Atlas.size_add_le (k : ℤ) (s t : contMDiffSections (𝓡 n) 𝕜 F V) :
    A.size k (s + t) ≤ A.size k s + A.size k t := by
  rw [Atlas.size, Atlas.size, Atlas.size, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [Atlas.pieceCoeffs_add hA]
    exact sobNorm_add_le _ _ _

/-- The size of a smooth section is finite. -/
theorem Atlas.size_ne_top (k : ℤ) (s : contMDiffSections (𝓡 n) 𝕜 F V) : A.size k s ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun i _ => (A.patch i).sobNorm_coeffs_ne_top (hA i)
    (contMDiffSections.smulFun (A.weight i) s).2 (supportedIn_smulFun _ _ (A.tsupport_subset i) s) k

omit hA [CompactSpace M] [T2Space M] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
/-- The sizes increase with the order. -/
theorem Atlas.size_mono {k l : ℤ} (h : k ≤ l) (s : contMDiffSections (𝓡 n) 𝕜 F V) :
    A.size k s ≤ A.size l s :=
  Finset.sum_le_sum fun _ _ => sobNorm_mono h _

/-- The selection theorem of Rellich. -/
theorem Atlas.exists_subseq_cauchy (k : ℤ) {s : ℕ → contMDiffSections (𝓡 n) 𝕜 F V} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hb : ∀ j, A.size (k + 1) (s j) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size k (s (φ a) - s (φ b)) ≤ ε := by
  classical
  suffices key : ∀ T : Finset (Fin A.card), ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ T,
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N,
        sobNorm k (A.pieceCoeffs i (s (φ a)) - A.pieceCoeffs i (s (φ b))) ≤ ε by
    obtain ⟨φ, hφ, h⟩ := key Finset.univ
    refine ⟨φ, hφ, fun ε hε => ?_⟩
    rcases Nat.eq_zero_or_pos A.card with hcard | hcard
    · exact ⟨0, fun a _ b _ => by
        rw [Atlas.size, Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)]
        exact bot_le⟩
    have hε' : 0 < ε / A.card := ENNReal.div_pos hε.ne' (ENNReal.natCast_ne_top _)
    choose N hN using fun i => h i (Finset.mem_univ i) _ hε'
    refine ⟨Finset.univ.sup N, fun a ha b hb' => ?_⟩
    calc A.size k (s (φ a) - s (φ b))
        ≤ ∑ _i : Fin A.card, ε / A.card := Finset.sum_le_sum fun i _ => by
          rw [Atlas.pieceCoeffs_sub hA]
          exact hN i a (le_trans (Finset.le_sup (Finset.mem_univ i)) ha) b
            (le_trans (Finset.le_sup (Finset.mem_univ i)) hb')
      _ ≤ ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact ENNReal.mul_div_le
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i T _ ih =>
    obtain ⟨φ, hφ, h⟩ := ih
    have hbi : ∀ j, sobNorm (k + 1) (A.pieceCoeffs i (s (φ j))) ≤ C := fun j =>
      le_trans (Finset.single_le_sum (f := fun i => sobNorm (k + 1) (A.pieceCoeffs i (s (φ j))))
        (fun _ _ => bot_le) (Finset.mem_univ i)) (hb (φ j))
    obtain ⟨ψ, hψ, hi⟩ := EllipticTorus.exists_subseq_cauchy k hC hbi
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun j hj ε hε => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hi ε hε
    · obtain ⟨N, hN⟩ := h j hj ε hε
      exact ⟨N, fun a ha b hb' =>
        hN _ (ha.trans (hψ.id_le a)) _ (hb'.trans (hψ.id_le b))⟩

end EllipticPatch
