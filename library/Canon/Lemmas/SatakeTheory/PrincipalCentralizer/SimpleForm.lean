/-
Linear forms on the Lie algebra of a pinned group that live on the simple root spaces.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.TraceForm
import Canon.Lemmas.ClassicalLanglands.Representation.StableLine
import Canon.Lemmas.SatakeTheory.PrincipalCentralizer

/-!
# Linear forms on the simple root spaces

A linear form on the Lie algebra of a pinned reductive group that is not zero on the simple root
spaces, and zero on the other weight spaces, is not invariant under any nilpotent element of the
Borel subalgebra.

## Main result

* `SatakeTheory.eq_zero_of_forall_lie_eq_zero`
-/

noncomputable section

open HopfAlgebra LieModule RootPairing Set

universe u w

namespace SatakeTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X}

section Frame

variable {ι : Type w} {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base}

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H]
  [Module.Finite ℤ X] in
/-- Weight spaces are orthogonal in a trace form, unless their weights are opposite. -/
private theorem traceForm_eq_zero {φ : H →ₐc[k] AddMonoidAlgebra k X} (M : FDComod k H) {χ ψ : X}
    {x y : PointDerivation k H} (hx : ∀ l : X →+ k, ⁅torusLie φ l, x⁆ = l χ • x)
    (hy : ∀ l : X →+ k, ⁅torusLie φ l, y⁆ = l ψ • y) (h : χ + ψ ≠ 0) :
    traceForm k (PointDerivation k H) M x y = 0 := by
  obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) h
  have h1 := traceForm_apply_lie_apply' k (PointDerivation k H) M (torusLie φ l) x y
  rw [hx, hy, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h1
  rw [map_add, map_zero] at hl
  refine (mul_eq_zero.1 (?_ : (l χ + l ψ) * _ = 0)).resolve_left hl
  rw [add_mul, h1, neg_add_cancel]

variable [Fintype ι] [R.IsReduced]

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H]
  [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- A combination of the lowering vectors of the simple roots, with coefficients that are not zero,
is the lowering vector of a principal triple. -/
private theorem exists_isSl2Triple {φ : H →ₐc[k] AddMonoidAlgebra k X} (T : TriangularFrame φ b)
    (hb : b.support.Nonempty) {a : b.support → k} (ha : ∀ i, a i ≠ 0) :
    ∃ e, IsSl2Triple (torusLie φ (twoRhoCheckMap k b)) e (∑ i, a i • T.f i) := by
  classical
  obtain ⟨c, hc⟩ := exists_twoRhoCheckMap_eq_sum (k := k) (b := b)
  have h2 (i : b.support) : twoRhoCheckMap k b (R.root i) = 2 := by
    rw [twoRhoCheckMap_root, b.height_one_of_mem_support i.2]
    norm_num
  refine ⟨∑ i, ((a i)⁻¹ * c i) • T.e i, ⟨fun h0 => ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := hb
    have h3 := h2 ⟨i, hi⟩
    rw [torusLieHom_injective φ T.surjective (a₁ := twoRhoCheckMap k b) (a₂ := 0)
      (by rw [map_zero]; exact h0), AddMonoidHom.zero_apply] at h3
    exact two_ne_zero h3.symm
  · rw [hc, ← torusLieHom_apply, map_sum, sum_lie]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lie_sum, Finset.sum_eq_single i (fun j _ hj => by
      rw [lie_smul, smul_lie, T.lie_e_f, if_neg (Ne.symm hj), smul_zero, smul_zero]) (by simp),
      lie_smul, smul_lie, T.lie_e_f, if_pos rfl, map_smul, torusLieHom_apply, smul_smul,
      ← mul_assoc, mul_inv_cancel₀ (ha i), one_mul]
  · rw [lie_sum, ← Nat.cast_smul_eq_nsmul k, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [lie_smul, T.lie_torus_e, h2, smul_comm]; norm_num
  · rw [lie_sum, ← Nat.cast_smul_eq_nsmul k, Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [lie_smul, T.lie_torus_f, h2, ← neg_smul, smul_comm]; norm_num

omit [R.IsReduced] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] [IsAlgClosed k]
  [Module.Finite ℤ X] in
/-- A linear form that lives on the simple root spaces is the product with a combination of the
lowering vectors. -/
private theorem exists_traceForm_eq {φ : H →ₐc[k] AddMonoidAlgebra k X}
    (F : RootDecomposition φ R) (T : TriangularFrame φ b) {M : FDComod k H}
    (hM : ∀ x, (∀ y, traceForm k (PointDerivation k H) M x y = 0) → x = 0)
    {l : PointDerivation k H →ₗ[k] k} (h₁ : ∀ i ∈ b.support, l (F.rootVec i) ≠ 0)
    (h₀ : ∀ i ∉ b.support, l (F.rootVec i) = 0) (ht : ∀ m, l (torusLie φ m) = 0) :
    ∃ a : b.support → k, (∀ i, a i ≠ 0) ∧
      ∀ y, traceForm k (PointDerivation k H) M (∑ i, a i • T.f i) y = l y := by
  classical
  set B := traceForm k (PointDerivation k H) M
  have hf (i : b.support) (m : X →+ k) : ⁅torusLie φ m, T.f i⁆ = m (-R.root i) • T.f i := by
    rw [T.lie_torus_f, map_neg]
  have h1 (i : b.support) (m : X →+ k) : B (T.f i) (torusLie φ m) = 0 := by
    refine traceForm_eq_zero M (hf i) (ψ := 0) (fun m' => ?_) ?_
    · rw [lie_torusLie_torusLie, map_zero, zero_smul]
    · rw [add_zero, neg_ne_zero]
      exact R.ne_zero i
  have h2 (i : b.support) (j : ι) (hij : j ≠ i) : B (T.f i) (F.rootVec j) = 0 := by
    refine traceForm_eq_zero M (hf i) (fun m => F.lie_torus m j) fun h => hij ?_
    exact R.root.injective (neg_add_eq_zero.1 h).symm
  have h3 (i : b.support) : B (T.f i) (F.rootVec i) ≠ 0 := by
    intro h
    have h4 : T.f i = 0 := by
      refine hM _ fun y => ?_
      obtain ⟨m, c, rfl⟩ := F.exists_eq_add_sum y
      rw [map_add, h1, zero_add, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul]
      by_cases hij : j = i
      · rw [hij, h, smul_zero]
      · rw [h2 i j hij, smul_zero]
    have h5 := T.lie_e_f i i
    rw [h4, lie_zero, if_pos rfl] at h5
    have h6 := F.lie_corootMap_self i
    rw [← h5, zero_lie] at h6
    exact F.rootVec_ne_zero i ((smul_eq_zero.1 h6.symm).resolve_left two_ne_zero)
  refine ⟨fun i => l (F.rootVec i) / B (T.f i) (F.rootVec i), fun i =>
    div_ne_zero (h₁ i i.2) (h3 i), fun y => ?_⟩
  obtain ⟨m, c, rfl⟩ := F.exists_eq_add_sum y
  rw [map_sum, LinearMap.sum_apply, map_add, ht, zero_add, map_sum]
  have h4 (i : b.support) : B ((l (F.rootVec i) / B (T.f i) (F.rootVec i)) • T.f i)
      (torusLie φ m + ∑ j, c j • F.rootVec j) = l (c i • F.rootVec i) := by
    rw [map_smul, LinearMap.smul_apply, map_add, h1, zero_add, map_sum,
      Finset.sum_eq_single (i : ι) (fun j _ hij => by rw [map_smul, h2 i j hij, smul_zero])
        (by simp), map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_left_comm,
      div_mul_cancel₀ _ (h3 i)]
  rw [Finset.sum_congr rfl fun i _ => h4 i,
    Finset.sum_coe_sort b.support fun i => l (c i • F.rootVec i)]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [map_smul, h₀ i hi, smul_zero]

/-- The lowering vector of a principal triple kills no sum of positive root vectors. -/
private theorem eq_zero_of_mem_iSup (hG : IsReductive k H) (hR : P.HasBasedRootDatum R b)
    {e f : PointDerivation k H} (t : IsSl2Triple (torusLie P.torus (twoRhoCheckMap k b)) e f)
    {x : PointDerivation k H} (hx : x ∈ ⨆ α ∈ R.root '' {i | b.IsPos i}, P.weightSpace α)
    (hfx : ⁅f, x⁆ = 0) : x = 0 := by
  let E (c : k) := rhoEigenspace P.torus (twoRhoCheckMap k b) c
  have hE (c : k) : (toEnd k (PointDerivation k H) (PointDerivation k H)
      (-torusLie P.torus (twoRhoCheckMap k b))).eigenspace c = E (-c) := by
    ext y
    rw [Module.End.mem_eigenspace_iff]
    refine Iff.trans ?_ Module.End.mem_eigenspace_iff.symm
    rw [toEnd_apply_apply, toEnd_apply_apply, neg_lie, neg_smul, neg_eq_iff_eq_neg]
  obtain ⟨-, htop⟩ := rhoEigenspace_zero_and_iSup hG hR
  have h1 : x ∈ ⨆ c ∈ range fun m : ℕ => -((2 * m : ℕ) : k), E c := by
    have h1 := Sl2.ker_toEnd_e_le t.symm (top_le_iff.1 (htop.ge.trans (iSup_le fun m => ?_)))
      (LinearMap.mem_ker.2 hfx)
    · simp only [hE] at h1
      rwa [iSup_range]
    · refine le_iSup_of_le (-m) ((hE _).ge.trans' (le_of_eq (congrArg E ?_)))
      push_cast
      ring
  have h2 : x ∈ ⨆ c ∈ range fun m : ℕ => ((2 * (m + 1) : ℕ) : k), E c := by
    refine (iSup₂_le ?_ : _ ≤ ⨆ c ∈ range fun m : ℕ => ((2 * (m + 1) : ℕ) : k), E c) hx
    rintro _ ⟨i, hi, rfl⟩ y hy
    have hi' : 0 < b.height i := hi
    obtain ⟨m, hm⟩ := Int.eq_succ_of_zero_lt hi'
    refine Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ⟨m, rfl⟩ ?_)
    refine Module.End.mem_eigenspace_iff.2 ((P.mem_weightSpace_iff_forall_lie.1 hy _).trans ?_)
    rw [twoRhoCheckMap_root, hm]
    push_cast
    rfl
  have h3 := (Module.End.eigenspaces_iSupIndep (toEnd k (PointDerivation k H) (PointDerivation k H)
    (torusLie P.torus (twoRhoCheckMap k b)))).disjoint_biSup_biSup
      (s := range fun m : ℕ => -((2 * m : ℕ) : k)) (t := range fun m : ℕ => ((2 * (m + 1) : ℕ) : k))
      (Set.disjoint_left.2 ?_)
  · exact (Submodule.mem_bot k).1 (h3.le_bot ⟨h1, h2⟩)
  · rintro _ ⟨m, rfl⟩ ⟨n, hn⟩
    have h4 : ((2 * (n + 1) + 2 * m : ℕ) : k) = 0 := by
      rw [Nat.cast_add]
      exact eq_neg_iff_add_eq_zero.1 hn
    exact absurd (Nat.cast_eq_zero.1 h4) (by omega)

end Frame

/-- **A form on the simple root spaces moves under all sums of positive root vectors.** -/
theorem eq_zero_of_forall_lie_eq_zero (hG : IsReductive k H) {l : PointDerivation k H →ₗ[k] k}
    (h₁ : ∀ α ∈ P.simpleRoots, ∃ x ∈ P.weightSpace α, l x ≠ 0)
    (h₀ : ∀ χ ∉ P.simpleRoots, ∀ x ∈ P.weightSpace χ, l x = 0) {x : PointDerivation k H}
    (hx : x ∈ ⨆ α ∈ P.positiveRoots, P.weightSpace α) (h : ∀ y, l ⁅x, y⁆ = 0) : x = 0 := by
  classical
  have hc (ξ : PointDerivation k H) (hξ : ∀ l, ⁅torusLie P.torus l, ξ⁆ = 0) :
      ξ ∈ LinearMap.range (torusLieHom P.torus) :=
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hG hξ
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hG.exists_rootDecomposition P.torus_surjective hc
  obtain ⟨b, T, hR, hpos, -⟩ := F.exists_triangularFrame_borelLie (P := P.toBorelTorus)
  have := Fintype.ofFinite ι
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  have hB {ξ : PointDerivation k H} (hξ : ∀ η, traceForm k (PointDerivation k H) M ξ η = 0) :
      ξ = 0 := hG.eq_zero_of_forall_traceForm P.torus_surjective hM hc hξ
  rw [hpos] at hx
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa [Set.eq_empty_of_isEmpty] using hx
  have hw (i : ι) : F.rootVec i ∈ P.weightSpace (R.root i) :=
    P.mem_weightSpace_iff_forall_lie.2 fun m => F.lie_torus m i
  have h₂ (i : ι) (hi : i ∈ b.support) : l (F.rootVec i) ≠ 0 := by
    obtain ⟨x, hx, hx0⟩ := h₁ (R.root i) (hR.image_support ▸ mem_image_of_mem R.root hi)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1
      (F.mem_span_rootVec (P.mem_weightSpace_iff_forall_lie.1 hx))
    intro h
    rw [map_smul, h, smul_zero] at hx0
    exact hx0 rfl
  have h₃ (i : ι) (hi : i ∉ b.support) : l (F.rootVec i) = 0 := by
    refine h₀ _ (fun h => hi ?_) _ (hw i)
    rw [← hR.image_support] at h
    exact R.root.injective.mem_set_image.1 h
  have h₄ (m : X →+ k) : l (torusLie P.torus m) = 0 := by
    refine h₀ 0 (fun h => ?_) _ (P.mem_weightSpace_iff_forall_lie.2 fun m' => ?_)
    · rw [← hR.image_support] at h
      obtain ⟨i, -, hi⟩ := h
      exact R.ne_zero i hi
    · rw [lie_torusLie_torusLie, map_zero, zero_smul]
  obtain ⟨a, ha, hal⟩ := exists_traceForm_eq F T (fun ξ => hB) h₂ h₃ h₄
  obtain ⟨e, t⟩ := exists_isSl2Triple T b.support_nonempty ha
  refine eq_zero_of_mem_iSup hG hR t hx (hB fun y => ?_)
  rw [traceForm_apply_lie_apply, hal, h]

end SatakeTheory
