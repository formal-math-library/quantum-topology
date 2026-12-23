import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.PrincipalPinning

/-!
# The bracket with a regular nilpotent element

In the Lie algebra of the unipotent radical of a Borel subgroup of a reductive group let `e` be a
sum of root vectors of all simple roots. The brackets with `e` are all tangent vectors that vanish
at the simple roots.

## Main result

* `HopfAlgebra.BorelTorus.exists_lie_eq`
-/

noncomputable section

universe u v

open PositiveGradedBialgebra SatakeTheory

namespace HopfAlgebra.BorelTorus

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : BorelTorus k H Λ) [P.radical.IsHopfIdeal k]

section Coordinates

variable {ι : Type v} [Fintype ι] {Y : Type u} [AddCommGroup Y] {R : RootDatum ι Λ Y}
  (F : RootDecomposition P.torus R) {b : R.Base} (hb : P.borel = F.borelIdeal b)

include hb

open Classical in
/-- A tangent vector of the radical is a combination of root vectors of positive roots. The
coefficient of a root is zero exactly if the vector kills the functions of this degree. -/
theorem exists_radicalTangent_eq_sum (η : PointDerivation k (H ⧸ P.radical)) :
    ∃ c : ι → k, P.radicalTangent η = ∑ i with b.IsPos i, c i • F.rootVec i ∧
      ∀ i, b.IsPos i → (c i = 0 ↔
        ∀ h ∈ (CharacterAction.conjugation P.isNormalised_radical).grading (R.root i),
          PointDerivation.toForm k _ η h = 0) := by
  have hε (i) (hi : b.IsPos i) : ∃ ε, P.radicalTangent ε = F.rootVec i :=
    (P.range_radicalTangent F hb).ge (F.rootVec_mem_rootSpan hi)
  choose! ε hε using hε
  have hη := (P.range_radicalTangent F hb).le ⟨η, rfl⟩
  rw [RootDecomposition.rootSpan, ← Finset.coe_filter_univ,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hη
  obtain ⟨c, hc⟩ := hη
  have hs : η = ∑ i with b.IsPos i, c i • ε i := P.radicalTangent_injective (by
    rw [← hc, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, hε i (Finset.mem_filter.1 hi).2])
  have hd (i) (hi : b.IsPos i) :
      ε i ∈ degreeDerivations (CharacterAction.conjugation P.isNormalised_radical).grading
        (R.root i) := by
    rw [mem_degreeDerivations_radical_iff, hε i hi]
    exact P.mem_weightSpace_iff_forall_lie.2 fun l => F.lie_torus l i
  have hη {i} (hi : b.IsPos i) {h : H ⧸ P.radical}
      (hh : h ∈ (CharacterAction.conjugation P.isNormalised_radical).grading (R.root i)) :
      PointDerivation.toForm k _ η h = c i * PointDerivation.toForm k _ (ε i) h := by
    rw [hs, map_sum, LinearMap.sum_apply, Finset.sum_eq_single i (fun j hj hji => ?_)
      (by simp [hi])]
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    · rw [map_smul, LinearMap.smul_apply, hd j (Finset.mem_filter.1 hj).2 _
        (fun e => hji (R.root.injective e).symm) h hh, smul_zero]
  refine ⟨c, hc.symm, fun i hi => ⟨fun h0 h hh => by rw [hη hi hh, h0, zero_mul], fun h => ?_⟩⟩
  by_contra hci
  refine F.rootVec_ne_zero i ((hε i hi).symm.trans ?_)
  have : ε i = 0 := PointDerivation.ext fun a => by
    rw [map_zero, LinearMap.zero_apply]
    induction a using DirectSum.Decomposition.inductionOn
      (CharacterAction.conjugation P.isNormalised_radical).grading with
    | zero => rw [map_zero]
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
    | @homogeneous y a =>
      by_cases hy : y = R.root i
      · subst hy
        exact (mul_eq_zero.1 ((hη hi a.2).symm.trans (h a a.2))).resolve_left hci
      · exact hd i hi y hy a a.2
  rw [this, map_zero]

end Coordinates

variable [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)

include hG

/-- **The bracket with a sum of root vectors of all simple roots** is onto the tangent vectors of
the radical that vanish at the simple roots. -/
theorem exists_lie_eq {e ξ : PointDerivation k (H ⧸ P.radical)}
    (he : ∀ x ∉ P.simpleRoots,
      ∀ h ∈ (CharacterAction.conjugation P.isNormalised_radical).grading x,
        PointDerivation.toForm k _ e h = 0)
    (he' : ∀ x ∈ P.simpleRoots,
      ∃ h ∈ (CharacterAction.conjugation P.isNormalised_radical).grading x,
        PointDerivation.toForm k _ e h ≠ 0)
    (hξ : ∀ x ∈ P.simpleRoots,
      ∀ h ∈ (CharacterAction.conjugation P.isNormalised_radical).grading x,
        PointDerivation.toForm k _ ξ h = 0) :
    ∃ ζ : PointDerivation k (H ⧸ P.radical), ⁅ζ, e⁆ = ξ := by
  classical
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hG.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hG hξ
  have := Fintype.ofFinite ι
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  have hs : P.simpleRoots = R.root '' b.support := F.simpleRoots_eq hb
  have hs' (i) : R.root i ∈ P.simpleRoots ↔ i ∈ b.support := by
    rw [hs, R.root.injective.mem_set_image, Finset.mem_coe]
  obtain ⟨c, hc, hc'⟩ := P.exists_radicalTangent_eq_sum F hb e
  obtain ⟨d, hd, hd'⟩ := P.exists_radicalTangent_eq_sum F hb ξ
  have hc₁ (i) (hi : i ∈ b.support) : c i ≠ 0 := fun h0 => by
    obtain ⟨h, hh, hne⟩ := he' _ ((hs' i).2 hi)
    exact hne ((hc' i (b.isPos_of_mem_support hi)).1 h0 h hh)
  have hc₂ (i) (hi : b.IsPos i) (his : i ∉ b.support) : c i = 0 :=
    (hc' i hi).2 (he _ fun h => his ((hs' i).1 h))
  have hd₁ (i) (hi : i ∈ b.support) : d i = 0 :=
    (hd' i (b.isPos_of_mem_support hi)).2 (hξ _ ((hs' i).2 hi))
  obtain ⟨Q, hQ, hR, hv⟩ := F.exists_pinning P.isMaximalTorus b (fun i => c i • F.rootVec i)
    (fun i l => by rw [lie_smul, F.lie_torus, smul_comm])
    fun i => smul_ne_zero (hc₁ i i.2) (F.rootVec_ne_zero i)
  have hE : P.radicalTangent e = Q.principalNilpotent := by
    rw [principalNilpotent_eq_sum Q hR, hc, Finset.sum_congr rfl fun i _ => hv i,
      Finset.sum_coe_sort b.support fun i => c i • F.rootVec i]
    refine (Finset.sum_subset (fun i hi => ?_) fun i hi his => ?_).symm
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ i, b.isPos_of_mem_support hi⟩
    · rw [hc₂ i (Finset.mem_filter.1 hi).2 his, zero_smul]
  have key (i) (hi : b.IsPos i) (his : i ∉ b.support) :
      ∃ ζ, ⁅P.radicalTangent e, P.radicalTangent ζ⁆ = F.rootVec i := by
    have : Nonempty ι := ⟨i⟩
    obtain ⟨f, t⟩ := exists_principal_triple hG hR
    rw [hQ, ← hE] at t
    obtain ⟨m, hm, hi'⟩ : ∃ m : ℕ, m ≠ 0 ∧ b.height i = m + 1 := by
      have hp := F.positiveRoots_eq hb
      have hn : ¬∀ β ∈ P.positiveRoots, ∀ γ ∈ P.positiveRoots, β + γ ≠ R.root i := fun h =>
        his ((hs' i).1 ⟨hp.ge ⟨i, hi, rfl⟩, h⟩)
      push Not at hn
      obtain ⟨β, hβ, γ, hγ, h⟩ := hn
      obtain ⟨j, hj, rfl⟩ := hp.le hβ
      obtain ⟨l, hl, rfl⟩ := hp.le hγ
      have h' := b.height_add h.symm
      have hj' : 0 < b.height j := hj
      have hl' : 0 < b.height l := hl
      exact ⟨(b.height i - 1).toNat, by omega, by omega⟩
    obtain ⟨v, hv, hev⟩ := Sl2.exists_lie_e_eq (K := k) t (a := 2 * m) (w := F.rootVec i)
      (Module.End.mem_eigenspace_iff.2 (by
        rw [LieModule.toEnd_apply_apply, F.lie_torus, twoRhoCheckMap_root, hi']
        push_cast
        ring_nf))
    have hv' : v ∈ F.rootSpan {i | b.IsPos i} := by
      refine Submodule.span_mono (Set.image_mono fun j hj => ?_) (F.mem_rootSpan_of_lie_torusLie
        (by exact_mod_cast (by omega : 2 * m ≠ 0)) (Module.End.mem_eigenspace_iff.1 hv))
      have h : ((2 * b.height j : ℤ) : k) = ((2 * m : ℕ) : k) :=
        (twoRhoCheckMap_root j).symm.trans hj
      have h' : 2 * b.height j = ((2 * m : ℕ) : ℤ) := by exact_mod_cast h
      exact b.isPos_iff.2 (by omega)
    obtain ⟨ζ, rfl⟩ := (P.range_radicalTangent F hb).ge hv'
    exact ⟨ζ, hev⟩
  choose! ζ hζ using key
  refine ⟨-∑ i with b.IsPos i, d i • ζ i, P.radicalTangent_injective ?_⟩
  have h₁ : P.radicalTangent ⁅-∑ i with b.IsPos i, d i • ζ i, e⁆ =
      ⁅P.radicalTangent (-∑ i with b.IsPos i, d i • ζ i), P.radicalTangent e⁆ :=
    LieHom.map_lie _ _ _
  rw [h₁, hd, map_neg, neg_lie, lie_skew, map_sum, lie_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, lie_smul]
  by_cases his : i ∈ b.support
  · rw [hd₁ i his, zero_smul, zero_smul]
  · rw [hζ i (Finset.mem_filter.1 hi).2 his]

end HopfAlgebra.BorelTorus
