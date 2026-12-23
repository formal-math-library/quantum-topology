import Canon.Lemmas.LanglandsSpectral.LS.ParabolicOfOrbit
import Canon.Lemmas.MainEquivalence.NilpotentCone.AttractorCriterion
import Canon.Lemmas.SatakeTheory.Parabolic.Levi

/-!
# The cocharacter of a nilpotent element

Let `e` be a nilpotent element of the Lie algebra of a connected reductive group and
`⁅⁅e, f⁆, e⁆ = 2 • e`, with `⁅e, f⁆` in the Lie algebra of a maximal torus.  A multiple of `⁅e, f⁆`
agrees on the roots with a cocharacter of the torus, and the equations of the parabolic subgroup of
`e` cut out the attractor of this cocharacter.

## Main results

* `SatakeTheory.Parabolic.isStable_innerAction`: closed subgroups containing the torus are stable.
* `LanglandsSpectral.exists_attractorIdeal_eq_span`: the cocharacter.
-/

noncomputable section

universe u v

open HopfAlgebra PositiveGradedBialgebra Module

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

namespace SatakeTheory.Parabolic

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X}

/-- A closed subgroup that contains the torus is stable under conjugation by it. -/
theorem isStable_innerAction {J : Ideal H} [J.IsHopfIdeal k] (hJ : ∀ a ∈ J, φ a = 0) :
    IsStable (innerAction φ) J := by
  intro R _ _ t g hg
  obtain ⟨g, rfl⟩ := exists_subgroupPoints_eq J hg
  obtain ⟨s, hs⟩ := exists_subgroupPoints_eq J
    (g := torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t) fun a ha =>
      (congrArg (AddMonoidAlgebra.lift k R X t) (hJ a ha)).trans (map_zero _)
  change ∀ a ∈ J, pointHom (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t * subgroupPoints J g *
    (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t)⁻¹) a = 0
  rw [← hs, ← map_mul, ← map_inv, ← map_mul]
  exact fun a ha => subgroupPoints_vanish J _ ha

end SatakeTheory.Parabolic

namespace LanglandsSpectral

open SatakeTheory.Parabolic

section Roots

variable {k : Type u} [Field k] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {ι : Type v} [Finite ι] {Y : Type u} [AddCommGroup Y]
  {R : RootDatum ι X Y} [R.IsReduced]

/-- A vector of the Lie algebra of a torus on which the roots take integral values is, on the
roots, a fraction of a cocharacter. -/
theorem exists_cocharacter_of_integral {x : PointDerivation k (AddMonoidAlgebra k X)} {N : ι → ℤ}
    (hN : ∀ i, characterDifferential (R.root i) x = N i) [CharZero k] :
    ∃ (n : ℤ) (l : X →+ ℤ), 0 < n ∧ ∀ i, l (R.root i) = n * N i := by
  obtain ⟨m, rfl⟩ := exists_torusVector_eq x
  obtain ⟨b, -⟩ := exists_base_nonneg (R := R) 0
  obtain ⟨n, l, hn, hl⟩ := exists_form_of_linearIndependent (v := fun i : b.support => R.root i)
    b.linearIndepOn_root fun i => N i
  refine ⟨n, l, hn, fun i => Int.cast_injective (α := k) ?_⟩
  let f : X →+ k := (Int.castAddHom k).comp l - n • m
  have hf : ∀ y, f y = l y - n * m y := fun y => by simp [f]
  have hker : AddSubmonoid.closure (R.root '' b.support) ≤ AddMonoidHom.mker f :=
    AddSubmonoid.closure_le.2 (by
      rintro _ ⟨j, hj, rfl⟩
      have h := hN j
      rw [characterDifferential_torusVector] at h
      rw [SetLike.mem_coe, AddMonoidHom.mem_mker, hf, hl ⟨j, hj⟩, h]
      push_cast
      ring)
  have h0 : f (R.root i) = 0 := (b.root_mem_or_neg_mem i).elim (fun h => hker h) fun h =>
    neg_eq_zero.1 ((map_neg f _).symm.trans (hker h))
  have h := hN i
  rw [characterDifferential_torusVector] at h
  rw [hf, h, sub_eq_zero] at h0
  rw [h0]
  push_cast
  ring

end Roots

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type v} [Finite ι]
  {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} (F : RootDecomposition φ R)

/-- The natural weights of a vector of the torus are spanned by the torus and the root vectors of
natural weight. -/
theorem weightAtLeast_zero_eq_torusRootSpan {x : PointDerivation k (AddMonoidAlgebra k X)}
    {N : ι → ℤ} (hN : ∀ i, characterDifferential (R.root i) x = N i) :
    weightAtLeast k (PointDerivation.map φ x) 0 = F.torusRootSpan {i | 0 ≤ N i} := by
  classical
  have := Fintype.ofFinite ι
  have hroot : ∀ i, F.rootVec i ∈ (LieAlgebra.ad k (PointDerivation k H)
      (PointDerivation.map φ x)).maxGenEigenspace (N i : k) := fun i =>
    Module.End.eigenspace_le_maxGenEigenspace (hN i ▸ rootVec_mem_eigenspace F x i)
  have hle : F.torusRootSpan {i | 0 ≤ N i} ≤ weightAtLeast k (PointDerivation.map φ x) 0 := by
    refine sup_le ?_ (Submodule.span_le.2 ?_)
    · rw [range_torusLieHom]
      rintro _ ⟨y, rfl⟩
      refine maxGenEigenspace_le_weightAtLeast _ (le_refl (0 : ℤ))
        (Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 ?_))
      rw [LieAlgebra.ad_apply, Int.cast_zero, zero_smul]
      exact F.isRootSpanned.lie_eq_zero ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact maxGenEigenspace_le_weightAtLeast _ hi (hroot i)
  refine le_antisymm (fun ξ hξ => ?_) hle
  obtain ⟨l, c, rfl⟩ := F.exists_eq_add_sum ξ
  have hpos : torusLie φ l + ∑ i with 0 ≤ N i, c i • F.rootVec i ∈
      F.torusRootSpan {i | 0 ≤ N i} :=
    add_mem (F.torusLie_mem _ l) (sum_mem fun i hi => Submodule.smul_mem _ _
      (Submodule.mem_sup_right (F.rootVec_mem_rootSpan (Finset.mem_filter.1 hi).2)))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 ≤ N i), ← add_assoc] at hξ ⊢
  have hneg := (Submodule.add_mem_iff_right _ (hle hpos)).1 hξ
  have hdis := ((Module.End.independent_maxGenEigenspace (LieAlgebra.ad k (PointDerivation k H)
    (PointDerivation.map φ x))).comp (f := fun z : ℤ => (z : k))
      Int.cast_injective).disjoint_biSup_biSup (s := {z | 0 ≤ z}) (t := {z | z < 0})
        (Set.disjoint_left.2 fun z (h : 0 ≤ z) (h' : z < 0) => h.not_gt h')
  rw [Submodule.disjoint_def.1 hdis _ hneg (sum_mem fun i hi => Submodule.smul_mem _ _
    (Submodule.mem_iSup_of_mem (N i) (Submodule.mem_iSup_of_mem
      (not_le.1 (Finset.mem_filter.1 hi).2) (hroot i)))), add_zero]
  exact hpos

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ X] [Module.Finite ℤ X] [R.IsReduced] {M : FDComod k H}
  (hnd : (LieModule.traceForm k (PointDerivation k H) M).Nondegenerate)
  {e f : PointDerivation k H} (he : e ∈ nilpotentCone k H) (hf : ⁅⁅e, f⁆, e⁆ = (2 : k) • e)

include hnd he hf F in
/-- **The parabolic subgroup of a nilpotent element is the attractor of a cocharacter.** -/
theorem exists_attractorIdeal_eq_span {x : PointDerivation k (AddMonoidAlgebra k X)}
    (hx : PointDerivation.map φ x = ⁅e, f⁆) :
    ∃ l : X →+ ℤ, attractorIdeal (innerAction φ) l =
        Ideal.span (orbitFunction k H (LieModule.traceForm k (PointDerivation k H) M e) ''
          ((LieModule.traceForm k (PointDerivation k H) M).orthogonal
            (weightAtLeast k ⁅e, f⁆ 2) : Set (PointDerivation k H))) ∧
      ∀ ξ ∈ idealLie k (attractorIdeal (innerAction φ) l), ξ ∈ weightAtLeast k ⁅e, f⁆ 0 := by
  obtain ⟨I, hHopf, hspan, hIW, hlie⟩ := exists_isHopfIdeal_eq_span hnd he hf
  obtain ⟨p, hp⟩ := isNilpotent_ad_of_mem_nilpotentCone he
  have hval : ∀ i, ∃ z : ℤ, characterDifferential (R.root i) x = z := fun i => by
    obtain ⟨z, hz, -⟩ := exists_int_of_maxGenEigenspace_ne_bot hf hp
      (a := characterDifferential (R.root i) x) fun h0 => F.rootVec_ne_zero i
        ((Submodule.mem_bot k).1 (h0 ▸ Module.End.eigenspace_le_maxGenEigenspace
          (hx ▸ rootVec_mem_eigenspace F x i)))
    exact ⟨z, hz⟩
  choose N hN using hval
  obtain ⟨n, l, hn, hl⟩ := exists_cocharacter_of_integral hN
  have hW : weightAtLeast k ⁅e, f⁆ 0 = F.torusRootSpan {i | 0 ≤ l (R.root i)} := by
    rw [← hx, weightAtLeast_zero_eq_torusRootSpan F hN]
    congr 1
    ext i
    simp only [Set.mem_ofPred_eq, hl, mul_nonneg_iff_of_pos_left hn]
  have hle : I ≤ attractorIdeal (innerAction φ) l := by
    rwa [attractorIdeal_eq_generatedIdeal_torusRootSpan F, ← hW]
  have heq : attractorIdeal (innerAction φ) l = I := le_antisymm
    (attractorIdeal_le_of_idealLie_le l (isStable_innerAction fun a ha =>
      apply_eq_zero_of_mem_fixedIdeal φ l (attractorIdeal_le_fixedIdeal _ l (hle ha))) hle
      fun ξ hξ => by
        have h := hlie ξ hξ
        rw [hW, ← toSubmodule_idealLie_attractor F] at h
        exact h) hle
  exact ⟨l, heq.trans hspan, fun ξ hξ => hlie ξ (heq ▸ hξ)⟩

end LanglandsSpectral
