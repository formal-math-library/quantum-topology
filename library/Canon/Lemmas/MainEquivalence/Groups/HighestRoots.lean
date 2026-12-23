import Canon.ClassicalLanglands.Pinning
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.CorootUnique
import Canon.Lemmas.ClassicalLanglands.Representation.StableLine
import Canon.Lemmas.SatakeTheory.Parabolic.LeviPinning

/-!
# Irreducible representations with an action that is not commutative

An irreducible representation of a connected reductive group is a line if its highest weight
vanishes on the coroots.  So the highest weight of an irreducible representation with an action that
is not commutative does not vanish on the roots of the dual group.

## Main results

* `MainEquivalence.finrank_eq_one_of_forall_coroot`
* `MainEquivalence.exists_root_apply_ne_zero`
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra SatakeTheory.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MainEquivalence

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **An irreducible representation is a line** if its highest weight vanishes on the coroots. -/
theorem finrank_eq_one_of_forall_coroot [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {P : BorelTorus k H X} {V : FDComod.{u, u} k H} [Simple V] {μ : X}
    (hμ : P.IsHighestWeight V μ) (h : ∀ α l, P.IsCoroot α l → l μ = 0) :
    Module.finrank k V = 1 := by
  obtain ⟨ι, _, R, _, F, -, -⟩ := exists_leviDecomposition hH P 0
  obtain ⟨b, T, hb, -, hT⟩ := F.exists_triangularFrame_borelLie
  obtain ⟨v, hv, hv₀⟩ := (BorelTorus.isHighestWeight_iff hT).1 hμ
  have hf (i : b.support) : (T.weightRep V).f i v = 0 := by
    obtain ⟨p, hp⟩ := (T.weightRep V).opposite.exists_e_pow_eq_zero i v
    obtain ⟨m, hm, hm'⟩ := (T.weightRep V).exists_nat_of_singular i hv.mem hv₀ (hv.e_eq_zero i) hp
    obtain rfl : m = 0 := Int.natCast_eq_zero.1 (hm.symm.trans (h _ _ (hb.isCoroot i)))
    exact hm'
  refine (finrank_eq_one_iff_of_nonzero v hv₀).2 (top_le_iff.1 ?_)
  rw [← (TriangularFrame.simple_iff_isSimple.1 ‹Simple V›).lowerSpan_eq_top hv hv₀]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, rfl⟩
  induction w with
  | nil => exact Submodule.mem_span_singleton_self v
  | cons i w ih =>
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ih
    have e : (T.weightRep V).lowerVec v (i :: w) = 0 :=
      (congrArg _ hc.symm).trans ((map_smul _ c v).trans (by rw [hf, smul_zero]))
    exact e ▸ zero_mem (Submodule.span k {v})

/-- **The highest weight of an irreducible representation** with an action that is not commutative
does not vanish on the roots of the dual group. -/
theorem exists_root_apply_ne_zero {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)] (hHd : IsReductive k Hd)
    {P : Pinning k H X} {Pd : Pinning k Hd (Module.Dual ℤ X)} (hdual : P.IsDual Pd)
    {V : FDComod.{u, u} k Hd} [Simple V] {μ : Module.Dual ℤ X}
    (hμ : Pd.toBorelTorus.IsHighestWeight V μ)
    (hV : ∃ ξ ξ' : PointDerivation k Hd, V.lieAction ⁅ξ, ξ'⁆ ≠ 0) :
    ∃ χ, FDComod.weightSpace P.torus (adjointComodule k H) χ ≠ ⊥ ∧ μ χ ≠ 0 := by
  obtain ⟨ξ, ξ', hξ⟩ := hV
  by_contra! h
  obtain ⟨ι, _, R, b, hR, hP, hPd⟩ := hdual
  have h₁ := finrank_eq_one_of_forall_coroot hHd hμ fun α l hl => by
    obtain ⟨i, rfl⟩ := hPd.range_root.ge hl.1
    rw [hl.unique _ (hPd.isCoroot i)]
    have hi := hP.range_root.le ⟨i, rfl⟩
    exact (hR (R.root i) μ).trans (h _ fun e => hi.2 ((Submodule.ext fun ξ =>
      P.mem_weightSpace_iff_forall_lie.trans mem_weightSpace_adjointComodule_iff.symm).trans e))
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 h₁
  have hc (f : Module.End k V) : ∃ a : k, f = a • 1 := by
    obtain ⟨a, ha⟩ := hv (f v)
    refine ⟨a, LinearMap.ext fun w => ?_⟩
    obtain ⟨c, rfl⟩ := hv w
    exact (map_smul f c v).trans ((congrArg (c • ·) ha.symm).trans (smul_comm c a v))
  obtain ⟨a, ha⟩ := hc (V.lieAction ξ)
  exact hξ ((LieHom.map_lie _ _ _).trans (by rw [ha, Ring.lie_def]; simp))

end MainEquivalence
