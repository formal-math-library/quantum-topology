/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.AmpleSheaf.Tensor
import Canon.Lemmas.StatementNotions.AmpleLineBundle.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Ample line bundles on proper schemes

On a proper scheme over a field the functions are integral over the constants, so that the sets
where they have no zero are closed.  Hence the structure sheaf is ample only if the scheme is
finite.

## Main results

* `StatementNotions.finite_of_isAmple_structureModule`: the structure sheaf is ample only if the
  scheme is finite.
* `StatementNotions.finite_of_isAmple_of_iso`: a line bundle is not ample together with its inverse.
-/

universe u

open CategoryTheory AlgebraicGeometry Scheme.Modules

namespace StatementNotions

variable {k : Type u} [Field k] {S : Scheme.{u}} (p : S ⟶ Spec (.of k))

/-- The set where a function on a proper scheme has no zero is closed. -/
theorem isClosed_basicOpen_of_universallyClosed [UniversallyClosed p] (f : Γ(S, ⊤)) :
    IsClosed (S.basicOpen f : Set S) := by
  let _ := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField
    (Field.toIsField k) |>.toField
  let _ := p.appTop.hom.toAlgebra
  have hf : IsIntegral Γ(Spec (.of k), ⊤) f := isIntegral_appTop_of_universallyClosed p f
  have := Algebra.finite_adjoin_simple_of_isIntegral hf
  have : IsArtinianRing (Algebra.adjoin Γ(Spec (.of k), ⊤) {f}) :=
    IsArtinianRing.of_finite Γ(Spec (.of k), ⊤) _
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd
    (⟨f, Algebra.self_mem_adjoin_singleton _ f⟩ : Algebra.adjoin Γ(Spec (.of k), ⊤) {f})
    (1 : Algebra.adjoin Γ(Spec (.of k), ⊤) {f})
  obtain ⟨y, hy⟩ : ∃ y, f ^ (n + 1) * y = f ^ n := ⟨y, by simpa using congrArg Subtype.val hy⟩
  have h₀ : S.basicOpen f ⊓ S.basicOpen (1 - f * y) = ⊥ := by
    rw [← Scheme.basicOpen_mul, ← S.basicOpen_pow (f * (1 - f * y)) n.succ_pos,
      show (f * (1 - f * y)) ^ n.succ = 0 by
        rw [mul_pow, pow_succ f, pow_succ (1 - f * y)]
        linear_combination (-(f * (1 - f * y) ^ n)) * hy, Scheme.basicOpen_zero]
  rw [show (S.basicOpen f : Set S) = (S.basicOpen (1 - f * y) : Set S)ᶜ from Set.ext fun x => ?_]
  · exact (S.basicOpen (1 - f * y)).2.isClosed_compl
  refine ⟨fun hx hx' => h₀.le ⟨hx, hx'⟩, fun hx => ?_⟩
  rw [SetLike.mem_coe, Scheme.mem_basicOpen_top]
  refine isUnit_of_mul_isUnit_left (y := S.presheaf.germ ⊤ x trivial y) ?_
  refine (IsLocalRing.isUnit_or_isUnit_one_sub_self _).resolve_right fun h => hx ?_
  rw [SetLike.mem_coe, Scheme.mem_basicOpen_top]
  simpa using h

/-- **On a proper scheme over a field the structure sheaf is ample only if the scheme is finite**. -/
theorem finite_of_isAmple_structureModule [IsProper p] (h : IsAmple (structureModule S)) :
    Finite S := by
  have key (x : S) : ∃ V : S.Opens, x ∈ V ∧ (V : Set S).Finite := by
    obtain ⟨n, s, -, hx, hs⟩ := h.2.2 x
    obtain ⟨h₁, e⟩ := exists_mk_tensorPower_eq h.1 n
    obtain ⟨φ⟩ : Nonempty (tensorPower (structureModule S) n ≅ structureModule S) :=
      Scheme.LineClass.mk_eq_one_iff.1 (e.trans (one_pow n))
    let f : Γ(S, ⊤) := φ.hom.app ⊤ s
    have hf : nonvanishingLocus _ s = S.basicOpen f := by
      rw [← nonvanishingLocus_map_iso φ]
      ext y
      exact mem_nonvanishingLocus_iff (isGenerator_one ⊤) (by
        rw [res_self]
        exact (mul_one f).symm) trivial
    set V := nonvanishingLocus _ s
    have : IsAffine V.toScheme := hs
    have : IsClosedImmersion V.ι := .of_isPreimmersion _ (by
      rw [Scheme.Opens.range_ι, hf]
      exact isClosed_basicOpen_of_universallyClosed p _)
    have : IsFinite (V.ι ≫ p) :=
      IsFinite.iff_isProper_and_isAffineHom.2 ⟨inferInstance, inferInstance⟩
    have hV : (Set.univ : Set V).Finite :=
      ((V.ι ≫ p).finite_preimage_singleton (IsLocalRing.closedPoint k)).subset fun y _ =>
        Subsingleton.elim (α := PrimeSpectrum k) _ _
    exact ⟨V, hx, by simpa using hV.image V.ι⟩
  have := h.2.1
  refine Set.finite_univ_iff.1 (isCompact_univ.induction_on Set.finite_empty (fun s t h ht =>
    ht.subset h) (fun s t => Set.Finite.union) fun x _ => ?_)
  obtain ⟨V, hx, hV⟩ := key x
  exact ⟨V, mem_nhdsWithin_of_mem_nhds (V.2.mem_nhds hx), hV⟩

/-- If an ample line bundle on a proper scheme over a field is inverse to a power of an ample one,
then the scheme is finite. -/
theorem finite_of_isAmple_of_iso [IsProper p] {M N : S.Modules} (hM : IsAmple M) (hN : IsAmple N)
    {m : ℕ} (e : tensorObj M (tensorPower N m) ≅ structureModule S) : Finite S := by
  refine finite_of_isAmple_structureModule p (isAmple_of_iso ?_ e)
  obtain rfl | hm := m.eq_zero_or_pos
  · exact isAmple_of_iso hM (tensorSwap _ _ ≪≫ tensorUnitIso M).symm
  · exact ComplementaryLemmas.AmpleSheaf.isAmple_tensorObj hM ((isAmple_tensorPower_iff hN.1 hm).2 hN)

end StatementNotions
