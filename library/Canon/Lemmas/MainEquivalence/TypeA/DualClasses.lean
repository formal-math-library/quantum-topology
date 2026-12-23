import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.CorootUnique
import Canon.Lemmas.MainEquivalence.TypeA.Components
import Canon.MainEquivalence.TypeA

/-!
# Classes of the dual group that come from Levi subgroups

A class of torsors under a semisimple group is given by a cocharacter modulo coroots, a combination
of the simple coroots with rational coefficients.  It comes from a maximal Levi subgroup if one of
these coefficients is an integer.

## Main results

* `SatakeTheory.MainEquivalence.exists_isTypeA_or_exists_simpleRoot`: a pinned group with a connected
  Dynkin diagram is of type `A`, or the classes of the dual group have an integral coefficient.
-/

open HopfAlgebra

universe u

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]

/-- **A class of the dual group comes from a maximal Levi subgroup, or the group is of type `A`**. A
class is a cocharacter `d`, of which a multiple is a sum of simple coroots. -/
theorem exists_isTypeA_or_exists_simpleRoot (hG : IsReductive k H) (hGd : IsReductive k Hd)
    {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    (hne : P.simpleRoots.Nonempty)
    (hconn : ∀ S ⊆ P.simpleRoots, S.Nonempty →
      (∀ α ∈ S, ∀ β ∈ P.simpleRoots \ S, ∀ c, P.IsCoroot α c → c β = 0) → S = P.simpleRoots)
    {d : Module.Dual ℤ Λ →+ ℤ} {n : ℤ} (hn : n ≠ 0)
    (hd : n • d ∈ AddSubgroup.closure {c | ∃ β ∈ Pd.simpleRoots, Pd.IsCoroot β c}) :
    (∃ (m : ℕ) (α : Fin (m + 1) → Λ), _root_.MainEquivalence.IsTypeA P α) ∨
      ∃ α ∈ Pd.simpleRoots, ∃ c, Pd.IsCoroot α c ∧ ∃ z : ℤ, n • (d - z • c) ∈
        AddSubgroup.closure {c | ∃ β ∈ Pd.simpleRoots, β ≠ α ∧ Pd.IsCoroot β c} := by
  classical
  have : Algebra.Smooth k H := hG.1
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨ι, _, R, b, -, hb, hbd⟩ := hdual
  let c (i : b.support) : Module.Dual ℤ Λ →+ ℤ :=
    (R.flip.toLinearMap.flip (R.flip.coroot i)).toAddMonoidHom
  have hc (i : b.support) : Pd.IsCoroot (R.coroot i) (c i) := hbd.isCoroot i
  have hmem (i : b.support) : R.coroot i ∈ Pd.simpleRoots :=
    hbd.image_support ▸ Set.mem_image_of_mem R.flip.root i.2
  have hset : {c | ∃ β ∈ Pd.simpleRoots, Pd.IsCoroot β c} = Set.range c := by
    ext e
    refine ⟨fun ⟨β, hβ, he⟩ => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := hbd.image_support.ge hβ
      exact ⟨⟨i, hi⟩, (hc ⟨i, hi⟩).unique Pd.toBorelTorus he⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, hmem i, hc i⟩
  obtain ⟨m, hm⟩ : ∃ m : b.support → ℤ, ∑ i, m i • c i = n • d := by
    rwa [hset, ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
      Submodule.mem_span_range_iff_exists_fun] at hd
  by_cases hmn : ∃ i, n ∣ m i
  · obtain ⟨i, z, hz⟩ := hmn
    refine .inr ⟨_, hmem i, c i, hc i, z, ?_⟩
    have : n • (d - z • c i) = ∑ j ∈ Finset.univ.erase i, m j • c j := by
      rw [smul_sub, ← hm, smul_smul, ← hz, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        add_sub_cancel_left]
    rw [this]
    refine sum_mem fun j hj => zsmul_mem (AddSubgroup.subset_closure ?_) _
    exact ⟨_, hmem j, fun h => Finset.ne_of_mem_erase hj (Subtype.ext (R.coroot.injective h)), hc j⟩
  · push Not at hmn
    have hcar (i j : b.support) (c : Λ →+ ℤ) (hc : P.IsCoroot (R.root j) c) :
        c (R.root i) = b.flip.cartanMatrix j i := by
      rw [← (hb.isCoroot j).unique P.toBorelTorus hc]
      exact (R.flip.algebraMap_pairingIn ℤ j i).symm
    have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.2 hn
    obtain ⟨α, hα⟩ := hne
    obtain ⟨i₀, hi₀, rfl⟩ := hb.image_support.ge hα
    have hx (i : b.flip.support) :
        ∃ z : ℤ, ∑ l, (b.flip.cartanMatrix i l : ℚ) * ((m l : ℚ) / n) = z := by
      refine ⟨d (R.coroot i), ?_⟩
      have h : ∑ l, b.flip.cartanMatrix i l * m l = n * d (R.coroot i) := by
        refine Eq.trans ?_ (DFunLike.congr_fun hm (R.coroot i))
        rw [AddMonoidHom.finsetSum_apply]
        refine Finset.sum_congr rfl fun l _ => (mul_comm _ _).trans ?_
        exact congrArg (m l * ·) (R.flip.algebraMap_pairingIn ℤ i l)
      rw [← mul_right_inj' hn', ← Int.cast_mul, ← h]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by field_simp
    obtain ⟨r, s, hs, -, hA, hort, -⟩ := _root_.MainEquivalence.exists_component_eq_A hx
      (fun i z hz => hmn i ⟨z, by exact_mod_cast ((div_eq_iff hn').1 hz).trans (mul_comm _ _)⟩)
      ⟨i₀, hi₀⟩
    refine .inl ⟨r, fun i => R.root (s i), fun i j h => hs (Subtype.ext (R.root.injective h)),
      hconn _ ?_ (Set.range_nonempty _) ?_, fun i j c hc => ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact hb.image_support.le (Set.mem_image_of_mem _ (s i).2)
    · rintro _ ⟨i, rfl⟩ β ⟨hβ, hβ'⟩ c hc
      obtain ⟨j, hj, rfl⟩ := hb.image_support.ge hβ
      refine (hcar ⟨j, hj⟩ (s i) c hc).trans (hort i _ ?_)
      rintro ⟨l, hl⟩
      exact hβ' ⟨l, congrArg (fun j : b.support => R.root j) hl⟩
    · exact (hcar (s i) (s j) c hc).trans ((congrFun (congrFun hA j) i).trans
        ((CartanMatrix.A_isSymm _).apply i j))

end SatakeTheory.MainEquivalence
