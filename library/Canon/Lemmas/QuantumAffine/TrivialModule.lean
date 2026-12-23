import Canon.Lemmas.QuantumAffine.QCharacter
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial

/-!
# The q-character of the trivial module

The trivial module is a type 1 module, and its q-character is `1`: the commutators of the currents
force the modes `φ^±_{i,n}`, `n ≠ 0`, to vanish.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- The trivial module exists. -/
theorem exists_isTrivialModule : ∃ V : TypeOneModule C q, IsTrivialModule C q V := by
  let : Module (QuantumAffine C q) ℂ := Module.compHom ℂ (trivialHom C q).toRingHom
  have hval : ∀ (g : Gen I) (z : ℂ), mk C q (FreeAlgebra.ι ℂ g) • z = trivialGen g * z :=
    fun g z => by
      change trivialHom C q (mk C q (FreeAlgebra.ι ℂ g)) * z = _
      rw [trivialHom, lift_mk, FreeAlgebra.lift_ι_apply]
  have : IsScalarTower ℂ (QuantumAffine C q) ℂ := ⟨fun c u z => by
    change trivialHom C q (c • u) * z = c * (trivialHom C q u * z)
    rw [map_smul, smul_eq_mul, mul_assoc]⟩
  refine ⟨⟨ℂ, ⟨fun v => (hval (.inr (.inr (.inr 1))) v).trans (one_mul v),
    eq_top_iff.2 fun v _ => Submodule.mem_iSup_of_mem 0 ?_⟩⟩, finrank_self ℂ, fun v i =>
      ⟨(hval (.inr (.inr (.inl (1, i)))) v).trans (one_mul v),
        fun s r => (hval (.inl (s, i, r)) v).trans (zero_mul v)⟩⟩
  intro i
  exact (hval (.inr (.inr (.inl (1, i)))) v).trans (by simp [trivialGen])


/-- Where every `k_i` acts as the identity and every `x^±_{i,r}` as zero, every mode of the
Cartan series acts as on the monomial `1`, whatever the dimension. -/
theorem cartan_apply_of_act_trivial (hq' : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0)
    (V : TypeOneModule C q) (hV : ∀ (v : V) i, k C q 1 i • v = v ∧ ∀ s r, x C q s i r • v = 0)
    (y : CartanIndex I) (v : V) :
    (loopAction C q V V.typeOne.1 hq').cartan y v =
      monomialEigen C.d q (0 : I × ℂˣ →₀ ℤ) y • v := by
  set A := loopAction C q V V.typeOne.1 hq'
  have hzero : ∀ i (v : V), A.cartan (.inl (i, 0)) v = v := fun i v => by
    change phiMode C q V 1 i 0 v = v
    simpa [phiMode, phi_zero] using! (hV v i).1
  have hzero' : ∀ i (v : V), A.cartan (.inr (i, 0)) v = v := fun i v => by
    have h := LinearMap.congr_fun (A.cartan_zero_mul i) v
    rw [End.mul_apply, End.one_apply, hzero] at h
    exact h
  have hx : ∀ s i r (v : V), x C q s i r • v = 0 := fun s i r v => (hV v i).2 s r
  have hdiff : ∀ i n, cartanDifference A.cartan i n v = 0 := fun i n => by
    have h := LinearMap.congr_fun (isFull_loopAction V.typeOne.1 hq' i n 0) v
    rw [add_zero] at h
    rw [← h]
    simp [loopAction, hx]
  rcases y with ⟨i, n⟩ | ⟨i, n⟩ <;> rcases n with - | n
  · simpa [monomialEigen] using! hzero i v
  · have := hdiff i ((n + 1 : ℕ) : ℤ)
    rw [cartanDifference, if_pos (by omega), if_neg (by omega), sub_zero, Int.toNat_natCast]
      at this
    simpa [monomialEigen] using! this
  · simpa [monomialEigen, monomialSeriesInfty] using! hzero' i v
  · have := hdiff i (-((n + 1 : ℕ) : ℤ))
    rw [cartanDifference, if_neg (by omega), if_pos (by omega), zero_sub, neg_neg,
      Int.toNat_natCast, LinearMap.neg_apply, neg_eq_zero] at this
    simpa [monomialEigen, monomialSeriesInfty] using! this

/-- On a trivial module every mode of the Cartan series acts as on the monomial `1`. -/
theorem cartan_apply_of_isTrivialModule (hq' : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0)
    (V : TypeOneModule C q) (hV : IsTrivialModule C q V) (y : CartanIndex I) (v : V) :
    (loopAction C q V V.typeOne.1 hq').cartan y v =
      monomialEigen C.d q (0 : I × ℂˣ →₀ ℤ) y • v :=
  cartan_apply_of_act_trivial hq' V hV.2 y v

/-- The q-character of the trivial module is `1`. -/
theorem qCharacter_of_isTrivialModule (hq : ¬ IsOfFinOrder q) (V : TypeOneModule C q)
    (hV : IsTrivialModule C q V) : qCharacter C q V = 1 := by
  classical
  set hq' := qPow_sub_inv_ne_zero (C := C) hq
  set A := loopAction C q V V.typeOne.1 hq'
  have hmode : ∀ y (v : V), A.cartan y v = monomialEigen C.d q (0 : I × ℂˣ →₀ ℤ) y • v :=
    cartan_apply_of_isTrivialModule hq' V hV
  have htop : A.lSpace (monomialEigen C.d q (0 : I × ℂˣ →₀ ℤ)) = ⊤ :=
    eq_top_iff.2 fun v _ => (Submodule.mem_iInf _).2 fun y =>
      End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 (hmode y v))
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  rw [coeff_qCharacter V.typeOne hq, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [htop, finrank_top, hV.1, Finsupp.single_eq_same, Nat.cast_one]
  · rw [Finsupp.single_eq_of_ne hm, Nat.cast_eq_zero, Submodule.finrank_eq_zero, eq_bot_iff]
    intro v hv
    refine Submodule.disjoint_def.mp (A.iSupIndep_lSpace _) v hv
      (le_biSup A.lSpace (show monomialEigen C.d q (0 : I × ℂˣ →₀ ℤ) ∈
        {p | p ≠ monomialEigen C.d q m} from fun he =>
          hm (monomialEigen_injective C.d_pos hq he.symm))
        (htop.symm ▸ Submodule.mem_top))

end QuantumGroup.QuantumAffine
