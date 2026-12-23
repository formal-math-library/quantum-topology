/-
The highest short root and the Coxeter number in the three descriptions of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.LevelAlcove
import Canon.LinearAlgebra.RootSystem.GoodPrime
import Canon.Lemmas.FurtherNotions.MathlibLinks.GeneratedRootPairing

/-!
# Highest short roots and Coxeter numbers

The highest short root is defined for a root pairing of Mathlib with a base, for a Cartan datum of
the library, and for the second structure of Cartan data that its proofs use.  For an indecomposable
datum of finite type and every root pairing that its simple roots generate the three are one root.
The two Coxeter numbers, one more than the pairing of the Weyl vector with the coroot of that root
and one more than the largest height of a positive root, are equal.

## Main results

* `SharedLemmasB.isHighestShortRoot_baseOf_iff`: the notion for root pairings and the library's root.
* `SharedLemmasB.isHighestShortRoot_toOther_iff`: the notion for root pairings and the other one for
  Cartan data.
* `SharedLemmasB.coxeterNumber_toOther`: the two Coxeter numbers agree.
-/

open QuantumGroup QuantumGroup.CartanDatum FurtherNotions Set

namespace SharedLemmasB

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- **Short roots by Cartan integers.** A root of an indecomposable datum of finite type has least
square length exactly when `|⟨β, γ^∨⟩| ≤ |⟨γ, β^∨⟩|` for every root `γ`. -/
theorem mem_shortRoots_iff (hC : C.IsFiniteType) (hI : C.IsIndecomposable) {β : I → ℤ}
    (hβ : β ∈ C.roots) : β ∈ C.shortRoots ↔ ∀ γ ∈ C.roots,
      |C.corootPairing γ (C.toWeight β)| ≤ |C.corootPairing β (C.toWeight γ)| := by
  classical
  have key : ∀ {δ γ : I → ℤ}, δ ∈ C.roots → γ ∈ C.roots →
      |C.corootPairing γ (C.toWeight δ)| * C.rootNorm γ =
        |C.corootPairing δ (C.toWeight γ)| * C.rootNorm δ := fun {δ γ} hδ hγ => by
    rw [← abs_of_pos (C.rootNorm_pos_of_mem_roots hγ),
      ← abs_of_pos (C.rootNorm_pos_of_mem_roots hδ), ← abs_mul, ← abs_mul,
      C.corootPairing_mul_rootNorm hγ, C.corootPairing_mul_rootNorm hδ, C.form_toWeight_comm]
  constructor
  · rintro ⟨-, hs⟩ γ hγ
    have h1 := key hβ hγ
    have h2 := mul_le_mul_of_nonneg_left (hs γ hγ) (abs_nonneg (C.corootPairing β (C.toWeight γ)))
    exact le_of_mul_le_mul_right (h1.trans_le h2) (C.rootNorm_pos_of_mem_roots hγ)
  · intro h
    -- the roots of the same length with the same property have a greatest one
    set T : Set (I → ℤ) := {δ | δ ∈ C.roots ∧ C.rootNorm δ = C.rootNorm β ∧ ∀ γ ∈ C.roots,
      |C.corootPairing γ (C.toWeight δ)| ≤ |C.corootPairing δ (C.toWeight γ)|}
    have hT : ∀ i, ∀ δ ∈ T, C.rootReflection i δ ∈ T := fun i δ hδ =>
      ⟨C.rootReflection_mem_roots i hδ.1, (C.rootNorm_rootReflection i δ).trans hδ.2.1,
        fun γ hγ => by
          have h1 := hδ.2.2 _ (C.rootReflection_mem_roots i hγ)
          rwa [C.corootPairing_rootReflection i γ δ, ← C.corootPairing_rootReflection i δ γ] at h1⟩
    obtain ⟨θ, hθ⟩ := hC.exists_isGreatest_of_stable hI (S := T) ⟨β, hβ, rfl, h⟩
      (fun _ h => h.1) hT
    have hφ := hC.isGreatest_highestShortRoot hI
    have hpos := hC.pos_of_maximal hI (fun _ h => h.1) hT hθ.maximal
    have hdom := IsFiniteType.toWeight_nonneg_of_maximal
      (fun i _ hδ => C.rootReflection_mem_shortRoots i hδ) hφ.maximal
    have hform : 0 < C.form θ (C.toWeight C.highestShortRoot) := by
      have hd : ∀ j, (0 : ℤ) < C.d j := fun j => by exact_mod_cast C.d_pos j
      obtain ⟨j, hj⟩ : ∃ j, C.toWeight C.highestShortRoot j ≠ 0 := by
        by_contra! hall
        exact ne_zero_of_mem_roots hφ.1.1
          (hC.toWeight_injective ((funext hall).trans C.toWeight_zero.symm))
      exact Finset.sum_pos' (fun k _ => mul_nonneg (hpos k).le (mul_nonneg (hd k).le (hdom k)))
        ⟨j, Finset.mem_univ j, mul_pos (hpos j) (mul_pos (hd j) ((hdom j).lt_of_ne' hj))⟩
    have h1 := key hθ.1.1 hφ.1.1
    have h2 : 0 < |C.corootPairing θ (C.toWeight C.highestShortRoot)| := abs_pos.2 fun h0 => by
      have h3 := C.corootPairing_mul_rootNorm hθ.1.1 (C.toWeight C.highestShortRoot)
      rw [h0, zero_mul] at h3
      omega
    have h3 := mul_le_mul_of_nonneg_right (hθ.1.2.2 _ hφ.1.1)
      (C.rootNorm_pos_of_mem_roots hφ.1.1).le
    have h4 := le_of_mul_le_mul_left (h1.symm.trans_le h3) h2
    exact ⟨hβ, fun γ hγ => hθ.1.2.1.symm.trans_le (h4.trans (hφ.1.2 γ hγ))⟩

variable [DecidableEq I] {R M N : Type*} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair] {α : I → M}
  {γ : I → N} (h : ∀ i j, p (α j) (γ i) = C.cartan i j)

/-- **The highest short root of a root pairing.** For the root pairing of Mathlib that the simple
roots and coroots of an indecomposable datum of finite type generate, the root that is highest and
short in the sense of `RootPairing.Base.IsHighestShortRoot` is `CartanDatum.highestShortRoot`. -/
theorem isHighestShortRoot_baseOf_iff (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    (β : C.roots) :
    (hC.baseOf p h).IsHighestShortRoot β ↔ (β : I → ℤ) = C.highestShortRoot := by
  have hpair : ∀ δ ε : C.roots, (hC.rootPairingOf p h).pairingIn ℤ δ ε =
      C.corootPairing ε (C.toWeight δ) := fun δ ε => Int.cast_injective (α := R) (by
    rw [← eq_intCast (algebraMap ℤ R), RootPairing.algebraMap_pairingIn,
      hC.rootPairingOf_pairing p h])
  have hshort : ∀ δ : C.roots, (∀ ε, |(hC.rootPairingOf p h).pairingIn ℤ δ ε| ≤
      |(hC.rootPairingOf p h).pairingIn ℤ ε δ|) ↔ (δ : I → ℤ) ∈ C.shortRoots := fun δ => by
    rw [mem_shortRoots_iff hC hI δ.2]
    simp only [hpair, Subtype.forall]
  have hle : ∀ δ ε : C.roots, (hC.rootPairingOf p h).root δ - (hC.rootPairingOf p h).root ε ∈
      AddSubmonoid.closure ((hC.rootPairingOf p h).root '' (hC.baseOf p h).support) ↔
        (ε : I → ℤ) ≤ δ := fun δ ε => by
    have hsub : (hC.rootPairingOf p h).root δ - (hC.rootPairingOf p h).root ε =
        ∑ i, ((δ : I → ℤ) - ε) i • α i := by
      rw [hC.rootPairingOf_root p h, hC.rootPairingOf_root p h, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply, sub_smul]
    constructor
    · intro hcl
      obtain ⟨f, hf, hfe⟩ : ∃ f : I → ℤ, 0 ≤ f ∧
          (hC.rootPairingOf p h).root δ - (hC.rootPairingOf p h).root ε = ∑ i, f i • α i := by
        refine AddSubmonoid.closure_induction (motive := fun v _ => ∃ f : I → ℤ, 0 ≤ f ∧
          v = ∑ i, f i • α i) ?_ ⟨0, le_rfl, by simp⟩ ?_ hcl
        · rintro _ ⟨e, he, rfl⟩
          obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 he
          exact ⟨Pi.single i 1, Pi.single_nonneg.2 zero_le_one, rfl⟩
        · rintro _ _ - - ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
          exact ⟨f + g, add_nonneg hf hg, by simp [add_smul, Finset.sum_add_distrib]⟩
      have h1 := Fintype.linearIndependent_iff.1 (hC.linearIndependent_simpleRoots p h)
        (fun i => ((((δ : I → ℤ) - ε) i - f i : ℤ) : R)) (by
          simp_rw [Int.cast_smul_eq_zsmul, sub_smul]
          rw [Finset.sum_sub_distrib, ← hfe, hsub, sub_self])
      intro i
      have h2 := Int.cast_eq_zero.1 (h1 i)
      have h3 := hf i
      rw [Pi.sub_apply] at h2
      exact sub_nonneg.1 (h3.trans_eq (sub_eq_zero.1 h2).symm)
    · intro hle
      rw [hsub]
      refine FurtherNotions.QuantumGroup.CartanDatum.sum_zsmul_mem_closure (fun i => ?_)
        (sub_nonneg.2 hle)
      exact ⟨C.simpleIndex i, Finset.mem_map_of_mem _ (Finset.mem_univ i),
        hC.rootPairingOf_root_simpleIndex p h i⟩
  have hgr := hC.isGreatest_highestShortRoot hI
  constructor
  · rintro ⟨h1, h2⟩
    refine IsGreatest.unique ⟨(hshort β).1 h1, fun δ hδ => ?_⟩ hgr
    exact (hle β ⟨δ, hδ.1⟩).1 (h2 ⟨δ, hδ.1⟩ ((hshort ⟨δ, hδ.1⟩).2 hδ))
  · intro hβ
    refine ⟨(hshort β).2 (hβ ▸ hgr.1), fun δ hδ => (hle β δ).2 ?_⟩
    rw [hβ]
    exact hgr.2 ((hshort δ).1 hδ)

omit [DecidableEq I] in
/-- **The highest short root of the other Cartan data.** For a datum of finite type a coefficient
function is the highest short root in the sense of `Canon.CartanDatum.IsHighestShortRoot` exactly
when it is the greatest short root of the library's datum. -/
theorem isHighestShortRoot_toOther_iff_isGreatest (hC : C.IsFiniteType) (x : I →₀ ℤ) :
    C.toOther.IsHighestShortRoot x ↔ IsGreatest C.shortRoots ⇑x := by
  have hpos : ∀ {y : I →₀ ℤ}, y ∈ C.toOther.positiveRoots ↔ ⇑y ∈ C.roots ∧ 0 ≤ ⇑y :=
    C.mem_positiveRoots_toOther
  have hroot : ∀ y : I →₀ ℤ, (y ∈ C.toOther.positiveRoots ∨ -y ∈ C.toOther.positiveRoots) ↔
      ⇑y ∈ C.roots := fun y => by
    classical
    rw [hpos, hpos, Finsupp.coe_neg]
    refine ⟨?_, fun h => (hC.nonneg_or_nonpos_of_mem_roots h).imp (⟨h, ·⟩)
      fun h0 => ⟨neg_mem_roots h, neg_nonneg.2 h0⟩⟩
    rintro (h | h)
    · exact h.1
    · exact neg_neg (⇑y) ▸ neg_mem_roots h.1
  have hshort : ∀ y : I →₀ ℤ, C.toOther.IsShortRoot y ↔ ⇑y ∈ C.shortRoots := fun y => by
    refine and_congr (hroot y) ⟨fun h γ hγ => ?_, fun h γ hγ => ?_⟩
    · obtain ⟨z, rfl⟩ : ∃ z : I →₀ ℤ, ⇑z = γ := ⟨Finsupp.equivFunOnFinite.symm γ, rfl⟩
      rcases (hroot z).2 hγ with h1 | h1
      · have h2 := h z h1
        rwa [C.form_toOther_self, C.form_toOther_self] at h2
      · have h2 := h _ h1
        rwa [C.form_toOther_self, C.form_toOther_self, Finsupp.coe_neg, rootNorm_neg] at h2
    · rw [C.form_toOther_self, C.form_toOther_self]
      exact h _ (hpos.1 hγ).1
  refine and_congr (hshort x) ⟨fun h γ hγ => ?_, fun h y hy => ?_⟩
  · exact h (Finsupp.equivFunOnFinite.symm γ) ((hshort _).2 hγ)
  · exact h ((hshort y).1 hy)

/-- **The two notions of a highest short root agree**: the one for the base of a root pairing that
an indecomposable datum of finite type generates, and the one for the other Cartan data. -/
theorem isHighestShortRoot_toOther_iff (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    (β : C.roots) : (hC.baseOf p h).IsHighestShortRoot β ↔
      C.toOther.IsHighestShortRoot (Finsupp.equivFunOnFinite.symm (β : I → ℤ)) := by
  rw [isHighestShortRoot_baseOf_iff p h hC hI, isHighestShortRoot_toOther_iff_isGreatest hC]
  have hg := hC.isGreatest_highestShortRoot hI
  exact ⟨fun e => (e ▸ hg : IsGreatest C.shortRoots (β : I → ℤ)), fun h => h.unique hg⟩

omit [DecidableEq I] in
/-- **The Coxeter numbers agree.** For an indecomposable datum of finite type the number
`⟨ρ, φ^∨⟩ + 1`, where `φ` is the highest short root, is one more than the largest height of a
positive root. -/
theorem coxeterNumber_toOther (hC : C.IsFiniteType) (hI : C.IsIndecomposable) :
    C.toOther.coxeterNumber = C.coxeterNumber := by
  classical
  have hs : C.toOther.IsSimple := by
    refine ⟨C.isFiniteType_toOther hC, hI.1, fun s hs hne => ?_⟩
    by_contra! h
    have hu := hI.2 s.toFinite.toFinset (by simpa using hs) fun i hi j hj => by
      simpa using h i (by simpa using hi) j (by simpa using hj)
    exact hne (by simpa using congrArg (fun t : Finset I => (t : Set I)) hu)
  have hφ := hC.isGreatest_highestShortRoot hI
  have h1 := hs.two_mul_weightPairing_weylVector_highestShortRoot
    ((isHighestShortRoot_toOther_iff_isGreatest hC
      (Finsupp.equivFunOnFinite.symm C.highestShortRoot)).2 hφ)
  rw [C.weightPairing_toOther, C.form_toOther_self, C.weylVector_toOther,
    Finsupp.coe_equivFunOnFinite_symm, ← C.corootPairing_mul_rootNorm hφ.1.1] at h1
  have h2 := Int.eq_of_mul_eq_mul_right (C.rootNorm_pos_of_mem_roots hφ.1.1).ne' h1
  have h3 : 1 ≤ C.toOther.coxeterNumber := Nat.le_add_left 1 _
  unfold CartanDatum.coxeterNumber
  omega

end SharedLemmasB
