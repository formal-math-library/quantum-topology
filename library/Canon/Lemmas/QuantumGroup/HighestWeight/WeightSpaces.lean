/-
Weight spaces of submodules and quotients of modules over the quantum group `U_q(𝔤)`.
-/
import Canon.QuantumGroup.WeightModule
import Canon.Lemmas.QuantumGroup.WeightModule
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Weight spaces of submodules and quotients

Let `V` be a module over `QuantumGroup.Uq k q R` and suppose that `q` is not a root of unity.

* `iSupIndep_weightSpace`: the weight spaces of `V` are independent.
* `mem_of_sum_mem`: the weight components of a vector of a submodule lie in the submodule.
* `map_mem_weightSpace`, `mem_weightSpace_submodule`, `finrank_weightSpace_congr`: weight spaces
  under homomorphisms, in submodules, and under isomorphisms.
* `iSup_weightSpace_submodule`, `iSup_weightSpace_quotient`: submodules and quotients of a module
  spanned by its weight spaces are spanned by their weight spaces.
* `exists_mem_weightSpace_mk_eq`, `finrank_weightSpace_eq_add`: weight vectors of a quotient
  lift, and the dimensions of weight spaces are additive in short exact sequences.
* `weightSpace_eq_bot_of_notMem`, `finiteDimensional_of_iSup_weightSpace`, `character_eq_sum`:
  a module spanned by finitely many finite-dimensional weight spaces is finite-dimensional, and
  its formal character is a finite sum.
-/

namespace QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]
variable {V' : Type*} [AddCommGroup V'] [Module k V'] [Module (Uq k q R) V']
  [IsScalarTower k (Uq k q R) V']

/-- If `q` is not a root of unity, a weight is determined by the scalars `q ^ (wt μ)` by which
the generators `K μ` act on its weight space. -/
theorem injective_zpow_weight (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    Function.Injective fun (wt : Λ →+ ℤ) (μ : Λ) => ((q ^ wt μ : kˣ) : k) := by
  intro wt wt' h
  refine AddMonoidHom.ext fun μ => ?_
  by_contra hμ
  have hval : ((q ^ wt μ : kˣ) : k) = ((q ^ wt' μ : kˣ) : k) := congrFun h μ
  have h1 : q ^ (wt μ - wt' μ) = 1 := by
    rw [zpow_sub, Units.ext hval, mul_inv_cancel]
  have hne : wt μ - wt' μ ≠ 0 := sub_ne_zero.mpr hμ
  have h2 : q ^ (wt μ - wt' μ).natAbs = 1 := by
    rcases Int.natAbs_eq (wt μ - wt' μ) with e | e
    · rw [← zpow_natCast, ← e, h1]
    · have : q ^ (-(wt μ - wt' μ)) = 1 := by rw [zpow_neg, h1, inv_one]
      rw [← zpow_natCast]
      rw [e, neg_neg] at this
      exact this
  exact hq _ (Int.natAbs_ne_zero.mpr hne) h2

/-- If `q` is not a root of unity, the weight spaces of a module are independent: the sum of the
weight spaces is direct. -/
theorem iSupIndep_weightSpace (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    iSupIndep (weightSpace q R V) := by
  let f : Λ → Module.End k V := fun μ => Algebra.lsmul k k V (Uq.K k q R μ)
  have hcomm : ∀ μ ν : Λ, Commute (f μ) (f ν) := by
    intro μ ν
    show f μ * f ν = f ν * f μ
    simp only [f, ← map_mul, Uq.K_mul_K, add_comm]
  have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
    fun μ ν φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm ν μ) φ
  refine (hind.comp (injective_zpow_weight (q := q) (Λ := Λ) hq)).mono fun wt v hv => ?_
  simp only [Function.comp_apply, Submodule.mem_iInf]
  intro μ
  refine Module.End.eigenspace_le_maxGenEigenspace ?_
  rw [Module.End.mem_eigenspace_iff]
  exact hv μ

/-- A homomorphism of modules maps each weight space into the weight space of the same
weight. -/
theorem map_mem_weightSpace (φ : V →ₗ[Uq k q R] V') {wt : Λ →+ ℤ} {v : V}
    (hv : v ∈ weightSpace q R V wt) : φ v ∈ weightSpace q R V' wt := by
  intro μ
  rw [← map_smul, hv μ, LinearMap.map_smul_of_tower]

/-- A vector of a submodule has weight `wt` in the submodule exactly when it has weight `wt` in
the ambient module. -/
theorem mem_weightSpace_submodule (N : Submodule (Uq k q R) V) {wt : Λ →+ ℤ} (v : N) :
    v ∈ weightSpace q R N wt ↔ (v : V) ∈ weightSpace q R V wt := by
  refine forall_congr' fun μ => ?_
  rw [Subtype.ext_iff, Submodule.coe_smul, Submodule.coe_smul_of_tower]

/-- An isomorphism of modules preserves the dimensions of the weight spaces. -/
theorem finrank_weightSpace_congr (e : V ≃ₗ[Uq k q R] V') (wt : Λ →+ ℤ) :
    Module.finrank k (weightSpace q R V wt) = Module.finrank k (weightSpace q R V' wt) := by
  refine LinearEquiv.finrank_eq
    (LinearEquiv.ofSubmodules (e.restrictScalars k) _ _ (Submodule.ext fun w => ?_))
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact map_mem_weightSpace e.toLinearMap hv
  · intro hw
    exact ⟨e.symm w, map_mem_weightSpace e.symm.toLinearMap hw, e.apply_symm_apply w⟩

/-- If `q` is not a root of unity and a finite sum of vectors of different weights lies in a
submodule, then each of the summands lies in the submodule. -/
theorem mem_of_sum_mem (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (N : Submodule (Uq k q R) V)
    (s : Finset (Λ →+ ℤ)) (v : (Λ →+ ℤ) → V) (hv : ∀ wt ∈ s, v wt ∈ weightSpace q R V wt)
    (h : ∑ wt ∈ s, v wt ∈ N) : ∀ wt ∈ s, v wt ∈ N := by
  intro wt hwt
  have hind := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    (iSupIndep_weightSpace (q := q) (R := R) (V := V ⧸ N) hq) s (fun wt => N.mkQ (v wt))
    (fun wt hwt => map_mem_weightSpace N.mkQ (hv wt hwt))
    (by rw [← map_sum]; exact (Submodule.Quotient.mk_eq_zero N).mpr h) wt hwt
  exact (Submodule.Quotient.mk_eq_zero N).mp hind

/-- When the weight spaces at the weights of a set `S` span a module, every vector is a finite
sum of weight vectors: there is a finitely supported family `f` of vectors, the vector `f wt`
being of weight `wt`, and zero unless `wt ∈ S`, whose sum is the given vector. -/
theorem exists_finsupp_sum_eq {S : Set (Λ →+ ℤ)}
    (hV : ⨆ wt ∈ S, weightSpace q R V wt = ⊤) (x : V) :
    ∃ f : (Λ →+ ℤ) →₀ V, (∀ wt, f wt ∈ weightSpace q R V wt) ∧ (∀ wt, wt ∉ S → f wt = 0) ∧
      ∑ wt ∈ f.support, f wt = x := by
  have hx : x ∈ ⨆ wt, ⨆ (_ : wt ∈ S), weightSpace q R V wt := by rw [hV]; trivial
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hx
  refine ⟨f, fun wt => ?_, fun wt hwt => ?_, rfl⟩
  · exact (iSup_le fun _ => le_rfl : ⨆ (_ : wt ∈ S), weightSpace q R V wt ≤ _) (hf wt)
  · have h0 := hf wt
    rw [iSup_neg hwt] at h0
    exact (Submodule.mem_bot k).mp h0

/-- If `q` is not a root of unity, a submodule of a module spanned by its weight spaces at the
weights of `S` is again spanned by its weight spaces at the weights of `S`. -/
theorem iSup_weightSpace_submodule (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {S : Set (Λ →+ ℤ)}
    (hV : ⨆ wt ∈ S, weightSpace q R V wt = ⊤) (N : Submodule (Uq k q R) V) :
    ⨆ wt ∈ S, weightSpace q R N wt = ⊤ := by
  rw [eq_top_iff]
  rintro n -
  obtain ⟨f, hf, hfS, hsum⟩ := exists_finsupp_sum_eq hV (n : V)
  have hmem : ∀ wt ∈ f.support, f wt ∈ N :=
    mem_of_sum_mem hq N f.support f (fun wt _ => hf wt) (by rw [hsum]; exact n.2)
  have hn : n = ∑ wt ∈ f.support.attach, (⟨f wt, hmem wt wt.2⟩ : N) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, ← hsum, ← Finset.sum_attach]
  rw [hn]
  refine Submodule.sum_mem _ fun wt _ => ?_
  have hS : (wt : Λ →+ ℤ) ∈ S := by
    by_contra hwt
    exact (Finsupp.mem_support_iff.mp wt.2) (hfS _ hwt)
  exact Submodule.mem_iSup_of_mem (wt : Λ →+ ℤ) (Submodule.mem_iSup_of_mem hS
    ((mem_weightSpace_submodule N _).mpr (hf wt)))

/-- A quotient of a module spanned by its weight spaces at the weights of `S` is again spanned
by its weight spaces at the weights of `S`. -/
theorem iSup_weightSpace_quotient {S : Set (Λ →+ ℤ)}
    (hV : ⨆ wt ∈ S, weightSpace q R V wt = ⊤) (N : Submodule (Uq k q R) V) :
    ⨆ wt ∈ S, weightSpace q R (V ⧸ N) wt = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨v, rfl⟩ := N.mkQ_surjective x
  obtain ⟨f, hf, hfS, rfl⟩ := exists_finsupp_sum_eq hV v
  rw [map_sum]
  refine Submodule.sum_mem _ fun wt hwt => ?_
  have hS : wt ∈ S := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hwt) (hfS _ h)
  exact Submodule.mem_iSup_of_mem wt (Submodule.mem_iSup_of_mem hS
    (map_mem_weightSpace N.mkQ (hf wt)))

/-- If `q` is not a root of unity and the module is spanned by its weight spaces, then every
weight vector of a quotient is the class of a weight vector of the same weight. -/
theorem exists_mem_weightSpace_mk_eq (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {S : Set (Λ →+ ℤ)}
    (hV : ⨆ wt ∈ S, weightSpace q R V wt = ⊤) (N : Submodule (Uq k q R) V) {wt : Λ →+ ℤ}
    {x : V ⧸ N} (hx : x ∈ weightSpace q R (V ⧸ N) wt) :
    ∃ v ∈ weightSpace q R V wt, Submodule.Quotient.mk v = x := by
  classical
  obtain ⟨u, rfl⟩ := N.mkQ_surjective x
  obtain ⟨f, hf, -, rfl⟩ := exists_finsupp_sum_eq hV u
  refine ⟨f wt, hf wt, ?_⟩
  -- the family of the classes of the components, with the given vector subtracted at `wt`
  let w : (Λ →+ ℤ) → V ⧸ N := fun wt' =>
    N.mkQ (f wt') - if wt' = wt then N.mkQ (∑ wt ∈ f.support, f wt) else 0
  have hw : ∀ wt' ∈ insert wt f.support, w wt' ∈ weightSpace q R (V ⧸ N) wt' := by
    intro wt' _
    refine Submodule.sub_mem _ (map_mem_weightSpace N.mkQ (hf wt')) ?_
    by_cases h : wt' = wt
    · rw [if_pos h, h]
      exact hx
    · rw [if_neg h]
      exact Submodule.zero_mem _
  have hsum : ∑ wt' ∈ insert wt f.support, w wt' = 0 := by
    have h1 : ∑ wt' ∈ insert wt f.support, N.mkQ (f wt') = N.mkQ (∑ wt ∈ f.support, f wt) := by
      rw [map_sum]
      refine (Finset.sum_subset (Finset.subset_insert wt f.support) fun wt' _ hwt' => ?_).symm
      rw [Finsupp.notMem_support_iff.mp hwt', map_zero]
    rw [Finset.sum_sub_distrib, h1, Finset.sum_ite_eq' (insert wt f.support) wt,
      if_pos (Finset.mem_insert_self wt f.support), sub_self]
  have h0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    (iSupIndep_weightSpace (q := q) (R := R) (V := V ⧸ N) hq) (insert wt f.support) w hw hsum wt
    (Finset.mem_insert_self wt f.support)
  simp only [w, if_true] at h0
  exact sub_eq_zero.mp h0

/-- If `q` is not a root of unity, a weight that does not belong to a set `S` of weights whose
weight spaces span the module has zero weight space. -/
theorem weightSpace_eq_bot_of_notMem (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {S : Set (Λ →+ ℤ)}
    (hV : ⨆ wt ∈ S, weightSpace q R V wt = ⊤) {wt : Λ →+ ℤ} (h : wt ∉ S) :
    weightSpace q R V wt = ⊥ := by
  have hdisj := iSupIndep_weightSpace (q := q) (R := R) (V := V) hq wt
  have htop : ⨆ j, ⨆ (_ : j ≠ wt), weightSpace q R V j = ⊤ := by
    rw [eq_top_iff, ← hV]
    refine iSup₂_le fun j hj => ?_
    exact le_iSup₂_of_le j (fun hjw => h (hjw ▸ hj)) le_rfl
  rw [htop] at hdisj
  exact disjoint_top.mp hdisj

/-- If `q` is not a root of unity and the module is spanned by its weight spaces, the dimension
of a finite-dimensional weight space is the sum of the dimensions of the weight spaces of the
same weight of a submodule and of the quotient by it. -/
theorem finrank_weightSpace_eq_add (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {S : Set (Λ →+ ℤ)}
    (hV : ⨆ wt ∈ S, weightSpace q R V wt = ⊤) (N : Submodule (Uq k q R) V) (wt : Λ →+ ℤ)
    [FiniteDimensional k (weightSpace q R V wt)] :
    Module.finrank k (weightSpace q R V wt) =
      Module.finrank k (weightSpace q R N wt) + Module.finrank k (weightSpace q R (V ⧸ N) wt) := by
  -- the inclusion of the weight space of the submodule and the projection to that of the quotient
  let ι : weightSpace q R N wt →ₗ[k] weightSpace q R V wt :=
    (N.subtype.restrictScalars k).restrict fun n hn => (mem_weightSpace_submodule N n).mp hn
  let π : weightSpace q R V wt →ₗ[k] weightSpace q R (V ⧸ N) wt :=
    (N.mkQ.restrictScalars k).restrict fun v hv => map_mem_weightSpace N.mkQ hv
  have hι : Function.Injective ι := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : weightSpace q R V wt => (z : V)) hab
  have hπ : LinearMap.range π = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    obtain ⟨v, hv, rfl⟩ := exists_mem_weightSpace_mk_eq hq hV N hx
    exact ⟨⟨v, hv⟩, rfl⟩
  have hex : LinearMap.range ι = LinearMap.ker π := by
    ext ⟨v, hv⟩
    constructor
    · rintro ⟨n, hn⟩
      have hvn : v = (n : N) := (congrArg (fun z : weightSpace q R V wt => (z : V)) hn).symm
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      show N.mkQ v = 0
      rw [hvn]
      exact (Submodule.Quotient.mk_eq_zero N).mpr (n : N).2
    · intro hker
      have hvN : v ∈ N := by
        rw [LinearMap.mem_ker] at hker
        exact (Submodule.Quotient.mk_eq_zero N).mp (congrArg Subtype.val hker)
      exact ⟨⟨⟨v, hvN⟩, (mem_weightSpace_submodule N ⟨v, hvN⟩).mpr hv⟩, rfl⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker π
  rw [hπ, finrank_top, ← hex, LinearMap.finrank_range_of_inj hι] at h1
  rw [← h1, add_comm]

/-- A module spanned by finitely many finite-dimensional weight spaces is finite-dimensional. -/
theorem finiteDimensional_of_iSup_weightSpace {S : Set (Λ →+ ℤ)} (hS : S.Finite)
    (hV : ⨆ wt ∈ S, weightSpace q R V wt = ⊤)
    (hfd : ∀ wt ∈ S, FiniteDimensional k (weightSpace q R V wt)) : FiniteDimensional k V := by
  have : Finite S := hS.to_subtype
  have : ∀ wt : S, FiniteDimensional k (weightSpace q R V wt) := fun wt => hfd wt wt.2
  have htop : FiniteDimensional k (⨆ wt : S, weightSpace q R V wt : Submodule k V) :=
    Submodule.finiteDimensional_iSup _
  have e : (⨆ wt : S, weightSpace q R V wt) = ⊤ := by
    rw [← hV]
    exact iSup_subtype'' S fun wt => weightSpace q R V wt
  rw [e] at htop
  exact Module.Finite.equiv (Submodule.topEquiv (R := k) (M := V))

/-- If `q` is not a root of unity, the formal character of a module spanned by its weight spaces
at the weights of a finite set is the sum over that set of the dimensions of the weight
spaces. -/
theorem character_eq_sum (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (s : Finset (Λ →+ ℤ))
    (hV : ⨆ wt ∈ s, weightSpace q R V wt = ⊤) :
    character q R V =
      ∑ wt ∈ s, AddMonoidAlgebra.single wt (Module.finrank k (weightSpace q R V wt) : ℤ) := by
  refine finsum_eq_sum_of_support_subset _ fun wt hwt => ?_
  by_contra h
  refine hwt ?_
  have hbot : weightSpace q R V wt = ⊥ :=
    weightSpace_eq_bot_of_notMem (S := (s : Set (Λ →+ ℤ))) hq hV h
  show AddMonoidAlgebra.single wt (Module.finrank k (weightSpace q R V wt) : ℤ) = 0
  rw [hbot, finrank_bot, Nat.cast_zero, AddMonoidAlgebra.single_zero]

end QuantumGroup
