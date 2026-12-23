import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.DualGroup.HighestWeightObjects
import Canon.Lemmas.SatakeTheory.PrincipalCentralizer

/-!
# The lowest weight of an irreducible representation

An irreducible representation of highest weight `λ` of a pinned group has one weight of least
degree for `2ρ^∨`, of degree minus that of `λ` and of multiplicity one: the principal
`sl₂`-triple carries the line of highest weight onto it and back.

## Main results

* `SatakeTheory.exists_lowestWeight`: the lowest weight and its line.
-/

noncomputable section

open CategoryTheory HopfAlgebra Module RootPairing

universe u w

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance 50] LieAlgebra.toModule

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X]

/-- An eigenvector of a torus vector has only weights of that eigenvalue. -/
theorem mem_iSup_weightSpace_of_lieAction_eq (φ : H →ₐc[k] AddMonoidAlgebra k X)
    (V : FDComod k H) {l : X →+ k} {c : k} {x : V}
    (hx : V.lieAction (torusLie φ l) x = c • x) :
    x ∈ ⨆ (ψ : X) (_ : l ψ = c), FDComod.weightSpace φ V ψ := by
  classical
  obtain ⟨f, hf, rfl⟩ := FDComod.exists_finsupp_weight φ V x
  refine Submodule.sum_mem _ fun ψ hψ => ?_
  have h := congrArg (FDComod.act (FDComod.weightFunctional φ ψ) V) hx
  simp only [Finsupp.sum, map_sum, map_smul, V.lieAction_torusLie_of_mem (hf _),
    FDComod.act_weightFunctional_eq φ V (hf _), smul_ite, smul_zero, Finset.sum_ite_eq',
    if_pos hψ] at h
  have hlc : l ψ = c := by
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at h
    exact h.resolve_right (Finsupp.mem_support_iff.1 hψ)
  exact Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem hlc (hf ψ))

variable {ι : Type w} {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base}

/-- A sum of simple roots has non-negative degree, and degree zero only when it is zero. -/
theorem twoRho_nonneg_and_eq_zero_of_mem [Fintype ι] [R.IsReduced] {x : X}
    (hx : x ∈ AddSubmonoid.closure (R.root '' b.support)) :
    0 ≤ R.toLinearMap x b.flip.twoRho ∧ (R.toLinearMap x b.flip.twoRho = 0 → x = 0) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [b.toLinearMap_root_twoRho_flip hi]
    exact ⟨by norm_num, fun h => absurd h (by norm_num)⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, LinearMap.add_apply]
    refine ⟨add_nonneg hx.1 hy.1, fun h => ?_⟩
    rw [hx.2 (by linarith [hx.1, hy.1]), hy.2 (by linarith [hx.1, hy.1]), add_zero]

variable [CharZero k] [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X]
  [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] [Fintype ι] {P : Pinning k H X}

/-- The vectors of highest weight of an irreducible representation form a line. -/
theorem exists_smul_eq_of_isHighestWeight (hH : IsReductive k H) (hR : P.HasBasedRootDatum R b)
    {V : FDComod k H} [Simple V] {l : X} (h : P.IsHighestWeight V l) :
    ∃ v ∈ FDComod.weightSpace P.torus V l, v ≠ 0 ∧
      ∀ y ∈ FDComod.weightSpace P.torus V l, ∃ c : k, c • v = y := by
  obtain ⟨hred, ι₀, _, R₀, _, ⟨F⟩⟩ := SatakeCategory.exists_rootDecomposition_pinning hH hR
  have := Fintype.ofFinite ι₀
  obtain ⟨b₀, T, hb₀, -, hT⟩ := F.exists_triangularFrame_borelLie
  obtain ⟨v, hv, hv0⟩ := (BorelTorus.isHighestWeight_iff hT).1 h
  have hV := TriangularFrame.simple_iff_isSimple (F := T).1 ‹Simple V›
  refine ⟨v, hv.mem, hv0, fun y hy => ?_⟩
  by_cases hy0 : y = 0
  · exact ⟨0, by rw [zero_smul, hy0]⟩
  refine (hV.exists_smul_eq (ν := l) (x := y) hv hv0 ⟨hy, fun j => ?_⟩ hy0).2
  by_contra hne
  obtain ⟨i, hi, hroot⟩ : R₀.root j ∈ R.root '' b.support := by
    rw [hR.image_support, ← hb₀.image_support]
    exact Set.mem_image_of_mem _ j.2
  have hcone := (SatakeCategory.weightSpace_of_isHighestWeight hH hR h).2.1 (l + R₀.root j)
    ((Submodule.ne_bot_iff _).2 ⟨_, (T.weightRep V).e_mem j l y hy, hne⟩)
  have h2 := (twoRho_nonneg_and_eq_zero_of_mem hcone).1
  rw [sub_add_cancel_left, map_neg, LinearMap.neg_apply, ← hroot,
    b.toLinearMap_root_twoRho_flip hi] at h2
  norm_num at h2

/-- **The lowest weight.** An irreducible representation of highest weight `l` has a weight `ν`
of degree minus that of `l`, with a line of vectors, and all other weights have greater degree. -/
theorem exists_lowestWeight (hH : IsReductive k H) (hR : P.HasBasedRootDatum R b)
    {V : FDComod k H} [Simple V] {l : X} (h : P.IsHighestWeight V l) :
    ∃ (ν : X) (v : V), v ≠ 0 ∧ v ∈ FDComod.weightSpace P.torus V ν ∧
      R.toLinearMap ν b.flip.twoRho = -R.toLinearMap l b.flip.twoRho ∧
      (∀ y ∈ FDComod.weightSpace P.torus V ν, ∃ c : k, c • v = y) ∧
      ∀ ψ, FDComod.weightSpace P.torus V ψ ≠ ⊥ →
        R.toLinearMap ν b.flip.twoRho ≤ R.toLinearMap ψ b.flip.twoRho ∧
          (R.toLinearMap ψ b.flip.twoRho = R.toLinearMap ν b.flip.twoRho → ψ = ν) := by
  obtain ⟨hred, -⟩ := SatakeCategory.exists_rootDecomposition_pinning hH hR
  obtain ⟨-, hle, -⟩ := SatakeCategory.weightSpace_of_isHighestWeight hH hR h
  obtain ⟨x, hx, hx0, hline⟩ := exists_smul_eq_of_isHighestWeight hH hR h
  set deg : X → ℤ := fun χ => R.toLinearMap χ b.flip.twoRho with hdeg
  have htop : ∀ ψ, FDComod.weightSpace P.torus V ψ ≠ ⊥ →
      deg ψ ≤ deg l ∧ (deg ψ = deg l → ψ = l) := fun ψ hψ => by
    have h2 := twoRho_nonneg_and_eq_zero_of_mem (hle ψ hψ)
    simp only [map_sub, LinearMap.sub_apply, sub_nonneg, sub_eq_zero] at h2
    exact ⟨h2.1, fun he => (h2.2 he.symm).symm⟩
  suffices H₀ : ∃ (ν : X) (v : V), v ∈ FDComod.weightSpace P.torus V ν ∧ v ≠ 0 ∧
      deg ν = -deg l ∧ (∀ y ∈ FDComod.weightSpace P.torus V ν, ∃ c : k, c • v = y) ∧
      ∀ ψ, FDComod.weightSpace P.torus V ψ ≠ ⊥ →
        deg ν ≤ deg ψ ∧ (deg ψ = deg ν → ψ = ν) by
    obtain ⟨ν, v, hv, hv0, hν, hv1, hmin⟩ := H₀
    exact ⟨ν, v, hv0, hv, hν, hv1, hmin⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h0 : ∀ ψ, deg ψ = 0 := fun ψ => by
      simp [hdeg, Base.twoRho, Finset.univ_eq_empty]
    have hall : ∀ ψ, FDComod.weightSpace P.torus V ψ ≠ ⊥ → ψ = l :=
      fun ψ hψ => (htop ψ hψ).2 (by rw [h0, h0])
    exact ⟨l, x, hx, hx0, by rw [h0, neg_zero], hline,
      fun ψ hψ => ⟨by rw [h0, h0], fun _ => hall ψ hψ⟩⟩
  obtain ⟨f, t⟩ := exists_principal_triple hH hR
  set e := P.principalNilpotent
  set h' := torusLie P.torus (twoRhoCheckMap k b)
  let := LieRingModule.compLieHom V (PointDerivation.differential V)
  let := LieModule.compLieHom V (PointDerivation.differential V)
  let E : PointDerivation k H → Module.End k V := LieModule.toEnd k (PointDerivation k H) V
  -- a weight vector is an eigenvector, and an eigenvector has weights of its degree
  have heig : ∀ ψ, ∀ y ∈ FDComod.weightSpace P.torus V ψ, ⁅h', y⁆ = (deg ψ : k) • y :=
    fun ψ y hy => V.lieAction_torusLie_of_mem hy _
  have hmem : ∀ (n : ℤ) (y : V), ⁅h', y⁆ = (n : k) • y →
      y ∈ ⨆ (ψ : X) (_ : deg ψ = n), FDComod.weightSpace P.torus V ψ := fun n y hy => by
    have h2 := mem_iSup_weightSpace_of_lieAction_eq P.torus V (l := twoRhoCheckMap k b) hy
    refine SetLike.le_def.1 (iSup₂_le fun ψ hψ => ?_) h2
    exact le_iSup₂_of_le ψ (Int.cast_injective (α := k) hψ) le_rfl
  have hexists : ∀ (n : ℤ) (y : V), ⁅h', y⁆ = (n : k) • y → y ≠ 0 →
      ∃ ψ, FDComod.weightSpace P.torus V ψ ≠ ⊥ ∧ deg ψ = n := fun n y hy hy0 => by
    by_contra! hno
    refine hy0 ((Submodule.mem_bot k).1
      (SetLike.le_def.1 (iSup₂_le fun ψ hψ => ?_) (hmem n y hy)))
    by_contra hne
    exact hno ψ (fun hb => hne (hb ▸ le_rfl)) hψ
  -- powers of `e` raise a vector of degree `-m` to degree `m` without killing it
  have hraise : ∀ (m : ℕ) (y : V), y ≠ 0 → ⁅h', y⁆ = (-(m : k)) • y →
      ⁅h', (E e ^ m) y⁆ = ((m : ℤ) : k) • (E e ^ m) y ∧ (E e ^ m) y ≠ 0 := fun m y hy0 hy => by
    refine ⟨?_, t.pow_toEnd_e_ne_zero_of_lie_h hy0 hy⟩
    rw [IsSl2Triple.lie_h_pow_toEnd_e (R := k) t hy m]
    congr 1
    push_cast
    ring
  -- no degree is below that of `l` negated, and that one is taken
  have hnonneg : 0 ≤ deg l := by
    by_contra hlt
    obtain ⟨m, hm⟩ : ∃ m : ℕ, deg l = -(m : ℤ) := ⟨(-deg l).toNat, by omega⟩
    obtain ⟨h1, h2⟩ := hraise m x hx0 (by rw [heig l x hx, hm, Int.cast_neg, Int.cast_natCast])
    obtain ⟨ψ, hψ, hψm⟩ := hexists _ _ h1 h2
    have := (htop ψ hψ).1
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, deg l = m := ⟨(deg l).toNat, by omega⟩
  have hxm : ⁅h', x⁆ = (m : k) • x := by rw [heig l x hx, hm, Int.cast_natCast]
  set z := (E f ^ m) x
  have hz0 : z ≠ 0 := t.pow_toEnd_f_ne_zero_of_lie_h hx0 hxm
  have hz : ⁅h', z⁆ = ((-(m : ℤ) : ℤ) : k) • z := by
    rw [IsSl2Triple.lie_h_pow_toEnd_f_of_lie_h t hxm m]
    congr 1
    push_cast
    ring
  obtain ⟨ν, hν, hνm⟩ := hexists _ z hz hz0
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hν
  have hmin : ∀ ψ, FDComod.weightSpace P.torus V ψ ≠ ⊥ → deg ν ≤ deg ψ := fun ψ hψ => by
    by_contra hlt
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hψ
    obtain ⟨p, hp⟩ : ∃ p : ℕ, deg ψ = -(p : ℤ) := ⟨(-deg ψ).toNat, by omega⟩
    obtain ⟨h1, h2⟩ := hraise p y hy0 (by rw [heig ψ y hy, hp, Int.cast_neg, Int.cast_natCast])
    obtain ⟨χ, hχ, hχp⟩ := hexists _ _ h1 h2
    have := (htop χ hχ).1
    omega
  -- `e ^ m` embeds that degree in the line of highest weight
  have hmult : ∀ ψ, deg ψ = deg ν → ∀ y ∈ FDComod.weightSpace P.torus V ψ,
      ∃ c : k, c • v = y := fun ψ hψ y hy => by
    have hne : ∀ z : V, ⁅h', z⁆ = (-(m : k)) • z → (E e ^ m) z ∈
        FDComod.weightSpace P.torus V l := fun z hz => by
      by_cases hz0 : z = 0
      · rw [hz0, map_zero]; exact Submodule.zero_mem _
      refine SetLike.le_def.1 (iSup₂_le fun χ hχ => ?_) (hmem _ _ (hraise m z hz0 hz).1)
      by_cases hχ0 : FDComod.weightSpace P.torus V χ = ⊥
      · exact hχ0 ▸ bot_le
      rw [(htop χ hχ0).2 (hχ.trans hm.symm)]
    have hvm : ⁅h', v⁆ = (-(m : k)) • v := by
      rw [heig ν v hv, hνm, Int.cast_neg, Int.cast_natCast]
    have hym : ⁅h', y⁆ = (-(m : k)) • y := by
      rw [heig ψ y hy, hψ, hνm, Int.cast_neg, Int.cast_natCast]
    obtain ⟨a, ha⟩ := hline _ (hne v hvm)
    obtain ⟨c, hc⟩ := hline _ (hne y hym)
    have ha0 : a ≠ 0 := fun h0 => (hraise m v hv0 hvm).2 (by rw [← ha, h0, zero_smul])
    refine ⟨c / a, ?_⟩
    by_contra hne'
    refine (hraise m ((c / a) • v - y) (sub_ne_zero.2 hne') ?_).2 ?_
    · rw [lie_sub, lie_smul, hvm, hym, smul_sub, smul_comm]
    · rw [map_sub, map_smul, ← ha, ← hc, smul_smul, div_mul_cancel₀ c ha0, sub_self]
  refine ⟨ν, v, hv, hv0, by omega, hmult ν rfl, fun ψ hψ => ⟨hmin ψ hψ, fun he => ?_⟩⟩
  by_contra hne
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hψ
  obtain ⟨c, rfl⟩ := hmult ψ he y hy
  exact hy0 (Submodule.disjoint_def.1
    ((FDComod.iSupIndep_weightSpace P.torus V).pairwiseDisjoint hne) _ hy
    (Submodule.smul_mem _ c hv))

end SatakePackage.SatakeTheory

end
