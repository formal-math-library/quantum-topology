/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.LieAction
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.TorusAction
import Canon.Lemmas.Comodule.WeightDecomposition
import Canon.Lemmas.LanglandsSatake.Pinning.Equivalence
import Canon.Lemmas.SatakeTheory.PrincipalCentralizer
import Canon.Lemmas.SatakeTheory.PrincipalCentralizer.CyclicBound

/-!
# The centraliser of the principal nilpotent in a representation

In a representation of a pinned connected reductive group the operators of the centraliser of the
principal nilpotent generate an algebra whose dimension is at most the number of weights, as that
is the dimension of the algebra of the endomorphisms that are scalar on each weight space. In
particular the orbit of any vector under this algebra is not larger than the number of weights.

## Main results

* `SatakeTheory.isNilpotent_of_commutator_eq`: `[R, E] = E` makes `E` nilpotent.
* `SatakeTheory.finrank_scalarOnWeights_le`: scalars on the weight spaces.
* `SatakeTheory.finrank_adjoin_principalCentralizer_le`: the algebra in a representation.
* `SatakeTheory.finrank_map_adjoin_principalCentralizer_le`: the orbit of a vector.
-/

noncomputable section

open HopfAlgebra RootPairing Set Module

universe u w

namespace SatakeTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] LieAlgebra.toModule

/-- In a finite-dimensional algebra of characteristic zero `[R, E] = E` makes `E` nilpotent. -/
theorem isNilpotent_of_commutator_eq {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] {E R : A} (h : R * E - E * R = E) : IsNilpotent E := by
  by_contra hE
  have hpow : ∀ n : ℕ, R * E ^ n - E ^ n * R = (n : k) • E ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      calc R * E ^ (n + 1) - E ^ (n + 1) * R
          = (R * E ^ n - E ^ n * R) * E + E ^ n * (R * E - E * R) := by
            rw [pow_succ, sub_mul, mul_sub]
            simp only [mul_assoc]
            abel
        _ = ((n + 1 : ℕ) : k) • E ^ (n + 1) := by
            rw [ih, h, smul_mul_assoc, ← pow_succ, Nat.cast_succ, add_smul, one_smul]
  have hli : LinearIndependent k fun n : ℕ => E ^ n :=
    Module.End.eigenvectors_linearIndependent' (LinearMap.mulLeft k R - LinearMap.mulRight k R)
      (fun n : ℕ => (n : k)) Nat.cast_injective _ fun n =>
        ⟨Module.End.mem_eigenspace_iff.2 (hpow n), fun h0 => hE ⟨n, h0⟩⟩
  have := hli.finite
  exact _root_.not_finite ℕ

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X]

/-- The endomorphisms of a representation that are a scalar on each weight space. -/
def scalarOnWeights (φ : H →ₐc[k] AddMonoidAlgebra k X) (V : FDComod k H) :
    Subalgebra k (End k V) where
  carrier := {T | ∀ χ, ∃ c : k, ∀ v ∈ FDComod.weightSpace φ V χ, T v = c • v}
  mul_mem' {S T} hS hT χ := by
    obtain ⟨a, ha⟩ := hS χ
    obtain ⟨b, hb⟩ := hT χ
    exact ⟨b * a, fun v hv => by rw [End.mul_apply, hb v hv, map_smul, ha v hv, smul_smul]⟩
  add_mem' {S T} hS hT χ := by
    obtain ⟨a, ha⟩ := hS χ
    obtain ⟨b, hb⟩ := hT χ
    exact ⟨a + b, fun v hv => by rw [LinearMap.add_apply, ha v hv, hb v hv, add_smul]⟩
  algebraMap_mem' r _ := ⟨r, fun v _ => by rw [Module.algebraMap_end_apply]⟩

/-- The endomorphisms that are a scalar on each weight space form an algebra of dimension at most
the number of weights. -/
theorem finrank_scalarOnWeights_le (φ : H →ₐc[k] AddMonoidAlgebra k X) (V : FDComod k H) :
    FiniteDimensional k (scalarOnWeights φ V) ∧
      finrank k (scalarOnWeights φ V) ≤
        Nat.card {χ : X // FDComod.weightSpace φ V χ ≠ ⊥} := by
  classical
  have := (FDComod.finite_setOf_weightSpace_ne_bot φ V).fintype
  let W := {χ : X | FDComod.weightSpace φ V χ ≠ ⊥}
  have hvec : ∀ χ : W, ∃ v ∈ FDComod.weightSpace φ V χ.1, v ≠ 0 :=
    fun χ => Submodule.exists_mem_ne_zero_of_ne_bot χ.2
  choose v hv hv0 using hvec
  choose f hf using fun χ : W => show ∃ f : Dual k V, f (v χ) = 1 by
    obtain ⟨f, hf⟩ := (LinearMap.toSpanSingleton k V (v χ)).exists_leftInverse_of_injective
      (LinearMap.ker_toSpanSingleton k (hv0 χ))
    exact ⟨f, by simpa using LinearMap.congr_fun hf 1⟩
  let read : scalarOnWeights φ V →ₗ[k] (W → k) :=
    LinearMap.pi fun χ => (f χ).comp
      ((LinearMap.applyₗ (v χ)).comp (scalarOnWeights φ V).val.toLinearMap)
  have hinj : Function.Injective read := (injective_iff_map_eq_zero read).2 fun T hT => by
    refine Subtype.ext (LinearMap.ker_eq_top.1 (top_le_iff.1 ?_))
    rw [← FDComod.iSup_weightSpace φ V]
    refine iSup_le fun χ x hx => ?_
    by_cases hχ : FDComod.weightSpace φ V χ = ⊥
    · rw [hχ, Submodule.mem_bot] at hx
      rw [hx]
      exact Submodule.zero_mem _
    obtain ⟨c, hc⟩ := T.2 χ
    have h0 := congrFun hT ⟨χ, hχ⟩
    simp only [read, LinearMap.pi_apply, LinearMap.comp_apply] at h0
    change f ⟨χ, hχ⟩ (T.1 (v ⟨χ, hχ⟩)) = 0 at h0
    rw [hc _ (hv ⟨χ, hχ⟩), map_smul, hf, smul_eq_mul, mul_one] at h0
    rw [LinearMap.mem_ker, hc x hx, h0, zero_smul]
  refine ⟨FiniteDimensional.of_injective read hinj, ?_⟩
  refine (LinearMap.finrank_le_finrank_of_injective hinj).trans ?_
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]
  exact le_rfl

variable [CharZero k] [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X]
  [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] {ι : Type w} [Fintype ι]
  {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base}
  {P : Pinning k H X}

/-- The bracket with the principal nilpotent raises the degree by two and maps each non-negative
even degree onto the next one. -/
theorem principal_degree (hH : IsReductive k H) (hR : P.HasBasedRootDatum R b) :
    ⁅torusLie P.torus (twoRhoCheckMap k b), P.principalNilpotent⁆ =
        (2 : k) • P.principalNilpotent ∧
      ∀ (m : ℕ), ∀ η ∈ rhoEigenspace P.torus (twoRhoCheckMap k b) ((2 * (m + 1) : ℕ) : k),
        ∃ ξ ∈ rhoEigenspace P.torus (twoRhoCheckMap k b) ((2 * m : ℕ) : k),
          ⁅P.principalNilpotent, ξ⁆ = η := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have he : P.principalNilpotent = 0 := by
      rw [LanglandsSatake.principalNilpotent_eq_sum_rootVector P hR]
      exact Finset.sum_eq_zero fun i _ => isEmptyElim (i : ι)
    have h0 : torusLie P.torus (twoRhoCheckMap k b) = 0 := by
      rw [← torusLieHom_apply, show twoRhoCheckMap k b = (0 : X →+ k) from ?_, map_zero]
      ext x
      simp [twoRhoCheckMap, Base.twoRho, Finset.univ_eq_empty]
    refine ⟨by rw [he, lie_zero, smul_zero], fun m η hη => ?_⟩
    rw [rhoEigenspace, Module.End.mem_eigenspace_iff, h0, map_zero, LinearMap.zero_apply,
      eq_comm, smul_eq_zero] at hη
    exact ⟨0, Submodule.zero_mem _, by
      rw [lie_zero, hη.resolve_left (Nat.cast_ne_zero.2 (by omega))]⟩
  · obtain ⟨f, t⟩ := exists_principal_triple hH hR
    refine ⟨t.lie_h_e_smul k, fun m η hη => ?_⟩
    rw [show ((2 * (m + 1) : ℕ) : k) = ((2 * m : ℕ) : k) + 2 by push_cast; ring] at hη
    exact Sl2.exists_lie_e_eq t hη

/-- **The hypotheses of the bound on the algebra of the centraliser hold in a representation**:
with half the sum of the positive coroots for `R'`, the image of the Lie algebra for `L` and the
endomorphisms that are scalar on each weight space for `D`. -/
theorem exists_centralizer_data (hH : IsReductive k H) (hR : P.HasBasedRootDatum R b)
    (V : FDComod k H) :
    ∃ R' : End k V,
      R' * PointDerivation.differential V P.principalNilpotent -
          PointDerivation.differential V P.principalNilpotent * R' =
        PointDerivation.differential V P.principalNilpotent ∧
      (∀ x ∈ LinearMap.range (PointDerivation.differential V).toLinearMap,
        PointDerivation.differential V P.principalNilpotent * x -
            x * PointDerivation.differential V P.principalNilpotent ∈
          LinearMap.range (PointDerivation.differential V).toLinearMap) ∧
      (∀ (m : ℕ), ∀ y ∈ LinearMap.range (PointDerivation.differential V).toLinearMap,
        R' * y - y * R' = ((m : k) + 1) • y →
          ∃ x ∈ LinearMap.range (PointDerivation.differential V).toLinearMap,
            R' * x - x * R' = (m : k) • x ∧
              PointDerivation.differential V P.principalNilpotent * x -
                x * PointDerivation.differential V P.principalNilpotent = y) ∧
      (∀ x ∈ LinearMap.range (PointDerivation.differential V).toLinearMap,
        R' * x - x * R' = 0 → x ∈ scalarOnWeights P.torus V) ∧
      Algebra.adjoin k ((principalCentralizer P).map
          (PointDerivation.differential V).toLinearMap : Set (End k V)) ≤
        Algebra.adjoin k {z | z ∈ LinearMap.range (PointDerivation.differential V).toLinearMap ∧
            PointDerivation.differential V P.principalNilpotent * z =
              z * PointDerivation.differential V P.principalNilpotent ∧
            ∃ m : ℕ, R' * z - z * R' = (m : k) • z} := by
  classical
  let d := PointDerivation.differential V
  set h := torusLie P.torus (twoRhoCheckMap k b)
  let g : k → Submodule k (PointDerivation k H) := rhoEigenspace P.torus (twoRhoCheckMap k b)
  obtain ⟨he, hsurj⟩ := principal_degree hH hR
  obtain ⟨hzero, htop⟩ := rhoEigenspace_zero_and_iSup hH hR
  have hg : ∀ {c : k} {ξ}, ξ ∈ g c → ⁅h, ξ⁆ = c • ξ := fun hξ => Module.End.mem_eigenspace_iff.1 hξ
  let H' : End k V := (2 : k)⁻¹ • d h
  have hd : ∀ c ξ, ξ ∈ g c → H' * d ξ - d ξ * H' = ((2 : k)⁻¹ * c) • d ξ := fun c ξ hξ => by
    have h' := congrArg d (hg hξ)
    rw [LieHom.map_lie, map_smul, Ring.lie_def] at h'
    simp only [H', smul_mul_assoc, mul_smul_comm]
    rw [← smul_sub, h', smul_smul]
  have hdeg : ∀ (j : ℤ) ξ, ξ ∈ g ((2 * j : ℤ) : k) → H' * d ξ - d ξ * H' = (j : k) • d ξ :=
    fun j ξ hξ => by
      rw [hd _ ξ hξ]
      push_cast
      rw [inv_mul_cancel_left₀ two_ne_zero]
  have hpiece : ∀ (j : ℤ), ∀ y ∈ LinearMap.range d.toLinearMap, H' * y - y * H' = (j : k) • y →
      y ∈ (g ((2 * j : ℤ) : k)).map d.toLinearMap := by
    intro j y hy hj
    let D : k → Submodule k (End k V) :=
      Module.End.eigenspace (LinearMap.mulLeft k H' - LinearMap.mulRight k H' : End k (End k V))
    have hmemD : ∀ {c : k} {y}, H' * y - y * H' = c • y → y ∈ D c :=
      fun hy => Module.End.mem_eigenspace_iff.2 hy
    have hle : ∀ i : ℤ, (g ((2 * i : ℤ) : k)).map d.toLinearMap ≤ D i := fun i => by
      rintro _ ⟨ξ, hξ, rfl⟩
      exact hmemD (hdeg i ξ hξ)
    rw [LinearMap.range_eq_map, ← htop, Submodule.map_iSup, iSup_split_single _ j] at hy
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    have hc' : c ∈ D j := by
      simpa using (D j).sub_mem (hmemD hj) (hle j ha)
    have hc'' : c ∈ ⨆ (l : k) (_ : l ≠ (j : k)), D l :=
      (iSup₂_le fun i hi => (hle i).trans
        (le_iSup₂_of_le (i : k) (fun e => hi (Int.cast_injective e)) le_rfl) :
        ⨆ (i : ℤ) (_ : i ≠ j), (g ((2 * i : ℤ) : k)).map d.toLinearMap ≤ _) hc
    have := Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep _ _) c hc' hc''
    rw [this, add_zero]
    exact ha
  have hcast : ∀ m : ℕ, ((2 * (m : ℤ) : ℤ) : k) = ((2 * m : ℕ) : k) := fun m => by push_cast; rfl
  have hRE : H' * d P.principalNilpotent - d P.principalNilpotent * H' = d P.principalNilpotent := by
    simpa using hd 2 _ (Module.End.mem_eigenspace_iff.2 he)
  refine ⟨H', hRE, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨ξ, rfl⟩
    exact ⟨⁅P.principalNilpotent, ξ⁆, LieHom.map_lie d _ _⟩
  · intro m y hy hm
    obtain ⟨η, hη, rfl⟩ := hpiece ((m + 1 : ℕ) : ℤ) y hy (by simpa using hm)
    rw [hcast] at hη
    obtain ⟨ξ, hξ, rfl⟩ := hsurj m η hη
    refine ⟨d ξ, ⟨ξ, rfl⟩, ?_, (LieHom.map_lie d _ _).symm⟩
    rw [← hcast] at hξ
    simpa using hdeg (m : ℤ) ξ hξ
  · intro y hy h0 χ
    obtain ⟨ξ, hξ, rfl⟩ := hpiece 0 y hy (by simpa using h0)
    rw [Int.mul_zero, Int.cast_zero] at hξ
    obtain ⟨l, rfl⟩ := hzero.le hξ
    exact ⟨l χ, fun v hv => V.lieAction_torusLie_of_mem hv l⟩
  refine Algebra.adjoin_le ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨c, hc, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ z).1
    (centralizer_principalNilpotent_le hH hR hz)
  rw [Finsupp.sum, map_sum]
  refine Subalgebra.sum_mem _ fun m hm => Algebra.subset_adjoin ⟨⟨c m, rfl⟩, ?_, ?_⟩
  · have hsum : ∑ i ∈ c.support, ⁅P.principalNilpotent, c i⁆ = 0 := by
      have h0 : ⁅P.principalNilpotent, c.sum fun _ x => x⁆ = 0 := LinearMap.mem_ker.1 hz
      rwa [Finsupp.sum, lie_sum] at h0
    have hmem : ∀ i ∈ c.support,
        ⁅P.principalNilpotent, c i⁆ ∈ g ((2 * i + 2 : ℕ) : k) := fun i _ => by
      refine Module.End.mem_eigenspace_iff.2 ?_
      show ⁅h, ⁅P.principalNilpotent, c i⁆⁆ = _
      rw [leibniz_lie, he, smul_lie, hg (hc i), lie_smul, ← add_smul]
      push_cast
      rw [add_comm]
    have hind : iSupIndep fun i : ℕ => g ((2 * i + 2 : ℕ) : k) :=
      (Module.End.eigenspaces_iSupIndep _).comp fun i j e => by
        have := Nat.cast_injective (R := k) e
        omega
    have := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 hind c.support _ hmem hsum m hm
    have h1 := congrArg d this
    rw [LieHom.map_lie, map_zero, Ring.lie_def, sub_eq_zero] at h1
    exact h1
  · have hcm : c m ∈ g ((2 * (m : ℤ) : ℤ) : k) := by rw [hcast]; exact hc m
    exact ⟨m, by simpa using hdeg (m : ℤ) _ hcm⟩

/-- **In a representation the centraliser of the principal nilpotent generates an algebra of
dimension at most the number of weights.** -/
theorem finrank_adjoin_principalCentralizer_le (hH : IsReductive k H)
    (hR : P.HasBasedRootDatum R b) (V : FDComod k H) :
    finrank k (Algebra.adjoin k
        ((principalCentralizer P).map
          (PointDerivation.differential V).toLinearMap : Set (End k V))) ≤
      Nat.card {χ : X // FDComod.weightSpace P.torus V χ ≠ ⊥} := by
  obtain ⟨R', hRE, hLE, hsurj, hzero, hsub⟩ := exists_centralizer_data hH hR V
  obtain ⟨hDfin, hD⟩ := finrank_scalarOnWeights_le P.torus V
  obtain ⟨hfin, hle⟩ := finrank_adjoin_centralizer_le hRE
    (isNilpotent_of_commutator_eq (k := k) hRE) hLE hsurj hzero
  refine le_trans ?_ (hle.trans hD)
  rw [← Subalgebra.finrank_toSubmodule, ← Subalgebra.finrank_toSubmodule]
  exact Submodule.finrank_mono (show _ ≤ _ from hsub)

/-- **The orbit of a vector under the centraliser of the principal nilpotent is not larger than
the number of weights.** -/
theorem finrank_map_adjoin_principalCentralizer_le (hH : IsReductive k H)
    (hR : P.HasBasedRootDatum R b) (V : FDComod k H) (v : V) :
    finrank k ((Algebra.adjoin k ((principalCentralizer P).map
        (PointDerivation.differential V).toLinearMap : Set (End k V))).toSubmodule.map
          (LinearMap.applyₗ v)) ≤
      Nat.card {χ : X // FDComod.weightSpace P.torus V χ ≠ ⊥} :=
  (Submodule.finrank_map_le _ _).trans (finrank_adjoin_principalCentralizer_le hH hR V)

end SatakeTheory

end
