import Canon.Other.Proofs.Lemmas.QuantumGroup.Linkage
import Canon.Other.Proofs.Lemmas.QuantumGroup.RootCosetSummand
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Classification
import Canon.Other.Proofs.QuantumGroup.Tilting

/-!
# The linkage principle for indecomposable modules

The monodromy traced over a module `W` is an endomorphism, so on an indecomposable module it has
a single eigenvalue. Hence the highest weights of all the Weyl modules in a Weyl filtration of an
indecomposable module are in one orbit of the affine Weyl group.

## Main statements

* `Canon.LusztigSpecialisation.weightedCharacterSum_eq_of_isIndecomposableModule`
* `Canon.LusztigSpecialisation.exists_affineWeyl_of_isIndecomposableModule`
-/

noncomputable section

open Finsupp TensorProduct Module

namespace Canon.LusztigSpecialisation

universe u

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ s : kˣ}
  {word : List I} {V : Type u} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V]

variable (D ζ s V) in
/-- For each Weyl module there are R-matrices with `V` whose monodromy commutes with the
action. -/
abbrev HasCommutingMonodromy (word : List I) : Prop :=
  ∀ ν : I → ℕ, ∃ (R : V ⊗[k] WeylModule D ζ ν →ₗ[k] V ⊗[k] WeylModule D ζ ν)
    (R' : WeylModule D ζ ν ⊗[k] V →ₗ[k] WeylModule D ζ ν ⊗[k] V),
    IsRMatrixAction D ζ s word V (WeylModule D ζ ν) R ∧
    IsRMatrixAction D ζ s word (WeylModule D ζ ν) V R' ∧
    ∀ h, Commute ((TensorProduct.comm k _ _).toLinearMap ∘ₗ R' ∘ₗ
        (TensorProduct.comm k _ _).toLinearMap ∘ₗ R : Module.End k (V ⊗[k] WeylModule D ζ ν))
      (tensorPairAction _ _ (Coalgebra.comul (R := k) (A := LusztigSpecialisation D ζ) h))

variable (D ζ V) in
/-- A weight which is maximal in a subquotient `N' / N` of `V`. -/
abbrev IsTopOfSubquotient (N N' : Submodule (LusztigSpecialisation D ζ) V) (μ : I → ℤ) : Prop :=
  (∃ u ∈ weightSpace D ζ V μ, u ∈ N' ∧ u ∉ N) ∧
    ∀ δ : I →₀ ℤ, 0 ≤ δ → δ ≠ 0 →
      ∀ x ∈ weightSpace D ζ V (μ + D.weightLattice.rootHom δ), x ∈ N' → x ∈ N

/-- At the maximal weights of two subquotients of an indecomposable module the sums over the
weights of a Weyl module agree. -/
theorem weightedCharacterSum_eq_of_isIndecomposableModule (hD : D.IsFiniteType)
    (hind : IsIndecomposableModule (LusztigSpecialisation D ζ) V)
    (hmono : HasCommutingMonodromy D ζ s V word)
    {N₁ N₁' N₂ N₂' : Submodule (LusztigSpecialisation D ζ) V} {μ₁ μ₂ : I → ℤ}
    (h₁ : IsTopOfSubquotient D ζ V N₁ N₁' μ₁) (h₂ : IsTopOfSubquotient D ζ V N₂ N₂' μ₂)
    (q : I → ℕ) :
    weightedCharacterSum D ζ (WeylModule D ζ q) s (μ₁ + D.weylVector) =
      weightedCharacterSum D ζ (WeylModule D ζ q) s (μ₂ + D.weylVector) := by
  have := finiteDimensional_weylModule (ζ := ζ) (n := q) hD
  obtain ⟨R, R', hR, hR', hcomm⟩ := hmono q
  have hV : IsTypeOne D ζ V := hR.2.2.1
  set z₀ := partialTraceRight (((TensorProduct.comm k _ _).toLinearMap ∘ₗ R' ∘ₗ
      (TensorProduct.comm k _ _).toLinearMap ∘ₗ R :
        Module.End k (V ⊗[k] WeylModule D ζ q)) *
    LinearMap.lTensor _ (Algebra.lsmul k k _ (pivotalElement D ζ)))
  let z : Module.End (LusztigSpecialisation D ζ) V :=
    { toFun := z₀
      map_add' := map_add z₀
      map_smul' := fun a v => (LinearMap.congr_fun (commute_partialTraceRight_pivotal
        (isPivotalElement_pivotalElement hD) hcomm a).eq v).symm }
  -- every submodule is stable
  have hstab : ∀ N : Submodule (LusztigSpecialisation D ζ) V, ∀ x ∈ N, z x ∈ N := by
    intro N x hx
    have hmem : (⟨x, hx⟩ : N) ∈ ⨆ ν, weightSpace D ζ N ν := by
      rw [show ⨆ ν, weightSpace D ζ N ν = ⊤ from hV.submodule N]; trivial
    suffices ∀ y : N, z (y : V) ∈ N from this ⟨x, hx⟩
    intro y
    have hy : y ∈ ⨆ ν, weightSpace D ζ N ν := by
      rw [show ⨆ ν, weightSpace D ζ N ν = ⊤ from hV.submodule N]; trivial
    induction hy using Submodule.iSup_induction' with
    | mem ν y hy =>
      have h := partialTrace_monodromy_sub_mem hD hR hR' N N ((mem_weightSpace_submodule N).1 hy)
        y.2 (fun _ _ _ _ _ h => h)
      exact (Submodule.sub_mem_iff_left _
        ((N.restrictScalars k).smul_mem _ y.2)).1 h
    | zero => simp
    | add a b _ _ ha hb => rw [Submodule.coe_add, map_add]; exact add_mem ha hb
  have key : ∀ {N N' : Submodule (LusztigSpecialisation D ζ) V} {μ : I → ℤ},
      IsTopOfSubquotient D ζ V N N' μ →
        IsNilpotent (z - weightedCharacterSum D ζ (WeylModule D ζ q) s (μ + D.weylVector) •
          (1 : Module.End (LusztigSpecialisation D ζ) V)) := by
    intro N N' μ htop
    obtain ⟨⟨u, hu, huN', huN⟩, hhigh⟩ := htop
    set φ := z - weightedCharacterSum D ζ (WeylModule D ζ q) s (μ + D.weylVector) •
      (1 : Module.End (LusztigSpecialisation D ζ) V) with hφ
    refine (hind.bijective_or_isNilpotent (k := k) φ).resolve_left fun hb => huN ?_
    have hφN : ∀ x ∈ N.restrictScalars k, φ x ∈ N.restrictScalars k := fun x hx =>
      sub_mem (hstab N x hx) ((N.restrictScalars k).smul_mem _ hx)
    have hinj : Function.Injective ((φ.restrictScalars k).restrict hφN) := fun x y h =>
      Subtype.ext (hb.1 (congrArg Subtype.val h))
    obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.1 hinj)
      ⟨φ u, partialTrace_monodromy_sub_mem hD hR hR' N N' hu huN' hhigh⟩
    exact hb.1 (congrArg Subtype.val hx : φ (x : V) = φ u) ▸ x.2
  by_contra hne
  have := hind.1
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : V)
  have hcomm' : ∀ a b : k, Commute (z - a • (1 : Module.End (LusztigSpecialisation D ζ) V))
      (z - b • 1) := fun a b => ((Commute.refl z).sub_right
        ((Commute.one_right z).smul_right b)).sub_left
    (((Commute.one_left _).smul_left a))
  have hc := (hcomm' _ _).isNilpotent_sub (key h₁) (key h₂)
  rw [sub_sub_sub_cancel_left, ← sub_smul] at hc
  obtain ⟨r, hr⟩ := hc
  have h0 := LinearMap.congr_fun hr x₀
  rw [smul_pow, one_pow, LinearMap.smul_apply, Module.End.one_apply, LinearMap.zero_apply] at h0
  exact pow_ne_zero r (sub_ne_zero.2 (Ne.symm hne)) ((smul_eq_zero.1 h0).resolve_right hx₀)

omit [Fintype I] in
/-- The highest weight of a layer of a Weyl filtration is maximal in it. -/
theorem isTopOfSubquotient_of_equiv (hD : D.IsFiniteType) (hV : IsTypeOne D ζ V)
    {N N' : Submodule (LusztigSpecialisation D ζ) V} {n : I → ℕ}
    (e : (↥N' ⧸ N.submoduleOf N') ≃ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n) :
    IsTopOfSubquotient D ζ V N N' fun i => (n i : ℤ) := by
  let φ : N' →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n :=
    e.toLinearMap ∘ₗ (N.submoduleOf N').mkQ
  have hφ : ∀ x : N', φ x = 0 ↔ (x : V) ∈ N := fun x => by
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.mkQ_apply,
      e.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
    exact Iff.rfl
  refine ⟨?_, fun δ hδ hδ0 x hx hxN' => ?_⟩
  · have : FiniteDimensional k N' :=
      Module.Finite.of_injective (N'.subtype.restrictScalars k) N'.injective_subtype
    obtain ⟨u, hu, hue⟩ := (hV.submodule N').exists_preimage φ
      (e.surjective.comp (Submodule.mkQ_surjective _))
      (weylVector_mem_weightSpace (D := D) (ζ := ζ) (n := n))
    exact ⟨u, (mem_weightSpace_submodule N').1 hu, u.2,
      fun h => weylVector_ne_zero D ζ n (hue ▸ (hφ u).2 h)⟩
  · refine (hφ ⟨x, hxN'⟩).1 (by_contra fun hne => hδ0 ?_)
    obtain ⟨-, -, hw⟩ := isGreatestWeight_weylModule (k := k) (ζ := ζ) (n := n) hD
    obtain ⟨e', he, hee⟩ := hw _ ((Submodule.ne_bot_iff _).2 ⟨_,
      map_mem_weightSpace φ ((mem_weightSpace_submodule N').2 hx), hne⟩)
    rw [add_assoc, ← map_add, eq_comm, add_eq_left] at hee
    exact le_antisymm (by
      rw [← hD.eq_zero_of_rootHom_eq_zero hee]
      exact le_add_of_nonneg_right he) hδ

/-- The linkage principle for an indecomposable module: maximal weights of two of its
subquotients are in one dot orbit of the affine Weyl group at the order of `ζ ^ g`. -/
theorem exists_affineWeyl_of_isIndecomposableModule (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) (hV : IsTypeOne D ζ V)
    (hind : IsIndecomposableModule (LusztigSpecialisation D ζ) V)
    (hmono : HasCommutingMonodromy D ζ s V word)
    {N₁ N₁' N₂ N₂' : Submodule (LusztigSpecialisation D ζ) V} {μ₁ μ₂ : I → ℤ}
    (h₁ : IsTopOfSubquotient D ζ V N₁ N₁' μ₁) (h₂ : IsTopOfSubquotient D ζ V N₂ N₂' μ₂) :
    ∃ a ∈ D.affineWeylGroup (orderOf (ζ ^ D.symmetriserGcd)),
      a (μ₁ + D.weylVector) = μ₂ + D.weylVector := by
  obtain ⟨u₁, hu₁, -, hn₁⟩ := h₁.1
  obtain ⟨u₂, hu₂, -, hn₂⟩ := h₂.1
  obtain ⟨c, hc⟩ := exists_sub_eq_rootHom_of_isIndecomposableModule hV hind
    ((Submodule.ne_bot_iff _).2 ⟨u₁, hu₁, fun h => hn₁ (h ▸ N₁.zero_mem)⟩)
    ((Submodule.ne_bot_iff _).2 ⟨u₂, hu₂, fun h => hn₂ (h ▸ N₂.zero_mem)⟩)
  exact exists_affineWeyl_of_weightedCharacterSum_eq hD hs (c := c) (by rw [← hc]; abel)
    (weightedCharacterSum_eq_of_isIndecomposableModule hD hind hmono h₁ h₂)

end Canon.LusztigSpecialisation

end
