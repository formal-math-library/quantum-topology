import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.DeRham.FormsMap

/-!
# Pairings with forms on a chart and on an open of it

Let `W'` be the locus where a function on an affine open `W` is invertible, and let the
differentials of `W` inject into those of `W'`.  A section on `W` is determined by its pairing
with the forms of `W'`, a pairing carrying the forms of `W` to differentials of `W` comes from a
section on `W`, and horizontality on `W'` gives horizontality on `W`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.IsFormsMap.pairingMap_map`.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.IsFormsMap.exists_section_extension`.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.IsFormsMap.derivativeApp_eq_zero_of_res`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct KaehlerDifferential
open ClassicalLanglands hiding associatedBundle

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

open SatakeTheory.RankOne

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  (c : P.ConnectionAlongFst) {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
  {K : Type u} [CommRing K] {W W' : (X ⊗ S).left.Opens}
  [Algebra K Γ((X ⊗ S).left, W)] [Algebra K Γ((X ⊗ S).left, W')]
  [Algebra Γ((X ⊗ S).left, W) Γ((X ⊗ S).left, W')]
  [IsScalarTower K Γ((X ⊗ S).left, W) Γ((X ⊗ S).left, W')]
  {θ : Ω[Γ((X ⊗ S).left, W)⁄K] →+ Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ W)}
  {θ' : Ω[Γ((X ⊗ S).left, W')⁄K] →+ Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ W')}
  (h : W' ≤ W)
  (hres : ∀ a, algebraMap Γ((X ⊗ S).left, W) Γ((X ⊗ S).left, W') a =
    (X ⊗ S).left.presheaf.map (homOfLE h).op a)

include hres in
omit c in
/-- The pairing maps of a section commute with restriction. -/
theorem IsFormsMap.pairingMap_map (hθ : IsFormsMap θ) (hθ' : IsFormsMap θ')
    {s : Γ(P.associatedBundle V', W)}
    {ψ : Γ(formsModule P V, W) →ₗ[Γ((X ⊗ S).left, W)] Ω[Γ((X ⊗ S).left, W)⁄K]}
    (hψ : ∀ m, θ (ψ m) = formPairing B hB W s m)
    {ψ' : Γ(formsModule P V, W') →ₗ[Γ((X ⊗ S).left, W')] Ω[Γ((X ⊗ S).left, W')⁄K]}
    (hψ' : ∀ m, θ' (ψ' m) =
      formPairing B hB W' ((P.associatedBundle V').presheaf.map (homOfLE h).op s) m)
    (m : Γ(formsModule P V, W)) :
    ψ' ((formsModule P V).presheaf.map (homOfLE h).op m) =
      KaehlerDifferential.map K K Γ((X ⊗ S).left, W) Γ((X ⊗ S).left, W') (ψ m) := by
  refine hθ'.injective ?_
  rw [hθ.map_res h hres hθ', hψ, hψ', formPairing_map]

include hres in
omit c in
/-- A section is zero if the pairing map of its restriction is. -/
theorem IsFormsMap.eq_zero_of_pairingMap_eq_zero (hθ : IsFormsMap θ) (hθ' : IsFormsMap θ')
    (hperf : Function.Bijective B) (hgood : HasFormFrames P V) (hW : IsAffineOpen W)
    (hinj : Function.Injective
      (KaehlerDifferential.map K K Γ((X ⊗ S).left, W) Γ((X ⊗ S).left, W')))
    {s : Γ(P.associatedBundle V', W)}
    {ψ' : Γ(formsModule P V, W') →ₗ[Γ((X ⊗ S).left, W')] Ω[Γ((X ⊗ S).left, W')⁄K]}
    (hψ' : ∀ m, θ' (ψ' m) =
      formPairing B hB W' ((P.associatedBundle V').presheaf.map (homOfLE h).op s) m)
    (h0 : ∀ m, ψ' m = 0) : s = 0 := by
  obtain ⟨ψ, hψ⟩ := hθ.exists_pairingMap B hB s
  refine eq_zero_of_formPairing_eq_zero B hB hperf hgood hW fun m => ?_
  have hm := hθ.pairingMap_map B hB h hres hθ' hψ hψ' m
  rw [h0, eq_comm, map_eq_zero_iff _ hinj] at hm
  rw [← hψ, hm, map_zero]

include hres in
omit c in
/-- **A pairing carrying the forms of a chart to its differentials comes from the chart.** -/
theorem IsFormsMap.exists_section_extension (hθ : IsFormsMap θ) (hθ' : IsFormsMap θ')
    (hperf : Function.Bijective B) (hgood : HasFormFrames P V) (hW : IsAffineOpen W)
    (hinj : Function.Injective
      (KaehlerDifferential.map K K Γ((X ⊗ S).left, W) Γ((X ⊗ S).left, W'))) (f : Γ((X ⊗ S).left, W))
    (hf : W' = (X ⊗ S).left.basicOpen f)
    (s' : Γ(P.associatedBundle V', W'))
    {ψ' : Γ(formsModule P V, W') →ₗ[Γ((X ⊗ S).left, W')] Ω[Γ((X ⊗ S).left, W')⁄K]}
    (hψ' : ∀ m, θ' (ψ' m) = formPairing B hB W' s' m)
    (hmem : ∀ m, ψ' ((formsModule P V).presheaf.map (homOfLE h).op m) ∈
      Set.range (KaehlerDifferential.map K K Γ((X ⊗ S).left, W) Γ((X ⊗ S).left, W'))) :
    ∃ s : Γ(P.associatedBundle V', W),
      (P.associatedBundle V').presheaf.map (homOfLE h).op s = s' := by
  choose ω hω using hmem
  let ψ : Γ(formsModule P V, W) →ₗ[Γ((X ⊗ S).left, W)] Ω[Γ((X ⊗ S).left, W)⁄K] :=
    { toFun := ω
      map_add' := fun a b => hinj (by rw [hω, map_add, map_add, map_add, hω, hω])
      map_smul' := fun a m => hinj (by
        rw [hω, RingHom.id_apply, LinearMap.map_smul, hω]
        exact ((congrArg ψ' ((formsModule P V).map_smul (homOfLE h) a m)).trans
          (ψ'.map_smul _ _)).trans ((congrArg (· • _) (hres a).symm).trans
            (algebraMap_smul Γ((X ⊗ S).left, W') a _))) }
  obtain ⟨s, hs⟩ := exists_formPairing_eq B hB hperf hgood hW (θ.comp ψ.toAddMonoidHom)
    (fun a m => (congrArg θ (ψ.map_smul a m)).trans (hθ.smul_eq _ _)) fun m => hθ.appLE_diag _
  refine ⟨s, sub_eq_zero.1 ?_⟩
  subst hf
  have := isQuasicoherent_formsModule B hB hgood
  refine eq_zero_of_formPairing_eq_zero B hB hperf hgood (hW.basicOpen f) fun y => ?_
  have := (formsModule P V).isLocalizedModule_resBasicOpen f hW
  obtain ⟨⟨m, _, n, rfl⟩, hm⟩ := IsLocalizedModule.surj (Submonoid.powers f)
    ((formsModule P V).resBasicOpen f) y
  refine ((isUnit_appLE_basicOpen f).pow n).mul_right_eq_zero.1 ?_
  rw [map_sub, AddMonoidHom.sub_apply, mul_sub, sub_eq_zero, ← map_pow]
  have hsm : ∀ u, (firstFst X ▷ S).left.appLE W
      ((firstFst X ▷ S).left ⁻¹ᵁ (X ⊗ S).left.basicOpen f)
      ((firstFst X ▷ S).left.preimage_mono ((X ⊗ S).left.basicOpen_le f)) (f ^ n) *
        formPairing B hB _ u y = formPairing B hB _ u
          ((formsModule P V).presheaf.map (homOfLE ((X ⊗ S).left.basicOpen_le f)).op m) :=
    fun u => by
      refine Eq.trans ?_ (congrArg (formPairing B hB _ u) hm)
      refine Eq.trans ?_ (formPairing_smul_right B hB _ u y).symm
      exact congrArg (· * _) (appLE_map_base _ _).symm
  rw [hsm, hsm, ← formPairing_map, hs, ← hψ', ← hω m]
  exact (hθ.map_res h hres hθ' _).symm

variable {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A)

/-- The derivative commutes with restriction. -/
theorem derivativeApp_map {U U' : (X ⊗ S).left.Opens} (hU : U' ≤ U)
    (e : Γ(P.associatedBundle V, U)) :
    c.derivativeApp sA V U' ((P.associatedBundle V).presheaf.map (homOfLE hU).op e) =
      (formsModule P V).presheaf.map (homOfLE hU).op (c.derivativeApp sA V U e) :=
  ConcreteCategory.congr_hom ((c.derivative sA V).hom.naturality (homOfLE hU).op) e

include hres hB in
/-- **Horizontality spreads to the chart.** -/
theorem IsFormsMap.derivativeApp_eq_zero_of_res (hθ : IsFormsMap θ) (hθ' : IsFormsMap θ')
    (hperf : Function.Bijective B) (hW : IsAffineOpen W) (hinj : Function.Injective
      (KaehlerDifferential.map K K Γ((X ⊗ S).left, W) Γ((X ⊗ S).left, W')))
    {s : Γ(P.associatedBundle V', W)}
    (hs : c.derivativeApp sA V' W' ((P.associatedBundle V').presheaf.map (homOfLE h).op s) = 0) :
    c.derivativeApp sA V' W s = 0 := by
  obtain ⟨ψ, hψ⟩ := hθ.exists_pairingMap B hB s
  refine c.derivativeApp_eq_zero_of_formPairing B hB sA hperf hW fun e => ?_
  rw [← hψ, ← hθ.D_eq]
  refine congrArg θ (hinj (hθ'.injective ?_))
  rw [hθ.map_res h hres hθ', hψ, formPairing_map, ← c.derivativeApp_map sA,
    c.formPairing_derivative B hB sA hs, KaehlerDifferential.map_D, hθ'.D_eq, hres,
    bundlePairing_map]

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

end
