import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.DeRham.PairingPerfect

/-!
# Differentials as functions on the first neighbourhood

Over an open where the differentials are the functions on the neighbourhood that vanish on the
diagonal, the pairing of a section with forms with values in a bundle is a linear map to the
differentials, and with derivatives it obeys the Leibniz rule.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.IsFormsMap`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.IsFormsMap.exists_pairingMap`,
  `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.IsFormsMap.pairingMap_derivativeApp_smul`.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.derivativeApp_eq_zero_of_formPairing`:
  horizontality over an affine open.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct KaehlerDifferential
open ClassicalLanglands hiding associatedBundle

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

open SatakeTheory.RankOne _root_.AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  (c : P.ConnectionAlongFst) {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
  {K : Type u} [CommRing K] {W : (X ⊗ S).left.Opens}

/-- An identification of the differentials over an open with the functions on the neighbourhood
that vanish on the diagonal. -/
structure IsFormsMap [Algebra K Γ((X ⊗ S).left, W)]
    (θ : Ω[Γ((X ⊗ S).left, W)⁄K] →+
      Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ W)) : Prop where
  /-- It is injective. -/
  injective : Function.Injective θ
  /-- Its values vanish on the diagonal. -/
  appLE_diag : ∀ ω, (firstDiag X ▷ S).left.appLE _ W (le_firstDiag_preimage W) (θ ω) = 0
  /-- Every function vanishing on the diagonal is a value. -/
  exists_eq : ∀ x, (firstDiag X ▷ S).left.appLE _ W (le_firstDiag_preimage W) x = 0 → ∃ ω, θ ω = x
  /-- The values multiply to zero. -/
  mul_eq_zero : ∀ ω ω', θ ω * θ ω' = 0
  /-- It is semilinear along the first projection. -/
  smul_eq : ∀ b ω, θ (b • ω) = (firstFst X ▷ S).left.appLE W _ le_rfl b * θ ω
  /-- A differential goes to the difference of the inverse images. -/
  D_eq : ∀ b, θ (D K Γ((X ⊗ S).left, W) b) =
    (firstSnd X ▷ S).left.appLE W _ (preimage_firstSnd_whisker W) b -
      (firstFst X ▷ S).left.appLE W _ le_rfl b

variable [Algebra K Γ((X ⊗ S).left, W)]
  {θ : Ω[Γ((X ⊗ S).left, W)⁄K] →+ Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ W)}

omit c in
/-- The identifications commute with restriction. -/
theorem IsFormsMap.map_res (hθ : IsFormsMap θ) {W' : (X ⊗ S).left.Opens} (h : W' ≤ W)
    [Algebra K Γ((X ⊗ S).left, W')] [Algebra Γ((X ⊗ S).left, W) Γ((X ⊗ S).left, W')]
    [IsScalarTower K Γ((X ⊗ S).left, W) Γ((X ⊗ S).left, W')]
    (hres : ∀ a, algebraMap Γ((X ⊗ S).left, W) Γ((X ⊗ S).left, W') a =
      (X ⊗ S).left.presheaf.map (homOfLE h).op a)
    {θ' : Ω[Γ((X ⊗ S).left, W')⁄K] →+ Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ W')}
    (hθ' : IsFormsMap θ') (ω : Ω[Γ((X ⊗ S).left, W)⁄K]) :
    θ' (KaehlerDifferential.map K K Γ((X ⊗ S).left, W) Γ((X ⊗ S).left, W') ω) =
      (firstOver X ⊗ S).left.presheaf.map
        (homOfLE ((firstFst X ▷ S).left.preimage_mono h)).op (θ ω) := by
  induction (span_range_derivation K Γ((X ⊗ S).left, W) ▸ Submodule.mem_top :
    ω ∈ Submodule.span Γ((X ⊗ S).left, W) (Set.range (D K Γ((X ⊗ S).left, W))))
    using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    rw [KaehlerDifferential.map_D, hθ'.D_eq, hθ.D_eq, hres, map_sub]
    simp only [← CategoryTheory.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx =>
    rw [LinearMap.map_smul, ← algebraMap_smul Γ((X ⊗ S).left, W') a, hθ'.smul_eq, hx, hθ.smul_eq,
      map_mul, hres, appLE_map_base h a]
    refine congrArg (· * _) ?_
    rw [← CategoryTheory.comp_apply, Scheme.Hom.appLE_map]

omit c in
/-- The pairing with a section is a linear map to the differentials. -/
theorem IsFormsMap.exists_pairingMap (hθ : IsFormsMap θ) (s' : Γ(P.associatedBundle V', W)) :
    ∃ ψ : Γ(formsModule P V, W) →ₗ[Γ((X ⊗ S).left, W)] Ω[Γ((X ⊗ S).left, W)⁄K],
      ∀ m, θ (ψ m) = formPairing B hB W s' m := by
  choose ψ hψ using fun m => hθ.exists_eq _ (appLE_formPairing B hB (le_firstDiag_preimage W) s' m)
  refine ⟨{ toFun := ψ
            map_add' := fun a b => hθ.injective (by rw [map_add, hψ, hψ, hψ, map_add])
            map_smul' := fun a m => hθ.injective ?_ }, hψ⟩
  rw [RingHom.id_apply, hθ.smul_eq, hψ, hψ, formPairing_smul_right]

variable {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A)

/-- **The Leibniz rule of the pairing with derivatives.** -/
theorem IsFormsMap.pairingMap_derivativeApp_smul (hθ : IsFormsMap θ)
    {s' : Γ(P.associatedBundle V', W)}
    {ψ : Γ(formsModule P V, W) →ₗ[Γ((X ⊗ S).left, W)] Ω[Γ((X ⊗ S).left, W)⁄K]}
    (hψ : ∀ m, θ (ψ m) = formPairing B hB W s' m) (a : Γ((X ⊗ S).left, W))
    (e : Γ(P.associatedBundle V, W)) :
    ψ (c.derivativeApp sA V W (a • e)) = a • ψ (c.derivativeApp sA V W e) +
      P.bundlePairing B hB W s' e • D K Γ((X ⊗ S).left, W) a := by
  refine hθ.injective ?_
  have h0 := hθ.mul_eq_zero (D K Γ((X ⊗ S).left, W) a) (ψ (c.derivativeApp sA V W e))
  have he := (hψ (c.derivativeApp sA V W e)).trans (c.formPairing_derivativeApp B hB sA s' e)
  have hT := congrArg ((P.pullback (firstFst X ▷ S)).bundlePairing B hB _
    (SchemeTorsor.pullSection (MapOver.ofPullback P (firstFst X ▷ S)) V' s'))
    (c.transportSection_smul V a e)
  rw [LinearMap.map_smul, smul_eq_mul] at hT
  have hσ := congrArg ((firstFst X ▷ S).left.appLE W _ le_rfl)
    (((P.bundlePairing B hB W) s').map_smul a e)
  rw [smul_eq_mul, map_mul] at hσ
  rw [hθ.D_eq, he] at h0
  rw [map_add, hθ.smul_eq, hθ.smul_eq, he, hθ.D_eq, hψ, formPairing_derivativeApp, hT, hσ]
  linear_combination h0

omit [IsSeparated X.hom] in
/-- A multiple of a section paired with zero is paired with zero. -/
theorem eq_zero_of_smul_pairing {Y : Over (Spec (CommRingCat.of k))}
    {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
    {U : Y.left.Opens} (z : Γ(Q.associatedBundle V', U)) (a : Γ(Y.left, U)) (ha : IsUnit a)
    (s : Γ(Q.associatedBundle V, U)) (h : Q.bundlePairing B hB U z (a • s) = 0) :
    Q.bundlePairing B hB U z s = 0 := by
  rw [map_smul, smul_eq_mul] at h
  exact ha.mul_right_eq_zero.1 h

omit [Algebra K Γ((X ⊗ S).left, W)] in
include hB in
/-- **Over an affine open a section is horizontal if it pairs with derivatives to exact
forms.** -/
theorem derivativeApp_eq_zero_of_formPairing (hperf : Function.Bijective B)
    (hW : IsAffineOpen W) {s' : Γ(P.associatedBundle V', W)}
    (h : ∀ e, formPairing B hB W s' (c.derivativeApp sA V W e) =
      (firstSnd X ▷ S).left.appLE W _ (preimage_firstSnd_whisker W)
          (P.bundlePairing B hB W s' e) -
        (firstFst X ▷ S).left.appLE W _ le_rfl (P.bundlePairing B hB W s' e)) :
    c.derivativeApp sA V' W s' = 0 := by
  rw [derivativeApp_eq_zero_iff, ← sub_eq_zero]
  set Q := P.pullback (firstFst X ▷ S)
  set z := c.transportSection V' s' -
    SchemeTorsor.pullSection (MapOver.ofPullback P (firstFst X ▷ S)) V' s'
  have hz : ∀ e, Q.bundlePairing B hB _ z (c.transportSection V e) = 0 := fun e => by
    have he := h e
    rw [formPairing_derivativeApp] at he
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact (c.bundlePairing_transportSection B hB s' e).trans (sub_left_inj.1 he).symm
  have : (P.associatedBundle V).IsQuasicoherent :=
    P.isTorsorAction.isQuasicoherent_associatedBundle V
  choose U e hxU he using fun x : W => P.exists_spanning V x.1
  choose f hfU hxf using fun x : W => hW.exists_basicOpen_le (V := U x) ⟨x.1, hxU x⟩ x.2
  refine TopCat.Sheaf.eq_of_locally_eq'
    (⟨(Q.associatedBundle V').presheaf, (Q.associatedBundle V').isSheaf⟩ :
      TopCat.Sheaf Ab.{u} (firstOver X ⊗ S).left.toTopCat)
    (fun x => (firstFst X ▷ S).left ⁻¹ᵁ (X ⊗ S).left.basicOpen (f x)) _
    (fun x => homOfLE ((firstFst X ▷ S).left.preimage_mono ((X ⊗ S).left.basicOpen_le _)))
    (fun y hy => Opens.mem_iSup.2 ⟨⟨_, hy⟩, hxf ⟨_, hy⟩⟩) z 0 fun x => ?_
  refine Eq.trans (eq_zero_of_bundlePairing_eq_zero B hB hperf
    ((span_bundleComparison c.transport ((he x).res (hfU x))).res
      (preimage_firstSnd_whisker _)) fun i => ?_) (map_zero _).symm
  have hle := (X ⊗ S).left.basicOpen_le (f x)
  obtain ⟨n, t, ht⟩ := (Scheme.Modules.isLocalizingOn_of_isAffineOpen
    (M := P.associatedBundle V) hW).exists_lift (f x)
      ((P.associatedBundle V).presheaf.map (homOfLE (hfU x)).op (e x i))
  refine eq_zero_of_smul_pairing B hB _ _ ((((X ⊗ S).left.toRingedSpace.isUnit_res_basicOpen
    (f x)).pow n).map ((firstSnd X ▷ S).left.appLE ((X ⊗ S).left.basicOpen (f x)) _
      (preimage_firstSnd_whisker _)).hom) _ ?_
  refine Eq.trans ?_ (((bundlePairing_map Q B hB ((firstFst X ▷ S).left.preimage_mono hle) z
    (c.transportSection V t)).symm.trans ((congrArg _ (hz t)).trans (map_zero _))))
  refine congrArg (Q.bundlePairing B hB _ _) ?_
  refine (c.transportSection_smul V ((X ⊗ S).left.presheaf.map (homOfLE hle).op (f x) ^ n)
    _).symm.trans ?_
  refine (congrArg (c.transportSection V) ht.symm).trans ?_
  exact c.transportSection_map V hle t

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

end
