/-
The right unitor of sectors, by the unit isomorphism of Connes fusion.
-/
import Canon.Lemmas.Supplements.ConformalNets.LeftUnitor.Construction
import Canon.Lemmas.Supplements.ConformalNets.RightUnitor

/-!
# The right unitor of sectors

The right unitor of a net is an isomorphism of `H ⊠ H₀(id)` with `H`, for every sector `H` on which
the net acts from the right. It is made as the left one. We show that it is the right quasi-identity
of every sector.

## Main definitions

* `Supplements.ConformalNets.IsRightUnitor`: the right unitor along a collapse of the gap.

## Main results

* `Supplements.ConformalNets.isRightUnitor_iff`: it consists of the right quasi-identities.
* `Supplements.ConformalNets.existsUnique_isRightUnitor`: there is exactly one.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra FieldTheoryResults FieldTheoryResults.ConformalNets
open AdditionalLemmas.ConformalNets FurtherTheory.ConformalNets
open BiInterval (standard isUpper_standard)

noncomputable section

namespace Supplements.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable (O : FieldTheoryResults.ConformalNets.Operations) (Φ : ℝ → ℝ) {A B : FiniteNet} {D E : Defect A B}

/-- `Υ` is the right unitor of the sectors on which the net `B` acts from the right, for the right
collapse `Φ` of the gap. It is the mirror image of the left unitor. A canonical unitary `U` reads
the vacuum sector `H₀(id)` as the standard space of the algebra over which it is fused. The unit
isomorphism of Connes fusion carries `ξ ⊠ U w` in `H ⊠ H₀(id)` to `ξ w`. Then an element `μ` of the
net on a black interval acts on `H`. On the vacuum sector of `B` it is a canonical unitary, the one
for which `Υ` becomes linear there when the actions above and below are twisted along `Φ`.

See more: bdh-conformal-nets-iv p.26
See more: standard notion (Bartels, Douglas and Henriques, Conformal nets III, Definition 6.20)
Convention: `U` and `μ` are any with these properties; `Υ` does not depend on them (`existsUnique_isRightUnitor`). -/
def IsRightUnitor (Υ : ∀ ⦃A : FiniteNet⦄ ⦃D E : Defect A B⦄ (H : DefectSector D E),
    (O.whiskerRight H (Defect.identity B)).sector.space ≃ₗᵢ[ℂ] H.sector.space) : Prop :=
  Sector.IsRightCollapse Φ ∧
    (∃ σ, IsRightCollapseIso O Φ (Defect.identity B) σ ∧
      IsTwistedMap σ σ (Υ (O.vacuum (Defect.identity B)))) ∧
    ∃ (U : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space) (J : Interval)
      (hJ : J.IsBlack) (μ : (B.net.alg J).Elements) (ρ : _),
      (IsTurnedVacuum O U ∧ ∀ n w, U ((O.middle B).rep n w) =
        (O.vacuum (Defect.identity B)).sector.secondBimodule.left n (U w)) ∧
      IsVacuumMap (X := (O.vacuum (Defect.identity B)).sector.toBimodule)
        (X' := (O.vacuum (Defect.identity B)).sector.toBimodule) ρ (O.vacuumIso (Defect.identity B))
        (O.vacuumIso (Defect.identity B)) ((O.vacuum (Defect.identity B)).sector.black J hJ μ) ∧
      ∀ {A : FiniteNet} {D E : Defect A B} (H : DefectSector D E)
        (ξ : (O.middle B).boundedVectors H.sector.firstBimodule) w,
        Υ H ((O.rightFusion H _).iso ((O.rightFusion H _).product.tmul ξ (U w))) =
          H.sector.black J hJ μ (ξ.1 w)

variable {O Φ}

/-- Two elements of black intervals that act alike on the vacuum sector of the net do so on every
sector. -/
theorem black_eq_of_vacuum {J J' : Interval} (hJ : J.IsBlack) (hJ' : J'.IsBlack)
    {x : (B.net.alg J).Elements} {y : (B.net.alg J').Elements}
    (h : ∀ v, (O.vacuum (Defect.identity B)).sector.black J hJ x v =
      (O.vacuum (Defect.identity B)).sector.black J' hJ' y v) (H : DefectSector D E) :
    H.sector.black J hJ x = H.sector.black J' hJ' y := by
  let L : Interval := ⟨min J.lo J'.lo, max J.hi J'.hi,
    (min_le_left _ _).trans_lt (J.lt.trans_le (le_max_left _ _))⟩
  have hL : L.IsBlack := ⟨lt_min hJ.1 hJ'.1, max_lt hJ.2 hJ'.2⟩
  have e := fun {A : FiniteNet} {D E : Defect A B} (H : DefectSector D E) =>
    (H.sector.black_incl hJ hL (min_le_left _ _) (le_max_left _ _) x)
  have e' := fun {A : FiniteNet} {D E : Defect A B} (H : DefectSector D E) =>
    (H.sector.black_incl hJ' hL (min_le_right _ _) (le_max_right _ _) y)
  rw [← e H, ← e' H]
  congr 1
  exact eq_of_black (O := O) hL (ContinuousLinearMap.ext fun v => by rw [e, e', h])

/-- The right quasi-identity of the vacuum sector carries the products of positive vectors into the
cone. -/
theorem rightQuasiIdentity_mem_cone {q}
    (h : IsRightQuasiIdentity O Φ (O.vacuum (Defect.identity B)) q) {R}
    (hR : IsQuarterRotation (O.middle B) (O.standard (Defect.identity B)) R)
    {z} (hz : z ∈ positiveTensors R (O.vacuumIso (Defect.identity B))
      (O.vacuumIso (Defect.identity B)) (O.rightFusion (O.vacuum (Defect.identity B)) _).product) :
    (O.vacuumIso (Defect.identity B)).symm (q ((O.rightFusion _ _).iso z)) ∈
      (O.standard (Defect.identity B)).cone := by
  obtain ⟨ξ, η, hξ, hη, rfl⟩ := hz
  let Ω := vacuumFusion O
  have hid : CommutesSecond (O.vacuum (Defect.identity B)).sector
    (O.vacuum (Defect.identity B)).sector (ContinuousLinearMap.id ℂ _) := fun _ => rfl
  obtain ⟨σ, c, hσ, hc, I, hI, hq⟩ := exists_right_natural h Ω
  have e : (q : _ →L[ℂ] (O.vacuum (Defect.identity B)).sector.space) =
      c ∘L (Ω.hom (Defect.identity B) (Defect.identity B)).toCLM :=
    hq (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
      (isFusedMap_of_isPairMap (commutesFirst_id _) hid (isPairMap_id _))
  obtain ⟨W, hW, hcW⟩ := hc.exists_isCanonicalUnitary
  have h₁ : q ((O.rightFusion _ _).iso ((O.rightFusion _ _).product.tmul ξ η)) =
      O.vacuumIso _ (W ((O.vacuumIso _).symm
        ((Ω.hom (Defect.identity B) (Defect.identity B)).toCLM ((O.rightFusion _ _).iso
          ((O.rightFusion _ _).product.tmul ξ η))))) :=
    (DFunLike.congr_fun e _).trans ((congrArg c ((O.vacuumIso _).apply_symm_apply _).symm).trans
      (hcW _))
  rw [h₁, LinearIsometryEquiv.symm_apply_apply]
  exact (hW.2 _).1 ((Ω.isPositiveUnitary _ _).2.2 R ξ η hR hξ hη)

/-- **The right unitor consists of the right quasi-identities** of all sectors. -/
theorem isRightUnitor_iff {Υ : ∀ ⦃A : FiniteNet⦄ ⦃D E : Defect A B⦄ (H : DefectSector D E),
      (O.whiskerRight H (Defect.identity B)).sector.space ≃ₗᵢ[ℂ] H.sector.space} :
    IsRightUnitor O Φ Υ ↔ ∀ {A : FiniteNet} {D E : Defect A B} (H : DefectSector D E),
      IsRightQuasiIdentity O Φ H (Υ H) := by
  let K := O.vacuum (Defect.identity B)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hΦ, ⟨σ, hσ, hΥσ⟩, U, J, hJ, μ, ρ, ⟨hUt, hU⟩, hμ, hΥ⟩ := h
    obtain ⟨J₀, hJ₀, x, -, hx⟩ := exists_isRightQuasiIdentity_black O hΦ hU
    obtain ⟨p, hp, hpx⟩ := hx K
    obtain ⟨R, hR, -, hRU⟩ := exists_isPositiveVector hUt
    obtain ⟨W, hW, hμW⟩ := hμ.exists_isCanonicalUnitary
    obtain ⟨-, -, -, hd, -⟩ := Operations.exists_turnedPresentation (Defect.identity B)
      (Defect.identity B) hR (O.rightFusion K _).product
    -- on the vacuum sector both are positive
    obtain rfl : p = Υ K := by
      obtain ⟨-, ⟨σ', τ', hσ', hτ', hpσ⟩, -⟩ := id hp
      obtain rfl := hσ.unique hσ'
      obtain rfl := hσ.unique hτ'
      refine eq_of_mem_cone hσ.1.2 hpσ hΥσ (dense_span_image (O.rightFusion K _).iso hd) ?_
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨rightQuasiIdentity_mem_cone hp hR hz, ?_⟩
      obtain ⟨ξ, η, hξ, hη, rfl⟩ := hz
      obtain ⟨w, rfl⟩ := U.surjective η
      have hk : (O.vacuumIso _).symm (ξ.1 w) ∈ (O.standard (Defect.identity B)).cone := by
        have h := IsConeMap.mem_cone (S := O.standard (Defect.identity B)) hξ ((hRU w).1 hη)
        exact (congrArg (fun v => (O.vacuumIso _).symm (ξ.1 v) ∈ (O.standard _).cone)
          (R.symm_apply_apply w)).mp h
      have h := (hΥ K ξ w).trans ((congrArg _ ((O.vacuumIso _).apply_symm_apply _).symm).trans
        (hμW ((O.vacuumIso _).symm (ξ.1 w))))
      exact (congrArg (· ∈ (O.standard _).cone) ((congrArg (O.vacuumIso _).symm h).trans
        ((O.vacuumIso _).symm_apply_apply _))).mpr ((hW.2 _).1 hk)
    intro A D E H
    obtain ⟨q, hq, hqx⟩ := hx H
    obtain rfl : q = Υ H := by
      have h := black_eq_of_vacuum (O := O) hJ₀ hJ (DFunLike.congr_fun
        (StandardForm.ext_boundedRange (T := O.middle B) (X := K.sector.firstBimodule)
          fun ξ w => (hpx ξ w).symm.trans (hΥ K ξ w))) H
      refine LinearIsometryEquiv.ext fun v => DFunLike.congr_fun ((O.rightFusion H _).ext_tmul
        (P := (q : _ →L[ℂ] H.sector.space)) (Q := (Υ H : _ →L[ℂ] H.sector.space)) fun ξ η => ?_) v
      obtain ⟨w, rfl⟩ := U.surjective η
      exact (hqx ξ w).trans ((congrArg (fun T : H.sector.space →L[ℂ] H.sector.space => T (ξ.1 w))
        h).trans (hΥ H ξ w).symm)
    exact hq
  · obtain ⟨hΦ, ⟨σ, τ, hσ, hτ, hΥσ⟩, U, K₀, j, m, ⟨hUt, hU⟩, hm, hΥ⟩ := id (h K)
    obtain rfl := hσ.unique hτ
    obtain ⟨J₀, hJ₀, x, -, hx⟩ := exists_isRightQuasiIdentity_black O hΦ hU
    obtain ⟨J, hJ, μ, -, -, hμ⟩ := exists_black j hm
    have hm' : (Defect.identity B).net.black j m ∈
        unitary ((Defect.identity B).net.alg standard).Elements :=
      mem_unitary_of_isOrientedHom ((Defect.identity B).net.black_oriented j) hm
    obtain ⟨ρ, hρ, hmρ⟩ := exists_conj hm'
    obtain ⟨V, hV, hVm⟩ := exists_isCanonicalUnitary_moved
      (isCanonicalUnitary_id (O.standard (Defect.identity B))) hm' hmρ
    have hK := O.isBimoduleUnitary_vacuumIso (Defect.identity B)
    refine ⟨hΦ, ⟨σ, hσ, hΥσ⟩, U, J, hJ, μ, ρ, ⟨hUt, hU⟩, ⟨hρ, hK, hK, V, hV, fun v => ?_⟩,
      fun {A D E} H ξ w => ?_⟩
    · refine (hμ K _).symm.trans ?_
      rw [hVm]
      refine Eq.trans ?_ (hK.1 _ _).symm
      refine congrArg (K.sector.upper _ isUpper_standard ((Defect.identity B).net.black j m)) ?_
      refine Eq.trans ?_ (hK.2 _ _).symm
      exact congrArg (fun y => (K.sector.toBimodule.right y).unop (O.vacuumIso _ v))
        (((Defect.identity B).net.black_oriented j).map_star m)
    · obtain ⟨p, hp, hpx⟩ := hx K
      obtain rfl := hp.unique (h K)
      obtain ⟨q, hq, hqx⟩ := hx H
      obtain rfl := hq.unique (h H)
      refine (hqx ξ w).trans (congrArg (fun T : H.sector.space →L[ℂ] H.sector.space => T (ξ.1 w))
        (black_eq_of_vacuum (O := O) hJ₀ hJ (DFunLike.congr_fun (StandardForm.ext_boundedRange
          (T := O.middle B) (X := K.sector.firstBimodule) fun ξ w => ?_)) H))
      exact (hpx ξ w).symm.trans ((hΥ ξ w).trans (hμ K _))

/-- **There is exactly one right unitor** along a right collapse. -/
theorem existsUnique_isRightUnitor (O : FieldTheoryResults.ConformalNets.Operations)
    (hΦ : Sector.IsRightCollapse Φ) (B : FiniteNet) :
    ∃! Υ : ∀ ⦃A : FiniteNet⦄ ⦃D E : Defect A B⦄ (H : DefectSector D E),
      (O.whiskerRight H (Defect.identity B)).sector.space ≃ₗᵢ[ℂ] H.sector.space,
        IsRightUnitor O Φ Υ := by
  obtain ⟨U, hU⟩ := exists_vacuum_unitary O B
  obtain ⟨J, hJ, x, -, hx⟩ := exists_isRightQuasiIdentity_black O hΦ hU
  choose Υ hΥ using fun (A : FiniteNet) (D E : Defect A B) (H : DefectSector D E) => hx H
  refine ⟨fun A D E H => Υ A D E H, isRightUnitor_iff.2 fun H => (hΥ _ _ _ H).1, fun Ψ h => ?_⟩
  funext A D E H
  exact (isRightUnitor_iff.1 h H).unique (hΥ A D E H).1

end Supplements.ConformalNets

end
