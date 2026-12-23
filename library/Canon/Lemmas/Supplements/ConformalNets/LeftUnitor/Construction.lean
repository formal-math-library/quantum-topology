/-
The left unitor of sectors, by the unit isomorphism of Connes fusion.
-/
import Canon.Lemmas.Supplements.ConformalNets.LeftUnitor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.CanonicalCells

/-!
# The left unitor of sectors

The left unitor of a net is an isomorphism of `H₀(id) ⊠ H` with `H`, for every sector `H` on which
the net acts from the left. The vacuum sector is read as the standard space over which it is fused,
the unit isomorphism of Connes fusion is applied, and a canonical unitary of the vacuum sector that
lies in the net closes the gap between the two defect points. We show that it is the left
quasi-identity of every sector.

## Main definitions

* `Supplements.ConformalNets.IsLeftUnitor`: the left unitor along a collapse of the gap.

## Main results

* `Supplements.ConformalNets.isLeftUnitor_iff`: it consists of the left quasi-identities.
* `Supplements.ConformalNets.existsUnique_isLeftUnitor`: there is exactly one.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra FieldTheoryResults FieldTheoryResults.ConformalNets
open AdditionalLemmas.ConformalNets FurtherTheory.ConformalNets
open BiInterval (standard isUpper_standard)

noncomputable section

namespace Supplements.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable (O : FieldTheoryResults.ConformalNets.Operations) (Φ : ℝ → ℝ) {A B : FiniteNet} {D E : Defect A B}

/-- `Υ` is the left unitor `Υ̂^l` of the sectors on which the net `A` acts from the left, for the
collapse `Φ` of the gap. It is made in three steps. A canonical unitary `U` reads the vacuum sector
`H₀(id)` as the standard space of the algebra over which it is fused. The unit isomorphism of Connes
fusion carries `U ⊠ η` in `H₀(id) ⊠ H` to `η`. Then an element `μ` of the net on a white interval
acts on `H`. On the vacuum sector of `A` it is a canonical unitary, the one for which `Υ` becomes
linear there when the actions above and below are twisted along `Φ`.

See more: bdh-conformal-nets-iv p.25
See more: standard notion (Bartels, Douglas and Henriques, Conformal nets III, Definition 6.20)
Convention: `U` and `μ` are any with these properties; `Υ` does not depend on them (`existsUnique_isLeftUnitor`). -/
def IsLeftUnitor (Υ : ∀ ⦃B : FiniteNet⦄ ⦃D E : Defect A B⦄ (H : DefectSector D E),
    (O.whiskerLeft (Defect.identity A) H).sector.space ≃ₗᵢ[ℂ] H.sector.space) : Prop :=
  Sector.IsLeftCollapse Φ ∧
    (∃ σ, IsLeftCollapseIso O Φ (Defect.identity A) σ ∧
      IsTwistedMap σ σ (Υ (O.vacuum (Defect.identity A)))) ∧
    ∃ (U : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space) (J : Interval)
      (hJ : J.IsWhite) (μ : (A.net.alg J).Elements) (ρ : _),
      (IsTurnedVacuum O U ∧ ∀ y w, U (((O.middle A).right y).unop w) =
        ((O.vacuum (Defect.identity A)).sector.firstBimodule.right y).unop (U w)) ∧
      IsVacuumMap (X := (O.vacuum (Defect.identity A)).sector.toBimodule)
        (X' := (O.vacuum (Defect.identity A)).sector.toBimodule) ρ (O.vacuumIso (Defect.identity A))
        (O.vacuumIso (Defect.identity A)) ((O.vacuum (Defect.identity A)).sector.white J hJ μ) ∧
      ∀ {B : FiniteNet} {D E : Defect A B} (H : DefectSector D E)
        (ξ : (O.middle A).boundedVectors (O.vacuum (Defect.identity A)).sector.firstBimodule) η,
        (∀ w, ξ.1 w = U w) → Υ H ((O.leftFusion _ H).iso ((O.leftFusion _ H).product.tmul ξ η)) =
          H.sector.white J hJ μ η

variable {O Φ}

/-- Two elements of white intervals that act alike on the vacuum sector of the net do so on every
sector. -/
theorem white_eq_of_vacuum {J J' : Interval} (hJ : J.IsWhite) (hJ' : J'.IsWhite)
    {x : (A.net.alg J).Elements} {y : (A.net.alg J').Elements}
    (h : ∀ v, (O.vacuum (Defect.identity A)).sector.white J hJ x v =
      (O.vacuum (Defect.identity A)).sector.white J' hJ' y v) (H : DefectSector D E) :
    H.sector.white J hJ x = H.sector.white J' hJ' y := by
  let L : Interval := ⟨min J.lo J'.lo, max J.hi J'.hi,
    (min_le_left _ _).trans_lt (J.lt.trans_le (le_max_left _ _))⟩
  have hL : L.IsWhite := ⟨lt_min hJ.1 hJ'.1, max_lt hJ.2 hJ'.2⟩
  have e := fun {B : FiniteNet} {D E : Defect A B} (H : DefectSector D E) =>
    (H.sector.white_incl hJ hL (min_le_left _ _) (le_max_left _ _) x)
  have e' := fun {B : FiniteNet} {D E : Defect A B} (H : DefectSector D E) =>
    (H.sector.white_incl hJ' hL (min_le_right _ _) (le_max_right _ _) y)
  rw [← e H, ← e' H]
  congr 1
  exact eq_of_white (O := O) hL (ContinuousLinearMap.ext fun v => by rw [e, e', h])

/-- An isomorphism carries total sets to total sets. -/
theorem dense_span_image {K L : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] (e : K ≃ₗᵢ[ℂ] L) {P : Set K}
    (h : Dense (Submodule.span ℂ P : Set K)) : Dense (Submodule.span ℂ (e '' P) : Set L) := by
  have h' := e.surjective.denseRange.dense_image e.continuous h
  rwa [← e.coe_toLinearEquiv, ← LinearEquiv.coe_coe, ← Submodule.map_coe, Submodule.map_span] at h'

/-- Two isomorphisms of a sector with the vacuum sector of a defect, twisted alike, agree if both
carry a total set of vectors into the cone. -/
theorem eq_of_mem_cone {D F G : Defect A B} {X : DefectSector F G} {σ τ}
    (hσ : Function.Surjective σ.toStarAlgHom)
    {f g : X.sector.space ≃ₗᵢ[ℂ] (O.vacuum D).sector.space} (hf : IsTwistedMap σ τ f)
    (hg : IsTwistedMap σ τ g) {P : Set X.sector.space}
    (hd : Dense (Submodule.span ℂ P : Set X.sector.space))
    (hP : ∀ v ∈ P, (O.vacuumIso D).symm (f v) ∈ (O.standard D).cone ∧
      (O.vacuumIso D).symm (g v) ∈ (O.standard D).cone) : f = g := by
  let e := O.vacuumIso D
  let S := O.standard D
  have he := (O.isBimoduleUnitary_vacuumIso D).1
  let u : S.space ≃ₗᵢ[ℂ] S.space := e.trans (g.symm.trans (f.trans e.symm))
  let p : X.sector.space ≃ₗᵢ[ℂ] S.space := g.trans e.symm
  have hup : ∀ v, u (p v) = e.symm (f v) := fun v => by
    show e.symm (f (g.symm (e (e.symm (g v))))) = _
    rw [e.apply_symm_apply, g.symm_apply_apply]
  have hu := (isCanonicalUnitary_id S).eq_of_mapsTo u (fun x v => ?_) (C := p '' P)
    (by rintro _ ⟨v, hv, rfl⟩; exact (hP v hv).2) (dense_span_image p hd)
    (by rintro _ ⟨v, hv, rfl⟩; exact (hup v).symm ▸ (hP v hv).1)
  · refine LinearIsometryEquiv.ext fun ζ => ?_
    have h := congrArg e (hu (e.symm (g ζ)))
    have h' : e (e.symm (f (g.symm (e (e.symm (g ζ)))))) = e (e.symm (g ζ)) := h
    rwa [e.apply_symm_apply, e.apply_symm_apply, g.symm_apply_apply] at h'
  · obtain ⟨y, rfl⟩ := hσ x
    have h : g.symm (e (S.rep (σ y) v)) =
        X.sector.upper _ isUpper_standard y (g.symm (e v)) := by
      rw [g.symm_apply_eq, hg.1, g.apply_symm_apply]
      exact he _ _
    refine e.injective ?_
    show e (e.symm (f (g.symm (e (S.rep (σ y) v))))) = e (S.rep (σ y) (u v))
    rw [e.apply_symm_apply, h, hf.1]
    exact (congrArg _ (e.apply_symm_apply _).symm).trans (he _ _).symm

section Vacuum

variable {U : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space}
  (hU : ∀ y w, U (((O.middle A).right y).unop w) =
    ((O.vacuum (Defect.identity A)).sector.firstBimodule.right y).unop (U w))
  {Q : (O.vacuum (Defect.identity A)).sector.space ≃ₗᵢ[ℂ]
    (O.whiskerLeft (Defect.identity A) (O.vacuum (Defect.identity A))).sector.space}

include hU in
/-- The left quasi-identity of the vacuum sector carries `U ⊠ ζ` into the cone for `ζ` in the
cone. -/
theorem leftQuasiIdentity_mem_cone (hUt : IsTurnedVacuum O U)
    {q} (h : IsLeftQuasiIdentity O Φ (O.vacuum (Defect.identity A)) q)
    (hQ : IsFirstUnit (X := (O.vacuum (Defect.identity A)).sector.firstBimodule)
      (Y := (O.vacuum (Defect.identity A)).sector.secondBimodule) U
      (O.leftFusion (Defect.identity A) (O.vacuum (Defect.identity A))).product
      (O.leftFusion (Defect.identity A) (O.vacuum (Defect.identity A))).iso Q)
    {v} (hv : v ∈ (O.standard (Defect.identity A)).cone) :
    (O.vacuumIso (Defect.identity A)).symm (q (Q (O.vacuumIso _ v))) ∈
      (O.standard (Defect.identity A)).cone := by
  let Ω := vacuumFusion O
  obtain ⟨σ, c, hσ, hc, I, hI, hq⟩ := exists_left_natural h Ω
  have e : (q : _ →L[ℂ] (O.vacuum (Defect.identity A)).sector.space) =
      c ∘L (Ω.hom (Defect.identity A) (Defect.identity A)).toCLM :=
    hq (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
      (isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl) (isPairMap_id _))
  obtain ⟨R, hR, hRU, -⟩ := exists_isPositiveVector hUt
  have hΩ := (Ω.isPositiveUnitary (Defect.identity A) (Defect.identity A)).2.2 R (unitVector U hU)
    (O.vacuumIso _ v) hR (hRU _ fun _ => rfl)
      (((O.vacuumIso (Defect.identity A)).symm_apply_apply v).symm ▸ hv)
  obtain ⟨W, hW, hcW⟩ := hc.exists_isCanonicalUnitary
  have h₁ : q (Q (O.vacuumIso _ v)) = O.vacuumIso _ (W ((O.vacuumIso _).symm
      ((Ω.hom (Defect.identity A) (Defect.identity A)).toCLM (Q (O.vacuumIso _ v))))) :=
    (DFunLike.congr_fun e _).trans ((congrArg c ((O.vacuumIso _).apply_symm_apply _).symm).trans
      (hcW _))
  rw [h₁, LinearIsometryEquiv.symm_apply_apply]
  refine (hW.2 _).1 ((congrArg (fun ξ => (O.vacuumIso _).symm ((Ω.hom (Defect.identity A)
    (Defect.identity A)).toCLM ξ) ∈ (O.standard _).cone) (hQ.apply hU _)).mpr hΩ)

end Vacuum

/-- Conjugation by a unitary element is an automorphism of a von Neumann algebra. -/
theorem exists_conj {M : VonNeumannAlgCat.{0}} {x : M.Elements} (hx : x ∈ unitary M.Elements) :
    ∃ γ : NormalStarAlgHom M.alg M.alg, Function.Bijective γ.toStarAlgHom ∧
      ∀ z, x * z = γ z * x := by
  let c := Unitary.conjStarAlgAut ℂ M.alg.toStarSubalgebra ⟨x, hx⟩
  have hs : (star x).1 ∈ unitary (M.space →L[ℂ] M.space) := by
    obtain ⟨h₁, h₂⟩ := Unitary.mem_iff.1 (Unitary.star_mem hx)
    exact Unitary.mem_iff.2 ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩
  have hn : ‖(star x).1‖ ≤ 1 := by
    have h := CStarRing.norm_mem_unitary_mul (1 : M.space →L[ℂ] M.space) hs
    rw [mul_one] at h
    exact h.trans_le ContinuousLinearMap.norm_id_le
  have h := (NormalStarAlgHom.id M.alg).isNormal.compress (star x).1 hn
  have ha : ContinuousLinearMap.adjoint (star x).1 = x.1 := congrArg Subtype.val (star_star x)
  rw [ha] at h
  refine ⟨⟨(c : M.alg.toStarSubalgebra →⋆ₐ[ℂ] M.alg.toStarSubalgebra), h⟩, c.bijective,
    fun z => ?_⟩
  show x * z = x * z * star x * x
  rw [mul_assoc (x * z), Unitary.star_mul_self_of_mem hx, mul_one]

/-- **The left unitor consists of the left quasi-identities** of all sectors. -/
theorem isLeftUnitor_iff {Υ : ∀ ⦃B : FiniteNet⦄ ⦃D E : Defect A B⦄ (H : DefectSector D E),
      (O.whiskerLeft (Defect.identity A) H).sector.space ≃ₗᵢ[ℂ] H.sector.space} :
    IsLeftUnitor O Φ Υ ↔ ∀ {B : FiniteNet} {D E : Defect A B} (H : DefectSector D E),
      IsLeftQuasiIdentity O Φ H (Υ H) := by
  let K := O.vacuum (Defect.identity A)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hΦ, ⟨σ, hσ, hΥσ⟩, U, J, hJ, μ, ρ, ⟨hUt, hU⟩, hμ, hΥ⟩ := h
    obtain ⟨J₀, hJ₀, x, hx⟩ := exists_isLeftQuasiIdentity_white O hΦ A
    obtain ⟨p, hp, hpx⟩ := hx K
    obtain ⟨Q, hQ⟩ := exists_isFirstUnit (Y := K.sector.secondBimodule) hU
      (O.leftFusion _ K).product (O.leftFusion _ K).iso
    obtain ⟨W, hW, hμW⟩ := hμ.exists_isCanonicalUnitary
    -- on the vacuum sector both are positive
    obtain rfl : p = Υ K := by
      obtain ⟨-, ⟨σ', τ', hσ', hτ', hpσ⟩, -⟩ := id hp
      obtain rfl := hσ.unique hσ'
      obtain rfl := hσ.unique hτ'
      refine eq_of_mem_cone hσ.1.2 hpσ hΥσ (dense_span_image ((O.vacuumIso _).trans Q)
        (O.standard _).dense_span_cone) ?_
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨leftQuasiIdentity_mem_cone hU hUt hp hQ hv, ?_⟩
      have h := (hΥ K (unitVector U hU) (O.vacuumIso _ v) fun _ => rfl).trans (hμW v)
      exact (congrArg (· ∈ (O.standard _).cone) ((congrArg (O.vacuumIso _).symm
        ((congrArg (Υ K) (hQ.apply hU _)).trans h)).trans
          ((O.vacuumIso _).symm_apply_apply (W v)))).mpr ((hW.2 v).1 hv)
    intro B D E H
    obtain ⟨q, hq, hqx⟩ := hx H
    obtain rfl : q = Υ H := by
      obtain ⟨QH, hQH⟩ := exists_isFirstUnit (Y := H.sector.secondBimodule) hU
        (O.leftFusion _ H).product (O.leftFusion _ H).iso
      refine LinearIsometryEquiv.ext fun ξ => ?_
      obtain ⟨η, rfl⟩ := QH.surjective ξ
      have h := white_eq_of_vacuum (O := O) hJ₀ hJ
        (fun v => (hpx (unitVector U hU) v).symm.trans (hΥ K (unitVector U hU) v fun _ => rfl)) H
      exact (congrArg q (hQH.apply hU η)).trans ((hqx _ η).trans (Eq.trans (congrArg
        (fun T : H.sector.space →L[ℂ] H.sector.space => T η) h)
          ((hΥ H _ η fun _ => rfl).symm.trans (congrArg (Υ H) (hQH.apply hU η).symm))))
    exact hq
  · obtain ⟨hΦ, ⟨σ, τ, hσ, hτ, hΥσ⟩, U, K₀, j, m, ⟨hUt, hU⟩, hm, hΥ⟩ := id (h K)
    obtain rfl := hσ.unique hτ
    obtain ⟨J₀, hJ₀, x, hx⟩ := exists_isLeftQuasiIdentity_white O hΦ A
    obtain ⟨J, hJ, w, -, -, hw⟩ := exists_white j hm
    have hm' : (Defect.identity A).net.white j m ∈
        unitary ((Defect.identity A).net.alg standard).Elements :=
      mem_unitary_of_isOrientedHom ((Defect.identity A).net.white_oriented j) hm
    obtain ⟨ρ, hρ, hmρ⟩ := exists_conj hm'
    obtain ⟨V, hV, hVm⟩ := exists_isCanonicalUnitary_moved
      (isCanonicalUnitary_id (O.standard (Defect.identity A))) hm' hmρ
    have hK := O.isBimoduleUnitary_vacuumIso (Defect.identity A)
    refine ⟨hΦ, ⟨σ, hσ, hΥσ⟩, U, J, hJ, w, ρ, ⟨hUt, hU⟩, ⟨hρ, hK, hK, V, hV, fun v => ?_⟩,
      fun {B D E} H ξ η hξ => ?_⟩
    · refine (hw K _).symm.trans ?_
      rw [hVm]
      refine Eq.trans ?_ (hK.1 _ _).symm
      refine congrArg (K.sector.upper _ isUpper_standard ((Defect.identity A).net.white j m)) ?_
      refine Eq.trans ?_ (hK.2 _ _).symm
      exact congrArg (fun y => (K.sector.toBimodule.right y).unop (O.vacuumIso _ v))
        (((Defect.identity A).net.white_oriented j).map_star m)
    · obtain ⟨p, hp, hpx⟩ := hx K
      obtain rfl := hp.unique (h K)
      obtain ⟨q, hq, hqx⟩ := hx H
      obtain rfl := hq.unique (h H)
      refine (hqx ξ η).trans (congrArg (fun T : H.sector.space →L[ℂ] H.sector.space => T η)
        (white_eq_of_vacuum (O := O) hJ₀ hJ (fun v => ?_) H))
      exact (hpx ξ v).symm.trans ((hΥ ξ v hξ).trans (hw K v))

/-- **There is exactly one left unitor** along a collapse. -/
theorem existsUnique_isLeftUnitor (O : FieldTheoryResults.ConformalNets.Operations)
    (hΦ : Sector.IsLeftCollapse Φ) (A : FiniteNet) :
    ∃! Υ : ∀ ⦃B : FiniteNet⦄ ⦃D E : Defect A B⦄ (H : DefectSector D E),
      (O.whiskerLeft (Defect.identity A) H).sector.space ≃ₗᵢ[ℂ] H.sector.space,
        IsLeftUnitor O Φ Υ := by
  obtain ⟨J, hJ, x, hx⟩ := exists_isLeftQuasiIdentity_white O hΦ A
  choose Υ hΥ using fun (B : FiniteNet) (D E : Defect A B) (H : DefectSector D E) => hx H
  refine ⟨fun B D E H => Υ B D E H, isLeftUnitor_iff.2 fun H => (hΥ _ _ _ H).1, fun Ψ h => ?_⟩
  funext B D E H
  exact (isLeftUnitor_iff.1 h H).unique (hΥ B D E H).1

end Supplements.ConformalNets

end
