/-
The quasi-identities at vacuum sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.ExpandedTwist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.RightExpandedTwist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.CanonicalCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Chosen

/-!
# The quasi-identities at vacuum sectors

Followed by the `1 ⊠ 1` isomorphism, the quasi-identity of a gap unit at the vacuum sector of a
defect is the canonical unitary along the collapse, where the presentation is positive for the unit:
both carry cone into cone.

## Main results

* `Supplements.isConeMap_id`, `Supplements.IsConeMap.mem_cone`: completely positive maps.
* `Supplements.quasi_vacuum`: the left quasi-identity at a vacuum sector.
* `Supplements.quasi_vacuum_right`: the right one.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet ConformalNet.BiInterval FieldTheoryResults.ConformalNets
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace Supplements

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- **The identity of a standard space is completely positive.** -/
theorem isConeMap_id {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {M : VonNeumannAlgebra L} (S : StandardForm M) {f : S.space →L[ℂ] S.space}
    (hf : ∀ v, f v = v) : IsConeMap S S f := by
  intro P _ y z v hv w hw
  let b : P → M.toStarSubalgebra := fun p => star (y p) * z p
  have hc : ∀ a u, S.J (S.rep a (S.J u)) = (S.right (star a)).unop u := fun a u => by
    rw [S.right_apply, star_star]
  have hcomm : ∀ a a' u, S.rep a (S.J (S.rep a' (S.J u))) = S.J (S.rep a' (S.J (S.rep a u))) :=
    fun a a' u => by rw [hc, hc, S.rep_right_comm]
  have ha : ∀ (a : M.toStarSubalgebra) u u', ⟪u, S.rep a u'⟫_ℂ = ⟪S.rep (star a) u, u'⟫_ℂ :=
    fun a u u' => by
      rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have key : ∀ p q, ⟪S.rep (z p) (S.J (S.rep (z q) w)), f (S.rep (y p) (S.J (S.rep (y q) v)))⟫_ℂ =
      ⟪v, S.J (S.rep (b p) (S.J (S.rep (b q) w)))⟫_ℂ := fun p q => by
    have hb : S.rep (b q) w = S.rep (star (y q)) (S.rep (z q) w) := S.rep_mul_apply _ _ _
    rw [hf, hb, ← hcomm, ha, ha, star_star, ← S.rep_mul_apply,
      ← TomitaTakesaki.inner_map_map_antiunitary S.J, S.J_J]
  have hv' := hv
  rw [S.cone_eq] at hv'
  refine (hv' _ (S.mul_right_mem_cone (∑ p, b p) w hw)).trans_eq ?_
  rw [S.rep_right_comm, ← hc]
  simp only [key, map_sum, sum_apply, inner_sum]
  exact Finset.sum_comm

/-- **Completely positive maps carry the cone into the cone.** -/
theorem IsConeMap.mem_cone {L K : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra L} {N : VonNeumannAlgebra K} {S : StandardForm M} {T : StandardForm N}
    {f : S.space →L[ℂ] T.space} (hf : IsConeMap S T f) {v : S.space} (hv : v ∈ S.cone) :
    f v ∈ T.cone := by
  rw [T.cone_eq]
  intro w hw
  have h := hf (P := Unit) (fun _ => 1) (fun _ => 1) v hv w hw
  simp only [map_one, Finset.univ_unique, Finset.sum_singleton, one_apply_eq_self,
    S.J_of_mem_cone v hv, T.J_of_mem_cone w hw] at h
  rw [← inner_conj_symm, starRingEnd_apply]
  exact star_nonneg_iff.2 h

variable {O : FieldTheoryResults.ConformalNets.Operations} {A B : FiniteNet} {E : Defect A B}
  {U₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space}
  {p : O.VacuumPresentation (Defect.identity A) E}

/-- **The quasi-identity at a vacuum sector**, followed by the `1 ⊠ 1` isomorphism, is the
canonical unitary along the collapse. -/
theorem quasi_vacuum {c : ℝ → ℝ} (hc : IsGapCollapse c) (hid : ∀ y, -(2 / 3) ≤ y → c y = y)
    (hU₀ : IsGapUnit c c (O.middle A) U₀) (hp : O.IsPositive U₀ p)
    {α : NormalStarAlgHom ((O.comp (Defect.identity A) E).net.alg standard).alg
      (E.net.alg standard).alg}
    (hα : IsCollapseHom (O.fusion (Defect.identity A) E) hc α)
    {W : (O.standard (O.comp (Defect.identity A) E)).space ≃ₗᵢ[ℂ] (O.standard E).space}
    (hW : IsCanonicalUnitary (O.standard (O.comp (Defect.identity A) E)) (O.standard E) α W)
    {Q : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.vacuum (O.comp (Defect.identity A) E)).sector.space}
    (hQ : IsFirstUnit (X := (O.vacuum (Defect.identity A)).sector.firstBimodule)
      (Y := (O.vacuum E).sector.secondBimodule) U₀ p.product p.iso Q)
    (z : (O.standard (O.comp (Defect.identity A) E)).space) :
    Q (O.vacuumIso E (W z)) = O.vacuumIso (O.comp (Defect.identity A) E) z := by
  obtain ⟨q, -⟩ := quasiIdentity_intertwines hc hc hid hid hU₀ (H := (O.vacuum E).sector) (C := p)
    hQ hα hα
  obtain ⟨hl, -⟩ := O.isBimoduleUnitary_vacuumIso (O.comp (Defect.identity A) E)
  obtain ⟨hl', -⟩ := O.isBimoduleUnitary_vacuumIso E
  let w := O.vacuumIso (O.comp (Defect.identity A) E)
  let w' := O.vacuumIso E
  let u := w.trans (Q.symm.trans w'.symm)
  have hQu : ∀ v, Q (w' (u v)) = w v := fun v =>
    (congrArg Q (w'.apply_symm_apply _)).trans (Q.apply_symm_apply _)
  have hu : ∀ x v, u ((O.standard (O.comp (Defect.identity A) E)).rep x v) =
      (O.standard E).rep (α x) (u v) := fun x v => by
    refine w'.injective (Q.injective ((hQu _).trans ((hl x v).trans ?_)))
    exact (congrArg _ (hQu v).symm).trans ((q x _).symm.trans (congrArg Q (hl' (α x) (u v)).symm))
  have hpos : IsPositiveVector (O.middleRead A U₀) (O.vacuumIso (Defect.identity A))
      (unitVector (X := (O.vacuum (Defect.identity A)).sector.firstBimodule) U₀ hU₀.1) :=
    isConeMap_id _ fun v => by
      show (O.vacuumIso (Defect.identity A)).symm (U₀ (U₀.symm
        (O.vacuumIso (Defect.identity A) v))) = v
      rw [U₀.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply]
  have hcone : ∀ k ∈ (O.standard E).cone, u.symm k ∈
      (O.standard (O.comp (Defect.identity A) E)).cone := fun k hk =>
    (congrArg (fun t => w.symm t ∈ (O.standard (O.comp (Defect.identity A) E)).cone)
      (hQ.apply hU₀.1 (w' k))).mpr (hp _ _ hpos ((w'.symm_apply_apply k).symm ▸ hk))
  have hd : Dense (Submodule.span ℂ (u.symm '' (O.standard E).cone) :
      Set (O.standard (O.comp (Defect.identity A) E)).space) := by
    rw [show Submodule.span ℂ (u.symm '' (O.standard E).cone) =
      (Submodule.span ℂ ((O.standard E).cone : Set _)).map
        (u.symm.toLinearEquiv : _ →ₗ[ℂ] _) from (Submodule.map_span _ _).symm]
    exact u.symm.surjective.denseRange.dense_image u.symm.continuous (O.standard E).dense_span_cone
  refine (congrArg (fun t => Q (w' t)) (hW.eq_of_mapsTo u hu (C := u.symm '' (O.standard E).cone)
    ?_ hd ?_ z)).symm.trans (hQu z)
  · rintro _ ⟨k, hk, rfl⟩
    exact hcone k hk
  · rintro _ ⟨k, hk, rfl⟩
    exact (u.apply_symm_apply k).symm ▸ hk

section Right

variable {U U₁ : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space}
  {p₁ : O.VacuumPresentation E (Defect.identity B)}

/-- **The right quasi-identity at a vacuum sector**, followed by the `1 ⊠ 1` isomorphism, is the
canonical unitary along the collapse, for a right gap unit that pulls the cone of the vacuum back to
the same cone as a real unit for which the presentation is positive. -/
theorem quasi_vacuum_right {c : ℝ → ℝ} (hc : IsGapCollapse c) (hid : ∀ y, -(2 / 3) ≤ y → c y = y)
    (hU₁ : IsGapUnitRight c c (O.middle B) U₁) (hU : O.IsRealUnit B U) (hp : O.IsPositive U p₁)
    (hUU₁ : ∀ v, (O.vacuumIso (Defect.identity B)).symm (U v) ∈
        (O.standard (Defect.identity B)).cone ↔
      (O.vacuumIso (Defect.identity B)).symm (U₁ v) ∈ (O.standard (Defect.identity B)).cone)
    {α : NormalStarAlgHom ((O.comp E (Defect.identity B)).net.alg standard).alg
      (E.net.alg standard).alg}
    (hα : IsMirroredCollapseHom (O.fusion E (Defect.identity B)) hc α)
    {W : (O.standard (O.comp E (Defect.identity B))).space ≃ₗᵢ[ℂ] (O.standard E).space}
    (hW : IsCanonicalUnitary (O.standard (O.comp E (Defect.identity B))) (O.standard E) α W)
    {Q : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.vacuum (O.comp E (Defect.identity B))).sector.space}
    (hQ : IsSecondUnit (X := (O.vacuum E).sector.firstBimodule)
      (Y := (O.vacuum (Defect.identity B)).sector.secondBimodule) U₁ p₁.product p₁.iso Q)
    (z : (O.standard (O.comp E (Defect.identity B))).space) :
    Q (O.vacuumIso E (W z)) = O.vacuumIso (O.comp E (Defect.identity B)) z := by
  obtain ⟨q, -⟩ := rightQuasiIdentity_intertwines hc hc hid hid hU₁ (H := (O.vacuum E).sector)
    (C := p₁) hQ hα hα
  obtain ⟨hl, -⟩ := O.isBimoduleUnitary_vacuumIso (O.comp E (Defect.identity B))
  obtain ⟨hl', -⟩ := O.isBimoduleUnitary_vacuumIso E
  let w := O.vacuumIso (O.comp E (Defect.identity B))
  let w' := O.vacuumIso E
  let u := w.trans (Q.symm.trans w'.symm)
  have hQu : ∀ v, Q (w' (u v)) = w v := fun v =>
    (congrArg Q (w'.apply_symm_apply _)).trans (Q.apply_symm_apply _)
  have hu : ∀ x v, u ((O.standard (O.comp E (Defect.identity B))).rep x v) =
      (O.standard E).rep (α x) (u v) := fun x v => by
    refine w'.injective (Q.injective ((hQu _).trans ((hl x v).trans ?_)))
    exact (congrArg _ (hQu v).symm).trans ((q x _).symm.trans (congrArg Q (hl' (α x) (u v)).symm))
  obtain ⟨-, -, -, hd, -⟩ := Operations.dense_positiveTensors hU p₁.product
  let j : p₁.product.toBimodule.space ≃ₗᵢ[ℂ] (O.standard (O.comp E (Defect.identity B))).space :=
    p₁.iso.trans w.symm
  refine (congrArg (fun t => Q (w' t)) (hW.eq_of_mapsTo u hu (C := j '' positiveTensors
    (O.middleRead B U) w' (O.vacuumIso (Defect.identity B)) p₁.product) ?_ ?_ ?_ z)).symm.trans
      (hQu z)
  · rintro _ ⟨_, ⟨ξ, k, hξ, hk, rfl⟩, rfl⟩
    exact hp ξ k hξ hk
  · rw [show Submodule.span ℂ (j '' positiveTensors (O.middleRead B U) w'
      (O.vacuumIso (Defect.identity B)) p₁.product) = (Submodule.span ℂ (positiveTensors
        (O.middleRead B U) w' (O.vacuumIso (Defect.identity B)) p₁.product)).map
          (j.toLinearEquiv : _ →ₗ[ℂ] _) from (Submodule.map_span _ _).symm]
    exact j.surjective.denseRange.dense_image j.continuous hd
  · rintro _ ⟨_, ⟨ξ, k, hξ, hk, rfl⟩, rfl⟩
    obtain ⟨v, rfl⟩ := U₁.surjective k
    have e : u (j (p₁.product.tmul ξ (U₁ v))) = w'.symm (ξ.1 v) :=
      w'.injective (Q.injective ((hQu _).trans ((w.apply_symm_apply _).trans
        ((hQ ξ v).symm.trans (congrArg Q (w'.apply_symm_apply _)).symm))))
    rw [e]
    exact (congrArg (fun t => w'.symm (ξ.1 t) ∈ (O.standard E).cone)
      ((O.middleRead B U).symm_apply_apply v)).mp (IsConeMap.mem_cone hξ ((hUU₁ v).2 hk))

end Right

end Supplements

end
