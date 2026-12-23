import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilyCategory
import Canon.Lemmas.SatakeTheory.Parabolic.Regular
import Canon.Lemmas.SatakeTheory.VacuumChart.CharacterPath
import Canon.Lemmas.SatakeTheory.VacuumChart.MovedFamilies
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusAutomorphisms

/-!
# Torsors of a maximal torus with isomorphic induced torsors

On a projective curve a family of torsors of a maximal torus is determined by the induced family, if
its line bundles have no maps that lower the degrees for a regular cocharacter. The automorphisms of
the induced torsors are joined to the identity.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_hom_of_familyAlong`: **the torsors are determined**.
* `SatakeTheory.CoarseFunctor.exists_automorphism_path`: **the automorphisms are joined to the
  identity**.
-/

noncomputable section

open TensorProduct CategoryTheory RightComodule
open HopfAlgebra (IsReductive)
open LanglandsSpectral (FamilyAlong ChartFamily)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {φ φ' : R →ₐ[k] R'}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

/-- Maps of families that agree on the overlap agree. -/
theorem Hom.agrees_of_map_eq {h : Hom φ T T'} {h' : Hom φ' T T'} (hφ : φ = φ')
    (e : h.map = h'.map) : h.Agrees h' := by
  refine ⟨hφ, AlgHom.ext fun x ↦ T'.ι₀.injective (C.res₀_injective R') ?_,
    AlgHom.ext fun x ↦ T'.ι₁.injective (C.res₁_injective R') ?_, e⟩
  · exact (DFunLike.congr_fun h.comm₀ x).symm.trans
      ((DFunLike.congr_fun e _).trans (DFunLike.congr_fun h'.comm₀ x))
  · exact (DFunLike.congr_fun h.comm₁ x).symm.trans
      ((DFunLike.congr_fun e _).trans (DFunLike.congr_fun h'.comm₁ x))

end ClassicalLanglands.BunG.TwoChartTorsor

namespace SatakeTheory.CoarseFunctor

section Identity

variable {k H Λ R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ] [CommRing R]
  [Algebra k R] {C : TwoChartCurve k} {π : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ} {t : R}
  {T : TwoChartTorsor H C R} {U V : TwoChartTorsor (AddMonoidAlgebra k Λ) C R}
  {r : FamilyAlong π T U} {f : FamilyAlong π T V} {a : TwoChartTorsor.Hom (AlgHom.id k R) T T}
  {u : TwoChartTorsor.Hom (AlgHom.id k R) U U} {j : TwoChartTorsor.Hom (AlgHom.id k R) V U}
  {v : TwoChartTorsor.Hom (AlgHom.id k R) U U}

/-- The identity is a moved map if a moved map comes from an automorphism of the reduction. -/
theorem IsMovedFamily.of_commutes (h : IsMovedFamily r f r l t j a) (hu : r.Commutes r a u)
    (hv : (v.comp u).Agrees (TwoChartTorsor.Hom.id U)) :
    IsMovedFamily r f r l t (v.comp j) (TwoChartTorsor.Hom.id T) where
  moved₀ := by
    have e : v.map₀.comp (r.hom₀.toAlgHom.comp a.map₀) = r.hom₀.toAlgHom := by
      rw [hu.comp₀]
      exact congrArg (·.comp r.hom₀.toAlgHom) hv.2.1
    exact e ▸ h.moved₀.comp v.hom₀
  moved₁ := by
    have e : v.map₁.comp (r.hom₁.toAlgHom.comp a.map₁) = r.hom₁.toAlgHom := by
      rw [hu.comp₁]
      exact congrArg (·.comp r.hom₁.toAlgHom) hv.2.2.1
    exact e ▸ h.moved₁.comp v.hom₁
  moved := by
    have e : v.map.comp (r.hom.toAlgHom.comp a.map) = r.hom.toAlgHom := by
      rw [hu.comp]
      exact congrArg (·.comp r.hom.toAlgHom) hv.2.2.2
    exact e ▸ h.moved.comp v.homOverlap

end Identity

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {C : TwoChartCurve k}
  (hG : IsReductive k H) (P : HopfAlgebra.BorelTorus k H Λ) {l : Λ →+ ℤ}
  (hl : ∀ α ∈ P.positiveRoots, l α ≠ 0)

include hG hl in
/-- **Torsors of a maximal torus with isomorphic induced torsors are isomorphic**, if the line
bundles have no maps that lower the degrees. -/
theorem nonempty_hom_of_familyAlong {R : Type u} [CommRing R] [Algebra k R]
    {T T' : TwoChartTorsor H C R} {U U' : TwoChartTorsor (AddMonoidAlgebra k Λ) C R}
    (r : FamilyAlong P.torus T U) (r' : FamilyAlong P.torus T' U')
    (hU : ∀ χ ψ, l ψ < l χ → HasNoMaps U U' χ ψ) (θ : TwoChartTorsor.Hom (AlgHom.id k R) T T') :
    Nonempty (TwoChartTorsor.Hom (AlgHom.id k R) U U') := by
  obtain ⟨μ, hμ⟩ := HopfAlgebra.IsReductive.exists_isNormalizedIntegral hG
  have hf : IsBounded r.hom l (r'.compHom θ).hom := isBounded_of_hasNoMaps hU
  obtain ⟨a, ha⟩ := exists_isMovedFamily hμ hf r' 0 (TwoChartTorsor.Hom.id U')
  obtain ⟨u, -⟩ := ha.exists_commutes P.torus_surjective
    (Parabolic.fixedIdeal_eq_ker hG P hl).ge hf
  exact ⟨u⟩

include hG hl in
/-- **Automorphisms of a torsor induced from a maximal torus are joined to the identity** over a
localisation of the line, if the line bundles have no maps that lower the degrees. -/
theorem exists_automorphism_path {F : Type u} [Field F] [Algebra k F] {T : TwoChartTorsor H C F}
    {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C F} (r : FamilyAlong P.torus T U)
    (hU : ∀ χ ψ, l ψ < l χ → HasNoMaps U U χ ψ)
    (θ : TwoChartTorsor.Hom (AlgHom.id k F) T T) :
    let y : ChartFamily H C := ⟨.of k F, T⟩
    ∃ (t : ChartFamily H C) (i a : y ⟶ t) (ρ₀ ρ₁ : t ⟶ y),
      IsDomain t.base ∧ IsIntegrallyClosed t.base ∧ a.base = i.base ∧ i ≫ ρ₀ = 𝟙 y ∧
        i ≫ ρ₁ = 𝟙 y ∧ a ≫ ρ₀ = 𝟙 y ∧ a ≫ ρ₁ = ⟨𝟙 _, θ⟩ := by
  intro y
  obtain ⟨μ, hμ⟩ := HopfAlgebra.IsReductive.exists_isNormalizedIntegral hG
  have hf : IsBounded r.hom l (r.compHom θ).hom := isBounded_of_hasNoMaps hU
  -- the automorphism of the reduction at the time zero
  obtain ⟨a₀, ha₀⟩ := exists_isMovedFamily hμ hf r 0 (TwoChartTorsor.Hom.id U)
  obtain ⟨u, hu⟩ := ha₀.exists_commutes P.torus_surjective
    (Parabolic.fixedIdeal_eq_ker hG P hl).ge hf
  obtain ⟨c, hc⟩ := exists_character u
  obtain ⟨R, _, _, e₀, e₁, t, ε, hR, hR', ht₀, ht₁, hε₀, hε₁⟩ :=
    exists_characterPath (c.comp (invMonoidHom : Multiplicative Λ →* Multiplicative Λ))
  let _ : Algebra k R := ((algebraMap F R).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F R := .of_algebraMap_eq fun _ ↦ rfl
  let σ := IsScalarTower.toAlgHom k F R
  obtain ⟨U', ⟨iU⟩⟩ := U.exists_hom σ
  obtain ⟨T', ⟨i⟩⟩ := T.exists_hom σ
  obtain ⟨s, hs⟩ := r.exists_familyAlong_hom i iU
  obtain ⟨j, hj⟩ := exists_scaled_family iU ε
  obtain ⟨a, ha⟩ := exists_isMovedFamily hμ hf s t j
  have he (e : R →ₐ[F] F) : (e.restrictScalars k).comp σ = AlgHom.id k F := AlgHom.ext e.commutes
  have key (e : R →ₐ[F] F) : ∃ (ρ : TwoChartTorsor.Hom (e.restrictScalars k) T' T)
      (q : TwoChartTorsor.Hom (e.restrictScalars k) U' U), s.Commutes r ρ q ∧
        (ρ.comp i).Agrees (TwoChartTorsor.Hom.id T) ∧ ∀ χ, ∀ x ∈ torusWeight U.P χ,
          q.map (j.map x) = (e (ε (.ofAdd χ)) ⊗ₜ 1 : F ⊗[k] C.A) • x := by
    obtain ⟨ρ, hρ⟩ := i.exists_agrees_factor (he e) (TwoChartTorsor.Hom.id T)
    obtain ⟨q, hq⟩ := iU.exists_agrees_factor (he e) (TwoChartTorsor.Hom.id U)
    refine ⟨ρ, q, hs.of_comp ⟨?_, ?_, ?_⟩, hρ, fun χ x hx ↦ ?_⟩
    · rw [hρ.2.1, hq.2.1]
      rfl
    · rw [hρ.2.2.1, hq.2.2.1]
      rfl
    · rw [hρ.2.2.2, hq.2.2.2]
      rfl
    · rw [hj χ x hx, Algebra.smul_def, map_mul, q.map_algebraMap, ← Algebra.smul_def]
      exact congrArg₂ (· • ·) (by simp) (DFunLike.congr_fun hq.2.2.2 x)
  obtain ⟨ρ₀, q₀, hc₀, hρ₀, hq₀⟩ := key e₀
  obtain ⟨ρ₁, q₁, hc₁, hρ₁, hq₁⟩ := key e₁
  -- the time zero
  have m₀ := ha.comp hc₀
  rw [show (e₀.restrictScalars k) t = 0 from ht₀] at m₀
  let v := (q₀.comp j).copy (he e₀).symm
  have hv : (v.comp u).Agrees (TwoChartTorsor.Hom.id U) := by
    refine TwoChartTorsor.Hom.agrees_of_map_eq rfl (algHom_ext_of_weights fun χ x hx ↦ ?_)
    refine (congrArg (fun z ↦ q₀.map (j.map z)) (hc χ x hx)).trans
      ((hq₀ χ _ (Submodule.smul_mem _ _ hx)).trans ?_)
    rw [hε₀, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, MonoidHom.comp_apply, ← map_mul,
      invMonoidHom_apply, inv_mul_cancel, map_one, mul_one, ← Algebra.TensorProduct.one_def,
      one_smul]
    rfl
  have g₀ : (ρ₀.comp a).Agrees (TwoChartTorsor.Hom.id T) :=
    m₀.agrees hμ (ha₀.of_commutes hu hv) ⟨he e₀, rfl, rfl, rfl⟩
  -- the time one
  have m₁ := ha.comp hc₁
  rw [show (e₁.restrictScalars k) t = 1 from ht₁] at m₁
  have n₁ : IsMovedFamily r (r.compHom θ) r l 1 (TwoChartTorsor.Hom.id U) θ := by
    refine ⟨fun χ x hx ω ↦ ?_, fun χ x hx ω ↦ ?_, fun χ x hx ω ↦ ?_⟩ <;>
      rw [← Algebra.TensorProduct.one_def, one_pow, one_smul] <;> rfl
  have g₁ : (ρ₁.comp a).Agrees θ := m₁.agrees hμ n₁ (TwoChartTorsor.Hom.agrees_of_map_eq (he e₁)
    (algHom_ext_of_weights fun χ x hx ↦ (hq₁ χ x hx).trans (by
      rw [hε₁, ← Algebra.TensorProduct.one_def, one_smul]
      rfl)))
  exact ⟨⟨.of k R, T'⟩, ⟨CommAlgCat.ofHom σ, i⟩, ⟨CommAlgCat.ofHom σ, a⟩,
    ⟨CommAlgCat.ofHom (e₀.restrictScalars k), ρ₀⟩, ⟨CommAlgCat.ofHom (e₁.restrictScalars k), ρ₁⟩,
    hR, hR', rfl, ChartFamily.hom_ext_of_agrees hρ₀, ChartFamily.hom_ext_of_agrees hρ₁,
    ChartFamily.hom_ext_of_agrees g₀, ChartFamily.hom_ext_of_agrees g₁⟩

end SatakeTheory.CoarseFunctor
