import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.MainEquivalence.Connected.EquationDeterminant
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# The Euler characteristic of the members of a family

The bundles associated with the members of a family of torsors on a two-chart curve have one Euler
characteristic, if the base is connected.  A reduction of a torsor to a subgroup has the cohomology
of the torsor.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_eulerCharacteristic`
* `LanglandsSpectral.FamilyAlong.finrank_scaledCech_eq`
-/

universe u

open HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

/-- A projective module over a ring with connected spectrum has one rank. -/
theorem Module.exists_finrank_baseChange_eq (R M : Type*) [CommRing R]
    [PreconnectedSpace (PrimeSpectrum R)] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] :
    ∃ p : ℕ, ∀ (K : Type u) [Field K] [Algebra R K], finrank K (K ⊗[R] M) = p := by
  have := Module.finitePresentation_of_projective R M
  obtain ⟨p, hp⟩ := (Module.isLocallyConstant_rankAtStalk (R := R) (M := M)).exists_eq_const
  refine ⟨p, fun K _ _ ↦ ?_⟩
  have h := congrFun (Module.rankAtStalk_eq_finrank_of_free (R := K) (M := K ⊗[R] M)) ⊥
  rw [Module.rankAtStalk_baseChange, hp] at h
  exact h.symm

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] {n : ℕ} {c : Fin n → Fin n → H}

/-- **The Euler characteristic is constant** in a family over a connected base. -/
theorem exists_eulerCharacteristic [PreconnectedSpace (PrimeSpectrum R)] (T : TwoChartTorsor H C R)
    (hc : FDComod.IsComatrix (k := k) c) (g : C.Aˣ) :
    ∃ χ : ℤ, ∀ {K : Type u} [Field K] [Algebra k K] {f : R →ₐ[k] K} {T' : TwoChartTorsor H C K},
      Hom f T T' → (finrank K (LinearMap.ker (T'.scaledCech c g)) : ℤ) -
        finrank K (T'.P.rows c ⧸ LinearMap.range (T'.scaledCech c g)) = χ := by
  obtain ⟨a, φ, hφ, hfin, hproj⟩ := T.exists_scaledCech_model g hc
  obtain ⟨p, hp⟩ := Module.exists_finrank_baseChange_eq.{u} R
    (LinearMap.ker ((T.scaledCech c g).coprod φ))
  refine ⟨p - a, fun {K} _ _ {f T'} h ↦ ?_⟩
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower k R K := .of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have h' : Hom (IsScalarTower.toAlgHom k R K) T T' := h
  obtain ⟨e, -⟩ := h'.exists_scaledKerEquiv hc hφ
  have h2 := LinearMap.finrank_ker_add_completion (h'.surjective_scaledCech_coprod hc hφ)
    ((Module.finBasis K _).map e)
  rw [hp] at h2
  omega

end ClassicalLanglands.BunG.TwoChartTorsor

namespace LanglandsSpectral

open ClassicalLanglands.BunG

attribute [local instance] AffineTorsor.rowsModule

variable {k H H' K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {C : TwoChartCurve k} [Field K] [Algebra k K] {π : H →ₐc[k] H'} {n : ℕ}
  {c : Fin n → Fin n → H} {T : TwoChartTorsor H C K} {U : TwoChartTorsor H' C K}

/-- **A reduction has the cohomology** of the torsor. -/
theorem FamilyAlong.finrank_scaledCech_eq (r : FamilyAlong π T U)
    (hc : FDComod.IsComatrix (k := k) c) (g : C.Aˣ) :
    finrank K (LinearMap.ker (T.scaledCech c g)) =
        finrank K (LinearMap.ker (U.scaledCech (fun i j ↦ π (c i j)) g)) ∧
      finrank K (T.P.rows c ⧸ LinearMap.range (T.scaledCech c g)) =
        finrank K ((U.P.rows fun i j ↦ π (c i j)) ⧸
          LinearMap.range (U.scaledCech (fun i j ↦ π (c i j)) g)) := by
  let f₀ : (T.P₀.rows c × T.P₁.rows c) →ₗ[K]
      (U.P₀.rows fun i j ↦ π (c i j)) × U.P₁.rows fun i j ↦ π (c i j) :=
    { toFun := r.mapPair
      map_add' v w := Prod.ext (map_add r.hom₀.mapRows v.1 w.1) (map_add r.hom₁.mapRows v.2 w.2)
      map_smul' a v := Prod.ext (map_smul r.hom₀.mapRows (algebraMap K (K ⊗[k] C.A₀) a) v.1)
        (map_smul r.hom₁.mapRows (algebraMap K (K ⊗[k] C.A₁) a) v.2) }
  let f : T.P.rows c →ₗ[K] U.P.rows fun i j ↦ π (c i j) :=
    { toFun := r.hom.mapRows
      map_add' := map_add r.hom.mapRows
      map_smul' a v := map_smul r.hom.mapRows (algebraMap K (K ⊗[k] C.A) a) v }
  let e₀ := LinearEquiv.ofBijective f₀ (r.bijective_mapPair hc)
  let e := LinearEquiv.ofBijective f (r.hom.bijective_mapRows hc)
  have h (v) : U.scaledCech (fun i j ↦ π (c i j)) g (e₀ v) = e (T.scaledCech c g v) := by
    refine Eq.trans ?_ (congrArg r.hom.mapRows (TwoChartTorsor.scaledCech_apply ..).symm)
    rw [TwoChartTorsor.scaledCech_apply, map_sub, map_smul]
    congr 1
    · exact congrArg _ (Subtype.ext (funext fun _ ↦ (DFunLike.congr_fun r.comm₀ _).symm))
    · exact Subtype.ext (funext fun _ ↦ (DFunLike.congr_fun r.comm₁ _).symm)
  constructor
  · have hk : (LinearMap.ker (U.scaledCech (fun i j ↦ π (c i j)) g)).comap (e₀ : _ →ₗ[K] _) =
        LinearMap.ker (T.scaledCech c g) := Submodule.ext fun v ↦ by
      rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker]
      exact (iff_of_eq (congrArg (· = 0) (h v))).trans e.map_eq_zero_iff
    rw [← hk]
    exact (e₀.ofSubmodule' _).finrank_eq
  · refine (Submodule.Quotient.equiv _ _ e (Submodule.ext fun y ↦ ⟨?_, ?_⟩)).finrank_eq
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨_, h v⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨v, rfl⟩ := e₀.surjective w
      exact ⟨_, ⟨v, rfl⟩, (h v).symm⟩

end LanglandsSpectral
