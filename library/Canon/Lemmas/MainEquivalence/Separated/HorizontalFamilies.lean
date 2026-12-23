/-
Horizontal reductions of a family on two charts extend from the generic point.
-/
import Canon.Lemmas.LanglandsSpectral.LS.DerivationFlat
import Canon.Lemmas.MainEquivalence.Parabolic.RationalReduction
import Canon.Lemmas.MainEquivalence.Separated.CoordinateCharts
import Canon.Lemmas.MainEquivalence.Separated.FamilyDictionary

/-!
# Horizontal reductions over the field of functions

A torsor with connection on a curve over a field has, over the field of functions, a reduction to a
closed subgroup. If the connection keeps the functions that vanish on it, then its closures over the
charts form a torsor of the subgroup with connection on the curve.

## Main results

* `MainEquivalence.exists_familyAlong_of_homAlong`: horizontal reductions extend to the curve.
-/

noncomputable section

universe u

open HopfAlgebra LanglandsSpectral TensorProduct
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation)

namespace MainEquivalence

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {H H' : Type u} [CommRing H]
  [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}

section Restriction

variable {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S'] {ψ : S →ₐ[k] S'}
  {P : AffineTorsor k H S} {P' : AffineTorsor k H S'} {f : AffineTorsor.Hom ψ P P'}
  {δ : Derivation k P.A P.A} {δ' : Derivation k P'.A P'.A} {e : S'}
  (hf : f.IsRestriction e δ δ')

include hf

/-- Restrictions of connections descend to reductions. -/
theorem isRestriction_of_surjective {Q : AffineTorsor k H' S} {Q' : AffineTorsor k H' S'}
    {g : AffineTorsor.Hom ψ Q Q'} {w : HomAlong π (AlgHom.id k S) P Q}
    {w' : HomAlong π (AlgHom.id k S') P' Q'} (hw : Function.Surjective w.toAlgHom)
    (h : ∀ a, g.toAlgHom (w.toAlgHom a) = w'.toAlgHom (f.toAlgHom a))
    {γ : Derivation k Q.A Q.A} {γ' : Derivation k Q'.A Q'.A}
    (hδ : ∀ a, w.toAlgHom (δ a) = γ (w.toAlgHom a))
    (hδ' : ∀ a, w'.toAlgHom (δ' a) = γ' (w'.toAlgHom a)) : g.IsRestriction e γ γ' := fun x => by
  obtain ⟨a, rfl⟩ := hw x
  rw [h, ← hδ', hf, map_mul, w'.map_algebraMap, ← hδ, h]
  rfl

/-- The functions that vanish on a horizontal reduction of a restriction are stable under the
connection. -/
theorem comp_derivation_eq_zero {B : Type u} [CommRing B] [Algebra k B] {χ : S' →ₐ[k] B}
    {V : AffineTorsor k H' B} (he : IsUnit e) (u : HomAlong π χ P' V)
    (hu : ∀ a, u.toAlgHom a = 0 → u.toAlgHom (δ' a) = 0) {a : P.A}
    (ha : u.toAlgHom (f.toAlgHom a) = 0) : u.toAlgHom (f.toAlgHom (δ a)) = 0 := by
  have h := hu _ ha
  rw [hf, map_mul, u.map_algebraMap] at h
  exact ((he.map χ).map (algebraMap B V.A)).mul_right_eq_zero.1 h

end Restriction

variable [CharZero k] [Algebra.FiniteType k H] (hπ : Function.Surjective π)
  {F : Type u} [Field F] [Algebra k F] {V : AffineTorsor k H' F}

include hπ

/-- The closure of a horizontal reduction over the field of functions, on one chart. -/
private theorem exists_closure {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [IsDedekindDomain (K ⊗[k] A)] {D : Derivation k A A} {x : A} (hx : D x = 1)
    {χ : K ⊗[k] A →ₐ[k] F} (hχ : Function.Injective χ) (hdiv : ∀ z, ∃ a b, z = χ a / χ b)
    {P : AffineTorsor k H (K ⊗[k] A)} {δ : Derivation k P.A P.A}
    (hδ : P.IsConnectionOver (baseDerivation K D) δ) (u : HomAlong π χ P V)
    (hu : ∀ a, u.toAlgHom a = 0 → u.toAlgHom (δ a) = 0) :
    ∃ (Q : AffineTorsor k H' (K ⊗[k] A)) (w : HomAlong π (AlgHom.id k _) P Q)
      (j : AffineTorsor.Hom χ Q V) (δ' : Derivation k Q.A Q.A),
      Function.Surjective w.toAlgHom ∧ Function.Injective j.toAlgHom ∧
        (∀ a, j.toAlgHom (w.toAlgHom a) = u.toAlgHom a) ∧
          Q.IsConnectionOver (baseDerivation K D) δ' ∧
            ∀ a, w.toAlgHom (δ a) = δ' (w.toAlgHom a) := by
  let _ : Algebra (K ⊗[k] A) F := χ.toRingHom.toAlgebra
  have : IsScalarTower k (K ⊗[k] A) F := .of_algebraMap_eq fun c => (χ.commutes c).symm
  have : FaithfulSMul (K ⊗[k] A) F := (faithfulSMul_iff_algebraMap_injective _ F).2 hχ
  have : IsFractionRing (K ⊗[k] A) F := .of_field _ F hdiv
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  exact exists_reduction_of_homAlong hπ (fun I hI => eq_top_of_derivation_stable
    (fun m hm => exists_mem_baseDerivation_notMem K hx hm) hI) hδ u hu

omit hπ [CharZero k] [Algebra.FiniteType k H] in
/-- A chart with a coordinate is a Dedekind domain over every field. -/
private theorem isDedekindDomain_of_etale {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [IsDomain (K ⊗[k] A)] {φ : Polynomial k →ₐ[k] A}
    (hφ : φ.toRingHom.Etale) : IsDedekindDomain (K ⊗[k] A) := by
  let _ : Algebra (Polynomial k) A := φ.toRingHom.toAlgebra
  have : IsScalarTower k (Polynomial k) A := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have : Algebra.Etale (Polynomial k) A := hφ
  exact isDedekindDomain_of_formallyUnramified_polynomial K

/-- **Horizontal reductions over the field of functions extend to the curve.** -/
theorem exists_familyAlong_of_homAlong [IsAlgClosed k] {C : TwoChartCurve k}
    {E : C.CoordinateFields} (hE : E.IsDual) [Algebra K F] [IsScalarTower k K F]
    {ψ : K ⊗[k] C.A →ₐ[K] F} (hψ : TwoChartCurve.IsFunctionField ψ) {T : TwoChartTorsor H C K}
    {c : FamilyConnection E T} (u : HomAlong π (ψ.restrictScalars k) T.P V)
    (hu : ∀ a, u.toAlgHom a = 0 → u.toAlgHom (c.conn a) = 0) :
    ∃ (U : TwoChartTorsor H' C K) (c' : FamilyConnection E U) (r : FamilyAlong π T U),
      (∀ a, r.hom₀.toAlgHom (c.conn₀ a) = c'.conn₀ (r.hom₀.toAlgHom a)) ∧
        ∀ a, r.hom₁.toAlgHom (c.conn₁ a) = c'.conn₁ (r.hom₁.toAlgHom a) := by
  have := C.finiteType₀
  have := C.finiteType₁
  have := C.finiteType
  have := C.isDomain₀ (K := K)
  have := C.isDomain₁ (K := K)
  obtain ⟨φ₀, hφ₀, h₀⟩ := hE.exists₀
  obtain ⟨φ₁, hφ₁, h₁⟩ := hE.exists₁
  have := isDedekindDomain_of_etale (K := K) hφ₀
  have := isDedekindDomain_of_etale (K := K) hφ₁
  have := C.isDedekindDomain_tensor K
  obtain ⟨Q₀, w₀, j₀, δ₀, hw₀, -, hj₀, hδ₀, e₀⟩ := exists_closure hπ h₀
    (χ := (ψ.restrictScalars k).comp ((C.res₀ K).restrictScalars k))
    (hψ.injective.comp (C.res₀_injective K)) hψ.exists_eq_div₀ c.isConnection₀
    (u.compHom T.ι₀ fun _ => rfl) fun a ha => comp_derivation_eq_zero c.isRestriction₀
      (E.g.isUnit.map Algebra.TensorProduct.includeRight) u hu ha
  obtain ⟨Q₁, w₁, j₁, δ₁, hw₁, -, hj₁, hδ₁, e₁⟩ := exists_closure hπ h₁
    (χ := (ψ.restrictScalars k).comp ((C.res₁ K).restrictScalars k))
    (hψ.injective.comp (C.res₁_injective K)) hψ.exists_eq_div₁ c.isConnection₁
    (u.compHom T.ι₁ fun _ => rfl) fun a ha =>
      comp_derivation_eq_zero c.isRestriction₁ isUnit_one u hu ha
  obtain ⟨Q, w, j, δ, -, hj, hjw, hδ, e⟩ := exists_closure hπ (D := E.D)
    ((E.map₁ _).trans ((congrArg C.i₁ h₁).trans (map_one _))) hψ.injective hψ.exists_eq_div
    c.isConnection u hu
  obtain ⟨i₀, hi₀⟩ := w₀.exists_hom_of_surjective hw₀
    (w.compHom T.ι₀ (χ := (C.res₀ K).restrictScalars k) fun _ => rfl) fun a ha => hj <| by
      rw [map_zero]
      exact (hjw _).trans ((hj₀ a).symm.trans (by rw [ha, map_zero]))
  obtain ⟨i₁, hi₁⟩ := w₁.exists_hom_of_surjective hw₁
    (w.compHom T.ι₁ (χ := (C.res₁ K).restrictScalars k) fun _ => rfl) fun a ha => hj <| by
      rw [map_zero]
      exact (hjw _).trans ((hj₁ a).symm.trans (by rw [ha, map_zero]))
  exact ⟨⟨Q₀, Q₁, Q, i₀, i₁⟩, ⟨δ₀, δ₁, δ, hδ₀, hδ₁, hδ,
    isRestriction_of_surjective c.isRestriction₀ hw₀ hi₀ e₀ e,
    isRestriction_of_surjective c.isRestriction₁ hw₁ hi₁ e₁ e⟩,
    ⟨w₀, w₁, w, AlgHom.ext fun a => (hi₀ a).symm, AlgHom.ext fun a => (hi₁ a).symm⟩, e₀, e₁⟩

end MainEquivalence
