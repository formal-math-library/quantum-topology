import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.FamilyTransport
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.CurveTorsor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PathTransport
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TaylorPath

/-!
# Taylor expansions over a chart

Let a torsor with connection on a curve be given over a chart by expansions at a point, in a frame
at the point.  Transported to an infinitesimal neighbourhood of the point, the functions on the
torsor over the chart are the values of their expansions in the transported frame.

## Main definitions

* `SatakeTheory.CoarseFunctor.HasTaylorExpansion`: expansions are the transport.

## Main results

* `SatakeTheory.CoarseFunctor.hasTaylorExpansion_of_value`: it is enough to look at the point.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory LaurentSeries ClassicalLanglands DerivedGeometry
open HopfAlgebra MonoidalCategory TensorProduct RightComodule LanglandsStatement
open DeRhamCrystal (parameters IsParameterClose Transport)
open AlgebraicGeometry.SchemeTorsor (ConnectionAlongFst)
open LanglandsSpectral (chartRestriction)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open SatakeTheory.CoarseFunctor.Krichever (map_eq_of_map_eq transport_path)

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H]

/-- **Taylor expansions are the transport**: on every infinitesimal neighbourhood `z` of the point
`x₀` with coordinate `s`, the functions on the torsor over the chart `q` are given by their
expansions `ε`, in the frame transported from the trivialisation `t₀` at `x₀`. -/
def HasTaylorExpansion (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
    {x₀ q : ReductionPoint X}
    (t₀ : AffineTorsor.Hom (Algebra.ofId k _) (AffineTorsor.unit k H)
      (pointRestriction A x₀).torsor)
    (e : q.1.obj →ₐ[k] k⸨X⸩)
    (ε : (pointRestriction A q).torsor.A →ₐ[k] A.toBunPoint.algebra⸨X⸩ ⊗[k] H) : Prop :=
  ∀ (z : ReductionPoint X) (ρ : x₀ ⟶ z) (ν : q ⟶ z) (s : z.1.obj) (N : ℕ), s ^ N = 0 →
    (∀ f, ν.1.hom.hom f = ∑ j ∈ Finset.range N, (e f).coeff j • s ^ j) →
    ∀ (a : (pointRestriction A q).torsor.A) (n : ℕ) (y : Fin n → A.toBunPoint.algebra⸨X⸩)
      (g : Fin n → H), ε a = ∑ i, y i ⊗ₜ g i →
        (transportedMap (𝟙 A) ν).toAlgHom a =
          ∑ i, algebraMap (A.toBunPoint.algebra ⊗[k] z.1.obj) (pointRestriction A z).torsor.A
              (∑ j ∈ Finset.range N, (y i).coeff j ⊗ₜ (s ^ j)) *
            (transportedMap (𝟙 A) ρ).toAlgHom (t₀.toAlgHom (g i))

variable {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {x₀ q : ReductionPoint X}
  {D : Derivation k q.1.obj q.1.obj} {e : q.1.obj →ₐ[k] k⸨X⸩} {h : k⸨X⸩}
  {δ : Derivation k (chartRestriction q A).torsor.A (chartRestriction q A).torsor.A}
  {ε : (chartRestriction q A).torsor.A →ₐ[k] A.toBunPoint.algebra⸨X⸩ ⊗[k] H}

/-- **The end of a path that moves with the connection** and begins at an image of the point is the
transport. -/
theorem transportedMap_eq_of_path {d : Derivation k (pointValues q A.toBunPoint.algebra)
      (pointValues q A.toBunPoint.algebra)} (hdR : ∀ s : A.toBunPoint.algebra, d (s ⊗ₜ 1) = 0)
    (hδ : (chartRestriction q A).torsor.IsConnectionOver d δ)
    (hC : A.connection.HasDerivation (chartRestriction q A) δ) {z : ReductionPoint X}
    (ρ : x₀ ⟶ z) (ν : q ⟶ z) (ν₀ : q ⟶ x₀) {s : (pointRestriction A z).torsor.A}
    (hs : IsNilpotent s) {c : Polynomial (pointRestriction A z).torsor.A}
    {p : (chartRestriction q A).torsor.A →ₐ[k] Polynomial (pointRestriction A z).torsor.A}
    (hp : ∀ a, Polynomial.derivative (p a) = Polynomial.C s * c * p (δ a))
    (h₀ : ∀ a, (transportedMap (𝟙 A) ρ).toAlgHom ((transportedMap (𝟙 A) ν₀).toAlgHom a) =
      (p a).coeff 0)
    (h₁ : ∀ b : pointValues q A.toBunPoint.algebra,
      (transportedMap (𝟙 A) ν).toAlgHom (algebraMap _ _ b) = (p (algebraMap _ _ b)).eval 1)
    (a : (chartRestriction q A).torsor.A) :
    (transportedMap (𝟙 A) ν).toAlgHom a = (p a).eval 1 := by
  let r := chartRestriction q A
  let U := (pointRestriction A z).torsor
  let F₀ : r.torsor.A →ₐ[k] U.A :=
    (transportedMap (𝟙 A) ρ).toAlgHom.comp (transportedMap (𝟙 A) ν₀).toAlgHom
  let F₁ : r.torsor.A →ₐ[k] U.A := ((Polynomial.aeval (R := U.A) 1).restrictScalars k).comp p
  have hF₁ (a) : F₁ a = (p a).eval 1 := by simp [F₁]
  have ht := map_transportedMap_point A ν (AlgHom.id k U.A) rfl (isParameterClose_point_map ν _)
  have hu := map_transportedMap_point A ρ (AlgHom.id k U.A) rfl (isParameterClose_point_map ρ _)
  have hv := map_transportedMap_point A ν₀ (transportedMap (𝟙 A) ρ).toAlgHom rfl
    (isParameterClose_point_map ν₀ _)
  have hproj : (algHomEquivSpec F₁ ≫ r.point) ≫ A.toBunPoint.torsor.proj =
      algHomEquivSpec (((AlgHom.id k U.A).comp (IsScalarTower.toAlgHom k _ U.A)).comp
        (Algebra.TensorProduct.map (AlgHom.id k A.toBunPoint.algebra) ν.1.hom.hom)) ≫
          parameterLift q A.toBunPoint.algebra :=
    (ConnectionAlongFst.algHomEquivSpec_point_proj r F₁).trans
      (congrArg (algHomEquivSpec · ≫ parameterLift q A.toBunPoint.algebra) (AlgHom.ext fun b =>
        (hF₁ _).trans ((h₁ b).symm.trans ((transportedMap (𝟙 A) ν).map_algebraMap b))))
  have key : (transportedMap (𝟙 A) ν).toAlgHom = F₁ := by
    refine r.algHom_ext ?_ (AlgHom.ext fun b => (h₁ b).trans (hF₁ _).symm)
    exact ht.symm.trans (map_eq_of_map_eq hu hv (fun h => transport_path
      (extendsConnection_connectionTransport A) hC hdR hδ.apply_algebraMap hs hp h₀ hF₁ hproj h) _)
  rw [key, hF₁]

/-- **Expansions in a frame at the point are the transport.** -/
theorem hasTaylorExpansion_of_value
    (hε : IsTorsorExpansion (P := (chartRestriction q A).torsor) e h δ ε)
    (hreg : ∀ a, ε a ∈
      (Algebra.TensorProduct.map (regularSeries k A.toBunPoint.algebra).val (AlgHom.id k H)).range)
    (hδ : (chartRestriction q A).torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ)
    (hC : A.connection.HasDerivation (chartRestriction q A) δ) {h' : k⸨X⸩} (hh : h' * h = 1)
    (hh' : ∀ m < 0, h'.coeff m = 0)
    {t₀ : AffineTorsor.Hom (Algebra.ofId k _) (AffineTorsor.unit k H)
      (pointRestriction A x₀).torsor} {ν₀ : q ⟶ x₀}
    (ht₀ : ∀ (a : (pointRestriction A q).torsor.A) (n : ℕ) (y : Fin n → A.toBunPoint.algebra⸨X⸩)
      (g : Fin n → H), ε a = ∑ i, y i ⊗ₜ g i → (transportedMap (𝟙 A) ν₀).toAlgHom a =
        ∑ i, algebraMap (A.toBunPoint.algebra ⊗[k] x₀.1.obj) (pointRestriction A x₀).torsor.A
          ((y i).coeff 0 ⊗ₜ 1) * t₀.toAlgHom (g i)) :
    HasTaylorExpansion A t₀ e ε := by
  intro z ρ ν s N hs hν
  let B : A.toBunPoint.algebra ⊗[k] z.1.obj →ₐ[k] (pointRestriction A z).torsor.A :=
    IsScalarTower.toAlgHom k _ _
  obtain ⟨p, s, c, hs', hp, hpb, hpa⟩ := exists_chartPath hreg hε.map_derivation hh hh'
    hε.map_algebraMap hν hs B ((transportedMap (𝟙 A) ρ).toAlgHom.comp t₀.toAlgHom)
  have h₀ (a) : (transportedMap (𝟙 A) ρ).toAlgHom ((transportedMap (𝟙 A) ν₀).toAlgHom a) =
      (p a).coeff 0 := by
    obtain ⟨n, y, g, ha⟩ := TensorProduct.exists_sum_tmul_eq (ε a)
    rw [ht₀ a n y g ha, (hpa a n y g ha).1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, (transportedMap (𝟙 A) ρ).map_algebraMap, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  intro a n y g ha
  rw [transportedMap_eq_of_path (fun s => by simp) hδ hC ρ ν ν₀ hs' hp h₀ fun b =>
    ((transportedMap (𝟙 A) ν).map_algebraMap b).trans (hpb b).symm, (hpa a n y g ha).2]
  rfl

end SatakeTheory.CoarseFunctor

end
