import Canon.Lemmas.MainEquivalence.Chart.SubmersiveChart
import Canon.Lemmas.MainEquivalence.Connected.ClassFamily
import Canon.Lemmas.MainEquivalence.Connected.EulerCharacteristic
import Canon.Lemmas.MainEquivalence.GenusOne.ChartGenus
import Canon.Lemmas.MainEquivalence.GenusOne.FlatBundle
import Canon.Lemmas.MainEquivalence.GenusOne.NormalBundle
import Canon.Lemmas.MainEquivalence.Reduction.MemberSections

/-!
# Sections from a flat reduction

On a curve of genus one let a bundle be reduced to a subgroup, and let the reduction have a
connection.  If a central tangent vector of the subgroup is invertible on the normal representation,
the general deformations of the reduction have a normal bundle without first cohomology.  So they
induce the general bundles of the class, and a vector fixed by the subgroup gives sections of all.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.FamilyConnection.finrank_ker_eq`: flat bundles have the
  Euler characteristic zero.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_section_ne_zero_of_sameClass`: the sections.
-/

noncomputable section

universe u

open AlgebraicGeometry AlgebraicSet CategoryTheory CurveField HopfAlgebra LanglandsSpectral Module
  TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open SatakeTheory.CoarseFunctor (exists_isSubmersiveAt)
open SatakeTheory.CoarseFunctor.Presentation (exists_algHom_ne_zero restriction)
open SatakeTheory.MainEquivalence (curveGenus genus_eq_curveGenus)

attribute [local instance] AffineTorsor.rowsModule

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {n m l : ℕ} {c : Fin n → Fin n → H}
  {E F : TwoChartTorsor H C.toTwoChartCurve k} {U₀ : TwoChartTorsor H' C.toTwoChartCurve k}

/-- **A flat bundle on a curve of genus one** has the Euler characteristic zero. -/
theorem FamilyConnection.finrank_ker_eq (hX : curveGenus X = 1)
    {Q : C.toTwoChartCurve.CoordinateFields} {y₀ : C.toTwoChartCurve.A₀}
    {y₁ : C.toTwoChartCurve.A₁} (hy₀ : Q.D₀ y₀ = 1) (hy₁ : Q.D₁ y₁ = 1)
    (conn : FamilyConnection Q E) (hc : FDComod.IsComatrix (k := k) c) :
    finrank k (LinearMap.ker (E.scaledCech c 1)) =
      finrank k (E.P.rows c ⧸ LinearMap.range (E.scaledCech c 1)) := by
  have := C.isDedekindDomain₀ k
  have := C.isDedekindDomain₁ k
  let K := FractionRing C.toTwoChartCurve.A
  let e := Algebra.TensorProduct.lid k C.toTwoChartCurve.A
  have hψ : TwoChartCurve.IsFunctionField ((IsScalarTower.toAlgHom k C.toTwoChartCurve.A
      K).comp e.toAlgHom) :=
    ⟨(IsFractionRing.injective _ _).comp e.injective, fun z ↦ by
      obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective C.toTwoChartCurve.A z
      exact ⟨e.symm a, e.symm b, by simpa using h.symm⟩⟩
  exact conn.finrank_ker_scaledCech hψ hc hy₀ hy₁ ((genus_eq_curveGenus C K).trans hX)

variable [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]

/-- Bundles of one class are members of one family over a smooth domain. -/
theorem exists_family_of_sameClass (hG : IsReductive k H) (e : Model E) (f : Model F)
    (h : BunPoint.SameClass (⟨.of k k, e.E⟩ : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))
      ⟨.of k k, f.E⟩) : ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R)
      (_ : Algebra.Smooth k R) (T : TwoChartTorsor H C.toTwoChartCurve R) (z₀ z₁ : R →ₐ[k] k),
      Nonempty (Hom z₀ T E) ∧ Nonempty (Hom z₁ T F) := by
  obtain ⟨w, hw, hs, -, ⟨m⟩, ⟨m'⟩⟩ := h.exists_isVersalFamily C hG Function.bijective_id
  exact ⟨w.algebra, inferInstance, hw, inferInstance, hs, (restriction C w).family, m.map.hom,
    m'.map.hom, ⟨(restriction C w).hom ⟨E, e.q₀, e.q₁, e.isRealisation⟩ m⟩,
    ⟨(restriction C w).hom ⟨F, f.q₀, f.q₁, f.isRealisation⟩ m'⟩⟩

variable [Algebra.FinitePresentation k H'] [ConnectedSpace (PrimeSpectrum H')]

/-- **Sections from a flat reduction**: on a curve of genus one let a class contain a bundle with a
reduction to a subgroup that has a connection.  A vector fixed by the subgroup gives sections of all
bundles of the class. -/
theorem exists_section_ne_zero_of_sameClass (hG : IsReductive k H) (hH' : IsReductive k H')
    (hX : curveGenus X = 1) (e : Model E) (f : Model F)
    (h : BunPoint.SameClass (⟨.of k k, e.E⟩ : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))
      ⟨.of k k, f.E⟩) {π : H →ₐc[k] H'} (hπ : Function.Surjective π)
    (r : FamilyAlong π F U₀) {Q : C.toTwoChartCurve.CoordinateFields} {y₀ : C.toTwoChartCurve.A₀}
    {y₁ : C.toTwoChartCurve.A₁} (hy₀ : Q.D₀ y₀ = 1) (hy₁ : Q.D₁ y₁ = 1)
    (conn : FamilyConnection Q U₀)
    {b : Module.Basis (Fin m) k (PointDerivation k H)} {a : Fin m → Fin m → H}
    {d : Fin l → Fin l → H'} {M : Matrix (Fin m) (Fin l) k} (hM : IsNormalMatrix π b a d M)
    {ζ : PointDerivation k H'} (hζ : adjointCoact k H' ζ = ζ ⊗ₜ 1)
    (hζd : IsUnit (Matrix.of fun i j ↦ PointDerivation.toForm k H' ζ (d i j)))
    (hc : FDComod.IsComatrix (k := k) c) {v : Fin n → k} (hv₀ : v ≠ 0)
    (hv : ∀ j, ∑ i, v i • π (c i j) = algebraMap k H' (v j)) :
    ∃ s, s ≠ 0 ∧ E.scaledCech c 1 s = 0 := by
  have : Algebra.Smooth k H := hG.1
  have : Algebra.Smooth k H' := hH'.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨μ', hμ'⟩ := hH'.exists_isNormalizedIntegral
  -- a general member of a submersive family of reductions
  let K := FractionRing C.toTwoChartCurve.A
  have := C.toTwoChartCurve.isCurveField K
  obtain ⟨R, _, _, _, _, z, V, q, hq⟩ := exists_isSubmersiveAt hH' U₀
  obtain ⟨x, hx, hxV⟩ := exists_surjective_cech_of_connection hμ'
    ((genus_eq_curveGenus C K).trans hX) hy₀ hy₁ conn hq hM.isComatrix_normal hζ hζd
  obtain ⟨w, hw⟩ := exists_algHom_ne_zero (k := k) fun h ↦ hx h.eq_zero
  obtain ⟨U₁, ⟨p₁⟩⟩ := V.exists_hom w
  -- the induced family, and its Euler characteristic
  obtain ⟨T, F₁, ⟨q₀⟩, ⟨q₁⟩, ⟨r₁⟩⟩ := r.exists_induced_member hG q p₁
  obtain ⟨χ, hT⟩ := T.exists_eulerCharacteristic hc 1
  have h₀ := hT q₀
  have h₁ := hT q₁
  rw [(r.finrank_scaledCech_eq hc 1).1, (r.finrank_scaledCech_eq hc 1).2,
    conn.finrank_ker_eq hX hy₀ hy₁ (isComatrix_comp π hc), sub_self] at h₀
  rw [← h₀, sub_eq_zero, Nat.cast_inj] at h₁
  -- one family that contains this member and `E`
  obtain ⟨f₁⟩ := nonempty_model F₁
  obtain ⟨S, _, _, _, _, W, z₀, z₁, ⟨g₀⟩, ⟨g₁⟩⟩ :=
    exists_family_of_sameClass hG e f₁ (h.trans (Model.joined q₀ q₁ f f₁).sameClass)
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  exact r₁.exists_section_ne_zero hμ hπ hM hc g₁ g₀ (hxV w hw U₁ ⟨p₁⟩) hv₀ hv h₁

end ClassicalLanglands.BunG.TwoChartTorsor

end
