import Canon.Lemmas.MainEquivalence.Chart.AtlasRoots
import Canon.Lemmas.MainEquivalence.Chart.FrameChart
import Canon.Lemmas.MainEquivalence.Chart.RootGluing

/-!
# Weighted coordinates at a bundle of the torus

A frame of a bundle of the torus on a curve and linear forms at the simple roots give a covector of
the stack of bundles. There is an adapted chart of the gerbe of square roots at this covector, and
the bundles along cocycles of the positive roots are a slice of it.

## Main result

* `LanglandsStatement.TorusFrame.RootCocycles.exists_rootWeighted`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Module RightComodule
open HopfAlgebra TensorProduct ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry
open DerivedGeometry.ClassicalPrestack ClassicalLanglands.BunG.TwoChartTorsor BunUnipotent
open HopfAlgebra.AffineTorsor (translateLeft unit)
open LanglandsSpectral (FamilyAlong)
open SatakeTheory.CoarseFunctor
open Multiplicative (ofAdd)

namespace LanglandsStatement.TorusFrame.RootCocycles

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F} {ι Y : Type u} [Fintype ι]
  [AddCommGroup Y] {D : CellDatum k H ι Λ Y} (c : w.RootCocycles D)
  (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))

/-- **Weighted coordinates at the bundle of a point of the torus**, for a linear form `f` at the
simple roots: the bundles along cocycles of the positive roots are the locus where the coordinates
of weight at most zero vanish. -/
theorem exists_rootWeighted (hG : IsReductive k H) (hD : D.torus = P.torus) {b : D.P.Base}
    (hb : P.HasBasedRootDatum D.P b) (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i})
    {T₀ : TwoChartTorsor H w.curve k} {F₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) w.curve k}
    (r : FamilyAlong P.torus T₀ F₀) {e₀ : Module.End k T₀.P₀} {e₁ : Module.End k T₀.P₁}
    {e : Module.End k T₀.P} {τ₀ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₀}
    {τ₁ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₁} (he : IsFamilyGrading T₀ e₀ e₁ e)
    (her : ∀ a χ, F₀.P.coaction.coact (r.hom.toAlgHom a) = r.hom.toAlgHom a ⊗ₜ .single χ 1 →
      r.hom.toAlgHom (e a) = ((-D.level b) χ : k) • r.hom.toAlgHom a)
    (hT : translateLeft (overlapPoint D w.point k) (T₀.ι₁.mapTrivialisation τ₁) =
      T₀.ι₀.mapTrivialisation τ₀)
    (he' : e = (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀)
      ((Int.castAddHom (k ⊗[k] w.curve.A)).comp (-D.level b), 0)).1)
    {l : ι → Dual k w.curve.A} (hl : ∀ j, w.coboundaries (D.P.root j) ≤ LinearMap.ker (l j))
    (hl₁ : ∀ j, l j ≠ 0 ↔ b.height j = 1) {f : Dual k (Module.End k T₀.P)}
    (hf : ∀ c a, f (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀) (c, a)).1 =
      ∑ j, l j (Algebra.TensorProduct.lid k w.curve.A (a j)))
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R) (_ : Algebra.Smooth k R)
      (d n : ℕ) (V : RootedChart L T₀ R d n) (s : ℕ) (t : Fin s → Atiyah T₀)
      (J : Fin s ↪ Fin (d + n)) (v : Fin (d + n) → k) (hv : ∀ i, V.weights i ≠ 1 → v i = 0),
      V.IsAdapted e f t J ∧
      (∀ i κ, IsKodairaSpencer V.toOrigin (V.coordinates.deriv i) κ → f κ = v i) ∧
      ∀ {a : BunUnipotentPoint P X F} {x : Fin c.number → a.borel.algebra},
        Function.Bijective (MvPolynomial.aeval (R := k) x) →
        w.IsGluedBy a (w.gluing D c.index c.value x) →
        ∀ {M : ModuleCat.{u}
            ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj a.groupPoint)}
          {hM : Module.Invertible _ M} {σ : M →ₗ[_] M →ₗ[_] L.module a.groupPoint}
          {hσ : Function.Surjective (TensorProduct.lift σ)},
        ∃ g : V.rootPoint ⟶ (⟨a.groupPoint, M, hM, σ, hσ⟩ : SquareRootPoint L),
          Function.Surjective ((squareRootGerbe L).p.map g).hom ∧
          RingHom.ker ((squareRootGerbe L).p.map g).hom.toRingHom = Ideal.span
            ((V.rootWeighted v hv).coord '' {i | (V.rootWeighted v hv).weight i ≤ 0}) ∧
          -∑ i, (V.rootWeighted v hv).value i •
            ((squareRootGerbe L).p.map g).hom ((V.rootWeighted v hv).coord i) =
              ∑ t, l (c.index t) (c.value t) • x t := by
  classical
  let η (j : Fin c.number) : nilpotentDerivations T₀.P :=
    ⟨_, cellDerivation_single_mem D (T₀.ι₀.mapTrivialisation τ₀) (c.index j) (-1 ⊗ₜ c.value j)⟩
  obtain ⟨R, _, _, _, _, d, n, V, s, t, J, hV, hη, hn⟩ := c.exists_isAdapted hG hD hb hpos L r he
    her hT he' (η := η) (fun _ ↦ rfl) hl hl₁ hf
  have hν (j : ι) : (-D.level b) (D.P.root j) = -(2 * b.height j) :=
    congrArg Neg.neg (D.level_root b j)
  have hf₀ := sup_extensions_le_ker hf hT hl
  have hf₂ (m : ℤ) (hm : m ≠ 2) : weightDerivations T₀.P e m ≤ LinearMap.ker f :=
    weightDerivations_le_ker_of_rootForm hf he' (fun j hj ↦ by rw [hν, (hl₁ j).1 hj]; rfl) hm
  have hv (i) (hi : V.weights i ≠ 1) : V.values f i = 0 :=
    ExponentialChart.values_eq_zero hV.map_action hf₂ he.isGrading.mem hi
  refine ⟨R, _, inferInstance, _, inferInstance, d, _, V, s, t, J, V.values f, hv, hV,
    fun i κ hκ ↦ V.apply_eq_values hV.map_action hf₂ hμ he hf₀ hκ, fun {a x} hx ha {M hM σ hσ} ↦ ?_⟩
  have hw (i : Fin c.number) : 0 < V.weight (i.castAdd n) := by
    obtain ⟨j, hj, h⟩ := hpos ▸ c.root_mem i
    exact (hη i).2 ▸ D.P.root.injective h ▸ hj
  obtain ⟨g, hg, hk, hgx⟩ := c.exists_hom_rootPoint hx ha (η := η) (fun R _ _ T₁ q x ↦
    isGluedBy_twist D hT c.index c.value (fun _ ↦ rfl) T₁ q x) V (fun i a ↦ by
      rw [← (hη i).1, V.pointDerivation_map]) hw (fun i ↦ (hn i).le) hv
      (M := M) (hM := hM) (s := σ) (hs := hσ)
  refine ⟨g, hg, hk, hgx.trans ?_⟩
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← neg_smul, hf, Finset.sum_eq_single (c.index t) (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp
  rfl

end LanglandsStatement.TorusFrame.RootCocycles
