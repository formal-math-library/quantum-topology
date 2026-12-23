import Canon.Lemmas.MainEquivalence.CasselmanShalika.RadicalQuotients
import Canon.Lemmas.MainEquivalence.MovingDivisors.LoopsOverExtensions
import Canon.Lemmas.MainEquivalence.MovingDivisors.RelativeLoops

/-!
# Pairs of bundles with arrows from one bundle for a Borel subgroup

Two bundles for a reductive group come from a bundle for the Borel subgroup by loops, and these
loops are arcs of the Borel subgroup times translations. Then the second bundle comes from the first
one by translations times loops of the unipotent radical.

## Main results

* `SatakeTheory.MainEquivalence.exists_radical_hasLoops`
* `SatakeTheory.MainEquivalence.hasClass_induced_borel`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral HopfAlgebra MainEquivalence
open PartialBundle TensorProduct
open SatakeTheory.OneLabel SatakeTheory.OpenWindow
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {ι : Type u} {D : CellDatum k H ι Λ (Λ →+ ℤ)}
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus)
  (hinj : Function.Injective P.productHom) {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

include hev htor hinj hr in
/-- **Bundles with arrows from one bundle for the Borel subgroup.** Let `Q` and `Q₀` be bundles on
the part of the curve given by `B₁` and `B₀`, and let both of these come from `B` by arcs of the
Borel subgroup times translations. Then `Q₀` comes from `Q` by translations times loops of the
unipotent radical. If these loops are arcs, then `B₁` and `B₀` have the same classes, for the
translations of the second one. -/
theorem exists_radical_hasLoops {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
    {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X}
    {B B₁ B₀ Q Q₀ : BunPoint X (hopfGroup k H)} {f : S ⟶ B.algebra}
    {f₁ : S ⟶ B₁.algebra} {f₀ : S ⟶ B₀.algebra} {e : S ⟶ Q.algebra} {e₀ : S ⟶ Q₀.algebra}
    {β₁ : restriction (p := p) v B f ⟶ restriction v B₁ f₁}
    {β₀ : restriction (p := p) v B f ⟶ restriction v B₀ f₀} {w : B₁ ⟶ Q} {hw : f₁ ≫ w.map = e}
    {w₀ : B₀ ⟶ Q₀} {hw₀ : f₀ ≫ w₀.map = e₀} {γ : restriction (p := p) v Q e ⟶ restriction v Q₀ e₀}
    [IsIso γ.map] (hγ : (β₁ ≫ restrictionMap v w hw) ≫ γ = β₀ ≫ restrictionMap v w₀ hw₀)
    {J : Type u} [Fintype J] {F : J → FramedPoint B} {n : J → ℕ} {ν₁ ν₀ : Λ →+ ℤ}
    {g : J → ArcGroup k (H ⧸ P.borel) B₁.algebra} {g₀ : J → ArcGroup k (H ⧸ P.borel) B₀.algebra}
    (h₁ : HasLoops β₁ F fun j => Points.comap (borelMap P)
      (ArcGroup.toLoopGroup k (H ⧸ P.borel) B₁.algebra (g j)) *
        constantLoop k H B₁.algebra (P.loopPoint (n j • ν₁)))
    (h₀ : HasLoops β₀ F fun j => Points.comap (borelMap P)
      (ArcGroup.toLoopGroup k (H ⧸ P.borel) B₀.algebra (g₀ j)) *
        constantLoop k H B₀.algebra (P.loopPoint (n j • ν₀))) :
    ∃ (K : J → FramedPoint Q) (u : J → LoopGroup k H Q.algebra),
      (∀ j, (K j).point = testHom (β₁.map ≫ w.map) ≫ (F j).point) ∧
      (∀ j, ∀ a ∈ P.radical, (u j).val.ofConv a = 0) ∧
      HasLoops γ K (fun j => (DiscChange.ofUnit γ.map 1).loops H
        ((constantLoop k H Q.algebra (P.loopPoint (n j • (ν₁ - ν₀))))⁻¹ * u j)) ∧
      ∀ j, u j ∈ (ArcGroup.toLoopGroup k H Q.algebra).range →
        (torsorGrassmannian (hopfGroup k (H ⧸ P.borel))).map (w.map ≫ γ.map)
          (loopTorsorClass k (H ⧸ P.borel) B₁.algebra
            (ArcGroup.toLoopGroup k (H ⧸ P.borel) B₁.algebra (g j) *
              constantLoop k (H ⧸ P.borel) B₁.algebra
                (AffineGrassmannian.tPow k (H ⧸ P.borel) (borelCocharacter P ν₀) ^ n j))) =
        (torsorGrassmannian (hopfGroup k (H ⧸ P.borel))).map w₀.map
          (loopTorsorClass k (H ⧸ P.borel) B₀.algebra
            (ArcGroup.toLoopGroup k (H ⧸ P.borel) B₀.algebra (g₀ j) *
              constantLoop k (H ⧸ P.borel) B₀.algebra
                (AffineGrassmannian.tPow k (H ⧸ P.borel) (borelCocharacter P ν₀) ^ n j))) := by
  have h₁' := h₁.comp_restrictionMap w hw
  have h₀' := h₀.comp_restrictionMap w₀ hw₀
  obtain ⟨K, hK, hK'⟩ := h₁'.exists_framedPoints
  obtain ⟨o, ho, hc⟩ := hK' γ (hγ ▸ h₀')
  choose u hu hu' hu'' using fun j => exists_radical_quotient hev htor hinj hr (asIso γ.map)
    (pointsMap k (H ⧸ P.borel) (PowerSeries.mapAlgHom w.map.hom) (g j))
    (pointsMap k (H ⧸ P.borel) (PowerSeries.mapAlgHom w₀.map.hom) (g₀ j)) ν₁ ν₀ (n j)
  have e₁ {A A' : CommAlgCat.{u} k} (f : A ⟶ A') (g : ArcGroup k (H ⧸ P.borel) A) (ν : Λ →+ ℤ) :
      (DiscChange.ofUnit f 1).loops H (Points.comap (borelMap P)
        (ArcGroup.toLoopGroup k (H ⧸ P.borel) A g) * constantLoop k H A (P.loopPoint ν)) =
      Points.comap (borelMap P) (ArcGroup.toLoopGroup k (H ⧸ P.borel) A'
        (pointsMap k (H ⧸ P.borel) (PowerSeries.mapAlgHom f.hom) g)) *
          constantLoop k H A' (P.loopPoint ν) := by
    refine (DiscChange.loops_ofUnit_one f _).trans ((map_mul _ _ _).trans (congrArg₂ (· * ·) ?_
      (map_constantLoop k H f _)))
    exact congrArg (Points.comap (borelMap P))
      congr($((arcGroupToLoopGroup k (H ⧸ P.borel)).naturality f) g).symm
  have e₂ {A A' : CommAlgCat.{u} k} (f : A ⟶ A') (g : ArcGroup k (H ⧸ P.borel) A)
      (x : LoopGroup k (H ⧸ P.borel) k) : pointsMap k (H ⧸ P.borel) (mapCoeffAlgHom f.hom)
        (ArcGroup.toLoopGroup k (H ⧸ P.borel) A g * constantLoop k (H ⧸ P.borel) A x) =
      ArcGroup.toLoopGroup k (H ⧸ P.borel) A'
        (pointsMap k (H ⧸ P.borel) (PowerSeries.mapAlgHom f.hom) g) *
          constantLoop k (H ⧸ P.borel) A' x :=
    (map_mul _ _ _).trans (congrArg₂ (· * ·)
      congr($((arcGroupToLoopGroup k (H ⧸ P.borel)).naturality f) g).symm
      (map_constantLoop k (H ⧸ P.borel) f x))
  refine ⟨K, u, hK, hu, ⟨o, ho, fun j => ?_⟩, fun j hj => ?_⟩
  · refine (congrArg ((K j).HasClass _) (Eq.trans ?_ ((hu' j).trans ?_))).mp (hc j)
    · exact congrArg (loopTorsorClass k H _) (congrArg₂ (fun x y => x⁻¹ * y)
        ((congrArg _ (e₁ ..)).trans (DiscChange.loops_ofUnit_one _ _)) (e₁ ..))
    · exact congrArg (loopTorsorClass k H _) (DiscChange.loops_ofUnit_one _ _).symm
  · have : Algebra.FinitePresentation k (H ⧸ P.borel) :=
      Algebra.FinitePresentation.of_finiteType.1 inferInstance
    refine (Functor.map_comp_apply _ w.map γ.map _).trans ?_
    refine (congrArg _ ((map_loopTorsorClass k (H ⧸ P.borel) w.map _).trans
      (congrArg (loopTorsorClass k (H ⧸ P.borel) _) (e₂ w.map (g j) _)))).trans ?_
    refine (map_loopTorsorClass k (H ⧸ P.borel) γ.map _).trans ((hu'' j hj).trans ?_)
    exact ((map_loopTorsorClass k (H ⧸ P.borel) w₀.map _).trans
      (congrArg (loopTorsorClass k (H ⧸ P.borel) _) (e₂ w₀.map (g₀ j) _))).symm

include hev htor in
/-- The classes of induced modifications of bundles for the Borel subgroup. -/
theorem hasClass_induced_borel {B : BunPoint X P.borelGroup} {F : FramedPoint B}
    {A : CommAlgCat.{u} k} {J : Type u} [Fintype J] {y : J → (testScheme B.algebra ⟶ X)}
    {M : Modification A y B.torsor} {g : ArcGroup k (H ⧸ P.borel) A} {ν : Λ →+ ℤ} {n : ℕ}
    (h : F.HasClass (H := H ⧸ P.borel) M (loopTorsorClass k (H ⧸ P.borel) A
      (ArcGroup.toLoopGroup k (H ⧸ P.borel) A g * constantLoop k (H ⧸ P.borel) A
        (AffineGrassmannian.tPow k (H ⧸ P.borel) (borelCocharacter P ν) ^ n)))) :
    (F.induced P.borelInclusion).HasClass (H := H) (M.induced P.borelInclusion)
      (loopTorsorClass k H A (Points.comap (borelMap P) (ArcGroup.toLoopGroup k (H ⧸ P.borel) A g) *
        constantLoop k H A (P.loopPoint (n • ν)))) := by
  have : Algebra.FinitePresentation k (H ⧸ P.borel) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have h₁ := h.induced (r := borelMap P)
  rw [map_mul, comap_constantLoop hev htor] at h₁
  exact h₁

end SatakeTheory.MainEquivalence

end
