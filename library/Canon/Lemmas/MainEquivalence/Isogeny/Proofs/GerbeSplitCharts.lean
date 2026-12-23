import Canon.LanglandsStatement.StackLine.Operations
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.GerbeCharts
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.SplitCharts
import Canon.Lemmas.MainEquivalence.Isogeny.SmoothBundle
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.TargetCharts

/-!
# Split charts of gerbes of square roots over stacks of bundles

An isogeny of reductive groups gives a central covering of gerbes of square roots over the stacks of
bundles. The charts of bundles with a square root and a generator of it are split and reach every
point.

## Main results

* `SatakeTheory.MainEquivalence.isLocallyReached_of_isRootedPoint`: charts with generators of roots.
* `SatakeTheory.MainEquivalence.exists_splitCharts`: isogenies.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra
  LanglandsTheory.BunPicard LanglandsStatement
open _root_.MainEquivalence (IsIsogeny)
open SatakeTheory.CoarseFunctor (hasAffineDiagonal_squareRootGerbe hasInfinitesimalLifting_of_smooth
  smooth_of_hom exists_smooth_coproduct_of_lifting)
open SatakeTheory.CoarseFunctor.Presentation (IsRootedPoint exists_isRootedPoint span_square_self)

namespace SatakeTheory.MainEquivalence

section Rooted

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- A square root with a generator lifts along square-zero thickenings when the point under it
does. -/
theorem hasInfinitesimalLifting_of_span_eq_top (h2 : IsUnit (2 : k)) {P : SquareRootPoint L}
    {δ : P.root} (hδ : Submodule.span (X.p.obj P.point) {δ} = ⊤)
    (hP : X.HasInfinitesimalLifting P.point) : (squareRootGerbe L).HasInfinitesimalLifting P := by
  obtain ⟨μ, hμ, -⟩ := SquareRootPoint.exists_hom_ofGenerator (he := span_square_self P hδ) P (𝟙 _)
    δ hδ (L.map_id _ _).symm
  refine hasInfinitesimalLifting_of_smooth
    (SquareRootPoint.hasInfinitesimalLifting_ofGenerator h2 (span_square_self P hδ) hP) μ ?_
  have h : X.p.map μ.point = 𝟙 (X.p.obj P.point) := (congrArg X.p.map hμ).trans (X.p.map_id _)
  change (X.p.map μ.point).hom.toRingHom.Smooth
  rw [h]
  exact RingHom.Smooth.id _

/-- **Charts with generators of roots** reach the square roots over the points that the charts under
them reach. -/
theorem isLocallyReached_of_isRootedPoint {ι : Type w} {a : ι → X.obj} {b : ι → SquareRootPoint L}
    {m : ∀ i, a i ⟶ (b i).point} {δ : ∀ i, (b i).root} (hb : ∀ i, IsRootedPoint (m i) (δ i))
    {x : SquareRootPoint L} (hx : X.IsLocallyReached RingHom.Smooth a x.point) :
    (squareRootGerbe L).IsLocallyReached RingHom.Smooth b x := fun q => by
  obtain ⟨c, m', hm, ⟨q₀, hq₀⟩, i, ⟨n⟩⟩ := hx q
  obtain ⟨Q₀, μ₀, e, hμ₀⟩ := x.exists_lift_iso (X.p.map m')
  obtain ⟨χ₀, -, -⟩ := X.exists_factor m' μ₀.point e.hom hμ₀
  let q₁ : PrimeSpectrum (X.p.obj Q₀.point) := PrimeSpectrum.comap e.inv.hom.toRingHom q₀
  obtain ⟨y, ψ, hψ⟩ := exists_dual_apply_notMem (M := Q₀.root) q₁
  obtain ⟨Q₁, μ₁, e₁, h₁, hs, q₂, hq₂⟩ :=
    CoarseFunctor.Joint.exists_away (X := squareRootGerbe L) Q₀ (q := q₁) (g := ψ y) hψ
  have hu : IsUnit ((X.p.map μ₁.point).hom (ψ y)) := by
    have := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (ψ y))
      (ψ y)).map e₁.hom.hom
    exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h₁) (ψ y)).symm ▸ this
  obtain ⟨g, -, -⟩ := (hb i).existsUnique (n ≫ χ₀ ≫ μ₁.point) (μ₁.root y)
    (span_singleton_eq_top μ₁.root μ₁.root_smul μ₁.span_range_root y ψ hu)
  have hc : (X.p.map (μ₀.point ≫ μ₁.point)).hom.toRingHom =
      ((X.p.map μ₁.point).hom.toRingHom.comp e.hom.hom.toRingHom).comp (X.p.map m').hom.toRingHom :=
    congrArg (fun f : X.p.obj x.point ⟶ X.p.obj (Q₁ : SquareRootPoint L).point => f.hom.toRingHom)
      ((X.p.map_comp _ _).trans ((congrArg (· ≫ _) hμ₀).trans (Category.assoc _ _ _)))
  refine ⟨Q₁, μ₀ ≫ μ₁, ?_, ⟨q₂, ?_⟩, i, ⟨g⟩⟩
  · change (X.p.map (μ₀.point ≫ μ₁.point)).hom.toRingHom.Smooth
    rw [hc]
    exact hm.comp ((RingHom.Smooth.of_bijective (CommAlgCat.algEquivOfIso e).bijective).comp hs)
  · change PrimeSpectrum.comap (X.p.map (μ₀.point ≫ μ₁.point)).hom.toRingHom q₂ = q
    have h : PrimeSpectrum.comap (e.hom ≫ e.inv).hom.toRingHom q₀ = q₀ := by
      rw [e.hom_inv_id]
      rfl
    rw [hc, ← hq₀]
    exact congrArg (PrimeSpectrum.comap (X.p.map m').hom.toRingHom)
      ((congrArg (PrimeSpectrum.comap e.hom.hom.toRingHom) hq₂).trans h)

end Rooted

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁}
  [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

/-- **Central coverings of gerbes of square roots given by an isogeny have split charts.** -/
theorem exists_splitCharts (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (h : IsIsogeny P₁ P₂ φ f) {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
    {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
    {e : StackLine.Iso L₁ (L₂.pullback (bunStackMap X (isogenyHom φ)))} {Γ : Type*} [Group Γ]
    {ρ : Γ →* (squareRootGerbe L₁).baseCenter} {Ξ : Type*}
    {t : Ξ → (squareRootGerbe L₁).toBasedCategory ⥤ᵇ (squareRootGerbe L₁).toBasedCategory}
    {θ : ∀ ξ, squareRootGerbeMap (bunStackMap X (isogenyHom φ)) e ⟶ (t ξ).comp _}
    (hT : IsCentralCovering ρ θ) :
    ∃ (J : Type (u + 1)) (c : J → (squareRootGerbe L₁).obj),
      (∀ i, IsSplitChart hT.map_centre θ (c i)) ∧
        ∀ x, (squareRootGerbe L₁).IsLocallyReached RingHom.Smooth c x := by
  let _ : HasDerivedCategory.{u + 1} X.left.Modules := HasDerivedCategory.standard _
  let _ : HasDerivedCategory.{u + 1} (ModuleCat.{u} (CommRingCat.of k)) :=
    HasDerivedCategory.standard _
  obtain ⟨-, -, hΔ, hd, -⟩ := bunG_isSmooth_algebraicStack_proved X H₁ h₁
  obtain ⟨I, a, hsm, hlift, ha⟩ := exists_smooth_bunCharts hΔ hd
  choose b m δ hb hm using fun i => exists_isRootedPoint L₁ (a i)
  refine ⟨ULift.{u + 1} I, fun i => b i.down, fun i => ?_, fun x p => ?_⟩
  · have : Algebra.Smooth k ((bunStack X (hopfGroup k H₁)).p.obj (a i.down)) := hsm i.down
    have : Algebra.Smooth k ((bunStack X (hopfGroup k H₁)).p.obj (b i.down).point) :=
      smooth_of_hom (m i.down) (hm i.down)
    have hl := hasInfinitesimalLifting_isogeny h₁ h₂ h
      (hasInfinitesimalLifting_of_smooth (hlift i.down) (m i.down) (hm i.down))
    let P : (squareRootGerbe L₂).obj :=
      (squareRootGerbeMap (bunStackMap X (isogenyHom φ)) e).obj (b i.down)
    have : Algebra.Smooth k ((squareRootGerbe L₂).p.obj P) := this
    have hP : (squareRootGerbe L₂).HasInfinitesimalLifting P :=
      hasInfinitesimalLifting_of_span_eq_top (isUnit_iff_ne_zero.2 (two_ne_zero (α := k)))
        (span_transportModule_eq_top rfl _ (hb i.down).span_eq_top) hl
    have : Algebra.FiniteType k ((squareRootGerbe L₁).p.obj (b i.down)) :=
      inferInstanceAs (Algebra.FiniteType k ((bunStack X (hopfGroup k H₁)).p.obj (b i.down).point))
    exact hT.isSplitChart (c := b i.down) (hasAffineDiagonal_squareRootGerbe L₁)
      (hasAffineDiagonal_squareRootGerbe L₂) (fun y => by
        obtain ⟨y', g, hy, -⟩ := SquareRootPoint.exists_descended y
          (BunG.exists_descend_bunStack X h₁ y.point)
        exact ⟨y', g, hy⟩)
      fun y => exists_smooth_coproduct_of_lifting h₂ L₂ hP y
  · obtain ⟨y, n, hn, hp, i, hi⟩ := isLocallyReached_of_isRootedPoint hb (ha _) p
    exact ⟨y, n, hn, hp, ⟨i⟩, hi⟩

end SatakeTheory.MainEquivalence

end
