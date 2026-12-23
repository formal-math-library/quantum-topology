import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.MainEquivalence.Covectors.FormCovectors
import Canon.Lemmas.MainEquivalence.Regular.BorelForm
import Canon.Lemmas.MainEquivalence.Regular.FrameDifferentials
import Canon.Lemmas.MainEquivalence.Regular.FramePoints
import Canon.Lemmas.MainEquivalence.Torsors.AdaptedFrames
import Canon.Lemmas.MainEquivalence.Torsors.FrameCovectors
import Canon.Lemmas.MainEquivalence.Uniformisation.MovedFrames
import Canon.MainEquivalence.MovedCovector

/-!
# Split covectors of bundles changed by a loop

Let a bundle on a curve with the covector of a split pair be changed by a loop at one point, the
product of a unipotent loop, a translation and an arc. The covector of the new bundle that agrees
with the given one off the point has the same differentials in the same rational frame, and the
translation is taken from the divisor.

## Main results

* `SatakeTheory.MainEquivalence.IsLoop.exists_of_isUniformizerAt`: the loops of a rational frame for
  another uniformiser.
* `SatakeTheory.MainEquivalence.IsMoved.isAdapted`: the adapted frame of the new bundle.
* `SatakeTheory.MainEquivalence.IsMoved.isCovectorAt`: **the covector of the new bundle.**
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  Opposite
open AlgebraicSet ClassicalLanglands CurveField
open ClassicalLanglands.BunG.TwoChartTorsor (AdjointForm)
open ClassicalLanglands.Picard (TwoChartCover)
open DerivedGeometry.ClassicalPrestack (Covector)
open LanglandsStatement (hopfGroup)
open Multiplicative (ofAdd)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)
open scoped KaehlerDifferential LaurentSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t t' : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  {ι Λ Y : Type u} [AddCommGroup Λ] [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base}
  {U : Subgroup (LoopGroup k H k)}

/-- The inverse of a rational point of the torus at a place. -/
theorem exists_inv_pointsMap_tor_eq (D : CellDatum k H ι Λ Y) (ht : IsUniformizerAt x t)
    {τ : Multiplicative Λ →* (FunctionField X)ˣ} {y : Y} (hy : ∀ χ, D.P.toLinearMap χ y =
      -ord (FunctionField.place x) (τ (ofAdd χ) : FunctionField X)) :
    ∃ c : ArcGroup k H k, (pointsMap k H (FunctionField.expansion ht)
      (D.tor ((Units.coeHom _).comp τ)))⁻¹ = ArcGroup.toLoopGroup k H k c * D.tpow (ofAdd y) := by
  obtain ⟨c, z, hz, hc⟩ := exists_pointsMap_tor_eq D ht τ⁻¹
  obtain rfl : z = y := (LinearMap.IsPerfPair.bijective_right D.P.toLinearMap).1
    (LinearMap.ext fun χ => (hz χ).trans (Eq.trans (by simp [ord_inv]) (hy χ).symm))
  refine ⟨c, (map_inv _ _).symm.trans (Eq.trans (congrArg _ ?_) hc)⟩
  refine (eq_inv_of_mul_eq_one_right ((torusPoint_mul _ _ _).symm.trans ?_)).symm
  exact (congrArg _ (MonoidHom.ext fun m => Units.mul_inv (τ m))).trans (torusPoint_one _)

section Uniformiser

variable [Finite ι] [D.P.IsReduced] [Module.Finite ℤ Λ] [Algebra.Smooth k H]

/-- A rational frame that is moved by a unipotent loop and a translation from a frame on the disc is
regular after a rational translation. -/
theorem exists_isRegularAt_of_isLoop (hsurj : Function.Surjective D.torus)
    (hU : U = ⊥ ∨ U = D.loopUnipotent b) {C : TwoChartCover X.hom}
    {B : Restriction C ⟨.of k k, T⟩} {p : B.family.RationalPoint (FunctionField.ofOverlap C)}
    {r : DiscFrame ht ⟨.of k k, T⟩} {u : LoopGroup k H k} (hu : u ∈ U) {y : Y}
    (h : IsLoop (.ofPoint B p) r (u * D.tpow (ofAdd y))) :
    ∃ (m : Points k H (FunctionField X)) (τ : Multiplicative Λ →* (FunctionField X)ˣ),
      (∀ {t'} (ht' : IsUniformizerAt x t'), pointsMap k H (FunctionField.expansion ht') m ∈ U) ∧
      (∀ χ, D.P.toLinearMap χ y =
        -ord (FunctionField.place x) (τ (ofAdd χ) : FunctionField X)) ∧
      (p.act (m * D.tor ((Units.coeHom _).comp τ))).IsRegularAt (FunctionField.place x) := by
  rcases hU with rfl | rfl
  · obtain rfl : u = 1 := hu
    have h₁ := FunctionField.ord_ofGerm ht
    let f : (FunctionField X)ˣ := Units.mk0 (FunctionField.ofGerm t) fun h => by simp [h] at h₁
    let τ : Multiplicative Λ →* (FunctionField X)ˣ := (zpowersHom _ f).comp
      (AddMonoidHom.toMultiplicative (-(D.P.toLinearMap.flip y).toAddMonoidHom))
    have hτ (χ) : D.P.toLinearMap χ y =
        -ord (FunctionField.place x) (τ (ofAdd χ) : FunctionField X) := by
      simp [τ, f, ord_inv, ord_zpow, h₁]
    obtain ⟨c, hc⟩ := exists_inv_pointsMap_tor_eq D ht hτ
    refine ⟨1, τ, fun ht' => by simp, hτ, (isRegularAt_act_iff ht _).2 ⟨r.act c⁻¹, ?_⟩⟩
    rw [one_mul, hc]
    exact isLoop_act_iff.2 (by simpa using h)
  · obtain ⟨m, hm, τ, hτ⟩ := p.exists_isRegularAt D b (FunctionField.place x)
    obtain ⟨r', hr'⟩ := (isRegularAt_act_iff ht _).1 hτ
    exact ⟨m, τ.toHomUnits, fun ht' => D.map_mem_rootSubgroup _ hm,
      toLinearMap_eq_neg_ord_of_isLoop hsurj hu h hm hr', hτ⟩

/-- **The loops of a rational frame do not depend on the uniformiser.** -/
theorem IsLoop.exists_of_isUniformizerAt (hsurj : Function.Surjective D.torus)
    (hU : U = ⊥ ∨ U = D.loopUnipotent b) {s : RationalFrame X ⟨.of k k, T⟩}
    {r : DiscFrame ht ⟨.of k k, T⟩} {u : LoopGroup k H k} (hu : u ∈ U) {y : Y}
    (h : IsLoop s r (u * D.tpow (ofAdd y))) (ht' : IsUniformizerAt x t') :
    ∃ (r' : DiscFrame ht' ⟨.of k k, T⟩), ∃ u' ∈ U, IsLoop s r' (u' * D.tpow (ofAdd y)) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  let B := restriction C ⟨.of k k, T⟩
  obtain ⟨p, rfl⟩ := (bijective_ofPoint B).2 s
  obtain ⟨m, τ, hm, hτ, hp⟩ := exists_isRegularAt_of_isLoop hsurj hU hu h
  obtain ⟨c, hc⟩ := exists_inv_pointsMap_tor_eq D ht' hτ
  obtain ⟨r', hr'⟩ := (isRegularAt_act_iff ht' _).1 hp
  refine ⟨r'.act c, D.tpow (ofAdd y) * (pointsMap k H (FunctionField.expansion ht') m)⁻¹ *
    (D.tpow (ofAdd y))⁻¹, ?_, isLoop_act_iff.2 ?_⟩
  · rcases hU with rfl | rfl
    · obtain h : pointsMap k H (FunctionField.expansion ht') m = 1 := hm ht'
      simp [h]
    · exact D.tpow_loopUnipotent b _ (inv_mem (hm ht'))
  · rw [map_mul, mul_inv_rev, hc] at hr'
    simpa [mul_assoc] using hr'

end Uniformiser

/-- The places of distinct rational points are distinct. -/
theorem _root_.ClassicalLanglands.FunctionField.place_injective :
    Function.Injective (FunctionField.place (X := X)) := fun x y h => by
  have := CurveBridge.isIntegral X.hom
  exact Over.OverMorphism.ext (ext_of_apply_closedPoint_eq X.hom (Over.w x) (Over.w y)
    (congrArg Subtype.val (CurveBridge.toPlace_injective X.hom h)))

section Moved

variable [Algebra.FiniteType k H] [Fintype ι]

omit [Fintype ι] in
/-- Every covector of the stack of bundles has a form in each rational frame. -/
theorem exists_isDifferential [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hG : IsReductive k H) (s : RationalFrame X ⟨.of k k, T⟩)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))) :
    ∃ φ, IsDifferential s ξ φ := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  let B := restriction C ⟨.of k k, T⟩
  obtain ⟨s, rfl⟩ := (bijective_ofPoint B).2 s
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨l, rfl⟩ := AdjointForm.exists_covector_eq (B := B) hμ ξ
  obtain ⟨φ, -, h⟩ := exists_differential hμ l s
  exact ⟨φ, h⟩

omit [Fintype ι] in
/-- The form of a moved covector in another frame. -/
theorem IsMoved.loopForm_act {r : DiscFrame ht ⟨.of k k, T⟩}
    {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}
    {g : LoopGroup k H k} {F : Glueing (r.offPoint.move (loopSection k H (.of k k) g))}
    {ξ' : Covector (X := bunStack X (hopfGroup k H)) F.toBun} (h : IsMoved r ξ g ξ')
    (c : ArcGroup k H k) (v : tangentSpace k H k⸨X⸩) : loopForm ((discFrame F).act c) ξ' v =
      loopForm r ξ (tangentAdjoint (g * ArcGroup.toLoopGroup k H k c) v) := by
  refine (MainEquivalence.loopForm_act (discFrame F) c ξ' v).trans ((h _).trans ?_)
  rw [tangentAdjoint_mul]
  rfl

/-- The frame of the changed bundle is adapted. -/
theorem IsMoved.isAdapted (hU : ∀ y : Y, ∀ u ∈ U, D.tpow (ofAdd y) * u * (D.tpow (ofAdd y))⁻¹ ∈ U)
    {d d' : Place k (FunctionField X) →₀ (Λ →+ ℤ)} {r : DiscFrame ht ⟨.of k k, T⟩}
    {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}
    {s : RationalFrame X ⟨.of k k, T⟩} {η : ι → Ω[FunctionField X⁄k]}
    (hr : IsAdapted D ⊥ d η ξ s r) {u : LoopGroup k H k} (hu : u ∈ U) {y : Y} {c : ArcGroup k H k}
    {F : Glueing (r.offPoint.move (loopSection k H (.of k k)
      (u * D.tpow (ofAdd y) * ArcGroup.toLoopGroup k H k c)))}
    {ξ' : Covector (X := bunStack X (hopfGroup k H)) F.toBun}
    (hξ' : IsMoved r ξ (u * D.tpow (ofAdd y) * ArcGroup.toLoopGroup k H k c) ξ')
    (hd : ∀ m, d' (FunctionField.place x) m + D.P.toLinearMap m y = d (FunctionField.place x) m)
    {s' : RationalFrame X ⟨.of k k, F.torsor⟩} (hs : ∀ h, IsLoop s r h → IsLoop s' (discFrame F)
      ((u * D.tpow (ofAdd y) * ArcGroup.toLoopGroup k H k c)⁻¹ * h)) :
    IsAdapted D U d' η ξ' s' ((discFrame F).act c⁻¹) := by
  obtain ⟨u₀, y₀, f, hu₀, hy₀, hf, hl, h⟩ := hr
  obtain rfl : u₀ = 1 := hu₀
  let τ := D.tpow (ofAdd y)
  have hy : τ * D.tpow (ofAdd (y₀ - y)) = 1 * D.tpow (ofAdd y₀) := by
    rw [← map_mul, ← ofAdd_add, add_sub_cancel, one_mul]
  have h₁ : ArcGroup.toLoopGroup k H k c⁻¹ * (τ⁻¹ * u⁻¹ * τ * D.tpow (ofAdd (y₀ - y))) =
      (u * τ * ArcGroup.toLoopGroup k H k c)⁻¹ * (1 * D.tpow (ofAdd y₀)) := by
    rw [← hy, map_inv]
    group
  have h₂ : u * τ * ArcGroup.toLoopGroup k H k c * ArcGroup.toLoopGroup k H k c⁻¹ *
      (τ⁻¹ * u⁻¹ * τ * D.tpow (ofAdd (y₀ - y))) = 1 * D.tpow (ofAdd y₀) := by
    rw [mul_assoc _ (ArcGroup.toLoopGroup k H k c⁻¹), h₁, mul_inv_cancel_left]
  have h₃ : IsLoop s' ((discFrame F).act c⁻¹) (τ⁻¹ * u⁻¹ * τ * D.tpow (ofAdd (y₀ - y))) :=
    isLoop_act_iff.2 (by rw [h₁]; exact hs _ hl)
  have h₄ : τ⁻¹ * u⁻¹ * τ ∈ U := by
    have := hU (-y) _ (inv_mem hu)
    rwa [ofAdd_neg, map_inv, inv_inv] at this
  have h₅ (l : Λ →+ k⸨X⸩) (a : ι → k⸨X⸩) : loopForm ((discFrame F).act c⁻¹) ξ' (tangentAdjoint
      (τ⁻¹ * u⁻¹ * τ * D.tpow (ofAdd (y₀ - y))) (bigCellTangent D.isRootHom (l, a))) =
        ∑ i, (a i * FunctionField.expansion ht (f i)).coeff (-1) := by
    refine (hξ'.loopForm_act _ _).trans (Eq.trans ?_ (h l a))
    rw [← tangentAdjoint_mul_apply, h₂]
  refine ⟨τ⁻¹ * u⁻¹ * τ, y₀ - y, f, h₄, fun m => ?_, hf, h₃, h₅⟩
  rw [map_sub, ← hy₀, ← hd, add_sub_cancel_right]

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [D.P.IsReduced] [Module.Finite ℤ Λ]
  {b₀ : D.P.Base}

/-- **A split covector changed by a loop at one point.** -/
theorem IsMoved.isCovectorAt (hG : IsReductive k H) (hsurj : Function.Surjective D.torus)
    (hU : U = ⊥ ∨ U = D.loopUnipotent b) {p q : RootPair X D b₀} {r : DiscFrame ht ⟨.of k k, T⟩}
    {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}
    {s : RationalFrame X ⟨.of k k, T⟩} {η : ι → Ω[FunctionField X⁄k]}
    (hη : ∀ i : b₀.support, η i = p.form i) (hη' : ∀ i ∉ b₀.support, η i = 0)
    (hs : ∀ (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (t : X.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t),
      ∃ r : DiscFrame ht ⟨.of k k, T⟩, IsAdapted D ⊥ p.divisor η ξ s r)
    (hr : IsAdapted D ⊥ p.divisor η ξ s r) {u : LoopGroup k H k} (hu : u ∈ U) {y : Y}
    {c : LoopGroup k H k} (hc : c ∈ (ArcGroup.toLoopGroup k H k).range)
    {F : Glueing (r.offPoint.move (loopSection k H (.of k k) (u * D.tpow (ofAdd y) * c)))}
    {ξ' : Covector (X := bunStack X (hopfGroup k H)) F.toBun}
    (hξ' : IsMoved r ξ (u * D.tpow (ofAdd y) * c) ξ') (hf : q.form = p.form)
    (hd : ∀ m, q.divisor (FunctionField.place x) m + D.P.toLinearMap m y =
      p.divisor (FunctionField.place x) m)
    (hd' : ∀ z, z ≠ FunctionField.place x → q.divisor z = p.divisor z) :
    IsCovectorAt (T := F.torsor) U b₀.support q ξ' := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨c, rfl⟩ := hc
  obtain ⟨s', hs₁, hs₂⟩ := exists_rationalFrame_move s F
  obtain ⟨φ, hφ⟩ := exists_isDifferential hG s' ξ'
  have hU' (y : Y) (u) (hu : u ∈ U) : D.tpow (ofAdd y) * u * (D.tpow (ofAdd y))⁻¹ ∈ U := by
    rcases hU with rfl | rfl
    · obtain rfl : u = 1 := hu
      simp
    · exact D.tpow_loopUnipotent b _ hu
  have h := hξ'.isAdapted hU' hr hu (d' := q.divisor) hd hs₁
  obtain rfl := h.eq_rootDifferential hφ
  refine ⟨s', η, fun i => by rw [hη, hf], hη', fun z t' ht' => ?_⟩
  have hD := D_ne_zero_of_ord_eq_one _ (FunctionField.ord_ofGerm ht')
  by_cases hz : z = x
  · subst hz
    obtain ⟨u', y', -, hu', hy', -, hl, -⟩ := h
    obtain ⟨r', u'', hu'', hl'⟩ := hl.exists_of_isUniformizerAt hsurj hU hu' ht'
    choose f hf using fun i => exists_smul_eq_of_ne_zero hD (η i)
    exact ⟨r', u'', y', f, hu'', hy', hf, hl', hφ.loopForm_eq hf hl'⟩
  · obtain ⟨r₁, u₁, y₁, f, hu₁, hy₁, hf, hl, -⟩ := hs z t' ht'
    obtain rfl : u₁ = 1 := hu₁
    obtain ⟨r', hr'⟩ := hs₂ ht' hz r₁
    refine ⟨r', 1, y₁, f, one_mem _, fun m => ?_, hf, hr' _ hl, hφ.loopForm_eq hf (hr' _ hl)⟩
    rw [hd' _ fun h => hz (FunctionField.place_injective h), hy₁]

end Moved

end SatakeTheory.MainEquivalence

end
