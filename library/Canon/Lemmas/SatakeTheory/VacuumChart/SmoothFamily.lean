import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.Universal
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Exists
import Canon.Lemmas.ClassicalLanglands.LocalFrame.PointCoordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Representation
import Canon.Lemmas.SatakeTheory.VacuumChart.LiftingSubmersive

/-!
# Smooth families of torsors

Torsors with enough sections and frames of them have universal families, over smooth algebras, whose
maps lift along square-zero thickenings. Every torsor of a connected reductive group over the ground
field is a member of one, and near it the Kodaira–Spencer map of the family is onto.

## Main results

* `SatakeTheory.CoarseFunctor.exists_smooth_hasInfinitesimalLifting`
* `SatakeTheory.CoarseFunctor.exists_submersiveFamily`
-/

noncomputable section

open CategoryTheory TensorProduct AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open DerivedGeometry
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (chartFamilies ChartFamily)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}

/-- The universal framed families lift along square-zero thickenings. -/
theorem hasInfinitesimalLifting_universalFrames {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ}
    (F : UniversalFrames C c m a) (hc : FDComod.IsComatrix (k := k) c) (i : F.ι) :
    (chartFamilies H C).HasInfinitesimalLifting
      (⟨.of k (F.B i), F.U i⟩ : ChartFamily H C) := by
  intro (t : ChartFamily H C) (t₀ : ChartFamily H C) (p : t ⟶ t₀) hs hz
    (f : (⟨.of k (F.B i), F.U i⟩ : ChartFamily H C) ⟶ t₀)
  replace hs : Function.Surjective p.base.hom := hs
  have hnil : RingHom.ker p.base.hom ≤ nilradical t.base := fun x hx ↦
    mem_nilradical.2 ⟨2, (pow_two x).trans (hz x x hx hx)⟩
  have hjac := hnil.trans Ideal.radical_le_jacobson
  have hT := p.map.surjective_cech_of_ker_le hc hs hjac
    (f.map.surjective_cech hc (F.surjective_cech i))
  obtain ⟨w, hw, hww⟩ := p.map.exists_frame_lift hc hs hjac (surjective_cech_mono hT (by omega))
    (f.map.isFrame hc (F.surjective_cech_twist i) (F.isFrame i))
  obtain ⟨ψ, h, -, hψ, hm⟩ := F.exists_extend i hs hnil hT hw p.map f.map hww
  simp only [Hom.maps, Prod.mk.injEq] at hm
  exact ⟨(⟨CommAlgCat.ofHom ψ, h⟩ : (⟨.of k (F.B i), F.U i⟩ : ChartFamily H C) ⟶ t),
    ChartFamily.hom_ext_of_agrees ⟨hψ, hm.1, hm.2.1, hm.2.2⟩⟩

/-- **Every torsor lies in a smooth family that lifts along square-zero thickenings.** -/
theorem exists_smooth_hasInfinitesimalLifting [IsAlgClosed k] [CharZero k]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    (U₀ : TwoChartTorsor H C k) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (z : B →ₐ[k] k) (U : TwoChartTorsor H C B),
      Algebra.Smooth k B ∧ (chartFamilies H C).HasInfinitesimalLifting ⟨.of k B, U⟩ ∧
        Nonempty (TwoChartTorsor.Hom z U U₀) := by
  obtain ⟨⟨n, c, σ, hc, hσ, -, htop⟩, -, ⟨μ, hμ⟩, hsm⟩ := hH.exists_representation
  have hF m a : Nonempty (UniversalFrames C c m a) := nonempty_universalFrames hσ hc hμ htop m a
  obtain ⟨m₀, hm₀⟩ := U₀.exists_surjective_cech hc
  obtain ⟨S, hS, hfr⟩ := U₀.exists_localFrame (m := m₀ + 1) hc
    (hm₀ _ (le_add_of_nonneg_right zero_le_one))
  obtain ⟨g, hg, hg0⟩ : ∃ g ∈ S, g ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero (Ideal.mem_bot.1
      ((hS ▸ Ideal.span_le.2 fun x hx ↦ Ideal.mem_bot.2 (h x hx) : ⊤ ≤ (⊥ : Ideal _))
        (Submodule.mem_top (x := 1))))
  obtain ⟨a, ha⟩ := hfr g hg
  obtain ⟨w, hw⟩ := ha _ (AlgHom.id k _) U₀ (Hom.id U₀) (isUnit_iff_ne_zero.2 hg0)
  obtain ⟨F⟩ := hF (m₀ + 1) a
  obtain ⟨g', hg', hcov⟩ := F.cover _ U₀ w
    (hm₀ _ (le_of_eq (add_sub_cancel_right m₀ 1).symm)) hw
  obtain ⟨i, hi⟩ : ∃ i, g' i ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero (Ideal.mem_bot.1 ((hg' ▸ Ideal.span_le.2 (by
      rintro _ ⟨x, rfl⟩
      exact Ideal.mem_bot.2 (h x)) : ⊤ ≤ (⊥ : Ideal _)) (Submodule.mem_top (x := 1))))
  obtain ⟨ψ, h', -⟩ := (hcov i _ (AlgHom.id k _) U₀ (Hom.id U₀)).1 (isUnit_iff_ne_zero.2 hi)
  exact ⟨F.B i, inferInstance, inferInstance, ψ, F.U i,
    ⟨F.formallySmooth i hc hμ, F.finitePresentation i⟩,
    hasInfinitesimalLifting_universalFrames F hc i, ⟨h'⟩⟩

/-- Families that lift along square-zero thickenings restrict to basic opens. -/
theorem exists_away {R R₀ : Type u} [CommRing R] [Algebra k R] [CommRing R₀] [Algebra k R₀]
    {z : R →ₐ[k] R₀} {U : TwoChartTorsor H C R} {U₀ : TwoChartTorsor H C R₀}
    (h : TwoChartTorsor.Hom z U U₀)
    (hU : (chartFamilies H C).HasInfinitesimalLifting (⟨.of k R, U⟩ : ChartFamily H C)) {g : R}
    (hg : IsUnit (z g)) :
    ∃ (z' : Localization.Away g →ₐ[k] R₀) (U' : TwoChartTorsor H C (Localization.Away g)),
      (∀ x, z' (algebraMap R _ x) = z x) ∧
      (chartFamilies H C).HasInfinitesimalLifting
        (⟨.of k (Localization.Away g), U'⟩ : ChartFamily H C) ∧
        Nonempty (TwoChartTorsor.Hom z' U' U₀) := by
  let z' : Localization.Away g →ₐ[k] R₀ := IsLocalization.liftAlgHom (M := .powers g) (f := z)
    fun ⟨_, n, hn⟩ ↦ by
      subst hn
      rw [map_pow]
      exact hg.pow n
  have hz' (x : R) : z' (algebraMap R _ x) = z x := IsLocalization.lift_eq _ x
  obtain ⟨U', ⟨m⟩⟩ := U.exists_hom (IsScalarTower.toAlgHom k R (Localization.Away g))
  let a : ChartFamily H C := ⟨.of k R, U⟩
  let a' : ChartFamily H C := ⟨.of k (Localization.Away g), U'⟩
  let a₀ : ChartFamily H C := ⟨.of k R₀, U₀⟩
  let m' : a ⟶ a' := ⟨CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away g)), m⟩
  let n : a ⟶ a₀ := ⟨CommAlgCat.ofHom z, h⟩
  obtain ⟨χ, hχ, -⟩ := (chartFamilies H C).exists_factor (a := a) (b := a') (c := a₀) m' n
    (CommAlgCat.ofHom z') (by
      ext x
      exact (hz' x).symm)
  have hχ' : χ.base.hom = z' := congrArg CommAlgCat.Hom.hom hχ
  exact ⟨z', U', hz', ClassicalPrestack.HasInfinitesimalLifting.away (X := chartFamilies H C)
    (a := a) (a' := a') hU m' g (Iso.refl (CommAlgCat.of k (Localization.Away g))) rfl,
    hχ' ▸ ⟨χ.map⟩⟩

/-- **Every torsor of a connected reductive group lies in a family over a smooth algebra with onto
Kodaira–Spencer map**, at the point where the coordinates vanish. -/
theorem exists_submersiveFamily [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    (U₀ : TwoChartTorsor H C k) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (m : ℕ) (c : CoordinateSystem k B (Fin m))
      (z : B →ₐ[k] k) (U : TwoChartTorsor H C B) (h : TwoChartTorsor.Hom z U U₀),
      Algebra.Smooth k B ∧ RingHom.ker z = Ideal.span (Set.range c.coord) ∧ IsSubmersiveAt h := by
  obtain ⟨A, _, _, z, U, hA, hU, ⟨h⟩⟩ := exists_smooth_hasInfinitesimalLifting hH U₀
  have hp : (RingHom.ker z).IsPrime := RingHom.ker_isPrime z
  obtain ⟨f, hf, hcoord⟩ := exists_coordinateSystem_away (k := k) (RingHom.ker z)
  obtain ⟨z₁, U₁, hz₁, hU₁, ⟨h₁⟩⟩ := exists_away h hU (isUnit_iff_ne_zero.2 hf)
  obtain ⟨m, ⟨c⟩⟩ := hcoord (Localization.Away f)
  have hA₁ : Algebra.Smooth k (Localization.Away f) :=
    have : Algebra.Smooth A (Localization.Away f) := .of_isLocalization_Away f
    .comp k A _
  let c₁ := c.translate (z₁ ∘ c.coord)
  have hc₁ (i) : z₁ (c₁.coord i) = 0 :=
    (map_sub z₁ _ _).trans (sub_eq_zero.2 (z₁.commutes _).symm)
  have : IsNoetherianRing (Localization.Away f) := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨g, hg, hgs⟩ := c₁.exists_mul_mem_span z₁ hc₁
  obtain ⟨z₂, U₂, hz₂, hU₂, ⟨h₂⟩⟩ := exists_away h₁ hU₁ (hg ▸ isUnit_one)
  have hA₂ : Algebra.Smooth k (Localization.Away g) :=
    have : Algebra.Smooth (Localization.Away f) (Localization.Away g) := .of_isLocalization_Away g
    .comp k (Localization.Away f) _
  refine ⟨Localization.Away g, inferInstance, inferInstance, m, c₁.localization (.powers g) _,
    z₂, U₂, h₂, hA₂, c₁.ker_eq_span_localization hc₁ hgs hz₂, ?_⟩
  exact isSubmersiveAt_of_hasInfinitesimalLifting hU₂ (fun x ↦ ⟨algebraMap k _ x, z₂.commutes x⟩) h₂

end SatakeTheory.CoarseFunctor
