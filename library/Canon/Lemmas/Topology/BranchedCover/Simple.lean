import Canon.Lemmas.BranchedCover.Character
import Canon.Lemmas.BranchedCover.FlatChart
import Canon.Topology.BranchedCover.Simple
import Mathlib.Analysis.Complex.Isometry

/-!
# Meridians, flat charts and double branched coverings

* `IsMeridianAt.exists_flatChart`: meridians are the meridians of flat charts carried along paths.
* `IsMeridianAt.inv`, `IsMeridianAt.map_path`, `IsMeridianAt.exists_of_chart`: inverses and
  transports of meridians are meridians, and every flat chart gives one.
* `Manifold3.IsDoubleBranchedCover.isSwap_monodromy`: in a double branched covering every
  meridian exchanges the two sheets.
-/

open Set Topology

noncomputable section

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X}

/-- The flat chart given by an open partial homeomorphism onto `ℂ × ℝ` which straightens `B`. -/
def OpenPartialHomeomorph.toFlatChart (e : OpenPartialHomeomorph X (ℂ × ℝ))
    (ht : e.target = univ) (hB : ∀ z ∈ e.source, z ∈ B ↔ (e z).1 = 0) :
    BranchedCover.FlatChart X B where
  source := e.source
  isOpen_source := e.open_source
  toHomeomorph := (e.toHomeomorphSourceTarget.trans (Homeomorph.setCongr ht)).trans
    (Homeomorph.Set.univ _)
  mem_iff x := hB x x.2

/-- The meridian of the chart of an open partial homeomorphism. -/
theorem OpenPartialHomeomorph.coe_toFlatChart_meridian (e : OpenPartialHomeomorph X (ℂ × ℝ))
    (ht : e.target = univ) (hB : ∀ z ∈ e.source, z ∈ B ↔ (e z).1 = 0) (s : unitInterval) :
    ((e.toFlatChart ht hB).meridian s : X) =
      e.symm (Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I), 0) := by
  rw [BranchedCover.FlatChart.meridian_apply, BranchedCover.FlatChart.coe_circlePt]
  push_cast
  rfl

namespace IsMeridianAt

/-- A meridian is the meridian of a flat chart carried to the base point along a path. -/
theorem exists_flatChart {x : ↥Bᶜ} {g : FundamentalGroup ↥Bᶜ x} (h : IsMeridianAt B g) :
    ∃ (c : BranchedCover.FlatChart X B) (γ : Path c.base x),
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c.meridian)) = g := by
  obtain ⟨e, y, m, γ, ht, hB, hm, hg⟩ := h
  have hy : y = (e.toFlatChart ht hB).base := by
    refine Subtype.ext ?_
    calc (y : X) = m 0 := by rw [m.source]
      _ = (e.toFlatChart ht hB).meridian 0 := by rw [hm, e.coe_toFlatChart_meridian ht hB]
      _ = _ := by rw [Path.source]
  subst hy
  have : m = (e.toFlatChart ht hB).meridian :=
    Path.ext (funext fun s => Subtype.ext ((hm s).trans (e.coe_toFlatChart_meridian ht hB s).symm))
  subst this
  exact ⟨_, γ, hg⟩

/-- A meridian carried along a path is a meridian. -/
theorem map_path {x z : ↥Bᶜ} {g : FundamentalGroup ↥Bᶜ x} (h : IsMeridianAt B g)
    (δ : Path x z) :
    IsMeridianAt B (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g) := by
  obtain ⟨e, y, m, γ, ht, hB, hm, rfl⟩ := h
  exact ⟨e, y, m, γ.trans δ, ht, hB, hm,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_trans γ δ _⟩

/-- A conjugate of a meridian is a meridian. -/
theorem conj {x : ↥Bᶜ} {g : FundamentalGroup ↥Bᶜ x} (h : IsMeridianAt B g)
    (a : FundamentalGroup ↥Bᶜ x) : IsMeridianAt B (a * g * a⁻¹) := by
  induction a using Path.Homotopic.Quotient.ind with
  | mk l =>
    have := h.map_path l
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply] at this
    exact this

/-- The inverse of a meridian is a meridian. -/
theorem inv {x : ↥Bᶜ} {g : FundamentalGroup ↥Bᶜ x} (h : IsMeridianAt B g) :
    IsMeridianAt B g⁻¹ := by
  obtain ⟨e, y, m, γ, ht, hB, hm, rfl⟩ := h
  refine ⟨e.trans (Complex.conjLIE.toHomeomorph.prodCongr
      (Homeomorph.refl ℝ)).toOpenPartialHomeomorph, y, m.symm, γ, ?_, ?_, ?_, ?_⟩
  · simp [ht]
  · intro z hz
    rw [hB z (by simpa using hz)]
    simp
  · intro s
    rw [Path.symm_apply, Function.comp_apply, hm]
    simp only [OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply,
      Homeomorph.toOpenPartialHomeomorph_symm_apply, Homeomorph.prodCongr_symm,
      Homeomorph.coe_prodCongr, Prod.map_apply, Homeomorph.refl_symm, Homeomorph.refl_apply, id]
    refine congrArg (fun u => e.symm (u, (0 : ℝ))) ?_
    have hc : Complex.conjLIE.toHomeomorph.symm
        (Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I)) =
        starRingEnd ℂ (Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I)) := rfl
    rw [hc, ← Complex.exp_conj, unitInterval.coe_symm_eq]
    have h1 : starRingEnd ℂ (2 * Real.pi * (s : ℝ) * Complex.I) =
        2 * Real.pi * ((1 - (s : ℝ) : ℝ) : ℂ) * Complex.I - 2 * Real.pi * Complex.I := by
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [h1, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  · rw [← map_inv]
    rfl

/-- A point of `B` at which `B` has a flat chart gives a meridian. -/
theorem exists_of_chart (e : OpenPartialHomeomorph X (ℂ × ℝ)) (ht : e.target = univ)
    (hB : ∀ z ∈ e.source, z ∈ B ↔ (e z).1 = 0) :
    ∃ (x : ↥Bᶜ) (g : FundamentalGroup ↥Bᶜ x), IsMeridianAt B g :=
  ⟨_, _, e, _, (e.toFlatChart ht hB).meridian, Path.refl _, ht, hB,
    fun s => e.coe_toFlatChart_meridian ht hB s, rfl⟩

end IsMeridianAt

namespace Manifold3.IsDoubleBranchedCover

open Classical in
/-- In a double branched covering every meridian of the branch set acts on the two points of the
fibre as their transposition. -/
theorem isSwap_monodromy (hp : IsDoubleBranchedCover p B)
    (hq : IsCoveringMap (Bᶜ.restrictPreimage p)) {x : ↥Bᶜ} {g : FundamentalGroup ↥Bᶜ x}
    (hg : IsMeridianAt B g) : (hq.monodromyPerm x g).IsSwap := by
  obtain ⟨c, γ, rfl⟩ := hg.exists_flatChart
  have hcard := BranchedCover.natCard_fiber_restrictPreimage hp x
  obtain ⟨a, b, hab, huniv⟩ := Nat.card_eq_two_iff.1 hcard
  have hne : hq.monodromy (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c.meridian))) a ≠ a := by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, hq.monodromy_trans_apply,
      hq.monodromy_trans_apply]
    intro heq
    have hback : hq.monodromy (Path.Homotopic.Quotient.mk γ)
        (hq.monodromy (Path.Homotopic.Quotient.mk γ.symm) a) = a := by
      rw [← hq.monodromy_trans_apply, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.reflSymmTrans γ⟩,
        Path.Homotopic.Quotient.mk_refl, hq.monodromy_refl]
      rfl
    exact BranchedCover.FlatChart.monodromy_meridian_ne hp c _
      ((hq.monodromy_bijective (Path.Homotopic.Quotient.mk γ)).1 (heq.trans hback.symm))
  set σ := hq.monodromyPerm x (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c.meridian)))
  have hσ : σ a ≠ a := hne
  have hmem : ∀ z, z = a ∨ z = b := fun z => by
    have : z ∈ ({a, b} : Set _) := huniv ▸ mem_univ z
    simpa using this
  have hσa : σ a = b := (hmem _).resolve_left hσ
  refine ⟨a, b, hab, Equiv.ext fun z => ?_⟩
  rcases hmem z with rfl | rfl
  · rw [hσa, Equiv.swap_apply_left]
  · rw [Equiv.swap_apply_right]
    refine (hmem _).resolve_right fun h => hab (σ.injective ?_)
    rw [hσa, h]

end Manifold3.IsDoubleBranchedCover
