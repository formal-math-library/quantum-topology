import Canon.Lemmas.MainEquivalence.Hecke.LoopSections
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.WindowPoles

/-!
# The coefficients of a loop on a disc

A loop near a moving point is a point of the group on the punctured disc.  If functions of this
point become regular after multiplication by a power of an equation of the moving point, then the
lower coefficients of the loop vanish.

## Main results

* `SatakeTheory.MainEquivalence.coeff_pointHom_eq_zero`: the coefficients of the loop.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsSpectral PositiveGradedBialgebra SatakeTheory.OpenWindow
open LanglandsTheory (variableUnit)
open LanglandsTheory.ChainMoves (pointMap)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.OneLabel (mem_span_single_iff)
open SatakeTheory.PointFibre (puncture allPunctured)
open MainEquivalence (val_variableUnit_zpow)
open scoped LaurentSeries

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
  {s : Γ(X.left, V)} {D : PuncturedDiscData X} (hD : IsDiscIn V D) (hV : IsAffineOpen V)
  (hs : IsCoordinate X.hom s)

/-- The coordinate is invertible off the point. -/
theorem exists_unit_openCoordinate : ∃ u : (functionsFunctor.obj (allPunctured D) : Type u)ˣ,
    (functionsFunctor.map (puncture D)).hom (openCoordinate s hD) = u ∧
      openLaurent hD hV hs u = HahnSeries.single 1 1 := by
  let ψ : (D.algebra : Type u)⸨X⸩ →* (functionsFunctor.obj (allPunctured D) : Type u) :=
    (openLaurent hD hV hs).symm
  refine ⟨Units.map ψ (variableUnit D.algebra), (openLaurent hD hV hs).injective ?_,
    (openLaurent hD hV hs).apply_symm_apply _⟩
  refine ((openLaurent_puncture hD hV hs _).trans ?_).trans
    ((openLaurent hD hV hs).apply_symm_apply _).symm
  rw [openSeries_openCoordinate]
  exact HahnSeries.ofPowerSeries_X

/-- **Functions that become regular** after multiplication by a power of the coordinate have a pole
of at most this order. -/
theorem coeff_openLaurent_eq_zero {u : (functionsFunctor.obj (allPunctured D) : Type u)ˣ}
    (hu : openLaurent hD hV hs u = HahnSeries.single 1 1) {m : ℤ}
    {x : (functionsFunctor.obj (allPunctured D) : Type u)} {a : (functionsFunctor.obj D : Type u)}
    (h : (u ^ m : (functionsFunctor.obj (allPunctured D) : Type u)ˣ) * x =
      (functionsFunctor.map (puncture D)).hom a) {i : ℤ} (hi : i < -m) :
    (openLaurent hD hV hs x).coeff i = 0 := by
  let ψ : (functionsFunctor.obj (allPunctured D) : Type u) →* (D.algebra : Type u)⸨X⸩ :=
    openLaurent hD hV hs
  have h₁ : Units.map ψ u = variableUnit D.algebra := Units.ext hu
  have h₂ : x = (u ^ (-m) : (functionsFunctor.obj (allPunctured D) : Type u)ˣ) *
      (functionsFunctor.map (puncture D)).hom a := by
    rw [← h, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
      one_mul]
  have h₃ : openLaurent hD hV hs (u ^ (-m) : (functionsFunctor.obj (allPunctured D) : Type u)ˣ) =
      HahnSeries.single (-m) 1 :=
    (congrArg Units.val ((map_zpow (Units.map ψ) u (-m)).trans (congrArg (· ^ (-m)) h₁))).trans
      (val_variableUnit_zpow _ _)
  refine mem_span_single_iff.1 (Submodule.mem_span_singleton.2 ⟨openSeries hD hV hs a, ?_⟩) i hi
  rw [h₂, map_mul, h₃, openLaurent_puncture]
  exact (Algebra.smul_def _ _).trans (mul_comm _ _)

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **The coefficients of a loop** whose functions have small poles on the disc. -/
theorem coeff_pointHom_eq_zero {l : LoopGroup k H D.algebra} {c : H} {m : ℤ}
    (h : ∀ {f : (functionsFunctor.obj D : Type u)}
      {u : (functionsFunctor.obj (allPunctured D) : Type u)ˣ},
      graphsFunctionsIdeal D = Ideal.span {f} → (functionsFunctor.map (puncture D)).hom f = u →
        ∃ a, (u ^ m : (functionsFunctor.obj (allPunctured D) : Type u)ˣ) *
          pointHom (pointMap (AlgHom.id k _) (discLoop hV hs hD l)) c =
            (functionsFunctor.map (puncture D)).hom a) {i : ℤ} (hi : i < -m) :
    (pointHom l c).coeff i = 0 := by
  obtain ⟨u, hu, hu'⟩ := exists_unit_openCoordinate hD hV hs
  obtain ⟨a, ha⟩ := h (span_openCoordinate hD hV hs) hu
  have h₁ := coeff_openLaurent_eq_zero hD hV hs hu' ha hi
  have h₂ : pointMap (openLaurent hD hV hs).toAlgHom (discLoop hV hs hD l) = l := by
    have h₀ : functionsTestHom X (𝟙 (allPunctured D)) = 𝟙 _ :=
      (congrArg testHom (functionsFunctor.map_id _)).trans (PuncturedDiscData.testHom_id _)
    exact (congrArg (pointMap _) ((congrArg (· ≫ _) h₀).trans (Category.id_comp _)).symm).trans
      ((pointMap_discLoop (H := H) hV hs hD hD (𝟙 D) (𝟙 _) rfl l).trans
        (ConcreteCategory.congr_hom ((loopGroupPresheaf k H).map_id D.algebra) l))
  exact (congrArg (fun g => (pointHom g c).coeff i) h₂).symm.trans h₁

end SatakeTheory.MainEquivalence

end
