/-
The charts of a cover by the plane times the circle at the exceptional fibres.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Index
import Canon.Lemmas.NormalSurfaces.SeifertClass.CoverBase
import Canon.Lemmas.NormalSurfaces.SeifertClass.CoverFibres
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreCoverLemmas
import Canon.Lemmas.NormalSurfaces.SeifertClass.MarkedCoverMap

/-!
# Charts at the exceptional fibres

A cover by the plane times the circle whose circle through one point is a fibre class of infinite
order is a cover of the fibre subgroup, so its circles are the lifted fibres and a tube unwraps to
a sheet. Read on the plane a sheet is a chart in which a deck transformation of order dividing the
multiplicity `q` is the rotation by `-p / q`, and which lies over the chart of the tube by the
power `q`.

## Main results

* `NormalSurfaces.SeifertClass.FibreCover.isFibreCovering`
* `NormalSurfaces.SeifertClass.FibreCover.exists_rotationChart`
-/

open Set Filter Topology Manifold3 FundamentalGroup
open scoped unitInterval

namespace NormalSurfaces.SeifertClass.FibreCover

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} {G : Type*} [Group G]
  (P : FibreCover S G)

/-- The projection as a continuous map. -/
def projMap : C(ℂ × Circle, M) := ⟨P.proj, P.isCoveringMap.continuous⟩

/-- A cover with a fibre class as the circle through one point is a cover of the subgroup of the
fibre. -/
theorem isFibreCovering (hM : TopManifold.boundary 3 M = ∅) {a : ℂ × Circle} {x : M}
    (ha : P.proj a = x) {d : FundamentalGroup M x} (hd : IsFibreClass S d)
    (hinf : ¬ IsOfFinOrder d) (γ : Path x x)
    (hγ : ∀ t : I, γ t = P.proj (a.1, a.2 * Circle.exp (2 * Real.pi * (t : ℝ))))
    (hdγ : d = fromPath (Path.Homotopic.Quotient.mk γ)) : IsFibreCovering S P.projMap := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  refine isFibreCovering_of_range hM P.isCoveringMap ha hd hinf ?_
  have hturn : fromPath (Path.Homotopic.Quotient.mk (circleThrough a)) = turn a := by
    refine (tubeEquiv a).injective ?_
    rw [turn, MulEquiv.apply_symm_apply, tubeEquiv, homeoCircleProdEquiv_apply]
    exact fundamentalGroupEquiv_circleThrough a
  have hgen : ∀ g : FundamentalGroup (ℂ × Circle) a, g ∈ Subgroup.zpowers (turn a) :=
    fun g =>
    ⟨(tubeEquiv a g).toAdd, (tubeEquiv a).injective (Multiplicative.toAdd.injective (by
      simp [turn, map_zpow]))⟩
  have himage : mapOfEq P.projMap ha (turn a) = d := by
    subst ha
    rw [hdγ, ← hturn]
    exact (mapOfEq_rfl P.projMap _).trans (congrArg
      (fun z => fromPath (Path.Homotopic.Quotient.mk z)) (Path.ext (funext fun t => (hγ t).symm)))
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨n, rfl⟩ := hgen g
    exact ⟨n, by rw [map_zpow, himage]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨turn a ^ n, by rw [map_zpow, himage]⟩

/-- Circles of the cover are the lifted fibres. -/
theorem coverMk_eq_iff [Countable G] {a b : ℂ × Circle} :
    coverMk S P.projMap a = coverMk S P.projMap b ↔ a.1 = b.1 := by
  constructor
  · intro h
    rw [SeifertClass.coverMk_eq_iff] at h
    have hA : IsConnected (Prod.fst '' liftedFibre S P.projMap a) :=
      (isPathConnected_pathComponentIn
        (F := P.projMap ⁻¹' {x | S.fibres.r (P.projMap a) x}) (x := a)
        (S.fibres.refl _)).isConnected.image _
        continuous_fst.continuousOn
    have hsub : Prod.fst '' liftedFibre S P.projMap a ⊆
        range fun q : G => P.planeMap q a.1 := by
      rintro _ ⟨c, hc, rfl⟩
      have hc' : c ∈ P.projMap ⁻¹' {x | S.fibres.r (P.projMap a) x} :=
        pathComponentIn_subset hc
      obtain ⟨q, hq⟩ := (P.fibres_iff a c).1 hc'
      exact ⟨q, (P.fst_deck q a).symm.trans hq⟩
    exact ((countable_range _).mono hsub).isTotallyDisconnected _ Subset.rfl
      hA.isPreconnected ⟨a, mem_liftedFibre_self a, rfl⟩ ⟨b, h, rfl⟩
  · intro h
    have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    let δ : Path a b := Path.cast
      ((PathConnectedSpace.somePath a.2 b.2).map (f := fun w => (a.1, w)) (by fun_prop))
      rfl (Prod.ext h.symm rfl)
    exact coverMk_eq_of_path δ fun t => (P.fibres_iff _ _).2 ⟨1, by
      show (P.deck 1 a).1 = _
      simp [δ]⟩

/-- **The chart at a fibre.** -/
theorem exists_rotationChart [Countable G]
    (hπ : IsFibreCovering S P.projMap) {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M}
    {j : ℂ → Quotient S.fibres} (h : S.IsTubeChart p q φ j) :
    ∃ (τ : G) (χ : ℂ → ℂ), IsOpenEmbedding χ ∧ τ ^ q = 1 ∧
      (∀ x, P.planeMap τ (χ x) = χ (Circle.exp (2 * Real.pi * (-p : ℤ) / q) * x)) ∧
      ∀ x w, S.fibreMk (P.proj (χ x, w)) = j (x ^ q) := by
  obtain ⟨e, he⟩ := P.isQuotientCoveringMap.surjective (φ (0, 1))
  obtain ⟨Ψ, hΨ, -⟩ := hπ.exists_isSheet h.isTube (e := e) ⟨_, he.symm⟩
  set χ : ℂ → ℂ := fun x => (Ψ (x, 1)).1 with hχ
  have hfst : ∀ x u, (Ψ (x, u)).1 = χ x := fun x u =>
    P.coverMk_eq_iff.1 (hΨ.coverMk_eq_coverMk_iff.2 rfl)
  have hχe : IsOpenEmbedding χ := by
    refine .of_continuous_injective_isOpenMap
      (continuous_fst.comp (hΨ.isOpenEmbedding.continuous.comp (by fun_prop)))
      (fun x x' hx => hΨ.coverMk_eq_coverMk_iff.1 (P.coverMk_eq_iff.2 hx)) fun U hU => ?_
    have : χ '' U = Prod.fst '' (Ψ '' (U ×ˢ (univ : Set Circle))) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, ⟨(x, 1), ⟨hx, mem_univ _⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨x, u⟩, ⟨hx, -⟩, rfl⟩, rfl⟩
        exact ⟨x, hx, (hfst x u).symm⟩
    rw [this]
    exact isOpenMap_fst _ (hΨ.isOpenEmbedding.isOpenMap _ (hU.prod isOpen_univ))
  set η : Circle := Circle.exp (2 * Real.pi / q) with hη
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.isTube.ne_zero
  have hηq : η ^ q = 1 := by
    rw [hη, ← Circle.exp_natCast_mul, mul_div_cancel₀ _ hq, Circle.exp_two_pi]
  let R : ℂ × Circle → ℂ × Circle := fun v => (((η ^ (-p) : Circle) : ℂ) * v.1, η * v.2)
  have hR : Continuous R := by fun_prop
  have hπR : ∀ v, P.proj (Ψ (R v)) = P.proj (Ψ v) := fun v =>
    (hΨ.map_eq (R v)).trans ((congrArg φ (unwrap_root hηq v)).trans (hΨ.map_eq v).symm)
  obtain ⟨τ, hτ⟩ := P.exists_deck_eq (hπR (0, 1))
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hτ' : ∀ v, P.deck τ (Ψ v) = Ψ (R v) := congrFun <|
    P.isCoveringMap.eq_of_comp_eq ((P.continuous_deck τ).comp hΨ.isOpenEmbedding.continuous)
      (hΨ.isOpenEmbedding.continuous.comp hR)
      (funext fun v => (P.proj_deck τ _).trans (hπR v).symm) (0, 1) hτ
  have hpow : ∀ k : ℕ, P.deck (τ ^ k) (Ψ (0, 1)) = Ψ (0, η ^ k) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', P.deck_mul, ih, hτ']
      simp [R, pow_succ']
  refine ⟨τ, χ, hχe, P.deck_left_injective (Ψ (0, 1)) (by simp [hpow, hηq]), fun x => ?_,
    fun x w => ?_⟩
  · have h1 : (Ψ (R (x, 1))).1 = χ (((η ^ (-p) : Circle) : ℂ) * x) := hfst _ _
    rw [hη, ← Circle.exp_intCast_mul] at h1
    rw [← P.fst_deck τ (Ψ (x, 1)), hτ', h1, show ((-p : ℤ) : ℝ) * (2 * Real.pi / q) =
      2 * Real.pi * ((-p : ℤ) : ℝ) / q by ring]
  · have h1 : S.fibreMk (P.proj (χ x, w)) = S.fibreMk (P.proj (Ψ (x, 1))) :=
      Quotient.sound ((P.fibres_iff _ _).2 ⟨1, by
        show (P.deck 1 _).1 = _
        rw [P.deck_one]⟩)
    rw [h1, show P.proj (Ψ (x, 1)) = φ (unwrap p q (x, 1)) from hΨ.map_eq _, ← h.fibreMk_eq,
      show unwrap p q (x, 1) = tubeAct p q 1 (x, 1) from rfl, tubeProj_tubeAct]
    simp [tubeProj]

end NormalSurfaces.SeifertClass.FibreCover
