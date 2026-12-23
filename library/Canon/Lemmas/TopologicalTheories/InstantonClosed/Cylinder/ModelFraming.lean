/-
Framings of families of linear maps which a model of bounded paths describes.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BorderedOpen
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BorderModel

/-!
# Continuous framings from a model of bounded paths

A space `U₀` is mapped injectively into the bounded paths of a Hilbert space, so that a family of
maps `D z` becomes the equation `v' + A(t) v + B z v = f`, whose bounded solutions for data from
`U₀` come from `U₀`, and the admitted forms become bounded functionals.  If `B` is continuous and
the right hand sides of `z₀` have finite codimension, then a border which frames `D z₀` frames the
maps of the nearby parameters with solutions continuous in the parameter.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.closureModel Φ`: the model in the closure of its range.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_borderModel_nhds_of_model`: the operators nearby.
* `FarTopology.InstantonClosed.Cylinder.exists_mem_nhds_isContinuousFraming_of_model`: continuous
  framings.
-/

open Set Filter Topology
open SingularInstanton (Border)
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {S H U Z : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [AddCommGroup U] [Module ℝ U] [TopologicalSpace Z]
  {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H} {U₀ : Submodule ℝ U} {Q₀ : Set (U → ℝ)} {D : Z → U → U}
  {B : Z → ℝ →ᵇ (H →L[ℝ] H)} (Φ : U₀ →ₗ[ℝ] ℝ →ᵇ H)

/-- The model, with values in the closure of its range. -/
def closureModel : U₀ →ₗ[ℝ] (LinearMap.range Φ).topologicalClosure :=
  Φ.codRestrict _ fun u => (LinearMap.range Φ).le_topologicalClosure ⟨u, rfl⟩

omit [CompleteSpace H] in
/-- The value of the model. -/
@[simp]
theorem coe_closureModel (u : U₀) : (closureModel Φ u : ℝ →ᵇ H) = Φ u := rfl

omit [CompleteSpace H] in
/-- The model with values in the closure is injective if the model is. -/
theorem injective_closureModel (hΦ : Function.Injective Φ) :
    Function.Injective (closureModel Φ) := fun _ _ h => hΦ (congrArg Subtype.val h)

variable (hΦ : Function.Injective Φ)
  (hD : ∀ z (u f : U₀), D z u = f ↔ IsWeakPath i A (B z) (Φ f) (Φ u))
  (hsol : ∀ z (f : U₀) (w : ℝ →ᵇ H), IsWeakPath i A (B z) (Φ f) w → ∃ u, Φ u = w)
  (hA : ∀ φ, Continuous fun t => A t φ) (hB : Continuous B)
  (hmap : ∀ z z' u, ∃ w, Φ w = mulOp (B z' - B z) (Φ u))
  (hQ : ∀ q ∈ Q₀, ∃ ℓ : (ℝ →ᵇ H) →L[ℝ] ℝ, ∀ u : U₀, q u = ℓ (Φ u)) {z₀ : Z}
  (hfin : FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i A (B z₀)))
  {g : Border U U} (hg : g.IsFraming (D z₀) U₀ U₀ Q₀)

include hΦ hD hsol hA hB hmap hQ hfin hg

/-- **A framing is read by bounded operators nearby.**  The model `Φ` turns `D z` into the weak
equation with the term `B z` and the admitted forms into bounded functionals.  Then near `z₀` the
bordered equations are operators on the closure of the range of the model, continuous in `z`. -/
theorem exists_borderModel_nhds_of_model :
    ∃ V ∈ 𝓝 z₀, ∃ R : Z → (LinearMap.range Φ).topologicalClosure × (Fin g.n → ℝ) →L[ℝ]
        (LinearMap.range Φ).topologicalClosure × (Fin g.m → ℝ),
      ContinuousOn R V ∧ ∀ z ∈ V, IsBorderModel (D z) g (closureModel Φ) (R z) := by
  classical
  obtain ⟨hgψ, hgQ, -, -, hguniq⟩ := hg
  let ψ : (Fin g.m → ℝ) →ₗ[ℝ] U₀ := Fintype.linearCombination ℝ fun j => ⟨g.ψ j, hgψ j⟩
  have hψ : ∀ p, (ψ p : U) = ∑ j, p j • g.ψ j := fun p => by
    simp [ψ, Fintype.linearCombination_apply]
  let Ψ := LinearMap.toContinuousLinearMap (Φ ∘ₗ ψ)
  have hΨ : ∀ f p, Φ f - Ψ p = Φ (f - ψ p) := fun f p => by simp [Ψ, map_sub]
  choose ℓ hℓ using fun k => hQ _ (hgQ k)
  let Q : (ℝ →ᵇ H) →L[ℝ] Fin g.n → ℝ := ContinuousLinearMap.pi ℓ
  have hQn : ∀ u : U₀, Q (Φ u) = g.Q u := fun u => funext fun k => (hℓ k u).symm
  let M := LinearMap.toContinuousLinearMap g.M.mulVecLin
  have hbord : ∀ z (f u : U₀) p y, Border.extend (D z) g.ψ g.Q g.M ((u : U), p) = ((f : U), y) ↔
      IsWeakPath i A (B z) ⇑(Φ f - Ψ p) (Φ u) ∧ Q (Φ u) + M p = y := fun z f u p y => by
    rw [hΨ, ← hD, hQn, Border.extend, Prod.mk.injEq, Submodule.coe_sub, hψ, eq_sub_iff_add_eq]
    rfl
  set T₀ := LinearMap.range Φ
  obtain ⟨R₀, hR₀⟩ := exists_solutionOperator (Ψ := Ψ) (Q := Q) (M := M) (T₀ := T₀) hA hfin
    (fun x p hw hy => by
      have hn : -Ψ p = Φ (-ψ p) := by simp [Ψ]
      rw [hn] at hw
      obtain ⟨u, rfl⟩ := hsol z₀ _ _ hw
      have h0 : Border.extend (D z₀) g.ψ g.Q g.M ((u : U), p) = (((0 : U₀) : U), 0) :=
        (hbord z₀ 0 u p 0).2 ⟨by rwa [map_zero, zero_sub, hn], hy⟩
      have h1 : Border.extend (D z₀) g.ψ g.Q g.M (((0 : U₀) : U), 0) = (((0 : U₀) : U), 0) :=
        (hbord z₀ 0 0 0 0).2 ⟨fun φ t => by simpa using hasDerivAt_const t (0 : ℝ), by simp⟩
      obtain ⟨he, hp⟩ := Prod.ext_iff.1 ((hguniq _ (SetLike.coe_mem 0) 0).unique
        ⟨u.2, h0⟩ ⟨SetLike.coe_mem 0, h1⟩)
      exact ⟨by rw [show u = 0 from Subtype.ext he, map_zero], hp⟩)
    (by
      rintro _ ⟨f, rfl⟩ y
      obtain ⟨⟨u, p⟩, ⟨hu, hx⟩, -⟩ := hguniq f f.2 y
      exact ⟨_, ⟨⟨u, hu⟩, rfl⟩, p, (hbord z₀ f ⟨u, hu⟩ p y).1 hx⟩)
  set X := T₀.topologicalClosure
  have : CompleteSpace X := T₀.isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨V, hV, R, hRc, hR⟩ := exists_solutionOperator_nhds hB
    (fun z z' x hx => map_mem_closure (mulOp (B z' - B z)).continuous hx
      (by rintro _ ⟨u, rfl⟩; exact hmap z z' u)) hR₀
  refine ⟨V, hV, R, hRc, fun z hz => ⟨injective_closureModel Φ hΦ, ?_, ?_⟩⟩
  · exact fun f u y p => (hbord z f u p y).trans
      ((hR z hz (closureModel Φ f, y) (closureModel Φ u, p)).trans eq_comm)
  · intro f y
    obtain ⟨hw, -⟩ := (hR z hz (closureModel Φ f, y) _).2 rfl
    obtain ⟨u, hu⟩ := hsol z (f - ψ (R z (closureModel Φ f, y)).2)
      (R z (closureModel Φ f, y)).1.1 (by rw [← hΨ]; exact hw)
    exact ⟨u, Subtype.ext hu.symm⟩

/-- **A framing frames continuously nearby**, read by the model. -/
theorem exists_mem_nhds_isContinuousFraming_of_model :
    ∃ V ∈ 𝓝 z₀, IsContinuousFraming D (U₀ : Set U) (U₀ : Set U) Q₀ V g := by
  obtain ⟨V, hV, R, hRc, hR⟩ :=
    exists_borderModel_nhds_of_model Φ hΦ hD hsol hA hB hmap hQ hfin hg
  refine ⟨V, hV, isContinuousFraming_of_model hRc hR hg.1 hg.2.1 (fun q hq => ?_) fun q hq => ?_⟩
  all_goals obtain ⟨ℓ, hℓ⟩ := hQ q hq
  · exact ⟨fun u v => by simp only [hℓ, map_add], fun c u => by simp only [hℓ, map_smul]⟩
  · exact ⟨ℓ ∘L (LinearMap.range Φ).topologicalClosure.subtypeL, fun u => hℓ u⟩

end FarTopology.InstantonClosed.Cylinder

end
