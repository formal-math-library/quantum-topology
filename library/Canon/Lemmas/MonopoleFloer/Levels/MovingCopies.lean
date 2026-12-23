/-
The static ends of two copies along a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.CutAdjoints
import Canon.Lemmas.MonopoleFloer.Levels.SymmetricLimits
import Canon.Lemmas.MonopoleFloer.Signs.GaugeRoots
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopySigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovedPartners

/-!
# Static ends of two copies along a path of data

Coupled operators over the data of a family have limits which depend continuously on the data, if
the data do not move near the couplings.  Two copies of them become complex linear, and this way
depends continuously on the data as well.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.continuous_changedPath`: **the limits of coupled
  operators** along a path of data.
* `FurtherProofs.InstantonKnot.ArePartnerPaths.isLinearPath`: limits of partners become complex
  linear.
* `FurtherProofs.InstantonKnot.AreCopiesStructures.continuous_besidePath`: **the limits on both
  copies**.
-/

open Manifold MonopoleFloer UniformSpace
open ContinuousLinearMap (adjoint)
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The norm of a pair at a point of the slice. -/
private theorem SliceDatum.norm_toSection_zero_le (D : SliceDatum) (x : MonopoleFloer.Field D.Slice)
    (y : D.Slice) : ‖D.toSection (0, x) y‖ ≤ ‖x.1 y‖ + ‖x.2 y‖ := by
  refine (congrArg norm (D.slicePair_pathEquiv (fun _ => 0) (fun _ => x) (0, y))).symm.trans_le ?_
  rw [slicePair.norm_map]
  exact D.norm_pathEquiv_zero_le (fun _ => x) (0, y)

/-- The part of order zero depends continuously on the pair. -/
private theorem SliceDatum.continuous_limitTerm {D : SliceDatum} {c : D.Slice → Fin 3 → ℝ}
    (hD : D.perturbation = fun _ => (c, 0)) {W : Type*} [TopologicalSpace W]
    {x : W → MonopoleFloer.Field D.Slice} (hx : ∀ w, IsSmoothField (x w))
    (hxc : Continuous fun p : W × D.Slice => ((x p.1).1 p.2, (x p.1).2 p.2)) :
    Continuous fun w => D.limitTerm (hx w) := by
  let F : C(W, C(D.Slice, (Fin 3 → ℝ) × ℍ[ℝ])) := ContinuousMap.curry ⟨_, hxc⟩
  refine continuous_iff_continuousAt.2 fun w₀ => tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun w => norm_limitTerm_sub_le hD (hx w₀) (hx w)
      (r := ‖F w - F w₀‖ + ‖F w - F w₀‖) fun y => ?_) ?_)
  · have h1 := (F w - F w₀).norm_coe_le_norm y
    exact (D.norm_toSection_zero_le _ y).trans
      (add_le_add ((norm_fst_le _).trans h1) ((norm_snd_le _).trans h1))
  · have h1 : Continuous fun w => ‖pairProduct.toContinuousBilinearMap‖ *
        (‖F w - F w₀‖ + ‖F w - F w₀‖) := by fun_prop
    simpa using h1.tendsto w₀

private theorem continuous_changed {W : Type*} [TopologicalSpace W] {H S₀ K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [CompleteSpace S₀] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {S : W → Type} [∀ w, NormedAddCommGroup (S w)] [∀ w, InnerProductSpace ℝ (S w)]
    [∀ w, CompleteSpace (S w)] {A : ∀ w, S w ≃L[ℝ] K} {Z : ∀ w, S₀ ≃L[ℝ] S w} {Z₁ : S₀ ≃L[ℝ] K}
    {Z₂ : K ≃L[ℝ] S₀} {A' : ∀ w, S w ≃L[ℝ] S₀} (h₁ : ∀ w x, A w (Z w x) = Z₁ x)
    (h₂ : ∀ w x, Z₂ (A w x) = A' w x) {γ : ∀ w, S w →L[ℝ] S w} (hγ : ∀ w, adjoint (γ w) = γ w)
    (hγc : Continuous fun w => (A w).arrowCongr (A w) (γ w)) {e : CoupledEnd H S₀}
    (he : ∀ w, adjoint ((Z w).toContinuousLinearMap ∘L e.n') =
      adjoint e.n' ∘L (A' w).toContinuousLinearMap) (κ : ℝ) :
    Continuous fun p : W × unitInterval => (pairEquiv (.refl ℝ H) (A p.1)).arrowCongr
      (pairEquiv (.refl ℝ H) (A p.1)) ((e.changed (Z p.1) (γ p.1)).path κ p.2) := by
  refine continuous_coupledPath_family (A := A) (s := fun w => e.changed (Z w) (γ w)) (β := e.β₁)
    (n := Z₁ ∘L e.n) (n' := adjoint e.n' ∘L Z₂.toContinuousLinearMap) (fun _ => rfl)
    (hγc.congr fun w => congrArg _ (hγ w).symm)
    (fun w => ContinuousLinearMap.ext fun x => h₁ w (e.n x)) (fun w => Eq.trans ?_ (he w).symm) κ
  exact ContinuousLinearMap.ext fun x => congrArg (adjoint e.n') (h₂ w x)

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V) {W : Type*} [TopologicalSpace W]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem adjoint_sub_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {β γ : E →L[ℝ] E} (hβ : adjoint β = β) (hγ : adjoint γ = γ) :
    adjoint (β - γ) = β - γ := by
  rw [map_sub, hβ, hγ]

private theorem continuous_arrowCongr_sub {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {S : W → Type*} [∀ w, NormedAddCommGroup (S w)] [∀ w, NormedSpace ℝ (S w)]
    {A : ∀ w, S w ≃L[ℝ] K} {β γ : ∀ w, S w →L[ℝ] S w}
    (hβ : Continuous fun w => (A w).arrowCongr (A w) (β w)) {γ' : W → K →L[ℝ] K}
    (hγ : Continuous γ') (h : ∀ w, (A w).arrowCongr (A w) (γ w) = γ' w) :
    Continuous fun w => (A w).arrowCongr (A w) (β w - γ w) :=
  (hβ.sub hγ).congr fun w => (congrArg _ (h w).symm).trans (map_sub _ _ _).symm

/-- **The limits of coupled operators** along a path of data which do not move near the
couplings. -/
theorem continuous_changedPath {s : W → V} (t v₀ : V) {L O : Set Y} (hL : IsClosed L)
    (hO : IsOpen O) (hLO : L ⊆ O) (hs : ∀ w, ∀ y ∈ O, ∀ k, P.frame (s w) k y = P.frame v₀ k y)
    {β : ∀ w, (P.datum (s w)).ZeroTerm} (hβs : ∀ w, adjoint (β w) = β w)
    (hβ : Continuous fun w => (P.sliceChange (s w) t).arrowCongr (P.sliceChange (s w) t) (β w))
    {x : W → MonopoleFloer.Field Y} (hx : ∀ w, IsSmoothField (x w))
    (hxc : Continuous fun p : W × Y => ((x p.1).1 p.2, (x p.1).2 p.2))
    {e : CoupledEnd H (Completion (SmoothSection (P.datum v₀).pairs))}
    (hn' : P.HasValuesIn L v₀ e.n') (κ : ℝ) :
    Continuous fun p : W × unitInterval =>
      (pairEquiv (.refl ℝ H) (P.sliceChange (s p.1) t)).arrowCongr
        (pairEquiv (.refl ℝ H) (P.sliceChange (s p.1) t)) ((e.changed (P.sliceChange v₀ (s p.1))
          (β p.1 - (P.datum (s p.1)).limitTerm (hx p.1))).path κ p.2) :=
  continuous_changed (S := fun w => Completion (SmoothSection (P.datum (s w)).pairs))
    (A := fun w => P.sliceChange (s w) t) (Z := fun w => P.sliceChange v₀ (s w))
    (Z₁ := P.sliceChange v₀ t) (Z₂ := P.sliceChange t v₀) (A' := fun w => P.sliceChange (s w) v₀)
    (fun w => P.sliceChange_sliceChange v₀ (s w) t) (fun w => P.sliceChange_sliceChange (s w) t v₀)
    (fun w => adjoint_sub_eq (hβs w) ((P.datum (s w)).adjoint_limitTerm (hx w)))
    (continuous_arrowCongr_sub hβ (SliceDatum.continuous_limitTerm (D := P.datum t) rfl hx hxc)
      fun w => P.arrowCongr_limitTerm (s w) t (hx w))
    (fun w => hn'.adjoint_comp hL hO hLO (hs w)) κ

end DataPath

end FurtherProofs.MonopoleKnot

namespace FurtherProofs.InstantonKnot

section Partners

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {R : PathOperator H}
  {R' : PathOperator H'} {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
  {p : unitInterval → H →L[ℝ] H} {q : unitInterval → H' →L[ℝ] H'}

/-- The limits of partners become complex linear. -/
theorem ArePartnerPaths.isLinearPath (h : ArePartnerPaths R R' J C p q)
    (hJ : IsComplexFor (greenSum R R') J C) :
    IsLinearPath (greenSum R R') J C (besidePath J C p q) where
  continuous := continuous_besidePath h.continuous_fst h.continuous_snd
  isInvertible z := h.isInvertible hJ z
  conjugateTerm_one := by
    rw [besidePath_one]
    exact hJ.conjugateTerm_linearTerm _

end Partners

variable {H H' K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] {W : Type*}
  [TopologicalSpace W] {S S' : W → Type*} [∀ w, NormedAddCommGroup (S w)]
  [∀ w, InnerProductSpace ℝ (S w)] [∀ w, CompleteSpace (S w)] [∀ w, NormedAddCommGroup (S' w)]
  [∀ w, InnerProductSpace ℝ (S' w)] [∀ w, CompleteSpace (S' w)] {A : ∀ w, S w ≃L[ℝ] K}
  {A' : ∀ w, S' w ≃L[ℝ] K'} {R : PathOperator H} {G : ∀ w, PathOperator (S w)}
  {R' : PathOperator H'} {G' : ∀ w, PathOperator (S' w)}
  {J C : ∀ w, Copies H (S w) H' (S' w) →L[ℝ] Copies H (S w) H' (S' w)}

/-- **The limits on both copies** depend continuously on the parameter. -/
theorem AreCopiesStructures.continuous_besidePath (hJ : AreCopiesStructures A A' R G R' G' J C)
    {p : ∀ w, unitInterval → WithLp 2 (H × S w) →L[ℝ] WithLp 2 (H × S w)}
    (hp : Continuous fun y : W × unitInterval => (pairEquiv (.refl ℝ H) (A y.1)).arrowCongr
      (pairEquiv (.refl ℝ H) (A y.1)) (p y.1 y.2))
    {q : ∀ w, unitInterval → WithLp 2 (H' × S' w) →L[ℝ] WithLp 2 (H' × S' w)}
    (hq : Continuous fun y : W × unitInterval => (pairEquiv (.refl ℝ H') (A' y.1)).arrowCongr
      (pairEquiv (.refl ℝ H') (A' y.1)) (q y.1 y.2)) :
    Continuous fun y : W × unitInterval => (copiesEquiv H H' (A y.1) (A' y.1)).arrowCongr
      (copiesEquiv H H' (A y.1) (A' y.1)) (besidePath (J y.1) (C y.1) (p y.1) (q y.1) y.2) :=
  continuous_besidePath_family (A := fun w => pairEquiv (.refl ℝ H) (A w))
    (A' := fun w => pairEquiv (.refl ℝ H') (A' w)) hJ.continuous_structure hJ.continuous_term hp hq

end FurtherProofs.InstantonKnot
