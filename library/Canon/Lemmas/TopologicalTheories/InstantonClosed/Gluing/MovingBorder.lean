/-
Borders which move continuously as read in a model of a family of bordered equations.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BorderModel
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Moving borders

A family of bordered equations is read in a normed space by operators which depend continuously on
the parameter.  If a second family of borders of the same level has vectors which are continuous
in that space and functions which are jointly continuous in the parameter and the point of the
space, and agrees with the fixed border at one parameter, then it frames the maps nearby and its
solutions are continuous for continuous data: they differ from those of the fixed border by a
correction of finite rank, so no continuity of the functions in norm is needed.

## Main results

* `FarTopology.InstantonClosed.exists_mem_nhds_movingBorder`: framings with continuous solutions.
-/

open Set Filter Topology
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : Submodule ℝ V}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Φ : E →ₗ[ℝ] Z}
  {X : Type*} [TopologicalSpace X] {x₀ : X} {D : X → V → V} {m n : ℕ}
  {M : Matrix (Fin n) (Fin m) ℝ} {ψ : X → Fin m → V} {Q : X → V → Fin n → ℝ}

/-- **Moving borders.**  Let the operators `R x` read the equation of `D x` bordered at `x₀` and
depend continuously on `x`, let the vectors of the borders `(ψ x, Q x, M)` be continuous in the
space and their functions be given there by jointly continuous linear forms.  Near `x₀` these
borders frame `D x`, and for continuous data their solutions are continuous. -/
theorem exists_mem_nhds_movingBorder {Q0 : Set (V → ℝ)} {W : Set X} (hW : W ∈ 𝓝 x₀)
    {R : X → Z × (Fin n → ℝ) →L[ℝ] Z × (Fin m → ℝ)} (hR : ContinuousOn R W)
    (hmodel : ∀ x ∈ W, IsBorderModel (D x) (⟨m, n, ψ x₀, Q x₀, M⟩ : Border V V) Φ (R x))
    (hψ : ∀ x j, ψ x j ∈ E) (hψc : ∀ j, Continuous fun x => Φ ⟨ψ x j, hψ x j⟩)
    (hQ : ∀ x i, (fun u => Q x u i) ∈ Q0) {L : X → Z →L[ℝ] Fin n → ℝ}
    (hL : Continuous fun q : X × Z => L q.1 q.2) (hQL : ∀ x (u : E), Q x u = L x (Φ u)) :
    ∃ S ∈ 𝓝 x₀, S ⊆ W ∧
      (∀ x ∈ S, Border.IsFraming (⟨m, n, ψ x, Q x, M⟩ : Border V V) (D x) E E Q0) ∧
      ∀ (f : X → E) (y : Fin n → ℝ), ContinuousOn (fun x => Φ (f x)) S →
        ∃ (v : X → Z) (p : X → Fin m → ℝ), ContinuousOn v S ∧ ContinuousOn p S ∧
          ∀ x ∈ S, ∃ u : E, Φ u = v x ∧
            Border.solve (D x) (E : Set V) (ψ x) (Q x) M ((f x : V), y) = ((u : V), p x) := by
  set Δ : X → (Fin m → ℝ) →ₗ[ℝ] Z := fun x => Fintype.linearCombination ℝ fun j =>
    Φ ⟨ψ x j, hψ x j⟩ - Φ ⟨ψ x₀ j, hψ x₀ j⟩ with hΔdef
  set P := (Fin m → ℝ) × (Fin n → ℝ)
  set corr : X → P →ₗ[ℝ] P := fun x =>
    let z : P →ₗ[ℝ] Z × (Fin m → ℝ) := (R x).toLinearMap ∘ₗ
      (-((Δ x ∘ₗ LinearMap.fst ℝ _ _).prod (LinearMap.snd ℝ (Fin m → ℝ) (Fin n → ℝ))))
    LinearMap.id - ((LinearMap.snd ℝ _ _ ∘ₗ z).prod
      ((L x - L x₀).toLinearMap ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ z))
  set T : X → P →L[ℝ] P := fun x => LinearMap.toContinuousLinearMap (corr x)
  have hTv : ∀ x (q : P), T x q = (q.1 - (R x (-Δ x q.1, -q.2)).2,
      q.2 - (L x - L x₀) (R x (-Δ x q.1, -q.2)).1) := fun x q => rfl
  have hLw : ∀ {w : X → Z} {s : Set X}, ContinuousOn w s →
      ContinuousOn (fun x => (L x - L x₀) (w x)) s := fun {w s} hw => by
      simp only [sub_apply]
      exact (hL.comp_continuousOn (continuousOn_id.prodMk hw)).sub
        ((L x₀).continuous.comp_continuousOn hw)
  have hΔc : ∀ p, Continuous fun x => Δ x p := fun p => by
    simp only [hΔdef, Fintype.linearCombination_apply]
    exact continuous_finsetSum _ fun j _ => ((hψc j).sub continuous_const).const_smul (p j)
  have hTc : ContinuousOn T W := continuousOn_clm_apply.2 fun q => by
    simp only [hTv]
    have hz := hR.clm_apply ((hΔc q.1).neg.continuousOn.prodMk
      (continuousOn_const (c := -q.2)))
    exact (continuousOn_const.sub hz.snd).prodMk (continuousOn_const.sub (hLw hz.fst))
  -- at `x₀` the correction is triangular, so invertible
  have hΔ₀ : ∀ p, Δ x₀ p = 0 := fun p => by simp [hΔdef, Fintype.linearCombination_apply]
  have hunit : IsUnit (T x₀) := by
    let C : P →L[ℝ] Z × (Fin n → ℝ) :=
      (0 : P →L[ℝ] Z).prod (-ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin n → ℝ))
    let K : P →L[ℝ] P := (ContinuousLinearMap.snd ℝ Z (Fin m → ℝ) ∘L R x₀ ∘L C).prod 0
    have hKK : K * K = 0 := ContinuousLinearMap.ext fun q => by
      rw [mul_apply_eq_comp]
      show ((R x₀ ((0 : Z), -(0 : Fin n → ℝ))).2, (0 : Fin n → ℝ)) = 0
      rw [neg_zero]
      simp [show ((0 : Z), (0 : Fin n → ℝ)) = 0 from rfl]
    have hTK : T x₀ = 1 - K := ContinuousLinearMap.ext fun q => by
      rw [hTv, hΔ₀, neg_zero, sub_self, zero_apply, sub_zero, sub_apply, one_apply_eq_self]
      exact Prod.ext rfl (sub_zero _).symm
    exact hTK ▸ ⟨⟨1 - K, 1 + K,
      by rw [sub_mul, one_mul, mul_add, mul_one, hKK, add_zero, add_sub_cancel_right],
      by rw [add_mul, one_mul, mul_sub, mul_one, hKK, sub_zero, sub_add_cancel]⟩, rfl⟩
  set S : Set X := W ∩ {x | IsUnit (T x)}
  have hS : S ∈ 𝓝 x₀ := inter_mem hW ((hTc.continuousAt hW).preimage_mem_nhds
    ((Units.isOpen (R := P →L[ℝ] P)).mem_nhds hunit))
  set Ti : X → P →L[ℝ] P := fun x => Ring.inverse (T x)
  have hTi : ContinuousOn Ti S := fun x hx => by
    obtain ⟨hxW, u, hu⟩ := hx
    exact ContinuousAt.comp_continuousWithinAt
      (hu ▸ NormedRing.inverse_continuousAt u : ContinuousAt Ring.inverse (T x))
      ((hTc x hxW).mono inter_subset_left)
  have hTinv : ∀ x ∈ S, ∀ q, T x (Ti x q) = q ∧ Ti x (T x q) = q := fun x hx q =>
    ⟨by rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hx.2, one_apply_eq_self],
      by rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hx.2, one_apply_eq_self]⟩
  set rhs : X → Z → (Fin n → ℝ) → P := fun x w y => ((R x (w, y)).2, (L x - L x₀) (R x (w, y)).1)
  set sol : X → Z → (Fin n → ℝ) → Z × (Fin m → ℝ) := fun x w y =>
    R x (w - Δ x (Ti x (rhs x w y)).1, y - (Ti x (rhs x w y)).2)
  have hsplit : ∀ x (w : Z) (y : Fin n → ℝ) (q : P),
      R x (w - Δ x q.1, y - q.2) = R x (w, y) + R x (-Δ x q.1, -q.2) := fun x w y q => by
    rw [← map_add, Prod.mk_add_mk, ← sub_eq_add_neg, ← sub_eq_add_neg]
  have hΔE : ∀ x p, Δ x p = Φ (∑ j, p j • (⟨ψ x j, hψ x j⟩ - ⟨ψ x₀ j, hψ x₀ j⟩)) := fun x p => by
    simp [hΔdef, Fintype.linearCombination_apply, map_sum]
  have hext : ∀ x ∈ S, ∀ (f u : E) (y : Fin n → ℝ) (p : Fin m → ℝ),
      Border.extend (D x) (ψ x) (Q x) M ((u : V), p) = ((f : V), y) ↔
        R x (Φ f - Δ x p, y - (L x - L x₀) (Φ u)) = (Φ u, p) := fun x hx f u y p => by
    have h : (D x u + ∑ j, p j • ψ x₀ j =
        ((f - ∑ j, p j • (⟨ψ x j, hψ x j⟩ - ⟨ψ x₀ j, hψ x₀ j⟩) : E) : V) ∧
        Q x₀ u + M.mulVec p = y - (Q x u - Q x₀ u)) ↔
        R x (Φ (f - ∑ j, p j • (⟨ψ x j, hψ x j⟩ - ⟨ψ x₀ j, hψ x₀ j⟩)),
          y - (Q x u - Q x₀ u)) = (Φ u, p) := Prod.mk.injEq .. ▸ (hmodel x hx.1).iff _ u _ p
    rw [map_sub, ← hΔE, hQL, hQL, ← sub_apply] at h
    refine Iff.trans ?_ h
    simp only [Border.extend, Prod.mk.injEq, sub_apply, hQL, Submodule.coe_sub, Submodule.coe_sum,
      Submodule.coe_smul, smul_sub, Finset.sum_sub_distrib]
    constructor <;> rintro ⟨h1, h2⟩ <;>
      exact ⟨by linear_combination (norm := module) h1, by linear_combination (norm := module) h2⟩
  have hsolve : ∀ x ∈ S, ∀ (f : E) (y : Fin n → ℝ), ∃ u : E,
      Φ u = (sol x (Φ f) y).1 ∧ ∀ (u' : E) (p : Fin m → ℝ),
        Border.extend (D x) (ψ x) (Q x) M ((u' : V), p) = ((f : V), y) ↔
          u' = u ∧ p = (sol x (Φ f) y).2 := fun x hx f y => by
    set q := Ti x (rhs x (Φ f) y)
    obtain ⟨u, hu⟩ := (hmodel x hx.1).exists_eq
      (f - ∑ j, q.1 j • (⟨ψ x j, hψ x j⟩ - ⟨ψ x₀ j, hψ x₀ j⟩)) (y - q.2)
    rw [map_sub, ← hΔE] at hu
    have he := (hTinv x hx (rhs x (Φ f) y)).1
    rw [show Ti x (rhs x (Φ f) y) = q from rfl, hTv, Prod.ext_iff] at he
    obtain ⟨he1, he2⟩ := he
    have hq1 : q.1 = (R x (Φ f - Δ x q.1, y - q.2)).2 := by
      rw [hsplit, Prod.snd_add]
      exact sub_eq_iff_eq_add.1 he1
    have hq2 : q.2 = (L x - L x₀) (Φ u) := by
      rw [← hu, hsplit, Prod.fst_add, map_add]
      exact sub_eq_iff_eq_add.1 he2
    refine ⟨u, hu.symm, fun u' p => (hext x hx f u' y p).trans ⟨fun h => ?_, ?_⟩⟩
    · rw [hsplit x (Φ f) y (p, (L x - L x₀) (Φ u'))] at h
      have hp : ((p, (L x - L x₀) (Φ u')) : P) = q := by
        refine ((hTinv x hx _).2).symm.trans (congrArg (Ti x) ?_)
        rw [hTv]
        refine Prod.ext ?_ ?_
        · exact sub_eq_of_eq_add (congrArg Prod.snd h).symm
        · refine sub_eq_of_eq_add ((congrArg (L x - L x₀) (congrArg Prod.fst h).symm).trans ?_)
          rw [Prod.fst_add, map_add]
      obtain ⟨rfl, hδ⟩ := Prod.ext_iff.1 hp
      rw [← hsplit] at h
      simp only at h hδ
      rw [hδ] at h
      exact ⟨(hmodel x hx.1).injective ((congrArg Prod.fst h).symm.trans hu), hq1⟩
    · rintro ⟨rfl, rfl⟩
      show R x (Φ f - Δ x (R x (Φ f - Δ x q.1, y - q.2)).2, _) = _
      rw [← hq1, ← hq2]
      exact Prod.ext hu hq1.symm
  have huniq : ∀ x ∈ S, ∀ f ∈ E, ∀ y : Fin n → ℝ, ∃! z : V × (Fin m → ℝ),
      z.1 ∈ E ∧ Border.extend (D x) (ψ x) (Q x) M z = (f, y) := fun x hx f hf y => by
    obtain ⟨u, -, hu⟩ := hsolve x hx ⟨f, hf⟩ y
    refine ⟨((u : V), _), ⟨u.2, (hu u _).2 ⟨rfl, rfl⟩⟩, ?_⟩
    rintro ⟨u', p⟩ ⟨hu', hx'⟩
    obtain ⟨rfl, rfl⟩ := (hu ⟨u', hu'⟩ p).1 hx'
    rfl
  refine ⟨S, hS, inter_subset_left, fun x hx => ⟨hψ x, hQ x, fun u hu v hv => ?_,
    fun c u hu => ?_, huniq x hx⟩, fun f y hf => ?_⟩
  · show Q x (u + v) = Q x u + Q x v
    exact (hQL x ⟨u + v, E.add_mem hu hv⟩).trans (by
      rw [hQL x ⟨u, hu⟩, hQL x ⟨v, hv⟩, ← map_add, ← map_add]
      rfl)
  · show Q x (c • u) = c • Q x u
    exact (hQL x ⟨c • u, E.smul_mem c hu⟩).trans (by
      rw [hQL x ⟨u, hu⟩, ← map_smul, ← map_smul]
      rfl)
  · have hRS : ContinuousOn R S := hR.mono inter_subset_left
    have hz := hRS.clm_apply (hf.prodMk (continuousOn_const (c := y)))
    have hq := hTi.clm_apply (hz.snd.prodMk (hLw hz.fst))
    have hdata : ContinuousOn (fun x => Δ x (Ti x (rhs x (Φ (f x)) y)).1) S := by
      simp only [hΔdef, Fintype.linearCombination_apply]
      exact continuousOn_finsetSum _ fun j _ => (continuousOn_pi.1 hq.fst j).smul
        ((hψc j).sub continuous_const).continuousOn
    have hv := hRS.clm_apply ((hf.sub hdata).prodMk
      ((continuousOn_const (c := y)).sub hq.snd))
    refine ⟨fun x => (sol x (Φ (f x)) y).1, fun x => (sol x (Φ (f x)) y).2, hv.fst, hv.snd,
      fun x hx => ?_⟩
    obtain ⟨u, hu, huiff⟩ := hsolve x hx (f x) y
    exact ⟨u, hu, Border.solve_eq (huniq x hx _ (f x).2 y) ⟨u.2, (huiff u _).2 ⟨rfl, rfl⟩⟩⟩

end FarTopology.InstantonClosed

end
