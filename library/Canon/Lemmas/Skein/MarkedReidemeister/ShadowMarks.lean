/-
Marked shadows: one fibre chart at a vertex, transport by diffeomorphisms, and marks along a family.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.ShadowStep
import Canon.Lemmas.Skein.Fibred.ShadowDiagram
import Canon.Lemmas.Skein.Fibred.ShadowImage
import Canon.Lemmas.Diagram.MarkedShadow.Chart

/-!
# Marked shadows along a family of regular shadows

Let `p : M → F` be a map from an oriented three-manifold to a surface and `D` a marked diagram on
`F` whose curves are the shadows of curves of `M`.  This file collects the tools which carry the
property of being a marked shadow from one system of curves to another.

* The condition on the vertices needs to be checked in one fibre chart only: two fibre charts
  order the two points over a vertex in the same way exactly if the change of base charts
  preserves the sense of rotation, and the determinant of the two marked half-branches changes
  its sign in the same cases.
* The image of a marked diagram under a diffeomorphism of the surface, run through by changes of
  parameter, is a marked diagram; if the diffeomorphism is the end of an isotopy, the two
  diagrams are isotopic in the sense of the chains of moves.
* Along a smooth family of core systems with regular shadows whose double points stay at the
  same parameters, the marks of a marked shadow of the first system make a marked shadow of the
  last one: the order of the heights over a double point and the sign of the determinant of the
  two velocities do not change.

## Main results

* `Diagram.MarkedDiagram.isMarkedShadow_of_exists_isFibreChart`: one fibre chart at every vertex.
* `Diagram.MarkedDiagram.exists_transport`, `Diagram.MarkedDiagram.orientedIsotopic_of_transport`:
  transport by a diffeomorphism and changes of parameter.
* `Diagram.MarkedDiagram.IsMarkedShadow.comp_reparam`: marked shadows and changes of parameter.
* `Diagram.MarkedDiagram.IsMarkedShadow.of_family`: the marks follow a family of regular shadows.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Diagram.MarkedDiagram

open Skein.Fibred Reidemeister

/-! ### Transport by a diffeomorphism of the surface -/

section Transport

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}

/-- The velocity of the image under a diffeomorphism of a curve run through by a change of
parameter. -/
theorem mfderiv_diffeomorph_comp_apply_one {f : ℝ → F} (hf : MDifferentiable 𝓘(ℝ, ℝ) J f)
    (Φ : F ≃ₘ⟮J, J⟯ F) {θ : ℝ → ℝ} (hθ : Differentiable ℝ θ) (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) J (fun t => Φ (f (θ t))) t (1 : ℝ) : E') =
      deriv θ t • (mfderiv J J Φ (f (θ t)) (mfderiv 𝓘(ℝ, ℝ) J f (θ t) (1 : ℝ)) : E') := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ t := (hθ t).mdifferentiableAt
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) J (f ∘ θ) t := (hf (θ t)).comp t h1
  have h3 : MDifferentiableAt J J Φ (f (θ t)) := Φ.mdifferentiable (by simp) _
  have e1 : mfderiv 𝓘(ℝ, ℝ) J (Φ ∘ (f ∘ θ)) t =
      (mfderiv J J Φ (f (θ t))).comp (mfderiv 𝓘(ℝ, ℝ) J (f ∘ θ) t) := mfderiv_comp t h3 h2
  have e2 : mfderiv 𝓘(ℝ, ℝ) J (f ∘ θ) t =
      (mfderiv 𝓘(ℝ, ℝ) J f (θ t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ t) :=
    mfderiv_comp t (hf (θ t)) h1
  have e3 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ t : ℝ →L[ℝ] ℝ) (1 : ℝ) = deriv θ t • (1 : ℝ) := by
    have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ t = fderiv ℝ θ t := mfderiv_eq_fderiv
    have h' : (fderiv ℝ θ t) (1 : ℝ) = deriv θ t := fderiv_apply_one_eq_deriv
    rw [smul_eq_mul, mul_one, ← h']
    exact congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) h
  have e4 : (fun t => Φ (f (θ t))) = Φ ∘ (f ∘ θ) := rfl
  rw [e4, e1, e2]
  have e5 : ((mfderiv J J Φ (f (θ t))).comp ((mfderiv 𝓘(ℝ, ℝ) J f (θ t)).comp
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ t))) (1 : ℝ) =
      mfderiv J J Φ (f (θ t)) (mfderiv 𝓘(ℝ, ℝ) J f (θ t)
        ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ t : ℝ →L[ℝ] ℝ) (1 : ℝ))) := rfl
  rw [e5, e3]
  have e6 : mfderiv 𝓘(ℝ, ℝ) J f (θ t) (deriv θ t • (1 : ℝ)) =
      deriv θ t • mfderiv 𝓘(ℝ, ℝ) J f (θ t) (1 : ℝ) :=
    (mfderiv 𝓘(ℝ, ℝ) J f (θ t)).map_smul (deriv θ t) (1 : ℝ)
  rw [e6]
  exact (mfderiv J J Φ (f (θ t))).map_smul (deriv θ t) _

/-- **Transport of a marked diagram.**  The image of a marked diagram under a diffeomorphism of
the surface, with its curves run through by changes of parameter of the circles and with the
marks carried along, is a marked diagram. -/
theorem exists_transport (D : MarkedDiagram J F n) (Φ : F ≃ₘ⟮J, J⟯ F) {θ : Fin n → ℝ → ℝ}
    (hθ : ∀ i, IsCircleReparam (θ i)) :
    ∃ D' : MarkedDiagram J F n, (∀ i t, D' i t = Φ (D i (θ i t))) ∧
      ∀ i t, D'.IsAhead i t ↔ D.IsAhead i (θ i t) := by
  have hDd : ∀ i, MDifferentiable 𝓘(ℝ, ℝ) J (D i) := fun i x =>
    (D.contMDiff i x).mdifferentiableAt (by simp)
  have hθd : ∀ i, Differentiable ℝ (θ i) := fun i => (hθ i).1.differentiable (by simp)
  have hΦinj : ∀ y : F, Function.Injective (mfderiv J J Φ y) := fun y =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) y).injective
  have hvel : ∀ i t, (mfderiv 𝓘(ℝ, ℝ) J (fun t => Φ (D i (θ i t))) t (1 : ℝ) : E') =
      deriv (θ i) t • (mfderiv J J Φ (D i (θ i t))
        (mfderiv 𝓘(ℝ, ℝ) J (D i) (θ i t) (1 : ℝ)) : E') := fun i t =>
    mfderiv_diffeomorph_comp_apply_one (hDd i) Φ (hθd i) t
  refine ⟨
    { toFun := fun i t => Φ (D i (θ i t))
      isManifold := D.isManifold
      t2Space := D.t2Space
      finrank_eq_two' := D.finrank_eq_two'
      contMDiff' := fun i => Φ.contMDiff.comp ((D.contMDiff i).comp (hθ i).1.contMDiff)
      periodic' := fun i t => by
        show Φ (D i (θ i (t + 2 * Real.pi))) = Φ (D i (θ i t))
        rw [(hθ i).2.1, D.periodic i]
      interior' := fun i t =>
        ((Φ.isLocalDiffeomorph (D i (θ i t))).isInteriorPoint_iff (by simp)).1
          (D.interior' i (θ i t))
      mfderiv_ne_zero' := ?_
      transversal' := ?_
      no_triple' := ?_
      IsAhead := fun i t => D.IsAhead i (θ i t)
      isAhead_periodic' := fun i t => by
        rw [(hθ i).2.1]
        exact D.isAhead_periodic i _
      isAhead_crossing' := ?_ }, fun _ _ => rfl, fun _ _ => Iff.rfl⟩
  · intro i t h0
    have h1 := hvel i t
    rw [h0] at h1
    have h2 : (mfderiv J J Φ (D i (θ i t)) (mfderiv 𝓘(ℝ, ℝ) J (D i) (θ i t) (1 : ℝ)) : E') = 0 :=
      (smul_eq_zero.1 h1.symm).resolve_left ((hθ i).2.2 t).ne'
    have h3 : mfderiv 𝓘(ℝ, ℝ) J (D i) (θ i t) (1 : ℝ) = 0 :=
      hΦinj _ (h2.trans (map_zero _).symm)
    exact D.mfderiv_ne_zero' i (θ i t) (ContinuousLinearMap.ext_ring (h3.trans rfl))
  · intro i j s t h hne
    have hD : D i (θ i s) = D j (θ j t) := Φ.injective h
    have h1 := D.transversal hD fun h' => hne ((sameParam_reparam_iff hθ).1 h')
    rw [hvel i s, hvel j t]
    have key : ∀ (y y' : F) (v w : E'), y = y' → LinearIndependent ℝ ![v, w] →
        LinearIndependent ℝ
          ![(mfderiv J J Φ y : E' →L[ℝ] E') v, (mfderiv J J Φ y' : E' →L[ℝ] E') w] := by
      rintro y _ v w rfl hvw
      have h2 := hvw.map' (mfderiv J J Φ y : E' →L[ℝ] E').toLinearMap
        (LinearMap.ker_eq_bot.2 (hΦinj y))
      have h3 : ![(mfderiv J J Φ y : E' →L[ℝ] E') v, (mfderiv J J Φ y : E' →L[ℝ] E') w] =
          (mfderiv J J Φ y : E' →L[ℝ] E') ∘ ![v, w] := by
        ext k
        fin_cases k <;> rfl
      rw [h3]
      exact h2
    have h4 := key _ _ _ _ hD h1
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have key2 : ∀ (x y : E') (a b c d : ℝ), a • c • x + b • d • y = 0 →
        (a * c) • x + (b * d) • y = 0 := fun x y a b c d h => by
      rw [mul_smul, mul_smul]
      exact h
    have h5 := LinearIndependent.pair_iff.1 h4 (a * deriv (θ i) s) (b * deriv (θ j) t)
      (key2 _ _ _ _ _ _ hab)
    exact ⟨(mul_eq_zero.1 h5.1).resolve_right ((hθ i).2.2 s).ne',
      (mul_eq_zero.1 h5.2).resolve_right ((hθ j).2.2 t).ne'⟩
  · intro i j k s t u h h'
    rcases D.no_triple (Φ.injective h) (Φ.injective h') with h1 | h1 | h1
    · exact Or.inl ((sameParam_reparam_iff hθ).1 h1)
    · exact Or.inr (Or.inl ((sameParam_reparam_iff hθ).1 h1))
    · exact Or.inr (Or.inr ((sameParam_reparam_iff hθ).1 h1))
  · intro i s h
    obtain ⟨j, t, h1, h2⟩ := D.isAhead_crossing h
    obtain ⟨t', rfl⟩ := (hθ j).surjective t
    exact ⟨j, t', congrArg Φ h1, fun h3 => h2 ((sameParam_reparam_iff hθ).2 h3)⟩

end Transport

/-! ### Marked shadows -/

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {o : Manifold.Orientation I M} {p : M → F} {s : F → M}

/-- **One fibre chart at every vertex is enough.**  Let the curves of the marked diagram `D` be
the shadows of embedded smooth curves `c i` in the interior of `M`.  If every vertex lies in the
domain of the base chart of some fibre chart in which the upper branch passes over the lower
one, then `D` is a marked shadow of the curves `c i`: the same holds in every fibre chart. -/
theorem isMarkedShadow_of_exists_isFibreChart {c : Fin n → ℝ → M} {D : MarkedDiagram J F n}
    (hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c i)) (hint : ∀ i s, I.IsInteriorPoint (c i s))
    (hinj : ∀ i j s t, c i s = c j t → SameParam i j s t) (hD : ∀ i s, p (c i s) = D i s)
    (h : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      ∃ e ψ, IsFibreChart o p e ψ ∧ D i s ∈ e.source ∧
        (chartHeight ψ (c j t) < chartHeight ψ (c i s) → D.OverIn e i s j t) ∧
        (chartHeight ψ (c i s) < chartHeight ψ (c j t) → D.OverIn e j t i s)) :
    D.IsMarkedShadow o p c := by
  refine ⟨hD, fun e' ψ' hψ' i j s t hst hne hsrc' hlt => ?_⟩
  obtain ⟨e, ψ, hψ, hsrc, h1, h2⟩ := h i j s t hst hne
  obtain ⟨L, hL⟩ := hψ.exists_linearEquiv_deriv hψ' hsrc hsrc'
  have hxne : c i s ≠ c j t := fun h => hne (hinj i j s t h)
  have key := hψ.planeDet_mul_chartHeight_sub_pos hψ' hsrc hsrc' hL (hint i s) (hint j t)
    (hD i s) ((hD j t).trans hst.symm) hxne
  -- the velocities in the two charts
  have hfun : ∀ (e₀ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (k : Fin n),
      (fun u => e₀ (p (c k u))) = fun u => e₀ (D k u) := fun e₀ k =>
    funext fun u => by rw [hD]
  have hvi : deriv (fun u => e' (D i u)) s = L (deriv (fun u => e (D i u)) s) := by
    rw [← hfun e' i, ← hfun e i]
    exact hL (c i) s (hsm i).contMDiffAt (hint i s) (hD i s)
  have hvj : deriv (fun u => e' (D j u)) t = L (deriv (fun u => e (D j u)) t) := by
    rw [← hfun e' j, ← hfun e j]
    exact hL (c j) t (hsm j).contMDiffAt (hint j t) ((hD j t).trans hst.symm)
  have hmi : D.markedDir e' i s = L (D.markedDir e i s) := by
    rw [markedDir, markedDir, hvi, map_smul]
  have hmj : D.markedDir e' j t = L (D.markedDir e j t) := by
    rw [markedDir, markedDir, hvj, map_smul]
  have hmap := planeDet_map (LinearMap.toContinuousLinearMap L.toLinearMap)
    (D.markedDir e i s) (D.markedDir e j t)
  simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe] at hmap
  show 0 < planeDet (D.markedDir e' i s) (D.markedDir e' j t)
  rw [hmi, hmj, hmap]
  set κ := planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) with hκ
  have hpos : 0 < chartHeight ψ' (c i s) - chartHeight ψ' (c j t) := sub_pos.2 hlt
  rcases lt_trichotomy (chartHeight ψ (c j t)) (chartHeight ψ (c i s)) with hh | hh | hh
  · have hκpos : 0 < κ := by
      have h3 : 0 < (chartHeight ψ (c i s) - chartHeight ψ (c j t)) *
          (chartHeight ψ' (c i s) - chartHeight ψ' (c j t)) := mul_pos (sub_pos.2 hh) hpos
      exact (pos_iff_pos_of_mul_pos key).2 h3
    exact mul_pos hκpos (h1 hh)
  · rw [hh, sub_self, zero_mul, mul_zero] at key
    exact absurd key (lt_irrefl _)
  · have hκneg : κ < 0 := by
      have h3 : (chartHeight ψ (c i s) - chartHeight ψ (c j t)) *
          (chartHeight ψ' (c i s) - chartHeight ψ' (c j t)) < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.2 hh) hpos
      by_contra hcon
      have := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hcon) h3.le
      exact absurd key (not_lt.2 this)
    have h4 : 0 < planeDet (D.markedDir e j t) (D.markedDir e i s) := h2 hh
    rw [Reidemeister.planeDet_swap] at h4
    exact mul_pos_of_neg_of_neg hκneg (neg_pos.1 h4)


/-- Two parameter points of circles of period `2π` are the same point exactly if the parameters
divided by `2π` differ by an integer. -/
theorem sameParam_iff_div {i j : Fin n} {s t : ℝ} :
    SameParam i j s t ↔ i = j ∧ ∃ k : ℤ, t / (2 * Real.pi) = s / (2 * Real.pi) + k := by
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  constructor
  · rintro ⟨rfl, k, hk⟩
    refine ⟨rfl, -k, ?_⟩
    have : t = s - k * (2 * Real.pi) := by linarith
    rw [this]
    push_cast
    field_simp
    ring
  · rintro ⟨rfl, k, hk⟩
    refine ⟨rfl, -k, ?_⟩
    have h1 : t = s + k * (2 * Real.pi) := by
      field_simp at hk
      linarith
    rw [h1]
    push_cast
    ring

/-- The marks of a marked diagram with the marks of another give the same signs. -/
theorem aheadSign_eq_of_iff {D D' : MarkedDiagram J F n} {i : Fin n} {s s' : ℝ}
    (h : D'.IsAhead i s' ↔ D.IsAhead i s) : D'.aheadSign i s' = D.aheadSign i s := by
  unfold aheadSign
  by_cases h1 : D.IsAhead i s
  · rw [if_pos h1, if_pos (h.2 h1)]
  · rw [if_neg h1, if_neg fun h2 => h1 (h.1 h2)]

/-- The isotopy of the transport of a marked diagram. -/
theorem orientedIsotopic_of_transport [IsManifold J ∞ F] [T2Space F] {D D' : MarkedDiagram J F n}
    {Ψ : ℝ → F ≃ₘ⟮J, J⟯ F}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun q : ℝ × F => Ψ q.1 q.2)
    (hΨ0 : Ψ 0 = Diffeomorph.refl J F ∞) {θ : Fin n → ℝ → ℝ} (hθ : ∀ i, IsCircleReparam (θ i))
    (hD : ∀ i t, D' i t = Ψ 1 (D i (θ i t))) (hA : ∀ i t, D'.IsAhead i t ↔ D.IsAhead i (θ i t)) :
    D.OrientedIsotopic D' :=
  ⟨θ, hθ, ⟨inferInstance, inferInstance, Ψ, hΨ, hΨ0, funext fun x => (hD x.1 x.2).symm⟩, hA⟩

/-- **Marked shadows and changes of parameter.**  If `D` is a marked shadow of the curves `c i`
and `D'` is `D` run through by changes of parameter `θ i` of the circles, with the marks carried
along, then `D'` is a marked shadow of the curves `c i ∘ θ i`. -/
theorem IsMarkedShadow.comp_reparam (hps : IsSectioned I J p s) {c : Fin n → ℝ → M}
    {D D' : MarkedDiagram J F n} (hD : D.IsMarkedShadow o p c) {θ : Fin n → ℝ → ℝ}
    (hθ : ∀ i, IsCircleReparam (θ i)) (hD' : ∀ i t, D' i t = D i (θ i t))
    (hA : ∀ i t, D'.IsAhead i t ↔ D.IsAhead i (θ i t)) :
    D'.IsMarkedShadow o p fun i t => c i (θ i t) := by
  refine ⟨fun i t => by rw [hD', hD.1], fun e ψ hψ i j s₁ t₁ hst hne hsrc hlt => ?_⟩
  have he := hψ.contMDiffOn_chart hps
  have hst' : D i (θ i s₁) = D j (θ j t₁) := by rw [← hD', ← hD', hst]
  have hsrc' : D i (θ i s₁) ∈ e.source := by rw [← hD']; exact hsrc
  have hover := hD.2 e ψ hψ i j (θ i s₁) (θ j t₁) hst'
    (fun h => hne ((sameParam_reparam_iff hθ).1 h)) hsrc' hlt
  have hdir : ∀ (k : Fin n) (u : ℝ), D k (θ k u) ∈ e.source →
      D'.markedDir e k u = deriv (θ k) u • D.markedDir e k (θ k u) := by
    intro k u hu
    have h1 : (fun v => e (D' k v)) = (fun v => e (D k v)) ∘ θ k := funext fun v => by
      rw [Function.comp_apply, hD']
    have h2 : DifferentiableAt ℝ (fun v => e (D k v)) (θ k u) :=
      (D.contDiffAt_chart he k hu).differentiableAt (by simp)
    have h3 : DifferentiableAt ℝ (θ k) u := (hθ k).1.differentiable (by simp) u
    rw [markedDir, markedDir, h1, deriv.scomp u h2 h3, aheadSign_eq_of_iff (hA k u), smul_smul,
      smul_smul, mul_comm]
  show 0 < planeDet (D'.markedDir e i s₁) (D'.markedDir e j t₁)
  rw [hdir i s₁ hsrc', hdir j t₁ (hst' ▸ hsrc'), planeDet_smul_left, planeDet_smul_right]
  exact mul_pos ((hθ i).2.2 s₁) (mul_pos ((hθ j).2.2 t₁) hover)

omit [TopologicalSpace M] in
/-- The determinant of the marked half-branches at a vertex of a marked diagram whose curves are
the shadows of curves of period `1` run through with period `2π`. -/
theorem planeDet_markedDir_slowCurves {c : Fin n → ℝ → M} {D : MarkedDiagram J F n}
    (hD : ∀ i t, D i t = p (c i (t / (2 * Real.pi))))
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (i j : Fin n) (s₁ t₁ : ℝ) :
    planeDet (D.markedDir e i s₁) (D.markedDir e j t₁) =
      D.aheadSign i s₁ * D.aheadSign j t₁ * ((2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹) *
        planeDet (deriv (fun r => e (p (c i r))) (s₁ / (2 * Real.pi)))
          (deriv (fun r => e (p (c j r))) (t₁ / (2 * Real.pi))) := by
  have hdir : ∀ (k : Fin n) (u : ℝ), deriv (fun v => e (D k v)) u =
      (2 * Real.pi)⁻¹ • deriv (fun r => e (p (c k r))) (u / (2 * Real.pi)) := by
    intro k u
    have h1 : (fun v => e (D k v)) = fun v => (fun r => e (p (c k r))) ((2 * Real.pi)⁻¹ * v) :=
      funext fun v => by rw [hD, div_eq_inv_mul]
    rw [h1, div_eq_inv_mul]
    exact deriv_comp_mul_left (2 * Real.pi)⁻¹ (fun r => e (p (c k r))) u
  rw [markedDir, markedDir, hdir, hdir, planeDet_smul_left, planeDet_smul_right,
    planeDet_smul_left, planeDet_smul_right]
  ring

/-- Two real numbers with the same sign, the first one not zero, have a positive product. -/
theorem mul_pos_of_sign_eq {x y : ℝ} (h : SignType.sign y = SignType.sign x) (hx : x ≠ 0) :
    0 < x * y := by
  rcases lt_or_gt_of_ne hx with hx' | hx'
  · rw [sign_neg hx', sign_eq_neg_one_iff] at h
    exact mul_pos_of_neg_of_neg hx' h
  · rw [sign_pos hx', sign_eq_one_iff] at h
    exact mul_pos hx' h

/-- **The marks follow a family of regular shadows.**  Let `C v` be a smooth family of core
systems with regular shadows, for the times `v` between `u₁` and `u₂`, whose double points are at
the same parameters at all these times, each double point staying in the domain of one fibre
chart.  If `D₁` is a marked shadow of `C u₁`, then a marked diagram whose curves are the shadows
of `C u₂` and whose marks are those of `D₁` is a marked shadow of `C u₂`. -/
theorem IsMarkedShadow.of_family
    {C : ℝ → Fin n → ℝ → M}
    (hCsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2) {u₁ u₂ : ℝ}
    (hcore : ∀ v ∈ uIcc u₁ u₂, IsCoreSystem I (C v))
    (hreg : ∀ v ∈ uIcc u₁ u₂, IsRegularOver o p (C v) univ)
    (hconst : ∀ v ∈ uIcc u₁ u₂, ∀ i j s t,
      p (C v i s) = p (C v j t) ↔ p (C u₁ i s) = p (C u₁ j t))
    (hchart : ∀ i j s t, IsDoublePoint p (C u₁) i j s t → ∃ e₁ ψ₁, IsFibreChart o p e₁ ψ₁ ∧
      ∀ v ∈ uIcc u₁ u₂, p (C v i s) ∈ e₁.source)
    {D₁ D₂ : MarkedDiagram J F n} (hD₁ : D₁.IsMarkedShadow o p (slowCurves (C u₁)))
    (hD₂ : ∀ i t, D₂ i t = p (C u₂ i (t / (2 * Real.pi))))
    (hA : ∀ i t, D₂.IsAhead i t ↔ D₁.IsAhead i t) :
    D₂.IsMarkedShadow o p (slowCurves (C u₂)) := by
  have h1m : u₁ ∈ uIcc u₁ u₂ := left_mem_uIcc
  have h2m : u₂ ∈ uIcc u₁ u₂ := right_mem_uIcc
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hD₁' : ∀ i t, D₁ i t = p (C u₁ i (t / (2 * Real.pi))) := fun i t => (hD₁.1 i t).symm
  -- the upper branch passes over the lower one in a chart in which the vertex stays
  have key : ∀ (i j : Fin n) (s₁ t₁ : ℝ), D₂ i s₁ = D₂ j t₁ → ¬ SameParam i j s₁ t₁ →
      ∀ e₁ ψ₁, IsFibreChart o p e₁ ψ₁ →
      (∀ v ∈ uIcc u₁ u₂, p (C v i (s₁ / (2 * Real.pi))) ∈ e₁.source) →
      chartHeight ψ₁ (C u₂ j (t₁ / (2 * Real.pi))) <
        chartHeight ψ₁ (C u₂ i (s₁ / (2 * Real.pi))) → D₂.OverIn e₁ i s₁ j t₁ := by
    intro i j s₁ t₁ hst hne e₁ ψ₁ h₁ hsrc hup
    have hne' : ¬ (i = j ∧ ∃ k : ℤ, t₁ / (2 * Real.pi) = s₁ / (2 * Real.pi) + k) :=
      fun h => hne (sameParam_iff_div.2 h)
    have hst₂ : p (C u₂ i (s₁ / (2 * Real.pi))) = p (C u₂ j (t₁ / (2 * Real.pi))) := by
      rw [← hD₂, ← hD₂, hst]
    have hst₁ : p (C u₁ i (s₁ / (2 * Real.pi))) = p (C u₁ j (t₁ / (2 * Real.pi))) :=
      (hconst u₂ h2m i j _ _).1 hst₂
    have hsame : ∀ v ∈ uIcc u₁ u₂,
        p (C v i (s₁ / (2 * Real.pi))) = p (C v j (t₁ / (2 * Real.pi))) := fun v hv =>
      (hconst v hv i j _ _).2 hst₁
    -- the order of the heights at the time `u₁`
    have hup₁ : chartHeight ψ₁ (C u₁ j (t₁ / (2 * Real.pi))) <
        chartHeight ψ₁ (C u₁ i (s₁ / (2 * Real.pi))) :=
      h₁.chartHeight_lt_of_family hCsm (u₀ := u₂) (u₁ := u₁)
        (fun v hv => hcore v (uIcc_comm u₂ u₁ ▸ hv)) hne'
        (fun v hv => hsrc v (uIcc_comm u₂ u₁ ▸ hv)) (fun v hv => hsame v (uIcc_comm u₂ u₁ ▸ hv))
        hup
    have hover : D₁.OverIn e₁ i s₁ j t₁ :=
      hD₁.2 e₁ ψ₁ h₁ i j s₁ t₁ (by rw [hD₁', hD₁', hst₁]) hne
        (by rw [hD₁']; exact hsrc u₁ h1m) hup₁
    have hsign := h₁.sign_planeDet_family_eq hCsm hcore hreg hne' hsrc hsame
    have hx₁ : planeDet (deriv (fun r => e₁ (p (C u₁ i r))) (s₁ / (2 * Real.pi)))
        (deriv (fun r => e₁ (p (C u₁ j r))) (t₁ / (2 * Real.pi))) ≠ 0 :=
      planeDet_ne_zero_of_linearIndependent
        ((hreg u₁ h1m).2.1 e₁ ψ₁ h₁ i j _ _ (mem_univ _) (hsrc u₁ h1m) hst₁ hne')
    have hprod := mul_pos_of_sign_eq hsign hx₁
    have h1 : 0 < planeDet (D₁.markedDir e₁ i s₁) (D₁.markedDir e₁ j t₁) := hover
    rw [planeDet_markedDir_slowCurves hD₁'] at h1
    show 0 < planeDet (D₂.markedDir e₁ i s₁) (D₂.markedDir e₁ j t₁)
    rw [planeDet_markedDir_slowCurves hD₂, aheadSign_eq_of_iff (hA i s₁),
      aheadSign_eq_of_iff (hA j t₁)]
    set A := D₁.aheadSign i s₁ * D₁.aheadSign j t₁ * ((2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹)
    set x₁ := planeDet (deriv (fun r => e₁ (p (C u₁ i r))) (s₁ / (2 * Real.pi)))
      (deriv (fun r => e₁ (p (C u₁ j r))) (t₁ / (2 * Real.pi)))
    set x₂ := planeDet (deriv (fun r => e₁ (p (C u₂ i r))) (s₁ / (2 * Real.pi)))
      (deriv (fun r => e₁ (p (C u₂ j r))) (t₁ / (2 * Real.pi)))
    have h3 : 0 < A * x₂ * (x₁ * x₁) := by
      have h4 : A * x₂ * (x₁ * x₁) = A * x₁ * (x₁ * x₂) := by ring
      rw [h4]
      exact mul_pos h1 hprod
    exact (pos_iff_pos_of_mul_pos h3).2 (mul_self_pos.2 hx₁)
  have hc₂ := hcore u₂ h2m
  refine isMarkedShadow_of_exists_isFibreChart
    (fun i => (hc₂.1 i).comp (contDiff_id.div_const _).contMDiff)
    (fun i t => hc₂.2.2.2.2 i _)
    (fun i j s₁ t₁ h => sameParam_iff_div.2 (hc₂.2.2.2.1 i j _ _ h))
    (fun i t => (hD₂ i t).symm) fun i j s₁ t₁ hst hne => ?_
  have hne' : ¬ (i = j ∧ ∃ k : ℤ, t₁ / (2 * Real.pi) = s₁ / (2 * Real.pi) + k) :=
    fun h => hne (sameParam_iff_div.2 h)
  have hst₂ : p (C u₂ i (s₁ / (2 * Real.pi))) = p (C u₂ j (t₁ / (2 * Real.pi))) := by
    rw [← hD₂, ← hD₂, hst]
  have hst₁ : p (C u₁ i (s₁ / (2 * Real.pi))) = p (C u₁ j (t₁ / (2 * Real.pi))) :=
    (hconst u₂ h2m i j _ _).1 hst₂
  obtain ⟨e₁, ψ₁, h₁, hsrc⟩ := hchart i j _ _ ⟨hst₁, hne'⟩
  have hsame : ∀ v ∈ uIcc u₁ u₂,
      p (C v i (s₁ / (2 * Real.pi))) = p (C v j (t₁ / (2 * Real.pi))) := fun v hv =>
    (hconst v hv i j _ _).2 hst₁
  refine ⟨e₁, ψ₁, h₁, by rw [hD₂]; exact hsrc u₂ h2m, key i j s₁ t₁ hst hne e₁ ψ₁ h₁ hsrc, ?_⟩
  exact key j i t₁ s₁ hst.symm (fun h => hne ⟨h.1.symm, by
    obtain ⟨k, hk⟩ := h.2
    exact ⟨-k, by push_cast; linarith⟩⟩) e₁ ψ₁ h₁ (fun v hv => hsame v hv ▸ hsrc v hv)

end Diagram.MarkedDiagram
