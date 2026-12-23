/-
The Tait numbers of a marked diagram to which kinks are added in disjoint windows.
-/
import Canon.Lemmas.Diagram.MarkedChart
import Canon.Lemmas.Diagram.MarkedShadow.Realization
import Canon.Lemmas.Diagram.MarkedShadow.Regular
import Canon.Lemmas.Diagram.RegularArc
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Reidemeister.PlaneLines
import Canon.Lemmas.Skein.Fibred.Charts
import Canon.Lemmas.Skein.Fibred.HalfTwist
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Window
import Canon.Lemmas.Skein.MarkedReidemeister.ParamSum

/-!
# Counting the kinks

Let `D` and `D'` be marked diagrams on a Hausdorff surface and let `K w` be finitely many
pairwise disjoint sets of the surface, the *windows*.  Suppose that the two diagrams agree
outside the windows, that the old vertices keep their signs, that `D` has no double point in a
window and that `D'` has exactly one double point in the window `K w`, on the curve `ι w`, passed
at the parameters `s w` and `t w`.  Then the Tait number of the `i`-th curve of `D'` is the Tait
number of the `i`-th curve of `D` plus the sum of the signs of the new vertices on the `i`-th
curve (`Diagram.MarkedDiagram.tait_eq_add_sum_of_windows`).

* `Diagram.MarkedDiagram.finite_support_mixedSign`: on a Hausdorff surface only finitely many
  points have a non-zero sign as vertices of two given curves.
* `Diagram.MarkedDiagram.IsMarkedShadow.tait_eq_add_sum_of_kinks`: the same count for marked
  shadows of two core systems which differ in the fibre charts of the windows, where the old
  curve is a sloped segment and the new one lies over a plane curve with one double point; the
  sign of the new vertex is read off the velocities of the plane curve by the sign rule.
* `Skein.FramedKink.kinkPlane`: the plane kink `t ↦ (t - 2 t β(t), h β(t))`, with its velocity
  and its double point; it is a regular curve (`Skein.FramedKink.isRegularArc_kinkPlane`).
* `Skein.FramedKink.tait_kinked`: the Tait numbers of a marked shadow of the cores of a family
  of bands with kinks of given signs inserted in a system of windows.
-/

open scoped Manifold ContDiff Topology

open Set

namespace Diagram

namespace MarkedDiagram

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}

/-- On a Hausdorff surface only finitely many points have a non-zero sign as vertices of two
given curves of a marked diagram. -/
theorem finite_support_mixedSign [T2Space F] (D : MarkedDiagram J F n) (i j : Fin n) :
    (Function.support (D.mixedSign i j)).Finite := by
  have hfin := D.finite_vertexPairs_inter_Ico i j 0 (0 + 2 * Real.pi) 0 (0 + 2 * Real.pi)
  refine (hfin.image fun q : ℝ × ℝ => D i q.1).subset fun P hP => ?_
  by_contra hPV
  refine hP (D.mixedSign_eq_zero fun s t hs ht => ?_)
  by_contra hne
  exact hPV ⟨(toIcoMod Real.two_pi_pos 0 s, toIcoMod Real.two_pi_pos 0 t),
    ⟨D.mem_vertexPairs_toIcoMod (q := (s, t)) ⟨hs.trans ht.symm, hne⟩ 0 0,
      toIcoMod_mem_Ico _ 0 s, toIcoMod_mem_Ico _ 0 t⟩, (D.apply_toIcoMod i 0 s).trans hs⟩

/-- **Kinks in disjoint windows.**  Let two marked diagrams on a Hausdorff surface agree
outside finitely many pairwise disjoint windows `K w`, the old vertices keeping their signs; let
the first have no double point in a window and let the second have exactly one double point in
the window `K w`, on the curve `ι w`, passed at the parameters `s w` and `t w`.  Then every Tait
number of the second diagram is the Tait number of the first plus the signs of the new vertices
on that curve. -/
theorem tait_eq_add_sum_of_windows [T2Space F] {D D' : MarkedDiagram J F n} {W : Type*}
    [Fintype W] (ι : W → Fin n) (K : W → Set F) (s t : W → ℝ)
    (hK : ∀ w w', w ≠ w' → Disjoint (K w) (K w'))
    (hoff : ∀ j u, (∀ w, D j u ∉ K w) → D' j u = D j u)
    (hmem : ∀ w j u, D' j u ∈ K w ↔ D j u ∈ K w)
    (hsign : ∀ j u v, D j u = D j v → ¬ SameParam j j u v → (∀ w, D j u ∉ K w) →
      ((D'.IsAhead j u ↔ D'.IsAhead j v) ↔ (D.IsAhead j u ↔ D.IsAhead j v)))
    (hD : ∀ w j u v, D j u ∈ K w → D j u = D j v → SameParam j j u v)
    (hst : ∀ w, D' (ι w) (s w) = D' (ι w) (t w) ∧ ¬ SameParam (ι w) (ι w) (s w) (t w) ∧
      D' (ι w) (s w) ∈ K w)
    (hD' : ∀ w j u v, D' j u ∈ K w → D' j u = D' j v → ¬ SameParam j j u v →
      j = ι w ∧ D' j u = D' (ι w) (s w))
    (i : Fin n) :
    D'.tait i = D.tait i +
      ∑ w, if ι w = i then D'.vertexSign (ι w) (ι w) (s w, t w) else 0 := by
  classical
  rw [← Finset.sum_filter]
  set V : Finset W := Finset.univ.filter fun w => ι w = i with hV
  set S : Finset F := V.image fun w => D' (ι w) (s w) with hS
  -- the new vertices are different points
  have hinj : Set.InjOn (fun w => D' (ι w) (s w)) (V : Set W) := by
    intro w _ w' _ hww'
    by_contra hne
    exact Set.disjoint_left.1 (hK w w' hne) (hst w).2.2 (by
      show D' (ι w) (s w) ∈ K w'
      have h1 : D' (ι w) (s w) = D' (ι w') (s w') := hww'
      rw [h1]
      exact (hst w').2.2)
  -- the first diagram has no vertex in a window
  have hD0 : ∀ w, ∀ x ∈ K w, D.selfSign i x = 0 := fun w x hx =>
    D.mixedSign_eq_zero fun u v hu hv => hD w i u v (by rw [hu]; exact hx) (hu.trans hv.symm)
  -- away from the new vertices the signs are the same
  have hA : ∀ x, x ∉ S → D'.selfSign i x = D.selfSign i x := by
    intro x hxS
    by_cases hx : ∃ w, x ∈ K w
    · obtain ⟨w, hxw⟩ := hx
      rw [hD0 w x hxw]
      refine D'.mixedSign_eq_zero fun u v hu hv => ?_
      by_contra hne
      obtain ⟨hj, hx'⟩ := hD' w i u v (by rw [hu]; exact hxw) (hu.trans hv.symm) hne
      exact hxS (Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj.symm⟩,
        hx'.symm.trans hu⟩)
    · push Not at hx
      have hto : ∀ u, D' i u = x → D i u = x := fun u hu => by
        rw [← hoff i u fun w hw => hx w (by rw [← hu]; exact (hmem w i u).2 hw)]
        exact hu
      have hfrom : ∀ u, D i u = x → D' i u = x := fun u hu => by
        rw [hoff i u fun w => by rw [hu]; exact hx w]
        exact hu
      refine mixedSign_eq_of_forall_exists (fun u v hu hv => ?_) (fun u v hu hv => ?_)
      · refine ⟨u, v, hto u hu, hto v hv, id, fun hiff => ?_⟩
        by_cases hsp : SameParam i i u v
        · exact D.isAhead_iff_of_sameParam hsp
        · exact (hsign i u v ((hto u hu).trans (hto v hv).symm) hsp
            fun w => by rw [hto u hu]; exact hx w).1 hiff
      · refine ⟨u, v, hfrom u hu, hfrom v hv, id, fun hiff => ?_⟩
        by_cases hsp : SameParam i i u v
        · exact D'.isAhead_iff_of_sameParam hsp
        · exact (hsign i u v (hu.trans hv.symm) hsp fun w => by rw [hu]; exact hx w).2 hiff
  -- the signs at the new vertices
  have hB : ∀ w ∈ V, D.selfSign i (D' (ι w) (s w)) = 0 ∧
      D'.selfSign i (D' (ι w) (s w)) = D'.vertexSign (ι w) (ι w) (s w, t w) := by
    intro w hw
    obtain rfl : ι w = i := (Finset.mem_filter.1 hw).2
    exact ⟨hD0 w _ (hst w).2.2, D'.mixedSign_of_vertex (hst w).1 (hst w).2.1⟩
  have hfun : D'.selfSign i =
      fun x => D.selfSign i x + if x ∈ S then D'.selfSign i x else 0 := by
    funext x
    by_cases hxS : x ∈ S
    · rw [if_pos hxS]
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hxS
      rw [(hB w hw).1, zero_add]
    · rw [if_neg hxS, add_zero, hA x hxS]
  have hfin2 : (Function.support fun x => if x ∈ S then D'.selfSign i x else 0).Finite :=
    S.finite_toSet.subset fun x hx => by
      by_contra hxS
      exact hx (if_neg hxS)
  have hsum : (∑ᶠ x, if x ∈ S then D'.selfSign i x else 0) =
      ∑ w ∈ V, D'.vertexSign (ι w) (ι w) (s w, t w) := by
    rw [finsum_eq_sum_of_support_subset _ (s := S) fun x hx => by
      by_contra hxS
      exact hx (if_neg hxS)]
    rw [Finset.sum_congr rfl fun x hx => if_pos hx, hS, Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun w hw => (hB w hw).2
  have htait : D'.tait i = ∑ᶠ x, (D.selfSign i x + if x ∈ S then D'.selfSign i x else 0) := by
    unfold tait
    exact finsum_congr fun x => congrFun hfun x
  have hfin1 : (Function.support (D.selfSign i)).Finite := D.finite_support_mixedSign i i
  rw [htait, finsum_add_distrib hfin1 hfin2, hsum]
  rfl

/-! ### Kinks of the curves above the diagram -/

namespace IsMarkedShadow

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {p : M → F}

/-- **Counting the kinks of a marked shadow.**  Let `D` and `D'` be marked shadows of the core
systems `c` and `c'` over a Hausdorff surface, and let there be finitely many windows: pairwise
disjoint closed sets `K w` of the surface, each inside the base of a fibre chart `(e w, ψ w)`,
met by `D` only in the arc `s₀ w + a w * τ`, `|τ| ≤ 1`, of the curve `ι w`.  In the chart of the
window the old curve is the sloped segment `(τ, 0, τ)` and the new curve is `(γ w τ, τ)`, for a
plane curve `γ w` whose only double point is passed at `-t₀ w` and `t₀ w`; outside the open
windows the two systems agree.  Then the Tait number of every curve of `D'` is that of `D` plus
the sum of the numbers `ε w = ±1` of its windows, where `ε w` is the sign opposite to that of the
determinant of the velocities of `γ w` at `-t₀ w` and at `t₀ w`. -/
theorem tait_eq_add_sum_of_kinks [T2Space F] {c c' : Fin n → ℝ → M} {D D' : MarkedDiagram J F n}
    (hD : IsMarkedShadow o p c D) (hD' : IsMarkedShadow o p c' D')
    (hc : IsCoreSystem I fun i s => c i (2 * Real.pi * s))
    (hc' : IsCoreSystem I fun i s => c' i (2 * Real.pi * s)) (hp : IsFibred o p)
    {W : Type*} [Fintype W] (ι : W → Fin n) (K : W → Set F) (s₀ a t₀ : W → ℝ)
    (e : W → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : W → EuclideanSpace ℝ (Fin 3) → M) (γ : W → ℝ → EuclideanSpace ℝ (Fin 2))
    (ε : W → ℤ)
    (hψ : ∀ w, IsFibreChart o p (e w) (ψ w))
    (hKc : ∀ w, IsClosed (K w)) (hKs : ∀ w, K w ⊆ (e w).source)
    (hK : ∀ w w', w ≠ w' → Disjoint (K w) (K w'))
    (ha : ∀ w, 0 < a w ∧ a w < Real.pi) (ht₀ : ∀ w, 0 < t₀ w ∧ t₀ w < 1)
    (hold : ∀ w, ∀ τ ∈ Icc (-1 : ℝ) 1, c (ι w) (s₀ w + a w * τ) = ψ w !₂[τ, 0, τ])
    (hnew : ∀ w, ∀ τ ∈ Icc (-1 : ℝ) 1,
      c' (ι w) (s₀ w + a w * τ) = ψ w !₂[γ w τ 0, γ w τ 1, τ])
    (hKold : ∀ w, ∀ τ ∈ Icc (-1 : ℝ) 1, (e w).symm !₂[τ, 0] ∈ K w)
    (hKnew : ∀ w, ∀ τ ∈ Icc (-1 : ℝ) 1, (e w).symm (γ w τ) ∈ K w)
    (hoff : ∀ j u, (∀ w, j = ι w → ∀ τ ∈ Ioo (-1 : ℝ) 1, ∀ k : ℤ,
      u ≠ s₀ w + a w * τ + k * (2 * Real.pi)) → c' j u = c j u)
    (hmeet : ∀ w j u, D j u ∈ K w →
      j = ι w ∧ ∃ τ ∈ Icc (-1 : ℝ) 1, ∃ k : ℤ, u = s₀ w + a w * τ + k * (2 * Real.pi))
    (hγd : ∀ w, DifferentiableAt ℝ (γ w) (-t₀ w) ∧ DifferentiableAt ℝ (γ w) (t₀ w))
    (hγ : ∀ w, ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ τ' ∈ Icc (-1 : ℝ) 1, γ w τ = γ w τ' → τ < τ' →
      τ = -t₀ w ∧ τ' = t₀ w)
    (hγ₀ : ∀ w, γ w (-t₀ w) = γ w (t₀ w))
    (hε : ∀ w, (ε w = 1 ∨ ε w = -1) ∧
      planeDet (deriv (γ w) (-t₀ w)) (deriv (γ w) (t₀ w)) * (ε w : ℝ) < 0)
    (i : Fin n) :
    D'.tait i = D.tait i + ∑ w, if ι w = i then ε w else 0 := by
  classical
  have hpi := Real.pi_pos
  -- the two diagrams in the windows
  have hDold : ∀ w, ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ k : ℤ,
      D (ι w) (s₀ w + a w * τ + k * (2 * Real.pi)) = (e w).symm !₂[τ, 0] := by
    intro w τ hτ k
    rw [(D.periodic (ι w)).int_mul k, ← hD.1, hold w τ hτ, (hψ w).proj]
    congr 1
  have hDnew : ∀ w, ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ k : ℤ,
      D' (ι w) (s₀ w + a w * τ + k * (2 * Real.pi)) = (e w).symm (γ w τ) := by
    intro w τ hτ k
    rw [(D'.periodic (ι w)).int_mul k, ← hD'.1, hnew w τ hτ, (hψ w).proj]
    congr 1
    ext l
    fin_cases l <;> simp
  have hDnew0 : ∀ w, ∀ τ ∈ Icc (-1 : ℝ) 1,
      D' (ι w) (s₀ w + a w * τ) = (e w).symm (γ w τ) := by
    intro w τ hτ
    have h := hDnew w τ hτ 0
    simpa using h
  have hinj : ∀ w {x y : EuclideanSpace ℝ (Fin 2)}, (e w).symm x = (e w).symm y → x = y := by
    intro w x y hxy
    have hx : x ∈ (e w).target := by rw [(hψ w).target_eq]; trivial
    have hy : y ∈ (e w).target := by rw [(hψ w).target_eq]; trivial
    rw [← (e w).right_inv hx, ← (e w).right_inv hy, hxy]
  have hinK : ∀ w, ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ k : ℤ,
      D (ι w) (s₀ w + a w * τ + k * (2 * Real.pi)) ∈ K w := fun w τ hτ k => by
    rw [hDold w τ hτ k]
    exact hKold w τ hτ
  have hinK' : ∀ w, ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ k : ℤ,
      D' (ι w) (s₀ w + a w * τ + k * (2 * Real.pi)) ∈ K w := fun w τ hτ k => by
    rw [hDnew w τ hτ k]
    exact hKnew w τ hτ
  -- outside the windows
  have hcoff : ∀ j u, (∀ w, D j u ∉ K w) → c' j u = c j u := by
    intro j u hu
    refine hoff j u fun w hj τ hτ k huk => hu w ?_
    subst hj
    rw [huk]
    exact hinK w τ (Ioo_subset_Icc_self hτ) k
  have hoffD : ∀ j u, (∀ w, D j u ∉ K w) → D' j u = D j u := fun j u hu => by
    rw [← hD'.1, ← hD.1, hcoff j u hu]
  have hmemD : ∀ w j u, D' j u ∈ K w ↔ D j u ∈ K w := by
    intro w j u
    constructor
    · intro h
      by_cases hex : ∃ w', D j u ∈ K w'
      · obtain ⟨w', hw'⟩ := hex
        obtain ⟨rfl, τ, hτ, k, rfl⟩ := hmeet w' j u hw'
        have h' := hinK' w' τ hτ k
        by_cases hww : w = w'
        · rw [hww]
          exact hw'
        · exact absurd h' (Set.disjoint_left.1 (hK w w' hww) h)
      · push Not at hex
        rw [hoffD j u hex] at h
        exact h
    · intro h
      obtain ⟨rfl, τ, hτ, k, rfl⟩ := hmeet w j u h
      exact hinK' w τ hτ k
  -- the old vertices keep their signs
  have hsignD : ∀ j u v, D j u = D j v → ¬ SameParam j j u v → (∀ w, D j u ∉ K w) →
      ((D'.IsAhead j u ↔ D'.IsAhead j v) ↔ (D.IsAhead j u ↔ D.IsAhead j v)) := by
    intro j u v huv hne hu
    have hv : ∀ w, D j v ∉ K w := fun w => by
      rw [← huv]
      exact hu w
    obtain ⟨e₀, ψ₀, hψ₀, hsrc⟩ := hp (c j u) (hc.isInteriorPoint_of_two_pi j u)
    rw [hD.1] at hsrc
    have hev : ∀ u₁, (∀ w, D j u₁ ∉ K w) →
        (fun x => e₀ (D' j x)) =ᶠ[𝓝 u₁] fun x => e₀ (D j x) := by
      intro u₁ hu₁
      have hopen : IsOpen {x : ℝ | ∀ w, D j x ∉ K w} := by
        have h1 : {x : ℝ | ∀ w, D j x ∉ K w} = ⋂ w, (D j) ⁻¹' (K w)ᶜ := by
          ext x
          simp
        rw [h1]
        exact isOpen_iInter_of_finite fun w =>
          (hKc w).isOpen_compl.preimage (D.contMDiff j).continuous
      filter_upwards [hopen.mem_nhds hu₁] with x hx
      rw [hoffD j x hx]
    have h1 := hD.isAhead_iff_isAhead_iff hc hψ₀ huv hne hsrc
    have huv' : D' j u = D' j v := by rw [hoffD j u hu, hoffD j v hv, huv]
    have hsrc' : D' j u ∈ e₀.source := by
      rw [hoffD j u hu]
      exact hsrc
    have h2 := hD'.isAhead_iff_isAhead_iff hc' hψ₀ huv' hne hsrc'
    rw [h1, h2, (hev u hu).deriv_eq, (hev v hv).deriv_eq, hcoff j u hu, hcoff j v hv]
  -- the old diagram has no double point in a window
  have hDno : ∀ w j u v, D j u ∈ K w → D j u = D j v → SameParam j j u v := by
    intro w j u v hu huv
    obtain ⟨rfl, τ, hτ, k, rfl⟩ := hmeet w j u hu
    obtain ⟨-, τ', hτ', k', rfl⟩ := hmeet w (ι w) v (by rw [← huv]; exact hu)
    rw [hDold w τ hτ k, hDold w τ' hτ' k'] at huv
    have h1 := hinj w huv
    have h2 : τ = τ' := by
      have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h1
      simpa using h3
    refine ⟨rfl, k - k', ?_⟩
    rw [h2]
    push_cast
    ring
  -- the new vertices
  have hmt : ∀ w, -t₀ w ∈ Icc (-1 : ℝ) 1 := fun w =>
    ⟨by linarith [(ht₀ w).2], by linarith [(ht₀ w).1]⟩
  have hpt : ∀ w, t₀ w ∈ Icc (-1 : ℝ) 1 := fun w => ⟨by linarith [(ht₀ w).1], (ht₀ w).2.le⟩
  have hstD : ∀ w, D' (ι w) (s₀ w + a w * -t₀ w) = D' (ι w) (s₀ w + a w * t₀ w) ∧
      ¬ SameParam (ι w) (ι w) (s₀ w + a w * -t₀ w) (s₀ w + a w * t₀ w) ∧
      D' (ι w) (s₀ w + a w * -t₀ w) ∈ K w := by
    intro w
    refine ⟨by rw [hDnew0 w _ (hmt w), hDnew0 w _ (hpt w), hγ₀ w], ?_, by
      rw [hDnew0 w _ (hmt w)]
      exact hKnew w _ (hmt w)⟩
    rintro ⟨-, k, hk⟩
    have h1 : (k : ℝ) * (2 * Real.pi) = -(2 * (a w * t₀ w)) := by
      rw [← hk]
      ring
    have h2 : 0 < a w * t₀ w := mul_pos (ha w).1 (ht₀ w).1
    have h3 : a w * t₀ w < Real.pi := by nlinarith [(ha w).1, (ha w).2, (ht₀ w).1, (ht₀ w).2]
    have h4 : (-1 : ℝ) < k := by nlinarith
    have h5 : (k : ℝ) < 0 := by nlinarith
    have h6 : (-1 : ℤ) < k := by exact_mod_cast h4
    have h7 : k < 0 := by exact_mod_cast h5
    omega
  have hDone : ∀ w j u v, D' j u ∈ K w → D' j u = D' j v → ¬ SameParam j j u v →
      j = ι w ∧ D' j u = D' (ι w) (s₀ w + a w * -t₀ w) := by
    intro w j u v hu huv hne
    obtain ⟨rfl, τ, hτ, k, rfl⟩ := hmeet w j u ((hmemD w j u).1 hu)
    obtain ⟨-, τ', hτ', k', rfl⟩ :=
      hmeet w (ι w) v ((hmemD w _ v).1 (by rw [← huv]; exact hu))
    refine ⟨rfl, ?_⟩
    rw [hDnew w τ hτ k, hDnew w τ' hτ' k'] at huv
    have h1 := hinj w huv
    rw [hDnew w τ hτ k, hDnew0 w _ (hmt w)]
    rcases lt_trichotomy τ τ' with hlt | heq | hgt
    · rw [(hγ w τ hτ τ' hτ' h1 hlt).1]
    · exact absurd ⟨rfl, k - k', by rw [heq]; push_cast; ring⟩ hne
    · rw [(hγ w τ' hτ' τ hτ h1.symm hgt).2, hγ₀ w]
  -- the signs of the new vertices
  have hsgn : ∀ w,
      D'.vertexSign (ι w) (ι w) (s₀ w + a w * -t₀ w, s₀ w + a w * t₀ w) = ε w := by
    intro w
    obtain ⟨h1, h2, h3⟩ := hstD w
    have hrule := hD'.isAhead_iff_isAhead_iff hc' (hψ w) h1 h2 (hKs w h3)
    have ha0 : a w ≠ 0 := (ha w).1.ne'
    have hderiv : ∀ τ₀ ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (γ w) τ₀ →
        deriv (fun u => e w (D' (ι w) u)) (s₀ w + a w * τ₀) = (a w)⁻¹ • deriv (γ w) τ₀ := by
      intro τ₀ hτ₀ hd
      have hval : (s₀ w + a w * τ₀ - s₀ w) / a w = τ₀ := by
        field_simp
        ring
      have hin : HasDerivAt (fun u : ℝ => (u - s₀ w) / a w) (a w)⁻¹ (s₀ w + a w * τ₀) := by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_id (s₀ w + a w * τ₀)).sub_const (s₀ w)).div_const (a w)
      have hev : (fun u => e w (D' (ι w) u)) =ᶠ[𝓝 (s₀ w + a w * τ₀)]
          fun u => γ w ((u - s₀ w) / a w) := by
        have hmem : ∀ᶠ u in 𝓝 (s₀ w + a w * τ₀), (u - s₀ w) / a w ∈ Ioo (-1 : ℝ) 1 := by
          refine hin.continuousAt.eventually ?_
          show ∀ᶠ y in 𝓝 ((s₀ w + a w * τ₀ - s₀ w) / a w), y ∈ Ioo (-1 : ℝ) 1
          rw [hval]
          exact isOpen_Ioo.mem_nhds hτ₀
        filter_upwards [hmem] with u hu
        have hu' : u = s₀ w + a w * ((u - s₀ w) / a w) := by
          field_simp
          ring
        conv_lhs => rw [hu']
        rw [hDnew0 w _ (Ioo_subset_Icc_self hu),
          (e w).right_inv (by rw [(hψ w).target_eq]; trivial)]
      rw [hev.deriv_eq]
      have hout : HasDerivAt (γ w) (deriv (γ w) τ₀)
          ((fun u : ℝ => (u - s₀ w) / a w) (s₀ w + a w * τ₀)) := by
        show HasDerivAt (γ w) (deriv (γ w) τ₀) ((s₀ w + a w * τ₀ - s₀ w) / a w)
        rw [hval]
        exact hd.hasDerivAt
      exact (HasDerivAt.scomp (h := fun u : ℝ => (u - s₀ w) / a w) (s₀ w + a w * τ₀)
        hout hin).deriv
    have hheight : ∀ τ ∈ Icc (-1 : ℝ) 1,
        chartHeight (ψ w) (c' (ι w) (s₀ w + a w * τ)) = τ := by
      intro τ hτ
      rw [hnew w τ hτ, (hψ w).chartHeight_eq (mem_range_self _), (hψ w).fibreInv_apply]
      simp
    rw [hderiv _ ⟨by linarith [(ht₀ w).2], by linarith [(ht₀ w).1]⟩ (hγd w).1,
      hderiv _ ⟨by linarith [(ht₀ w).1], (ht₀ w).2⟩ (hγd w).2, hheight _ (hmt w),
      hheight _ (hpt w), Reidemeister.planeDet_smul_left, Reidemeister.planeDet_smul_right] at hrule
    obtain ⟨hε1, hε2⟩ := hε w
    have ha' : 0 < (a w)⁻¹ := inv_pos.2 (ha w).1
    have ht := (ht₀ w).1
    set pd := planeDet (deriv (γ w) (-t₀ w)) (deriv (γ w) (t₀ w)) with hpd
    have hform : (a w)⁻¹ * ((a w)⁻¹ * pd) * (-t₀ w - t₀ w) =
        (a w)⁻¹ * (a w)⁻¹ * (2 * t₀ w) * (-pd) := by ring
    rw [hform] at hrule
    have hpos : 0 < (a w)⁻¹ * (a w)⁻¹ * (2 * t₀ w) := by positivity
    unfold vertexSign
    rcases hε1 with h | h
    · rw [h] at hε2 ⊢
      push_cast at hε2
      rw [if_pos]
      rw [hrule]
      exact mul_pos hpos (by linarith)
    · rw [h] at hε2 ⊢
      push_cast at hε2
      rw [if_neg]
      rw [hrule, not_lt]
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
  rw [tait_eq_add_sum_of_windows ι K (fun w => s₀ w + a w * -t₀ w) (fun w => s₀ w + a w * t₀ w)
    hK hoffD hmemD hsignD hDno hstD hDone i]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by rw [hsgn w]

end IsMarkedShadow

end MarkedDiagram

end Diagram

/-! ### The plane kink -/

namespace Skein.FramedKink

open Diagram Diagram.MarkedDiagram Skein.Fibred

/-- The plane kink of sign `h`: the curve `t ↦ (t - 2 t β(t), h β(t))`, which is the first axis
outside `(-1, 1)` and has one loop, above the axis if `h` is positive. -/
noncomputable def kinkPlane (h t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[kinkX t, h * bump t]

/-- The velocity of the plane kink. -/
theorem hasDerivAt_kinkPlane (h t : ℝ) :
    HasDerivAt (kinkPlane h) !₂[deriv kinkX t, h * deriv bump t] t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (contDiff_kinkX.differentiable (by simp) t).hasDerivAt
  · exact (differentiable_bump t).hasDerivAt.const_mul h

/-- The velocity of the plane kink. -/
theorem deriv_kinkPlane (h t : ℝ) :
    deriv (kinkPlane h) t = !₂[deriv kinkX t, h * deriv bump t] :=
  (hasDerivAt_kinkPlane h t).deriv

/-- The plane kink passes through the origin at the two parameters where the bump is `1/2`. -/
theorem kinkPlane_neg_eq (h : ℝ) {t₀ : ℝ} (ht₀ : bump t₀ = 1 / 2) :
    kinkPlane h (-t₀) = kinkPlane h t₀ := by
  have h0 : kinkX t₀ = 0 := by
    unfold kinkX
    rw [ht₀]
    ring
  simp [kinkPlane, kinkX_neg, bump_neg, h0]

/-- **The double point of the plane kink.**  The plane kink passes through the same point at two
different parameters only at the two opposite parameters where the bump is `1/2`. -/
theorem eq_neg_of_kinkPlane_eq {h t₀ t t' : ℝ} (hh : h ≠ 0) (h0 : 0 < t₀) (h1 : t₀ < 1)
    (ht₀ : bump t₀ = 1 / 2) (heq : kinkPlane h t = kinkPlane h t') (hlt : t < t') :
    t = -t₀ ∧ t' = t₀ := by
  have hx : kinkX t = kinkX t' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) heq
  have hb : bump t = bump t' :=
    mul_left_cancel₀ hh (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) heq)
  rcases eq_or_eq_neg_of_kinkX_eq hx hb with h2 | ⟨h2, h3⟩
  · exact absurd h2 hlt.ne
  · have ht' : 0 < t' := by linarith
    have hb' : bump t' = bump t₀ := by rw [← hb, h3, ht₀]
    rcases abs_eq_abs_of_bump_eq hb' with h4 | ⟨-, h5⟩
    · rw [abs_of_pos ht', abs_of_pos h0] at h4
      exact ⟨by linarith, h4⟩
    · rw [abs_of_pos h0] at h5
      linarith

/-- The determinant of the two velocities of the plane kink at its double point. -/
theorem planeDet_deriv_kinkPlane (h : ℝ) {t₀ : ℝ} (ht₀ : bump t₀ = 1 / 2) :
    planeDet (deriv (kinkPlane h) (-t₀)) (deriv (kinkPlane h) t₀) =
      -(4 * t₀ * h * deriv bump t₀ ^ 2) := by
  rw [deriv_kinkPlane, deriv_kinkPlane, deriv_kinkX, deriv_kinkX, bump_neg,
    deriv_bump_neg_apply, ht₀]
  simp only [planeDet]
  simp
  ring

/-- The velocity of the plane kink does not vanish. -/
theorem deriv_kinkPlane_ne_zero {h : ℝ} (hh : h ≠ 0) (t : ℝ) : deriv (kinkPlane h) t ≠ 0 := by
  intro h0
  rw [deriv_kinkPlane] at h0
  have h1 : deriv kinkX t = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
  have h2 : h * deriv bump t = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
  have h3 : deriv bump t = 0 := (mul_eq_zero.1 h2).resolve_left hh
  rw [deriv_kinkX, h3] at h1
  have h4 : bump t = 1 / 2 := by linarith
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rcases lt_or_ge (-1) t with ht1 | ht1
    · exact (deriv_bump_pos ht1 ht).ne' h3
    · rw [bump_of_one_le_abs (by rw [abs_of_neg ht]; linarith)] at h4
      norm_num at h4
  · rw [bump_zero] at h4
    norm_num at h4
  · rcases lt_or_ge t 1 with ht1 | ht1
    · exact (deriv_bump_neg ht ht1).ne h3
    · rw [bump_of_one_le_abs (by rw [abs_of_pos ht]; exact ht1)] at h4
      norm_num at h4

/-- **The plane kink is a regular curve**: its velocity does not vanish, its double point is
transversal, and it has no triple point. -/
theorem isRegularArc_kinkPlane {h : ℝ} (hh : h ≠ 0) (J : Set ℝ) :
    IsRegularArc (kinkPlane h) J := by
  have key : ∀ {t t' : ℝ}, t < t' → kinkPlane h t = kinkPlane h t' →
      t = -t' ∧ 0 < t' ∧ t' < 1 ∧ bump t' = 1 / 2 := by
    intro t t' hlt heq
    have hx : kinkX t = kinkX t' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) heq
    have hb : bump t = bump t' :=
      mul_left_cancel₀ hh (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) heq)
    rcases eq_or_eq_neg_of_kinkX_eq hx hb with h2 | ⟨h2, h3⟩
    · exact absurd h2 hlt.ne
    · have ht' : 0 < t' := by linarith
      refine ⟨by linarith, ht', ?_, by rw [← hb, h3]⟩
      by_contra h1
      have hb' : bump t' = 0 := bump_of_one_le_abs (by rw [abs_of_pos ht']; linarith)
      rw [hb, hb'] at h3
      norm_num at h3
  refine ⟨fun t _ => deriv_kinkPlane_ne_zero hh t, fun t _ t' _ hlt heq => ?_,
    fun t _ t' _ t'' _ hlt hlt' heq heq' => ?_⟩
  · obtain ⟨rfl, h0, h1, hb⟩ := key hlt heq
    rw [planeDet_deriv_kinkPlane h hb]
    have hd := deriv_bump_neg h0 h1
    have hd2 : 0 < deriv bump t' ^ 2 := by
      rw [sq]
      exact mul_pos_of_neg_of_neg hd hd
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h0.ne') hh) hd2.ne')
  · obtain ⟨h1, h2, -, -⟩ := key hlt heq
    obtain ⟨h3, -, -, -⟩ := key hlt' heq'
    linarith

/-! ### The Tait numbers of the kinked diagram -/

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H' F] [IsManifold J ∞ F] {n : ℕ}

/-- **The Tait numbers of the kinked diagram.**  Let the family of bands `b` realise the marked
diagram `D` and let a system of windows of `b` be given, with a sign `h w = ±1` for every
window.  Let `c'` be a core system which in the chart of every window is the sloped line with the
plane kink of sign `h w` inserted, `(kinkX t, h w · β(t), t)`, and which agrees with the cores
of `b` outside the supports `|t| < 1` of the kinks.  Then for every marked shadow `D'` of `c'`
the Tait number of the `i`-th curve of `D'` is that of `D` plus the sum of the signs of the
windows of the `i`-th band. -/
theorem tait_kinked {W : Type*} [Fintype W] (hE : Module.finrank ℝ E = 3)
    (hE' : Module.finrank ℝ E' = 2) (o : Manifold.Orientation I M) {p : M → F} {s : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I J p s) {D : MarkedDiagram J F n}
    {b : Fin n → ℝ × ℝ → M} (hb : IsRealizationBand D o p b) {win : W → Window n M F}
    (hw : IsWindowSystem o p b win) (h : W → ℤ) (hh : ∀ w, h w = 1 ∨ h w = -1)
    {c' : Fin n → ℝ → M} (hc' : IsCoreSystem I fun i s => c' i (2 * Real.pi * s))
    (hin : ∀ w t, |t| < 2 → c' (win w).comp ((win w).mid + (win w).scale * t) =
      (win w).chart !₂[kinkX t, h w * bump t, t])
    (hout : ∀ j u, (∀ w, (win w).comp = j → ∀ m : ℤ,
      1 ≤ |(u - (win w).mid - m * (2 * Real.pi)) / (win w).scale|) → c' j u = b j (u, 0))
    {D' : MarkedDiagram J F n} (hD' : D'.IsMarkedShadow o p c') (i : Fin n) :
    D'.tait i = D.tait i + ∑ w, if (win w).comp = i then h w else 0 := by
  obtain ⟨t₀, ht0, ht1, hbt⟩ := exists_bump_eq_half
  have hp := isFibred_of_isIBundleWithZeroSection hE hE' hps o
  have hcb := isCoreSystem_of_isTwistedBandFamily hb.1
  have hsq : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have htar : ∀ w (v : EuclideanSpace ℝ (Fin 2)), v ∈ (win w).base.target := fun w v => by
    rw [(hw.isFibreChart w).target_eq]
    trivial
  have hproj : ∀ w (x y z : ℝ),
      p ((win w).chart !₂[x, y, z]) = (win w).base.symm !₂[x, y] := fun w x y z => by
    rw [(hw.isFibreChart w).proj]
    congr 1
  have hsinj : ∀ w {x y : EuclideanSpace ℝ (Fin 2)},
      (win w).base.symm x = (win w).base.symm y → x = y := fun w x y hxy => by
    rw [← (win w).base.right_inv (htar w x), ← (win w).base.right_inv (htar w y), hxy]
  have habs : ∀ τ ∈ Icc (-1 : ℝ) 1, |τ| < 2 := fun τ hτ =>
    abs_lt.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hcore : ∀ w τ, |τ| < 2 →
      b (win w).comp ((win w).mid + (win w).scale * τ, 0) = (win w).chart !₂[τ, 0, τ] := by
    intro w τ hτ
    have h1 := hw.band_eq w τ 0 hτ (by simp)
    simpa using h1
  have hcontq : Continuous fun q : ℝ × ℝ => (!₂[q.1, q.2] : EuclideanSpace ℝ (Fin 2)) := by
    fun_prop
  refine hb.isMarkedShadow.tait_eq_add_sum_of_kinks hD' hcb hc' hp (fun w => (win w).comp)
    (fun w => (fun q : ℝ × ℝ => (win w).base.symm !₂[q.1, q.2]) ''
      (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (fun w => (win w).mid) (fun w => (win w).scale) (fun _ => t₀) (fun w => (win w).base)
    (fun w => (win w).chart) (fun w => kinkPlane (h w)) h hw.isFibreChart ?hKc ?hKs ?hK ?ha
    (fun _ => ⟨ht0, ht1⟩) ?hold ?hnew ?hKold ?hKnew ?hoff ?hmeet ?hγd ?hγ ?hγ₀ ?hε i
  case hKc =>
    intro w
    exact (hsq.image_of_continuousOn ((win w).base.continuousOn_symm.comp_continuous hcontq
      fun q => htar w _).continuousOn).isClosed
  case hKs =>
    rintro w _ ⟨q, -, rfl⟩
    exact (win w).base.map_target (htar w _)
  case hK =>
    intro w w' hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', hqq⟩
    refine hw.disjoint w w' hne !₂[q.1, q.2, 0] !₂[q'.1, q'.2, 0] (habs _ hq.1) (habs _ hq.2)
      (habs _ hq'.1) (habs _ hq'.2) ?_
    rw [hproj, hproj]
    exact hqq.symm
  case ha =>
    intro w
    have h1 := hw.pos_lt w
    exact ⟨hw.scale_pos w, by linarith [Real.pi_pos]⟩
  case hold =>
    intro w τ hτ
    exact hcore w τ (habs τ hτ)
  case hnew =>
    intro w τ hτ
    exact hin w τ (habs τ hτ)
  case hKold =>
    intro w τ hτ
    exact ⟨(τ, 0), ⟨hτ, by constructor <;> norm_num⟩, rfl⟩
  case hKnew =>
    intro w τ hτ
    refine ⟨(kinkX τ, h w * bump τ), ⟨?_, ?_⟩, rfl⟩
    · have h1 := abs_sub_mul_bump_le (abs_le.2 hτ) zero_le_one le_rfl
      have h2 : kinkX τ = τ - 1 * (2 * τ * bump τ) := by
        unfold kinkX
        ring
      rw [h2]
      exact abs_le.1 h1
    · have hb0 := bump_nonneg τ
      have hb1 := bump_le_one τ
      rcases hh w with h1 | h1 <;> rw [h1] <;> push_cast <;> constructor <;> linarith
  case hoff =>
    intro j u hyp
    refine hout j u fun w hj m => ?_
    by_contra hlt
    push Not at hlt
    have hne := (hw.scale_pos w).ne'
    refine hyp w hj.symm _ (abs_lt.1 hlt) m ?_
    field_simp
    ring
  case hmeet =>
    rintro w j u ⟨q, hq, hqu⟩
    have hqu' : p (b j (u, 0)) = p ((win w).chart !₂[q.1, q.2, 0]) := by
      rw [hb.2.1, hproj]
      exact hqu.symm
    obtain ⟨rfl, m, hm⟩ := hw.column w j u !₂[q.1, q.2, 0] (habs _ hq.1) (habs _ hq.2) hqu'
    have hpos := hw.scale_pos w
    set τ := (u - (win w).mid - m * (2 * Real.pi)) / (win w).scale with hτ
    have hτ2 : |τ| < 2 := by
      rw [hτ, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
      exact hm
    have hu : u = (win w).mid + (win w).scale * τ + m * (2 * Real.pi) := by
      rw [hτ]
      field_simp
      ring
    have h1 : D (win w).comp u = (win w).base.symm !₂[τ, 0] := by
      rw [hu, (D.periodic (win w).comp).int_mul m, ← hb.2.1, hcore w τ hτ2, hproj]
    have h2 : (!₂[τ, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[q.1, q.2] :=
      hsinj w (h1.symm.trans hqu.symm)
    have h3 : τ = q.1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h2
    exact ⟨rfl, τ, by rw [h3]; exact hq.1, m, hu⟩
  case hγd =>
    intro w
    exact ⟨(hasDerivAt_kinkPlane _ _).differentiableAt,
      (hasDerivAt_kinkPlane _ _).differentiableAt⟩
  case hγ =>
    intro w τ _ τ' _ heq hlt
    have hne : (h w : ℝ) ≠ 0 := by
      rcases hh w with h1 | h1 <;> rw [h1] <;> norm_num
    exact eq_neg_of_kinkPlane_eq hne ht0 ht1 hbt heq hlt
  case hγ₀ =>
    intro w
    exact kinkPlane_neg_eq _ hbt
  case hε =>
    intro w
    refine ⟨hh w, ?_⟩
    rw [planeDet_deriv_kinkPlane _ hbt]
    have hd := deriv_bump_neg ht0 ht1
    have hd2 : 0 < deriv bump t₀ ^ 2 := by
      rw [sq]
      exact mul_pos_of_neg_of_neg hd hd
    rcases hh w with h1 | h1 <;> rw [h1] <;> push_cast <;> nlinarith

end Skein.FramedKink
