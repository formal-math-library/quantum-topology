/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Goldman.Diagram.System
import Canon.Lemmas.Skein.Fibred.Charts
import Canon.Lemmas.Skein.Fibred.ChartChange
import Canon.Lemmas.Skein.Fibred.Crossings
import Canon.Lemmas.Skein.Fibred.Reparam
import Canon.Lemmas.Skein.Fibred.SmoothingCores
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# Diagrams and regular shadows

For an oriented surface `F` with any two-dimensional model, the shadows of a system of cores of
`F × ℝ` are regular exactly if they form a diagram, and their crossings are the double points of
the diagram.  The crossings of a diagram `γ` are the set `Skein.Fibred.crossingSet id γ`.

## Main results

* `SkeinStructure.Spanning.isDiagram_shadow`: regular shadows form a diagram.
* `SkeinStructure.Spanning.isRegularOver_of_isDiagram`: shadows which form a diagram are regular.
* `SkeinStructure.Spanning.exists_shadow_reparam`: cores with the same points have shadows which
  differ by changes of parameter.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.Spanning

open Goldman Skein Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F]
  {o : Manifold.Orientation J F} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → F × ℝ}

/-- The base chart of a fibre chart of a thickened surface has an injective differential at the
interior points of its domain. -/
theorem injective_mfderiv_baseChart
    (h : IsFibreChart (thickenedOrientation o) (Prod.fst : F × ℝ → F) e ψ) {y : F}
    (hy : J.IsInteriorPoint y) (hys : y ∈ e.source) :
    MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y ∧
      Injective (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y) := by
  have hy' : (J.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (y, (0 : ℝ)) := isInteriorPoint_prod_real_iff.2 hy
  have hr : (y, (0 : ℝ)) ∈ range ψ := h.mem_range _ hy' hys
  have hlift : ContMDiff J (J.prod 𝓘(ℝ, ℝ)) ∞ fun x : F => (x, (0 : ℝ)) :=
    contMDiff_id.prodMk contMDiff_const
  have hev : e =ᶠ[𝓝 y] fun x => Reidemeister.shadowL (fibreInv ψ (x, (0 : ℝ))) := by
    filter_upwards [hlift.continuous.continuousAt.preimage_mem_nhds
      (h.isOpen_range.mem_nhds hr)] with x hx
    exact h.chart_proj_fibreInv hx
  have he : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e y :=
    (Reidemeister.shadowL.contDiff.contMDiff.contMDiffAt.comp y
      ((h.contMDiffAt_fibreInv hr).comp y hlift.contMDiffAt)).congr_of_eventuallyEq hev
  refine ⟨he.mdifferentiableAt (by simp), ?_⟩
  have hsymm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm := by
    have e₁ : (e.symm : EuclideanSpace ℝ (Fin 2) → F) = fun v => (ψ (planeLift v)).1 := by
      funext v
      rw [h.proj]
      congr 1
      ext k
      fin_cases k <;> simp [planeLift]
    rw [e₁]
    exact contMDiff_fst.comp (h.contMDiff.comp planeLift.contDiff.contMDiff)
  have hid : (e.symm ∘ e) =ᶠ[𝓝 y] id := e.eventually_left_inverse hys
  have hcomp := mfderiv_comp y ((hsymm.mdifferentiable (by simp)) (e y))
    (he.mdifferentiableAt (by simp))
  rw [hid.mfderiv_eq, mfderiv_id] at hcomp
  intro v w hvw
  have hv : v = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J e.symm (e y)
      (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y v) := DFunLike.congr_fun hcomp v
  have hw : w = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J e.symm (e y)
      (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y w) := DFunLike.congr_fun hcomp w
  rw [hv, hw, hvw]

/-- The velocity of a curve read in a base chart is the image of its velocity under an injective
linear map which depends on the point only. -/
theorem exists_linearMap_deriv_chart
    (h : IsFibreChart (thickenedOrientation o) (Prod.fst : F × ℝ → F) e ψ) {y : F}
    (hy : J.IsInteriorPoint y) (hys : y ∈ e.source) :
    ∃ L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin 2), Injective L ∧ ∀ (γ : ℝ → F) (s : ℝ),
      MDifferentiableAt 𝓘(ℝ, ℝ) J γ s → γ s = y →
        deriv (fun t => e (γ t)) s = L (pathVelocity J γ s) := by
  obtain ⟨he, hinj⟩ := injective_mfderiv_baseChart h hy hys
  refine ⟨(show E →L[ℝ] EuclideanSpace ℝ (Fin 2) from
    mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y).toLinearMap, hinj, fun γ s hγ hγy => ?_⟩
  subst hγy
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (e ∘ γ) s (1 : ℝ) =
      mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (γ s) (mfderiv 𝓘(ℝ, ℝ) J γ s (1 : ℝ)) :=
    mfderiv_comp_apply s he hγ _
  rw [mfderiv_eq_fderiv] at h1
  exact fderiv_apply_one_eq_deriv.symm.trans h1

/-- A linear map with trivial kernel keeps a pair independent, and conversely. -/
theorem linearIndependent_pair_map_iff {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {L : V →ₗ[ℝ] W} (hL : Injective L) {v w : V} :
    LinearIndependent ℝ ![L v, L w] ↔ LinearIndependent ℝ ![v, w] := by
  have hf : ![L v, L w] = ⇑L ∘ ![v, w] := by
    funext m
    fin_cases m <;> rfl
  rw [hf]
  exact L.linearIndependent_iff (LinearMap.ker_eq_bot.2 hL)

variable {n : ℕ} {d : Fin n → ℝ → F × ℝ}

omit [FiniteDimensional ℝ E] [IsManifold J ∞ F] in
/-- The shadows of cores of a thickened surface are interior points. -/
theorem isInteriorPoint_shadow (hd : IsCoreSystem (J.prod 𝓘(ℝ, ℝ)) d) (i : Fin n) (s : ℝ) :
    J.IsInteriorPoint (d i s).1 :=
  isInteriorPoint_prod_real_iff.1 (hd.2.2.2.2 i s)

omit [FiniteDimensional ℝ E] [IsManifold J ∞ F] in
/-- The shadows of cores of a thickened surface are differentiable. -/
theorem contMDiff_shadow (hd : IsCoreSystem (J.prod 𝓘(ℝ, ℝ)) d) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) J ∞ fun s => (d i s).1 :=
  contMDiff_fst.comp (hd.1 i)

/-- **Regular shadows form a diagram.** -/
theorem isDiagram_shadow (hE : Module.finrank ℝ E = 2)
    (hd : IsCoreSystem (J.prod 𝓘(ℝ, ℝ)) d)
    (hreg : IsRegularOver (thickenedOrientation o) Prod.fst d univ) :
    IsDiagram J fun i s => (d i s).1 := by
  have hp := isFibred_fst hE o
  have hdiff : ∀ i s, MDifferentiableAt 𝓘(ℝ, ℝ) J (fun s => (d i s).1) s := fun i s =>
    (contMDiff_shadow hd i).mdifferentiableAt (by simp)
  refine
    { contMDiff := contMDiff_shadow hd
      periodic := fun i s => congrArg Prod.fst (hd.2.1 i s)
      velocity_ne_zero := fun i s h0 => ?_
      isInteriorPoint := isInteriorPoint_shadow hd
      transverse := fun i t j t' heq hne => ?_
      eq_or_eq := fun i t j t' l t'' h1 h2 hne => ?_ }
  · obtain ⟨e, ψ, h, hys⟩ := hp _ (hd.2.2.2.2 i s)
    obtain ⟨L, -, hL⟩ := exists_linearMap_deriv_chart h (isInteriorPoint_shadow hd i s) hys
    refine hreg.1 e ψ h i s trivial hys ((hL _ s (hdiff i s) rfl).trans ?_)
    rw [h0, map_zero]
  · obtain ⟨e, ψ, h, hys⟩ := hp _ (hd.2.2.2.2 i t)
    obtain ⟨L, hLi, hL⟩ := exists_linearMap_deriv_chart h (isInteriorPoint_shadow hd i t) hys
    have h1 := hreg.2.1 e ψ h i j t t' trivial hys heq hne
    rw [hL _ t (hdiff i t) rfl, hL _ t' (hdiff j t') heq.symm,
      linearIndependent_pair_map_iff hLi] at h1
    exact h1
  · rcases hreg.2.2 i j l t t' t'' trivial h1 (h1.symm.trans h2) with h | h | h
    · exact absurd h hne
    · exact Or.inr h
    · exact Or.inl h

/-- **Shadows which form a diagram are regular.** -/
theorem isRegularOver_of_isDiagram (hd : IsCoreSystem (J.prod 𝓘(ℝ, ℝ)) d)
    (hγ : IsDiagram J fun i s => (d i s).1) :
    IsRegularOver (thickenedOrientation o) Prod.fst d univ := by
  have hdiff : ∀ i s, MDifferentiableAt 𝓘(ℝ, ℝ) J (fun s => (d i s).1) s := fun i s =>
    (contMDiff_shadow hd i).mdifferentiableAt (by simp)
  refine ⟨fun e ψ h i s _ hys => ?_, fun e ψ h i j t t' _ hys heq hne => ?_,
    fun i j k s s' s'' _ h1 h2 => ?_⟩
  · obtain ⟨L, hLi, hL⟩ := exists_linearMap_deriv_chart h (isInteriorPoint_shadow hd i s) hys
    rw [hL _ s (hdiff i s) rfl]
    exact fun h0 => hγ.velocity_ne_zero i s (hLi (h0.trans (map_zero L).symm))
  · obtain ⟨L, hLi, hL⟩ := exists_linearMap_deriv_chart h (isInteriorPoint_shadow hd i t) hys
    rw [hL _ t (hdiff i t) rfl, hL _ t' (hdiff j t') heq.symm, linearIndependent_pair_map_iff hLi]
    exact hγ.transverse i t j t' heq hne
  · by_cases hij : SameParam i s j s'
    · exact Or.inl hij
    · rcases hγ.eq_or_eq i s j s' k s'' h1 (h1.trans h2) hij with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)

omit [FiniteDimensional ℝ E] in
/-- **Cores with the same points have the same diagram up to parameters.**  If one of two core
systems with the same core points has a diagram as its shadows, so has the other, and the two
diagrams have the same double points. -/
theorem exists_shadow_reparam [T2Space F] {m : ℕ} {d' : Fin m → ℝ → F × ℝ}
    (hd : IsCoreSystem (J.prod 𝓘(ℝ, ℝ)) d) (hd' : IsCoreSystem (J.prod 𝓘(ℝ, ℝ)) d')
    (hrange : (⋃ i, range (d i)) = ⋃ j, range (d' j)) (hγ : IsDiagram J fun i s => (d i s).1) :
    (IsDiagram J fun j s => (d' j s).1) ∧
      crossingSet id (fun j s => (d' j s).1) ⊆ crossingSet id fun i s => (d i s).1 := by
  obtain ⟨τ, θ, hθ, hθ', hdθ, -⟩ := hd.exists_reparam hd' hrange
  have hsame : ∀ j s j' s', SameParam (τ j) (θ j s) (τ j') (θ j' s') → SameParam j s j' s' :=
    fun j s j' s' h => hd'.2.2.2.1 j j' s s'
      (by rw [hdθ, hdθ]; exact hd.apply_eq_apply_iff.2 h)
  have hvel : ∀ j s, pathVelocity J (fun s => (d' j s).1) s =
      deriv (θ j) s • pathVelocity J (fun s => (d (τ j) s).1) (θ j s) := by
    intro j s
    have e₁ : (fun s => (d' j s).1) = (fun s => (d (τ j) s).1) ∘ θ j :=
      funext fun s => congrArg Prod.fst (hdθ j s)
    rw [e₁]
    unfold pathVelocity
    have hθd : HasDerivAt (θ j) (deriv (θ j) s) s := ((hθ j).differentiable (by simp) s).hasDerivAt
    have h1 := mfderiv_comp_apply s
      ((contMDiff_shadow hd (τ j)).mdifferentiableAt (by simp) (x := θ j s))
      hθd.differentiableAt.mdifferentiableAt (1 : ℝ)
    refine h1.trans ?_
    rw [mfderiv_eq_fderiv]
    have e₂ : fderiv ℝ (θ j) s (1 : ℝ) = deriv (θ j) s • (1 : ℝ) := by
      rw [smul_eq_mul, mul_one]; rfl
    exact (congrArg _ e₂).trans (map_smul _ _ _)
  refine ⟨?_, ?_⟩
  · exact
      { contMDiff := contMDiff_shadow hd'
        periodic := fun i s => congrArg Prod.fst (hd'.2.1 i s)
        velocity_ne_zero := fun j s => by
          rw [hvel]
          exact smul_ne_zero (hθ' j s) (hγ.velocity_ne_zero _ _)
        isInteriorPoint := isInteriorPoint_shadow hd'
        transverse := fun i t j t' heq hne => by
          rw [hvel, hvel]
          have h1 := hγ.transverse (τ i) (θ i t) (τ j) (θ j t')
            (by simpa [hdθ] using heq) fun h => hne (hsame i t j t' h)
          rw [LinearIndependent.pair_iff] at h1 ⊢
          intro x y hxy
          rw [smul_smul, smul_smul] at hxy
          obtain ⟨hx, hy⟩ := h1 _ _ hxy
          exact ⟨(mul_eq_zero.1 hx).resolve_right (hθ' i t),
            (mul_eq_zero.1 hy).resolve_right (hθ' j t')⟩
        eq_or_eq := fun i t j t' l t'' h1 h2 hne => by
          rcases hγ.eq_or_eq (τ i) (θ i t) (τ j) (θ j t') (τ l) (θ l t'')
            (by simpa [hdθ] using h1) (by simpa [hdθ] using h2)
            (fun h => hne (hsame i t j t' h)) with h | h
          · exact Or.inl (hsame _ _ _ _ h)
          · exact Or.inr (hsame _ _ _ _ h) }
  · rintro y ⟨i, j, s, s', hi, hj, hne⟩
    exact ⟨τ i, τ j, θ i s, θ j s', by simpa [hdθ] using hi, by simpa [hdθ] using hj,
      fun h => hne (hsame i s j s' h)⟩

end SkeinStructure.Spanning
