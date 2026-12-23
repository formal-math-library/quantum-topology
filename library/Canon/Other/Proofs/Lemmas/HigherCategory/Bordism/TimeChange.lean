import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.TQFT.Extended.SubmanifoldChart

/-!
# Slices and changes of time of fibrewise submanifolds

Where a linear form, the time, is nowhere constant to first order on a fibrewise submanifold, the
pullback along a change of time, smooth in the time and continuous in the parameter, is one again,
even where the change is constant; and the slices at fixed time are submanifolds.

## Main results

* `Canon.Bordism.IsFibrewiseSubmanifold.timeChange`: the pullback along a change of time.
* `Canon.Bordism.IsFibrewiseSubmanifold.isSubmanifold_slice`: the slices.
-/

open Set Filter
open scoped ContDiff Topology

namespace Canon.Bordism

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] {d : ℕ} {S : Set (E × P)}

/-- The pullback of a fibrewise submanifold along a change of time `f` in the direction `u` and of
parameters `g`, within an open set, is one with time still nowhere constant to first order. -/
theorem IsFibrewiseSubmanifold.timeChange (hS : IsFibrewiseSubmanifold d S) (τ : E →L[ℝ] ℝ)
    {u : E} (hu : τ u = 1)
    (hτ : ∀ p ∈ S, ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1), τ v ≠ 0)
    {f : ℝ × Q → ℝ} (hf : IsSmoothAlongFibres f univ) {g : Q → P} (hg : Continuous g)
    {V : Set (E × Q)} (hV : IsOpen V) :
    let S' := V ∩ (fun q ↦ (q.1 + (f (τ q.1, q.2) - τ q.1) • u, g q.2)) ⁻¹' S
    IsFibrewiseSubmanifold d S' ∧
      ∀ q ∈ S', ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S'} q.1), τ v ≠ 0 := by
  intro S'
  let Ψ : E × Q → E × P := fun q ↦ (q.1 + (f (τ q.1, q.2) - τ q.1) • u, g q.2)
  have hΨ : Continuous Ψ := by
    have hfc : Continuous f := continuousOn_univ.1 hf.continuousOn
    fun_prop
  suffices key : ∀ q ∈ S', ∃ (T : Submodule ℝ E) (π : E →L[ℝ] T) (O : Set (T × Q))
      (W : Set (E × Q)) (σ : T × Q → E), Module.finrank ℝ T = d ∧ (∀ x : T, π x = x) ∧
        (∃ y : T, τ y ≠ 0) ∧ IsOpen O ∧ IsOpen W ∧ q ∈ W ∧ IsSmoothAlongFibres σ O ∧
        (∀ x ∈ O, (σ x, x.2) ∈ S' ∧ π (σ x) = x.1 ∧ τ (σ x) = τ x.1) ∧
        ∀ x ∈ W, x ∈ S' → (π x.1, x.2) ∈ O ∧ σ (π x.1, x.2) = x.1 by
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩ <;>
      obtain ⟨T, π, O, W, σ, hT, hπ, ⟨y, hy⟩, hO, hW, hqW, hσ, hval, huniq⟩ := key q hq
    · have hsec : ∀ x ∈ O, π (σ x) = x.1 := fun x hx ↦ (hval x hx).2.1
      obtain ⟨hs, hs'⟩ := isSmoothAlongFibres_graphChart (hπ := hπ) (hO := hO) (hσ := hσ)
        (hsec := hsec)
      refine ⟨(graphChart T π hπ O hO σ hσ hsec).restrOpen W hW, T,
        ⟨(huniq q hqW hq).1, hqW⟩, hT, fun x _ ↦ rfl, hs.mono inter_subset_left,
        hs'.mono inter_subset_left, fun x hx ↦ ?_⟩
      exact Iff.trans ⟨fun hxS ↦ (huniq x hx.2 hxS).2, fun hx' ↦
        (Prod.ext hx'.symm rfl : x = (σ (π x.1, x.2), x.2)) ▸ (hval _ hx.1).1⟩
        (graphChart_mem_iff (hπ := hπ) (hO := hO) (hσ := hσ) (hsec := hsec) hx.1).symm
    · refine ⟨fibreDeriv σ (π q.1, q.2) y, ?_, ?_⟩
      · rw [span_tangentConeAt_of_graph π hπ hO hW hσ
          (fun x hx ↦ ⟨(hval x hx).1, (hval x hx).2.1⟩) huniq hqW hq]
        exact ⟨y, rfl⟩
      · rw [hσ.fibreDeriv_section hO τ (ι := τ.comp T.subtypeL) (fun x hx ↦ (hval x hx).2.2)
          (huniq q hqW hq).1]
        exact hy
  intro q hq
  obtain ⟨T, π, O, W, σ, hT, hπ, hπτ, hO, hW, hqW, hσ, hval, huniq⟩ :=
    hS.exists_graph_preserving (p := Ψ q) hq.2 τ (hτ _ hq.2)
  set w := π u
  have hw : τ (w : E) = 1 := (hπτ u).trans hu
  have hστ : ∀ x ∈ O, τ (σ x) = τ x.1 := fun x hx ↦ by rw [← hπτ (σ x), (hval x hx).2]
  let h : T × Q → T := fun x ↦ x.1 + (f (τ x.1, x.2) - τ x.1) • w
  have hfT : IsSmoothAlongFibres (fun x : T × Q ↦ f (τ x.1, x.2)) univ :=
    (hf.comp_right isOpen_univ (τ.comp T.subtypeL)).mono fun _ _ ↦ mem_univ _
  have hh : IsSmoothAlongFibres h univ := by
    have h₁ := (hfT.comp_left ((ContinuousLinearMap.id ℝ ℝ).smulRight w)).add
      (IsSmoothAlongFibres.of_contDiff (P := Q) (U := univ)
        (g := fun x : T ↦ x - τ (x : E) • w)
        (contDiff_id.sub ((τ.comp T.subtypeL).contDiff.smul contDiff_const)))
    convert h₁ using 1
    funext x
    simp only [h, Pi.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply]
    module
  let O₁ : Set (T × Q) := {x | (h x, g x.2) ∈ O}
  have hhc : Continuous h := continuousOn_univ.1 hh.continuousOn
  have hO₁ : IsOpen O₁ := hO.preimage (hhc.prodMk (hg.comp continuous_snd))
  let σ' : T × Q → E := fun x ↦ σ (h x, g x.2) + (τ x.1 - f (τ x.1, x.2)) • u
  have hσ' : IsSmoothAlongFibres σ' O₁ := by
    have h₁ : IsSmoothAlongFibres (fun x : T × Q ↦ σ (h x, g x.2)) O₁ :=
      (hσ.pullback hg).comp (hh.mono (subset_univ _)) hO₁
        (hO.preimage (continuous_fst.prodMk (hg.comp continuous_snd))) fun x hx ↦ hx
    have h₂ := ((hfT.mono (subset_univ O₁)).comp_left
      ((-ContinuousLinearMap.id ℝ ℝ).smulRight u)).add
      (IsSmoothAlongFibres.of_contDiff (P := Q) (g := fun x : T ↦ τ (x : E) • u)
        ((τ.comp T.subtypeL).contDiff.smul contDiff_const))
    convert h₁.add h₂ using 1
    funext x
    simp only [σ', Pi.add_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
      ContinuousLinearMap.id_apply]
    module
  have hπσ : ∀ x ∈ O₁, π (σ' x) = x.1 := fun x hx ↦ by
    simp only [σ', map_add, map_smul, (hval _ hx).2, h]
    module
  have hτσ : ∀ x ∈ O₁, τ (σ' x) = τ x.1 := fun x hx ↦ by
    rw [← hπτ (σ' x), hπσ x hx]
  have hΨσ : ∀ x ∈ O₁, Ψ (σ' x, x.2) = (σ (h x, g x.2), g x.2) := fun x hx ↦ by
    refine Prod.ext ?_ rfl
    show σ' x + (f (τ (σ' x), x.2) - τ (σ' x)) • u = _
    rw [hτσ x hx]
    simp only [σ']
    module
  refine ⟨T, π, O₁ ∩ (fun x ↦ (σ' x, x.2)) ⁻¹' V, Ψ ⁻¹' W ∩ V, σ', hT, hπ,
    ⟨w, by simp [hw]⟩,
    (hσ'.continuousOn.prodMk continuous_snd.continuousOn).isOpen_inter_preimage hO₁ hV,
    (hW.preimage hΨ).inter hV, ⟨hqW, hq.1⟩, hσ'.mono inter_subset_left,
    fun x hx ↦ ⟨⟨hx.2, ?_⟩, hπσ x hx.1, hτσ x hx.1⟩, fun x hxW hxS ↦ ?_⟩
  · show Ψ (σ' x, x.2) ∈ S
    rw [hΨσ x hx.1]
    exact (hval _ hx.1).1
  · obtain ⟨hxO, hxσ⟩ := huniq (Ψ x) hxW.1 hxS.2
    have hhx : h (π x.1, x.2) = π (Ψ x).1 := by
      simp only [h, Ψ, map_add, map_smul, hπτ]
      rfl
    have hx₁ : (π x.1, x.2) ∈ O₁ := by
      show (h (π x.1, x.2), g x.2) ∈ O
      rw [hhx]
      exact hxO
    have hxe : σ' (π x.1, x.2) = x.1 := by
      simp only [σ', hhx, hπτ]
      rw [show σ (π (Ψ x).1, g x.2) = (Ψ x).1 from hxσ]
      simp only [Ψ]
      module
    refine ⟨⟨hx₁, ?_⟩, hxe⟩
    show (σ' (π x.1, x.2), x.2) ∈ V
    rw [hxe]
    exact hxW.2

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Set ((F × (Fin 1 → ℝ)) × P)}

/-- A slice at a fixed time of a fibrewise submanifold along which time moves is a submanifold of
one dimension less. -/
theorem IsFibrewiseSubmanifold.isSubmanifold_slice (hS : IsFibrewiseSubmanifold (d + 1) S)
    (m : Fin 1 → ℝ) (t : P) (hm : ∀ x, ((x, m), t) ∈ S →
      ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, t) ∈ S} (x, m)), v.2 0 ≠ 0) :
    IsSubmanifold d {x : F | ((x, m), t) ∈ S} := by
  intro x₀ hx₀
  let τ : F × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ F (Fin 1 → ℝ))
  obtain ⟨T, π, O, W, σ, hT, hπ, hπτ, hO, hW, hxW, hσ, hval, huniq⟩ :=
    hS.exists_graph_preserving (p := ((x₀, m), t)) hx₀ τ (hm x₀ hx₀)
  let w : T := π (0, fun _ ↦ 1)
  have hw : τ (w : F × (Fin 1 → ℝ)) = 1 := (hπτ _).trans rfl
  let τT : T →L[ℝ] ℝ := τ.comp T.subtypeL
  have hτw : τT w = 1 := hw
  have hker : Module.finrank ℝ (Fin d → ℝ) = Module.finrank ℝ (LinearMap.ker τT.toLinearMap) := by
    have h := τT.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 fun r ↦ ⟨r • w, by simp [hτw]⟩, finrank_top,
      Module.finrank_self, hT] at h
    rw [Module.finrank_fin_fun]
    omega
  let φ := (LinearEquiv.ofFinrankEq _ _ hker).toContinuousLinearEquiv
  let r : T →L[ℝ] LinearMap.ker τT.toLinearMap :=
    (ContinuousLinearMap.id ℝ T - τT.smulRight w).codRestrict _ fun y ↦ by simp [hτw]
  let ρ : T →L[ℝ] (Fin d → ℝ) := (φ.symm : _ →L[ℝ] _).comp r
  let y : (Fin d → ℝ) → T := fun z ↦ (φ z : T) + m 0 • w
  have hy : ∀ z, τT (y z) = m 0 ∧ ρ (y z) = z := fun z ↦ by
    have h0 : τT (φ z : T) = 0 := (φ z).2
    have h1 : r (y z) = φ z := Subtype.ext <| by
      show y z - τT (y z) • w = φ z
      simp [y, h0, hτw]
    exact ⟨by simp [y, h0, hτw], by simp [ρ, h1]⟩
  have hyρ : ∀ v : T, τT v = m 0 → y (ρ v) = v := fun v hv ↦ by
    show ((φ (φ.symm (r v)) : _) : T) + m 0 • w = v
    rw [φ.apply_symm_apply]
    show v - τT v • w + m 0 • w = v
    rw [hv, sub_add_cancel]
  have hys : ContDiff ℝ ∞ y :=
    ((LinearMap.ker τT.toLinearMap).subtypeL.contDiff.comp φ.contDiff).add contDiff_const
  let co : F → Fin d → ℝ := fun x ↦ ρ (π (x, m))
  have hco : ContDiff ℝ ∞ co :=
    ρ.contDiff.comp (π.contDiff.comp (contDiff_id.prodMk contDiff_const))
  let D : Set (Fin d → ℝ) := {z | (y z, t) ∈ O} ∩ (fun z ↦ (σ (y z, t), t)) ⁻¹' W
  have hD₀ : IsOpen {z | (y z, t) ∈ O} := hO.preimage (hys.continuous.prodMk continuous_const)
  have hc : ContinuousOn (fun z ↦ (σ (y z, t), t)) {z | (y z, t) ∈ O} :=
    (hσ.continuousOn.comp (hys.continuous.prodMk continuous_const).continuousOn
      fun _ hz ↦ hz).prodMk continuousOn_const
  have hD : IsOpen D := hc.isOpen_inter_preimage hD₀ hW
  have hside : ∀ z ∈ D, σ (y z, t) = ((σ (y z, t)).1, m) := fun z hz ↦ by
    refine Prod.ext rfl (funext fun i ↦ ?_)
    rw [Subsingleton.elim i 0]
    show τ (σ (y z, t)) = m 0
    rw [← hπτ, (hval _ hz.1).2]
    exact (hy z).1
  have hcy : ∀ x, ((x, m), t) ∈ W → ((x, m), t) ∈ S →
      (y (co x), t) ∈ O ∧ σ (y (co x), t) = (x, m) := fun x hxW hxS ↦ by
    rw [show y (co x) = π (x, m) from hyρ _ (hπτ _)]
    exact huniq _ hxW hxS
  refine ⟨{
    domain := D
    source := {x | ((x, m), t) ∈ W} ∩ co ⁻¹' D
    param := fun z ↦ (σ (y z, t)).1
    coord := co
    isOpen_domain := hD
    isOpen_source := (hW.preimage (by fun_prop)).inter (hD.preimage hco.continuous)
    contDiffOn_param := fun z hz ↦ (ContDiffAt.fst (f := fun z ↦ σ (y z, t))
      ((hσ.1 (y z, t) hz.1).comp z (f := y) hys.contDiffAt)).contDiffWithinAt
    contDiffOn_coord := hco.contDiffOn
    param_mem := fun z hz ↦ ?_
    coord_mem := fun x hx ↦ hx.2
    coord_param := fun z hz ↦ ?_
    param_coord := fun x hx ↦ congrArg Prod.fst (hcy x hx.2.1 hx.1).2 }, hxW, ?_⟩
  · have hz' : co (σ (y z, t)).1 = z := by
      show ρ (π ((σ (y z, t)).1, m)) = z
      rw [← hside z hz, (hval _ hz.1).2]
      exact (hy z).2
    exact ⟨by simpa [← hside z hz] using (hval _ hz.1).1,
      by simpa [← hside z hz] using hz.2, by simpa [hz'] using hz⟩
  · show ρ (π ((σ (y z, t)).1, m)) = z
    rw [← hside z hz, (hval _ hz.1).2]
    exact (hy z).2
  · obtain ⟨h₁, h₂⟩ := hcy x₀ hxW hx₀
    exact ⟨h₁, by simpa [h₂] using hxW⟩

end Canon.Bordism
