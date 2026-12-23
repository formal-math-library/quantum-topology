/-
Products above embeddings of half-open cylinders, lifted along branched coverings.
-/
import Canon.Lemmas.Topology.BranchedLift
import Canon.Lemmas.Topology.EndProduct.Basic
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Lifts of products

Let a space be cut open along a graph.  Over the graph the projection is a covering away from the
vertices.  So a product structure over the graph that fixes the vertices lifts.

## Main results

* `EndProduct.exists_isProductAbove_preimage`: the product structure lifts.
-/

open Set Topology
open scoped unitInterval

namespace EndProduct

variable {X Y P Q : Type*} [TopologicalSpace X] [TopologicalSpace P] {π : P → X} {A V : Set X}
  {j : Y × Ioc (0 : ℝ) 1 → X × Ioc (0 : ℝ) 1} {j' : Q × Ioc (0 : ℝ) 1 → P × Ioc (0 : ℝ) 1}
  {Φ₀ : X × I → X × Ioc (0 : ℝ) 1}

/-- **Product structures lift** along maps that are coverings away from fixed points. -/
theorem exists_isProductAbove_preimage [T2Space P] (hπ : IsProperMap π)
    (hfin : ∀ x, (π ⁻¹' {x}).Finite) (hV : IsClosed V)
    (hcov : IsCoveringMapOn (A.restrictPreimage π) ((↑) ⁻¹' V)ᶜ)
    (hlt : j' '' {q | (q.2 : ℝ) < 1} = Prod.map π id ⁻¹' (j '' {q | (q.2 : ℝ) < 1}))
    (heq : j' '' {q | (q.2 : ℝ) = 1} = Prod.map π id ⁻¹' (j '' {q | (q.2 : ℝ) = 1}))
    (h₀ : IsProductAbove j A Φ₀) (hfix : ∀ x ∈ A, x ∈ V → ∀ t, (Φ₀ (x, t)).1 = x)
    (haway : ∀ x ∈ A, x ∉ V → ∀ t, (Φ₀ (x, t)).1 ∉ V) :
    ∃ Φ' : P × I → P × Ioc (0 : ℝ) 1, IsProductAbove j' (π ⁻¹' A) Φ' ∧
      ∀ p t, π p ∈ A → Prod.map π id (Φ' (p, t)) = Φ₀ (π p, t) := by
  classical
  have hm (x : A) (t) : (Φ₀ (x, t)).1 ∈ A := (h₀.image_eq.le ⟨(x.1, t), ⟨x.2, trivial⟩, rfl⟩).1.1
  let ρ : π ⁻¹' A → A := A.restrictPreimage π
  have hρ : IsProperMap ρ := hπ.restrictPreimage A
  let A₀ : Set A := (↑) ⁻¹' V
  have hcov' : IsCoveringMap (A₀ᶜ.restrictPreimage ρ) := hcov.isCoveringMap_restrictPreimage
  let G : I × A → A := fun q => ⟨(Φ₀ (q.2, σ q.1)).1, hm _ _⟩
  have hG : Continuous G := (continuous_fst.comp (h₀.continuousOn.comp_continuous (by fun_prop)
    fun q => ⟨q.2.2, trivial⟩)).subtype_mk _
  have hG0 (x : A) : G (0, x) = x := Subtype.ext (by simp [G, h₀.apply_one _ x.2])
  obtain ⟨F, hF, hρF, hF0, hF₀⟩ := exists_continuous_lift_of_fixed hρ.continuous hρ.isClosedMap
    (fun a => ((hfin a).preimage Subtype.val_injective.injOn).subset fun p hp =>
      congrArg Subtype.val hp) (hV.preimage continuous_subtype_val) hcov'
    (H := fun q => G (q.1, ρ q.2)) (by have := hρ.continuous; fun_prop) (fun e => hG0 _)
    (fun t e he => Subtype.ext (hfix _ e.2 he _)) fun t e he => haway _ e.2 he _
  -- lifts of one path agree when they agree at one time
  have huniq {γ₁ γ₂ : I → π ⁻¹' A} (h₁ : Continuous γ₁) (h₂ : Continuous γ₂)
      (he : ∀ t, ρ (γ₁ t) = ρ (γ₂ t)) (ha : ∀ t, ρ (γ₁ t) ∉ A₀) {t₀ : I} (h0 : γ₁ t₀ = γ₂ t₀)
      (t : I) : γ₁ t = γ₂ t := by
    have ha' (t) : ρ (γ₂ t) ∉ A₀ := he t ▸ ha t
    have h := hcov'.eq_of_comp_eq (g₁ := fun t => ⟨γ₁ t, ha t⟩) (g₂ := fun t => ⟨γ₂ t, ha' t⟩)
      (by fun_prop) (by fun_prop) (funext fun t => Subtype.ext (he t)) t₀ (Subtype.ext h0)
    exact congrArg Subtype.val (congrFun h t)
  have hinj (s : I) (e e' : π ⁻¹' A) (he : ρ e = ρ e') (h : F (s, e) = F (s, e')) : e = e' := by
    by_cases ha : ρ e ∈ A₀
    · rw [← hF₀ s e ha, h, hF₀ s e' (he ▸ ha)]
    · rw [← hF0 e, ← hF0 e']
      exact huniq (γ₁ := fun s => F (s, e)) (γ₂ := fun s => F (s, e')) (by fun_prop) (by fun_prop)
        (fun s => by rw [hρF, hρF, he]) (fun s => by rw [hρF]; exact haway _ (ρ e).2 ha _) h 0
  have hsurj (s : I) (x : A) (e₁ : π ⁻¹' A) (h : ρ e₁ = G (s, x)) :
      ∃ e, ρ e = x ∧ F (s, e) = e₁ := by
    by_cases ha : x ∈ A₀
    · have hx : ρ e₁ = x := h.trans (Subtype.ext (hfix _ x.2 ha _))
      exact ⟨e₁, hx, hF₀ s e₁ (hx ▸ ha)⟩
    · have hGa (s) : G (s, x) ∉ A₀ := haway _ x.2 ha _
      have he₁ : ρ e₁ ∉ A₀ := h ▸ hGa s
      have hs : min s (σ 0) = s := by rw [unitInterval.symm_zero, min_eq_left unitInterval.le_one']
      let γ : C(I, ↥A₀ᶜ) := ⟨fun u => ⟨G (min s (σ u), x), hGa _⟩, by fun_prop⟩
      let Γ := hcov'.liftPath γ ⟨e₁, he₁⟩ (Subtype.ext (by rw [← hs] at h; exact h.symm))
      have hΓ (u) : ρ (Γ u) = G (min s (σ u), x) :=
        congrArg Subtype.val (congrFun (hcov'.liftPath_lifts γ _ _) u)
      have hΓ0 : Γ 0 = ⟨e₁, he₁⟩ := hcov'.liftPath_zero γ _ _
      have h1 : min s (σ 1) = 0 := by simp
      have hx : ρ (Γ 1) = x := by rw [hΓ, h1, hG0]
      refine ⟨Γ 1, hx, ?_⟩
      have h2 := huniq (γ₁ := fun u => F (min s (σ u), Γ 1)) (γ₂ := fun u => Γ u) (by fun_prop)
        (by fun_prop) (fun u => by rw [hρF, hΓ u, ← hx]) (fun u => by rw [hρF, hx]; exact hGa _)
        (t₀ := 1) (by rw [h1, hF0]) 0
      simpa only [hs, hΓ0] using h2
  let Φ' (q : P × I) : P × Ioc (0 : ℝ) 1 :=
    if h : π q.1 ∈ A then ((F (σ q.2, ⟨q.1, h⟩)).1, (Φ₀ (π q.1, q.2)).2)
    else (q.1, ⟨1, one_pos, le_rfl⟩)
  have hΦ' (e : π ⁻¹' A) (t) : Φ' (e, t) = ((F (σ t, e)).1, (Φ₀ (π e, t)).2) := dif_pos e.2
  have hπΦ (e : π ⁻¹' A) (t) : Prod.map π id (Φ' (e, t)) = Φ₀ (π e, t) := by
    rw [hΦ']
    refine Prod.ext ((congrArg Subtype.val (hρF (σ t, e))).trans ?_) rfl
    simp [G, ρ]
  have himg : Φ' '' ((π ⁻¹' A) ×ˢ univ) = (π ⁻¹' A) ×ˢ univ \ j' '' {q | (q.2 : ℝ) < 1} := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨p, t⟩, ⟨hp, -⟩, rfl⟩
      have h := h₀.image_eq.le ⟨(π p, t), ⟨hp, trivial⟩, rfl⟩
      rw [← hπΦ ⟨p, hp⟩ t] at h
      exact ⟨⟨h.1.1, trivial⟩, fun h' => h.2 (hlt.le h')⟩
    · rintro ⟨p, u⟩ ⟨⟨hp, -⟩, h⟩
      obtain ⟨⟨x, t⟩, ⟨hx, -⟩, e⟩ := h₀.image_eq.ge
        (show (π p, u) ∈ _ from ⟨⟨hp, trivial⟩, fun h' => h (hlt.ge h')⟩)
      obtain ⟨e', he', h'⟩ := hsurj (σ t) ⟨x, hx⟩ ⟨p, hp⟩ (Subtype.ext (by simp [G, e, ρ]))
      refine ⟨(e', t), ⟨e'.2, trivial⟩, ?_⟩
      have hx' : π e' = x := congrArg Subtype.val he'
      rw [hΦ', h', hx', e]
  refine ⟨Φ', ⟨?_, ?_, himg, fun p hp => ?_, ?_⟩, fun p t hp => hπΦ ⟨p, hp⟩ t⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    have h : ((π ⁻¹' A) ×ˢ univ).domRestrict Φ' =
        fun q => ((F (σ q.1.2, ⟨q.1.1, q.2.1⟩)).1, (Φ₀ (π q.1.1, q.1.2)).2) :=
      funext fun q => hΦ' ⟨q.1.1, q.2.1⟩ q.1.2
    have := hπ.continuous
    rw [h]
    exact .prodMk (by fun_prop) (continuous_snd.comp
      (h₀.continuousOn.comp_continuous (by fun_prop) fun q => ⟨q.2.1, trivial⟩))
  · rintro ⟨p, t⟩ ⟨hp, -⟩ ⟨p', t'⟩ ⟨hp', -⟩ e
    have h1 := congrArg (Prod.map π id) e
    rw [hπΦ ⟨p, hp⟩, hπΦ ⟨p', hp'⟩] at h1
    have h2 := Prod.ext_iff.1 (h₀.injOn (x₁ := (π p, t)) (x₂ := (π p', t')) ⟨hp, trivial⟩
      ⟨hp', trivial⟩ h1)
    obtain rfl : t = t' := h2.2
    rw [hΦ' ⟨p, hp⟩, hΦ' ⟨p', hp'⟩] at e
    exact Prod.ext (congrArg Subtype.val (hinj (σ t) ⟨p, hp⟩ ⟨p', hp'⟩ (Subtype.ext h2.1)
      (Subtype.ext (congrArg (fun q : P × Ioc (0 : ℝ) 1 => q.1) e)))) rfl
  · rw [hΦ' ⟨p, hp⟩, h₀.apply_one _ hp, unitInterval.symm_one, hF0]
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨p, t⟩, ⟨hp, rfl⟩, rfl⟩
      have h := h₀.image_zero.le ⟨(π p, 0), ⟨hp, rfl⟩, rfl⟩
      rw [← hπΦ ⟨p, hp⟩ 0] at h
      exact ⟨(himg.le ⟨(p, 0), ⟨hp, trivial⟩, rfl⟩).1, heq.ge h.2⟩
    · rintro ⟨p, u⟩ ⟨⟨hp, -⟩, h⟩
      obtain ⟨⟨x, t⟩, ⟨hx, rfl⟩, e⟩ := h₀.image_zero.ge
        (show (π p, u) ∈ _ from ⟨⟨hp, trivial⟩, heq.le h⟩)
      have hlt' := h₀.image_eq.le ⟨(x, 0), ⟨hx, trivial⟩, rfl⟩
      obtain ⟨⟨p', t⟩, ⟨hp', -⟩, e'⟩ := himg.ge
        (show (p, u) ∈ _ from ⟨⟨hp, trivial⟩, fun h' => hlt'.2 (e ▸ hlt.le h')⟩)
      have h1 := congrArg (Prod.map π id) e'
      rw [hπΦ ⟨p', hp'⟩] at h1
      have h2 := h₀.injOn (x₁ := (π p', t)) (x₂ := (x, 0)) ⟨hp', trivial⟩ ⟨hx, trivial⟩
        (h1.trans e.symm)
      exact ⟨(p', t), ⟨hp', congrArg (fun q : X × I => q.2) h2⟩, e'⟩

end EndProduct
