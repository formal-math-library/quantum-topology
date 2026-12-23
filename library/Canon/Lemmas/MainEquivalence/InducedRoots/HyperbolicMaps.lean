import Canon.Lemmas.MainEquivalence.InducedRoots.HyperbolicSums

/-!
# Dual vectors along isometries

## Main results

* `SatakeTheory.IsFrameModulo.map`: an isometry of hyperbolic sums that takes a Lagrangian submodule
  to a spanning part of another one takes frames to frames.
* `SatakeTheory.IsDualModulo.map`: it takes bases and dual vectors to such.
-/

open CliffordAlgebra QuadraticMap

namespace SatakeTheory

variable {R V V₁ R' V' V₁' : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup V₁]
  [Module R V₁] [CommRing R'] [AddCommGroup V'] [Module R' V'] [AddCommGroup V₁'] [Module R' V₁']
  {σ : R →+* R'} {Q : QuadraticForm R V} {Q' : QuadraticForm R' V'} {Q₁' : QuadraticForm R' V₁'}
  {g : V₁ →ₗ[R] V} {g' : V₁' →ₗ[R'] V'} {N N' : Submodule R V} {N₂ N₂' : Submodule R' V'}

/-- The parts of a vector of a sum. -/
theorem exists_add_of_mem_sum {M : Submodule R V₁} {E : Submodule R V} {l : V}
    (hl : l ∈ M.map g ⊔ polarSum Q N' E) : ∃ a ∈ M, ∃ e ∈ E, ∃ c ∈ N', (∀ y ∈ E, polar Q y c = 0) ∧
      g a + (e + c) = l := by
  obtain ⟨_, ⟨a, ha, rfl⟩, x, hx, rfl⟩ := Submodule.mem_sup.1 hl
  obtain ⟨e, he, c, hc, rfl⟩ := Submodule.mem_sup.1 hx
  exact ⟨a, ha, e, he, c, hc.1, hc.2, rfl⟩

/-- **Frames along isometries.** -/
theorem IsFrameModulo.map (h : IsHyperbolicSum Q' Q₁' g' N₂ N₂') {M : Submodule R V₁}
    {K E : Submodule R V} {K' E' L' : Submodule R' V'} {p : ℕ} {v w : Fin p → V}
    (hd : IsFrameModulo Q N' K E v w) (f : V →ₛₗ[σ] V') (hf : ∀ x, Q' (f x) = σ (Q x))
    (hfg : ∀ z, ∃ z', f (g z) = g' z') (hfE : ∀ x ∈ E, f x ∈ E') (hfN' : ∀ x ∈ N', f x ∈ N₂')
    (hL : IsLatticeImage Q' f (M.map g ⊔ polarSum Q N' E) L') (hL' : IsLagrangian Q' L')
    (hE' : E' ≤ N₂) (hE : E' ≤ L') (hEL : ∀ x ∈ N₂, x ∈ L' → x ∈ E') (hK' : K' ≤ N₂)
    (hfK : ∀ x ∈ K, f x ∈ K')
    (hKw : ∀ x ∈ N', (∀ y ∈ K, polar Q y x = 0) → ∀ y ∈ K', polar Q' y (f x) = 0)
    (hY : ∃ Y : Finset V', ∀ x ∈ E', (∀ y ∈ Y, polar Q' x y = 0) → x ∈ K') :
    IsFrameModulo Q' N₂' K' E' (f ∘ v) (f ∘ w) := by
  classical
  have hpf (x y : V) : polar Q' (f x) (f y) = σ (polar Q x y) := by
    simp [polar, ← map_add, hf]
  have hw := fun y (hy : y ∈ K') i =>
    hKw (w i) (hd.mem' i) (fun x hx => hd.polar_eq_zero x hx i) y hy
  have hKE : K' ≤ E' := by
    intro x hx
    refine hEL x (hK' hx) (hL'.mem_of_forall_polar fun l hl => ?_)
    obtain ⟨y, hy, z, -, rfl, hz⟩ := hL.exists_add {x} l hl
    rw [polar_add_left, hz x (Finset.mem_singleton_self x), add_zero]
    refine (Submodule.span_le (p := LinearMap.ker ((polarBilin Q').flip x))).2 ?_ hy
    rintro _ ⟨l, hl, rfl⟩
    obtain ⟨a, -, e, he, c, hc, hc', rfl⟩ := exists_add_of_mem_sum hl
    obtain ⟨a', ha⟩ := hfg a
    change polar Q' (f (g a + (e + c))) x = 0
    rw [map_add, map_add, polar_add_left, polar_add_left, ha,
      h.polar_eq_zero _ _ (Submodule.mem_sup_left (hK' hx)),
      polar_eq_zero_of_isotropic h.isotropic (hE' (hfE e he)) (hK' hx), polar_comm,
      hKw c hc (fun y hy => hc' y (hd.le hy)) x hx, add_zero, add_zero]
  refine ⟨hKE, fun i => hfE _ (hd.mem i), fun i => hfN' _ (hd.mem' i), hw, fun x hx => ?_⟩
  obtain ⟨Y, hY⟩ := hY
  choose z n hn n' hn' he using h.exists_eq
  have hn₁ {x : V'} (hx : x ∈ N₂) (y : V') : polar Q' x (n' y) = polar Q' x y := by
    conv_rhs => rw [← he y]
    rw [polar_add_right, polar_add_right, polar_comm _ x (g' _),
      h.polar_eq_zero _ _ (Submodule.mem_sup_left hx),
      polar_eq_zero_of_isotropic h.isotropic hx (hn y), zero_add, zero_add]
  have h₁ {y : V'} (hy : y ∈ Submodule.span R' (f '' (M.map g ⊔ polarSum Q N' E : Submodule R V))) :
      ∃ y' ∈ Submodule.span R' (f '' E), ∀ c ∈ N₂', polar Q' y c = polar Q' y' c := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, hl, rfl⟩ := hy
      obtain ⟨a, -, e, he, c, hc, -, rfl⟩ := exists_add_of_mem_sum hl
      obtain ⟨a', ha⟩ := hfg a
      refine ⟨f e, Submodule.subset_span ⟨e, he, rfl⟩, fun d hd => ?_⟩
      rw [map_add, map_add, polar_add_left, polar_add_left, ha,
        h.polar_eq_zero _ _ (Submodule.mem_sup_right hd),
        polar_eq_zero_of_isotropic h.isotropic' (hfN' c hc) hd, add_zero, zero_add]
    | zero => exact ⟨0, zero_mem _, fun _ _ => rfl⟩
    | add y z _ _ hy hz =>
      obtain ⟨y', hy, hy'⟩ := hy
      obtain ⟨z', hz, hz'⟩ := hz
      exact ⟨y' + z', add_mem hy hz, fun c hc => by
        rw [polar_add_left, polar_add_left, hy' c hc, hz' c hc]⟩
    | smul a y _ hy =>
      obtain ⟨y', hy, hy'⟩ := hy
      exact ⟨a • y', Submodule.smul_mem _ a hy, fun c hc => by
        rw [polar_smul_left, polar_smul_left, hy' c hc]⟩
  obtain ⟨y, hy, t, -, rfl, ht⟩ := hL.exists_add (Y.image n') x (hE hx)
  obtain ⟨y', hy', hyy⟩ := h₁ hy
  have h₂ : y + t - y' ∈ K' := by
    have h₃ : y + t - y' ∈ E' := sub_mem hx (Submodule.span_le.2 (by
      rintro _ ⟨e, he, rfl⟩
      exact hfE e he) hy')
    refine hY _ h₃ fun c hc => ?_
    rw [← hn₁ (hE' h₃), polar_sub_left, ← hyy _ (hn' c), polar_add_left, add_sub_cancel_left]
    exact ht _ (Finset.mem_image_of_mem n' hc)
  have h₃ {y' : V'} (hy' : y' ∈ Submodule.span R' (f '' E)) :
      y' - ∑ i, polar Q' y' (f (w i)) • f (v i) ∈ K' := by
    induction hy' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨e, he, rfl⟩ := hy
      have := hfK _ (hd.sub_sum_mem e he)
      simpa only [map_sub, map_sum, map_smulₛₗ, ← hpf] using this
    | zero => simp [polar]
    | add y z _ _ hy hz =>
      have := add_mem hy hz
      simpa only [polar_add_left, add_smul, Finset.sum_add_distrib, add_sub_add_comm] using this
    | smul a y _ hy =>
      have := K'.smul_mem a hy
      simpa only [polar_smul_left, smul_sub, Finset.smul_sum, smul_smul, smul_eq_mul] using this
  have h₄ (i) : polar Q' (y + t) (f (w i)) = polar Q' y' (f (w i)) :=
    sub_eq_zero.1 ((polar_sub_left _ _ _ _).symm.trans (hw _ h₂ i))
  have := add_mem h₂ (h₃ hy')
  simpa only [Function.comp_apply, h₄, sub_add_sub_cancel] using this

/-- **Dual vectors along isometries.** -/
theorem IsDualModulo.map (h : IsHyperbolicSum Q' Q₁' g' N₂ N₂') {M : Submodule R V₁}
    {K E : Submodule R V} {K' E' L' : Submodule R' V'} {p : ℕ} {v w : Fin p → V}
    (hd : IsDualModulo Q N' K E v w) (f : V →ₛₗ[σ] V') (hf : ∀ x, Q' (f x) = σ (Q x))
    (hfg : ∀ z, ∃ z', f (g z) = g' z') (hfE : ∀ x ∈ E, f x ∈ E') (hfN' : ∀ x ∈ N', f x ∈ N₂')
    (hL : IsLatticeImage Q' f (M.map g ⊔ polarSum Q N' E) L') (hL' : IsLagrangian Q' L')
    (hE' : E' ≤ N₂) (hE : E' ≤ L') (hEL : ∀ x ∈ N₂, x ∈ L' → x ∈ E') (hK' : K' ≤ N₂)
    (hfK : ∀ x ∈ K, f x ∈ K')
    (hKw : ∀ x ∈ N', (∀ y ∈ K, polar Q y x = 0) → ∀ y ∈ K', polar Q' y (f x) = 0)
    (hY : ∃ Y : Finset V', ∀ x ∈ E', (∀ y ∈ Y, polar Q' x y = 0) → x ∈ K') :
    IsDualModulo Q' N₂' K' E' (f ∘ v) (f ∘ w) := by
  have hpf (x y : V) : polar Q' (f x) (f y) = σ (polar Q x y) := by
    simp [polar, ← map_add, hf]
  obtain ⟨h₁, h₂⟩ := isDualModulo_iff.1 hd
  refine isDualModulo_iff.2 ⟨h₁.map h f hf hfg hfE hfN' hL hL' hE' hE hEL hK' hfK hKw hY,
    fun i j => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, hpf, h₂, apply_ite σ, map_one, map_zero]

end SatakeTheory
