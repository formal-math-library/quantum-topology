import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.TubeSystem

/-!
# Exchanges along tubes

A surgery exchange may be read backwards, followed by a diffeomorphism, shrunk, and followed by
an exchange along tubes that miss the new ones.

## Main results

* `Canon.IsSurgeryExchange.symm`
* `Canon.IsSurgeryExchange.comp_diffeomorphism`
* `Canon.IsSurgeryExchange.trans_of_disjoint`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Type*}
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
  {n m : ℕ} {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {o'' : ManifoldOrientation (𝓡 3) P} {τ : Fin n → ℝ × ℂ → M} {σ : Fin n → ℝ × ℂ → N}
  {ψ : M → N} {τ' : Fin m → ℝ × ℂ → N} {σ' : Fin m → ℝ × ℂ → P} {ψ' : N → P}

/-- A point of the disc off the origin in polar form. -/
theorem exists_eq_mul_unitPoint {z : ℂ} (hz : z ≠ 0) :
    ∃ r t : ℝ, 0 < r ∧ z = r * unitPoint t := by
  refine ⟨‖z‖, z.arg / (2 * Real.pi), norm_pos_iff.2 hz, ?_⟩
  rw [unitPoint, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp,
    Complex.norm_mul_exp_arg_mul_I]

namespace IsSurgeryExchange

/-- Off the old cores the gluing map misses the new ones. -/
theorem notMem_tubeCores (h : IsSurgeryExchange o o' τ σ ψ) {x : M} (hx : x ∉ tubeCores τ) :
    ψ x ∉ tubeCores σ :=
  h.image_compl.subset (mem_image_of_mem ψ hx)

/-- Off its core a new tube is the image of the old one. -/
theorem exists_eq (h : IsSurgeryExchange o o' τ σ ψ) (i : Fin n) {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    ∃ q : ℝ × ℂ, q.2 ≠ 0 ∧ σ i p = ψ (τ i q) := by
  obtain ⟨r, u, hr, e⟩ := exists_eq_mul_unitPoint hp
  refine ⟨(u, r * unitPoint p.1), mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')
    (Circle.coe_ne_zero _), ?_⟩
  rw [← h.exchange i p.1 u r hr, ← e]

/-- Off the old cores the gluing map preserves orientation. -/
theorem preservesOrientationAt (h : IsSurgeryExchange o o' τ σ ψ) {x : M}
    (hx : x ∉ tubeCores τ) : PreservesOrientationAt o o' ψ x :=
  h.preservesOrientation x hx

section Symm

variable [Nonempty M]

/-- The inverse of the gluing map between the complements of the cores. -/
theorem invFunOn_spec (h : IsSurgeryExchange o o' τ σ ψ) {y : N} (hy : y ∉ tubeCores σ) :
    invFunOn ψ (tubeCores τ)ᶜ y ∉ tubeCores τ ∧ ψ (invFunOn ψ (tubeCores τ)ᶜ y) = y :=
  ⟨invFunOn_mem (h.image_compl.ge hy), invFunOn_eq (h.image_compl.ge hy)⟩

/-- The inverse of the gluing map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_invFunOn [T2Space M] (h : IsSurgeryExchange o o' τ σ ψ) {y : N}
    (hy : y ∉ tubeCores σ) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (invFunOn ψ (tubeCores τ)ᶜ) y := by
  obtain ⟨hx, he⟩ := h.invFunOn_spec hy
  set x := invFunOn ψ (tubeCores τ)ᶜ y
  have hd := h.isLocalDiffeomorphAt x hx
  rw [← he]
  refine hd.of_comp_right (((Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph x).congr_of_eventuallyEq
    ?_)
  filter_upwards [h.source_tubes.isOpen_compl_tubeCores.mem_nhds hx] with z hz
  exact h.injOn.leftInvOn_invFunOn hz

/-- An exchange read backwards is an exchange. -/
theorem symm [T2Space M] (h : IsSurgeryExchange o o' τ σ ψ) :
    IsSurgeryExchange o' o σ τ (invFunOn ψ (tubeCores τ)ᶜ) where
  source_tubes := h.target_tubes
  target_tubes := h.source_tubes
  isLocalDiffeomorphAt _ hy := h.isLocalDiffeomorphAt_invFunOn hy
  injOn a ha b hb e := by rw [← (h.invFunOn_spec ha).2, e, (h.invFunOn_spec hb).2]
  image_compl := by
    rw [← h.image_compl, ← image_comp]
    exact (image_congr fun x hx => h.injOn.leftInvOn_invFunOn hx).trans (image_id _)
  preservesOrientation y hy := by
    obtain ⟨hx, he⟩ := h.invFunOn_spec hy
    set f := invFunOn ψ (tubeCores τ)ᶜ
    have key : PreservesOrientationAt o' o f (ψ (f y)) :=
      (h.preservesOrientationAt hx).of_comp_right
        ((preservesOrientationAt_id _).congr (by
          filter_upwards [h.source_tubes.isOpen_compl_tubeCores.mem_nhds hx] with z hz
          exact h.injOn.leftInvOn_invFunOn hz))
        ((h.isLocalDiffeomorphAt_invFunOn (he.symm ▸ hy)).mdifferentiableAt (by simp))
        ((h.isLocalDiffeomorphAt _ hx).mdifferentiableAt (by simp))
    rw [he] at key
    exact key
  exchange i t u r hr := by
    rw [h.exchange i u t r hr]
    refine (h.injOn.leftInvOn_invFunOn fun hm => ?_).symm
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
      (h.source_tubes.mem_tubeCores_iff.1 hm)

end Symm

/-- An exchange followed by an orientation-preserving diffeomorphism. -/
theorem comp_diffeomorphism {f : N → P} (h : IsSurgeryExchange o o' τ σ ψ)
    (hb : Bijective f) (hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f)
    (ho : ∀ y, PreservesOrientationAt o' o'' f y) :
    IsSurgeryExchange o o'' τ (fun i => f ∘ σ i) (f ∘ ψ) where
  source_tubes := h.source_tubes
  target_tubes := h.target_tubes.comp (U := univ) (fun _ _ => mem_univ _) (fun x _ => hl x)
    hb.injective.injOn
  isLocalDiffeomorphAt x hx := (h.isLocalDiffeomorphAt x hx).comp _ _ (hl _)
  injOn := hb.injective.comp_injOn h.injOn
  image_compl := by
    rw [image_comp, h.image_compl, image_compl_eq hb]
    congr 1
    simp only [tubeCores, image_iUnion, ← range_comp]
    rfl
  preservesOrientation x hx := (ho _).comp (h.preservesOrientationAt hx)
    ((hl _).mdifferentiableAt (by simp)) ((h.isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp))
  exchange i t u r hr := congrArg f (h.exchange i t u r hr)

/-- Squeezing the old and the new tubes alike. -/
theorem shrink (h : IsSurgeryExchange o o' τ σ ψ) {δ : ℝ} (hδ : 0 < δ) :
    IsSurgeryExchange o o' (fun i p => τ i (p.1, squeeze δ p.2))
      (fun i p => σ i (p.1, squeeze δ p.2)) ψ where
  source_tubes := h.source_tubes.shrink hδ
  target_tubes := h.target_tubes.shrink hδ
  isLocalDiffeomorphAt := by rw [tubeCores_squeeze]; exact h.isLocalDiffeomorphAt
  injOn := by rw [tubeCores_squeeze]; exact h.injOn
  image_compl := by rw [tubeCores_squeeze, tubeCores_squeeze]; exact h.image_compl
  preservesOrientation := by rw [tubeCores_squeeze]; exact h.preservesOrientation
  exchange i t u r hr := by
    have hsq : ∀ s : ℝ, squeeze δ ((r : ℂ) * unitPoint s) =
        ((δ * (√(1 + r ^ 2))⁻¹ * r : ℝ) : ℂ) * unitPoint s := fun s => by
      rw [squeeze_eq hδ, unitPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    simp only [hsq]
    exact h.exchange i t u _ (by positivity)

/-- Two exchanges, the second along tubes missing the new tubes of the first, make one. -/
theorem trans_of_disjoint [Nonempty M] [T2Space M] (h : IsSurgeryExchange o o' τ σ ψ)
    (h' : IsSurgeryExchange o' o'' τ' σ' ψ') (hd : ∀ i j p q, σ i p ≠ τ' j q) :
    IsSurgeryExchange o o'' (Fin.append τ fun j => invFunOn ψ (tubeCores τ)ᶜ ∘ τ' j)
      (Fin.append (fun i => ψ' ∘ σ i) σ') (ψ' ∘ ψ) := by
  set g := invFunOn ψ (tubeCores τ)ᶜ
  have hτ' : ∀ j q, τ' j q ∉ tubeCores σ := fun j q hm => by
    obtain ⟨i, t, e⟩ := mem_iUnion.1 hm
    exact hd i j _ _ e
  have hσ : ∀ i p, σ i p ∉ tubeCores τ' := fun i p hm => by
    obtain ⟨j, t, e⟩ := mem_iUnion.1 hm
    exact hd i j _ _ e.symm
  have hg : ∀ j q, g (τ' j q) ∉ tubeCores τ ∧ ψ (g (τ' j q)) = τ' j q := fun j q =>
    h.invFunOn_spec (hτ' j q)
  have hsys : IsTubeSystem fun j => g ∘ τ' j :=
    h'.source_tubes.comp (U := (tubeCores σ)ᶜ) hτ' (fun _ hy => h.isLocalDiffeomorphAt_invFunOn hy)
      h.symm.injOn
  have hsys' : IsTubeSystem fun i => ψ' ∘ σ i :=
    h.target_tubes.comp (U := (tubeCores τ')ᶜ) hσ h'.isLocalDiffeomorphAt h'.injOn
  have hV : ∀ x ∉ tubeCores (Fin.append τ fun j => g ∘ τ' j),
      x ∉ tubeCores τ ∧ ψ x ∉ tubeCores τ' := by
    intro x hx
    rw [tubeCores_append, mem_union, not_or] at hx
    refine ⟨hx.1, fun hm => hx.2 ?_⟩
    obtain ⟨j, t, e⟩ := mem_iUnion.1 hm
    refine mem_iUnion.2 ⟨j, t, ?_⟩
    change g (τ' j (t, 0)) = x
    rw [show τ' j (t, 0) = ψ x from e]
    exact h.injOn.leftInvOn_invFunOn hx.1
  refine ⟨h.source_tubes.append hsys fun i j => disjoint_left.2 ?_,
    hsys'.append h'.target_tubes fun i j => disjoint_left.2 ?_,
    fun x hx => (h.isLocalDiffeomorphAt x (hV x hx).1).comp _ _
      (h'.isLocalDiffeomorphAt _ (hV x hx).2),
    fun a ha b hb e => h.injOn (hV a ha).1 (hV b hb).1 (h'.injOn (hV a ha).2 (hV b hb).2 e),
    ?_, fun x hx => PreservesOrientationAt.comp (h'.preservesOrientationAt (hV x hx).2)
      (h.preservesOrientationAt (hV x hx).1)
      ((h'.isLocalDiffeomorphAt _ (hV x hx).2).mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorphAt x (hV x hx).1).mdifferentiableAt (by simp)), ?_⟩
  · rintro _ ⟨p, rfl⟩ ⟨q, e⟩
    have hx := (hg j q).1
    rw [show g (τ' j q) = τ i p from e] at hx
    have hp : p.2 ≠ 0 := mt h.source_tubes.mem_tubeCores_iff.2 hx
    obtain ⟨r, u, hr, ep⟩ := exists_eq_mul_unitPoint hp
    refine hd i j (u, r * unitPoint p.1) q ?_
    rw [h.exchange i u p.1 r hr, ← ep, ← e]
    exact (hg j q).2
  · rintro _ ⟨p, rfl⟩ ⟨q, e⟩
    have hx : σ' j q ∉ tubeCores σ' := e ▸ h'.notMem_tubeCores (hσ i p)
    obtain ⟨q', hq', e'⟩ := h'.exists_eq j (mt h'.target_tubes.mem_tubeCores_iff.2 hx)
    refine hd i j p q' (h'.injOn (hσ i p) (mt h'.source_tubes.mem_tubeCores_iff.1 hq') ?_)
    exact (e.symm.trans e' :)
  · ext w
    refine ⟨?_, fun hw => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h1, h2⟩ := hV x hx
      rw [mem_compl_iff, tubeCores_append, mem_union, not_or]
      refine ⟨fun hm => ?_, h'.notMem_tubeCores h2⟩
      obtain ⟨i, t, e⟩ := mem_iUnion.1 hm
      exact h.notMem_tubeCores h1
        (mem_iUnion.2 ⟨i, t, h'.injOn (hσ i (t, 0)) h2 e⟩)
    · rw [mem_compl_iff, tubeCores_append, mem_union, not_or] at hw
      obtain ⟨y, hy, rfl⟩ := h'.image_compl.ge hw.2
      obtain ⟨x, hx, rfl⟩ := h.image_compl.ge (show y ∉ tubeCores σ from fun hm => hw.1 (by
        obtain ⟨i, t, e⟩ := mem_iUnion.1 hm
        exact mem_iUnion.2 ⟨i, t, congrArg ψ' e⟩))
      refine ⟨x, ?_, rfl⟩
      rw [mem_compl_iff, tubeCores_append, mem_union, not_or]
      refine ⟨hx, fun hm => hy ?_⟩
      obtain ⟨j, t, e⟩ := mem_iUnion.1 hm
      refine mem_iUnion.2 ⟨j, t, ?_⟩
      change τ' j (t, 0) = ψ x
      rw [← (hg j (t, 0)).2, show g (τ' j (t, 0)) = x from e]
  · refine Fin.addCases (fun i t u r hr => ?_) fun j t u r hr => ?_
    · simp only [Fin.append_left, comp_apply]
      rw [h.exchange i t u r hr]
    · simp only [Fin.append_right, comp_apply]
      rw [(hg j _).2, h'.exchange j t u r hr]

end IsSurgeryExchange

end Canon
