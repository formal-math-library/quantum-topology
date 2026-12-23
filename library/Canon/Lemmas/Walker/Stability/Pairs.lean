/-
Clean meetings of two families of maps of representation spaces are stable.
-/
import Canon.Lemmas.SU2Rep.RepSpaceTopology
import Canon.Lemmas.Walker.Perturbation.Curve
import Canon.Lemmas.Walker.Stability.Clean

/-!
# Clean meetings of representations

Let `G₁` and `G₂` be free groups of finite rank and `Γ` a finitely generated group, and let `f t`
and `h t` be smooth families of maps from `Hom(G₁, SU(2))` and `Hom(G₂, SU(2))` to `Hom(Γ, SU(2))`
that commute with conjugation.  A *meeting* at the time `t` is a pair `σ`, `τ` with
`f t σ = h t τ`.

## Main definition

* `ComparisonTheorems.Walker.IsCleanPair φ ψ σ τ`: the maps `φ` and `ψ` meet cleanly at `σ`, `τ`, that is,
  to first order they meet only in the directions of conjugation.

## Main result

* `ComparisonTheorems.Walker.eventually_not_isIrreducible_pair`: near a clean reducible meeting there are
  only reducible ones.
-/

open Matrix Topology Filter Set SU2Rep
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

attribute [local instance] homTopology

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {Γ G G₁ G₂ : Type*} [Group Γ]
  [Group G] [Group G₁] [Group G₂]

/-- The maps `φ` and `ψ` of representations meet cleanly at `σ₀` and `τ₀`: curves through `σ₀` and
`τ₀` whose images have the same velocity move, to first order, by one conjugation. -/
def IsCleanPair
    (φ : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (ψ : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ) (τ₀ : G₂ →* specialUnitaryGroup (Fin 2) ℂ) : Prop :=
  ∀ (σ : ℝ → G₁ →* specialUnitaryGroup (Fin 2) ℂ) (τ : ℝ → G₂ →* specialUnitaryGroup (Fin 2) ℂ)
    (Y₁ : G₁ → Matrix (Fin 2) (Fin 2) ℂ) (Y₂ : G₂ → Matrix (Fin 2) (Fin 2) ℂ)
    (X : Γ → Matrix (Fin 2) (Fin 2) ℂ), σ 0 = σ₀ → τ 0 = τ₀ → HasVelocity σ Y₁ → HasVelocity τ Y₂ →
      HasVelocity (fun s => φ (σ s)) X → HasVelocity (fun s => ψ (τ s)) X →
        ∃ C ∈ su2, Y₁ = coboundaryMap σ₀ C ∧ Y₂ = coboundaryMap τ₀ C

/-! ### Smoothness and velocities on generators -/

/-- A smooth family of maps of representations is smooth on generators: the entries of the images of
finitely many elements `y k` are a smooth function of the time and of the entries of generators. -/
theorem exists_contDiff_entries {ι κ : Type*} [Fintype ι] [Fintype κ] {x : ι → G}
    (hx : Function.Surjective (FreeGroup.lift x)) (y : κ → Γ)
    {f : T → (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (F : T × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ t σ, F (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q) :
    ∃ F : T × (ι → Fin 2 → Fin 2 → ℂ) → κ → Fin 2 → Fin 2 → ℂ, ContDiff ℝ ∞ F ∧
      ∀ t σ, F (t, entries fun i => σ (x i)) = entries fun k => f t σ (y k) := by
  have hlift : ∀ (σ : G →* specialUnitaryGroup (Fin 2) ℂ) (w : FreeGroup ι),
      FreeGroup.lift (fun i => σ (x i)) w = σ (FreeGroup.lift x w) := fun σ w =>
    DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift fun i => σ (x i))
      (σ.comp (FreeGroup.lift x)) fun i => by simp) w
  choose n δ F hF hFf using fun k => hf (y k)
  choose w hw using fun k j => hx (δ k j)
  choose W hW hWu using fun k j => exists_contDiff_lift (w k j)
  refine ⟨fun z k => F k (z.1, fun j => W k j z.2), ?_, fun t σ => ?_⟩
  · exact contDiff_pi.2 fun k => (hF k).comp (contDiff_fst.prodMk (contDiff_pi.2 fun j =>
      (hW k j).comp contDiff_snd))
  · funext k
    refine Eq.trans ?_ (hFf k t σ)
    refine congrArg (fun e => F k (t, e)) (funext fun j => ?_)
    exact (hWu k j fun i => σ (x i)).trans (by rw [hlift, hw])

/-- Curves of representations whose entries on generators have derivatives have derivatives at every
group element, which depend only on those on the generators. -/
theorem exists_hasDerivAt_of_generators {κ : Type*} [Fintype κ] {y : κ → Γ}
    (hy : Function.Surjective (FreeGroup.lift y)) {e d : κ → Fin 2 → Fin 2 → ℂ} (γ : Γ) :
    ∃ D : Matrix (Fin 2) (Fin 2) ℂ, ∀ ρ : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ,
      entries (fun k => ρ 0 (y k)) = e → HasDerivAt (fun s => entries fun k => ρ s (y k)) d 0 →
        ∀ p q, HasDerivAt (fun s => (ρ s γ).1 p q) (D p q) 0 := by
  obtain ⟨w, rfl⟩ := hy γ
  obtain ⟨W, hW, hWu⟩ := exists_contDiff_lift w
  refine ⟨fderiv ℝ W e d, fun ρ he hd p q => ?_⟩
  subst he
  have h1 := ((hW.differentiable (by simp))
    (entries fun k => ρ 0 (y k))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have h2 : (W ∘ fun s => entries fun k => ρ s (y k)) =
      fun s p q => (ρ s (FreeGroup.lift y w)).1 p q := funext fun s =>
    (hWu fun k => ρ s (y k)).trans (by
      have h : FreeGroup.lift (fun k => ρ s (y k)) w = ρ s (FreeGroup.lift y w) :=
        DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift fun i => ρ s (y i))
          ((ρ s).comp (FreeGroup.lift y)) fun i => by simp) w
      rw [h])
  rw [h2] at h1
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 p) q

/-- A velocity has values in `su(2)`. -/
theorem HasVelocity.mem_su2 {ρ : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {X : Γ → Matrix (Fin 2) (Fin 2) ℂ} (h : HasVelocity ρ X) (γ : Γ) : X γ ∈ su2 := by
  have h1 := of_fderiv_mul_inv_mem_su2 (U := fun s => ρ s γ)
    (fun p q => (h.hasDerivAt γ p q).differentiableAt) 1
  have h2 : (of fun p q => fderiv ℝ (fun s => (ρ s γ).1 p q) 0 1) = X γ * (ρ 0 γ).1 := by
    ext p q
    exact (h.hasDerivAt γ p q).deriv
  have h3 : (ρ 0 γ).1 * (ρ 0 γ)⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel (ρ 0 γ))
  rwa [h2, mul_assoc, h3, mul_one] at h1

/-- Crossed homomorphisms that agree on generators are equal. -/
theorem HasVelocity.eq_coboundaryMap {ι : Type*} {x : ι → Γ}
    (hx : Function.Surjective (FreeGroup.lift x)) {ρ : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {X : Γ → Matrix (Fin 2) (Fin 2) ℂ} (h : HasVelocity ρ X) {C : Matrix (Fin 2) (Fin 2) ℂ}
    (hC : ∀ i, X (x i) = coboundaryMap (ρ 0) C (x i)) : X = coboundaryMap (ρ 0) C := by
  have h1 : ∀ a b, coboundaryMap (ρ 0) C (a * b) =
      coboundaryMap (ρ 0) C a + (ρ 0 a).1 * coboundaryMap (ρ 0) C b * (ρ 0 a)⁻¹.1 := fun a b => by
    simp only [coboundaryMap, LinearMap.coe_mk, AddHom.coe_mk, conj_map_mul, mul_sub, sub_mul]
    abel
  funext γ
  obtain ⟨w, rfl⟩ := hx γ
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one, crossed_one _ h.map_mul, crossed_one _ h1]
  | of i => simpa using hC i
  | inv_of i ih => rw [map_inv, crossed_inv _ h.map_mul, crossed_inv _ h1, ih]
  | mul u v hu hv => rw [_root_.map_mul, h.map_mul, h1, hu, hv]

/-- The velocity of a conjugated curve. -/
theorem HasVelocity.conj {ρ : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {X : Γ → Matrix (Fin 2) (Fin 2) ℂ} (h : HasVelocity ρ X) (g : specialUnitaryGroup (Fin 2) ℂ) :
    HasVelocity (fun s => SU2Rep.conj g (ρ s)) fun γ => g.1 * X γ * g⁻¹.1 := by
  intro γ i j
  have h1 := hasDerivAt_entries_mul (hasDerivAt_entries_mul (A := fun _ => g.1) (A' := 0)
    (fun i j => hasDerivAt_const _ _) (h γ)) (B := fun _ => g⁻¹.1) (B' := 0)
    (fun i j => hasDerivAt_const _ _) i j
  simp only [zero_mul, zero_add, mul_zero, add_zero] at h1
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  have h2 : SU2Rep.conj g (ρ s) γ * (SU2Rep.conj g (ρ 0) γ)⁻¹ = g * (ρ s γ * (ρ 0 γ)⁻¹) * g⁻¹ := by
    simp only [SU2Rep.conj, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  exact congrArg (fun u => u.1 i j) h2

/-- Clean meetings stay clean under conjugation. -/
theorem IsCleanPair.conj
    {φ : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {ψ : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ} {τ₀ : G₂ →* specialUnitaryGroup (Fin 2) ℂ}
    (hc : IsCleanPair φ ψ σ₀ τ₀) (hφ : ∀ g σ, φ (SU2Rep.conj g σ) = SU2Rep.conj g (φ σ))
    (hψ : ∀ g τ, ψ (SU2Rep.conj g τ) = SU2Rep.conj g (ψ τ)) (g : specialUnitaryGroup (Fin 2) ℂ) :
    IsCleanPair φ ψ (SU2Rep.conj g σ₀) (SU2Rep.conj g τ₀) := by
  intro σ τ Y₁ Y₂ X hσ hτ hY₁ hY₂ hX₁ hX₂
  have hX₁' := hX₁.conj g⁻¹
  have hX₂' := hX₂.conj g⁻¹
  simp only [← hφ, ← hψ] at hX₁' hX₂'
  obtain ⟨C, hC, h1, h2⟩ := hc _ _ _ _ _ (by rw [hσ]; ext; simp [SU2Rep.conj, mul_assoc])
    (by rw [hτ]; ext; simp [SU2Rep.conj, mul_assoc]) (hY₁.conj g⁻¹) (hY₂.conj g⁻¹) hX₁' hX₂'
  have hg : g.1 * g⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have hinv : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, g⁻¹.1 * A * g⁻¹⁻¹.1 = B → A = g.1 * B * g⁻¹.1 := by
    rintro A _ rfl
    have h3 : g.1 * (g⁻¹.1 * A * g⁻¹⁻¹.1) * g⁻¹.1 = g.1 * g⁻¹.1 * A * (g.1 * g⁻¹.1) := by
      simp only [inv_inv, mul_assoc]
    rw [h3, hg, one_mul, mul_one]
  have hcob : ∀ s : specialUnitaryGroup (Fin 2) ℂ, g.1 * (s.1 * C * s⁻¹.1 - C) * g⁻¹.1 =
      (g * s * g⁻¹).1 * (g.1 * C * g⁻¹.1) * (g * s * g⁻¹)⁻¹.1 - g.1 * C * g⁻¹.1 := fun s => by
    have h3 : (g * s * g⁻¹)⁻¹ = g * s⁻¹ * g⁻¹ := by group
    have h4 : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, g⁻¹.1 * (g.1 * X) = X := fun X => by
      rw [← mul_assoc, coe_inv_mul_self, one_mul]
    rw [h3]
    simp only [Submonoid.coe_mul, mul_sub, sub_mul, mul_assoc, h4]
  exact ⟨g.1 * C * g⁻¹.1, conj_mem_su2 g hC,
    funext fun γ => (hinv _ _ (congrFun h1 γ)).trans (hcob (σ₀ γ)),
    funext fun γ => (hinv _ _ (congrFun h2 γ)).trans (hcob (τ₀ γ))⟩

/-- A free basis generates. -/
theorem surjective_lift_basis {ι : Type*} (b : FreeGroupBasis ι G) :
    Function.Surjective (FreeGroup.lift b) := fun γ =>
  ⟨b.repr γ, DFunLike.congr_fun (b.ext_hom ((FreeGroup.lift b).comp b.repr.toMonoidHom)
    (MonoidHom.id G) fun i => by simp) γ⟩

/-! ### Meetings as solutions of an equation -/

variable {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]

/-- The values of two representations on generators, as one tuple. -/
def pairTuple (x₁ : ι₁ → G₁) (x₂ : ι₂ → G₂) (σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ)
    (τ : G₂ →* specialUnitaryGroup (Fin 2) ℂ) : ι₁ ⊕ ι₂ → specialUnitaryGroup (Fin 2) ℂ :=
  Sum.elim (fun i => σ (x₁ i)) fun j => τ (x₂ j)

/-- The equation of the meetings of two families that are given on generators by `F₁` and `F₂`. -/
def meetingEquation (F₁ : T × (ι₁ → Fin 2 → Fin 2 → ℂ) → κ → Fin 2 → Fin 2 → ℂ)
    (F₂ : T × (ι₂ → Fin 2 → Fin 2 → ℂ) → κ → Fin 2 → Fin 2 → ℂ)
    (q : T × (ι₁ ⊕ ι₂ → Fin 2 → Fin 2 → ℂ)) : κ → Fin 2 → Fin 2 → ℂ :=
  F₁ (q.1, fun i => q.2 (Sum.inl i)) - F₂ (q.1, fun j => q.2 (Sum.inr j))

variable {F₁ : T × (ι₁ → Fin 2 → Fin 2 → ℂ) → κ → Fin 2 → Fin 2 → ℂ}
  {F₂ : T × (ι₂ → Fin 2 → Fin 2 → ℂ) → κ → Fin 2 → Fin 2 → ℂ}
  {f : T → (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {h : T → (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {x₁ : ι₁ → G₁} {x₂ : ι₂ → G₂} {y : κ → Γ}

/-- The equation of the meetings is smooth. -/
theorem contDiff_meetingEquation (hF₁ : ContDiff ℝ ∞ F₁) (hF₂ : ContDiff ℝ ∞ F₂) :
    ContDiff ℝ ∞ (meetingEquation F₁ F₂) :=
  (hF₁.comp (contDiff_fst.prodMk (contDiff_pi.2 fun i =>
    (contDiff_apply ℝ _ (Sum.inl i)).comp contDiff_snd))).sub
    (hF₂.comp (contDiff_fst.prodMk (contDiff_pi.2 fun j =>
      (contDiff_apply ℝ _ (Sum.inr j)).comp contDiff_snd)))

omit [NormedAddCommGroup T] [NormedSpace ℝ T] [Fintype ι₁] [Fintype ι₂] [Fintype κ] in
/-- The value of the equation at two representations. -/
theorem meetingEquation_apply
    (hf : ∀ t σ, F₁ (t, entries fun i => σ (x₁ i)) = entries fun k => f t σ (y k))
    (hh : ∀ t τ, F₂ (t, entries fun j => τ (x₂ j)) = entries fun k => h t τ (y k)) (t : T)
    (σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ) (τ : G₂ →* specialUnitaryGroup (Fin 2) ℂ) :
    meetingEquation F₁ F₂ (t, entries (pairTuple x₁ x₂ σ τ)) =
      (entries fun k => f t σ (y k)) - entries fun k => h t τ (y k) := by
  rw [← hf, ← hh]
  rfl

omit [NormedAddCommGroup T] [NormedSpace ℝ T] [Fintype ι₁] [Fintype ι₂] [Fintype κ] in
/-- Meetings are the solutions of the equation. -/
theorem meetingEquation_eq_zero_iff (hy : Function.Surjective (FreeGroup.lift y))
    (hf : ∀ t σ, F₁ (t, entries fun i => σ (x₁ i)) = entries fun k => f t σ (y k))
    (hh : ∀ t τ, F₂ (t, entries fun j => τ (x₂ j)) = entries fun k => h t τ (y k)) {t : T}
    {σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ} {τ : G₂ →* specialUnitaryGroup (Fin 2) ℂ} :
    meetingEquation F₁ F₂ (t, entries (pairTuple x₁ x₂ σ τ)) = 0 ↔ f t σ = h t τ := by
  rw [meetingEquation_apply hf hh, sub_eq_zero]
  refine ⟨fun he => (MonoidHom.cancel_right hy).1 (FreeGroup.ext_hom _ _ fun k => ?_),
    fun he => by rw [he]⟩
  simpa using Subtype.ext (Matrix.ext fun p q => congrFun (congrFun (congrFun he k) p) q)

omit [Fintype κ] in
/-- The velocity of the equation along a curve of pairs of representations. -/
theorem hasDerivAt_meetingEquation [Fintype κ] (hF₁ : ContDiff ℝ ∞ F₁) (hF₂ : ContDiff ℝ ∞ F₂)
    (hf : ∀ t σ, F₁ (t, entries fun i => σ (x₁ i)) = entries fun k => f t σ (y k))
    (hh : ∀ t τ, F₂ (t, entries fun j => τ (x₂ j)) = entries fun k => h t τ (y k)) (t : T)
    {σ : ℝ → G₁ →* specialUnitaryGroup (Fin 2) ℂ} {τ : ℝ → G₂ →* specialUnitaryGroup (Fin 2) ℂ}
    {v : ι₁ ⊕ ι₂ → Fin 2 → Fin 2 → ℂ}
    (hv : HasDerivAt (fun s => entries (pairTuple x₁ x₂ (σ s) (τ s))) v 0) :
    HasDerivAt (fun s => (entries fun k => f t (σ s) (y k)) - entries fun k => h t (τ s) (y k))
      (fderiv ℝ (meetingEquation F₁ F₂) (t, entries (pairTuple x₁ x₂ (σ 0) (τ 0))) (0, v)) 0 := by
  have h1 := (((contDiff_meetingEquation hF₁ hF₂).differentiable (by simp))
    (t, entries (pairTuple x₁ x₂ (σ 0) (τ 0)))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_const (0 : ℝ) t).prodMk hv)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact (meetingEquation_apply hf hh t (σ s) (τ s)).symm

/-- Clean meetings are clean solutions of the equation. -/
theorem isClean_meetingEquation (b₁ : FreeGroupBasis ι₁ G₁) (b₂ : FreeGroupBasis ι₂ G₂)
    (hy : Function.Surjective (FreeGroup.lift y)) (hF₁ : ContDiff ℝ ∞ F₁) (hF₂ : ContDiff ℝ ∞ F₂)
    (hf : ∀ t σ, F₁ (t, entries fun i => σ (b₁ i)) = entries fun k => f t σ (y k))
    (hh : ∀ t τ, F₂ (t, entries fun j => τ (b₂ j)) = entries fun k => h t τ (y k)) {t : T}
    {σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ} {τ₀ : G₂ →* specialUnitaryGroup (Fin 2) ℂ}
    (hm : f t σ₀ = h t τ₀) (hc : IsCleanPair (f t) (h t) σ₀ τ₀) :
    IsClean (meetingEquation F₁ F₂) t (pairTuple b₁ b₂ σ₀ τ₀) := by
  intro z hz
  set u₀ := pairTuple b₁ b₂ σ₀ τ₀
  -- the curves with the velocity `z`
  let σ : ℝ → G₁ →* specialUnitaryGroup (Fin 2) ℂ := fun s =>
    b₁.lift fun i => genFamily u₀ (s • z) (Sum.inl i)
  let τ : ℝ → G₂ →* specialUnitaryGroup (Fin 2) ℂ := fun s =>
    b₂.lift fun j => genFamily u₀ (s • z) (Sum.inr j)
  have hσb : ∀ s i, σ s (b₁ i) = genFamily u₀ (s • z) (Sum.inl i) := fun s i => by simp [σ]
  have hτb : ∀ s j, τ s (b₂ j) = genFamily u₀ (s • z) (Sum.inr j) := fun s j => by simp [τ]
  have hu : ∀ s, pairTuple b₁ b₂ (σ s) (τ s) = genFamily u₀ (s • z) := fun s =>
    funext fun r => by rcases r with i | j <;> simp [pairTuple, hσb, hτb]
  have hσ0 : σ 0 = σ₀ := b₁.ext_hom _ _ fun i => by simp [hσb, genFamily_zero, u₀, pairTuple]
  have hτ0 : τ 0 = τ₀ := b₂.ext_hom _ _ fun j => by simp [hτb, genFamily_zero, u₀, pairTuple]
  have hd : HasDerivAt (fun s => entries (pairTuple b₁ b₂ (σ s) (τ s))) (entryVelocity u₀ z) 0 := by
    simp only [hu]
    exact hasDerivAt_entryFamily u₀ z
  have hdσ : HasDerivAt (fun s => entries fun i => σ s (b₁ i))
      (fun i => entryVelocity u₀ z (Sum.inl i)) 0 :=
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.1 hd (Sum.inl i)
  have hdτ : HasDerivAt (fun s => entries fun j => τ s (b₂ j))
      (fun j => entryVelocity u₀ z (Sum.inr j)) 0 :=
    hasDerivAt_pi.2 fun j => hasDerivAt_pi.1 hd (Sum.inr j)
  choose D₁ hD₁ using fun γ => exists_hasDerivAt_of_generators (surjective_lift_basis b₁)
    (e := entries fun i => σ 0 (b₁ i)) (d := fun i => entryVelocity u₀ z (Sum.inl i)) γ
  choose D₂ hD₂ using fun γ => exists_hasDerivAt_of_generators (surjective_lift_basis b₂)
    (e := entries fun j => τ 0 (b₂ j)) (d := fun j => entryVelocity u₀ z (Sum.inr j)) γ
  -- their images have the same velocity
  have hdf : DifferentiableAt ℝ (fun s => entries fun k => f t (σ s) (y k)) 0 := by
    simp only [← hf]
    exact ((hF₁.differentiable (by simp)) _).comp (0 : ℝ)
      ((differentiableAt_const t).prodMk hdσ.differentiableAt)
  have hE := hasDerivAt_meetingEquation hF₁ hF₂ hf hh t hd
  rw [hσ0, hτ0, hz] at hE
  have hdh := hdf.hasDerivAt.sub hE
  simp only [sub_zero] at hdh
  have hdh' : HasDerivAt (fun s => entries fun k => h t (τ s) (y k))
      (deriv (fun s => entries fun k => f t (σ s) (y k)) 0) 0 :=
    hdh.congr_of_eventuallyEq (Eventually.of_forall fun s => (sub_sub_cancel _ _).symm)
  choose D hD using fun γ => exists_hasDerivAt_of_generators hy
    (e := entries fun k => f t σ₀ (y k))
    (d := deriv (fun s => entries fun k => f t (σ s) (y k)) 0) γ
  have hX₁ := hasVelocity_of_hasDerivAt fun γ => hD γ (fun s => f t (σ s)) (by rw [hσ0])
    hdf.hasDerivAt
  have hX₂ := hasVelocity_of_hasDerivAt fun γ => hD γ (fun s => h t (τ s)) (by rw [hτ0, hm]) hdh'
  obtain ⟨C, hC, hC₁, hC₂⟩ := hc σ τ _ _ _ hσ0 hτ0
    (hasVelocity_of_hasDerivAt fun γ => hD₁ γ σ rfl hdσ)
    (hasVelocity_of_hasDerivAt fun γ => hD₂ γ τ rfl hdτ) hX₁
    (by simpa only [hσ0, hτ0, hm] using hX₂)
  have hz' : ∀ r, su2Family _ z r = (u₀ r).1 * C * (u₀ r)⁻¹.1 - C := by
    have hcancel : ∀ r, entryVelocity u₀ z r = (su2Family _ z r * (u₀ r).1 : Matrix _ _ ℂ) :=
      fun r => rfl
    have h1 : ∀ r, su2Family _ z r * (u₀ r).1 * (u₀ r)⁻¹.1 = su2Family _ z r := fun r => by
      rw [mul_assoc, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, mul_one]
    rintro (i | j)
    · have h2 : D₁ (b₁ i) = entryVelocity u₀ z (Sum.inl i) := Matrix.ext fun p q =>
        (hD₁ (b₁ i) σ rfl hdσ p q).unique (hasDerivAt_pi.1 (hasDerivAt_pi.1
          (hasDerivAt_pi.1 hdσ i) p) q)
      have h3 := congrFun hC₁ (b₁ i)
      simp only [h2, hσ0] at h3
      exact (h1 _).symm.trans h3
    · have h2 : D₂ (b₂ j) = entryVelocity u₀ z (Sum.inr j) := Matrix.ext fun p q =>
        (hD₂ (b₂ j) τ rfl hdτ p q).unique (hasDerivAt_pi.1 (hasDerivAt_pi.1
          (hasDerivAt_pi.1 hdτ j) p) q)
      have h3 := congrFun hC₂ (b₂ j)
      simp only [h2, hτ0] at h3
      exact (h1 _).symm.trans h3
  refine ⟨fun c => -su2CoordLin c C, funext fun ⟨r, c⟩ => ?_⟩
  have h1 : su2Mat (-su2CoordLin 0 C) (-su2CoordLin 1 C) (-su2CoordLin 2 C) = -C := by
    have h := smul_su2Mat (-1) (su2CoordLin 0 C) (su2CoordLin 1 C) (su2CoordLin 2 C)
    rw [su2Mat_su2CoordLin hC] at h
    simpa using h.symm
  rw [← su2CoordLin_su2Family z r c, hz']
  simp only [orbitVector, h1]
  congr 1
  rw [mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub]

/-! ### Stability -/

omit [NormedSpace ℝ T] [Fintype ι₁] [Fintype ι₂] in
/-- The tuple depends continuously on the representations. -/
theorem continuous_pairTuple (x₁ : ι₁ → G₁) (x₂ : ι₂ → G₂) :
    Continuous fun q : T × (G₁ →* specialUnitaryGroup (Fin 2) ℂ) ×
      (G₂ →* specialUnitaryGroup (Fin 2) ℂ) => (q.1, pairTuple x₁ x₂ q.2.1 q.2.2) := by
  refine continuous_fst.prodMk (continuous_pi fun r => ?_)
  rcases r with i | j
  · exact (continuous_hom_apply (x₁ i)).comp (continuous_fst.comp continuous_snd)
  · exact (continuous_hom_apply (x₂ j)).comp (continuous_snd.comp continuous_snd)

omit [Fintype ι₁] [Fintype ι₂] in
/-- Conjugation of two representations conjugates their tuple. -/
theorem conjAll_pairTuple (k : specialUnitaryGroup (Fin 2) ℂ)
    (σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ) (τ : G₂ →* specialUnitaryGroup (Fin 2) ℂ) :
    conjAll k (pairTuple x₁ x₂ σ τ) = pairTuple x₁ x₂ (conj k σ) (conj k τ) := by
  funext r
  rcases r with i | j <;> simp [conjAll, pairTuple, conj]

omit [NormedAddCommGroup T] [NormedSpace ℝ T] [Fintype ι₁] [Fintype ι₂] [Fintype κ] in
/-- The solutions of the equation of the meetings are permuted by conjugation. -/
theorem meetingEquation_conjAll (b₁ : FreeGroupBasis ι₁ G₁) (b₂ : FreeGroupBasis ι₂ G₂)
    (hy : Function.Surjective (FreeGroup.lift y))
    (hf : ∀ t σ, F₁ (t, entries fun i => σ (b₁ i)) = entries fun k => f t σ (y k))
    (hh : ∀ t τ, F₂ (t, entries fun j => τ (b₂ j)) = entries fun k => h t τ (y k))
    (hfc : ∀ t g σ, f t (conj g σ) = conj g (f t σ))
    (hhc : ∀ t g τ, h t (conj g τ) = conj g (h t τ)) (t : T)
    (k : specialUnitaryGroup (Fin 2) ℂ) (x : ι₁ ⊕ ι₂ → specialUnitaryGroup (Fin 2) ℂ)
    (hx : meetingEquation F₁ F₂ (t, entries x) = 0) :
    meetingEquation F₁ F₂ (t, entries (conjAll k x)) = 0 := by
  have h1 : x = pairTuple b₁ b₂ (b₁.lift fun i => x (Sum.inl i)) (b₂.lift fun j => x (Sum.inr j)) :=
    funext fun r => by rcases r with i | j <;> simp [pairTuple]
  rw [h1] at hx ⊢
  rw [conjAll_pairTuple, meetingEquation_eq_zero_iff hy hf hh, hfc, hhc,
    (meetingEquation_eq_zero_iff hy hf hh).1 hx]

/-- Of two representations with the same image under injective maps that commute with conjugation,
either both are irreducible or none. -/
theorem isIrreducible_of_eq
    {φ : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {ψ : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hφ : ∀ g σ, φ (conj g σ) = conj g (φ σ)) (hψ : ∀ g τ, ψ (conj g τ) = conj g (ψ τ))
    (hi : Function.Injective φ) {σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ}
    {τ : G₂ →* specialUnitaryGroup (Fin 2) ℂ} (hm : φ σ = ψ τ) (hσ : SU2Rep.IsIrreducible σ) :
    SU2Rep.IsIrreducible τ := by
  refine (isIrreducible_iff_forall_conj τ).2 fun g hg => (isIrreducible_iff_forall_conj σ).1 hσ g ?_
  have h1 : conj g τ = τ := MonoidHom.ext hg
  exact DFunLike.congr_fun (hi (by rw [hφ, hm, ← hψ, h1]) : conj g σ = σ)

variable {t₀ : T} {σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ}
  {τ₀ : G₂ →* specialUnitaryGroup (Fin 2) ℂ}
  (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
    (F : T × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
    ContDiff ℝ ∞ F ∧ ∀ t σ, F (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q)
  (hh : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
    (F : T × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
    ContDiff ℝ ∞ F ∧ ∀ t τ, F (t, fun i p q => (τ (δ i)).1 p q) = fun p q => (h t τ γ).1 p q)
  (hfc : ∀ t g σ, f t (conj g σ) = conj g (f t σ)) (hhc : ∀ t g τ, h t (conj g τ) = conj g (h t τ))
  (hy : Function.Surjective (FreeGroup.lift y))

include hf hh hfc hhc hy

/-- **Near a clean reducible meeting there are only reducible meetings.** -/
theorem eventually_not_isIrreducible_pair (b₁ : FreeGroupBasis ι₁ G₁) (b₂ : FreeGroupBasis ι₂ G₂)
    (hhi : Function.Injective (h t₀)) (hm : f t₀ σ₀ = h t₀ τ₀)
    (hc : IsCleanPair (f t₀) (h t₀) σ₀ τ₀) (hr : ¬SU2Rep.IsIrreducible σ₀) :
    ∀ᶠ q : T × (G₁ →* specialUnitaryGroup (Fin 2) ℂ) × (G₂ →* specialUnitaryGroup (Fin 2) ℂ) in
      𝓝 (t₀, σ₀, τ₀), f q.1 q.2.1 = h q.1 q.2.2 → ¬SU2Rep.IsIrreducible q.2.1 := by
  obtain ⟨F₁, hF₁, hf'⟩ := exists_contDiff_entries (surjective_lift_basis b₁) y hf
  obtain ⟨F₂, hF₂, hh'⟩ := exists_contDiff_entries (surjective_lift_basis b₂) y hh
  have h1 : ¬SU2Rep.IsIrreducible (FreeGroup.lift (pairTuple b₁ b₂ σ₀ τ₀)) := by
    rw [isIrreducible_lift_iff]
    refine fun H => hr ((isIrreducible_iff_forall_conj σ₀).2 fun g hg => H g ?_)
    have h2 : conj g σ₀ = σ₀ := MonoidHom.ext hg
    have h3 : conj g τ₀ = τ₀ := hhi (by rw [hhc, ← hm, ← hfc, h2])
    rw [conjAll_pairTuple, h2, h3]
  have h2 := eventually_not_isIrreducible ((contDiff_meetingEquation hF₁ hF₂).of_le (by simp))
    (meetingEquation_conjAll b₁ b₂ hy hf' hh' hfc hhc)
    (isClean_meetingEquation b₁ b₂ hy hF₁ hF₂ hf' hh' hm hc) h1
  filter_upwards [((continuous_pairTuple b₁ b₂).tendsto _).eventually h2] with q hq hq0 hirr
  refine hq ((meetingEquation_eq_zero_iff hy hf' hh').2 hq0) (isIrreducible_lift_iff.2 fun g hg =>
    (isIrreducible_iff_forall_conj q.2.1).1 hirr g fun γ => ?_)
  rw [conjAll_pairTuple] at hg
  exact DFunLike.congr_fun (b₁.ext_hom (conj g q.2.1) q.2.1 fun i => congrFun hg (Sum.inl i)) γ

end ComparisonTheorems.Walker
