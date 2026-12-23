/-
The turning of lifted loops.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.TurningPath
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Covering.Quotient

/-!
# The turning of lifted loops

Let `p` be a quotient covering map of the group `G`, let `π` be a map of the cover to the plane
and let `p` carry the points over `y` into `C`.  A loop off `C` then lifts from each `q • a₀` to a
path ending at some `q' • a₀`, and its image in the plane misses `y`.  Sending `(q, t)` to `q'` and
`t` plus the turning about `y` is a homomorphism of the fundamental group off `C` into the
permutations of `G × ℝ`: the product of loops runs the right factor first, as composition does.

## Main definitions

* `NormalSurfaces.SeifertClass.IsLiftStep`: the action of one loop.

## Main results

* `NormalSurfaces.SeifertClass.exists_liftStep`: the homomorphism.
-/

open Set Function
open scoped unitInterval

noncomputable section

namespace NormalSurfaces.SeifertClass

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]

/-- The map `f` of `G × ℝ` moves each `(q, t)` along the lift of `γ` from `q • a₀` and adds to
`t` the turning of its image in the plane about `y`. -/
def IsLiftStep (p : E → X) (π : E → ℂ) (y : ℂ) (a₀ : E) (γ : I → X) (f : G × ℝ → G × ℝ) : Prop :=
  ∀ (q : G) (Γ : I → E), Continuous Γ → p ∘ Γ = γ → Γ 0 = q • a₀ →
    ∀ t, Γ 1 = (f (q, t)).1 • a₀ ∧ (f (q, t)).2 = t + turning y (π ∘ Γ)

variable {p : E → X} {π : E → ℂ} {y : ℂ} {C : Set X} {a₀ : E}

/-- The action of a loop is unique. -/
theorem IsLiftStep.unique (hp : IsQuotientCoveringMap p G) {γ : C(I, X)} (hγ : γ 0 = p a₀)
    {f f' : G × ℝ → G × ℝ} (h : IsLiftStep p π y a₀ γ f) (h' : IsLiftStep p π y a₀ γ f') :
    f = f' := by
  funext ⟨q, t⟩
  have := hp.isCancelSMul
  have he : γ 0 = p (q • a₀) := by rw [hp.map_smul, hγ]
  set Γ := hp.isCoveringMap.liftPath γ (q • a₀) he
  have e := h q Γ Γ.continuous (hp.isCoveringMap.liftPath_lifts γ _ he)
    (hp.isCoveringMap.liftPath_zero γ _ he) t
  have e' := h' q Γ Γ.continuous (hp.isCoveringMap.liftPath_lifts γ _ he)
    (hp.isCoveringMap.liftPath_zero γ _ he) t
  exact Prod.ext (IsCancelSMul.right_cancel _ _ a₀ (e.1.symm.trans e'.1)) (e.2.trans e'.2.symm)

/-- Every loop acts. -/
theorem exists_isLiftStep (hp : IsQuotientCoveringMap p G) {γ : C(I, X)} (hγ₀ : γ 0 = p a₀)
    (hγ₁ : γ 1 = p a₀) : ∃ f : G × ℝ → G × ℝ, IsLiftStep p π y a₀ γ f := by
  have he : ∀ q : G, γ 0 = p (q • a₀) := fun q => by rw [hp.map_smul, hγ₀]
  have hend : ∀ q : G, ∃ q' : G,
      hp.isCoveringMap.liftPath γ (q • a₀) (he q) 1 = q' • a₀ := fun q => by
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1
      ((congrFun (hp.isCoveringMap.liftPath_lifts γ _ (he q)) 1).trans hγ₁)
    exact ⟨g, hg.symm⟩
  choose q' hq' using hend
  refine ⟨fun x => (q' x.1,
    x.2 + turning y (π ∘ hp.isCoveringMap.liftPath γ (x.1 • a₀) (he x.1))),
    fun q Γ hc hl h0 t => ?_⟩
  have : Γ = hp.isCoveringMap.liftPath γ (q • a₀) (he q) :=
    (hp.isCoveringMap.eq_liftPath_iff (he q)).2 ⟨hc, hl, h0⟩
  subst this
  exact ⟨hq' q, rfl⟩

/-- The constant loop does nothing. -/
theorem IsLiftStep.refl (hp : IsQuotientCoveringMap p G) :
    IsLiftStep (G := G) p π y a₀ (fun _ => p a₀) id := by
  intro q Γ hc hl h0 t
  have := hp.isCoveringMap.eq_of_comp_eq hc (continuous_const (y := q • a₀))
    (hl.trans (funext fun _ => (hp.map_smul q).symm)) 0 h0
  subst this
  exact ⟨rfl, by simp only [id_eq, left_eq_add]; exact turning_const _⟩

/-- A concatenation does one step after the other. -/
theorem IsLiftStep.trans (hp : IsQuotientCoveringMap p G) (hπ : Continuous π)
    (hC : ∀ e, π e = y → p e ∈ C) {x : X} (hx : p a₀ = x) {γ γ' : Path x x}
    (hγ : ∀ t, γ t ∉ C) (hγ' : ∀ t, γ' t ∉ C) {f f' : G × ℝ → G × ℝ}
    (h : IsLiftStep p π y a₀ γ f) (h' : IsLiftStep p π y a₀ γ' f') :
    IsLiftStep p π y a₀ (γ.trans γ') (f' ∘ f) := by
  intro q Γ hc hl h0 t
  have he : γ.toContinuousMap 0 = p (q • a₀) := γ.source.trans (hx.symm.trans (hp.map_smul q).symm)
  set Γ₁ := hp.isCoveringMap.liftPath γ.toContinuousMap (q • a₀) he with hΓ₁
  have l₁ : p ∘ Γ₁ = γ := hp.isCoveringMap.liftPath_lifts γ.toContinuousMap _ he
  have s₁ : Γ₁ 0 = q • a₀ := hp.isCoveringMap.liftPath_zero γ.toContinuousMap _ he
  obtain ⟨e₁, t₁⟩ := h q Γ₁ Γ₁.continuous l₁ s₁ t
  set q₁ := (f (q, t)).1
  have he' : γ'.toContinuousMap 0 = p (q₁ • a₀) :=
    γ'.source.trans (hx.symm.trans (hp.map_smul q₁).symm)
  set Γ₂ := hp.isCoveringMap.liftPath γ'.toContinuousMap (q₁ • a₀) he'
  have l₂ : p ∘ Γ₂ = γ' := hp.isCoveringMap.liftPath_lifts γ'.toContinuousMap _ he'
  have s₂ : Γ₂ 0 = q₁ • a₀ := hp.isCoveringMap.liftPath_zero γ'.toContinuousMap _ he'
  obtain ⟨e₂, t₂⟩ := h' q₁ Γ₂ Γ₂.continuous l₂ s₂ (f (q, t)).2
  let P₁ : Path (q • a₀) (q₁ • a₀) := ⟨Γ₁, s₁, e₁⟩
  let P₂ : Path (q₁ • a₀) (Γ₂ 1) := ⟨Γ₂, s₂, rfl⟩
  have hlift : Γ = ⇑(P₁.trans P₂) := by
    refine hp.isCoveringMap.eq_of_comp_eq hc (P₁.trans P₂).continuous ?_ 0
      (h0.trans (P₁.trans P₂).source.symm)
    rw [hl]
    funext s
    simp only [comp_apply, Path.trans_apply]
    split_ifs
    · exact (congrFun l₁ _).symm
    · exact (congrFun l₂ _).symm
  subst hlift
  have hne : ∀ (δ : I → X) (Δ : I → E), p ∘ Δ = δ → (∀ s, δ s ∉ C) → ∀ s, π (Δ s) ≠ y :=
    fun δ Δ hd hδ s hs => hδ s (congrFun hd s ▸ hC _ hs)
  refine ⟨(P₁.trans P₂).target.trans e₂, ?_⟩
  rw [comp_apply, show f (q, t) = (q₁, (f (q, t)).2) from rfl, t₂, t₁, add_assoc,
    show π ∘ ⇑(P₁.trans P₂) = ⇑((P₁.map hπ).trans (P₂.map hπ)) by
      rw [← Path.map_trans]; rfl,
    turning_trans _ _ (hne _ _ l₁ hγ) (hne _ _ l₂ hγ')]
  rfl

/-- Homotopic loops off `C` do the same. -/
theorem IsLiftStep.of_homotopy (hp : IsQuotientCoveringMap p G) (hπ : Continuous π)
    (hC : ∀ e, π e = y → p e ∈ C) (F : C(I × I, X)) (hF : ∀ s, F s ∉ C)
    (hF₀ : ∀ s, F (s, 0) = p a₀) (hF₁ : ∀ s, F (s, 1) = p a₀) {f : G × ℝ → G × ℝ}
    (h : IsLiftStep p π y a₀ (fun t => F (0, t)) f) :
    IsLiftStep p π y a₀ (fun t => F (1, t)) f := by
  intro q Γ hc hl h0 t
  let γ : C(I, X) := ⟨fun t => F (0, t), by fun_prop⟩
  have he : γ 0 = p (q • a₀) := (hF₀ 0).trans (hp.map_smul q).symm
  set Γ₀ := hp.isCoveringMap.liftPath γ (q • a₀) he
  have l₀ : p ∘ Γ₀ = γ := hp.isCoveringMap.liftPath_lifts γ _ he
  have s₀ : Γ₀ 0 = q • a₀ := hp.isCoveringMap.liftPath_zero γ _ he
  have hF0 : ∀ t, F (0, t) = p (Γ₀ t) := fun t => (congrFun l₀ t).symm
  obtain ⟨Λ, hΛ, hΛ0⟩ : ∃ Λ : C(I × I, E), (∀ x, p (Λ x) = F x) ∧ ∀ t, Λ (0, t) = Γ₀ t :=
    ⟨hp.isCoveringMap.liftHomotopy F Γ₀ hF0,
      congrFun (hp.isCoveringMap.liftHomotopy_lifts F Γ₀ hF0),
      hp.isCoveringMap.liftHomotopy_zero F Γ₀ hF0⟩
  have hside : ∀ e : I, (∀ s, F (s, e) = p a₀) → ∀ s, Λ (s, e) = Γ₀ e := fun e hFe s => by
    have := hp.isCoveringMap.eq_of_comp_eq (g₁ := fun s => Λ (s, e)) (g₂ := fun _ => Γ₀ e)
      (Λ.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
      (funext fun s => (hΛ _).trans ((hFe s).trans ((hFe 0).symm.trans (hF0 e)))) 0 (hΛ0 e)
    exact congrFun this s
  have hΓ : Γ = fun t => Λ (1, t) := hp.isCoveringMap.eq_of_comp_eq hc (by fun_prop)
    (hl.trans (funext fun t => (hΛ _).symm)) 0 (by rw [h0, hside 0 hF₀, s₀])
  obtain ⟨e₁, t₁⟩ := h q Γ₀ Γ₀.continuous l₀ s₀ t
  subst hΓ
  refine ⟨(hside 1 hF₁ 1).trans e₁, t₁.trans (congrArg (t + ·) ?_)⟩
  have := turning_eq_of_homotopy (y := y) ⟨fun x => π (Λ x), hπ.comp Λ.continuous⟩
    (fun x hx => hF x (hΛ x ▸ hC _ hx)) (fun s => by simp [hside 0 hF₀])
    fun s => by simp [hside 1 hF₁]
  simpa [hΛ0, comp_def] using this

/-- **The homomorphism.**  The loops off `C` act through their classes, the right factor of a
product first. -/
theorem exists_liftStep (hp : IsQuotientCoveringMap p G) (hπ : Continuous π)
    (hC : ∀ e, π e = y → p e ∈ C) (x : ↥Cᶜ) (hx : p a₀ = x.1) :
    ∃ Φ : FundamentalGroup ↥Cᶜ x →* Equiv.Perm (G × ℝ), ∀ γ : Path x x,
      IsLiftStep p π y a₀ (fun t => (γ t).1)
        (Φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := by
  have hsrc : ∀ γ : Path x x, (γ 0).1 = p a₀ := fun γ => by rw [γ.source, hx]
  have htgt : ∀ γ : Path x x, (γ 1).1 = p a₀ := fun γ => by rw [γ.target, hx]
  choose f hf using fun γ : Path x x =>
    exists_isLiftStep (π := π) (y := y) hp
      (γ := ⟨fun t => (γ t).1, continuous_subtype_val.comp γ.continuous⟩) (hsrc γ) (htgt γ)
  have hwd : ∀ γ γ' : Path x x, γ.Homotopic γ' → f γ = f γ' := by
    rintro γ γ' ⟨F⟩
    refine IsLiftStep.unique hp
      (γ := ⟨fun t => (γ' t).1, continuous_subtype_val.comp γ'.continuous⟩) (hsrc γ') ?_ (hf γ')
    have h := IsLiftStep.of_homotopy (a₀ := a₀) hp hπ hC
      ⟨fun z => (F z).1, continuous_subtype_val.comp F.continuous⟩ (fun z => (F z).2)
      (fun s => by simp [hx]) (fun s => by simp [hx])
      (f := f γ) (by simpa using hf γ)
    simpa using h
  let Φ₀ : FundamentalGroup ↥Cᶜ x →* Function.End (G × ℝ) :=
    { toFun := fun a => Quotient.lift f hwd a.toPath
      map_one' := IsLiftStep.unique hp
        (γ := ⟨fun t => ((Path.refl x) t).1, continuous_subtype_val.comp (Path.refl x).continuous⟩)
        (hsrc _) (hf (Path.refl x)) (by
          have h := IsLiftStep.refl (π := π) (y := y) (a₀ := a₀) hp
          rw [hx] at h
          exact h)
      map_mul' := fun a b => by
        induction a using Quotient.inductionOn with | _ γ => ?_
        induction b using Quotient.inductionOn with | _ γ' => ?_
        have h := IsLiftStep.trans hp hπ hC hx (γ := γ'.map continuous_subtype_val)
          (γ' := γ.map continuous_subtype_val) (fun t => (γ' t).2) (fun t => (γ t).2) (hf γ') (hf γ)
        rw [← Path.map_trans] at h
        exact IsLiftStep.unique hp
          (γ := ⟨fun t => ((γ'.trans γ) t).1,
            continuous_subtype_val.comp (γ'.trans γ).continuous⟩)
          (hsrc _) (hf (γ'.trans γ)) h }
  exact ⟨Φ₀.toHomPerm, fun γ => hf γ⟩

end NormalSurfaces.SeifertClass
