/-
Vanishing rules and the boundary flux of antisymmetrised products of two-forms.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.EdgeForm
import Canon.Lemmas.Jacobi.Invariance.PairForm
import Mathlib.LinearAlgebra.Determinant

/-!
# The flux of a product of two-forms through a level set

Let forms of one family be given on `ℝ × E`, the first factor being the parameter of the family,
and let their product over a pairing have degree equal to the dimension of `E`.  For a linear
form `ℓ` on `E` the flux form is `ℓ ∧ ι_{∂t}` of the product, restricted to `E`: what Stokes'
formula puts on the level sets of a cutoff with differential `ℓ`.  It is linear in `ℓ`,
follows linear maps by their determinant, and vanishes when the forms kill a vector in the kernel
of `ℓ`, or two vectors.

## Main definitions

* `Manifold3.KKT.fluxForm`: the flux form.

## Main results

* `Manifold3.KKT.edgeForm_eq_zero_of_rank`
* `Manifold3.KKT.fluxForm_eq_zero_of_killed`
* `Manifold3.KKT.fluxForm_eq_smul_of_killed`
* `Manifold3.KKT.fluxForm_comp`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Manifold3.KKT

variable {H : Type*} [Fintype H] [DecidableEq H] {M : Type*} [AddCommGroup M] [Module ℝ M]
  {p : H → H} {T : Finset H} (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)

/-- The product vanishes if the forms of a part of the pairing depend on fewer dimensions than
this part has elements. -/
theorem edgeForm_eq_zero_of_rank (β : H → M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (w : H → M) {Q : H → Prop}
    [DecidablePred Q] (hQ : ∀ h, Q h → Q (p h)) {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] (Λ : M →ₗ[ℝ] V)
    (hdim : Module.finrank ℝ V < Fintype.card {h // Q h})
    (hker : ∀ h ∈ T, Q h → ∀ x y, Λ x = 0 → β h x y = 0 ∧ β h y x = 0) :
    edgeForm hp hT β w = 0 := by
  have hinner : ∀ v : {h // Q h} → M,
      edgeForm (Jacobi.Convergence.partPair_involutive hp hQ)
        (Jacobi.Convergence.partPair_tails hT hQ) (fun h => β h.1) v = 0 := fun v => by
    have hdep : ¬LinearIndependent ℝ (Λ ∘ v) := fun hli =>
      absurd hli.fintype_card_le_finrank (not_le.2 hdim)
    obtain ⟨c, hc, a, ha⟩ := Fintype.not_linearIndependent_iff.1 hdep
    have hΛ : Λ (∑ b, c b • v b) = 0 := by simpa [map_sum] using hc
    exact edgeForm_eq_zero_of_comb _ _ _ _ c ha
      (fun h hh x => (hker _ (Finset.mem_subtype.1 hh) h.2 _ x hΛ).1)
      (fun h hh x => (hker _ (Finset.mem_subtype.1 hh) h.2 _ x hΛ).2)
  set f : Equiv.Perm H → ℝ := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∏ h ∈ T, β h (w (σ h)) (w (σ (p h))) with hf
  have hzero : ∀ σ : Equiv.Perm H, ∑ π : Equiv.Perm {h // Q h},
      f (σ * π.subtypeCongr (Equiv.refl _)) = 0 := fun σ => by
    have hterm : ∀ π : Equiv.Perm {h // Q h}, f (σ * π.subtypeCongr (Equiv.refl _)) =
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ h ∈ T.subtype (fun h => ¬Q h),
            β h (w (σ h)) (w (σ (p h)))) *
          (((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ h ∈ T.subtype Q,
            β h (w (σ (π h))) (w (σ (π (Jacobi.Convergence.partPair Q hQ h))))) := by
      intro π
      simp only [hf]
      rw [Jacobi.Convergence.prod_tails_split (Q := Q)]
      have e1 : ∏ h ∈ T.subtype Q, β h (w ((σ * π.subtypeCongr (Equiv.refl _)) h))
            (w ((σ * π.subtypeCongr (Equiv.refl _)) (p h))) =
          ∏ h ∈ T.subtype Q,
            β h (w (σ (π h))) (w (σ (π (Jacobi.Convergence.partPair Q hQ h)))) :=
        Finset.prod_congr rfl fun h _ => by
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            Equiv.Perm.subtypeCongr.left_apply_subtype,
            Equiv.Perm.subtypeCongr.left_apply _ _ (hQ _ h.2)]
          rfl
      have e2 : ∏ h ∈ T.subtype (fun h => ¬Q h), β h (w ((σ * π.subtypeCongr (Equiv.refl _)) h))
            (w ((σ * π.subtypeCongr (Equiv.refl _)) (p h))) =
          ∏ h ∈ T.subtype (fun h => ¬Q h), β h (w (σ h)) (w (σ (p h))) :=
        Finset.prod_congr rfl fun h _ => by
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            Equiv.Perm.subtypeCongr.right_apply _ _ h.2,
            Equiv.Perm.subtypeCongr.right_apply _ _ (fun e => h.2 (hp h.1 ▸ hQ _ e))]
          rfl
      rw [e1, e2]
      simp [Equiv.Perm.sign_subtypeCongr]
      ring
    rw [Finset.sum_congr rfl fun π _ => hterm π, ← Finset.mul_sum]
    refine mul_eq_zero_of_right _ ?_
    have h := hinner fun b => w (σ b)
    rw [edgeForm_apply] at h
    exact h
  have htotal : (Fintype.card (Equiv.Perm {h // Q h}) : ℝ) * ∑ σ, f σ = 0 := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    have hshift : ∀ π : Equiv.Perm {h // Q h},
        ∑ σ, f σ = ∑ σ, f (σ * π.subtypeCongr (Equiv.refl _)) := fun π =>
      (Fintype.sum_equiv (Equiv.mulRight (π.subtypeCongr (Equiv.refl _))) _ _ fun _ => rfl).symm
    rw [Finset.sum_congr rfl fun π _ => hshift π, Finset.sum_comm]
    exact Finset.sum_eq_zero fun σ _ => hzero σ
  rw [edgeForm_apply]
  exact (mul_eq_zero.1 htotal).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The flux form of the forms `B` on `ℝ × E` for the linear form `ℓ` on `E`: the product on the
vectors lifted to the graph of `ℓ` less the product on the vectors themselves. -/
def fluxForm (B : H → (ℝ × E) →ₗ[ℝ] (ℝ × E) →ₗ[ℝ] ℝ) (ℓ : E →ₗ[ℝ] ℝ) : E [⋀^H]→ₗ[ℝ] ℝ :=
  (edgeForm hp hT B).compLinearMap (ℓ.prod LinearMap.id) -
    (edgeForm hp hT B).compLinearMap (LinearMap.inr ℝ ℝ E)

variable (B : H → (ℝ × E) →ₗ[ℝ] (ℝ × E) →ₗ[ℝ] ℝ)

/-- The flux form is linear in the linear form: its expansion along the vectors. -/
theorem fluxForm_apply (ℓ : E →ₗ[ℝ] ℝ) (w : H → E) :
    fluxForm hp hT B ℓ w = ∑ a, ℓ (w a) *
      edgeForm hp hT B (Function.update (fun b => ((0 : ℝ), w b)) a ((1 : ℝ), (0 : E))) := by
  have e : (fun b => ((ℓ (w b) : ℝ), w b)) =
      fun b => ((0 : ℝ), w b) + ℓ (w b) • ((1 : ℝ), (0 : E)) := by
    funext b; simp
  have h := Jacobi.Convergence.alternatingMap_add_smul (edgeForm hp hT B)
    (fun b => ((0 : ℝ), w b)) (fun b => ℓ (w b)) ((1 : ℝ), (0 : E))
  rw [← e] at h
  show edgeForm hp hT B (fun b => ((ℓ (w b) : ℝ), w b)) -
    edgeForm hp hT B (fun b => ((0 : ℝ), w b)) = _
  rw [h, add_sub_cancel_left]

theorem fluxForm_add (ℓ ℓ' : E →ₗ[ℝ] ℝ) :
    fluxForm hp hT B (ℓ + ℓ') = fluxForm hp hT B ℓ + fluxForm hp hT B ℓ' := by
  ext w
  simp [fluxForm_apply, add_mul, Finset.sum_add_distrib]

theorem fluxForm_smul (c : ℝ) (ℓ : E →ₗ[ℝ] ℝ) :
    fluxForm hp hT B (c • ℓ) = c • fluxForm hp hT B ℓ := by
  ext w
  simp [fluxForm_apply, Finset.mul_sum, mul_assoc]

/-- Only the values of the forms matter. -/
theorem fluxForm_congr {B' : H → (ℝ × E) →ₗ[ℝ] (ℝ × E) →ₗ[ℝ] ℝ} (h : ∀ a ∈ T, B a = B' a)
    (ℓ : E →ₗ[ℝ] ℝ) : fluxForm hp hT B ℓ = fluxForm hp hT B' ℓ := by
  ext w
  simp only [fluxForm_apply]
  exact Finset.sum_congr rfl fun a _ => congrArg (_ * ·)
    (edgeForm_congr hp hT fun k hk x y => by rw [h k hk])

/-- The flux form vanishes if the forms of a part of the pairing depend on too few dimensions. -/
theorem fluxForm_eq_zero_of_rank (ℓ : E →ₗ[ℝ] ℝ) {Q : H → Prop}
    [DecidablePred Q] (hQ : ∀ h, Q h → Q (p h)) {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] (Λ : ℝ × E →ₗ[ℝ] V)
    (hdim : Module.finrank ℝ V < Fintype.card {h // Q h})
    (hker : ∀ h ∈ T, Q h → ∀ x y, Λ x = 0 → B h x y = 0 ∧ B h y x = 0) :
    fluxForm hp hT B ℓ = 0 := by
  ext w
  rw [fluxForm_apply]
  simp [edgeForm_eq_zero_of_rank hp hT B _ hQ Λ hdim hker]

/-- A form of top degree is determined by its value on one basis. -/
theorem alternatingMap_ext_basis (b : Module.Basis H ℝ E) {f g : E [⋀^H]→ₗ[ℝ] ℝ}
    (h : f b = g b) : f = g := by
  rw [f.eq_smul_basis_det b, g.eq_smul_basis_det b, h]

/-- The flux form vanishes if the forms kill a vector in the kernel of the linear form. -/
theorem fluxForm_eq_zero_of_killed (b : Module.Basis H ℝ E) {ℓ : E →ₗ[ℝ] ℝ} {v : E} (hv : v ≠ 0)
    (hℓ : ℓ v = 0) (hl : ∀ h ∈ T, ∀ x, B h ((0 : ℝ), v) x = 0)
    (hr : ∀ h ∈ T, ∀ x, B h x ((0 : ℝ), v) = 0) : fluxForm hp hT B ℓ = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, b.repr v a ≠ 0 := by
    by_contra! hall
    exact hv (b.repr.map_eq_zero_iff.1 (Finsupp.ext hall))
  have hcomb : ∀ m : E →ₗ[ℝ] ℝ, m v = 0 →
      ∑ c, b.repr v c • ((m (b c) : ℝ), b c) = ((0 : ℝ), v) := fun m hm => by
    calc ∑ c, b.repr v c • ((m (b c) : ℝ), b c)
        = (m.prod LinearMap.id) (∑ c, b.repr v c • b c) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun c _ => (map_smul (m.prod LinearMap.id) _ _).symm
      _ = ((0 : ℝ), v) := by rw [b.sum_repr v, LinearMap.prod_apply]; simp [hm]
  have hz : ∀ m : E →ₗ[ℝ] ℝ, m v = 0 → edgeForm hp hT B (fun c => ((m (b c) : ℝ), b c)) = 0 :=
    fun m hm => edgeForm_eq_zero_of_comb hp hT B _ (fun c => b.repr v c) ha
      (by rw [hcomb m hm]; exact hl) (by rw [hcomb m hm]; exact hr)
  refine alternatingMap_ext_basis b ?_
  show edgeForm hp hT B (fun c => ((ℓ (b c) : ℝ), b c)) -
    edgeForm hp hT B (fun c => ((0 : ℝ), b c)) = 0
  rw [hz ℓ hℓ, show (fun c => ((0 : ℝ), b c)) = fun c => (((0 : E →ₗ[ℝ] ℝ) (b c) : ℝ), b c) from
    rfl, hz 0 rfl, sub_zero]

/-- The flux form vanishes if the forms kill two independent vectors. -/
theorem fluxForm_eq_zero_of_two_killed (b : Module.Basis H ℝ E) (ℓ : E →ₗ[ℝ] ℝ) {v v' : E}
    (hind : LinearIndependent ℝ ![v, v'])
    (hl : ∀ h ∈ T, ∀ x, B h ((0 : ℝ), v) x = 0 ∧ B h ((0 : ℝ), v') x = 0)
    (hr : ∀ h ∈ T, ∀ x, B h x ((0 : ℝ), v) = 0 ∧ B h x ((0 : ℝ), v') = 0) :
    fluxForm hp hT B ℓ = 0 := by
  rw [LinearIndependent.pair_iff] at hind
  obtain ⟨c, c', hne, hk⟩ : ∃ c c' : ℝ, ¬(c = 0 ∧ c' = 0) ∧ ℓ (c • v + c' • v') = 0 := by
    rcases eq_or_ne (ℓ v) 0 with h | h
    · exact ⟨1, 0, by simp, by simp [h]⟩
    · exact ⟨ℓ v', -ℓ v, by simp [h], by simp; ring⟩
  have e : ((0 : ℝ), c • v + c' • v') = c • ((0 : ℝ), v) + c' • ((0 : ℝ), v') := by simp
  refine fluxForm_eq_zero_of_killed hp hT B b (fun h0 => hne (hind c c' h0)) hk
    (fun h hh x => ?_) fun h hh x => ?_
  · rw [e, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, (hl h hh x).1, (hl h hh x).2]
    simp
  · rw [e, map_add, map_smul, map_smul, (hr h hh x).1, (hr h hh x).2]
    simp

/-- If the forms kill a vector, the flux form sees the linear form only at this vector. -/
theorem fluxForm_eq_smul_of_killed (b : Module.Basis H ℝ E) (ℓ φ : E →ₗ[ℝ] ℝ) {v : E}
    (hφ : φ v = 1) (hl : ∀ h ∈ T, ∀ x, B h ((0 : ℝ), v) x = 0)
    (hr : ∀ h ∈ T, ∀ x, B h x ((0 : ℝ), v) = 0) :
    fluxForm hp hT B ℓ = ℓ v • fluxForm hp hT B φ := by
  have hv : v ≠ 0 := fun h => by simp [h] at hφ
  have h0 := fluxForm_eq_zero_of_killed hp hT B b (ℓ := ℓ + (-ℓ v) • φ) hv
    (by simp [hφ]) hl hr
  rw [fluxForm_add, fluxForm_smul] at h0
  rw [eq_neg_of_add_eq_zero_left h0]
  module

/-- The flux form follows a linear map by its determinant. -/
theorem fluxForm_comp (b : Module.Basis H ℝ E) (g : E →ₗ[ℝ] E) (ℓ : E →ₗ[ℝ] ℝ) :
    fluxForm hp hT (fun h => (B h).compl₁₂ (LinearMap.id.prodMap g) (LinearMap.id.prodMap g))
      (ℓ.comp g) = LinearMap.det g • fluxForm hp hT B ℓ := by
  refine alternatingMap_ext_basis b ?_
  have h1 : fluxForm hp hT
      (fun h => (B h).compl₁₂ (LinearMap.id.prodMap g) (LinearMap.id.prodMap g)) (ℓ.comp g) b =
      fluxForm hp hT B ℓ (g ∘ b) := by
    show edgeForm hp hT _ _ - edgeForm hp hT _ _ = _
    rw [edgeForm_comp, edgeForm_comp]
    rfl
  rw [h1, (fluxForm hp hT B ℓ).eq_smul_basis_det b]
  simp [Module.Basis.det_comp, Module.Basis.det_self, mul_comm]

end Manifold3.KKT

end
