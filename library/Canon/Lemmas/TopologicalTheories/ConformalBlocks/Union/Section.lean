/-
The product of two covariantly constant sections.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Propagation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.RestrictPath
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Split
import Canon.Lemmas.FurtherNotions.Ghost.Horizontal

/-!
# Products of sections

Two covariantly constant sections of the vacua on two marked surfaces give one on their disjoint
union: at a curve, the product of the values at its two restrictions.

## Main definitions and results

* `FarTopology.ConformalBlocks.splitValue`: products of values at the restrictions.
* `FarTopology.ConformalBlocks.sectionProduct`: the product of sections.
* `FarTopology.ConformalBlocks.sectionProduct_apply`: it does not depend on the splitting.
-/

open Set Filter Function Topology BordismB CFT LieAlgebra
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S T : MarkedSurface} {m m' n : ℕ}

section Eval

variable (hN) (l : S.points → Weight N K)

/-- The value of a covariantly constant section at a curve, as a form. -/
def sectionForm (c : PointedCurve S m) :
    flatSections hN l →ₗ[ℂ] Module.Dual ℂ (StateSpace hN l m) :=
  LinearMap.proj c ∘ₗ LinearMap.proj m ∘ₗ (flatSections hN l).subtype

variable {hN l}

/-- The value at a curve is the value of the family. -/
theorem sectionForm_apply (c : PointedCurve S m) (Φ : flatSections hN l) :
    sectionForm hN l c Φ = Φ.1 m c :=
  rfl

/-- Sums of forms related by propagation are related by it. -/
theorem IsPropagation.add {j : Fin m ↪ Fin m'} {Φ Ψ : Module.Dual ℂ (StateSpace hN l m)}
    {Φ' Ψ' : Module.Dual ℂ (StateSpace hN l m')} (h : IsPropagation hN j l Φ Φ')
    (h' : IsPropagation hN j l Ψ Ψ') : IsPropagation hN j l (Φ + Ψ) (Φ' + Ψ') :=
  fun u u' a b d => congrArg₂ (· + ·) (h u u' a b d) (h' u u' a b d)

/-- Zero propagates to zero. -/
theorem IsPropagation.zero (j : Fin m ↪ Fin m') :
    IsPropagation hN j l (0 : Module.Dual ℂ (StateSpace hN l m)) 0 :=
  fun _ _ _ _ _ => rfl

/-- Forms which propagation relates without new points are equal. -/
theorem IsPropagation.eq_of_refl {Φ Φ' : Module.Dual ℂ (StateSpace hN l m)}
    (h : IsPropagation hN (Embedding.refl (Fin m)) l Φ Φ') : Φ = Φ' :=
  h.eq_left (IsPropagation.refl hN l Φ')

/-- Flat sections take propagation-related values at an extension. -/
theorem isPropagation_sectionForm {j : Fin m ↪ Fin m'} {c : PointedCurve S m}
    {c' : PointedCurve S m'} (h : IsExtension j c c') (Φ : flatSections hN l) :
    IsPropagation hN j l (sectionForm hN l c Φ) (sectionForm hN l c' Φ) :=
  Φ.2.2.1 m m' j c c' h

end Eval

variable {l : (S.union T).points → Weight N K} {l₁ : S.points → Weight N K}
  {l₂ : T.points → Weight N K} (hl₁ : ∀ p, l (MarkedSurface.sumInl S T p) = l₁ p)
  (hl₂ : ∀ p, l (MarkedSurface.sumInr S T p) = l₂ p)
  {m₁ m₂ : ℕ} {c : PointedCurve (S.union T) n} {v : Fin m₁ ⊕ Fin m₂ ≃ Fin n}

/-- The product of the values of two sections at the restrictions of a split curve. -/
def splitValue (hv : IsSplit c v) :
    flatSections hN l₁ ⊗[ℂ] flatSections hN l₂ →ₗ[ℂ] Module.Dual ℂ (StateSpace hN l n) :=
  productForm hN hl₁ hl₂ v ∘ₗ
    TensorProduct.map (sectionForm hN l₁ hv.left) (sectionForm hN l₂ hv.right)

/-- The product of the values is a vacuum. -/
theorem splitValue_mem_vacua (hv : IsSplit c v)
    (t : flatSections hN l₁ ⊗[ℂ] flatSections hN l₂) :
    splitValue hl₁ hl₂ hv t ∈ vacua hN c l := by
  induction t with
  | zero => simp
  | tmul Φ Ψ =>
    obtain ⟨E, hE⟩ := hv.exists_vacua_equiv (hN := hN) hl₁ hl₂
    exact hE ⟨_, Φ.2.1 _ hv.left⟩ ⟨_, Ψ.2.1 _ hv.right⟩ ▸ (E _).2
  | add a b ha hb => simpa using Submodule.add_mem _ ha hb

/-- The products of the values at split curves of which one extends the other are related by
propagation of vacua. -/
theorem isPropagation_splitValue {n' m₁' m₂' : ℕ} {c' : PointedCurve (S.union T) n'}
    {v' : Fin m₁' ⊕ Fin m₂' ≃ Fin n'} (hv : IsSplit c v) (hv' : IsSplit c' v')
    {j : Fin n ↪ Fin n'} (hc : IsExtension j c c')
    (t : flatSections hN l₁ ⊗[ℂ] flatSections hN l₂) :
    IsPropagation hN j l (splitValue hl₁ hl₂ hv t) (splitValue hl₁ hl₂ hv' t) := by
  obtain ⟨j₁, j₂, hj₁, hj₂, he₁, he₂⟩ := hv.exists_isExtension hv' hc
  induction t with
  | zero => simpa using IsPropagation.zero j
  | tmul Φ Ψ =>
    exact IsPropagation.productForm hl₁ hl₂ v hj₁ hj₂ (isPropagation_sectionForm he₁ Φ)
      (isPropagation_sectionForm he₂ Ψ)
  | add a b ha hb => simpa using ha.add hb

/-- The product of the values does not depend on the splitting. -/
theorem splitValue_eq {m₁' m₂' : ℕ} {v' : Fin m₁' ⊕ Fin m₂' ≃ Fin n} (hv : IsSplit c v)
    (hv' : IsSplit c v') (t : flatSections hN l₁ ⊗[ℂ] flatSections hN l₂) :
    splitValue hl₁ hl₂ hv t = splitValue hl₁ hl₂ hv' t :=
  (isPropagation_splitValue hl₁ hl₂ hv hv' (IsExtension.refl c) t).eq_of_refl

/-- **The product of sections is covariantly constant** along every smooth path. -/
theorem isHorizontal_splitValue {c : ℝ → PointedCurve (S.union T) n}
    (hc : PointedCurve.IsSmoothPath c) (hv : ∀ τ, IsSplit (c τ) v)
    (t : flatSections hN l₁ ⊗[ℂ] flatSections hN l₂) :
    IsHorizontal hN c l fun τ => splitValue hl₁ hl₂ (hv τ) t := by
  refine (isHorizontal_iff hc (S.union T).isIntegralLagrangian).2 fun s V ℓ σ hV hσ u => ?_
  induction t with
  | zero => simpa using hasDerivAt_const s (0 : ℂ)
  | tmul Φ Ψ =>
    have hA := isPiece_inl S T
    have hB := isPiece_inr S T
    have hj₁ := fun τ => (hv τ).mem_range_inl_iff
    have hj₂ := fun τ => (hv τ).mem_range_inr_iff
    have hc₁ := hA.isSmoothPath_restrictCurve hj₁ hc
    have hc₂ := hB.isSmoothPath_restrictCurve hj₂ hc
    have h₁ := fun x => (isHorizontal_iff hc₁ S.isIntegralLagrangian).1 (Φ.2.2.2 m₁ _ hc₁) s _ _ _
      (hA.isMotion_restrictCurve hj₁ hV)
      (hA.isNormalisedConnectionAt_restrictCurve (hj₁ s) hσ) x
    have h₂ := fun x => (isHorizontal_iff hc₂ T.isIntegralLagrangian).1 (Ψ.2.2.2 m₂ _ hc₂) s _ _ _
      (hB.isMotion_restrictCurve hj₂ hV)
      (hB.isNormalisedConnectionAt_restrictCurve (hj₂ s) hσ) x
    have h := hasDerivAt_dualDistrib h₁ h₂ (splitTensor hN hl₁ hl₂ v u)
    rw [← splitTensor_connectionOperator hN hl₁ hl₂ v ℓ σ u] at h
    exact h
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply]
    exact ha.add hb

/-- The product of sections, at the splitting chosen for each curve. -/
def sectionProductFamily :
    flatSections hN l₁ ⊗[ℂ] flatSections hN l₂ →ₗ[ℂ] FormFamily hN l :=
  LinearMap.pi fun _ => LinearMap.pi fun c =>
    splitValue hl₁ hl₂ (exists_isSplit c).choose_spec.choose_spec.choose_spec

/-- At every splitting the product family has the product of the values. -/
theorem sectionProductFamily_apply (hv : IsSplit c v)
    (t : flatSections hN l₁ ⊗[ℂ] flatSections hN l₂) :
    sectionProductFamily hl₁ hl₂ t n c = splitValue hl₁ hl₂ hv t :=
  splitValue_eq hl₁ hl₂ _ hv t

/-- The product family is a covariantly constant section. -/
theorem sectionProductFamily_mem (t : flatSections hN l₁ ⊗[ℂ] flatSections hN l₂) :
    sectionProductFamily hl₁ hl₂ t ∈ flatSections hN l := by
  refine ⟨fun n c => splitValue_mem_vacua hl₁ hl₂ _ t,
    fun n n' j c c' h => isPropagation_splitValue hl₁ hl₂ _ _ h t, fun n c hc => ?_⟩
  obtain ⟨m₁, m₂, v, hv⟩ := exists_isSplit (c 0)
  have hv' : ∀ τ, IsSplit (c τ) v := fun τ =>
    ⟨fun k => ((isPiece_inl S T).point_mem_range_iff hc _ 0 τ).1 (hv.1 k),
      fun k => ((isPiece_inr S T).point_mem_range_iff hc _ 0 τ).1 (hv.2 k)⟩
  rw [show (fun τ => sectionProductFamily hl₁ hl₂ t n (c τ)) =
    fun τ => splitValue hl₁ hl₂ (hv' τ) t from
      funext fun τ => sectionProductFamily_apply hl₁ hl₂ (hv' τ) t]
  exact isHorizontal_splitValue hl₁ hl₂ hc hv' t

/-- **The product of two covariantly constant sections** on a disjoint union. -/
def sectionProduct : flatSections hN l₁ ⊗[ℂ] flatSections hN l₂ →ₗ[ℂ] flatSections hN l :=
  (sectionProductFamily hl₁ hl₂).codRestrict _ (sectionProductFamily_mem hl₁ hl₂)

/-- **The value of a product** at a split curve is the product of the values at the
restrictions. -/
theorem sectionProduct_apply (hv : IsSplit c v)
    (t : flatSections hN l₁ ⊗[ℂ] flatSections hN l₂) :
    (sectionProduct hl₁ hl₂ t).1 n c = splitValue hl₁ hl₂ hv t :=
  sectionProductFamily_apply hl₁ hl₂ hv t

/-- The value of a product at a curve made of two is the product of the values at the two. -/
theorem sectionProduct_apply_union {c₁ : PointedCurve S m₁} {c₂ : PointedCurve T m₂}
    {c : PointedCurve (S.union T) (m₁ + m₂)} (h : PointedCurve.IsUnion c₁ c₂ c)
    (Φ : flatSections hN l₁) (Ψ : flatSections hN l₂) :
    (sectionProduct hl₁ hl₂ (Φ ⊗ₜ Ψ)).1 (m₁ + m₂) c =
      productForm hN hl₁ hl₂ finSumFinEquiv (Φ.1 m₁ c₁ ⊗ₜ Ψ.1 m₂ c₂) := by
  rw [sectionProduct_apply hl₁ hl₂ h.isSplit]
  have e₁ := (isPropagation_sectionForm h.isExtension.1 Φ).eq_of_refl
  have e₂ := (isPropagation_sectionForm h.isExtension.2 Ψ).eq_of_refl
  simp only [splitValue, LinearMap.comp_apply, TensorProduct.map_tmul, ← e₁, ← e₂]
  rfl

end FarTopology.ConformalBlocks

end
