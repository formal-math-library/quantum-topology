import Canon.Lemmas.MainEquivalence.Covectors.AdjointForms

/-!
# First order deformations are determined by their classes

Let a family of torsors over the dual numbers have the class `κ`. Then each tangent vector of a
family with the same class is a pullback of it. Two classes are the classes of tangent vectors of
one family.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.IsLiftDifference.exists_hom`: the pullback.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_isLiftDifference_pair`: two classes.
-/

noncomputable section

open HopfAlgebra TensorProduct RightComodule TrivSqZeroExt
open ClassicalLanglands.Picard (TwoChartCurve)
open DerivedGeometry (tangentVectors)

universe u

namespace SatakeTheory.CoarseFunctor.IsDualBase

variable {k H B B' D : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] [CommRing D] [Algebra k D] {σ : B' →ₐ[k] D} {ρ : D →ₐ[k] B'}
  {p : D →ₗ[k] B'} {ε : D} {P' : AffineTorsor k H B'} {E : AffineTorsor k H D}

theorem retract_epsilon (h : IsDualBase σ ρ p ε) : ρ ε = 0 := by
  have h₁ := h.decomp ε
  rw [h.part_epsilon, map_one, mul_one, right_eq_add] at h₁
  rw [← h.retract (ρ ε), h₁, map_zero]

variable [Algebra.Smooth k H] {μ : H →ₗ[k] k}

/-- First order deformations of a torsor have sections. -/
theorem exists_section (hμ : IsNormalizedIntegral μ) (h : IsDualBase σ ρ p ε)
    (r : AffineTorsor.Hom ρ E P') :
    ∃ s : AffineTorsor.Hom σ P' E, ∀ a, r.toAlgHom (s.toAlgHom a) = a := by
  refine r.exists_lift hμ (fun b ↦ ⟨σ b, h.retract b⟩) ?_ (χ₀ := AlgHom.id k B')
    (fun b ↦ (h.retract b).symm) (AffineTorsor.Hom.id P')
  have hx {x : D} (hx : ρ x = 0) : x = ε * σ (p x) :=
    (h.decomp x).trans (by rw [hx, map_zero, zero_add])
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro x hx₀ y hy₀
  rw [hx hx₀, hx hy₀, mul_mul_mul_comm, h.mul_self, zero_mul]
  exact Submodule.zero_mem _

variable {r : AffineTorsor.Hom ρ E P'} {τ : E →ₗ[k] P'}

/-- A function on a first order deformation is determined by its reduction and its derivative. -/
theorem eq_of_apply_eq (hμ : IsNormalizedIntegral μ) (h : IsDualBase σ ρ p ε)
    (hτ : IsTorsorDerivation r p τ) {a b : E} (hr : r.toAlgHom a = r.toAlgHom b)
    (hd : τ a = τ b) : a = b := by
  obtain ⟨s, hs⟩ := h.exists_section hμ r
  obtain ⟨π, -, -, hdec⟩ := h.exists_part s r hs
  have hπ (z : E) : τ z = τ (s.toAlgHom (r.toAlgHom z)) + π z := by
    conv_lhs => rw [hdec z]
    rw [map_add, hτ.leibniz, hs, hτ.apply_algebraMap, r.map_algebraMap, h.retract_epsilon, map_zero,
      zero_mul, zero_add, h.part_epsilon, map_one, mul_one]
  rw [hπ a, hπ b, hr, add_right_inj] at hd
  rw [hdec a, hdec b, hr, hd]

/-- Derivations along maps of torsors factor through each first order deformation. -/
theorem exists_hom_of_isTorsorDerivation (hμ : IsNormalizedIntegral μ) (h : IsDualBase σ ρ p ε)
    (hτ : IsTorsorDerivation r p τ) {ψ : B →ₐ[k] B'} {v : B →ₐ[k] D} {P : AffineTorsor k H B}
    {g : AffineTorsor.Hom ψ P P'} {d : B →ₗ[k] B'} {δ : P →ₗ[k] P'}
    (hδ : IsTorsorDerivation g d δ) (hv : ∀ b, v b = σ (ψ b) + ε * σ (d b)) :
    ∃ F : AffineTorsor.Hom v P E, (∀ a, r.toAlgHom (F.toAlgHom a) = g.toAlgHom a) ∧
      ∀ a, τ (F.toAlgHom a) = δ a := by
  obtain ⟨s, hs⟩ := h.exists_section hμ r
  have hσ : p ∘ₗ σ.toLinearMap = 0 := LinearMap.ext fun x ↦ by
    simpa [h.part_one] using h.part_mul x 1
  have h₀ := (hτ.precomp (g := s) (e := AffineTorsor.Hom.id P') fun a ↦ (hs a).symm).precomp
    (g := g) (e := g) fun _ ↦ rfl
  rw [hσ, LinearMap.zero_comp] at h₀
  have h₁ := hδ.sub h₀
  rw [sub_zero] at h₁
  obtain ⟨F, hF⟩ := h.exists_hom s h₁ hv
  refine ⟨F, fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [hF, map_add, map_mul, hs, r.map_algebraMap, h.retract_epsilon, map_zero, zero_mul, add_zero]
  · rw [hF, map_add, hτ.leibniz, hs, hτ.apply_algebraMap, r.map_algebraMap, h.retract_epsilon,
      map_zero, zero_mul, zero_add, h.part_epsilon, map_one, mul_one]
    exact add_sub_cancel _ _

end SatakeTheory.CoarseFunctor.IsDualBase

namespace ClassicalLanglands.BunG.TwoChartTorsor

open SatakeTheory.CoarseFunctor

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {C : TwoChartCurve k} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {f : R →ₐ[k] R'}
  {T₀ : TwoChartTorsor H C R} {T : TwoChartTorsor H C R'} {μ : H →ₗ[k] k}

/-- **A first order deformation is determined by its class**: tangent vectors with the same class
are pullbacks of it. -/
theorem IsLiftDifference.exists_hom (hμ : IsNormalizedIntegral μ)
    {E : TwoChartTorsor H C (DualNumber R')} {q : Hom (fstHom k R' R') E T} {κ : T.P.vertical}
    (hq : IsLiftDifference q ((sndHom R' R').restrictScalars k) κ) {h : Hom f T₀ T}
    {δ : R →ₗ[k] R'} (hκ : IsLiftDifference h δ κ) :
    ∃ (x : R →ₐ[k] DualNumber R') (φ : Hom x T₀ E), (∀ a, x a = inl (f a) + inr (δ a)) ∧
      (q.comp φ).maps = h.maps := by
  obtain ⟨-, τ₀, τ₁, τ, hτ₀, hτ₁, hτ, hτι₀, hτι₁⟩ := hq
  obtain ⟨hδ, d₀, d₁, d, h₀, h₁, h₂, hι₀, hι₁⟩ := hκ
  let x := dualHomOfDerivation f δ hδ
  have hx (a) : x a = inl (f a) + inr (δ a) := rfl
  obtain ⟨F₀, hF₀, hF₀'⟩ := (isDualBase_tensorProduct k R' C.A₀).exists_hom_of_isTorsorDerivation hμ
    hτ₀ h₀ (tensorProduct_map_expansion hx C.A₀)
  obtain ⟨F₁, hF₁, hF₁'⟩ := (isDualBase_tensorProduct k R' C.A₁).exists_hom_of_isTorsorDerivation hμ
    hτ₁ h₁ (tensorProduct_map_expansion hx C.A₁)
  obtain ⟨F, hF, hF'⟩ := (isDualBase_tensorProduct k R' C.A).exists_hom_of_isTorsorDerivation hμ
    hτ h₂ (tensorProduct_map_expansion hx C.A)
  refine ⟨x, ⟨F₀.toAlgHom, F₁.toAlgHom, F.toAlgHom, F₀.map_algebraMap, F₁.map_algebraMap,
    F.map_algebraMap, F₀.isEquivariant, F₁.isEquivariant, F.isEquivariant, AlgHom.ext fun a ↦ ?_,
    AlgHom.ext fun a ↦ ?_⟩, hx, ?_⟩
  · refine (isDualBase_tensorProduct k R' C.A).eq_of_apply_eq hμ hτ ?_ ?_
    · refine (hF _).trans ((hom_map_ι₀ h a).trans ?_)
      exact (congrArg T.ι₀.toAlgHom (hF₀ a)).symm.trans (hom_map_ι₀ q _).symm
    · refine (hF' _).trans ((hι₀ a).trans ?_)
      exact (congrArg T.ι₀.toAlgHom (hF₀' a)).symm.trans (hτι₀ _).symm
  · refine (isDualBase_tensorProduct k R' C.A).eq_of_apply_eq hμ hτ ?_ ?_
    · refine (hF _).trans ((hom_map_ι₁ h a).trans ?_)
      exact (congrArg T.ι₁.toAlgHom (hF₁ a)).symm.trans (hom_map_ι₁ q _).symm
    · refine (hF' _).trans (add_right_cancel ((hι₁ a).trans ?_))
      refine (congrArg T.ι₁.toAlgHom (hF₁' a)).symm.trans ((hτι₁ _).symm.trans ?_)
      exact congrArg (fun z ↦ τ (E.ι₁.toAlgHom (F₁.toAlgHom a)) + κ.1 (T.ι₁.toAlgHom z)) (hF₁ a)
  · exact Prod.ext (AlgHom.ext hF₀) (Prod.ext (AlgHom.ext hF₁) (AlgHom.ext hF))

/-- Two classes are the classes of tangent vectors of one family. -/
theorem exists_isLiftDifference_pair (hμ : IsNormalizedIntegral μ) (κ κ' : T.P.vertical) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (f : R →ₐ[k] R') (E : TwoChartTorsor H C R)
      (h : Hom f E T) (δ δ' : R →ₗ[k] R'), IsLiftDifference h δ κ ∧ IsLiftDifference h δ' κ' := by
  obtain ⟨E, q, hq⟩ := exists_deformation κ
  obtain ⟨s, hs⟩ := (isDualBase_tensorProduct k R' C.A).exists_section hμ q.homOverlap
  have h₀ := (isTorsorDerivation_vertical (AffineTorsor.Hom.id T.P) κ').postcomp (g' := s) (e := s)
    fun _ ↦ rfl
  obtain ⟨δ, hδ, hδs⟩ := h₀.exists_extend_along s (e := AffineTorsor.Hom.id E.P) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (d' := 0) (by simp) (by simp)
  obtain ⟨κ₂, hκ₂⟩ := AffineTorsor.exists_vertical_eq (fun _ ↦ rfl) hδ
  have h₁ := (isTorsorDerivation_vertical (AffineTorsor.Hom.id E.P) κ₂).postcomp
    (g' := q.homOverlap) (e := q.homOverlap) fun _ ↦ rfl
  rw [LinearMap.comp_zero] at h₁
  have h₂ := (isTorsorDerivation_vertical q.homOverlap κ').ext_of_apply s h₁ fun a ↦ by
    refine (congrArg κ'.1 (hs a)).trans (Eq.trans ?_ (congrArg q.map (hκ₂ _)).symm)
    exact (hs _).symm.trans (congrArg q.map (hδs a).symm)
  obtain ⟨E₂, q₂, hq₂⟩ := exists_deformation κ₂
  exact ⟨_, _, _, _, E₂, q.comp q₂, _, _, hq.precomp q₂,
    hq₂.postcomp q fun a ↦ DFunLike.congr_fun h₂ a⟩

omit [Algebra.Smooth k H] in
/-- The class of the trivial deformation given by a vertical derivation over the first chart. -/
theorem isLiftDifference_zero₀ {κ : T.P.vertical} {κ₀ : T.P₀.vertical}
    (h : ∀ a, κ.1 (T.ι₀.toAlgHom a) = T.ι₀.toAlgHom (κ₀.1 a)) :
    IsLiftDifference (.id T) 0 κ where
  leibniz a b := by simp
  exists_lifts := by
    rw [LinearMap.rTensor_zero, LinearMap.rTensor_zero, LinearMap.rTensor_zero]
    exact ⟨_, 0, _, isTorsorDerivation_vertical (Hom.id T).hom₀ (-κ₀), .zero _,
      isTorsorDerivation_vertical (Hom.id T).homOverlap (-κ),
      fun a ↦ (congrArg Neg.neg (h a)).trans (map_neg _ _).symm,
      fun a ↦ (neg_add_cancel _).trans (map_zero _).symm⟩

omit [Algebra.Smooth k H] in
/-- The class of the trivial deformation given by a vertical derivation over the second chart. -/
theorem isLiftDifference_zero₁ {κ : T.P.vertical} {κ₁ : T.P₁.vertical}
    (h : ∀ a, κ.1 (T.ι₁.toAlgHom a) = T.ι₁.toAlgHom (κ₁.1 a)) :
    IsLiftDifference (.id T) 0 κ where
  leibniz a b := by simp
  exists_lifts := by
    rw [LinearMap.rTensor_zero, LinearMap.rTensor_zero, LinearMap.rTensor_zero]
    exact ⟨0, _, 0, .zero _, isTorsorDerivation_vertical (Hom.id T).hom₁ κ₁, .zero _,
      fun a ↦ (map_zero _).symm, fun a ↦ (zero_add _).trans (h a)⟩

/-- **Linear forms from values on tangent vectors**: a function on the vertical derivations over the
overlap that is linear on the tangent vectors of each family. -/
theorem exists_adjointForm (hμ : IsNormalizedIntegral μ) {l : T.P.vertical → R'}
    (hl : ∀ ⦃R : Type u⦄ [CommRing R] [Algebra k R] (f : R →ₐ[k] R') (E : TwoChartTorsor H C R)
      (h : Hom f E T), ∃ θ : tangentVectors f →ₗ[R'] R', ∀ D κ, IsLiftDifference h D.1 κ →
        l κ = θ D) : ∃ l' : T.AdjointForm, ∀ κ, l'.toFun κ = l κ := by
  obtain ⟨θ₀, hθ₀⟩ := hl _ T (.id T)
  have hadd (κ κ') : l (κ + κ') = l κ + l κ' := by
    obtain ⟨R, _, _, f, E, h, δ, δ', hδ, hδ'⟩ := exists_isLiftDifference_pair hμ κ κ'
    obtain ⟨θ, hθ⟩ := hl f E h
    rw [hθ ⟨δ, hδ.leibniz⟩ κ hδ, hθ ⟨δ', hδ'.leibniz⟩ κ' hδ', ← map_add]
    exact hθ _ _ (hδ.add hδ')
  have hsmul (r : R') (κ : T.P.vertical) : l ((r ⊗ₜ[k] (1 : C.A)) • κ) = r * l κ := by
    obtain ⟨R, _, _, f, E, h, δ, -, hδ, -⟩ := exists_isLiftDifference_pair hμ κ κ
    obtain ⟨θ, hθ⟩ := hl f E h
    rw [hθ ⟨δ, hδ.leibniz⟩ κ hδ, ← smul_eq_mul, ← map_smul]
    exact hθ _ _ (hδ.smul r)
  exact ⟨⟨AddMonoidHom.mk' l hadd, hsmul,
    fun h ↦ (hθ₀ 0 _ (isLiftDifference_zero₀ h)).trans (map_zero θ₀),
    fun h ↦ (hθ₀ 0 _ (isLiftDifference_zero₁ h)).trans (map_zero θ₀)⟩, fun κ ↦ rfl⟩

end ClassicalLanglands.BunG.TwoChartTorsor
