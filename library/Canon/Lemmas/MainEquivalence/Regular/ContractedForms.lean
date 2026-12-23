import Canon.Lemmas.MainEquivalence.Covectors.FrameForms
import Canon.Lemmas.MainEquivalence.Regular.RootForms

/-!
# Contraction of families of torsors with linear forms

A family of torsors on two charts has a frame with transition `m t`, where `m` is a negative
unipotent point and `t` is in the torus, and a linear form is a combination of coordinates at
positive roots in this frame. Conjugation by the torus contracts `m` and the coordinates at the
roots that are not simple: there is a family over the affine line that is constant up to a factor
over the generic point and has the transition `t` and the simple coordinates at zero.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.IsTransitionForm.contractedForm_zero`: the simple part is
  a linear form for the transition `t`.
* `ClassicalLanglands.BunG.TwoChartTorsor.IsGluedFrame.exists_contraction`: the family.
-/

noncomputable section

open HopfAlgebra TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H ι X Y R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [AddCommGroup Y] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [Fintype ι]
  (D : CellDatum k H ι X Y) (b : D.P.Base) {C : TwoChartCurve k}

include D in
/-- Linear forms that vanish on the tangent vectors over the ground field vanish. -/
theorem eq_zero_of_forall_tangentBaseChange [Module.Finite ℤ X] {A : Type u} [CommRing A]
    [Algebra k A] {θ : tangentSpace k H (R ⊗[k] A) →+ R}
    (hθ : ∀ (r : R) v, θ ((r ⊗ₜ[k] (1 : A)) • v) = r * θ v)
    (h : ∀ v : tangentSpace k H (k ⊗[k] A), θ (tangentBaseChange
      (Algebra.TensorProduct.map (Algebra.ofId k R) (AlgHom.id k A)) v) = 0) (v) : θ v = 0 := by
  have hv : v ∈ Submodule.span (R ⊗[k] A) (Set.range fun v : tangentSpace k H k ↦
      tangentBaseChange (Algebra.ofId k (R ⊗[k] A)) v) :=
    D.span_tangentBaseChange (R ⊗[k] A) ▸ Submodule.mem_top
  suffices ∀ a : R ⊗[k] A, θ (a • v) = 0 by simpa using this 1
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨v, rfl⟩ := hv
    intro a
    induction a with
    | zero => simp
    | add a a' ha ha' => rw [add_smul, map_add, ha, ha', add_zero]
    | tmul r a =>
      have e : (r ⊗ₜ[k] a) • tangentBaseChange (Algebra.ofId k (R ⊗[k] A)) v =
          (r ⊗ₜ[k] (1 : A)) • tangentBaseChange
            (Algebra.TensorProduct.map (Algebra.ofId k R) (AlgHom.id k A))
              (((1 : k) ⊗ₜ[k] a) • tangentBaseChange (Algebra.ofId k (k ⊗[k] A)) v) :=
        Subtype.ext (LinearMap.ext fun f ↦ by simp [tangentBaseChange])
      rw [e, hθ, h, mul_zero]
  | zero => simp
  | add v w _ _ hv hw => intro a; rw [smul_add, map_add, hv, hw, add_zero]
  | smul a v _ hv => intro a'; rw [smul_smul, hv]

/-- Restriction to the overlap commutes with a change of the constants. -/
theorem tangentBaseChange_res {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A']
    [Algebra k A'] (i : A →ₐ[k] A') (f : R →ₐ[k] R') (v : tangentSpace k H (R ⊗[k] A)) :
    tangentBaseChange ((Algebra.TensorProduct.map (AlgHom.id R' R') i).restrictScalars k)
        (tangentBaseChange (Algebra.TensorProduct.map f (AlgHom.id k A)) v) =
      tangentBaseChange (Algebra.TensorProduct.map f (AlgHom.id k A'))
        (tangentBaseChange ((Algebra.TensorProduct.map (AlgHom.id R R) i).restrictScalars k) v) :=
  Subtype.ext (LinearMap.ext fun _ ↦ (map_res i f _).symm)

namespace IsTransitionForm

variable {D b} {ℓ : ι → Module.Dual k C.A}

/-- Forms over a smaller ring of constants. -/
theorem of_injective {f : R →ₐ[k] R'} (hf : Function.Injective f) {r : R}
    {g : Points k H (R ⊗[k] C.A)}
    (h : IsTransitionForm (pointsMap k H (Algebra.TensorProduct.map f (AlgHom.id k C.A)) g)
      (D.contractedForm b ℓ (f r))) : IsTransitionForm g (D.contractedForm b ℓ r) := by
  refine ⟨D.contractedForm_smul b ℓ r, fun v ↦ hf ?_, fun v ↦ hf ?_⟩
  · rw [← D.contractedForm_tangentBaseChange, map_zero]
    exact (congrArg _ (tangentBaseChange_res C.i₀ f v).symm).trans (h.eq_zero₀ _)
  · rw [← D.contractedForm_tangentBaseChange, tangentMap_tangentAdjoint, map_zero]
    exact (congrArg (D.contractedForm b ℓ (f r) ∘ tangentAdjoint _)
      (tangentBaseChange_res C.i₁ f v).symm).trans (h.eq_zero₁ _)

/-- Forms at a point of the constants. -/
theorem of_comp_eq_id {f : R →ₐ[k] R'} {j : R' →ₐ[k] R} (hj : f.comp j = AlgHom.id k R') {r : R}
    {g : Points k H (R ⊗[k] C.A)} (h : IsTransitionForm g (D.contractedForm b ℓ r)) :
    IsTransitionForm (pointsMap k H (Algebra.TensorProduct.map f (AlgHom.id k C.A)) g)
      (D.contractedForm b ℓ (f r)) := by
  have hv {A : Type u} [CommRing A] [Algebra k A] (v : tangentSpace k H (R' ⊗[k] A)) :
      tangentBaseChange (Algebra.TensorProduct.map f (AlgHom.id k A))
        (tangentBaseChange (Algebra.TensorProduct.map j (AlgHom.id k A)) v) = v := by
    rw [tangentMap_tangentMap, ← Algebra.TensorProduct.map_comp, hj, AlgHom.comp_id,
      Algebra.TensorProduct.map_id]
    rfl
  refine ⟨D.contractedForm_smul b ℓ _, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [← hv v]
    refine (congrArg _ (tangentBaseChange_res C.i₀ f _)).trans ?_
    rw [D.contractedForm_tangentBaseChange]
    exact (congrArg f (h.eq_zero₀ _)).trans (map_zero f)
  · rw [← hv v]
    refine (congrArg (D.contractedForm b ℓ (f r) ∘ tangentAdjoint _)
      (tangentBaseChange_res C.i₁ f _)).trans ?_
    rw [Function.comp_apply, ← tangentMap_tangentAdjoint, D.contractedForm_tangentBaseChange]
    exact (congrArg f (h.eq_zero₁ _)).trans (map_zero f)

variable [Module.Finite ℤ X] {g : Points k H (k ⊗[k] C.A)}

/-- **Forms over other constants.** -/
theorem contractedForm_one (h : IsTransitionForm g (D.contractedForm b ℓ (1 : k))) :
    IsTransitionForm (pointsMap k H
      (Algebra.TensorProduct.map (Algebra.ofId k R) (AlgHom.id k C.A)) g)
        (D.contractedForm b ℓ (1 : R)) := by
  let θ := D.contractedForm b ℓ (1 : R)
  have hθ := D.contractedForm_smul b ℓ (1 : R)
  have h1 (v : tangentSpace k H (k ⊗[k] C.A)) : θ (tangentBaseChange
      (Algebra.TensorProduct.map (Algebra.ofId k R) (AlgHom.id k C.A)) v) =
        Algebra.ofId k R (D.contractedForm b ℓ (1 : k) v) := by
    rw [← D.contractedForm_tangentBaseChange, map_one]
  refine ⟨hθ, eq_zero_of_forall_tangentBaseChange D
    (θ := θ.comp (tangentHom ((C.res₀ R).restrictScalars k))) (fun r v ↦ ?_) fun v ↦ ?_,
    eq_zero_of_forall_tangentBaseChange D
      (θ := θ.comp ((tangentAdjoint _).toAddMonoidHom.comp
        (tangentHom ((C.res₁ R).restrictScalars k)))) (fun r v ↦ ?_) fun v ↦ ?_⟩
  · refine (congrArg θ ((tangentBaseChange_smul _ _ v).trans ?_)).trans (hθ r _)
    simp [TwoChartCurve.res₀]
  · refine (congrArg θ (tangentBaseChange_res C.i₀ _ v)).trans ?_
    rw [h1, h.eq_zero₀ v, map_zero]
  · refine (congrArg (θ ∘ tangentAdjoint _) (tangentBaseChange_smul _ _ v)).trans ?_
    refine (congrArg θ (((tangentAdjoint _).map_smul _ _).trans ?_)).trans (hθ r _)
    simp [TwoChartCurve.res₁]
  · refine (congrArg (θ ∘ tangentAdjoint _) (tangentBaseChange_res C.i₁ _ v)).trans ?_
    rw [Function.comp_apply, ← tangentMap_tangentAdjoint, h1, h.eq_zero₁ v, map_zero]

/-- **The form for a unit** belongs to the transition moved by the torus. -/
theorem contractedForm_unit (hℓ : ∀ i, ¬ b.IsPos i → ℓ i = 0)
    (h : IsTransitionForm g (D.contractedForm b ℓ (1 : k))) (u : Rˣ) :
    IsTransitionForm ((D.levelPoint b C.A u)⁻¹ * pointsMap k H
      (Algebra.TensorProduct.map (Algebra.ofId k R) (AlgHom.id k C.A)) g * D.levelPoint b C.A u)
        (D.contractedForm b ℓ (u : R)) := by
  have h0 (v : tangentSpace k H (R ⊗[k] C.A)) (hv : D.contractedForm b ℓ (1 : R)
      (tangentAdjoint (D.levelPoint b C.A u) v) = 0) : D.contractedForm b ℓ (u : R) v = 0 := by
    rwa [D.contractedForm_levelPoint b hℓ, ← Units.val_pow_eq_pow_val, Units.mul_right_eq_zero]
      at hv
  have h' := h.contractedForm_one (R := R)
  refine ⟨D.contractedForm_smul b ℓ _, fun v ↦ h0 _ ?_, fun v ↦ h0 _ ?_⟩
  · rw [← D.pointsMap_levelPoint b C.i₀ u, ← TwoChartCurve.res₀, ← tangentMap_tangentAdjoint]
    exact h'.eq_zero₀ _
  · rw [← LinearMap.comp_apply, ← tangentAdjoint_mul, mul_assoc, mul_inv_cancel_left,
      tangentAdjoint_mul, LinearMap.comp_apply, ← D.pointsMap_levelPoint b C.i₁ u,
      ← TwoChartCurve.res₁, ← tangentMap_tangentAdjoint]
    exact h'.eq_zero₁ _

variable {m : Points k H (k ⊗[k] C.A)} (hm : m ∈ D.rootSubgroup {i | ¬ b.IsPos i})
  {t : Multiplicative X →* k ⊗[k] C.A} (hℓ : ∀ i, ¬ b.IsPos i → ℓ i = 0)
  (h : IsTransitionForm (m * D.tor t) (D.contractedForm b ℓ (1 : k)))

include hm hℓ h

/-- **The contraction of a transition with a linear form** over the affine line. -/
theorem exists_polynomial : ∃ z : Points k H (Polynomial k ⊗[k] C.A),
    IsTransitionForm z (D.contractedForm b ℓ (.X : Polynomial k)) ∧
      pointsMap k H (Algebra.TensorProduct.map (Polynomial.aeval (0 : k)) (AlgHom.id k C.A)) z =
        D.tor t ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R] (f : Polynomial k →ₐ[k] R) (u : Rˣ), f .X = u →
        pointsMap k H (Algebra.TensorProduct.map f (AlgHom.id k C.A)) z =
          (D.levelPoint b C.A u)⁻¹ * pointsMap k H (Algebra.TensorProduct.map (Algebra.ofId k R)
            (AlgHom.id k C.A)) (m * D.tor t) * D.levelPoint b C.A u := by
  let P := Polynomial k
  obtain ⟨z, hz, hz'⟩ := D.exists_polynomial_eq_conj b hm
  let c (R : Type u) [CommRing R] [Algebra k R] : k ⊗[k] C.A →ₐ[k] R ⊗[k] C.A :=
    Algebra.TensorProduct.map (Algebra.ofId k R) (AlgHom.id k _)
  have hc {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] (g : R →ₐ[k] R') :
      (Algebra.TensorProduct.map g (AlgHom.id k C.A)).comp (c R) = c R' := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
    exact congrArg (Algebra.TensorProduct.map · _) (AlgHom.ext g.commutes)
  have h' (R : Type u) [CommRing R] [Algebra k R] (f : P →ₐ[k] R) (u : Rˣ) (hu : f .X = u) :
      pointsMap k H (Algebra.TensorProduct.map f (AlgHom.id k C.A))
        (z * pointsMap k H (c P) (D.tor t)) =
      (D.levelPoint b _ u)⁻¹ * pointsMap k H (c R) (m * D.tor t) * D.levelPoint b _ u := by
    rw [map_mul, hz' R f u hu, pointsMap_pointsMap, hc, map_mul, D.map_tor, CellDatum.levelPoint,
      mul_assoc, mul_assoc, mul_assoc, mul_assoc, D.tor_comm]
  refine ⟨z * pointsMap k H (c P) (D.tor t), ?_, ?_, h'⟩
  · let f : P →ₐ[k] FractionRing P := IsScalarTower.toAlgHom k P _
    have hf : Function.Injective f := IsFractionRing.injective P _
    refine .of_injective hf ?_
    have := h.contractedForm_unit hℓ
      (Units.mk0 (f .X) ((map_ne_zero_iff f hf).2 Polynomial.X_ne_zero))
    rwa [← h' _ f _ rfl] at this
  · have hk : c k = AlgHom.id k _ := Algebra.TensorProduct.map_id
    rw [map_mul, hz, one_mul, pointsMap_pointsMap, hc, hk]
    rfl

/-- **The simple part** is a linear form for the part of the transition in the torus. -/
theorem contractedForm_zero : IsTransitionForm (D.tor t) (D.contractedForm b ℓ (0 : k)) := by
  obtain ⟨z, hz, hz0, -⟩ := exists_polynomial hm hℓ h
  have h' := hz.of_comp_eq_id (f := Polynomial.aeval (0 : k)) (j := Algebra.ofId k _)
    (AlgHom.ext fun c ↦ by simp)
  rwa [hz0, Polynomial.aeval_X] at h'

end IsTransitionForm

variable [Algebra.FiniteType k H]

/-- Forms with coordinates over other constants. -/
theorem AdjointForm.isMap_of_contractedForm {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}
    {f : R →ₐ[k] R'} {s : T.P →ₐ[k] R ⊗[k] C.A} {s' : T'.P →ₐ[k] R' ⊗[k] C.A}
    {ℓ : ι → Module.Dual k C.A} {l : T.AdjointForm} {l' : T'.AdjointForm} {φ : Hom f T T'}
    (hφ : s'.comp φ.map = (Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp s) {r : R} {r' : R'}
    (hr : f r = r') (hl : ∀ κ, l.toFun κ = D.contractedForm b ℓ r (AffineTorsor.verticalValue s κ))
    (hl' : ∀ κ, l'.toFun κ = D.contractedForm b ℓ r' (AffineTorsor.verticalValue s' κ)) :
    l.IsMap φ l' := by
  intro κ κ' hκ
  rw [hl', hl, ← D.contractedForm_tangentBaseChange, ← hr, ← AffineTorsor.verticalValue_comp, ← hφ]
  exact congrArg _ (AffineTorsor.verticalValue_hom φ.homOverlap s' hκ)

variable {D b} [Module.Finite ℤ X] {T T' : TwoChartTorsor H C k} {s : T.P →ₐ[k] k ⊗[k] C.A}
  {s' : T'.P →ₐ[k] k ⊗[k] C.A} {m : Points k H (k ⊗[k] C.A)} {t : Multiplicative X →* k ⊗[k] C.A}
  {l : T.AdjointForm} {l' : T'.AdjointForm} {ℓ : ι → Module.Dual k C.A}

/-- **The contraction of a family with a linear form.** -/
theorem IsGluedFrame.exists_contraction (hs : T.IsGluedFrame s (m * D.tor t))
    (hs' : T'.IsGluedFrame s' (D.tor t)) (hm : m ∈ D.rootSubgroup {i | ¬ b.IsPos i})
    (hℓ : ∀ i, ¬ b.IsPos i → ℓ i = 0)
    (hl : ∀ κ, l.toFun κ = D.contractedForm b ℓ (1 : k) (AffineTorsor.verticalValue s κ))
    (hl' : ∀ κ, l'.toFun κ = D.contractedForm b ℓ (0 : k) (AffineTorsor.verticalValue s' κ))
    {K : Type u} [Field K] [Algebra k K] {f : Polynomial k →ₐ[k] K} (hf : Function.Injective f) :
    ∃ (F : TwoChartTorsor H C (Polynomial k)) (Q : TwoChartTorsor H C K) (lF : F.AdjointForm)
      (lQ lQ' : Q.AdjointForm) (c : K) (φ : Hom (Polynomial.aeval (0 : k)) F T') (ψ : Hom f F Q)
      (χ : Hom (Algebra.ofId k K) T Q), lF.IsMap φ l' ∧ lF.IsMap ψ lQ' ∧ l.IsMap χ lQ ∧
        ∀ κ, lQ'.toFun κ = c * lQ.toFun κ := by
  let u : Kˣ := Units.mk0 (f .X) ((map_ne_zero_iff f hf).2 Polynomial.X_ne_zero)
  have hk := l.isTransitionForm hs hl
  obtain ⟨z, hz, hz0, hzu⟩ := hk.exists_polynomial hm hℓ
  have hK1 := hk.contractedForm_one (R := K)
  have hK := hk.contractedForm_unit hℓ u
  rw [← hzu K f u rfl] at hK
  obtain ⟨F, sF, hsF⟩ := exists_isGluedFrame z
  obtain ⟨Q, sQ, hsQ⟩ := exists_isGluedFrame
    (pointsMap k H (Algebra.TensorProduct.map f (AlgHom.id k C.A)) z)
  have hsQ' := hsQ.act (D.levelPoint b _ u)⁻¹ (D.levelPoint b _ u)⁻¹
  rw [map_inv, map_inv, inv_inv, TwoChartCurve.res₀, TwoChartCurve.res₁, D.pointsMap_levelPoint,
    D.pointsMap_levelPoint, hzu K f u rfl, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
    mul_assoc, mul_inv_cancel, mul_one] at hsQ'
  obtain ⟨φ, hφ⟩ := hsF.exists_hom hs' (Polynomial.aeval (0 : k)) hz0
  obtain ⟨ψ, hψ⟩ := hsF.exists_hom hsQ f rfl
  obtain ⟨χ, hχ⟩ := hs.exists_hom hsQ' (Algebra.ofId k K) rfl
  refine ⟨F, Q, hz.adjointForm hsF, hK1.adjointForm hsQ', hK.adjointForm hsQ, ((u ^ 2)⁻¹ : Kˣ),
    φ, ψ, χ, ?_, ?_, ?_, fun κ ↦ ?_⟩
  · exact AdjointForm.isMap_of_contractedForm D b hφ (Polynomial.aeval_X (0 : k)) (fun _ ↦ rfl) hl'
  · exact AdjointForm.isMap_of_contractedForm D b hψ rfl (fun _ ↦ rfl) fun _ ↦ rfl
  · exact AdjointForm.isMap_of_contractedForm D b hχ (map_one _) hl fun _ ↦ rfl
  · rw [Units.eq_inv_mul_iff_mul_eq]
    refine (D.contractedForm_levelPoint b hℓ u _).symm.trans (congrArg _ ?_)
    rw [← AffineTorsor.verticalValue_act sQ (D.levelPoint b C.A u)⁻¹ κ, ← LinearMap.comp_apply,
      ← tangentAdjoint_mul, mul_inv_cancel, tangentAdjoint_one]
    rfl

end ClassicalLanglands.BunG.TwoChartTorsor
