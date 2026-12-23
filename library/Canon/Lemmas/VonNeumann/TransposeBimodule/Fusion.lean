import Canon.Lemmas.VonNeumann.ConnesFusion.Coherence
import Canon.Lemmas.VonNeumann.TransposeBimodule.Basic

/-!
# Conjugation reverses Connes fusion

Let `T` be a standard form of `N`, `X` an `M`-`N`-bimodule and `Y` an `N`-`P`-bimodule.  A bounded
vector of the conjugate of `Y`, read between the conjugations, is a map `B : L²N → Y` that
commutes with the left actions, and so gives a map `X → X ⊠ Y`, `ξ v ↦ ξ ⊠ B v`.  With these maps
as creation operators the conjugate of `X ⊠ Y` is the fusion of the conjugate of `Y` with the
conjugate of `X`.

## Main results

* `VonNeumannAlgebra.RelativeTensorProduct.pairing`: the map `ξ v ↦ ξ ⊠ B v`.
* `VonNeumannAlgebra.RelativeTensorProduct.conjugate`: the fusion of the conjugates.
-/

universe u

open Filter Topology CategoryTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace VonNeumannAlgebra

attribute [local instance] opSort elementsStar elementsModule elementsAddCommMonoid elementsRing
  elementsSemiring elementsStarRing elementsAlgebra leftFunLike rightFunLike leftCoe rightCoe
  leftAlgHomClass rightAlgHomClass leftLinearMapClass rightLinearMapClass leftStarHomClass
  rightStarHomClass leftAddHomClass rightAddHomClass leftMulHomClass rightMulHomClass
  leftSMulHomClass rightSMulHomClass

open StandardForm

variable {E F G : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- An operator between two spaces, read between antiunitary maps of each: `v ↦ k (a (j v))`. -/
def conjComp (j : F ≃ₗᵢ⋆[ℂ] F) (k : E ≃ₗᵢ⋆[ℂ] E) (a : F →L[ℂ] E) : F →L[ℂ] E :=
  k.toContinuousLinearEquiv.toContinuousLinearMap ∘SL a ∘SL
    j.toContinuousLinearEquiv.toContinuousLinearMap

omit [CompleteSpace E] [CompleteSpace F] in
/-- The value of `conjComp`. -/
@[simp] theorem conjComp_apply (j : F ≃ₗᵢ⋆[ℂ] F) (k : E ≃ₗᵢ⋆[ℂ] E) (a : F →L[ℂ] E) (v : F) :
    conjComp j k a v = k (a (j v)) := rfl

/-- The adjoint of an operator read between antiunitary involutions. -/
theorem adjoint_conjComp {j : F ≃ₗᵢ⋆[ℂ] F} {k : E ≃ₗᵢ⋆[ℂ] E} (hj : ∀ v, j (j v) = v)
    (hk : ∀ v, k (k v) = v) (a : F →L[ℂ] E) :
    ContinuousLinearMap.adjoint (conjComp j k a) =
      conjComp k j (ContinuousLinearMap.adjoint a) := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w => ?_
  rw [conjComp_apply, conjComp_apply, inner_conjugation_left hj,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_conjugation_left hk,
    inner_conj_symm]

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}

/-- A normal map stays normal when it is read between antiunitary involutions. -/
private theorem isNormalMap_conjComp {j : E ≃ₗᵢ⋆[ℂ] E} (hj : ∀ v, j (j v) = v)
    {f : N.toStarSubalgebra → E →L[ℂ] E} (hf : IsNormalMap f) :
    IsNormalMap fun n : N.toStarSubalgebra => conjComp j j (f (star n)) := by
  unfold IsNormalMap at hf ⊢
  let s : {a : K →L[ℂ] K // a ∈ N.toStarSubalgebra} →
      {a : K →L[ℂ] K // a ∈ N.toStarSubalgebra} := fun a => ⟨star a.1, star_mem a.2⟩
  have hs : ∀ a, ‖(s a).1‖ = ‖a.1‖ := fun a => norm_star a.1
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    show ‖j (f (s x) (j v))‖ ≤ ‖x.1‖ * ‖v‖
    have h := ((f (s x)).le_opNorm (j v)).trans
      (mul_le_mul_of_nonneg_right ((hf.1 (s x)).trans (hs x).le) (norm_nonneg _))
    rw [j.norm_map] at h
    rwa [j.norm_map]
  · have hid : ∀ w a : E, (starRingEnd ℂ) ⟪j w, a⟫_ℂ = ⟪w, j a⟫_ℂ := fun w a => by
      rw [inner_conjugation_left hj, inner_conj_symm]
    have hadj : ∀ (a b : K) (c : K →L[ℂ] K),
        (starRingEnd ℂ) ⟪a, c b⟫_ℂ = ⟪b, (star c) a⟫_ℂ := fun a b c => by
      rw [inner_conj_symm, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    let W := fun a : {a : K →L[ℂ] K // a ∈ N.toStarSubalgebra} => toWOT a
    let B : Set {a : K →L[ℂ] K // a ∈ N.toStarSubalgebra} := {a | ‖a.1‖ ≤ 1}
    have hball : Tendsto s (𝓟 B) (𝓟 B) := tendsto_principal_principal.2 fun y hy =>
      show ‖(s y).1‖ ≤ 1 from (hs y).trans_le hy
    have hstar : Tendsto s (Filter.comap W (𝓝 (W x)) ⊓ 𝓟 B)
        (Filter.comap W (𝓝 (W (s x))) ⊓ 𝓟 B) := by
      refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, hball.mono_left inf_le_right⟩
      refine ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.2 fun a b => ?_
      have h := (Complex.continuous_conj.tendsto _).comp
        (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
          (tendsto_comap (f := W) (x := 𝓝 (W x))) b a)
      have h' : Tendsto (fun y : {a : K →L[ℂ] K // a ∈ N.toStarSubalgebra} =>
          (starRingEnd ℂ) ⟪a, y.1 b⟫_ℂ) (Filter.comap W (𝓝 (W x)))
          (𝓝 ((starRingEnd ℂ) ⟪a, x.1 b⟫_ℂ)) := h
      simp only [hadj] at h'
      exact h'.mono_left inf_le_left
    refine ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.2 fun v w => ?_
    have h := (Complex.continuous_conj.tendsto _).comp
      ((ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
        (hf.2 (s x) ((hs x).trans_le hx)) (j v) (j w)).comp hstar)
    have h' : Tendsto (fun y : {a : K →L[ℂ] K // a ∈ N.toStarSubalgebra} =>
        (starRingEnd ℂ) ⟪j w, f (s y) (j v)⟫_ℂ) (Filter.comap W (𝓝 (W x)) ⊓ 𝓟 B)
        (𝓝 ((starRingEnd ℂ) ⟪j w, f (s x) (j v)⟫_ℂ)) := h
    simp only [hid] at h'
    exact h'

namespace StandardForm

variable {T : StandardForm N}

/-- Operators out of a bimodule are determined on the ranges of its bounded vectors. -/
theorem ext_boundedRange {X : Bimodule M N} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {A B : X.space →L[ℂ] Z} (h : ∀ (ξ : T.boundedVectors X) v, A (ξ.1 v) = B (ξ.1 v)) : A = B :=
  ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.2 (topologicalClosure_boundedRange_eq_top T X))
    (by rintro _ ⟨ξ, v, rfl⟩; exact h ξ v)

/-- Vectors of a bimodule are determined by their inner products with the ranges of its bounded
vectors. -/
theorem eq_of_inner_boundedRange {X : Bimodule M N} {a b : X.space}
    (h : ∀ (ξ : T.boundedVectors X) v, ⟪ξ.1 v, a⟫_ℂ = ⟪ξ.1 v, b⟫_ℂ) : a = b := by
  refine ext_inner_left ℂ fun z => ?_
  have h' : innerSL ℂ a = innerSL ℂ b := ext_boundedRange fun ξ v => by
    simp only [innerSL_apply_apply]
    rw [← inner_conj_symm, h ξ v, inner_conj_symm]
  rw [← inner_conj_symm, ← innerSL_apply_apply ℂ a z, h', innerSL_apply_apply, inner_conj_symm]

/-- A bounded vector of a conjugate bimodule, read between the conjugations, commutes with the
left actions. -/
theorem conjComp_comp_rep {Y : Bimodule N P} {j : Y.space ≃ₗᵢ⋆[ℂ] Y.space}
    {hj : ∀ v, j (j v) = v} (η : T.boundedVectors (Y.conjugate j hj)) (n : N.toStarSubalgebra) :
    conjComp T.J j η.1 ∘L T.rep n = Y.left n ∘L conjComp T.J j η.1 := by
  refine ContinuousLinearMap.ext fun w => ?_
  show j (η.1 (T.J (T.rep n w))) = Y.left n (j (η.1 (T.J w)))
  have h1 : T.J (T.rep n w) = (T.right (star n)).unop (T.J w) := by
    rw [T.right_apply, star_star, T.J_J]
  have h2 : η.1 ((T.right (star n)).unop (T.J w)) = j (Y.left n (j (η.1 (T.J w)))) := by
    refine (DFunLike.congr_fun (mem_boundedVectors.1 η.2 (star n)) (T.J w)).trans ?_
    exact (Y.conjugate_right_apply j hj (star n) (η.1 (T.J w))).trans (by rw [star_star])
  rw [h1, h2, hj]

end StandardForm

namespace RelativeTensorProduct

variable {T : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P}
  (XY : RelativeTensorProduct T X Y)

/-- An operator `B : L²N → Y` that commutes with the left actions gives one `X → X ⊠ Y`. -/
theorem exists_pairing (B : T.space →L[ℂ] Y.space)
    (hB : ∀ n, B ∘L T.rep n = Y.left n ∘L B) :
    ∃ Φ : X.space →L[ℂ] XY.toBimodule.space,
      ∀ (ξ : T.boundedVectors X) v, Φ (ξ.1 v) = XY.tmul ξ (B v) := by
  obtain ⟨G⟩ := T.nonempty_relativeTensorProduct X T.toBimodule
  obtain ⟨i, -, hi⟩ := G.exists_rightUnitor
  refine ⟨G.mapSecond XY B hB ∘L i.inv.toCLM, fun ξ v => ?_⟩
  have h : i.inv.toCLM (ξ.1 v) = G.tmul ξ v := by
    rw [← hi ξ v]
    exact DFunLike.congr_fun (congrArg Bimodule.Hom.toCLM i.hom_inv_id) (G.tmul ξ v)
  rw [ContinuousLinearMap.comp_apply, h]
  exact G.mapSecond_tmul XY B hB ξ v

/-- The map `ξ v ↦ ξ ⊠ B v`. -/
def pairing (B : T.space →L[ℂ] Y.space) (hB : ∀ n, B ∘L T.rep n = Y.left n ∘L B) :
    X.space →L[ℂ] XY.toBimodule.space :=
  (XY.exists_pairing B hB).choose

/-- The value of `pairing` on the range of a bounded vector. -/
@[simp] theorem pairing_apply (B : T.space →L[ℂ] Y.space) (hB) (ξ : T.boundedVectors X)
    (v : T.space) : XY.pairing B hB (ξ.1 v) = XY.tmul ξ (B v) :=
  (XY.exists_pairing B hB).choose_spec ξ v

/-- The inner products of two such maps. -/
theorem adjoint_pairing_comp (B B' : T.space →L[ℂ] Y.space) (hB hB') {n : N.toStarSubalgebra}
    (hn : ContinuousLinearMap.adjoint B' ∘L B = (T.right n).unop) :
    ContinuousLinearMap.adjoint (XY.pairing B' hB') ∘L XY.pairing B hB = (X.right n).unop := by
  have hcomm : ∀ a : N.toStarSubalgebra,
      (T.right n).unop ∘L T.rep a = T.rep a ∘L (T.right n).unop := by
    intro a
    have h := congrArg (fun z => ContinuousLinearMap.adjoint z) (hB' (star a))
    simp only [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint] at h
    rw [← hn, ContinuousLinearMap.comp_assoc, hB, ← ContinuousLinearMap.comp_assoc, ← h,
      ContinuousLinearMap.comp_assoc]
  refine ext_boundedRange (T := T) fun ξ v => eq_of_inner_boundedRange (T := T) fun ξ' w => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, pairing_apply,
    pairing_apply, XY.inner_tmul, ← ContinuousLinearMap.comp_apply (Y.left _) B, ← hB,
    ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right B',
    ← ContinuousLinearMap.comp_apply (ContinuousLinearMap.adjoint B'), hn]
  have h : (X.right n).unop (ξ.1 v) = ξ.1 ((T.right n).unop v) :=
    (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 n) v).symm
  rw [h, ← inner_rep_innerN]
  exact congrArg (fun z => ⟪w, z⟫_ℂ) (DFunLike.congr_fun (hcomm _) v)

/-- These maps commute with the left actions. -/
theorem pairing_comp_left (B : T.space →L[ℂ] Y.space) (hB) (m : M.toStarSubalgebra) :
    XY.pairing B hB ∘L X.left m = XY.toBimodule.left m ∘L XY.pairing B hB := by
  refine ext_boundedRange (T := T) fun ξ v => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, pairing_apply,
    XY.left_tmul_comp, ← XY.pairing_apply B hB]
  rfl

/-- The right action goes to the operator. -/
theorem right_comp_pairing (B B' : T.space →L[ℂ] Y.space) (hB hB') {z : P.toStarSubalgebra}
    (h : (Y.right z).unop ∘L B = B') :
    (XY.toBimodule.right z).unop ∘L XY.pairing B hB = XY.pairing B' hB' := by
  refine ext_boundedRange (T := T) fun ξ v => ?_
  rw [ContinuousLinearMap.comp_apply, pairing_apply, XY.tmul_right, pairing_apply, ← h]
  rfl

variable (i : X.space ≃ₗᵢ⋆[ℂ] X.space) (hi : ∀ v, i (i v) = v)
  (j : Y.space ≃ₗᵢ⋆[ℂ] Y.space) (hj : ∀ v, j (j v) = v)
  (k : XY.toBimodule.space ≃ₗᵢ⋆[ℂ] XY.toBimodule.space) (hk : ∀ v, k (k v) = v)

/-- **The conjugate of a fusion is the fusion of the conjugates in the opposite order.** -/
def conjugate : RelativeTensorProduct T (Y.conjugate j hj) (X.conjugate i hi) where
  toBimodule := XY.toBimodule.conjugate k hk
  tmul η x := k (XY.pairing (conjComp T.J j η.1) (conjComp_comp_rep η) (i x))
  inner_tmul η η' x x' := by
    have hn : ContinuousLinearMap.adjoint (conjComp T.J j η'.1) ∘L conjComp T.J j η.1 =
        (T.right (innerN η η')).unop := by
      refine ContinuousLinearMap.ext fun v => ?_
      refine (DFunLike.congr_fun (adjoint_conjComp T.J_J hj η'.1) _).trans ?_
      rw [T.right_apply, map_star, rep_innerN, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
      exact congrArg (fun z : Y.space => T.J (ContinuousLinearMap.adjoint η'.1 z))
        (hj (η.1 (T.J v)))
    refine Eq.trans ?_ (congrArg (fun z => ⟪(x : X.space), z⟫_ℂ)
      (X.conjugate_left_apply i hi (innerN η η') x')).symm
    suffices key : ∀ a b : X.space,
        ⟪k (XY.pairing (conjComp T.J j η.1) (conjComp_comp_rep η) (i a)),
          k (XY.pairing (conjComp T.J j η'.1) (conjComp_comp_rep η') (i b))⟫_ℂ =
          ⟪a, i ((X.right (star (innerN η η'))).unop (i b))⟫_ℂ from key x x'
    intro a b
    rw [inner_conjugation_left hk, hk, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.comp_apply, XY.adjoint_pairing_comp _ _ _ _ hn]
    conv_rhs => rw [← inner_conj_symm, inner_conjugation_left hi, inner_conj_symm,
      ← StandardForm.adjoint_right, ContinuousLinearMap.adjoint_inner_left]
  dense_span := by
    set V := Submodule.span ℂ (Set.range fun p : T.boundedVectors (Y.conjugate j hj) × X.space =>
      k (XY.pairing (conjComp T.J j p.1.1) (conjComp_comp_rep p.1) (i p.2))) with hV
    show Dense (V : Set XY.toBimodule.space)
    rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
    have hc : IsClosed (V.topologicalClosure : Set XY.toBimodule.space) :=
      Submodule.isClosed_topologicalClosure _
    have hgen : ∀ ξ y, k (XY.tmul ξ y) ∈ V.topologicalClosure := by
      intro ξ y
      let g : (Y.conjugate j hj).space →L[ℂ] XY.toBimodule.space :=
        conjComp j k (XY.creation ξ)
      have hg : (⊤ : Submodule ℂ (Y.conjugate j hj).space) ≤
          V.topologicalClosure.comap g.toLinearMap := by
        rw [← topologicalClosure_boundedRange_eq_top T (Y.conjugate j hj)]
        refine Submodule.topologicalClosure_minimal _ ?_ (hc.preimage g.continuous)
        refine Submodule.span_le.2 ?_
        rintro _ ⟨η, v, rfl⟩
        refine Submodule.le_topologicalClosure V (Submodule.subset_span ⟨(η, i (ξ.1 (T.J v))), ?_⟩)
        show k (XY.pairing _ _ (i (i (ξ.1 (T.J v))))) = k (XY.creation ξ (j (η.1 v)))
        rw [hi, pairing_apply, creation_apply]
        show k (XY.tmul ξ (j (η.1 (T.J (T.J v))))) = _
        rw [T.J_J]
      have h : k (XY.creation ξ (j (j y))) ∈ V.topologicalClosure :=
        hg (Submodule.mem_top (x := (j y : Y.space)))
      rwa [hj, creation_apply] at h
    intro z _
    have hsub : Submodule.span ℂ (Set.range fun p : T.boundedVectors X × Y.space =>
        XY.tmul p.1 p.2) ≤ V.topologicalClosure.comap k.toLinearEquiv.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, rfl⟩
      exact hgen p.1 p.2
    have h : k (k z) ∈ V.topologicalClosure :=
      closure_minimal (fun w hw => hsub hw) (hc.preimage k.continuous) (XY.dense_span (k z))
    rwa [hk] at h
  left_tmul p η η' x h := by
    have h' : (Y.right (star p)).unop ∘L conjComp T.J j η.1 = conjComp T.J j η'.1 := by
      refine ContinuousLinearMap.ext fun v => ?_
      show (Y.right (star p)).unop (j (η.1 (T.J v))) = j (η'.1 (T.J v))
      rw [h]
      exact ((congrArg j (Y.conjugate_left_apply j hj p (η.1 (T.J v)))).trans (hj _)).symm
    refine ((XY.toBimodule.conjugate_left_apply k hk p _).trans (congrArg k ?_))
    rw [hk, ← XY.right_comp_pairing _ _ _ _ h']
    rfl
  tmul_right m η x := by
    refine (XY.toBimodule.conjugate_right_apply k hk m _).trans (congrArg k ?_)
    rw [hk, X.conjugate_right_apply i hi m x, hi, ← ContinuousLinearMap.comp_apply,
      ← XY.pairing_comp_left]
    rfl

/-- The elementary tensors of the conjugate fusion. -/
theorem conjugate_tmul (η : T.boundedVectors (Y.conjugate j hj)) (ξ : T.boundedVectors X)
    (v : T.space) :
    (XY.conjugate i hi j hj k hk).tmul η (i (ξ.1 v)) = k (XY.tmul ξ (j (η.1 (T.J v)))) := by
  show k (XY.pairing _ _ (i (i (ξ.1 v)))) = _
  rw [hi, pairing_apply]
  rfl

end RelativeTensorProduct

end VonNeumannAlgebra
