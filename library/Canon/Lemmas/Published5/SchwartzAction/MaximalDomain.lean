import Canon.Lemmas.Published5.SchwartzAction.Maximal
import Canon.Lemmas.Published5.SchwartzAction.TestVectors

/-!
# The maximal domain of the functions on the quantum moduli space

Fock and Goncharov let the modular double of the functions on the quantum moduli space act on its
maximal domain in the Hilbert space `V T` of a triangulation: on the vectors `f` for which all the
functionals `w ↦ ⟪f, A w⟫` are continuous.  The Schwartz spaces of every
`Published5.ModuliRepresentation` lie in these maximal domains, and the functions act on them in the
same way.  They are the maximal domains exactly if the functions have a ∗-representation there.

## Main definitions

* `Published5.SchwartzAction.maximalDomain a`: the maximal domain of a ring of operators.
* `Published5.maximalSchwartzSpace`, `Published5.maximalSchwartzAction`: the maximal domain of the
  modular double in the Hilbert space of a triangulation, and its action there.

## Main results

* `Published5.mem_maximalSchwartzSpace_iff`: it can be tested on any dense subspace of entire
  vectors that the Weyl operators preserve, such as the products of polynomials and Gaussians.
* `Published5.ModuliRepresentation.exists_mem_maximalSchwartzSpace`: the Schwartz spaces lie in the
  maximal domains, with the same action.
* `Published5.ModuliRepresentation.schwartzSpace_eq_iff`: when they are the maximal domains.
-/

open Complex FareySet FareySet.IdealTriangulation FurtherTheory.WeylOrbit Skein Skein.QuantumTorus
open scoped InnerProductSpace LaurentPolynomial TensorProduct

noncomputable section

namespace Published5

namespace SchwartzAction

section Ring

variable {L V : Type*} [Ring L] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {D : Submodule ℂ V}

/-- The *maximal domain* of the operators `a A` on the dense subspace `D`: the vectors `f` for which
all the functionals `w ↦ ⟪f, a A w⟫` on `D` are continuous. -/
def maximalDomain (a : L →+* Module.End ℂ D) : Submodule ℂ V :=
  ⨅ A, (LinearPMap.mk D (D.subtype ∘ₗ a A)).adjoint.domain

variable {a : L →+* Module.End ℂ D} {f : V}

/-- The functionals are continuous when vectors of the Hilbert space represent them. -/
theorem mem_maximalDomain_iff (hD : Dense (D : Set V)) :
    f ∈ maximalDomain a ↔ ∀ A, ∃ g : V, ∀ w : D, ⟪g, w⟫_ℂ = ⟪f, a A w⟫_ℂ := by
  refine (Submodule.mem_iInf _).trans (forall_congr' fun A => ⟨fun h => ?_, fun h => ?_⟩)
  · exact ⟨_, (LinearPMap.mk D (D.subtype ∘ₗ a A)).adjoint_isFormalAdjoint hD ⟨f, h⟩⟩
  · exact LinearPMap.mem_adjoint_domain_of_exists f h

variable [StarRing L]

/-- The action of a ∗-ring on the maximal domain. -/
theorem exists_maximalAction (hD : Dense (D : Set V)) (a : L →+* Module.End ℂ D) :
    ∃ ρ : L →+* Module.End ℂ (maximalDomain a),
      ∀ A f (w : D), ⟪(ρ A f : V), w⟫_ℂ = ⟪(f : V), a (star A) w⟫_ℂ := by
  choose g hg using fun (A : L) (f : maximalDomain a) => (mem_maximalDomain_iff hD).1 f.2 (star A)
  have huniq : ∀ {x y : V}, (∀ w : D, ⟪x, w⟫_ℂ = ⟪y, w⟫_ℂ) → x = y := fun h =>
    hD.eq_of_inner_left ℂ fun w hw => h ⟨w, hw⟩
  have hmem : ∀ A f, g A f ∈ maximalDomain a := fun A f =>
    (mem_maximalDomain_iff hD).2 fun B => ⟨g (star B * A) f, fun w => by
      rw [hg, hg, star_mul, star_star, map_mul, Module.End.mul_apply]⟩
  refine ⟨
    { toFun := fun A =>
        { toFun := fun f => ⟨g A f, hmem A f⟩
          map_add' := fun x y => Subtype.ext (huniq fun w => ?_)
          map_smul' := fun c x => Subtype.ext (huniq fun w => ?_) }
      map_one' := LinearMap.ext fun x => Subtype.ext (huniq fun w => ?_)
      map_mul' := fun A B => LinearMap.ext fun x => Subtype.ext (huniq fun w => ?_)
      map_zero' := LinearMap.ext fun x => Subtype.ext (huniq fun w => ?_)
      map_add' := fun A B => LinearMap.ext fun x => Subtype.ext (huniq fun w => ?_) }, hg⟩
  · refine (hg _ _ w).trans ?_
    rw [Submodule.coe_add, inner_add_left, ← hg, ← hg, ← inner_add_left]
    rfl
  · refine (hg _ _ w).trans ?_
    rw [Submodule.coe_smul, inner_smul_left, ← hg, ← inner_smul_left]
    rfl
  · exact (hg _ _ w).trans (by simp)
  · refine (hg _ _ w).trans ?_
    rw [star_mul, map_mul, Module.End.mul_apply]
    exact ((hg A ⟨g B x, hmem B x⟩ w).trans (hg B x _)).symm
  · exact (hg _ _ w).trans (by simp)
  · refine (hg _ _ w).trans ?_
    rw [star_add, map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_right, ← hg, ← hg,
      ← inner_add_left]
    rfl

end Ring

end SchwartzAction

open SchwartzAction

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : NondegenerateTriangulation G p cusp ι → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
  {ħ : ℝ} {lam : C → ℝ} {W : ∀ T, (ι → ℝ) → V T →L[ℂ] V T}

section Definitions

variable (hħ : ħ ≠ 0)
  (hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T))
  (T : NondegenerateTriangulation G p cusp ι)

/-- The action of the modular double on the vectors of `V T` with an entire orbit. -/
def entireAction : QuantumFunctions G p cusp ι ⊗[ℤ] QuantumFunctions G p cusp ι →+*
    Module.End ℂ (entireVectors (W T)) :=
  (exists_isDoubleAction hħ (hW T)).choose

/-- Functions act on the entire vectors by their Laurent polynomials. -/
theorem isDoubleAction_entireAction : IsDoubleAction ħ T (W T) (entireAction hħ hW T) :=
  (exists_isDoubleAction hħ (hW T)).choose_spec

/-- The maximal domain of the modular double in `V T`. -/
def maximalSchwartzSpace : Submodule ℂ (V T) :=
  maximalDomain (entireAction hħ hW T)

/-- The action of the modular double on its maximal domain. -/
def maximalSchwartzAction : QuantumFunctions G p cusp ι ⊗[ℤ] QuantumFunctions G p cusp ι →+*
    Module.End ℂ (maximalSchwartzSpace hħ hW T) :=
  (exists_maximalAction (hW T).dense_entireVectors (entireAction hħ hW T)).choose

end Definitions

variable {hħ : ħ ≠ 0}
  {hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T)}

/-- Functions act on the entire vectors by combinations of exponentials of the generators. -/
theorem SchwartzAction.IsDoubleAction.mem_exponentialSpan
    {T : NondegenerateTriangulation G p cusp ι} {M : ι → ι → ℝ} (hM : ∀ u v, W T u * W T v =
      cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W T (u + v))
    {a : QuantumFunctions G p cusp ι ⊗[ℤ] QuantumFunctions G p cusp ι →+*
      Module.End ℂ (entireVectors (W T))} (ha : IsDoubleAction ħ T (W T) a) (c) :
    a c ∈ exponentialSpan hM := by
  have key : ∀ (s : ℝ) (χ : ℤ[T;T⁻¹] →+* ℂ) (A : Skein.QuantumTorus ℤ[T;T⁻¹] formalParameter
      T.1.edgeForm) (B : Module.End ℂ (entireVectors (W T))),
      (∀ x : entireVectors (W T), (B x : V T) =
        torusValue χ (fun v => extendedOrbit (W T) x fun i => s * v i) A) →
      B ∈ exponentialSpan hM := by
    intro s χ A B hB
    have : B = ((basis _ _).repr A).sum fun m r =>
        χ r • complexOperator hM fun i => -I * ((s * m i : ℝ) : ℂ) := by
      refine LinearMap.ext fun x => Subtype.ext ((hB x).trans ?_)
      rw [Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun m _ => congrArg (χ _ • extendedOrbit (W T) x ·) ?_
      funext i
      push_cast
      ring
    rw [this]
    exact Submodule.finsuppSum_mem _ _ _ _ fun m _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, rfl⟩)
  induction c using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul A B =>
    have hAB : A ⊗ₜ[ℤ] B = (A ⊗ₜ 1) * (1 ⊗ₜ B) := by simp
    rw [hAB, map_mul]
    exact mul_mem_exponentialSpan hM (key 1 _ _ _ fun x => by simpa using ha.apply_left A x)
      (key ħ⁻¹ _ _ _ (ha.apply_right B))
  | add c d hc hd => rw [map_add]; exact add_mem hc hd

/-- **The maximal domain is that of any test vectors.**  A vector belongs to the maximal domain of
the modular double if the functionals `x ↦ ⟪f, c x⟫` are continuous on a dense subspace of entire
vectors that the Weyl operators preserve. -/
theorem mem_maximalSchwartzSpace_iff {T : NondegenerateTriangulation G p cusp ι}
    {K : Submodule ℂ (V T)} (hK : K ≤ entireVectors (W T)) (hd : Dense (K : Set (V T)))
    (hWK : ∀ v, ∀ x ∈ K, W T v x ∈ K) {f : V T} : f ∈ maximalSchwartzSpace hħ hW T ↔
      ∀ c, Continuous fun x : K => ⟪f, entireAction hħ hW T c ⟨x, hK x.2⟩⟫_ℂ := by
  refine (Submodule.mem_iInf _).trans (forall_congr' fun c => ⟨fun h => ?_, fun h => ?_⟩)
  · exact ((LinearPMap.mem_adjoint_domain_iff _ _).1 h).comp
      (continuous_subtype_val.subtype_mk fun x : K => hK x.2)
  · let Z := LinearPMap.mk K
      ((entireVectors (W T)).subtype ∘ₗ entireAction hħ hW T c ∘ₗ Submodule.inclusion hK)
    exact LinearPMap.mem_adjoint_domain_of_exists _ ⟨_, inner_eq_of_dense (hW T).mul_eq
      (T.1.sum_mul_adjacency_self ħ) (hW T).map_zero (hW T).norm_map (hW T).continuous
      ((isDoubleAction_entireAction hħ hW T).mem_exponentialSpan _ c) hK hd hWK
      fun x hx => Z.adjoint_isFormalAdjoint hd
        ⟨f, (LinearPMap.mem_adjoint_domain_iff _ _).2 h⟩ ⟨x, hx⟩⟩

/-- The operator of a function on the maximal domain is the adjoint of that of the conjugate
function on the entire vectors. -/
theorem inner_maximalSchwartzAction (T : NondegenerateTriangulation G p cusp ι) (c)
    (f : maximalSchwartzSpace hħ hW T) (x : entireVectors (W T)) :
    ⟪(maximalSchwartzAction hħ hW T c f : V T), x⟫_ℂ =
      ⟪(f : V T), entireAction hħ hW T (star c) x⟫_ℂ :=
  (exists_maximalAction (hW T).dense_entireVectors (entireAction hħ hW T)).choose_spec c f x

namespace ModuliRepresentation

/-- The Schwartz spaces are an invariant domain. -/
theorem isInvariantDomain (R : ModuliRepresentation hW) (hħ : ħ ≠ 0) :
    IsInvariantDomain hW (entireAction hħ hW) R.schwartzSpace R.action where
  isStar T := (R.isStarRepresentation T).inner_apply
  apply_entire T x := by
    have ha := isDoubleAction_entireAction hħ hW T
    refine ⟨R.entireVectors_le T x.2, fun c => ?_⟩
    have key : ∀ (A : QuantumFunctions G p cusp ι) (x : entireVectors (W T)),
        (R.action T (A ⊗ₜ 1) ⟨x, R.entireVectors_le T x.2⟩ : V T) =
          entireAction hħ hW T (A ⊗ₜ 1) x ∧
        (R.action T (1 ⊗ₜ A) ⟨x, R.entireVectors_le T x.2⟩ : V T) =
          entireAction hħ hW T (1 ⊗ₜ A) x := by
      intro A x
      obtain ⟨b, hb⟩ := A.exists_toFractionField_eq T
      obtain ⟨F, hF⟩ := x.2
      obtain ⟨hx, e1, e2⟩ := R.apply_entire T A b hb x F hF
      have hF' : extendedOrbit (W T) x = F := IsEntireOrbit.eq_extendedOrbit hF
      have hb' : inverseChart T A = inverseHom formalParameter T.1 b :=
        congrArg (inverseHom formalParameter T.1) (QuantumFunctions.chart_eq hb)
      refine ⟨e1.trans ((ha.apply_left A x).trans ?_).symm,
        e2.trans ((ha.apply_right A x).trans ?_).symm⟩
      · rw [hF', hb', laurentValue_eq]
        simp
      · rw [hF', hb', laurentValue_eq]
    induction c using TensorProduct.induction_on generalizing x with
    | zero => simp
    | tmul A B =>
      have hAB : A ⊗ₜ[ℤ] B = (A ⊗ₜ 1) * (1 ⊗ₜ B) := by simp
      rw [hAB, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ← (key A _).1]
      exact congrArg (fun y => (R.action T (A ⊗ₜ 1) y : V T)) (Subtype.ext (key B x).2)
    | add c d hc hd =>
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add,
        Submodule.coe_add, hc, hd]
  flip hR z hz := (R.flip hR ⟨z, hz⟩).1
  transport hT J hJ z hz := (R.transport hT J hJ ⟨z, hz⟩).1

/-- The Schwartz spaces lie in the maximal domains, and the functions act on them as there. -/
theorem exists_mem_maximalSchwartzSpace (R : ModuliRepresentation hW) (hħ : ħ ≠ 0)
    (T : NondegenerateTriangulation G p cusp ι) (f : R.schwartzSpace T) :
    ∃ hf : (f : V T) ∈ maximalSchwartzSpace hħ hW T,
      ∀ c, (maximalSchwartzAction hħ hW T c ⟨f, hf⟩ : V T) = R.action T c f := by
  have h := R.isInvariantDomain hħ
  have hD := (hW T).dense_entireVectors
  have key : ∀ c (w : entireVectors (W T)),
      ⟪(R.action T c f : V T), w⟫_ℂ = ⟪(f : V T), entireAction hħ hW T (star c) w⟫_ℂ := by
    intro c w
    obtain ⟨hw, e⟩ := h.apply_entire T w
    rw [← e]
    exact h.isStar T c f ⟨w, hw⟩
  refine ⟨(mem_maximalDomain_iff hD).2 fun c => ⟨R.action T (star c) f, fun w => ?_⟩, fun c =>
    hD.eq_of_inner_left ℂ fun w hw => ?_⟩
  · rw [key, star_star]
  · exact (inner_maximalSchwartzAction T c _ ⟨w, hw⟩).trans (key c ⟨w, hw⟩).symm

/-- If conjugate functions have adjoint operators on the maximal domain, then it carries a
∗-representation. -/
theorem isStarRepresentation_maximalSchwartzAction (R : ModuliRepresentation hW) {hħ : ħ ≠ 0}
    {T : NondegenerateTriangulation G p cusp ι} (hs : IsStar (maximalSchwartzAction hħ hW T)) :
    IsStarRepresentation (maximalSchwartzSpace hħ hW T) (maximalSchwartzAction hħ hW T) := by
  have hle := R.exists_mem_maximalSchwartzSpace hħ T
  have hD := (hW T).dense_entireVectors
  refine ⟨hD.mono fun x hx => (hle ⟨x, R.entireVectors_le T hx⟩).1, hs, fun x hx => ?_⟩
  refine (mem_maximalDomain_iff hD).2 fun A => ?_
  obtain ⟨y, hy⟩ := exists_mem_closedGraph ((Submodule.mem_iInf _).1 hx (star A))
  refine ⟨y, fun w => ?_⟩
  obtain ⟨hw, e⟩ := (R.isInvariantDomain hħ).apply_entire T w
  obtain ⟨hw', e'⟩ := hle ⟨w, hw⟩
  exact (hs.inner_eq hy ⟨w, hw'⟩).trans (by rw [star_star, e', e])

/-- **The Schwartz spaces are the maximal domains exactly if the functions have a ∗-representation
there.** -/
theorem schwartzSpace_eq_iff (R : ModuliRepresentation hW) (hħ : 0 < ħ)
    (hin : ∀ (A : IdealTriangulation G p cusp ι) i, A.IsInnerEdge i) :
    R.schwartzSpace = maximalSchwartzSpace hħ.ne' hW ↔ ∀ T,
      IsStarRepresentation (maximalSchwartzSpace hħ.ne' hW T)
        (maximalSchwartzAction hħ.ne' hW T) := by
  have h := R.isInvariantDomain hħ.ne'
  have ha := isDoubleAction_entireAction hħ.ne' hW
  have hle := R.exists_mem_maximalSchwartzSpace hħ.ne'
  constructor
  · refine fun heq T => R.isStarRepresentation_maximalSchwartzAction fun c x y => ?_
    have hx : (x : V T) ∈ R.schwartzSpace T := (congrFun heq T).ge x.2
    have hy : (y : V T) ∈ R.schwartzSpace T := (congrFun heq T).ge y.2
    exact (congrArg (⟪·, (y : V T)⟫_ℂ) ((hle T ⟨x, hx⟩).2 c)).trans
      ((h.isStar T c ⟨x, hx⟩ ⟨y, hy⟩).trans
        (congrArg (⟪(x : V T), ·⟫_ℂ) ((hle T ⟨y, hy⟩).2 (star c))).symm)
  · intro hs
    have hmap : ∀ {T T'} (U : V T ≃ₗᵢ[ℂ] V T')
        {f : QuantumFunctions G p cusp ι ⊗[ℤ] QuantumFunctions G p cusp ι →
          QuantumFunctions G p cusp ι ⊗[ℤ] QuantumFunctions G p cusp ι} (_ : Function.Surjective f)
        (_ : ∀ w ∈ R.schwartzSpace T', U.symm w ∈ R.schwartzSpace T)
        (_ : ∀ (y : R.schwartzSpace T), ∃ hy : U y ∈ R.schwartzSpace T',
          ∀ c, (R.action T' (f c) ⟨U y, hy⟩ : V T') = U (R.action T c y)),
        ∀ z ∈ maximalSchwartzSpace hħ.ne' hW T, U z ∈ maximalSchwartzSpace hħ.ne' hW T' := by
      intro T T' U f hf hU hU' z hz
      refine (mem_maximalDomain_iff (hW T').dense_entireVectors).2 fun A => ?_
      obtain ⟨c, rfl⟩ := hf A
      refine ⟨U (maximalSchwartzAction hħ.ne' hW T (star c) ⟨z, hz⟩), fun w => ?_⟩
      obtain ⟨hw, e⟩ := h.apply_entire T' w
      obtain ⟨hy, e'⟩ := hU' ⟨U.symm w, hU w hw⟩
      obtain ⟨hy', e''⟩ := hle T ⟨U.symm w, hU w hw⟩
      have hw' : (⟨U (U.symm w), hy⟩ : R.schwartzSpace T') = ⟨w, hw⟩ :=
        Subtype.ext (U.apply_symm_apply _)
      rw [← e, ← hw', e', ← e'', U.inner_map_map]
      conv_lhs => rw [← U.apply_symm_apply (w : V T'), U.inner_map_map]
      exact ((hs T).inner_apply (star c) ⟨z, hz⟩ ⟨U.symm w, hy'⟩).trans (by rw [star_star])
    refine (R.maximal hs ⟨?_, ?_⟩ hle).symm
    · intro w T T' Z hZ z hz
      obtain ⟨U, hU⟩ := hZ.exists_linearIsometryEquiv hħ
      obtain ⟨v, Y, hY⟩ := hZ.exists_symm hħ.ne'
      obtain ⟨ζ, hζ⟩ := (IsFlipChainOperator.refl T').exists_eq_smul hħ hin (hY.comp hZ)
      refine hU z ▸ hmap U Function.surjective_id (fun x hx => ?_) (fun y => ?_) z hz
      · have h1 : Y x = (ζ : ℂ) • U.symm x := by
          have := DFunLike.congr_fun hζ (U.symm x)
          rwa [ContinuousLinearMap.comp_apply, hU, U.apply_symm_apply] at this
        exact (Submodule.smul_mem_iff _ ζ.coe_ne_zero).1 (h1 ▸ h.flip hY x hx)
      · exact ⟨hU y ▸ h.flip hZ y y.2, fun c => by
          simpa only [hU, id] using h.apply_flip hħ hin ha hZ y c⟩
    · intro T T' σ Φ hT' J hJ z hz
      obtain ⟨f, hf, hfJ, -⟩ := h.exists_apply_transport hħ hin ha hT' hJ
      refine hmap J hf (fun x hx => ?_) (fun y => ⟨_, hfJ y⟩) z hz
      refine h.transport (σ := σ⁻¹) (Φ := Φ⁻¹) ?_ (J := J.symm) (fun i t x => ?_) x hx
      · rw [hT']
        change _ = (Φ⁻¹ • (Φ • T.1).reindex σ).reindex σ⁻¹
        rw [smul_reindex, inv_smul_smul, reindex_reindex, mul_inv_cancel, reindex_one]
      · have := hJ (σ⁻¹ i) t (J.symm x)
        rw [J.apply_symm_apply, show σ (σ⁻¹ i) = i from σ.apply_symm_apply i] at this
        rw [← this, J.symm_apply_apply]

end ModuliRepresentation

end Published5
