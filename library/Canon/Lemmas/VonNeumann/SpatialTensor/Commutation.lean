import Canon.Lemmas.VonNeumann.SpatialTensor.Algebra
import Canon.Lemmas.VonNeumann.SpatialTensor.RealSubspace

/-!
# The commutation theorem for spatial tensor products

`(M ⊗̄ N)' = M' ⊗̄ N'`. The proof of Rieffel and van Daele gives it for algebras with cyclic
vectors; compression by intertwiners from cyclic representations gives the general case.

## Main results

* `VonNeumannAlgebra.commutant_le_of_dense_realSubspaces`: the criterion with a cyclic vector.
* `VonNeumannAlgebra.commutant_spatialTensor_of_cyclic`: the cyclic case.
* `VonNeumannAlgebra.commutant_spatialTensor`: the commutation theorem.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

section criterion

attribute [local instance] InnerProductSpace.complexToReal

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- Two commuting algebras exhaust each other's commutant when the self-adjoint parts applied to a
cyclic vector have, the second one multiplied by `i`, dense real span. -/
theorem commutant_le_of_dense_realSubspaces {A B : VonNeumannAlgebra X} {Ω : X}
    (hBA : B ≤ A.commutant)
    (hd : Dense ((fun x : X →L[ℂ] X => x Ω) '' (A : Set (X →L[ℂ] X))))
    (h0 : ∀ v : X, (∀ a ∈ A, IsSelfAdjoint a → (⟪a Ω, v⟫_ℂ).re = 0) →
      (∀ b ∈ B, IsSelfAdjoint b → (⟪b Ω, v⟫_ℂ).im = 0) → v = 0) :
    A.commutant ≤ B := by
  let W₀ : Submodule ℝ X :=
    { carrier := {v | ∃ b ∈ B, IsSelfAdjoint b ∧ b Ω = v}
      add_mem' := by
        rintro _ _ ⟨b, hb, hbs, rfl⟩ ⟨b', hb', hbs', rfl⟩
        exact ⟨b + b', add_mem hb hb', hbs.add hbs', add_apply _ _ _⟩
      zero_mem' := ⟨0, zero_mem B, .zero _, zero_apply _⟩
      smul_mem' := by
        rintro r _ ⟨b, hb, hbs, rfl⟩
        refine ⟨(r : ℂ) • b, B.toStarSubalgebra.smul_mem hb _,
          (show IsSelfAdjoint (r : ℂ) from Complex.conj_ofReal r).smul hbs, ?_⟩
        rw [smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)]
        rfl }
  set W := W₀.topologicalClosure
  have : CompleteSpace W := W₀.isClosed_topologicalClosure.completeSpace_coe
  have hx : ∀ x ∈ A.commutant, IsSelfAdjoint x → x Ω ∈ W := by
    intro x hx hxs
    set z := x Ω - W.starProjection (x Ω) with hzdef
    have hz : ∀ w ∈ W, ⟪w, z⟫_ℝ = 0 := fun w hw => by
      rw [real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero (x Ω) w hw
    have hre : ∀ b ∈ B, IsSelfAdjoint b → (⟪b Ω, z⟫_ℂ).re = 0 := fun b hb hbs => by
      have := hz _ (W₀.le_topologicalClosure ⟨b, hb, hbs, rfl⟩)
      rwa [real_inner_eq_re_inner ℂ] at this
    have himA : ∀ a ∈ A, IsSelfAdjoint a → (⟪a Ω, z⟫_ℂ).im = 0 := by
      intro a ha has
      have hmem : z ∈ A.realDual Ω := by
        refine sub_mem (apply_mem_realDual hx hxs) ?_
        exact (show W ≤ A.realDual Ω from W₀.topologicalClosure_minimal
          (by rintro _ ⟨b, hb, hbs, rfl⟩; exact apply_mem_realDual (hBA hb) hbs)
          (isClosed_realDual A Ω)) (Submodule.starProjection_apply_mem _ _)
      exact hmem a ha has
    have hz0 : Complex.I • z = 0 := h0 _
      (fun a ha has => by simp [inner_smul_right, himA a ha has])
      (fun b hb hbs => by simp [inner_smul_right, hre b hb hbs])
    have hz1 : z = 0 := (smul_eq_zero.1 hz0).resolve_left Complex.I_ne_zero
    rw [sub_eq_zero.1 hz1]
    exact Submodule.starProjection_apply_mem _ _
  have hsa : ∀ x ∈ A.commutant, IsSelfAdjoint x → x ∈ B := by
    intro x hxA hxs
    rw [← commutant_commutant B, mem_commutant_iff]
    intro c hc
    have hsw : ∀ a : X →L[ℂ] X, a ∈ A → ∀ y ∈ A.commutant, ∀ u, a (y u) = y (a u) :=
      fun a ha y hy u => congrArg (fun T : X →L[ℂ] X => T u) (mem_commutant_iff.1 hy a ha)
    have key : ∀ a ∈ A, ∀ a' ∈ A, ⟪a Ω, x (c (a' Ω))⟫_ℂ = ⟪a Ω, c (x (a' Ω))⟫_ℂ := by
      intro a ha a' ha'
      have hG : Set.EqOn (fun y => ⟪a y, c (a' Ω)⟫_ℂ) (fun y => ⟪a Ω, c (a' y)⟫_ℂ) W₀ := by
        rintro _ ⟨b, hb, hbs, rfl⟩
        show ⟪a (b Ω), c (a' Ω)⟫_ℂ = ⟪a Ω, c (a' (b Ω))⟫_ℂ
        have hcb : c (b (a' Ω)) = b (c (a' Ω)) :=
          (congrArg (fun T : X →L[ℂ] X => T (a' Ω)) (mem_commutant_iff.1 hc b hb)).symm
        rw [hsw a ha b (hBA hb), hsw a' ha' b (hBA hb), hcb,
          ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          hbs.star_eq]
      have := hG.closure (by fun_prop) (by fun_prop) (hx x hxA hxs)
      simp only at this
      rw [hsw a ha x hxA, hsw a' ha' x hxA, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, hxs.star_eq] at this
      exact this
    refine ContinuousLinearMap.ext fun u => ext_inner_left ℂ fun w => ?_
    simp only [mul_apply_eq_comp]
    refine congrFun (Continuous.ext_on hd (f := fun u => ⟪w, c (x u)⟫_ℂ)
      (g := fun u => ⟪w, x (c u)⟫_ℂ) (by fun_prop) (by fun_prop) ?_) u
    rintro _ ⟨a', ha', rfl⟩
    refine congrFun (Continuous.ext_on hd (f := fun w => ⟪w, c (x (a' Ω))⟫_ℂ)
      (g := fun w => ⟪w, x (c (a' Ω))⟫_ℂ) (by fun_prop) (by fun_prop) ?_) w
    rintro _ ⟨a, ha, rfl⟩
    exact (key a ha a' ha').symm
  intro x hxA
  rw [← realPart_add_I_smul_imaginaryPart x]
  refine add_mem (hsa _ ?_ (realPart x).2)
    (B.toStarSubalgebra.smul_mem (hsa _ ?_ (imaginaryPart x).2) _)
  · rw [realPart_apply_coe, ← Complex.coe_smul]
    exact A.commutant.toStarSubalgebra.smul_mem (add_mem hxA (star_mem hxA)) _
  · rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact A.commutant.toStarSubalgebra.smul_mem
      (A.commutant.toStarSubalgebra.smul_mem (sub_mem hxA (star_mem hxA)) _) _

end criterion

open HilbertTensor

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The tensor product of cyclic vectors is cyclic for the spatial tensor product. -/
theorem dense_apply_tensorVector {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {Ω : H}
    {Ω' : K} (hd : Dense ((fun x : H →L[ℂ] H => x Ω) '' (M : Set (H →L[ℂ] H))))
    (hd' : Dense ((fun y : K →L[ℂ] K => y Ω') '' (N : Set (K →L[ℂ] K)))) :
    Dense ((fun T : HilbertTensor H K →L[ℂ] _ => T (tensorVector Ω Ω')) ''
      (spatialTensor M N : Set (HilbertTensor H K →L[ℂ] HilbertTensor H K))) := by
  refine (dense_span_of_dense (hd.mono Submodule.subset_span)
    (hd'.mono Submodule.subset_span)).mono ?_
  refine Submodule.span_le (p := Bicommutant.orbit (spatialTensor M N).toStarSubalgebra
    (tensorVector Ω Ω')).2 ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  exact ⟨map x y, map_mem_spatialTensor hx hy, map_tensorVector x y Ω Ω'⟩

/-- The commutation theorem for algebras with cyclic vectors. -/
theorem commutant_spatialTensor_of_cyclic {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {Ω : H} {Ω' : K} (hd : Dense ((fun x : H →L[ℂ] H => x Ω) '' (M : Set (H →L[ℂ] H))))
    (hd' : Dense ((fun y : K →L[ℂ] K => y Ω') '' (N : Set (K →L[ℂ] K)))) :
    (spatialTensor M N).commutant = spatialTensor M.commutant N.commutant := by
  refine le_antisymm (commutant_le_of_dense_realSubspaces (spatialTensor_commutant_le M N)
    (dense_apply_tensorVector hd hd') fun v hA hB => ?_) (spatialTensor_commutant_le M N)
  refine eq_zero_of_inner_tensorVector hd hd' (fun a ha has a' ha' has' => ?_)
    fun b hb hbs b' hb' hbs' => ?_
  · rw [← map_tensorVector a a']
    exact hA _ (map_mem_spatialTensor ha ha') (by
      rw [IsSelfAdjoint, star_map, has.star_eq, has'.star_eq])
  · rw [← map_tensorVector b b']
    exact hB _ (map_mem_spatialTensor hb hb') (by
      rw [IsSelfAdjoint, star_map, hbs.star_eq, hbs'.star_eq])

/-- An operator that commutes with the `x ⊗ 1` of a set stable under adjoints commutes with those
of the algebra generated by the set. -/
theorem commute_leftAmp_of_generated {S : Set (H →L[ℂ] H)} (hS : ∀ s ∈ S, star s ∈ S)
    {X : HilbertTensor H K →L[ℂ] HilbertTensor H K}
    (hX : ∀ s ∈ S, leftAmp s * X = X * leftAmp s) {x : H →L[ℂ] H} (hx : x ∈ generated S) :
    leftAmp x * X = X * leftAmp x := by
  let e : K → K → (H →L[ℂ] H) := fun v w =>
    ContinuousLinearMap.adjoint (tensorCLM.flip v) ∘L X ∘L tensorCLM.flip w
  have hl : ∀ (z : H →L[ℂ] H) u v w u', ⟪tensorVector u v,
        ((leftAmp z : HilbertTensor H K →L[ℂ] _) * X) (tensorVector u' w)⟫_ℂ =
      ⟪u, (z * e v w) u'⟫_ℂ := by
    intro z u v w u'
    simp only [mul_apply_eq_comp, e, ContinuousLinearMap.comp_apply]
    rw [leftAmp_eq_map, ← ContinuousLinearMap.adjoint_inner_left, adjoint_map, map_tensorVector,
      ← ContinuousLinearMap.adjoint_inner_left z, ContinuousLinearMap.adjoint_inner_right]
    simp [ContinuousLinearMap.adjoint_one]
  have hr : ∀ (z : H →L[ℂ] H) u v w u', ⟪tensorVector u v,
        (X * (leftAmp z : HilbertTensor H K →L[ℂ] _)) (tensorVector u' w)⟫_ℂ =
      ⟪u, (e v w * z) u'⟫_ℂ := by
    intro z u v w u'
    simp [e, ContinuousLinearMap.adjoint_inner_right]
  have hc : ∀ v w, e v w * x = x * e v w := by
    intro v w
    refine ((StarSubalgebra.mem_centralizer_iff ℂ).1 hx (e v w) ?_).1
    have h : ∀ s ∈ S, s * e v w = e v w * s := fun s hs =>
      ContinuousLinearMap.ext fun u' => ext_inner_left ℂ fun u => by
        rw [← hl, ← hr, hX s hs]
    exact (StarSubalgebra.mem_centralizer_iff ℂ).2 fun s hs => ⟨h s hs, h _ (hS s hs)⟩
  refine HilbertTensor.ext fun u' w => ext_inner_left ℂ fun z => ?_
  refine congrFun (Continuous.ext_on dense_span
    (f := fun z => ⟪z, ((leftAmp x : HilbertTensor H K →L[ℂ] _) * X) (tensorVector u' w)⟫_ℂ)
    (g := fun z => ⟪z, (X * (leftAmp x : HilbertTensor H K →L[ℂ] _)) (tensorVector u' w)⟫_ℂ)
    (by fun_prop) (by fun_prop)
    fun q hq => ?_) z
  induction hq using Submodule.span_induction with
  | mem q hq => obtain ⟨p, rfl⟩ := hq; simp only [hl, hr, hc]
  | zero => simp
  | add a b _ _ ha hb => simp only [inner_add_left, ha, hb]
  | smul c a _ ha => simp only [inner_smul_left, ha]

/-- An operator that commutes with the `1 ⊗ y` of a set stable under adjoints commutes with those
of the algebra generated by the set. -/
theorem commute_rightAmp_of_generated {S : Set (K →L[ℂ] K)} (hS : ∀ s ∈ S, star s ∈ S)
    {X : HilbertTensor H K →L[ℂ] HilbertTensor H K}
    (hX : ∀ s ∈ S, rightAmp s * X = X * rightAmp s) {y : K →L[ℂ] K} (hy : y ∈ generated S) :
    rightAmp y * X = X * rightAmp y := by
  have hrl : ∀ z : K →L[ℂ] K,
      (comm H K).conjStarAlgEquiv (rightAmp z) = leftAmp z := fun z => by
    rw [rightAmp_eq_map, leftAmp_eq_map, conj_comm_map]
  have := commute_leftAmp_of_generated hS (X := (comm H K).conjStarAlgEquiv X) (fun s hs => by
    rw [← hrl, ← map_mul, ← map_mul, hX s hs]) hy
  rw [← hrl, ← map_mul, ← map_mul] at this
  exact EquivLike.injective (comm H K).conjStarAlgEquiv this

/-- The adjoint of an intertwiner intertwines backwards. -/
theorem adjoint_intertwine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (P : E →L[ℂ] H) (r : E →L[ℂ] E) (s : H →L[ℂ] H)
    (h : P ∘L r = star s ∘L P) :
    ContinuousLinearMap.adjoint P ∘L s = star r ∘L ContinuousLinearMap.adjoint P := by
  have h' := congrArg ContinuousLinearMap.adjoint h
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint (star s),
    star_star] at h'
  exact h'.symm

/-- A cyclic representation with two intertwiners into `H` whose images of the cyclic vector
are two given vectors. -/
theorem exists_cyclic_pair (M : VonNeumannAlgebra H) (ξ₁ ξ₂ : H) :
    ∃ (E : Submodule ℂ (PiLp 2 fun _ : Fin 2 => H)) (_ : CompleteSpace E) (S : Set (E →L[ℂ] E))
      (Ω : E) (p : Fin 2 → (E →L[ℂ] H)),
      p 0 Ω = ξ₁ ∧ p 1 Ω = ξ₂ ∧ (∀ s ∈ S, star s ∈ S) ∧
      Dense ((fun x : E →L[ℂ] E => x Ω) '' (generated S : Set (E →L[ℂ] E))) ∧
      (∀ a ∈ M, ∃ s ∈ S, ∀ i, p i ∘L s = a ∘L p i ∧
        ContinuousLinearMap.adjoint (p i) ∘L a = s ∘L ContinuousLinearMap.adjoint (p i)) ∧
      ∀ s ∈ S, ∃ a ∈ M, ∀ i, p i ∘L s = a ∘L p i ∧
        ContinuousLinearMap.adjoint (p i) ∘L a = s ∘L ContinuousLinearMap.adjoint (p i) := by
  let A := M.toStarSubalgebra.map (Bicommutant.ampHom (Fin 2))
  let ξ : PiLp 2 (fun _ : Fin 2 => H) := WithLp.toLp 2 ![ξ₁, ξ₂]
  let E := Bicommutant.orbitClosure A ξ
  have hE : CompleteSpace E := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let p : Fin 2 → (E →L[ℂ] H) := fun i =>
    (PiLp.proj 2 (fun _ : Fin 2 => H) i : PiLp 2 (fun _ : Fin 2 => H) →L[ℂ] H) ∘L E.subtypeL
  let res : M.toStarSubalgebra → (E →L[ℂ] E) := fun a =>
    ((Bicommutant.amp (Fin 2) (a : H →L[ℂ] H)) ∘L E.subtypeL).codRestrict E fun u =>
      Bicommutant.map_mem_orbitClosure A ξ ⟨(a : H →L[ℂ] H), a.2, rfl⟩ u.2
  have hres : ∀ a i, p i ∘L res a = (a : H →L[ℂ] H) ∘L p i := fun a i =>
    ContinuousLinearMap.ext fun u => Bicommutant.amp_apply (Fin 2) _ _ i
  have hstar : ∀ a, star (res a) = res (star a) := by
    intro a
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u w => ?_).symm
    show ⟪Bicommutant.amp (Fin 2) (star (a : H →L[ℂ] H)) (u : PiLp 2 _), (w : PiLp 2 _)⟫_ℂ =
      ⟪(u : PiLp 2 _), Bicommutant.amp (Fin 2) (a : H →L[ℂ] H) (w : PiLp 2 _)⟫_ℂ
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Bicommutant.amp_apply, Bicommutant.amp_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  have hres' : ∀ (a : M.toStarSubalgebra) i, ContinuousLinearMap.adjoint (p i) ∘L (a : H →L[ℂ] H) =
      res a ∘L ContinuousLinearMap.adjoint (p i) := fun a i => by
    have h := adjoint_intertwine (p i) (res (star a)) (a : H →L[ℂ] H) (hres (star a) i)
    rwa [hstar, star_star] at h
  set Ω : E := ⟨ξ, Bicommutant.self_mem_orbitClosure A ξ⟩
  have hp : ∀ i, p i Ω = ![ξ₁, ξ₂] i := fun i => rfl
  have hMS : ∀ a ∈ M, ∃ s ∈ Set.range res, ∀ i, p i ∘L s = a ∘L p i ∧
      ContinuousLinearMap.adjoint (p i) ∘L a = s ∘L ContinuousLinearMap.adjoint (p i) :=
    fun a ha => ⟨res ⟨a, ha⟩, Set.mem_range_self _,
      fun i => ⟨hres ⟨a, ha⟩ i, hres' ⟨a, ha⟩ i⟩⟩
  refine ⟨E, hE, Set.range res, Ω, p, hp 0, hp 1, ?_, ?_, hMS, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨star a, (hstar a).symm⟩
  · intro u
    have hu : (u : PiLp 2 (fun _ : Fin 2 => H)) ∈ closure (Bicommutant.orbit A ξ : Set _) := u.2
    rw [closure_subtype]
    refine closure_mono ?_ hu
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨⟨_, Bicommutant.apply_mem_orbitClosure A ξ ⟨a, ha, rfl⟩⟩,
      ⟨res ⟨a, ha⟩, subset_generated _ ⟨_, rfl⟩, rfl⟩, rfl⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨a, a.2, fun i => ⟨hres a i, hres' a i⟩⟩

/-- An operator killed by `P P*` on the left is killed by `P*`. -/
theorem adjoint_comp_eq_zero {E G L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] (P : E →L[ℂ] G) (A : L →L[ℂ] G)
    (h : P ∘L (ContinuousLinearMap.adjoint P ∘L A) = 0) :
    ContinuousLinearMap.adjoint P ∘L A = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : ⟪ContinuousLinearMap.adjoint P (A v), ContinuousLinearMap.adjoint P (A v)⟫_ℂ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_left,
      show P (ContinuousLinearMap.adjoint P (A v)) = 0 from
        congrArg (fun R : L →L[ℂ] G => R v) h, inner_zero_right]
  simpa using inner_self_eq_zero.1 h1

/-- An operator of a spatial tensor product is approximated on two vectors by combinations of
tensor products of operators; identities linear and continuous in those two values pass to it. -/
theorem spatialTensor_apply_eq {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {M : VonNeumannAlgebra E} {N : VonNeumannAlgebra F}
    (φ ψ : HilbertTensor E F →L[ℂ] G) (v w : HilbertTensor E F)
    (h : ∀ a ∈ M, ∀ b ∈ N, φ (map a b v) = ψ (map a b w))
    {X : HilbertTensor E F →L[ℂ] HilbertTensor E F} (hX : X ∈ spatialTensor M N) :
    φ (X v) = ψ (X w) := by
  set P : Set (HilbertTensor E F →L[ℂ] HilbertTensor E F) :=
    {Z | ∃ a ∈ M, ∃ b ∈ N, map a b = Z}
  have hmul : ∀ {A B}, A ∈ Submodule.span ℂ P → B ∈ Submodule.span ℂ P →
      A * B ∈ Submodule.span ℂ P := by
    intro A B hA hB
    induction hA, hB using Submodule.span_induction₂ with
    | mem_mem A B hA hB =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hA
      obtain ⟨a', ha', b', hb', rfl⟩ := hB
      rw [← HilbertTensor.map_mul]
      exact Submodule.subset_span ⟨_, mul_mem ha ha', _, mul_mem hb hb', rfl⟩
    | zero_left B => simp
    | zero_right A => simp
    | add_left A B C _ _ _ hA hB => rw [add_mul]; exact add_mem hA hB
    | add_right A B C _ _ _ hA hB => rw [mul_add]; exact add_mem hA hB
    | smul_left c A B _ _ hA => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hA
    | smul_right c A B _ _ hA => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hA
  have h1 : (1 : HilbertTensor E F →L[ℂ] HilbertTensor E F) ∈ Submodule.span ℂ P :=
    Submodule.subset_span (show (1 : HilbertTensor E F →L[ℂ] HilbertTensor E F) ∈ P from
      ⟨1, one_mem M, 1, one_mem N, HilbertTensor.map_one⟩)
  let D : StarSubalgebra ℂ (HilbertTensor E F →L[ℂ] HilbertTensor E F) :=
    { carrier := (Submodule.span ℂ P : Set _)
      mul_mem' := hmul
      one_mem' := h1
      zero_mem' := zero_mem _
      add_mem' := fun hA hB => add_mem hA hB
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ c h1
      star_mem' := fun {A} hA => by
        induction hA using Submodule.span_induction with
        | mem A hA =>
          obtain ⟨a, ha, b, hb, rfl⟩ := hA
          rw [star_map]
          exact Submodule.subset_span ⟨_, star_mem ha, _, star_mem hb, rfl⟩
        | zero => simp
        | add A B _ _ hA hB => rw [star_add]; exact add_mem hA hB
        | smul c A _ hA => rw [star_smul]; exact Submodule.smul_mem _ _ hA }
  have hXD : X ∈ Set.centralizer (Set.centralizer (D : Set _)) := fun Z hZ => by
    refine ((StarSubalgebra.mem_centralizer_iff ℂ).1 hX Z ?_).1
    refine (StarSubalgebra.mem_centralizer_iff ℂ).2 fun g hg => ?_
    have hgD : g ∈ D := by
      obtain ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ := hg
      · exact Submodule.subset_span ⟨x, hx, 1, one_mem N, (leftAmp_eq_map x).symm⟩
      · exact Submodule.subset_span ⟨1, one_mem M, y, hy, (rightAmp_eq_map y).symm⟩
    exact ⟨hZ g hgD, hZ _ (star_mem hgD)⟩
  have hlin : ∀ d ∈ Submodule.span ℂ P, φ (d v) = ψ (d w) := by
    intro d hd
    induction hd using Submodule.span_induction with
    | mem Z hZ => obtain ⟨a, ha, b, hb, rfl⟩ := hZ; exact h a ha b hb
    | zero => simp
    | add A B _ _ hA hB => simp [hA, hB]
    | smul c A _ hA => simp [hA]
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨d, hd, hlt⟩ := Bicommutant.exists_forall_norm_apply_sub_lt (Fin 2) D hXD ![v, w]
    (ε := ε / (‖φ‖ + ‖ψ‖ + 1)) (by positivity)
  have heq : φ (d v) = ψ (d w) := hlin d hd
  have hv : ‖X v - d v‖ < ε / (‖φ‖ + ‖ψ‖ + 1) := hlt 0
  have hw : ‖X w - d w‖ < ε / (‖φ‖ + ‖ψ‖ + 1) := hlt 1
  rw [dist_eq_norm]
  calc ‖φ (X v) - ψ (X w)‖ = ‖φ (X v - d v) - ψ (X w - d w)‖ := by
        rw [map_sub, map_sub, heq]; congr 1; abel
    _ ≤ ‖φ‖ * ‖X v - d v‖ + ‖ψ‖ * ‖X w - d w‖ :=
        (norm_sub_le _ _).trans (add_le_add (φ.le_opNorm _) (ψ.le_opNorm _))
    _ ≤ (‖φ‖ + ‖ψ‖ + 1) * (ε / (‖φ‖ + ‖ψ‖ + 1)) := by
        nlinarith [norm_nonneg φ, norm_nonneg ψ, norm_nonneg (X v - d v), norm_nonneg (X w - d w),
          hv.le, hw.le]
    _ = ε := by field_simp

section intertwiners

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace E] [CompleteSpace F] in
/-- An intertwiner on the first factor gives one for the amplifications. -/
theorem map_comp_leftAmp {p : E →L[ℂ] H} {q : F →L[ℂ] K} {s : E →L[ℂ] E} {a : H →L[ℂ] H}
    (h : p ∘L s = a ∘L p) : map p q ∘L leftAmp s = leftAmp a ∘L map p q :=
  HilbertTensor.ext fun u v => by
    simp only [ContinuousLinearMap.comp_apply, leftAmp_tensorVector, map_tensorVector,
      show p (s u) = a (p u) from congrArg (fun T : E →L[ℂ] H => T u) h]

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace E] [CompleteSpace F] in
/-- An intertwiner on the second factor gives one for the amplifications. -/
theorem map_comp_rightAmp {p : E →L[ℂ] H} {q : F →L[ℂ] K} {s : F →L[ℂ] F} {a : K →L[ℂ] K}
    (h : q ∘L s = a ∘L q) : map p q ∘L rightAmp s = rightAmp a ∘L map p q :=
  HilbertTensor.ext fun u v => by
    simp only [ContinuousLinearMap.comp_apply, rightAmp_tensorVector, map_tensorVector,
      show q (s v) = a (q v) from congrArg (fun T : F →L[ℂ] K => T v) h]

/-- The general step of the commutation theorem: cyclic representations with intertwiners into
`H` and `K` carry the cyclic case to the images of the cyclic vector. -/
theorem inner_commutator_eq_zero {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {T Y : HilbertTensor H K →L[ℂ] HilbertTensor H K} (hT : T ∈ (spatialTensor M N).commutant)
    (hY : Y ∈ (spatialTensor M.commutant N.commutant).commutant)
    {S : Set (E →L[ℂ] E)} {R : Set (F →L[ℂ] F)} {Ω : E} {Ω' : F}
    (p : Fin 2 → (E →L[ℂ] H)) (q : Fin 2 → (F →L[ℂ] K))
    (hSs : ∀ s ∈ S, star s ∈ S)
    (hSd : Dense ((fun x : E →L[ℂ] E => x Ω) '' (generated S : Set (E →L[ℂ] E))))
    (hMS : ∀ a ∈ M, ∃ s ∈ S, ∀ i, p i ∘L s = a ∘L p i ∧
      ContinuousLinearMap.adjoint (p i) ∘L a = s ∘L ContinuousLinearMap.adjoint (p i))
    (hSM : ∀ s ∈ S, ∃ a ∈ M, ∀ i, p i ∘L s = a ∘L p i ∧
      ContinuousLinearMap.adjoint (p i) ∘L a = s ∘L ContinuousLinearMap.adjoint (p i))
    (hRs : ∀ s ∈ R, star s ∈ R)
    (hRd : Dense ((fun x : F →L[ℂ] F => x Ω') '' (generated R : Set (F →L[ℂ] F))))
    (hNR : ∀ a ∈ N, ∃ s ∈ R, ∀ i, q i ∘L s = a ∘L q i ∧
      ContinuousLinearMap.adjoint (q i) ∘L a = s ∘L ContinuousLinearMap.adjoint (q i))
    (hRN : ∀ s ∈ R, ∃ a ∈ N, ∀ i, q i ∘L s = a ∘L q i ∧
      ContinuousLinearMap.adjoint (q i) ∘L a = s ∘L ContinuousLinearMap.adjoint (q i)) :
    ⟪tensorVector (p 0 Ω) (q 0 Ω'), (Y * T - T * Y) (tensorVector (p 1 Ω) (q 1 Ω'))⟫_ℂ = 0 := by
  obtain ⟨hTl, hTr⟩ := mem_commutant_spatialTensor_iff.1 hT
  set P : Fin 2 → (HilbertTensor E F →L[ℂ] HilbertTensor H K) := fun i => map (p i) (q i) with hP
  have hPadj : ∀ i, ContinuousLinearMap.adjoint (P i) =
      map (ContinuousLinearMap.adjoint (p i)) (ContinuousLinearMap.adjoint (q i)) :=
    fun i => adjoint_map _ _
  set X := ContinuousLinearMap.adjoint (P 0) ∘L T ∘L P 1 with hX
  -- `X` commutes with the generators
  have hXl : ∀ s ∈ S, leftAmp s * X = X * leftAmp s := by
    intro s hs
    obtain ⟨a, ha, hsa⟩ := hSM s hs
    have h1 : leftAmp s ∘L ContinuousLinearMap.adjoint (P 0) =
        ContinuousLinearMap.adjoint (P 0) ∘L leftAmp a := by
      rw [hPadj]
      exact (map_comp_leftAmp (hsa 0).2).symm
    have h2 : P 1 ∘L leftAmp s = leftAmp a ∘L P 1 := map_comp_leftAmp (hsa 1).1
    have h3 : leftAmp a ∘L T = T ∘L leftAmp a := hTl a ha
    simp only [hX, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, h2]
    rw [← ContinuousLinearMap.comp_assoc, h1, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (leftAmp a) T, h3, ContinuousLinearMap.comp_assoc]
  have hXr : ∀ s ∈ R, rightAmp s * X = X * rightAmp s := by
    intro s hs
    obtain ⟨a, ha, hsa⟩ := hRN s hs
    have h1 : rightAmp s ∘L ContinuousLinearMap.adjoint (P 0) =
        ContinuousLinearMap.adjoint (P 0) ∘L rightAmp a := by
      rw [hPadj]
      exact (map_comp_rightAmp (hsa 0).2).symm
    have h2 : P 1 ∘L rightAmp s = rightAmp a ∘L P 1 := map_comp_rightAmp (hsa 1).1
    have h3 : rightAmp a ∘L T = T ∘L rightAmp a := hTr a ha
    simp only [hX, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, h2]
    rw [← ContinuousLinearMap.comp_assoc, h1, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (rightAmp a) T, h3, ContinuousLinearMap.comp_assoc]
  have hXmem : X ∈ spatialTensor (generated S).commutant (generated R).commutant := by
    rw [← commutant_spatialTensor_of_cyclic hSd hRd, mem_commutant_spatialTensor_iff]
    exact ⟨fun x hx => commute_leftAmp_of_generated hSs hXl hx,
      fun y hy => commute_rightAmp_of_generated hRs hXr hy⟩
  -- compressions of the commutants land in the commutants
  have hcM : ∀ (i j : Fin 2), ∀ a ∈ (generated S).commutant,
      p i ∘L a ∘L ContinuousLinearMap.adjoint (p j) ∈ M.commutant := by
    intro i j a ha
    rw [mem_commutant_iff]
    intro b hb
    obtain ⟨s, hs, hsb⟩ := hMS b hb
    have hc : s ∘L a = a ∘L s := (mem_commutant_generated_iff.1 ha s hs).1
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.comp_assoc, ← (hsb i).1, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc s, hc, ContinuousLinearMap.comp_assoc, ← (hsb j).2]
    rfl
  have hcN : ∀ (i j : Fin 2), ∀ a ∈ (generated R).commutant,
      q i ∘L a ∘L ContinuousLinearMap.adjoint (q j) ∈ N.commutant := by
    intro i j a ha
    rw [mem_commutant_iff]
    intro b hb
    obtain ⟨s, hs, hsb⟩ := hNR b hb
    have hc : s ∘L a = a ∘L s := (mem_commutant_generated_iff.1 ha s hs).1
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.comp_assoc, ← (hsb i).1, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc s, hc, ContinuousLinearMap.comp_assoc, ← (hsb j).2]
    rfl
  have hY' : ∀ a ∈ M.commutant, ∀ b ∈ N.commutant, ∀ z, map a b (Y z) = Y (map a b z) :=
    fun a ha b hb z => congrArg (fun Z : HilbertTensor H K →L[ℂ] _ => Z z)
      (mem_commutant_iff.1 hY _ (map_mem_spatialTensor ha hb))
  have hPab : ∀ (i j : Fin 2) a b z, P i (map a b (ContinuousLinearMap.adjoint (P j) z)) =
      map (p i ∘L a ∘L ContinuousLinearMap.adjoint (p j))
        (q i ∘L b ∘L ContinuousLinearMap.adjoint (q j)) z := fun i j a b z => by
    rw [hPadj, HilbertTensor.map_comp, HilbertTensor.map_comp]
    rfl
  have hPP : ∀ i z, P i (ContinuousLinearMap.adjoint (P i) (Y z)) =
      Y (P i (ContinuousLinearMap.adjoint (P i) z)) := fun i z => by
    have h1 := hPab i i 1 1
    simp only [HilbertTensor.map_one, one_apply_eq_self] at h1
    rw [h1, h1]
    exact hY' _ (hcM i i 1 (one_mem _)) _ (hcN i i 1 (one_mem _)) z
  have hZ : ∀ z, P 0 (X (ContinuousLinearMap.adjoint (P 1) (Y z))) =
      Y (P 0 (X (ContinuousLinearMap.adjoint (P 1) z))) := fun z =>
    spatialTensor_apply_eq (P 0) (Y ∘L P 0) _ _ (fun a ha b hb => by
      rw [ContinuousLinearMap.comp_apply, hPab, hPab]
      exact hY' _ (hcM 0 1 a ha) _ (hcN 0 1 b hb) z) hXmem
  set D := Y * T - T * Y with hD
  have hkill : P 0 ∘L (ContinuousLinearMap.adjoint (P 0) ∘L
      (D ∘L (P 1 ∘L ContinuousLinearMap.adjoint (P 1)))) = 0 := by
    refine ContinuousLinearMap.ext fun z => ?_
    simp only [ContinuousLinearMap.comp_apply, hD, sub_apply, mul_apply_eq_comp, map_sub,
      zero_apply]
    rw [hPP 0, ← hPP 1, sub_eq_zero]
    exact (hZ z).symm
  have hk2 : ContinuousLinearMap.adjoint (P 1) ∘L
      (ContinuousLinearMap.adjoint D ∘L P 0) = 0 := by
    have h1 := congrArg ContinuousLinearMap.adjoint (adjoint_comp_eq_zero _ _ hkill)
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, map_zero,
      ContinuousLinearMap.comp_assoc] at h1
    exact adjoint_comp_eq_zero _ _ h1
  have hfin : ⟪P 1 (tensorVector Ω Ω'),
      ContinuousLinearMap.adjoint D (P 0 (tensorVector Ω Ω'))⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    have := congrArg (fun Z : HilbertTensor E F →L[ℂ] _ => Z (tensorVector Ω Ω')) hk2
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at this
    rw [this, inner_zero_right]
  rw [ContinuousLinearMap.adjoint_inner_right] at hfin
  simp only [hP, map_tensorVector] at hfin
  rw [← inner_conj_symm, hfin, map_zero]


end intertwiners

/-- **The commutation theorem**: the commutant of `M ⊗̄ N` is `M' ⊗̄ N'`. -/
theorem commutant_spatialTensor (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K) :
    (spatialTensor M N).commutant = spatialTensor M.commutant N.commutant := by
  refine le_antisymm (fun T hT => ?_) (spatialTensor_commutant_le M N)
  rw [← commutant_commutant (spatialTensor M.commutant N.commutant), mem_commutant_iff]
  intro Y hY
  suffices h : ∀ u₁ u₂ v₁ v₂, ⟪tensorVector u₁ v₁, (Y * T - T * Y) (tensorVector u₂ v₂)⟫_ℂ = 0 by
    refine sub_eq_zero.1 (HilbertTensor.ext fun u₂ v₂ => ext_inner_left ℂ fun z => ?_)
    rw [zero_apply, inner_zero_right]
    refine congrFun (Continuous.ext_on dense_span
      (f := fun z => ⟪z, (Y * T - T * Y) (tensorVector u₂ v₂)⟫_ℂ)
      (g := fun _ => (0 : ℂ)) (by fun_prop) continuous_const fun q hq => ?_) z
    induction hq using Submodule.span_induction with
    | mem q hq => obtain ⟨p, rfl⟩ := hq; exact h p.1 u₂ p.2 v₂
    | zero => simp
    | add a b _ _ ha hb => simp only [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => simp only [inner_smul_left, ha, mul_zero]
  intro u₁ u₂ v₁ v₂
  obtain ⟨E, hEc, S, Ω, p, hp₁, hp₂, hSs, hSd, hMS, hSM⟩ := exists_cyclic_pair M u₁ u₂
  obtain ⟨F, hFc, R, Ω', q, hq₁, hq₂, hRs, hRd, hNR, hRN⟩ := exists_cyclic_pair N v₁ v₂
  rw [← hp₁, ← hp₂, ← hq₁, ← hq₂]
  exact inner_commutator_eq_zero hT hY p q hSs hSd hMS hSM hRs hRd hNR hRN

end VonNeumannAlgebra
