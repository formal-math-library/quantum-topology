import Canon.Lemmas.Published5.TracialVector
import Canon.Lemmas.Subfactor.StandardRep
import Canon.Lemmas.VonNeumann.FiniteFactor.TracialForm
import Canon.Lemmas.VonNeumann.SpatialTensor.Normal

/-!
# The trace vector of a standard form

A von Neumann algebra `M` with a trace `τ` (a normal faithful tracial state) has in each of its
standard forms `L²(M)` a cyclic vector `Ω` with `⟪x Ω, y Ω⟫ = τ(x⋆ y)` on which `M` acts alike from
the left and from the right.

## Main results

* `VonNeumannAlgebra.IsTrace.nonempty_standardForm`: a standard form exists.
* `VonNeumannAlgebra.StandardForm.exists_traceVector`: the trace vector.
-/

universe u

open scoped InnerProductSpace

namespace VonNeumannAlgebra

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H}

section CyclicVector

variable (θ : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (hn : IsNormalMap fun x => θ x) {Ω : K}
  (hd : DenseRange fun x => θ x Ω) (hsep : ∀ x, θ x Ω = 0 → x = 0)

include hd hsep

/-- The cyclic vector, for the image of the algebra. -/
theorem isCyclicSeparating_range : TomitaTakesaki.IsCyclicSeparating (IsNormalMap.range θ hn) Ω := by
  refine TomitaTakesaki.IsCyclicSeparating.of_separating (hd.mono ?_) fun x hx h0 => ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨θ x, ⟨x, rfl⟩, rfl⟩
  · obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hx
    rw [hsep x h0, map_zero]

omit hd in
/-- The representation is an isomorphism with its image. -/
theorem toRange_bijective : Function.Bijective (IsNormalMap.toRange θ hn) :=
  ⟨fun _ _ hxy => (injective_iff_map_eq_zero θ).2 (fun x hx => hsep x (by rw [hx, zero_apply]))
    (congrArg Subtype.val hxy), IsNormalMap.toRange_surjective _ hn⟩

include hn in
/-- A von Neumann algebra with a faithful normal representation with a cyclic separating vector has
a standard form. -/
theorem nonempty_standardForm_of_cyclic : Nonempty (StandardForm M) :=
  ⟨(isCyclicSeparating_range θ hn hd hsep).standardForm.pullback (IsNormalMap.toRange θ hn)
    (toRange_bijective θ hn hsep)⟩

include hn in
/-- A faithful normal representation with a cyclic vector whose functional is a trace is unitarily
equivalent to every standard form, where the vector has the same image under the left and the right
action. -/
theorem StandardForm.exists_unitary_of_trace (S : StandardForm M)
    (htr : ∀ x y, ⟪Ω, θ x (θ y Ω)⟫_ℂ = ⟪Ω, θ y (θ x Ω)⟫_ℂ) :
    ∃ V : K ≃ₗᵢ[ℂ] S.space, (∀ x v, V (θ x v) = S.rep x (V v)) ∧
      ∀ y, (S.right y).unop (V Ω) = S.rep y (V Ω) := by
  have hΩ := isCyclicSeparating_range θ hn hd hsep
  have htrR : ∀ x ∈ IsNormalMap.range θ hn, ∀ y ∈ IsNormalMap.range θ hn,
      ⟪Ω, x (y Ω)⟫_ℂ = ⟪Ω, y (x Ω)⟫_ℂ := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact htr x y
  obtain ⟨V, hV, -, hVr, -⟩ := StandardForm.exists_unitary
    (hΩ.standardForm.pullback (IsNormalMap.toRange θ hn) (toRange_bijective θ hn hsep)) S
  exact ⟨V, hV, fun y => (hVr y Ω).symm.trans ((congrArg V
    (hΩ.right_apply_of_trace htrR (IsNormalMap.toRange θ hn y) (one_mem _))).trans (hV y Ω))⟩

end CyclicVector

/-- The representation of `M` on the space of a vector-sum functional. -/
noncomputable def gnsHom (M : VonNeumannAlgebra H) {ι : Type*} (ξ : lp (fun _ : ι => H) 2) :
    M.toStarSubalgebra →⋆ₐ[ℂ] (gnsSpace M ξ →L[ℂ] gnsSpace M ξ) where
  toFun x := gnsRep M ξ x
  map_one' := gnsRep_one M ξ
  map_mul' x y := gnsRep_mul M ξ x y.2
  map_zero' := by
    have h := gnsRep_sub M ξ 0 0
    rw [sub_self] at h
    exact h.trans (sub_self _)
  map_add' x y := gnsRep_add M ξ x y
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact (gnsRep_smul M ξ c 1).trans (congrArg (c • ·) (gnsRep_one M ξ))
  map_star' x := gnsRep_star M ξ x

/-- The representation on the space of a vector-sum functional is normal. -/
theorem isNormalMap_gnsHom {κ : Type u} (ξ : lp (fun _ : κ => H) 2) :
    IsNormalMap fun x => gnsHom M ξ x := by
  have h := (isNormalMap_ampCLM M κ).compress (gnsSpace M ξ).subtypeL
    (Submodule.norm_subtypeL_le _)
  simp only [Submodule.adjoint_subtypeL] at h
  exact h

/-- A trace is a vector-sum functional, given by the cyclic vector of its representation. -/
theorem IsTrace.exists_gnsVec {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) :
    ∃ ξ : lp (fun _ : ULift.{u} ℕ => H) 2, ∀ x y : M.toStarSubalgebra,
      ⟪gnsHom M ξ x (gnsVec M ξ), gnsHom M ξ y (gnsVec M ξ)⟫_ℂ =
        τ (star (x : H →L[ℂ] H) * (y : H →L[ℂ] H)) := by
  obtain ⟨⟨ξ₀, hξ₀, hval⟩, -⟩ := hτ
  have hmem : Memℓp (fun i : ULift.{u} ℕ => ξ₀ i.down) 2 := memℓp_gen (by
    have := (Equiv.ulift.{u} (α := ℕ)).summable_iff.2 hξ₀
    simpa [Function.comp_def] using this)
  refine ⟨⟨_, hmem⟩, fun x y => (inner_gnsRep_gnsVec M _ x.2 y.2).trans ?_⟩
  rw [hval _ (mul_mem (star_mem x.2) y.2), vecSum_eq_tsum]
  exact (Equiv.ulift.{u} (α := ℕ)).tsum_eq fun n => ⟪ξ₀ n, (star (x : H →L[ℂ] H) * y) (ξ₀ n)⟫_ℂ

/-- The cyclic vector of the representation of a trace. -/
theorem denseRange_gnsHom {κ : Type u} (ξ : lp (fun _ : κ => H) 2) :
    DenseRange fun x : M.toStarSubalgebra => gnsHom M ξ x (gnsVec M ξ) :=
  (dense_gnsRep_gnsVec M ξ).mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)

/-- A von Neumann algebra with a trace has a standard form. -/
theorem IsTrace.nonempty_standardForm {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) :
    Nonempty (StandardForm M) := by
  obtain ⟨ξ, hinner⟩ := hτ.exists_gnsVec
  exact nonempty_standardForm_of_cyclic (gnsHom M ξ) (isNormalMap_gnsHom ξ) (denseRange_gnsHom ξ)
    fun x hx => Subtype.ext <| hτ.2.2.2 _ x.2 <| by rw [← hinner x x, hx, inner_zero_left]

/-- **The trace vector.** In every standard form of a von Neumann algebra with a trace the trace is
the functional of a cyclic vector on which the algebra acts alike from the left and from the
right. -/
theorem StandardForm.exists_traceVector (S : StandardForm M) {τ : (H →L[ℂ] H) → ℂ}
    (hτ : M.IsTrace τ) : ∃ Ω : S.space,
      (∀ x y : M.toStarSubalgebra,
        ⟪S.rep x Ω, S.rep y Ω⟫_ℂ = τ (star (x : H →L[ℂ] H) * (y : H →L[ℂ] H))) ∧
      (∀ x, (S.right x).unop Ω = S.rep x Ω) ∧ DenseRange fun x => S.rep x Ω := by
  obtain ⟨ξ, hinner⟩ := hτ.exists_gnsVec
  have h1 : ∀ x y : M.toStarSubalgebra, ⟪gnsVec M ξ, gnsHom M ξ x (gnsHom M ξ y (gnsVec M ξ))⟫_ℂ =
      τ ((x : H →L[ℂ] H) * (y : H →L[ℂ] H)) := fun x y => by
    have h := hinner 1 (x * y)
    simpa [map_mul] using h
  obtain ⟨V, hV, hVr⟩ := S.exists_unitary_of_trace (gnsHom M ξ) (isNormalMap_gnsHom ξ)
    (denseRange_gnsHom ξ)
    (fun x hx => Subtype.ext <| hτ.2.2.2 _ x.2 <| by rw [← hinner x x, hx, inner_zero_left])
    fun x y => by rw [h1, h1, hτ.2.2.1 _ x.2 _ y.2]
  refine ⟨V (gnsVec M ξ), fun x y => ?_, hVr, ?_⟩
  · rw [← hV, ← hV, V.inner_map_map, hinner]
  · refine (V.surjective.denseRange.comp (denseRange_gnsHom ξ) V.continuous).mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨x, (hV x _).symm⟩

end VonNeumannAlgebra
