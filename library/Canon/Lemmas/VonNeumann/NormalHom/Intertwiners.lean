/-
A normal representation given by maps from the defining space of a von Neumann algebra.
-/
import Canon.Lemmas.VonNeumann.Modular.BlockSum
import Canon.Lemmas.VonNeumann.NormalHom.Factorisation

/-!
# The representation of a set of intertwiners

Let `M` be a von Neumann algebra on `H` and `R` a set of bounded maps from `H` to `K` whose ranges
are total.  When the maps of `R` turn each of a set of generators of `M` into an operator on `K`,
they turn all of `M` into the operators of a normal representation.

The sums `s ⊕ b` of the generators `s` and the operators `b` generate a von Neumann algebra on
`H ⊕ K`, which is represented faithfully on `H` because it commutes with `R`.

## Main results

* `VonNeumannAlgebra.exists_rep_of_intertwiners`: the representation.
-/

universe u

open TomitaTakesaki BlockSum
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The adjoint of `a ⊕ b`. -/
theorem star_diag (a : H →L[ℂ] H) (b : K →L[ℂ] K) : star (diag a b) = diag (star a) (star b) := by
  simp only [diag, ContinuousLinearMap.star_eq_adjoint, map_add, ContinuousLinearMap.adjoint_comp,
    adjoint_inl, adjoint_inr, adjoint_fst, adjoint_snd, ContinuousLinearMap.comp_assoc]

/-- **The representation of a set of intertwiners**: when maps from the defining space of `M` with
total ranges turn generators of `M` and their adjoints into operators and their adjoints, they turn
all of `M` into the operators of a normal representation. -/
theorem exists_rep_of_intertwiners {M : VonNeumannAlgebra H} {S : Set (H →L[ℂ] H)}
    (hS : M ≤ generated S) {R : Set (H →L[ℂ] K)}
    (hR : Dense (Submodule.span ℂ {w | ∃ r ∈ R, ∃ v, r v = w} : Set K))
    (h : ∀ s ∈ S, s ∈ M ∧ ∃ b : K →L[ℂ] K, ∀ r ∈ R, ∀ v, r (s v) = b (r v) ∧
      r (star s v) = star b (r v)) :
    ∃ f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K), IsNormalMap (fun x => f x) ∧
      ∀ x : M.toStarSubalgebra, ∀ r ∈ R, ∀ v, f x (r v) = r ((x : H →L[ℂ] H) v) := by
  set T : Set (Column H K →L[ℂ] Column H K) := {t | ∃ s ∈ S, ∃ b : K →L[ℂ] K, (∀ r ∈ R, ∀ v,
    r (s v) = b (r v) ∧ r (star s v) = star b (r v)) ∧ diag s b = t}
  let Q := generated T
  let W₁ : H →ₗᵢ[ℂ] Column H K := ⟨inl H K, fun v => by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    exact congrArg (fun c : ℂ => √(RCLike.re c)) (inner_inl (inl H K v) v)⟩
  let W₂ : K →ₗᵢ[ℂ] Column H K := ⟨inr H K, fun v => by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    exact congrArg (fun c : ℂ => √(RCLike.re c)) (inner_inr (inr H K v) v)⟩
  have hd₁ (a : H →L[ℂ] H) (b : K →L[ℂ] K) (v : H) : diag a b (inl H K v) = inl H K (a v) :=
    column_ext (by simp) (by simp)
  have hd₂ (a : H →L[ℂ] H) (b : K →L[ℂ] K) (v : K) : diag a b (inr H K v) = inr H K (b v) :=
    column_ext (by simp) (by simp)
  obtain ⟨f₁, hf₁, hW₁⟩ := exists_rep_of_isometry (M := Q) le_rfl Q.toStarSubalgebra.subtype
    (isNormalMap_subtype Q) W₁ (by
      rintro t ⟨s, hs, b, hb, rfl⟩
      refine ⟨⟨_, subset_generated T ⟨s, hs, b, hb, rfl⟩⟩, rfl, fun v =>
        ⟨⟨s v, (hd₁ s b v).symm⟩, star s v, ?_⟩⟩
      exact ((congrArg (fun t => t (inl H K v)) (star_diag s b)).trans (hd₁ _ _ v)).symm)
  obtain ⟨f₂, hf₂, hW₂⟩ := exists_rep_of_isometry (M := Q) le_rfl Q.toStarSubalgebra.subtype
    (isNormalMap_subtype Q) W₂ (by
      rintro t ⟨s, hs, b, hb, rfl⟩
      refine ⟨⟨_, subset_generated T ⟨s, hs, b, hb, rfl⟩⟩, rfl, fun v =>
        ⟨⟨b v, (hd₂ s b v).symm⟩, star b v, ?_⟩⟩
      exact ((congrArg (fun t => t (inr H K v)) (star_diag s b)).trans (hd₂ _ _ v)).symm)
  -- the intertwiners commute with the sums
  have key (q : Q.toStarSubalgebra) (r) (hr : r ∈ R) (v : H) : f₂ q (r v) = r (f₁ q v) := by
    have hq := ((StarSubalgebra.mem_centralizer_iff ℂ).1 q.2 (inr H K ∘L r ∘L fst H K)
      ((StarSubalgebra.mem_centralizer_iff ℂ).2 ?_)).1
    · refine W₂.injective ((hW₂ q (r v)).trans ?_)
      refine (DFunLike.congr_fun hq (inl H K v)).symm.trans ?_
      exact congrArg (fun z => inr H K (r (fst H K z))) (hW₁ q v).symm
    · rintro t ⟨s, hs, b, hb, rfl⟩
      rw [star_diag]
      exact ⟨ContinuousLinearMap.ext fun z => column_ext (by simp) (by simp [(hb r hr _).1]),
        ContinuousLinearMap.ext fun z => column_ext (by simp) (by simp [(hb r hr _).2])⟩
  have hinj : Function.Injective f₁ := by
    refine (injective_iff_map_eq_zero f₁).2 fun q hq => Subtype.ext ?_
    have h₂ : f₂ q = 0 := by
      refine ContinuousLinearMap.ext_on hR ?_
      rintro _ ⟨r, hr, v, rfl⟩
      rw [key q r hr, hq]
      simp
    refine ContinuousLinearMap.ext fun z => ?_
    have hz : z = inl H K (fst H K z) + inr H K (snd H K z) := column_ext (by simp) (by simp)
    rw [hz, map_add]
    have e₁ := hW₁ q (fst H K z)
    have e₂ := hW₂ q (snd H K z)
    rw [hq] at e₁
    rw [h₂] at e₂
    exact (congrArg₂ (· + ·) e₁.symm e₂.symm).trans (by simp)
  obtain ⟨κ, hκ⟩ := IsNormalMap.exists_hom_comp_eq hS M.toStarSubalgebra.subtype
    (isNormalMap_subtype M) f₁ hf₁ hinj fun s hs => by
      obtain ⟨hsM, b, hb⟩ := h s hs
      have hq : diag s b ∈ Q := subset_generated T ⟨s, hs, b, hb, rfl⟩
      exact ⟨⟨s, hsM⟩, rfl, ⟨_, hq⟩, ContinuousLinearMap.ext fun v => W₁.injective
        ((hd₁ s b v).symm.trans (hW₁ ⟨_, hq⟩ v).symm)⟩
  refine ⟨f₂.comp κ.toStarAlgHom, IsNormalMap.comp hf₂ κ, fun x r hr v => ?_⟩
  exact (key (κ x) r hr v).trans (congrArg (fun y : H →L[ℂ] H => r (y v)) (hκ x))

end VonNeumannAlgebra
