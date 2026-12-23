/-
The group algebra in the von Neumann algebra of a group.
-/
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Adjoint
import Canon.Lemmas.TopologicalFour.LTwoSignature.GroupTrace
import Canon.Lemmas.TopologicalFour.LTwoSignature.VonNeumann.CommonMultiples
import Canon.Published2.GroupVonNeumann.Trace

/-!
# The group algebra in the von Neumann algebra

The group algebra of `Γ` maps to the von Neumann algebra `L(Γ)`, and the basis vector of `ℓ²(Γ)` at
the neutral element gives a faithful trace on `L(Γ)`.  The `L²`-signature of a matrix over the group
algebra is its signature for this trace.

## Main definitions

* `TopologicalFour.LTwo.groupInclusion Γ`: the map of the group algebra to `L(Γ)`.

## Main results

* `TopologicalFour.LTwo.isTracialVector_delta`: the trace.
* `TopologicalFour.LTwo.isL2Signature_iff_isTraceSignature`: the signatures agree.
-/

open scoped InnerProductSpace
open GroupVonNeumann Published2.GroupVonNeumann GroupRing TopologicalFour.InfiniteRank

noncomputable section

namespace TopologicalFour.LTwo

section Group

variable {Γ : Type*} [Group Γ]

/-- The values of an operator of the von Neumann algebra at the basis vectors are the right
translates of that at the neutral element. -/
theorem apply_delta_of_mem_algebra {x : GroupL2 Γ →L[ℂ] GroupL2 Γ} (hx : x ∈ algebra Γ) (g h : Γ) :
    x (delta g) h = x (delta 1) (h * g⁻¹) := by
  have hc : ∀ k l : Γ, (leftRegular Γ k : GroupL2 Γ →L[ℂ] GroupL2 Γ) * rightRegular Γ l =
      rightRegular Γ l * leftRegular Γ k := fun k l => by
    ext f m
    exact congrArg f (mul_assoc k⁻¹ m l⁻¹⁻¹)
  have hT : (rightRegular Γ g⁻¹ : GroupL2 Γ →L[ℂ] GroupL2 Γ) ∈ StarSubalgebra.centralizer ℂ
      (Set.range fun g => (leftRegular Γ g : GroupL2 Γ →L[ℂ] GroupL2 Γ)) := by
    rw [StarSubalgebra.mem_centralizer_iff]
    rintro _ ⟨k, rfl⟩
    refine ⟨hc k _, ?_⟩
    have := hc k⁻¹ g⁻¹
    rwa [map_inv, ← Unitary.star_eq_inv, Unitary.coe_star] at this
  have h1 := congrArg (fun T => T (delta 1) h)
    ((StarSubalgebra.mem_centralizer_iff ℂ).1 hx _ hT).1
  have h2 : (rightRegular Γ g⁻¹ : GroupL2 Γ →L[ℂ] GroupL2 Γ) (delta 1) = delta g :=
    (lpReindex_delta _ _).trans (by simp)
  refine (congrArg (fun v => x v h) h2).symm.trans (h1.symm.trans ?_)
  exact congrArg (x (delta 1)) (by simp)

variable (Γ) in
/-- The basis vector at the neutral element gives a faithful trace on the von Neumann algebra of
a group. -/
theorem isTracialVector_delta : IsTracialVector (algebra Γ) (delta 1) where
  comm a ha b hb := by
    have h : ∀ {a b : GroupL2 Γ →L[ℂ] GroupL2 Γ}, a ∈ algebra Γ →
        HasSum (fun g => a (delta 1) g⁻¹ * b (delta 1) g) ⟪delta 1, a (b (delta 1))⟫_ℂ :=
      fun {a b} ha => by
        rw [inner_delta_left]
        refine (hasSum_inner_delta_mul a b 1 1).congr_fun fun g => ?_
        rw [apply_delta_of_mem_algebra ha g 1, one_mul]
    refine (h ha).unique (((Equiv.inv Γ).hasSum_iff.2 (h hb)).congr_fun fun g => ?_)
    simp [mul_comm]
  eq_zero a ha h := ext_delta fun g => lp.ext (funext fun k => by
    rw [apply_delta_of_mem_algebra ha, h]
    rfl)

variable (Γ) in
/-- The map of the group algebra to the von Neumann algebra of the group. -/
def groupInclusion : MonoidAlgebra ℂ Γ →ₐ[ℂ] (algebra Γ).toStarSubalgebra :=
  MonoidAlgebra.lift ℂ _ Γ ((Submonoid.subtype _).comp (ofGroup Γ))

/-- The value at the neutral element of a multiple of a group element. -/
theorem groupInclusion_single_delta (g : Γ) (c : ℂ) :
    (groupInclusion Γ (MonoidAlgebra.single g c) : GroupL2 Γ →L[ℂ] GroupL2 Γ) (delta 1) =
      c • delta g := by
  rw [groupInclusion, MonoidAlgebra.lift_single]
  refine congrArg (c • ·) ((lpReindex_delta (Equiv.mulLeft g) 1).trans ?_)
  rw [show Equiv.mulLeft g 1 = g from mul_one g]

/-- The operator of an element of the group algebra sends the basis vector at the neutral element to
the coefficients. -/
theorem groupInclusion_delta (r : MonoidAlgebra ℂ Γ) (g : Γ) :
    (groupInclusion Γ r : GroupL2 Γ →L[ℂ] GroupL2 Γ) (delta 1) g = r.coeff g := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r s hr hs =>
    rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, ← hr, ← hs]
    rfl
  | single h c =>
    rw [groupInclusion_single_delta]
    show c * delta h g = _
    rcases eq_or_ne g h with rfl | hg
    · simp [delta_apply_self]
    · simp [delta_apply_ne hg, hg.symm]

/-- The map of the group algebra to the von Neumann algebra is injective. -/
theorem groupInclusion_injective : Function.Injective (groupInclusion Γ) := fun r s h =>
  MonoidAlgebra.coeff_injective (Finsupp.ext fun g => by
    rw [← groupInclusion_delta, h, groupInclusion_delta])

/-- The trace of an element of the group algebra is its coefficient at the neutral element. -/
theorem groupTrace_groupInclusion (r : MonoidAlgebra ℂ Γ) :
    groupTrace Γ (groupInclusion Γ r) = r.coeff 1 :=
  (inner_delta_left _ _).trans (groupInclusion_delta r 1)

/-- The adjoint of an element of the group algebra. -/
theorem groupInclusion_adjointElement (r : MonoidAlgebra ℂ Γ) :
    groupInclusion Γ (adjointElement r) = star (groupInclusion Γ r) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r s hr hs => rw [adjointElement_add, map_add, hr, hs, map_add, star_add]
  | single h c =>
    rw [adjointElement_single, groupInclusion, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single,
      star_smul, MonoidHom.comp_apply, map_inv]
    rfl

/-- The values at the neutral element of a product with an element of the group algebra. -/
theorem mul_groupInclusion_delta (w : (algebra Γ).toStarSubalgebra) (r : MonoidAlgebra ℂ Γ)
    (k : Γ) :
    ((w * groupInclusion Γ r : (algebra Γ).toStarSubalgebra) : GroupL2 Γ →L[ℂ] GroupL2 Γ)
        (delta 1) k =
      r.coeff.sum fun h c => c * (w : GroupL2 Γ →L[ℂ] GroupL2 Γ) (delta 1) (k * h⁻¹) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r s hr hs =>
    rw [map_add, mul_add, MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ => zero_mul _)
      fun _ _ _ => add_mul _ _ _, ← hr, ← hs]
    rfl
  | single h c =>
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _),
      ← apply_delta_of_mem_algebra w.2]
    show (w : GroupL2 Γ →L[ℂ] GroupL2 Γ)
      ((groupInclusion Γ (MonoidAlgebra.single h c) : GroupL2 Γ →L[ℂ] GroupL2 Γ) (delta 1)) k = _
    rw [groupInclusion_single_delta, map_smul]
    rfl

end Group

variable {Γ : Type} [Group Γ]

/-- **The `L²`-signature** of a matrix over the group algebra is its signature for the trace of the
von Neumann algebra. -/
theorem isL2Signature_iff_isTraceSignature {k : ℕ} {A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)}
    {s : ℝ} :
    IsL2Signature A s ↔ IsTraceSignature (groupTrace Γ) (A.map (groupInclusion Γ)) s := by
  have h1 : (∀ i j, A i j = adjointElement (A j i)) ↔ (A.map (groupInclusion Γ)).IsHermitian := by
    rw [Matrix.IsHermitian.ext_iff]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [Matrix.map_apply, Matrix.map_apply, ← groupInclusion_adjointElement,
      groupInclusion_injective.eq_iff, eq_comm]
  have h2 : ∀ n, powerTrace A n = groupTrace Γ ((A.map (groupInclusion Γ)) ^ n).trace := fun n => by
    have e : A.map (groupInclusion Γ) ^ n = (A ^ n).map (groupInclusion Γ) := by
      rw [← AlgHom.mapMatrix_apply, ← map_pow, AlgHom.mapMatrix_apply]
    rw [powerTrace, ← groupTrace_groupInclusion, map_sum, e]
    rfl
  rw [IsL2Signature, IsTraceSignature, h1]
  simp only [h2]
  rfl

end TopologicalFour.LTwo

end
