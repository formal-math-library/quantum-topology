import Canon.Lemmas.InvariantTheory.Comodule.Basic
import Canon.Lemmas.MainEquivalence.Levi.Convolution
import Canon.Lemmas.SatakeTheory.Parabolic.Part

/-!
# The logarithmic derivative of a one-parameter group of automorphisms

Let a one-parameter group `l` of automorphisms act on an affine group `G`. Its Euler derivation
multiplies functions by their degrees. At a point `g` it is the translate by `g` of a tangent vector
at the unit; the coordinates of this vector are functions on `G` that span, with the constants, a
finite-dimensional stable space of functions.

## Main definitions

* `SatakeTheory.Parabolic.euler`: the Euler derivation.
* `SatakeTheory.Parabolic.eulerForm`: its logarithmic derivative.

## Main results

* `SatakeTheory.Parabolic.includeRight_mul_comul_eulerForm`: the translates of the logarithmic
  derivative.
* `SatakeTheory.Parabolic.isStable_eulerForm`: its coordinates and the constants are stable.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra WithConv Coalgebra
open scoped TensorProduct

namespace SatakeTheory.Parabolic

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (T : CharacterAction k H X) (l : X →+ ℤ)

/-- The Euler derivation of `l`: it multiplies a function by its degree. -/
def euler : H →ₗ[k] H :=
  (Finsupp.lsum k fun x ↦ (l x : k) • LinearMap.id) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap ∘ₗ T.coaction.toLinearMap

/-- The Euler derivation on a homogeneous function. -/
theorem euler_of_mem {x : X} {a : H} (ha : a ∈ T.grading x) : euler T l a = (l x : k) • a := by
  have h : (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap (T.coaction.toLinearMap a) =
      Finsupp.single x a := by
    rw [AlgHom.toLinearMap_apply, T.mem_grading.1 ha]
    rfl
  rw [euler, LinearMap.comp_apply, LinearMap.comp_apply, h, Finsupp.lsum_single]
  rfl

/-- The Euler derivation has the Leibniz rule. -/
theorem euler_mul (a b : H) : euler T l (a * b) = a * euler T l b + b * euler T l a := by
  classical
  induction a using induction_grading T with
  | h0 => simp
  | hadd a a' h h' => simp only [add_mul, map_add, h, h', mul_add]; ring
  | h x a ha =>
  induction b using induction_grading T with
  | h0 => simp
  | hadd b b' h h' => simp only [add_mul, map_add, h, h', mul_add]; ring
  | h y b hb =>
  rw [euler_of_mem T l (SetLike.GradedMul.mul_mem ha hb), euler_of_mem T l ha, euler_of_mem T l hb,
    map_add, Int.cast_add, add_smul, mul_smul_comm, mul_smul_comm, mul_comm b a, add_comm]

/-- The Euler derivation is a derivation of groups. -/
theorem comul_euler (a : H) : comul (R := k) (euler T l a) =
    (euler T l).rTensor H (comul (R := k) a) + (euler T l).lTensor H (comul (R := k) a) := by
  classical
  induction a using induction_grading T with
  | h0 => simp
  | hadd a a' h h' => simp only [map_add, h, h']; abel
  | h x a ha =>
  rw [euler_of_mem T l ha, map_smul]
  have hm := T.comul_mem x ha
  generalize comul (R := k) a = z at hm
  induction hm using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, w, rfl, b, hb, c, hc, rfl⟩ := hz
    rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, euler_of_mem T l hb, euler_of_mem T l hc,
      map_add, Int.cast_add, add_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  | zero => simp
  | add z z' _ _ hz hz' => simp only [smul_add, map_add, hz, hz']; abel
  | smul c z _ hz => rw [smul_comm, hz, map_smul, map_smul, smul_add]

/-- The logarithmic derivative of the Euler derivation: at a point `g` the translate by the inverse
of `g` of the Euler derivation. -/
def eulerForm : H →ₗ[k] H :=
  (toConv (antipode k) * toConv (euler T l)).ofConv

/-- The Euler derivation is the translate of its logarithmic derivative. -/
theorem id_mul_eulerForm :
    toConv LinearMap.id * toConv (eulerForm T l) = toConv (euler T l) := by
  rw [eulerForm, toConv_ofConv, ← mul_assoc, LinearMap.id_mul_antipode, one_mul]

/-- The translates of the logarithmic derivative. -/
theorem includeRight_mul_comul_eulerForm :
    toConv (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H).toLinearMap *
        toConv (comul ∘ₗ eulerForm T l) =
      toConv ((eulerForm T l).rTensor H ∘ₗ comul +
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H).toLinearMap ∘ₗ euler T l) := by
  let i : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
  let j : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
  have hmul {A : Type u} [CommRing A] [Algebra k A] (f : H →ₐ[k] A) (u v : H →ₗ[k] H) :
      toConv (f.toLinearMap ∘ₗ u) * toConv (f.toLinearMap ∘ₗ v) =
        toConv (f.toLinearMap ∘ₗ (toConv u * toConv v).ofConv) :=
    (congrArg toConv (LinearMap.algHom_comp_convMul_distrib f (toConv u) (toConv v))).symm
  have hi : toConv (i.toLinearMap ∘ₗ antipode k) * toConv (i.toLinearMap ∘ₗ LinearMap.id) = 1 := by
    rw [hmul, LinearMap.antipode_mul_id]
    exact WithConv.ext (LinearMap.ext fun a ↦ i.commutes _)
  have hij (u v : H →ₗ[k] H) : toConv (i.toLinearMap ∘ₗ u) * toConv (j.toLinearMap ∘ₗ v) =
      toConv (TensorProduct.map u v ∘ₗ comul) :=
    congrArg toConv ((RightComodule.self k H).conv_includeLeft_includeRight u v)
  have hl : toConv (i.toLinearMap ∘ₗ LinearMap.id) * (toConv (j.toLinearMap ∘ₗ LinearMap.id) *
      toConv (comul ∘ₗ eulerForm T l)) = toConv (comul ∘ₗ euler T l) := by
    rw [← mul_assoc, hij, TensorProduct.map_id]
    refine (hmul (Bialgebra.comulAlgHom k H) LinearMap.id (eulerForm T l)).trans ?_
    rw [id_mul_eulerForm]
    rfl
  have hr : toConv (i.toLinearMap ∘ₗ LinearMap.id) * toConv ((eulerForm T l).rTensor H ∘ₗ comul +
      j.toLinearMap ∘ₗ euler T l) = toConv (comul ∘ₗ euler T l) := by
    rw [toConv_add, mul_add, hij, LinearMap.rTensor, ← hij, ← mul_assoc, hmul, id_mul_eulerForm,
      hij, ← toConv_add]
    exact congrArg toConv (LinearMap.ext fun a ↦ (comul_euler T l a).symm)
  have h := congrArg (toConv (i.toLinearMap ∘ₗ antipode k) * ·) (hl.trans hr.symm)
  simp only [← mul_assoc _ (toConv (i.toLinearMap ∘ₗ LinearMap.id)), hi, one_mul] at h
  exact h

/-- The logarithmic derivative is a tangent vector at the unit. -/
theorem eulerForm_mul (a b : H) : eulerForm T l (a * b) =
    counit (R := k) a • eulerForm T l b + counit (R := k) b • eulerForm T l a := by
  have key (z w : H ⊗[k] H) :
      LinearMap.mul' k H (TensorProduct.map (antipode k) (euler T l) (z * w)) =
        LinearMap.mul' k H ((antipode k).rTensor H z) *
            LinearMap.mul' k H (TensorProduct.map (antipode k) (euler T l) w) +
          LinearMap.mul' k H ((antipode k).rTensor H w) *
            LinearMap.mul' k H (TensorProduct.map (antipode k) (euler T l) z) := by
    induction z with
    | zero => simp
    | add z z' hz hz' => simp only [add_mul, map_add, hz, hz', mul_add]; ring
    | tmul x y =>
    induction w with
    | zero => simp
    | add w w' hw hw' => simp only [add_mul, map_add, hw, hw', mul_add]; ring
    | tmul x' y' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
        LinearMap.rTensor_tmul, euler_mul, antipode_mul_distrib]
      ring
  have h := key (comul (R := k) a) (comul (R := k) b)
  rw [← Bialgebra.comul_mul, mul_antipode_rTensor_comul_apply, mul_antipode_rTensor_comul_apply,
    ← Algebra.smul_def, ← Algebra.smul_def] at h
  exact h

/-- The logarithmic derivative has finitely many coordinates. -/
theorem finite_range_eulerForm [Algebra.FiniteType k H] :
    Module.Finite k (LinearMap.range (eulerForm T l)) := by
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType k H›.out
  have h1 : eulerForm T l 1 = 0 := by
    have h := eulerForm_mul T l 1 1
    rwa [mul_one, Bialgebra.counit_one, one_smul, left_eq_add] at h
  have h (a : H) : eulerForm T l a ∈ Submodule.span k (eulerForm T l '' s) := by
    have ha : a ∈ Algebra.adjoin k (s : Set H) := hs ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact Submodule.subset_span ⟨a, ha, rfl⟩
    | algebraMap c => simp [Algebra.algebraMap_eq_smul_one, h1]
    | add a b _ _ ha hb => exact map_add (eulerForm T l) a b ▸ add_mem ha hb
    | mul a b _ _ ha hb =>
      exact eulerForm_mul T l a b ▸ add_mem (Submodule.smul_mem _ _ hb) (Submodule.smul_mem _ _ ha)
  have : Module.Finite k (Submodule.span k (eulerForm T l '' s)) :=
    .span_of_finite k (s.finite_toSet.image _)
  have hle : LinearMap.range (eulerForm T l) ≤ Submodule.span k (eulerForm T l '' s) := by
    rintro _ ⟨a, rfl⟩
    exact h a
  exact Submodule.finiteDimensional_of_le hle

/-- The coordinates of the logarithmic derivative and the constants are stable. -/
theorem isStable_eulerForm :
    (RightComodule.self k H).IsStable (k ∙ (1 : H) ⊔ LinearMap.range (eulerForm T l)) := by
  let W := k ∙ (1 : H) ⊔ LinearMap.range (eulerForm T l)
  let j : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
  have h1 : (1 : H) ∈ W := Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1)
  have hθ (a : H) : eulerForm T l a ∈ W := Submodule.mem_sup_right ⟨a, rfl⟩
  have hmul (x : H) (z : H ⊗[k] H) (hz : z ∈ LinearMap.range (W.subtype.rTensor H)) :
      j x * z ∈ LinearMap.range (W.subtype.rTensor H) := by
    obtain ⟨y, rfl⟩ := hz
    induction y with
    | zero => simp
    | add y y' h h' => simpa only [map_add, mul_add] using add_mem h h'
    | tmul w y => exact ⟨w ⊗ₜ (x * y), by simp [j]⟩
  have hj : toConv (j.toLinearMap ∘ₗ antipode k) * toConv j.toLinearMap = 1 := by
    refine (congrArg toConv (LinearMap.algHom_comp_convMul_distrib j (toConv (antipode k))
      (toConv LinearMap.id))).symm.trans ?_
    rw [LinearMap.antipode_mul_id]
    exact WithConv.ext (LinearMap.ext fun a ↦ j.commutes _)
  have h := congrArg (toConv (j.toLinearMap ∘ₗ antipode k) * ·)
    (includeRight_mul_comul_eulerForm T l)
  simp only [← mul_assoc] at h
  rw [hj, one_mul] at h
  refine fun w hw ↦ (show W ≤ (LinearMap.range (W.subtype.rTensor H)).comap comul from
    sup_le ((Submodule.span_singleton_le_iff_mem ..).2 ⟨⟨1, h1⟩ ⊗ₜ 1, ?_⟩) ?_) hw
  · simp [Algebra.TensorProduct.one_def]
  · rintro _ ⟨a, rfl⟩
    have h' : comul (R := k) (eulerForm T l a) = LinearMap.mul' k _
        (TensorProduct.map (j.toLinearMap ∘ₗ antipode k) ((eulerForm T l).rTensor H ∘ₗ comul +
          j.toLinearMap ∘ₗ euler T l) (comul (R := k) a)) :=
      congrArg (fun f : WithConv (H →ₗ[k] H ⊗[k] H) ↦ f.ofConv a) h
    rw [Submodule.mem_comap, h']
    induction comul (R := k) a with
    | zero => simp
    | add y y' h h' => simpa only [map_add] using add_mem h h'
    | tmul x y =>
    refine hmul _ _ (add_mem ?_ ⟨⟨1, h1⟩ ⊗ₜ euler T l y, rfl⟩)
    rw [LinearMap.comp_apply]
    induction comul (R := k) y with
    | zero => simp
    | add y y' h h' => simpa only [map_add] using add_mem h h'
    | tmul b c => exact ⟨⟨_, hθ b⟩ ⊗ₜ c, rfl⟩

end SatakeTheory.Parabolic

end
