import Canon.MainEquivalence.ParabolicComodules

/-!
# Functions on a parabolic subgroup are fractions

Let `P` be the attractor of a one-parameter group `l`, let `N` be the opposite subgroup of points
with limit `1`, and let `d` be a function on the group that cuts out the open cell `N P` and
restricts to a character `g` of `P`. Every function on `P`, multiplied by a power of `g`, is the
restriction of a function on the group that is invariant under left translations by `N`.

## Main results

* `MainEquivalence.IsCellFunction.exists_mk_eq`: the statement.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ} {d : H}
  {g : GroupLike k (ParabolicFunctions φ l)}

/-- Every function on the attractor, multiplied by a power of `g`, is the restriction of a function
that is invariant under left translations by the opposite subgroup of points with limit `1`. -/
theorem IsCellFunction.exists_mk_eq (hd : IsCellFunction φ l d g) (f : ParabolicFunctions φ l) :
    ∃ (b : ℕ) (h : H), Ideal.Quotient.mk (attractorIdeal (innerAction φ) l) h = g ^ b * f ∧
      ∀ {R : Type u} [CommRing R] [Algebra k R] {u p : Points k H R},
        (∀ a ∈ unipotentIdeal (innerAction φ) (-l), pointHom u a = 0) →
          pointHom (u * p) h = pointHom p h := by
  set I := attractorIdeal (innerAction φ) l
  set J := unipotentIdeal (innerAction φ) (-l)
  -- the universal point of the open cell
  let L := Localization.Away d
  let ι : H →ₐ[k] L := IsScalarTower.toAlgHom k H L
  let x : Points k H L := pointsMap k H ι (universalPoint k H)
  have hx : ∀ a, pointHom x a = ι a := fun a => rfl
  have hxd : IsUnit (pointHom x d) := IsLocalization.Away.algebraMap_isUnit d
  obtain ⟨u₀, q₀, hu₀, hq₀, huq⟩ := hd.exists_mul_eq hxd
  obtain ⟨q₁, rfl⟩ := exists_subgroupPoints_eq I hq₀
  obtain ⟨h₀, s, hs⟩ : ∃ (h₀ : H) (s : ℕ), pointHom q₁ f * ι d ^ s = ι h₀ := by
    obtain ⟨⟨h₀, ⟨_, s, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers d) (pointHom q₁ f)
    exact ⟨h₀, s, by rw [← map_pow]; exact h⟩
  -- its value at a point of the cell
  have key : ∀ {R : Type u} [CommRing R] [Algebra k R] {u : Points k H R}
      (p : Points k (H ⧸ I) R), (∀ a ∈ J, pointHom u a = 0) →
        pointHom (u * subgroupPoints I p) h₀ = pointHom p (g ^ s * f) := by
    intro R _ _ u p hu
    have hdp : pointHom (u * subgroupPoints I p) d = pointHom p g :=
      (hd.pointHom_mul hu).trans (congrArg (pointHom p) hd.mk_eq)
    have hunit : IsUnit (pointHom (u * subgroupPoints I p) d) := hdp ▸ g.2.isUnit.map (pointHom p)
    let ψ : L →ₐ[k] R := IsLocalization.liftAlgHom (M := Submonoid.powers d)
      (f := pointHom (u * subgroupPoints I p)) (by
        rintro ⟨_, n, rfl⟩
        exact (map_pow (pointHom (u * subgroupPoints I p)) d n).symm ▸ hunit.pow n)
    have hψ : ∀ a, ψ (ι a) = pointHom (u * subgroupPoints I p) a := fun a =>
      IsLocalization.lift_eq _ a
    have hψx : pointsMap k H ψ x = u * subgroupPoints I p :=
      Units.ext (WithConv.ext (AlgHom.ext hψ))
    rw [← huq, map_mul] at hψx
    have hq : pointsMap k (H ⧸ I) ψ q₁ = p := by
      obtain ⟨v, rfl⟩ := exists_subgroupPoints_eq J hu
      obtain ⟨v₀, rfl⟩ := exists_subgroupPoints_eq J hu₀
      rw [pointsMap_subgroupPoints, pointsMap_subgroupPoints, ← inv_mul_eq_iff_eq_mul, ← mul_assoc,
        ← map_inv, ← map_mul, ← eq_mul_inv_iff_mul_eq, ← map_inv, ← map_mul] at hψx
      have h1 := eq_one_of_attractor_of_unipotent (innerAction φ) l
        (g := subgroupPoints I (p * (pointsMap k (H ⧸ I) ψ q₁)⁻¹))
        (fun _ => subgroupPoints_vanish I _) (hψx ▸ fun _ => subgroupPoints_vanish J _)
      exact (mul_inv_eq_one.1 ((map_eq_one_iff _ (subgroupPoints_injective I)).1 h1)).symm
    have h1 := congrArg ψ hs
    rw [map_mul, map_pow, hψ, hψ, hdp] at h1
    rw [← h1, ← hq, map_mul, map_pow, mul_comm]
    rfl
  have hmul : ∀ {R : Type u} [CommRing R] [Algebra k R] {u v : Points k H R},
      (∀ a ∈ J, pointHom u a = 0) → (∀ a ∈ J, pointHom v a = 0) →
        ∀ a ∈ J, pointHom (u * v) a = 0 := fun {R _ _ u v} hu hv => by
    obtain ⟨u, rfl⟩ := exists_subgroupPoints_eq J hu
    obtain ⟨v, rfl⟩ := exists_subgroupPoints_eq J hv
    rw [← map_mul]
    exact fun _ => subgroupPoints_vanish J _
  -- invariance of `h₀` up to a power of `d`
  let B := (H ⧸ J) ⊗[k] H
  let u₁ : Points k H B :=
    subgroupPoints J (Points.ofAlgHom k (H ⧸ J) Algebra.TensorProduct.includeLeft)
  let p₁ : Points k H B := Points.ofAlgHom k H Algebra.TensorProduct.includeRight
  have hu₁ : ∀ a ∈ J, pointHom u₁ a = 0 := fun _ => subgroupPoints_vanish J _
  obtain ⟨r, hr⟩ : ∃ r : ℕ, pointHom p₁ d ^ r * pointHom (u₁ * p₁) h₀ =
      pointHom p₁ d ^ r * pointHom p₁ h₀ := by
    let L' := Localization.Away (pointHom p₁ d)
    let ι' : B →ₐ[k] L' := IsScalarTower.toAlgHom k B L'
    have h : ι' (pointHom (u₁ * p₁) h₀) = ι' (pointHom p₁ h₀) := by
      have hd' : IsUnit (pointHom (pointsMap k H ι' p₁) d) :=
        IsLocalization.Away.algebraMap_isUnit (pointHom p₁ d)
      obtain ⟨u₂, q₂, hu₂, hq₂, huq₂⟩ := hd.exists_mul_eq hd'
      obtain ⟨q₂, rfl⟩ := exists_subgroupPoints_eq I hq₂
      change pointHom (pointsMap k H ι' (u₁ * p₁)) h₀ = pointHom (pointsMap k H ι' p₁) h₀
      rw [map_mul, ← huq₂, ← mul_assoc, key q₂ hu₂, key q₂ (hmul (fun a ha => ?_) hu₂)]
      exact (congrArg ι' (hu₁ a ha)).trans (map_zero ι')
    obtain ⟨⟨_, r, rfl⟩, hr⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers (pointHom p₁ d)) L').1 h
    exact ⟨r, hr⟩
  refine ⟨r + s, d ^ r * h₀, ?_, fun {R _ _ u p} hu => ?_⟩
  · have h := key (R := H ⧸ I) (u := subgroupPoints J 1) (universalPoint k (H ⧸ I))
      fun _ => subgroupPoints_vanish J _
    rw [map_one, one_mul] at h
    rw [map_mul, map_pow, hd.mk_eq, pow_add, mul_assoc]
    exact congrArg _ h
  · obtain ⟨v, rfl⟩ := exists_subgroupPoints_eq J hu
    let ψ : B →ₐ[k] R := Algebra.TensorProduct.lift (pointHom v) (pointHom p)
      fun _ _ => Commute.all _ _
    have h₁ : pointsMap k H ψ u₁ = subgroupPoints J v := Units.ext (WithConv.ext (AlgHom.ext
      fun a => DFunLike.congr_fun (Algebra.TensorProduct.lift_comp_includeLeft (pointHom v)
        (pointHom p) fun _ _ => Commute.all _ _) (Ideal.Quotient.mk J a)))
    have h₂ : pointsMap k H ψ p₁ = p := Units.ext (WithConv.ext
      (Algebra.TensorProduct.lift_comp_includeRight (pointHom v) (pointHom p)
        fun _ _ => Commute.all _ _))
    have h := congrArg ψ hr
    rw [map_mul, map_mul, map_pow] at h
    change pointHom (pointsMap k H ψ p₁) d ^ r * pointHom (pointsMap k H ψ (u₁ * p₁)) h₀ =
      pointHom (pointsMap k H ψ p₁) d ^ r * pointHom (pointsMap k H ψ p₁) h₀ at h
    rw [map_mul, h₁, h₂] at h
    rw [map_mul, map_mul, map_pow, map_pow, hd.pointHom_mul hu, h]

end MainEquivalence
