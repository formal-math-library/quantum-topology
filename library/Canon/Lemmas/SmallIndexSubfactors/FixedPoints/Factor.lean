import Canon.Lemmas.SmallIndexSubfactors.FixedPoints.Coordinates
import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Subfactor.Extremal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Fixed points of an outer action of a finite group

For an outer action of a finite group `G` on a factor `R` of type II₁ only the scalars of `R`
commute with the fixed points of `G`. So for every subgroup `S` the fixed points `Q` of `S` form a
factor of type II₁, and the inclusion of the fixed points of `G` in `Q` is irreducible.

## Main results

* `SmallIndexSubfactors.exists_groupCoordinates`
* `SmallIndexSubfactors.eq_smul_one_of_forall_fixed_comm`
* `SmallIndexSubfactors.isIIOneFactor_of_isFixedPointAlgebra`
* `SmallIndexSubfactors.isIrreducible_of_isFixedPointAlgebra`
-/

open Subfactor

universe u v

namespace SmallIndexSubfactors

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R P Q : VonNeumannAlgebra H} {G : Type v} [Group G]
  {α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)}

/-- The action applied twice. -/
theorem action_mul_apply (g h : G) (x : R.toStarSubalgebra) : α (g * h) x = α g (α h x) := by
  rw [map_mul]; rfl

/-- The neutral element acts trivially. -/
theorem action_one_apply (x : R.toStarSubalgebra) : α 1 x = x := by
  rw [map_one]; rfl

/-- For an outer action of a finite group there are finitely many pairs `(u i, v i)` with
`∑ i, α g (v i) * u i` equal to `1` at `g = 1` and to `0` elsewhere. -/
theorem exists_groupCoordinates [Fintype G] [DecidableEq G] (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) :
    ∃ (n : ℕ) (u v : Fin n → R.toStarSubalgebra),
      ∀ g, ∑ i, α g (v i) * u i = if g = 1 then 1 else 0 := by
  have : IsSimpleRing R.toStarSubalgebra := hR.isSimpleRing
  obtain ⟨n, u, v, huv⟩ := exists_galoisCoordinates_right
    (σ := fun g => (α g : R.toStarSubalgebra ≃+* _)) Finset.univ (fun g y => map_star (α g) y)
    (fun h _ k _ hhk a ha => hα.eq_zero_of_intertwines hR.1 hhk a ha) (Finset.mem_univ 1)
  exact ⟨n, u, v, fun g => huv g (Finset.mem_univ g)⟩

/-- The sum of the translates of an element by a finite subgroup is fixed by the subgroup. -/
theorem action_sum_subgroup (S : Subgroup G) [Fintype S] (x : R.toStarSubalgebra) :
    ∀ g ∈ S, α g (∑ h : S, α h x) = ∑ h : S, α h x := fun g hg => by
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft (⟨g, hg⟩ : S)) _ _ fun h => by
    rw [Equiv.coe_mulLeft, Subgroup.coe_mul, action_mul_apply]

/-- The sum of all translates of an element is fixed by the group. -/
theorem action_sum_univ [Fintype G] (x : R.toStarSubalgebra) (g : G) :
    α g (∑ h, α h x) = ∑ h, α h x := by
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => by
    rw [Equiv.coe_mulLeft, action_mul_apply]

/-- **Only the scalars commute with the fixed points** of an outer action of a finite group on a
factor of type II₁. -/
theorem eq_smul_one_of_forall_fixed_comm [Finite G] (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) (x : R.toStarSubalgebra)
    (hx : ∀ y, (∀ g, α g y = y) → x * y = y * x) : ∃ c : ℂ, x = c • 1 := by
  classical
  have := Fintype.ofFinite G
  have : IsSimpleRing R.toStarSubalgebra := hR.isSimpleRing
  obtain ⟨n, u, v, huv⟩ := exists_groupCoordinates hα hR
  let c : G → R.toStarSubalgebra := fun g => ∑ i, α g (v i) * x * u i
  have hexp : ∀ y, x * y = ∑ g, α g y * c g := fun y => by
    calc x * y = ∑ g, x * (α g y * if g = 1 then 1 else 0) := by
          simp
      _ = ∑ i, x * (∑ g, α g (y * v i)) * u i := by
          simp only [← huv, Finset.mul_sum, Finset.sum_mul, map_mul, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ i, (∑ g, α g (y * v i)) * x * u i :=
          Finset.sum_congr rfl fun i _ => by rw [hx _ fun g => action_sum_univ (y * v i) g]
      _ = ∑ g, α g y * c g := by
          simp only [c, Finset.mul_sum, Finset.sum_mul, map_mul, mul_assoc]
          exact Finset.sum_comm
  have hint : ∀ g z, c g * z = α g z * c g := fun g z => by
    have key := eq_zero_of_forall_sum_mul_eq_zero
      (fun h => (α h : R.toStarSubalgebra ≃+* _)) Finset.univ
      (fun h _ k _ hhk a ha => hα.eq_zero_of_intertwines hR.1 hhk a ha)
      (fun h => star (α h z * c h - c h * z)) (fun y => ?_) g (Finset.mem_univ g)
    · exact (sub_eq_zero.1 (star_eq_zero.1 key)).symm
    · have hzero : ∑ h, α h (star y) * (α h z * c h - c h * z) = 0 := by
        simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_mul,
          ← hexp, sub_self]
      have e := congrArg star hzero
      simp only [star_sum, star_mul, map_star, star_star, star_zero] at e
      exact e
  have hc : ∀ g, g ≠ 1 → c g = 0 := fun g hg =>
    hα.eq_zero_of_intertwines hR.1 (Ne.symm hg) (c g) fun z => by
      simpa [action_one_apply] using hint g z
  have hx1 : x = c 1 := by
    have e := hexp 1
    rw [Finset.sum_eq_single 1 (fun g _ hg => by rw [hc g hg, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)] at e
    simpa using e
  obtain ⟨r, hr⟩ := hR.1 x.1 x.2 (VonNeumannAlgebra.mem_commutant_iff.2 fun z hz => by
    have e := hint 1 ⟨z, hz⟩
    rw [action_one_apply, ← hx1] at e
    exact (congrArg Subtype.val e).symm)
  exact ⟨r, Subtype.ext hr⟩

/-- The fixed points of a subgroup of a finite group acting outerly on a factor of type II₁ are a
factor of type II₁. -/
theorem isIIOneFactor_of_isFixedPointAlgebra [Finite G] (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) {S : Subgroup G}
    (hQ : IsFixedPointAlgebra R α (S : Set G) Q) : Q.IsIIOneFactor := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨τ, hτ⟩ := hR.2.2
  refine ⟨fun z hz hz' => ?_, fun hfin => hR.2.1 ?_, τ, hτ.of_le hQ.1⟩
  · obtain ⟨c, hc⟩ := eq_smul_one_of_forall_fixed_comm hα hR ⟨z, hQ.1 hz⟩ fun y hy =>
      Subtype.ext (VonNeumannAlgebra.mem_commutant_iff.1 hz' y.1
        ((hQ.2 y).2 fun g _ => hy g)).symm
    exact ⟨c, congrArg Subtype.val hc⟩
  · obtain ⟨n, u, v, huv⟩ := exists_groupCoordinates hα hR
    let ι : Q.toStarSubalgebra →ₗ[ℂ] R.toStarSubalgebra :=
      { toFun := fun q => ⟨q.1, hQ.1 q.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let Φ : (Fin n → Q.toStarSubalgebra) →ₗ[ℂ] R.toStarSubalgebra :=
      ∑ i, (LinearMap.mulRight ℂ (u i)).comp (ι.comp (LinearMap.proj i))
    have hsurj : Function.Surjective Φ := fun x => by
      refine ⟨fun i => ⟨(∑ h : S, α h (x * v i) : R.toStarSubalgebra),
        (hQ.2 _).2 (action_sum_subgroup S _)⟩, ?_⟩
      have : x = ∑ i, (∑ h : S, α h (x * v i)) * u i := by
        calc x = ∑ h : S, α h x * ∑ i, α h (v i) * u i := by
              simp only [huv]
              rw [Finset.sum_eq_single (1 : S) (fun h _ hh => by
                  rw [if_neg (show (h : G) ≠ 1 from fun e => hh (Subtype.ext e)), mul_zero])
                (fun h => absurd (Finset.mem_univ _) h)]
              simp
          _ = _ := by
              simp only [Finset.mul_sum, Finset.sum_mul, map_mul, mul_assoc]
              exact Finset.sum_comm
      conv_rhs => rw [this]
      simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
      rfl
    exact Module.Finite.of_surjective Φ hsurj

/-- The fixed points of a finite group acting outerly on a factor of type II₁ have trivial
relative commutant in the fixed points of a subgroup. -/
theorem isIrreducible_of_isFixedPointAlgebra [Finite G] (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) {S : Subgroup G} (hP : IsFixedPointAlgebra R α Set.univ P)
    (hQ : IsFixedPointAlgebra R α (S : Set G) Q) : IsIrreducible P Q := by
  refine ⟨fun x hx => (hQ.2 ⟨x, hP.1 hx⟩).2 fun g _ => (hP.2 ⟨x, hP.1 hx⟩).1 hx g trivial,
    fun x hx hx' => ?_⟩
  obtain ⟨c, hc⟩ := eq_smul_one_of_forall_fixed_comm hα hR ⟨x, hQ.1 hx⟩ fun y hy =>
    Subtype.ext (VonNeumannAlgebra.mem_commutant_iff.1 hx' y.1
      ((hP.2 y).2 fun g _ => hy g)).symm
  exact ⟨c, congrArg Subtype.val hc⟩

end SmallIndexSubfactors
