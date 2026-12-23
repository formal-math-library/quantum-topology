/-
Generators of twisted cohomology after induction to a larger group.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Survival.Transfer
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.SmallCochains
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Isotropic
import Canon.Lemmas.TopologicalFour.LTwoSignature.NerveCohomology
import Canon.Lemmas.TopologicalFour.LTwoSignature.PairCocycle

/-!
# Induction of twisted cohomology to a larger group

The system of a compact manifold takes values in a subgroup `H` of `Γ`.  The round trip through a
fine nerve changes a cocycle over `ℂ[Γ]` by a coboundary into one whose values meet only finitely
many cosets of `H`, which is then a combination of its coset coordinates, cocycles over `ℂ[H]`.  So
a class that generates over `ℂ[H]` generates over `ℂ[Γ]`.

## Main results

* `FarTopology.Rank.exists_generation_induced`: the generator stays a generator.
-/

open CategoryTheory Simplicial AlgebraicTopology GroupRing SingularSimplex MulOpposite
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open TopologicalFour.LTwo

noncomputable section

namespace FarTopology.Rank

variable {Γ H : Type} [Group Γ] [CommGroup H] {f : H →* Γ}

/-- The elements of the group algebra supported in the cosets `f(H) g`, `g ∈ T`. -/
def cosetSupported (f : H →* Γ) (T : Finset Γ) : AddSubgroup (MonoidAlgebra ℂ Γ) where
  carrier := {r | ∀ x, (∀ g ∈ T, x * g⁻¹ ∉ f.range) → r.coeff x = 0}
  zero_mem' _ _ := rfl
  add_mem' {r t} hr ht x hx := by simp [hr x hx, ht x hx]
  neg_mem' {r} hr x hx := by simp [hr x hx]

/-- Multiplication by an element of the subgroup keeps the cosets. -/
theorem single_mul_mem_cosetSupported {T : Finset Γ} (h : H) {r : MonoidAlgebra ℂ Γ}
    (hr : r ∈ cosetSupported f T) : MonoidAlgebra.single (f h) 1 * r ∈ cosetSupported f T :=
  fun x hx => by
    rw [MonoidAlgebra.coeff_single_mul_apply, one_mul]
    refine hr _ fun g hg hmem => hx g hg ?_
    have := f.range.mul_mem ⟨h, rfl⟩ hmem
    rwa [← mul_assoc, mul_inv_cancel_left] at this

/-- Finitely many elements are supported in finitely many disjoint cosets. -/
theorem exists_cosetSupported {ι : Type*} [Finite ι] (v : ι → MonoidAlgebra ℂ Γ) :
    ∃ T : Finset Γ, (∀ g ∈ T, ∀ g' ∈ T, g * g'⁻¹ ∈ f.range → g = g') ∧
      ∀ i, v i ∈ cosetSupported f T := by
  classical
  have := Fintype.ofFinite ι
  let rep : Γ → Γ := fun x => Quotient.out (Quotient.mk (QuotientGroup.rightRel f.range) x)
  have hrep : ∀ x, x * (rep x)⁻¹ ∈ f.range := fun x =>
    QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel f.range) x)
  refine ⟨Finset.univ.biUnion fun i => (v i).coeff.support.image rep, fun g hg g' hg' h => ?_,
    fun i x hx => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hg
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨i', -, hi'⟩ := Finset.mem_biUnion.1 hg'
    obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 hi'
    refine congrArg Quotient.out (Quotient.sound (QuotientGroup.rightRel_apply.2 ?_))
    have := f.range.inv_mem (f.range.mul_mem (f.range.mul_mem (hrep x) h)
      (f.range.inv_mem (hrep x')))
    simpa [mul_assoc] using this
  · by_contra hne
    exact hx (rep x) (Finset.mem_biUnion.2
      ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨x, Finsupp.mem_support_iff.2 hne, rfl⟩⟩) (hrep x)

/-- An element supported in disjoint cosets is the sum of its coordinates. -/
theorem eq_sum_coordinates (hf : Function.Injective f) {T : Finset Γ}
    (hT : ∀ g ∈ T, ∀ g' ∈ T, g * g'⁻¹ ∈ f.range → g = g') {r : MonoidAlgebra ℂ Γ}
    (hr : r ∈ cosetSupported f T) :
    r = ∑ g ∈ T, MonoidAlgebra.mapDomainRingHom ℂ f
      (MonoidAlgebra.comapDomain f hf (r * MonoidAlgebra.single g⁻¹ 1)) *
        MonoidAlgebra.single g 1 := by
  classical
  have hterm : ∀ g x : Γ, (MonoidAlgebra.mapDomainRingHom ℂ f
      (MonoidAlgebra.comapDomain f hf (r * MonoidAlgebra.single g⁻¹ 1)) *
        MonoidAlgebra.single g 1).coeff x = if x * g⁻¹ ∈ f.range then r.coeff x else 0 := by
    intro g x
    rw [MonoidAlgebra.coeff_mul_single_apply, mul_one, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.coeff_mapDomain]
    split_ifs with hx
    · obtain ⟨k, hk⟩ := hx
      rw [← hk, Finsupp.mapDomain_apply hf]
      simp [hk, inv_mul_cancel_right]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨k, hk⟩ => hx ⟨k, hk⟩]
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun x => ?_)
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [hterm]
  by_cases hx : ∃ g ∈ T, x * g⁻¹ ∈ f.range
  · obtain ⟨g, hg, hxg⟩ := hx
    rw [Finset.sum_eq_single g (fun g' hg' hne => if_neg fun h => hne ?_) (fun h => absurd hg h),
      if_pos hxg]
    refine hT _ hg' _ hg ?_
    have := f.range.mul_mem (f.range.inv_mem h) hxg
    simpa [mul_assoc] using this
  · push Not at hx
    rw [Finset.sum_eq_zero fun g hg => if_neg (hx g hg), hr x hx]

variable {X : Type} [MetricSpace X] [CompactSpace X] {aH : singularCochain X H 1}

/-- The coefficients `ℂ[Γ]` as a module over `H`. -/
abbrev inducedAct (f : H →* Γ) : H →* AddMonoid.End (MonoidAlgebra ℂ Γ) :=
  (groupAlgebraAct Γ).comp f

/-- The coboundary of a system of `H` in the coefficients of `Γ`. -/
theorem equivariantCoboundary_eq_cobdry_inducedAct {X : Type} [TopologicalSpace X]
    {aH : singularCochain X H 1} (ha : IsGroupCocycle aH) {n : ℕ}
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) n) :
    equivariantCoboundary (fun σ => f (aH σ)) φ = Twisted.cobdry (inducedAct f) aH φ := by
  have ha' : IsGroupCocycle fun σ => f (aH σ) := fun σ => by
    have := congrArg f (ha σ)
    rwa [map_mul] at this
  rw [equivariantCoboundary_eq_cobdry ha']
  funext σ
  simp only [Twisted.cobdry, Twisted.bdryOne, map_sum, map_zsmul, Twisted.ev_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Twisted.label, MonoidHom.comp_apply]

/-- **Induction.** A cocycle that generates over `ℂ[H]` modulo coboundaries generates over
`ℂ[Γ]`. -/
theorem exists_generation_induced {m : ℕ} (hX : IsTopologicalManifold m X)
    (ha : IsGroupCocycle aH) (hf : Function.Injective f) {k : ℕ}
    {ε : singularCochain X (MonoidAlgebra ℂ H) (k + 1)}
    (hgen : ∀ v : singularCochain X (MonoidAlgebra ℂ H) (k + 1),
      equivariantCoboundary aH v = 0 →
        ∃ (r : MonoidAlgebra ℂ H) (b : singularCochain X (MonoidAlgebra ℂ H) k),
          v = op r • ε + equivariantCoboundary aH b)
    (v : singularCochain X (MonoidAlgebra ℂ Γ) (k + 1))
    (hv : equivariantCoboundary (fun σ => f (aH σ)) v = 0) :
    ∃ (r : MonoidAlgebra ℂ Γ) (b : singularCochain X (MonoidAlgebra ℂ Γ) k),
      v = op r • mapCochain f ε + equivariantCoboundary (fun σ => f (aH σ)) b := by
  classical
  have ha' := isCocycle_of_isGroupCocycle ha
  rcases isEmpty_or_nonempty X with hempty | hne
  · exact ⟨0, 0, funext fun σ => isEmptyElim (toMap σ (stdSimplex.vertex 0))⟩
  obtain ⟨ρ, hρ, c, hc, hac⟩ := exists_pairCocycle hX ha'
  obtain ⟨N⟩ := exists_nerve hX (ε := ρ / 8) (by linarith)
  have hv' : Twisted.cobdry (inducedAct f) aH v = 0 := by
    rw [← equivariantCoboundary_eq_cobdry_inducedAct ha]; exact hv
  obtain ⟨ψ, hψ⟩ := N.exists_extendCochain_restrictCochain (act := inducedAct f) (by linarith)
    (by linarith) hc hac ha' hv'
  rw [← equivariantCoboundary_eq_cobdry_inducedAct ha] at hψ
  obtain ⟨T, hT, hw⟩ := exists_cosetSupported (f := f) (N.restrictCochain (inducedAct f) c v)
  set v' := N.extendCochain (inducedAct f) c aH (N.restrictCochain (inducedAct f) c v) with hv'def
  have hsupp : ∀ σ, v' σ ∈ cosetSupported f T := fun σ => by
    simp only [hv'def, Nerve.extendCochain, Twisted.smallCochain, Twisted.ev,
      Finsupp.linearCombination_apply]
    refine AddSubgroup.sum_mem _ fun p _ => AddSubgroup.zsmul_mem _
      (single_mul_mem_cosetSupported _ ?_) _
    exact AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _
      (single_mul_mem_cosetSupported _ (hw j)) _
  have hv'0 : equivariantCoboundary (fun σ => f (aH σ)) v' = 0 := by
    rw [hψ, ← twistedCoboundary_apply, map_add, twistedCoboundary_apply, twistedCoboundary_apply,
      twistedCoboundary_twistedCoboundary (fun σ => by
        have := congrArg f (ha σ)
        rwa [map_mul] at this), hv, add_zero]
  choose r b hrb using fun g =>
    hgen (cosetCoordinate hf g v') (equivariantCoboundary_cosetCoordinate hf g v' hv'0)
  have hsum : v' = ∑ g ∈ T,
      op (MonoidAlgebra.single g (1 : ℂ)) • mapCochain f (cosetCoordinate hf g v') := by
    funext σ
    rw [Finset.sum_apply]
    conv_lhs => rw [eq_sum_coordinates hf hT (hsupp σ)]
    rfl
  refine ⟨∑ g ∈ T, MonoidAlgebra.mapDomainRingHom ℂ f (r g) * MonoidAlgebra.single g 1,
    (∑ g ∈ T, op (MonoidAlgebra.single g (1 : ℂ)) • mapCochain f (b g)) - ψ, ?_⟩
  have hmap : ∀ g, mapCochain f (cosetCoordinate hf g v') =
      op (MonoidAlgebra.mapDomainRingHom ℂ f (r g)) • mapCochain f ε +
        equivariantCoboundary (fun σ => f (aH σ)) (mapCochain f (b g)) := fun g => by
    rw [equivariantCoboundary_mapCochain, hrb g]
    funext σ
    simp only [mapCochain, Pi.add_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, unop_op,
      map_add, map_mul]
  have hv2 : v = v' - equivariantCoboundary (fun σ => f (aH σ)) ψ := by
    rw [hψ, add_sub_cancel_right]
  rw [← twistedCoboundary_apply, map_sub, map_sum, hv2, hsum,
    show ∀ x : Γ → MonoidAlgebra ℂ Γ, op (∑ g ∈ T, x g) = ∑ g ∈ T, op (x g) from fun x =>
      map_sum (MulOpposite.opAddEquiv (α := MonoidAlgebra ℂ Γ)) x T, Finset.sum_smul]
  simp only [map_smul, twistedCoboundary_apply, hmap, smul_add, Finset.sum_add_distrib,
    MulOpposite.op_mul, mul_smul]
  abel

end FarTopology.Rank

end
