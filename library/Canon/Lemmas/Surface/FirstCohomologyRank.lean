/-
The rank of the group of classes of maps to the circle on a compact surface of finite type.
-/
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeGenus

/-!
# The first cohomology of a compact surface of finite type

For a space `X` the group `Bruschlinsky.H1 X` of continuous maps to the circle modulo the maps
with a continuous logarithm is the first cohomology group with integer coefficients.  On a
compact connected orientable surface of genus `g` with `n` boundary circles it is free of rank
`2 g + n - 1` if `n > 0` and of rank `2 g` if `n = 0`.

The proof is on a connected two-dimensional bordism `W`.  The degrees along the end circles map
the classes onto the families of integers whose signed sum vanishes
(`BordismB.HasGenus.isSurface`), a group of rank one less than the number of end circles, and
the kernel is the group whose rank is twice the genus.  The type of the bordism is
`(genus, number of end circles, 0)` (`BordismB.isTyped`), and a space has at most one type
(`Surface.IsOfType.genus_unique`, `BordismB.endCount_eq_of_isOfType`).

## Main results

* `BordismB.finrank_H1_of_connectedSpace`: the rank of the classes of maps to the circle on a
  connected two-dimensional bordism.
* `Surface.IsOfType.finrank_H1_of_homeomorph`: the rank on a surface of type `(g, n, 0)` that is
  homeomorphic to a two-dimensional bordism.
* `Surface.IsOfType.finrank_H1`: the rank on every surface of type `(g, n, 0)`, which has a
  bordism model (`Surface.IsOfType.exists_bordism`).
-/

open Set Module

/-- A linear map of abelian groups with finitely generated kernel and range has a finitely
generated source, whose rank is the sum of the ranks of the kernel and of the range. -/
theorem LinearMap.finite_and_finrank_eq_of_ker_of_range {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] (f : M →ₗ[ℤ] N) [Module.Finite ℤ (LinearMap.ker f)]
    [Module.Finite ℤ (LinearMap.range f)] :
    Module.Finite ℤ M ∧
      finrank ℤ M = finrank ℤ (LinearMap.ker f) + finrank ℤ (LinearMap.range f) := by
  have : Module.Finite ℤ (M ⧸ LinearMap.ker f) := Module.Finite.equiv f.quotKerEquivRange.symm
  have hfin : Module.Finite ℤ M := Module.Finite.of_submodule_quotient (LinearMap.ker f)
  refine ⟨hfin, ?_⟩
  have h := (LinearMap.ker f).finrank_quotient_add_finrank
  rw [f.quotKerEquivRange.finrank_eq] at h
  omega

namespace BordismB

open Bruschlinsky ClosedOrientedManifold

variable {M N : ClosedOrientedManifold 1}

/-- The degrees of a class of maps to the circle along the end circles of a two-dimensional
bordism. -/
noncomputable def endDegree (W : BordismB M N) : H1 W.carrier →ₗ[ℤ]
    (ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier → ℤ) :=
  LinearMap.pi fun i => degree (endCircles W i)

/-- The value of the family of degrees along the end circles. -/
@[simp]
theorem endDegree_apply (W : BordismB M N) (α : H1 W.carrier)
    (i : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier) :
    endDegree W α i = degree (endCircles W i) α :=
  rfl

/-- The classes with all degrees along the end circles zero. -/
theorem ker_endDegree (W : BordismB M N) :
    LinearMap.ker (endDegree W) = kernel (endCircles W) := by
  ext α
  rw [LinearMap.mem_ker, mem_kernel, funext_iff]
  rfl

/-- The signed sum of a family of integers indexed by the end circles of a bordism: incoming
circles count with the sign `1`, outgoing circles with the sign `-1`. -/
noncomputable def signedSum (M N : ClosedOrientedManifold 1) :
    (ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier → ℤ) →ₗ[ℤ] ℤ :=
  ∑ i, endSign M N i • LinearMap.proj i

/-- The value of the signed sum. -/
theorem signedSum_apply (d : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier → ℤ) :
    signedSum M N d = ∑ i, endSign M N i * d i := by
  simp [signedSum]

/-- The sign of an end circle squares to one. -/
theorem endSign_mul_self (i : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier) :
    endSign M N i * endSign M N i = 1 := by
  rcases i with i | i <;> simp

/-- The families with signed sum zero, indexed by a nonempty set of end circles, form a group of
rank one less than the number of circles. -/
theorem finrank_ker_signedSum
    [Nonempty (ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier)] :
    finrank ℤ (LinearMap.ker (signedSum M N)) + 1 =
      Fintype.card (ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier) := by
  obtain ⟨i₀⟩ := ‹Nonempty (ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier)›
  have hsurj : LinearMap.range (signedSum M N) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun z => ⟨Pi.single i₀ (endSign M N i₀ * z), ?_⟩
    rw [signedSum_apply, Finset.sum_eq_single i₀ (fun b _ hb => by simp [Pi.single_eq_of_ne hb])
      (fun h => absurd (Finset.mem_univ i₀) h), Pi.single_eq_same, ← mul_assoc, endSign_mul_self,
      one_mul]
  obtain ⟨-, h⟩ := (signedSum M N).finite_and_finrank_eq_of_ker_of_range
  rw [hsurj, finrank_top, finrank_self, Module.finrank_pi] at h
  exact h.symm

/-- On a connected two-dimensional bordism the families of degrees of the classes along the end
circles are the families with signed sum zero. -/
theorem range_endDegree (W : BordismB M N) [ConnectedSpace W.carrier] :
    LinearMap.range (endDegree W) = LinearMap.ker (signedSum M N) := by
  obtain ⟨x⟩ : Nonempty W.carrier := inferInstance
  ext d
  rw [LinearMap.mem_range, LinearMap.mem_ker, signedSum_apply]
  have h := (hasGenus W).isSurface.exists_degree_iff d
  have hfilter : ∀ v : ConnectedComponents W.carrier,
      (Finset.univ.filter fun i => ConnectedComponents.mk (endCircles W i 1) = v) =
        Finset.univ := fun v =>
    Finset.filter_true_of_mem fun i _ => Subsingleton.elim _ _
  constructor
  · rintro ⟨α, rfl⟩
    have h' := h.1 ⟨α, fun i => rfl⟩ (ConnectedComponents.mk x)
    rwa [hfilter] at h'
  · intro hd
    obtain ⟨α, hα⟩ := h.2 fun v => by rwa [hfilter]
    exact ⟨α, funext hα⟩

/-- **The first cohomology of a connected two-dimensional bordism.**  The classes of maps to the
circle form a finitely generated abelian group, of rank `2 g + n - 1` if the number `n` of end
circles is positive and of rank `2 g` if there are none, where `g` is the genus. -/
theorem finrank_H1_of_connectedSpace (W : BordismB M N) [ConnectedSpace W.carrier]
    (c : ConnectedComponents W.carrier) :
    Module.Finite ℤ (H1 W.carrier) ∧
      (0 < endCount W c → finrank ℤ (H1 W.carrier) + 1 = 2 * genus W c + endCount W c) ∧
      (endCount W c = 0 → finrank ℤ (H1 W.carrier) = 2 * genus W c) := by
  have hk : Module.Finite ℤ (LinearMap.ker (endDegree W)) := by
    rw [ker_endDegree]
    exact (hasGenus W).isSurface.finite_kernel
  obtain ⟨hfin, hrank⟩ := (endDegree W).finite_and_finrank_eq_of_ker_of_range
  have hg : genusModule W c = LinearMap.ker (endDegree W) := by
    have hu : (ConnectedComponents.mk : W.carrier → ConnectedComponents W.carrier) ⁻¹' {c} =
        univ :=
      eq_univ_of_forall fun y => Subsingleton.elim _ _
    rw [genusModule, kernelAt, hu, supported_univ, inf_top_eq, ker_endDegree]
  have he := (hasGenus W).even c
  rw [hg] at he
  have hgen : 2 * genus W c = finrank ℤ (LinearMap.ker (endDegree W)) := by
    rw [genus, hg]
    obtain ⟨k, hk'⟩ := he
    omega
  rw [endCount_of_connectedSpace W c, ← Fintype.card_sum, hgen, hrank, range_endDegree]
  refine ⟨hfin, fun hpos => ?_, fun hzero => ?_⟩
  · have : Nonempty (ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier) :=
      Fintype.card_pos_iff.1 hpos
    have h := finrank_ker_signedSum (M := M) (N := N)
    omega
  · have : IsEmpty (ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier) :=
      Fintype.card_eq_zero_iff.1 hzero
    have h : finrank ℤ (LinearMap.ker (signedSum M N)) = 0 := finrank_zero_of_subsingleton
    exact Nat.le_antisymm (add_le_of_le_of_nonpos le_rfl h.le) (Nat.le_add_right _ _)

end BordismB

namespace Surface

open Bruschlinsky BordismB

/-- **The first cohomology of a surface of finite type with a bordism model.**  Let `S` be a
compact orientable surface of genus `g` with `n` boundary circles that is homeomorphic to a
two-dimensional bordism.  The classes of maps from `S` to the circle form a finitely generated
abelian group, of rank `2 g + n - 1` if `n > 0` and of rank `2 g` if `n = 0`. -/
theorem IsOfType.finrank_H1_of_homeomorph {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (hS : IsOfType S g n 0) {M N : ClosedOrientedManifold 1} (W : BordismB M N)
    (e : W.carrier ≃ₜ S) :
    Module.Finite ℤ (H1 S) ∧ (0 < n → finrank ℤ (H1 S) + 1 = 2 * g + n) ∧
      (n = 0 → finrank ℤ (H1 S) = 2 * g) := by
  have := hS.connectedSpace
  have : ConnectedSpace W.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨y⟩ : Nonempty S := inferInstance
  set c : ConnectedComponents W.carrier := ConnectedComponents.mk (e.symm y) with hc
  have hfib : (ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) = univ :=
    eq_univ_of_forall fun y => Subsingleton.elim _ _
  have hS' : IsOfType ↥(ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) g n 0 :=
    hS.of_homeomorph
      (((Homeomorph.setCongr hfib).trans (Homeomorph.Set.univ W.carrier)).trans e).symm
  have hg : g = genus W c := hS'.genus_unique (isTyped W c)
  have hn : n = endCount W c := endCount_eq_of_isOfType W c hS'
  obtain ⟨hfin, hpos, hzero⟩ := finrank_H1_of_connectedSpace W c
  have hr : finrank ℤ (H1 S) = finrank ℤ (H1 W.carrier) := (pullbackEquiv e).finrank_eq
  rw [hr, hg, hn]
  exact ⟨Module.Finite.equiv (pullbackEquiv e).symm, hpos, hzero⟩

/-- **The first cohomology of a surface of finite type.**  On a compact orientable surface of
genus `g` with `n` boundary circles the classes of maps to the circle form a finitely generated
abelian group, of rank `2 g + n - 1` if `n > 0` and of rank `2 g` if `n = 0`. -/
theorem IsOfType.finrank_H1 {S : Type*} [TopologicalSpace S] {g n : ℕ} (hS : IsOfType S g n 0) :
    Module.Finite ℤ (H1 S) ∧ (0 < n → finrank ℤ (H1 S) + 1 = 2 * g + n) ∧
      (n = 0 → finrank ℤ (H1 S) = 2 * g) := by
  obtain ⟨N, W, ⟨e⟩⟩ := hS.exists_bordism
  exact hS.finrank_H1_of_homeomorph W e

end Surface
