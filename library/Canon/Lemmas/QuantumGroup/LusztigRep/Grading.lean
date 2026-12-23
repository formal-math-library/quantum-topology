/-
The grading of an object of `Rep_q(G)`: projections onto the graded pieces, finiteness.
-/
import Canon.QuantumGroup.LusztigRep
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The grading of an object of `Rep_q(G)`

An object `V` of `Rep_q(G)` is the direct sum of its graded pieces `V.weight x`.  This file
gives the tools to use that:

* `LusztigRep.linearMap_ext`: two linear maps from `V` that agree on every graded piece are
  equal;
* `LusztigRep.proj V x`: the projection of `V` onto the graded piece of degree `x`;
* `LusztigRep.exists_finset_weight`, `LusztigRep.sum_proj`: a finitely generated object is the
  sum of finitely many graded pieces, and every vector is the sum of its components there;
* `LusztigRep.finite_rho_E`, `LusztigRep.finite_rho_F`: on a finitely generated object only
  finitely many divided powers `E_i^(r)`, `F_i^(r)` act by a non-zero map.
-/

universe u

namespace QuantumGroup

namespace LusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (V : LusztigRep G k q)

/-- Two linear maps from an object of `Rep_q(G)` that agree on every graded piece are equal. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module k M] {f g : V.V →ₗ[k] M}
    (h : ∀ x, ∀ v ∈ V.weight x, f v = g v) : f = g := by
  have hle : (⨆ x, V.weight x) ≤ LinearMap.eqLocus f g :=
    iSup_le fun x v hv => h x v hv
  rw [V.iSup_weight] at hle
  exact LinearMap.ext fun v => hle Submodule.mem_top

/-- The graded piece of degree `x` and the sum of the other graded pieces are complementary. -/
theorem isCompl_weight (x : Λ) : IsCompl (V.weight x) (⨆ (y) (_ : y ≠ x), V.weight y) :=
  ⟨V.iSupIndep_weight x, codisjoint_iff.2 ((iSup_split_single V.weight x).symm.trans
    V.iSup_weight)⟩

/-- The projection of an object of `Rep_q(G)` onto its graded piece of degree `x`, along the
other graded pieces. -/
noncomputable def proj (x : Λ) : V.V →ₗ[k] V.V :=
  (V.weight x).projection (⨆ (y) (_ : y ≠ x), V.weight y) (V.isCompl_weight x)

/-- The component of degree `x` of a vector lies in the graded piece of degree `x`. -/
theorem proj_mem (x : Λ) (v : V.V) : V.proj x v ∈ V.weight x :=
  Submodule.projection_apply_mem _ v

/-- The projection onto the graded piece of degree `x` fixes the vectors of degree `x`. -/
theorem proj_of_mem {x : Λ} {v : V.V} (hv : v ∈ V.weight x) : V.proj x v = v :=
  Submodule.projection_apply_of_mem_left _ hv

/-- The projection onto the graded piece of degree `x` kills the vectors of any other degree. -/
theorem proj_of_mem_of_ne {x y : Λ} {v : V.V} (hv : v ∈ V.weight y) (h : y ≠ x) :
    V.proj x v = 0 :=
  Submodule.projection_apply_of_mem_right _
    (le_iSup₂ (f := fun (y : Λ) (_ : y ≠ x) => V.weight y) y h hv)

/-- The projection onto a graded piece is idempotent. -/
theorem proj_comp_proj (x : Λ) : V.proj x ∘ₗ V.proj x = V.proj x :=
  LinearMap.ext fun v => V.proj_of_mem (V.proj_mem x v)

/-- A finitely generated object of `Rep_q(G)` is the sum of finitely many of its graded
pieces. -/
theorem exists_finset_weight [Module.Finite k V.V] :
    ∃ S : Finset Λ, ⨆ x ∈ S, V.weight x = ⊤ := by
  have hc : IsCompactElement (⊤ : Submodule k V.V) :=
    (Submodule.fg_iff_compact ⊤).1 Module.Finite.fg_top
  obtain ⟨S, hS⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _ hc V.weight
    V.iSup_weight.ge
  exact ⟨S, top_le_iff.1 hS⟩

/-- Two linear maps from an object of `Rep_q(G)` that is the sum of the graded pieces of degree
in `S` are equal if they agree on these graded pieces. -/
theorem linearMap_ext_of_finset {M : Type*} [AddCommGroup M] [Module k M] {S : Finset Λ}
    (hS : ⨆ x ∈ S, V.weight x = ⊤) {f g : V.V →ₗ[k] M}
    (h : ∀ x ∈ S, ∀ v ∈ V.weight x, f v = g v) : f = g := by
  have hle : (⨆ x ∈ S, V.weight x) ≤ LinearMap.eqLocus f g :=
    iSup₂_le fun x hx v hv => h x hx v hv
  rw [hS] at hle
  exact LinearMap.ext fun v => hle Submodule.mem_top

/-- If an object of `Rep_q(G)` is the sum of the graded pieces of degree in `S`, the projections
onto these graded pieces add up to the identity. -/
theorem sum_proj {S : Finset Λ} (hS : ⨆ x ∈ S, V.weight x = ⊤) :
    ∑ x ∈ S, V.proj x = LinearMap.id := by
  classical
  refine V.linearMap_ext_of_finset hS fun y hy v hv => ?_
  rw [LinearMap.sum_apply, Finset.sum_eq_single y, V.proj_of_mem hv, LinearMap.id_apply]
  · exact fun x _ hxy => V.proj_of_mem_of_ne hv (Ne.symm hxy)
  · exact fun h => absurd hy h

/-- On a finitely generated object of `Rep_q(G)` only finitely many divided powers `E_i^(r)` act
by a non-zero map. -/
theorem finite_rho_E [Module.Finite k V.V] (i : I) :
    {r : ℕ | V.ρ (RestrictedUq.E G.latticeDatum k q i r) ≠ 0}.Finite := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule k V.V).FG)
  refine ((s.finite_toSet.biUnion fun v _ => V.finite_E i v)).subset fun r hr => ?_
  by_contra hcon
  refine hr (LinearMap.ext fun v => ?_)
  have hle : Submodule.span k (s : Set V.V) ≤
      LinearMap.ker (V.ρ (RestrictedUq.E G.latticeDatum k q i r)) :=
    Submodule.span_le.2 fun w hw => by
      by_contra hne
      exact hcon (Set.mem_biUnion hw hne)
  rw [hs] at hle
  exact hle Submodule.mem_top

/-- On a finitely generated object of `Rep_q(G)` only finitely many divided powers `F_i^(r)` act
by a non-zero map. -/
theorem finite_rho_F [Module.Finite k V.V] (i : I) :
    {r : ℕ | V.ρ (RestrictedUq.F G.latticeDatum k q i r) ≠ 0}.Finite := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule k V.V).FG)
  refine ((s.finite_toSet.biUnion fun v _ => V.finite_F i v)).subset fun r hr => ?_
  by_contra hcon
  refine hr (LinearMap.ext fun v => ?_)
  have hle : Submodule.span k (s : Set V.V) ≤
      LinearMap.ker (V.ρ (RestrictedUq.F G.latticeDatum k q i r)) :=
    Submodule.span_le.2 fun w hw => by
      by_contra hne
      exact hcon (Set.mem_biUnion hw hne)
  rw [hs] at hle
  exact hle Submodule.mem_top

end LusztigRep

end QuantumGroup
