/-
Lowest weight vectors of unshaded annular Temperley–Lieb representations.
-/
import Canon.PlanarAlgebra.AnnularTL.CellModule
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.Elementary
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lowest weight vectors of unshaded representations

At the lowest weight `k` of a finite-dimensional irreducible representation of the unshaded
category there is an eigenvector `ξ` of the rotation by one point, or, if `k = 0`, of the closed
curve around the hole. Diagrams that do not send all `2k` curves across kill it, and its images
under diagrams span every space.

## Main results

* `AnnularTL.HilbertRep.mapDiagram_eq_zero_of_throughCount_ne`.
* `AnnularTL.HilbertRep.exists_rotation_eigenvector`,
  `AnnularTL.HilbertRep.exists_concentric_eigenvector`.
* `AnnularTL.HilbertRep.mapDiagram_deleteLoops`: closed curves act by powers of the eigenvalue.
* `AnnularTL.HilbertRep.span_mapDiagram_eq_top`: the images of a nonzero vector span.
-/

universe u

namespace AnnularTL

namespace HilbertRep

variable {δ : ℝ} (V : UnshadedRep.{u} δ)

/-- The operator of a diagram of the unshaded category. -/
def mapDiagram {a b : ℕ} (D : Diagram (2 * a) (2 * b)) : V.space a →L[ℂ] V.space b :=
  V.map ⟨D, trivial⟩

/-- The operators of two diagrams compose to that of the composite, times a power of `δ`. -/
theorem mapDiagram_comp {a b c : ℕ} (E : Diagram (2 * b) (2 * c)) (D : Diagram (2 * a) (2 * b))
    (v : V.space a) :
    V.mapDiagram E (V.mapDiagram D v) = (δ : ℂ) ^ E.circles D • V.mapDiagram (E.comp D) v :=
  DFunLike.congr_fun (V.map_comp ⟨E, trivial⟩ ⟨D, trivial⟩ trivial) v

/-- The radial diagram acts as the identity. -/
theorem mapDiagram_id (a : ℕ) (v : V.space a) : V.mapDiagram (Diagram.id (2 * a)) v = v :=
  DFunLike.congr_fun (V.map_id a trivial) v

/-- Where all smaller objects have zero spaces, a diagram in which some inner point's curve does
not cross acts as zero. -/
theorem mapDiagram_eq_zero_of_throughCount_ne {k m : ℕ}
    (hlow : ∀ j < k, Subsingleton (V.space j)) (D : Diagram (2 * k) (2 * m))
    (h : D.throughCount ≠ 2 * k) : V.mapDiagram D = 0 := by
  obtain ⟨u, hu⟩ := D.exists_arc_eq_shift_one_of_throughCount_ne h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := u.2.pos; omega⟩
  obtain ⟨a, E, harc, hc, he, hl₀, hl⟩ := Diagram.exists_cap_factorisation (n := 2 * j) D hu
  let C : Diagram (2 * (j + 1)) (2 * j) := (Diagram.lastCap (2 * j)).shiftInner a
  have hD : E.comp C = D := by
    refine Diagram.ext (funext harc) ?_
    show ((Diagram.lastCap (2 * j)).shiftInner a).loops + E.loops +
      Gluing.essentialCircles E ((Diagram.lastCap (2 * j)).shiftInner a) = D.loops
    rw [hl₀, he, hl]
    omega
  have := hlow j (Nat.lt_succ_self j)
  ext v
  have h₁ := V.mapDiagram_comp E C v
  rw [hD, show E.circles C = 0 from hc, pow_zero, one_smul, Subsingleton.elim (V.mapDiagram C v) 0,
    map_zero] at h₁
  exact h₁.symm

/-- A nonzero vector whose space is the first nonzero one has images that span every space, if
the representation is finite-dimensional and irreducible. -/
theorem span_mapDiagram_eq_top (hfd : V.IsFiniteDimensional) (hirr : V.IsIrreducible) {k : ℕ}
    {ξ : V.space k} (hξ : ξ ≠ 0) (m : ℕ) :
    Submodule.span ℂ (Set.range fun D : Diagram (2 * k) (2 * m) => V.mapDiagram D ξ) = ⊤ := by
  have := hfd
  let W : ∀ m, Submodule ℂ (V.space m) := fun m =>
    Submodule.span ℂ (Set.range fun D : Diagram (2 * k) (2 * m) => V.mapDiagram D ξ)
  have hinv : V.IsInvariantFamily W := by
    refine ⟨fun m => ?_, fun a b T v hv => ?_⟩
    · have := hfd m
      exact (W m).closed_of_finiteDimensional
    · have hle : W a ≤ (W b).comap (V.map T).toLinearMap := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨D, rfl⟩
        show V.map T (V.mapDiagram D ξ) ∈ W b
        rw [show V.map T (V.mapDiagram D ξ) = V.mapDiagram T.1 (V.mapDiagram D ξ) from rfl,
          V.mapDiagram_comp]
        exact (W b).smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
      exact hle hv
  rcases hirr.2 W hinv with h | h
  · exfalso
    have hmem : ξ ∈ W k := Submodule.subset_span ⟨Diagram.id _, V.mapDiagram_id k ξ⟩
    rw [h k, Submodule.mem_bot] at hmem
    exact hξ hmem
  · exact h m

/-- The rotation by one point has an eigenvector with nonzero eigenvalue in every nonzero
finite-dimensional space. -/
theorem exists_rotation_eigenvector (hfd : V.IsFiniteDimensional) (k : ℕ)
    (hk : Nontrivial (V.space k)) :
    ∃ (z : ℂ) (ξ : V.space k), z ≠ 0 ∧ ξ ≠ 0 ∧
      V.mapDiagram (Diagram.rotation (2 * k) 1) ξ = z • ξ := by
  have := hfd k
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue
    (V.mapDiagram (Diagram.rotation (2 * k) 1)).toLinearMap
  obtain ⟨ξ, hξ⟩ := hz.exists_hasEigenvector
  have he : V.mapDiagram (Diagram.rotation (2 * k) 1) ξ = z • ξ := hξ.apply_eq_smul
  refine ⟨z, ξ, ?_, hξ.2, he⟩
  rintro rfl
  have h := V.mapDiagram_comp (Diagram.rotation (2 * k) (-1)) (Diagram.rotation (2 * k) 1) ξ
  rw [he, zero_smul, map_zero, (Diagram.rotation_comp_rotation _ _).2,
    (Diagram.rotation_comp_rotation _ _).1, pow_zero, one_smul,
    show (-1 : ℤ) + 1 = 0 by ring, Diagram.rotation_zero, V.mapDiagram_id] at h
  exact hξ.2 h.symm

/-- At a nonzero finite-dimensional space of weight zero, the closed curve around the hole has an
eigenvector, with an eigenvalue of the form `z + z⁻¹` with `z ≠ 0`. -/
theorem exists_concentric_eigenvector (hfd : V.IsFiniteDimensional)
    (hk : Nontrivial (V.space 0)) :
    ∃ (z : ℂ) (ξ : V.space 0), z ≠ 0 ∧ ξ ≠ 0 ∧
      V.mapDiagram (a := 0) (b := 0) (Diagram.concentric 1) ξ = (z + z⁻¹) • ξ := by
  have := hfd 0
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue
    (V.mapDiagram (a := 0) (b := 0) (Diagram.concentric 1)).toLinearMap
  obtain ⟨ξ, hξ⟩ := hμ.exists_hasEigenvector
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (μ ^ 2 - 4)
  have hz : (μ + s) / 2 ≠ 0 := fun h => by
    have h' : s = -μ := by linear_combination 2 * h
    rw [h'] at hs
    have h4 : (4 : ℂ) = 0 := by linear_combination -hs
    norm_num at h4
  refine ⟨(μ + s) / 2, ξ, hz, hξ.2, ?_⟩
  have hsum : (μ + s) / 2 + ((μ + s) / 2)⁻¹ = μ := by
    have hμs : μ + s ≠ 0 := fun h => hz (by rw [h, zero_div])
    rw [inv_div]
    field_simp
    linear_combination -hs
  rw [hsum]
  exact hξ.apply_eq_smul

/-- Concentric curves act on an eigenvector of one of them by powers of its eigenvalue. -/
theorem mapDiagram_concentric {μ : ℂ} {ξ : V.space 0}
    (hξ : V.mapDiagram (a := 0) (b := 0) (Diagram.concentric 1) ξ = μ • ξ) (e : ℕ) :
    V.mapDiagram (a := 0) (b := 0) (Diagram.concentric e) ξ = μ ^ e • ξ := by
  induction e with
  | zero =>
    rw [pow_zero, one_smul]
    refine Eq.trans ?_ (V.mapDiagram_id 0 ξ)
    rw [Diagram.eq_concentric (Diagram.id (2 * 0))]
    rfl
  | succ e ih =>
    have h := V.mapDiagram_comp (a := 0) (b := 0) (c := 0) (Diagram.concentric e)
      (Diagram.concentric 1) ξ
    rw [hξ, map_smul, ih, (Diagram.concentric_comp_concentric 1 e).2, pow_zero, one_smul,
      (Diagram.concentric_comp_concentric 1 e).1, Nat.add_comm] at h
    rw [← h, smul_smul, ← pow_succ']

/-- Closed curves around the hole act on an eigenvector by powers of the eigenvalue. -/
theorem mapDiagram_deleteLoops {μ : ℂ} {ξ : V.space 0}
    (hξ : V.mapDiagram (a := 0) (b := 0) (Diagram.concentric 1) ξ = μ • ξ) {m : ℕ}
    (D : Diagram (2 * 0) (2 * m)) :
    V.mapDiagram D ξ = μ ^ D.loops • V.mapDiagram (a := 0) (Diagram.deleteLoops D) ξ := by
  have h := V.mapDiagram_comp (a := 0) (b := 0) (c := m) (Diagram.deleteLoops D)
    (Diagram.concentric D.loops) ξ
  rw [V.mapDiagram_concentric hξ, map_smul,
    (Diagram.comp_concentric (Diagram.deleteLoops D) D.loops).2.2, pow_zero, one_smul,
    Diagram.comp_concentric_eq (D := Diagram.deleteLoops D) (D' := D) rfl
      (by simp [Diagram.deleteLoops])] at h
  exact h.symm

/-- At the lowest weight `k` the images of a nonzero vector under the diagrams all of whose `2k`
inner curves cross span every space. -/
theorem span_mapDiagram_through_eq_top (hfd : V.IsFiniteDimensional) (hirr : V.IsIrreducible)
    {k : ℕ} (hlow : ∀ j < k, Subsingleton (V.space j)) {ξ : V.space k} (hξ : ξ ≠ 0) (m : ℕ) :
    Submodule.span ℂ (Set.range fun D : {D : Diagram (2 * k) (2 * m) // D.throughCount = 2 * k} =>
      V.mapDiagram D.1 ξ) = ⊤ := by
  rw [eq_top_iff, ← V.span_mapDiagram_eq_top hfd hirr hξ m, Submodule.span_le]
  rintro _ ⟨D, rfl⟩
  by_cases h : D.throughCount = 2 * k
  · exact Submodule.subset_span ⟨⟨D, h⟩, rfl⟩
  · show V.mapDiagram D ξ ∈ Submodule.span ℂ _
    rw [V.mapDiagram_eq_zero_of_throughCount_ne hlow D h, zero_apply]
    exact Submodule.zero_mem _

/-- At weight zero the images of an eigenvector of the closed curve under the diagrams without
closed curves span every space. -/
theorem span_mapDiagram_loopFree_eq_top (hfd : V.IsFiniteDimensional) (hirr : V.IsIrreducible)
    {μ : ℂ} {ξ : V.space 0} (hξ₀ : ξ ≠ 0)
    (hξ : V.mapDiagram (a := 0) (b := 0) (Diagram.concentric 1) ξ = μ • ξ) (m : ℕ) :
    Submodule.span ℂ (Set.range fun D : {D : Diagram (2 * 0) (2 * m) // D.loops = 0} =>
      V.mapDiagram D.1 ξ) = ⊤ := by
  rw [eq_top_iff, ← V.span_mapDiagram_eq_top hfd hirr hξ₀ m, Submodule.span_le]
  rintro _ ⟨D, rfl⟩
  show V.mapDiagram D ξ ∈ Submodule.span ℂ _
  rw [V.mapDiagram_deleteLoops hξ D]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨Diagram.deleteLoops D, rfl⟩, rfl⟩)

end HilbertRep

end AnnularTL
