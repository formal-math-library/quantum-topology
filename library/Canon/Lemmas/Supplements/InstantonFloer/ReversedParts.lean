/-
The even and the odd part of instanton homology for the other orientation.
-/
import Canon.Lemmas.InstantonFloer.Admissible.ClassIntegrals
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.HarmonicRank
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Data

/-!
# Duality and the even and the odd part

The instanton homologies for the two orientations of a three-manifold are dual to each other.  In
the canonical grading the degree of the pairing is one plus the first Betti number.

## Main result

* `Supplements.finrank_parityPart_neg`: the dimensions of the parts for the other orientation.
-/

open scoped Manifold ContDiff
open GaugeAnalysis InstantonFloer.Admissible Module FurtherProofs.InstantonKnot

noncomputable section

namespace Supplements

section Algebra

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : V →ₗ[ℂ] W →ₗ[ℂ] ℂ} {A : ZMod 2 → Submodule ℂ V} {C : ZMod 2 → Submodule ℂ W} {s : ZMod 2}

/-- A pairing with a degree which separates vectors embeds each part in the dual of another. -/
theorem finrank_part_le [FiniteDimensional ℂ W] (hC : ∀ p, C p ⊔ C (p + 1) = ⊤)
    (hs : ∀ p q, ∀ x ∈ A p, ∀ y ∈ C q, P x y ≠ 0 → p + q = s) (hP : P.SeparatingLeft) (p : ZMod 2) :
    finrank ℂ (A p) ≤ finrank ℂ (C (s - p)) := by
  let f : A p →ₗ[ℂ] Dual ℂ (C (s - p)) := (P.compl₂ (C (s - p)).subtype).comp (A p).subtype
  refine (LinearMap.finrank_le_finrank_of_injective (f := f)
    ((injective_iff_map_eq_zero f).2 fun x hx => Subtype.ext (hP _ fun y => ?_))).trans_eq
      Subspace.dual_finrank_eq
  obtain ⟨y₀, h₀, y₁, h₁, rfl⟩ := Submodule.mem_sup.1 ((hC (s - p)).ge trivial : y ∈ _)
  have h2 : P x y₁ = 0 := not_not.1 fun h3 => by
    simpa [← add_assoc] using hs _ _ x x.2 y₁ h₁ h3
  rw [map_add, h2, add_zero]
  exact LinearMap.congr_fun hx ⟨y₀, h₀⟩

/-- A perfect pairing with a degree pairs the parts. -/
theorem finrank_part_eq [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hA : ∀ p, A p ⊔ A (p + 1) = ⊤) (hC : ∀ p, C p ⊔ C (p + 1) = ⊤)
    (hs : ∀ p q, ∀ x ∈ A p, ∀ y ∈ C q, P x y ≠ 0 → p + q = s) (hP : P.Nondegenerate) (p : ZMod 2) :
    finrank ℂ (A p) = finrank ℂ (C (s - p)) := by
  refine (finrank_part_le hC hs hP.1 p).antisymm ?_
  have h := finrank_part_le (P := P.flip) hA
    (fun p q x hx y hy h => (add_comm p q).trans (hs q p y hy x hx h))
    (LinearMap.flip_separatingLeft.2 hP.2) (s - p)
  rwa [sub_sub_cancel] at h

end Algebra

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a : FloerData o w}
  {a' : FloerData (-o) w}

/-- **Duality.**  The part of degree `p` for one orientation is dual to that of degree `b + 1 - p`
for the other one, where `b` is the first Betti number. -/
theorem finrank_parityPart_neg (e : Nonempty (InstantonFloer.Closed.OrientedFrame o))
    (d : OrientationData a) (d' : OrientationData a') (p : ZMod 2) :
    finrank ℂ (d.parityPart p) =
      finrank ℂ (d'.parityPart (finrank ℤ (SingularHomology.integralH1 M) + 1 - p)) := by
  obtain ⟨V⟩ := nonempty_values
  obtain ⟨ε, hε⟩ := exists_isCanonicalParity d
  obtain ⟨η, hη⟩ := exists_isCanonicalParity d'
  let A : Marked := (d.slice e).marked
  let N : FloerSlice := .ofData (A := A) d (isParity_of_isCanonicalParity hε) e
  obtain ⟨r, hr⟩ := exists_hasSign_false N d' (isParity_of_isCanonicalParity hη)
  let K : FloerSlice := .ofData (A := N.marked.reversed) d' (isParity_of_isCanonicalParity hη)
    (Marked.nonempty_orientedFrame_reversed N.nonempty_orientedFrame)
  have h := K.harmonicRank_eq
  rw [parityPart_eq_degreePart hε, parityPart_eq_degreePart hη]
  have h1 := finrank_part_eq (fun p => (N.isCompl_part p).sup_eq_top)
    (fun p => (K.isCompl_part p).sup_eq_top)
    (V.pairing_degree_eq r hr (r.hasShift_evaluation hr hε hη)) (V.nondegenerate_pairing r hr) p
  rw [h, Nat.cast_succ] at h1
  exact h1

end Supplements
