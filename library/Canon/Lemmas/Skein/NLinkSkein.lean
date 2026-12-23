/-
The skein module of a marked 3-manifold: classes, relations, the universal property, and the
ends of the `N`-links under the relations.
-/
import Canon.Skein.NLinkSkein
import Canon.Lemmas.Skein.NLinkEnds

/-!
# The skein module of a marked 3-manifold: relations and ends

Let `(M, N)` be a marked 3-manifold.  The first part of this file gives the classes of `N`-links
in the skein module `Skein.NLinkSkein`, the relations between them, and the universal property of
the quotient.

The second part follows the ends of the `N`-links through the relations.  An `N`-link has simple
ends when it meets each connected component of `N` in a connected set.  This is kept by
`N`-isotopy, by the skein relation and by the trivial loop relation, and it fails for every
`N`-link with a trivial arc.  Hence, on an element fixed by `q + q⁻¹`, the skein module carries a
linear functional supported on the `N`-links with simple ends.

## Main statements

* `Skein.NLinkSkein.mk_eq_of_isotopic`, `Skein.NLinkSkein.mk_skein`,
  `Skein.NLinkSkein.mk_trivialLoop`, `Skein.NLinkSkein.mk_trivialArc`: the relations.
* `Skein.NLinkSkein.span_range_mk`, `Skein.NLinkSkein.exists_lift`: the classes of `N`-links span
  the skein module, which has the universal property of the quotient.
* `Skein.NLink.Isotopic.hasSimpleEnds_iff`, `Skein.NLink.IsSkeinTriple.inter_marking_eq`,
  `Skein.NLink.IsTrivialLoopUnion.inter_marking_eq`,
  `Skein.NLink.IsTrivialArcUnion.not_hasSimpleEnds`: the behaviour of the ends under the
  relations.
* `Skein.NLinkSkein.exists_simpleEndsFunctional`: the functional of the simple ends.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {N : Set M}

/-! ### Classes and relations -/

namespace NLinkSkein

variable (S : MarkedThreeManifold M N) (R : Type*) [CommRing R] (q : Rˣ)

/-- The quotient map from the free module on the classes of `N`-links onto the skein module. -/
def ofFree : (NLink.Class S →₀ R) →ₗ[R] NLinkSkein S R q :=
  (Submodule.span R (nLinkSkeinRelators S R q)).mkQ

/-- The class of an `N`-link is the image of its basis vector under the quotient map. -/
theorem mk_eq_ofFree (L : NLink S) :
    mk S R q L = ofFree S R q (Finsupp.single (Quot.mk _ L) 1) :=
  rfl

/-- The quotient map onto the skein module is surjective. -/
theorem ofFree_surjective : Function.Surjective (ofFree S R q) :=
  Submodule.mkQ_surjective _

/-- The quotient map kills the generators of the submodule of relations. -/
theorem ofFree_eq_zero {x : NLink.Class S →₀ R} (hx : x ∈ nLinkSkeinRelators S R q) :
    ofFree S R q x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hx)

/-- `N`-isotopic `N`-links have the same class in the skein module. -/
theorem mk_eq_of_isotopic {L L' : NLink S} (h : L.Isotopic L') : mk S R q L = mk S R q L' := by
  rw [mk_eq_ofFree, mk_eq_ofFree, Quot.sound h]

/-- The skein relation: `[L] = q [L_A] + q⁻¹ [L_B]` for a skein triple. -/
theorem mk_skein {L LA LB : NLink S} (h : NLink.IsSkeinTriple S L LA LB) :
    mk S R q L = (q : R) • mk S R q LA + ((q⁻¹ : Rˣ) : R) • mk S R q LB := by
  have h0 := ofFree_eq_zero S R q (Or.inl (Or.inl ⟨L, LA, LB, h, rfl⟩))
  rw [map_sub, map_sub, map_smul, map_smul, sub_sub, sub_eq_zero] at h0
  exact h0

/-- The trivial loop relation: `[L' ⊔ O] = -(q² + q⁻²) [L']`. -/
theorem mk_trivialLoop {L' L : NLink S} (h : NLink.IsTrivialLoopUnion S L' L) :
    mk S R q L =
      -(((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) • mk S R q L') := by
  have h0 := ofFree_eq_zero S R q (Or.inl (Or.inr ⟨L', L, h, rfl⟩))
  rw [map_add, map_smul] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- The trivial arc relation: the class of an `N`-link with a trivial arc is zero. -/
theorem mk_trivialArc {L' L : NLink S} (h : NLink.IsTrivialArcUnion S L' L) :
    mk S R q L = 0 :=
  ofFree_eq_zero S R q (Or.inr ⟨L', L, h, rfl⟩)

/-- The classes of `N`-links span the skein module. -/
theorem span_range_mk : Submodule.span R (Set.range (mk S R q)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := ofFree_surjective S R q x
  induction y using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add y z hy hz =>
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  | single c r =>
    obtain ⟨L, rfl⟩ := Quot.exists_rep c
    have : ofFree S R q (Finsupp.single (Quot.mk _ L) r) = r • mk S R q L := by
      rw [mk_eq_ofFree, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, rfl⟩)

/-- **The universal property.**  A function on `N`-links with values in an `R`-module which
takes the same value on `N`-isotopic `N`-links and satisfies the skein relation, the trivial loop
relation and the trivial arc relation extends to a linear map on the skein module. -/
theorem exists_lift {P : Type*} [AddCommGroup P] [Module R P] (f : NLink S → P)
    (hiso : ∀ L L' : NLink S, L.Isotopic L' → f L = f L')
    (hskein : ∀ L LA LB : NLink S, NLink.IsSkeinTriple S L LA LB →
      f L = (q : R) • f LA + ((q⁻¹ : Rˣ) : R) • f LB)
    (hloop : ∀ L' L : NLink S, NLink.IsTrivialLoopUnion S L' L →
      f L = -(((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) • f L'))
    (harc : ∀ L' L : NLink S, NLink.IsTrivialArcUnion S L' L → f L = 0) :
    ∃ F : NLinkSkein S R q →ₗ[R] P, ∀ L, F (mk S R q L) = f L := by
  let g : (NLink.Class S →₀ R) →ₗ[R] P := Finsupp.lift P R (NLink.Class S) (Quot.lift f hiso)
  have hg : ∀ (L : NLink S) (r : R), g (Finsupp.single (Quot.mk _ L) r) = r • f L := by
    intro L r
    simp [g]
  have hker : Submodule.span R (nLinkSkeinRelators S R q) ≤ LinearMap.ker g := by
    rw [Submodule.span_le]
    rintro x ((⟨L, LA, LB, h, rfl⟩ | ⟨L', L, h, rfl⟩) | ⟨L', L, h, rfl⟩)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hg, one_smul]
      rw [hskein L LA LB h]
      abel
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_smul, hg, one_smul]
      rw [hloop L' L h]
      abel
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, hg, one_smul]
      exact harc L' L h
  refine ⟨(Submodule.span R (nLinkSkeinRelators S R q)).liftQ g hker, fun L => ?_⟩
  have := hg L 1
  rw [one_smul] at this
  exact this

end NLinkSkein

/-! ### The ends under the relations -/

section Relations

variable {S : MarkedThreeManifold M N}

/-- `N`-isotopic `N`-links have simple ends at the same time. -/
theorem NLink.Isotopic.hasSimpleEnds_iff {L L' : NLink S} (h : L.Isotopic L') :
    (∀ x, IsPreconnected (L.carrier ∩ connectedComponentIn N x)) ↔
      ∀ x, IsPreconnected (L'.carrier ∩ connectedComponentIn N x) := by
  obtain ⟨n, m, c, a, hsm, hP, h0, h1⟩ := h
  rw [h0, h1]
  exact hasSimpleEnds_iff_of_deformation hsm hP

/-- The three `N`-links of a skein triple have the same points on the marking. -/
theorem NLink.IsSkeinTriple.inter_marking_eq {L LA LB : NLink S}
    (h : NLink.IsSkeinTriple S L LA LB) :
    L.carrier ∩ N = LA.carrier ∩ N ∧ L.carrier ∩ N = LB.carrier ∩ N := by
  obtain ⟨φ, hφ, -, -, -, -, hA, hB⟩ := h
  have hK : Disjoint (φ '' standardBall) N :=
    (hφ.disjoint_range_boundary.mono_left (image_subset_range φ _)).mono_right S.subset_boundary
  exact ⟨inter_eq_of_sdiff_eq_of_disjoint hA hK, inter_eq_of_sdiff_eq_of_disjoint hB hK⟩

/-- An `N`-link and its union with a trivial loop have the same points on the marking. -/
theorem NLink.IsTrivialLoopUnion.inter_marking_eq {L' L : NLink S}
    (h : NLink.IsTrivialLoopUnion S L' L) : L.carrier ∩ N = L'.carrier ∩ N := by
  obtain ⟨φ, hφ, -, hL⟩ := h
  have hK : Disjoint (φ '' ribbonLoop) N :=
    (hφ.disjoint_range_boundary.mono_left (image_subset_range φ _)).mono_right S.subset_boundary
  rw [hL, union_inter_distrib_right, hK.inter_eq, union_empty]

/-- The two ends of a trivial arc lie on one connected component of the marking: an `N`-link
with a trivial arc does not have simple ends. -/
theorem NLink.IsTrivialArcUnion.not_hasSimpleEnds {L' L : NLink S}
    (h : NLink.IsTrivialArcUnion S L' L) :
    ¬∀ x, IsPreconnected (L.carrier ∩ connectedComponentIn N x) := by
  obtain ⟨n, m, c, a, j, D, hP, hL, -, hD, htop, hside, -, -⟩ := h
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [hL]
  intro H
  have hcont : ContinuousOn (fun t : ℝ => D (t, 0)) (Icc 0 1) :=
    hD.comp (f := fun t : ℝ => ((t, (0 : ℝ)) : ℝ × ℝ))
      (Continuous.prodMk continuous_id continuous_const).continuousOn fun t ht => ⟨ht, z0⟩
  have hsub : (fun t : ℝ => D (t, 0)) '' Icc 0 1 ⊆ N := by
    rintro _ ⟨t, ht, rfl⟩
    exact (htop t ht).2
  have hmem := (isPreconnected_Icc.image _ hcont).subset_connectedComponentIn
    (mem_image_of_mem _ z0) hsub (mem_image_of_mem _ z1)
  simp only [(hside 0 z0).1, (hside 0 z0).2] at hmem
  have hee := hP.hasSimpleEnds_iff.1 H (j, false) (j, true)
    (by simp only [bandEndTime_false, bandEndTime_true]; exact connectedComponentIn_eq hmem)
  exact Bool.false_ne_true (congrArg Prod.snd hee)

end Relations

/-! ### The functional of the simple ends -/

/-- **The functional of the simple ends.**  Let `v` be an element of an `R`-module which is fixed
by `q + q⁻¹`.  Then there is a linear map from the skein module of a marked 3-manifold to this
module whose value on the class of an `N`-link is `v` if the `N`-link meets every connected
component of the marking in a connected set, and `0` if not. -/
theorem NLinkSkein.exists_simpleEndsFunctional (S : MarkedThreeManifold M N) (R : Type*)
    [CommRing R] (q : Rˣ) {P : Type*} [AddCommGroup P] [Module R P] (v : P)
    (hv : ((q : R) + ((q⁻¹ : Rˣ) : R)) • v = v) :
    ∃ F : NLinkSkein S R q →ₗ[R] P, ∀ L : NLink S,
      ((∀ x, IsPreconnected (L.carrier ∩ connectedComponentIn N x)) →
        F (NLinkSkein.mk S R q L) = v) ∧
      ((¬∀ x, IsPreconnected (L.carrier ∩ connectedComponentIn N x)) →
        F (NLinkSkein.mk S R q L) = 0) := by
  classical
  have hqq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
  let f : NLink S → P := fun L =>
    if ∀ x, IsPreconnected (L.carrier ∩ connectedComponentIn N x) then v else 0
  have hf : ∀ L L' : NLink S, ((∀ x, IsPreconnected (L.carrier ∩ connectedComponentIn N x)) ↔
      ∀ x, IsPreconnected (L'.carrier ∩ connectedComponentIn N x)) → f L = f L' := by
    intro L L' h
    simp only [f, h]
  have hfix : ∀ L : NLink S, ((q : R) + ((q⁻¹ : Rˣ) : R)) • f L = f L := by
    intro L
    by_cases h : ∀ x, IsPreconnected (L.carrier ∩ connectedComponentIn N x)
    · simp only [f, if_pos h, hv]
    · simp only [f, if_neg h, smul_zero]
  obtain ⟨F, hF⟩ := NLinkSkein.exists_lift S R q f (fun L L' h => hf L L' h.hasSimpleEnds_iff)
    (fun L LA LB h => by
      rw [← hf L LA (forall_isPreconnected_inter_congr h.inter_marking_eq.1),
        ← hf L LB (forall_isPreconnected_inter_congr h.inter_marking_eq.2), ← add_smul, hfix])
    (fun L' L h => by
      rw [hf L L' (forall_isPreconnected_inter_congr h.inter_marking_eq)]
      have e : (q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) =
          ((q : R) + ((q⁻¹ : Rˣ) : R)) * ((q : R) + ((q⁻¹ : Rˣ) : R)) - 2 := by
        linear_combination (-2 : R) * hqq
      rw [e, sub_smul, mul_smul, hfix, hfix, two_smul]
      abel)
    (fun L' L h => if_neg h.not_hasSimpleEnds)
  refine ⟨F, fun L => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hF]
    exact if_pos h
  · rw [hF]
    exact if_neg h

end Skein
