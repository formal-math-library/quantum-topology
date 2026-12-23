/-
The invariant of a labelled manifold that is glued from two.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.SeamLabels

/-!
# Contraction over the 2-cells of a glued manifold

The contraction over the interior 2-cells of a glued manifold is the product of the contractions of
the two parts and of the evaluations of the 2-cells of the seam.

## Main results

* `TuraevViro.CellGluing.Seam.contractInterior_seam`.
-/

universe w v u

open Function

namespace TuraevViro.CellGluing.Seam

open CategoryTheory MonoidalCategory TensorCat StringNet CombinatorialThreeManifold
open scoped TensorProduct

variable {A B : CombinatorialThreeManifold} {D : Type}
  {S : Seam A.toCellGluing B.toCellGluing D} (h : S.IsManifold)

/-- The other side of a 2-cell of the seam. -/
theorem partner_left (b : (manifold h).FirstSides) (d : D) :
    (manifold h).partner b (S.faceInl (A.toCellGluing.faceOf (S.left d))) =
      S.faceInr (B.toCellGluing.faceOf (S.right d)) :=
  ((manifold h).partner_faceOf b (inl _ _ (S.left d))).trans
    (congrArg S.cells.faceOf (S.glue_left d))

/-- The other side of a 2-cell of the seam. -/
theorem partner_right (b : (manifold h).FirstSides) (d : D) :
    (manifold h).partner b (S.faceInr (B.toCellGluing.faceOf (S.right d))) =
      S.faceInl (A.toCellGluing.faceOf (S.left d)) :=
  ((manifold h).partner_faceOf b (inr _ _ (S.right d))).trans
    (congrArg S.cells.faceOf (S.glue_right d))

theorem partner_eq_self_left (a : A.FirstSides) (d : D) :
    A.partner a (A.toCellGluing.faceOf (S.left d)) = A.toCellGluing.faceOf (S.left d) :=
  (A.partner_faceOf a _).trans (congrArg A.toCellGluing.faceOf (S.free_left d))

theorem partner_eq_self_right (a : B.FirstSides) (d : D) :
    B.partner a (B.toCellGluing.faceOf (S.right d)) = B.toCellGluing.faceOf (S.right d) :=
  (B.partner_faceOf a _).trans (congrArg B.toCellGluing.faceOf (S.free_right d))

/-- A 2-cell of the first manifold that is free there is free in the whole unless it belongs to the
seam. -/
theorem partner_faceInl_free (b : (manifold h).FirstSides) {i : Σ p, A.Face p}
    (hi : A.partner (firstSidesInl h b) i = i)
    (hi' : ∀ d, A.toCellGluing.faceOf (S.left d) ≠ i) :
    (manifold h).partner b (S.faceInl i) = S.faceInl i := by
  have h₁ : A.firstSide (firstSidesInl h b) i ∉ Set.range S.left := by
    rintro ⟨d, hd⟩
    exact hi' d ((congrArg A.toCellGluing.faceOf hd).trans (A.faceOf_firstSide _ i))
  exact (congrArg S.cells.faceOf (S.glue_inl h₁)).trans (congrArg S.faceInl hi)

/-- A 2-cell of the second manifold that is free there is free in the whole unless it belongs to the
seam. -/
theorem partner_faceInr_free (b : (manifold h).FirstSides) {i : Σ p, B.Face p}
    (hi : B.partner (firstSidesInr h b) i = i)
    (hi' : ∀ d, B.toCellGluing.faceOf (S.right d) ≠ i) :
    (manifold h).partner b (S.faceInr i) = S.faceInr i := by
  have h₁ : B.firstSide (firstSidesInr h b) i ∉ Set.range S.right := by
    rintro ⟨d, hd⟩
    exact hi' d ((congrArg B.toCellGluing.faceOf hd).trans (B.faceOf_firstSide _ i))
  exact (congrArg S.cells.faceOf (S.glue_inr h₁)).trans (congrArg S.faceInr hi)

variable (S) in
/-- One side of every interior 2-cell of the glued manifold: those chosen in both manifolds and the
sides of the seam in the first. -/
def chosenSides (X : Set (Σ p, A.Face p)) (Y : Set (Σ p, B.Face p)) : Set (Σ p, S.cells.Face p) :=
  S.faceInl '' X ∪ S.faceInr '' Y ∪ Set.range fun d => S.faceInl (A.toCellGluing.faceOf (S.left d))

theorem faceInl_mem_chosenSides {X : Set (Σ p, A.Face p)} {Y : Set (Σ p, B.Face p)}
    {i : Σ p, A.Face p} : S.faceInl i ∈ S.chosenSides X Y ↔
      i ∈ X ∨ ∃ d, A.toCellGluing.faceOf (S.left d) = i := by
  refine (or_congr (or_congr S.faceInl_injective.mem_set_image ?_) ?_).trans
    (or_congr (or_iff_left not_false) Iff.rfl)
  · exact iff_false_intro fun ⟨_, _, hj⟩ => S.faceInl_ne_faceInr hj.symm
  · exact exists_congr fun d => S.faceInl_injective.eq_iff

theorem faceInr_mem_chosenSides {X : Set (Σ p, A.Face p)} {Y : Set (Σ p, B.Face p)}
    {i : Σ p, B.Face p} : S.faceInr i ∈ S.chosenSides X Y ↔ i ∈ Y := by
  refine (or_congr (or_congr ?_ S.faceInr_injective.mem_set_image) ?_).trans
    ((or_iff_left not_false).trans (or_iff_right not_false))
  · exact iff_false_intro fun ⟨_, _, hj⟩ => S.faceInl_ne_faceInr hj
  · exact iff_false_intro fun ⟨_, hj⟩ => S.faceInl_ne_faceInr hj

/-- The sides chosen in both manifolds and the sides of the seam in the first are one side of every
interior 2-cell. -/
def sideChoice (b : (manifold h).FirstSides) (SA : A.SideChoice (firstSidesInl h b))
    (SB : B.SideChoice (firstSidesInr h b)) : (manifold h).SideChoice b :=
  ⟨S.chosenSides SA.chosen SB.chosen, by
    constructor
    · rintro _ ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨d, rfl⟩) h'
      · rw [partner_faceInl h b (SA.partner_ne i hi)] at h'
        exact SA.partner_ne i hi (S.faceInl_injective h')
      · rw [partner_faceInr h b (SB.partner_ne i hi)] at h'
        exact SB.partner_ne i hi (S.faceInr_injective h')
      · exact S.faceInl_ne_faceInr ((partner_left h b d).symm.trans h').symm
    · intro i hi
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := S.exists_face i
      · by_cases hA : A.partner (firstSidesInl h b) i = i
        · by_cases hd : ∃ d, A.toCellGluing.faceOf (S.left d) = i
          · obtain ⟨d, rfl⟩ := hd
            rw [partner_left, faceInl_mem_chosenSides, faceInr_mem_chosenSides]
            exact iff_of_true (.inr ⟨d, rfl⟩) fun h' =>
              SB.partner_ne _ h' (partner_eq_self_right _ d)
          · exact absurd (partner_faceInl_free h b hA (not_exists.1 hd)) hi
        · rw [partner_faceInl h b hA, faceInl_mem_chosenSides, faceInl_mem_chosenSides,
            or_iff_left, or_iff_left]
          · exact SA.mem_iff i hA
          · rintro ⟨d, hd⟩
            refine hA ?_
            have h₁ := partner_eq_self_left (S := S) (firstSidesInl h b) d
            rw [hd, A.involutive_partner] at h₁
            exact h₁.symm
          · rintro ⟨d, rfl⟩
            exact hA (partner_eq_self_left _ d)
      · by_cases hB : B.partner (firstSidesInr h b) i = i
        · by_cases hd : ∃ d, B.toCellGluing.faceOf (S.right d) = i
          · obtain ⟨d, rfl⟩ := hd
            rw [partner_right, faceInl_mem_chosenSides, faceInr_mem_chosenSides]
            exact iff_of_false (fun h' => SB.partner_ne _ h' (partner_eq_self_right _ d))
              (not_not.2 (.inr ⟨d, rfl⟩))
          · exact absurd (partner_faceInr_free h b hB (not_exists.1 hd)) hi
        · rw [partner_faceInr h b hB, faceInr_mem_chosenSides, faceInr_mem_chosenSides]
          exact SB.mem_iff i hB⟩

section Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (k : Type w) [Field k] [Preadditive C] [Linear k C] [PivotalCategoryB C] [IsFusion k C]

open Classical in
/-- The evaluation of the colours of the two sides of an interior 2-cell, and `1` at a free one. -/
noncomputable def evaluationAt (M : CombinatorialThreeManifold) (o : M.EdgeOrientation)
    (b : M.FirstSides) (X : M.toCellGluing.MEdge → C) (ψ : ∀ i, M.faceColours o b X i)
    (i : Σ p, M.Face p) : k :=
  if hi : M.partner b i ≠ i then M.sidePairing o b X k i hi (ψ i) (ψ (M.partner b i)) else 1

/-- The evaluation of an interior 2-cell, with the other side named. -/
theorem evaluationAt_eq (M : CombinatorialThreeManifold) (o : M.EdgeOrientation)
    (b : M.FirstSides) (X : M.toCellGluing.MEdge → C) (ψ : ∀ i, M.faceColours o b X i)
    {i j : Σ p, M.Face p} (hj : M.partner b i = j) (hi : j ≠ i)
    (e : boundaryWord (M.sphere j.1) (o.onCell j.1) (b.1 j.1).1 (M.cellLabel X j.1) j.2 =
      boundaryWord (M.sphere i.1).mirror (mirrorOrientation (M.sphere i.1) (o.onCell i.1))
        (mirrorBase (M.sphere i.1) (b.1 i.1)).1 (M.cellLabel X i.1) i.2) :
    evaluationAt k M o b X ψ i =
      M.coFaceColours k o b X i.1 i.2 (ψ j ≫ eqToHom e) (ψ i) := by
  subst hj
  exact dif_pos hi

variable (o : (manifold h).EdgeOrientation) (b : (manifold h).FirstSides) (X : S.cells.MEdge → C)
  (ψ : ∀ i, (manifold h).faceColours o b X i)

/-- The evaluation of a 2-cell of the first manifold. -/
theorem evaluationAt_faceInl {i : Σ p, A.Face p} (hi : A.partner (firstSidesInl h b) i ≠ i) :
    evaluationAt k (manifold h) o b X ψ (S.faceInl i) =
      evaluationAt k A (orientationInl h o) (firstSidesInl h b) (X ∘ S.edgeInl)
        (fun i => ψ (S.faceInl i)) i :=
  (evaluationAt_eq k (manifold h) o b X ψ (partner_faceInl h b hi) (S.faceInl_injective.ne hi)
    (A.partnerWord_eq (orientationInl h o) (firstSidesInl h b) (X ∘ S.edgeInl) hi)).trans
  (evaluationAt_eq k A (orientationInl h o) (firstSidesInl h b) (X ∘ S.edgeInl)
    (fun i => ψ (S.faceInl i)) rfl hi _).symm

/-- The evaluation of a 2-cell of the second manifold. -/
theorem evaluationAt_faceInr {i : Σ p, B.Face p} (hi : B.partner (firstSidesInr h b) i ≠ i) :
    evaluationAt k (manifold h) o b X ψ (S.faceInr i) =
      evaluationAt k B (orientationInr h o) (firstSidesInr h b) (X ∘ S.edgeInr)
        (fun i => ψ (S.faceInr i)) i :=
  (evaluationAt_eq k (manifold h) o b X ψ (partner_faceInr h b hi) (S.faceInr_injective.ne hi)
    (B.partnerWord_eq (orientationInr h o) (firstSidesInr h b) (X ∘ S.edgeInr) hi)).trans
  (evaluationAt_eq k B (orientationInr h o) (firstSidesInr h b) (X ∘ S.edgeInr)
    (fun i => ψ (S.faceInr i)) rfl hi _).symm

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The contraction on a product, as a product over a set of sides. -/
theorem contractInterior_tprod_eq (M : CombinatorialThreeManifold) (o : M.EdgeOrientation)
    (b : M.FirstSides) (X : M.toCellGluing.MEdge → C) (ψ : ∀ i, M.faceColours o b X i)
    (T : M.SideChoice b) :
    M.contractInterior b k o X (⨂ₜ[k] i, ψ i) =
      (∏ᶠ i ∈ T.chosen, evaluationAt k M o b X ψ i) • ⨂ₜ[k] t : M.BoundaryFace, ψ t.1 := by
  rw [M.contractInterior_tprod b k o X T ψ, ← finprod_set_coe_eq_finprod_mem]
  refine congrArg (· • _) (finprod_congr fun s => ?_)
  rw [evaluationAt, dif_pos (T.partner_ne s.1 s.2)]

/-- **Contraction over the 2-cells of a glued manifold.** -/
theorem contractInterior_seam (SA : A.SideChoice (firstSidesInl h b))
    (SB : B.SideChoice (firstSidesInr h b)) :
    (manifold h).contractInterior b k o X (⨂ₜ[k] i, ψ i) =
      ((∏ᶠ i ∈ SA.chosen, evaluationAt k A (orientationInl h o) (firstSidesInl h b) (X ∘ S.edgeInl)
          (fun i => ψ (S.faceInl i)) i) *
        (∏ᶠ i ∈ SB.chosen, evaluationAt k B (orientationInr h o) (firstSidesInr h b)
          (X ∘ S.edgeInr) (fun i => ψ (S.faceInr i)) i) *
        ∏ᶠ i ∈ Set.range fun d => A.toCellGluing.faceOf (S.left d),
          evaluationAt k (manifold h) o b X ψ (S.faceInl i)) •
      ⨂ₜ[k] t : (manifold h).BoundaryFace, ψ t.1 := by
  have := fun p => (manifold h).finiteFace p
  have : Finite (Σ p, S.cells.Face p) := Finite.instSigma
  refine (contractInterior_tprod_eq k (manifold h) o b X ψ (sideChoice h b SA SB)).trans
    (congrArg (· • _) ?_)
  change ∏ᶠ i ∈ S.chosenSides SA.chosen SB.chosen, _ = _
  rw [chosenSides, finprod_mem_union ?_ (Set.toFinite _) (Set.toFinite _), finprod_mem_union ?_
    (Set.toFinite _) (Set.toFinite _), finprod_mem_image S.faceInl_injective.injOn,
    finprod_mem_image S.faceInr_injective.injOn]
  · refine congrArg₂ _ (congrArg₂ _ (finprod_mem_congr rfl fun i hi => ?_)
      (finprod_mem_congr rfl fun i hi => ?_)) ?_
    · exact evaluationAt_faceInl h k o b X ψ (SA.partner_ne i hi)
    · exact evaluationAt_faceInr h k o b X ψ (SB.partner_ne i hi)
    · rw [← finprod_mem_image S.faceInl_injective.injOn, ← Set.range_comp]
      rfl
  · exact Set.disjoint_image_image fun i _ j _ => S.faceInl_ne_faceInr
  · rw [Set.disjoint_left]
    rintro _ hi ⟨d, rfl⟩
    obtain ⟨i, hi, h'⟩ | ⟨i, _, h'⟩ := hi
    · refine SA.partner_ne i hi ?_
      rw [S.faceInl_injective h']
      exact partner_eq_self_left _ d
    · exact S.faceInl_ne_faceInr h'.symm

end Pairing

end TuraevViro.CellGluing.Seam
