import Canon.Other.Proofs.Lemmas.LinkHomology.DifferentialDegree
import Mathlib.Algebra.DirectSum.Module

/-!
# Forgetting the quantum degree in Khovanov homology

For a planar diagram the differential keeps the quantum degree, so the cycles of one homological
degree modulo the boundaries in it are the direct sum of the Khovanov homology over all quantum
degrees.
-/

namespace Canon.LinkHomology

open KhovanovGenerator

variable (R : Type*) [CommRing R] (D : LinkDiagram)

/-- The chains of one homological degree. -/
def totalChains (i : ℤ) : Submodule R (KhovanovGenerator D.toUnorientedDiagram → R) :=
  supportedChains R D.toUnorientedDiagram fun g => g.homologicalDegree = i

/-- The cycles of one homological degree. -/
def totalCycles (i : ℤ) : Submodule R (KhovanovGenerator D.toUnorientedDiagram → R) :=
  totalChains R D i ⊓ LinearMap.ker (khovanovDifferential R D)

/-- The boundaries in one homological degree. -/
def totalBoundaries (i : ℤ) : Submodule R (KhovanovGenerator D.toUnorientedDiagram → R) :=
  (totalChains R D (i - 1)).map (khovanovDifferential R D)

/-- The part of a chain in one quantum degree. -/
def quantumPart (j : ℤ) :
    (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D.toUnorientedDiagram → R) :=
  LinearMap.pi fun g => if g.quantumDegree = j then LinearMap.proj g else 0

variable {R D}

@[simp] lemma quantumPart_apply (j : ℤ) (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (g : KhovanovGenerator D.toUnorientedDiagram) :
    quantumPart R D j v g = if g.quantumDegree = j then v g else 0 := by
  rw [quantumPart, LinearMap.pi_apply]
  split_ifs <;> rfl

lemma quantumPart_mem {i : ℤ} (j : ℤ) {v : KhovanovGenerator D.toUnorientedDiagram → R}
    (hv : v ∈ totalChains R D i) : quantumPart R D j v ∈ khovanovChains R D i j := by
  intro g hg
  rw [quantumPart_apply]
  split_ifs with h
  · exact hv g fun h' => hg ⟨h', h⟩
  · rfl

lemma sum_quantumPart (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    ∑ j ∈ Finset.univ.image (quantumDegree (D := D)), quantumPart R D j v = v := by
  funext g
  rw [Finset.sum_apply]
  simp only [quantumPart_apply]
  rw [Finset.sum_ite_eq]
  exact if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ g))

lemma khovanovChains_le_totalChains (i j : ℤ) : khovanovChains R D i j ≤ totalChains R D i :=
  fun _ hv g hg => hv g fun h => hg h.1

lemma totalChains_eq_iSup (i : ℤ) : totalChains R D i = ⨆ j, khovanovChains R D i j := by
  refine le_antisymm (fun v hv => ?_) (iSup_le (khovanovChains_le_totalChains i))
  rw [← sum_quantumPart v]
  exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j (quantumPart_mem j hv)

lemma quantumPart_khovanovDifferential (hD : D.IsPlanar) (j : ℤ)
    (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    quantumPart R D j (khovanovDifferential R D v) =
      khovanovDifferential R D (quantumPart R D j v) := by
  funext g'
  rw [quantumPart_apply]
  show (if g'.quantumDegree = j then Matrix.mulVec _ v g' else 0) = Matrix.mulVec _ _ g'
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  by_cases hj : g'.quantumDegree = j
  · rw [if_pos hj]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hne : differentialCoeff (0 : R) 0 g g' = 0
    · simp [hne]
    · obtain ⟨-, h⟩ := degree_of_differentialCoeff_ne_zero hD hne
      rw [quantumPart_apply, if_pos (by simp only [quantumDegree] at hj ⊢; omega)]
  · rw [if_neg hj]
    refine (Finset.sum_eq_zero fun g _ => ?_).symm
    by_cases hne : differentialCoeff (0 : R) 0 g g' = 0
    · simp [hne]
    · obtain ⟨-, h⟩ := degree_of_differentialCoeff_ne_zero hD hne
      rw [quantumPart_apply, if_neg (by simp only [quantumDegree] at hj ⊢; omega), mul_zero]

lemma quantumPart_mem_cycles (hD : D.IsPlanar) {i : ℤ} (j : ℤ)
    {v : KhovanovGenerator D.toUnorientedDiagram → R} (hv : v ∈ totalCycles R D i) :
    quantumPart R D j v ∈ khovanovCycles R D i j := by
  refine ⟨quantumPart_mem j hv.1, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← quantumPart_khovanovDifferential hD,
    LinearMap.mem_ker.1 hv.2, map_zero]

/-- The class in bidegree `(i, j)` of a cycle of homological degree `i`. -/
noncomputable def classPart (hD : D.IsPlanar) (i j : ℤ) :
    totalCycles R D i →ₗ[R] khovanovHomology R D i j :=
  ((khovanovBoundaries R D i j).comap (khovanovCycles R D i j).subtype).mkQ.comp
    (((quantumPart R D j).comp (totalCycles R D i).subtype).codRestrict _ fun v =>
      quantumPart_mem_cycles hD j v.2)

lemma classPart_apply (hD : D.IsPlanar) (i j : ℤ) (v : totalCycles R D i) :
    classPart (R := R) hD i j v = Submodule.Quotient.mk
      ⟨quantumPart R D j v.1, quantumPart_mem_cycles hD j v.2⟩ := rfl

/-- The classes in all bidegrees of a cycle of one homological degree. -/
noncomputable def classParts (hD : D.IsPlanar) (i : ℤ) :
    totalCycles R D i →ₗ[R] DirectSum ℤ fun j => khovanovHomology R D i j :=
  ∑ j ∈ Finset.univ.image (quantumDegree (D := D)),
    (DirectSum.lof R ℤ _ j).comp (classPart hD i j)

lemma classParts_apply (hD : D.IsPlanar) (i : ℤ) (v : totalCycles R D i) (j : ℤ) :
    classParts (R := R) hD i v j =
      if j ∈ Finset.univ.image (quantumDegree (D := D)) then
        classPart (R := R) hD i j v else 0 := by
  rw [classParts, LinearMap.sum_apply, DFinsupp.finsetSum_apply]
  by_cases hj : j ∈ Finset.univ.image (quantumDegree (D := D))
  · rw [if_pos hj, Finset.sum_eq_single j]
    · exact DirectSum.lof_apply R j _
    · intro l _ hl
      rw [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hl.symm]
    · exact fun h => absurd hj h
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [LinearMap.comp_apply, DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne _ _ _ (fun e => hj (by rwa [e]))]

lemma ker_classParts (hD : D.IsPlanar) (i : ℤ) :
    LinearMap.ker (classParts (R := R) hD i) =
      (totalBoundaries R D i).comap (totalCycles R D i).subtype := by
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · intro h
    rw [← sum_quantumPart (v : KhovanovGenerator D.toUnorientedDiagram → R)]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hz := classParts_apply hD i v j
    rw [h, if_pos hj, classPart_apply] at hz
    obtain ⟨a, ha, he⟩ := (Submodule.Quotient.mk_eq_zero _).1 hz.symm
    exact ⟨a, khovanovChains_le_totalChains _ j ha, he⟩
  · rintro ⟨a, ha, he⟩
    refine DFinsupp.ext fun j => ?_
    show classParts hD i v j = _
    rw [classParts_apply]
    split_ifs
    · rw [classPart_apply]
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨quantumPart R D j a, quantumPart_mem j ha, ?_⟩
      rw [← quantumPart_khovanovDifferential hD, he]
      rfl
    · rfl

lemma classParts_surjective (hD : D.IsPlanar) (i : ℤ) :
    Function.Surjective (classParts (R := R) hD i) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro x -
  induction x using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | of j x =>
    induction x using Submodule.Quotient.induction_on with | _ z => ?_
    have hz : (z : KhovanovGenerator D.toUnorientedDiagram → R) ∈ totalCycles R D i :=
      ⟨khovanovChains_le_totalChains i j z.2.1, z.2.2⟩
    refine ⟨⟨z, hz⟩, DFinsupp.ext fun l => ?_⟩
    rw [classParts_apply]
    have hpart : ∀ g, quantumPart R D l (z : KhovanovGenerator D.toUnorientedDiagram → R) g =
        if l = j then (z : KhovanovGenerator D.toUnorientedDiagram → R) g else 0 := fun g => by
      rw [quantumPart_apply]
      by_cases hg : (z : KhovanovGenerator D.toUnorientedDiagram → R) g = 0
      · simp [hg]
      · have hq : g.quantumDegree = j := by
          by_contra h
          exact hg (z.2.1 g fun h' => h h'.2)
        simp [hq, eq_comm]
    by_cases hl : l = j
    · subst hl
      rw [DirectSum.of_eq_same]
      split_ifs with hJ
      · rw [classPart_apply]; congr 1
        exact Subtype.ext (funext fun g => (hpart g).trans (if_pos rfl))
      · have h0 : z = 0 := Subtype.ext (funext fun g => by
          by_contra h
          refine h (z.2.1 g fun h' => hJ ?_)
          exact h'.2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ g))
        rw [h0]; rfl
    · rw [DirectSum.of_eq_of_ne _ _ _ hl]
      split_ifs
      · refine (Submodule.Quotient.mk_eq_zero _).2 ?_
        show (⟨quantumPart R D l z.1, quantumPart_mem_cycles hD l hz⟩ : khovanovCycles R D i l) ∈ _
        rw [show (⟨quantumPart R D l z.1,
          quantumPart_mem_cycles hD l hz⟩ : khovanovCycles R D i l) = 0
          from Subtype.ext (funext fun g => (hpart g).trans (if_neg hl))]
        exact zero_mem _
      · rfl

/-- The inclusion of the homology of one bidegree. -/
noncomputable def bidegreeIncl (i j : ℤ) :
    khovanovHomology R D i j →ₗ[R]
      totalCycles R D i ⧸ (totalBoundaries R D i).comap (totalCycles R D i).subtype :=
  Submodule.mapQ _ _
    (Submodule.inclusion (inf_le_inf_right _ (khovanovChains_le_totalChains i j)))
    fun _ ⟨a, ha, he⟩ => ⟨a, khovanovChains_le_totalChains _ j ha, he⟩

lemma bidegreeIncl_classParts (hD : D.IsPlanar) (i : ℤ) (v : totalCycles R D i) :
    DirectSum.toModule R ℤ _ (bidegreeIncl i) (classParts (R := R) hD i v) =
      Submodule.Quotient.mk v := by
  rw [classParts, LinearMap.sum_apply, map_sum]
  simp only [LinearMap.comp_apply, DirectSum.toModule_lof, classPart_apply, bidegreeIncl,
    Submodule.mapQ_apply]
  refine Eq.trans (map_sum ((totalBoundaries R D i).comap (totalCycles R D i).subtype).mkQ
    _ _).symm ?_
  refine congrArg _ (Subtype.ext ?_)
  rw [AddSubmonoidClass.coe_finsetSum]
  exact sum_quantumPart v.1

/-- Cycles modulo boundaries of one homological degree are the sum over the quantum degrees, the
class of a cycle of one bidegree being its class in that bidegree. -/
theorem exists_totalHomology_equiv (hD : D.IsPlanar) (i : ℤ) :
    ∃ e : (totalCycles R D i ⧸
        (totalBoundaries R D i).comap (totalCycles R D i).subtype) ≃ₗ[R]
      DirectSum ℤ (fun j => khovanovHomology R D i j),
      ∀ (j : ℤ) (z : khovanovCycles R D i j) (h : z.1 ∈ totalCycles R D i),
        e (Submodule.Quotient.mk ⟨z.1, h⟩) =
          DirectSum.of (fun j => khovanovHomology R D i j) j (Submodule.Quotient.mk z) := by
  refine ⟨(LinearEquiv.ofBijective (DirectSum.toModule R ℤ _ (bidegreeIncl i)) ⟨?_, ?_⟩).symm,
    fun j z h => (LinearEquiv.symm_apply_eq _).2 ?_⟩
  · intro x y h
    obtain ⟨u, rfl⟩ := classParts_surjective hD i x
    obtain ⟨v, rfl⟩ := classParts_surjective hD i y
    rw [bidegreeIncl_classParts, bidegreeIncl_classParts, Submodule.Quotient.eq,
      ← ker_classParts hD] at h
    conv_lhs => rw [← sub_add_cancel u v, map_add, LinearMap.mem_ker.1 h, zero_add]
  · intro y
    induction y using Submodule.Quotient.induction_on with | _ v => ?_
    exact ⟨classParts hD i v, bidegreeIncl_classParts hD i v⟩
  · exact (DirectSum.toModule_lof R (φ := bidegreeIncl i) j
      (Submodule.Quotient.mk z : khovanovHomology R D i j)).symm

end Canon.LinkHomology
