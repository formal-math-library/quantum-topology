import Canon.Other.Proofs.Lemmas.Algebra.Homology.BoundedTotalFirst
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.AttachedMarking
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.GluingInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.InnerEdgeMarking

/-!
# Attaching a crossing as a functor

Gluing with the complex of one crossing, two of whose ends replace two boundary points, is a
functor between homotopy categories of complexes. It sends the complex of a code to that of the
code with the crossing attached, and commutes with the shifts `⟨p⟩{q}`.

## Main definitions

* `attachFunctor`: gluing with the complex of a crossing.

## Main results

* `nonempty_attachFunctor_obj`: the image of the complex of a code;
* `nonempty_attachFunctor_shift`: the functor commutes with shifts.
-/

noncomputable section

open CategoryTheory Limits MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open MatrixFactorization KhovanovRozansky.Gluing VirtualTangleDiagram ArcCode Marking

variable {m : ℕ}

/-- Directions `ε₂` at the ends of a piece attached at the ends `e` that continue the directions
`ε` inside and give `ε'` outside. -/
structure IsAttached (e : Fin 2 ↪ Fin m) (ε : Fin m → Bool) (ε₂ : Fin (2 + 2) → Bool)
    (ε' : Fin m → Bool) : Prop where
  inner : ∀ c, ε₂ (innerEnd c) = !ε (e c)
  outer : ∀ c, ε₂ (outerEnd c) = ε' (e c)
  rest : ∀ i, (∀ c, i ≠ e c) → ε' i = ε i

lemma isInward_stripCrossing_eq (r : Fin 4) (p : Bool) (x : Fin (2 + 2)) :
    (stripCrossing r p).isInward x = !slotLeaves p (stripSlot r x) := by
  revert r p x
  decide

/-- An attached crossing carries the directions. -/
lemma isAttached_attachCrossing (D : VirtualTangleDiagram m) (e : Fin 2 ↪ Fin m) (r : Fin 4)
    (p : Bool) (h : ∀ c, D.isInward (e c) = slotLeaves p (innerSlot r c)) :
    IsAttached e D.isInward (stripCrossing r p).isInward (D.attachCrossing e r p h).isInward where
  inner c := by rw [isInward_stripCrossing_eq, h c]
  outer c := by
    rw [isInward_stripCrossing_eq]
    show _ = attachDirs D e r p (e c)
    unfold attachDirs
    fin_cases c
    · exact (if_pos rfl).symm
    · exact ((if_neg (e.injective.ne (by decide))).trans (if_pos rfl)).symm
  rest i hi := (if_neg (hi 0)).trans (if_neg (hi 1))

variable {e : Fin 2 ↪ Fin m} {ε ε' : Fin m → Bool} {ε₂ : Fin (2 + 2) → Bool}

lemma IsAttached.subst_add (ha : IsAttached e ε ε₂ ε') (n : ℕ) :
    subst (attachLeft e) (boundaryPotential n ε) +
      subst (attachRight e) (boundaryPotential n ε₂) =
      C (boundaryPotential n ε') := by
  classical
  let E : Fin 2 ⊕ Fin 2 ≃ Fin (2 + 2) :=
    Equiv.ofBijective (Sum.elim outerEnd innerEnd) (by decide)
  simp only [boundaryPotential, subst, map_sum, map_mul, map_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, aeval_X, apply_ite, map_neg, map_one]
  rw [← E.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← eq_sub_iff_add_eq',
    ← Finset.sum_sub_distrib]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) fun i _ hi => ?_,
    Finset.sum_map]
  · refine Finset.sum_congr rfl fun c _ => ?_
    simp only [E, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr, attachRight,
      endCases_outerEnd, endCases_innerEnd, attachLeft_end, ha.inner c, ha.outer c]
    cases ε (e c) <;> simp <;> ring
  · have h : ∀ c, i ≠ e c := fun c hc =>
      hi (Finset.mem_map.2 ⟨c, Finset.mem_univ _, hc.symm⟩)
    simp [attachLeft_of_ne h, ha.rest i h]

/-- The data of gluing a piece at the ends `e`: the two ends become joins. -/
def IsAttached.data (ha : IsAttached e ε ε₂ ε') (n : ℕ) :
    Data n (Fin 2) (boundaryPotential n ε) (boundaryPotential n ε₂) (boundaryPotential n ε') :=
  ⟨attachLeft e, attachRight e, attachLeft_degree, attachRight_degree, ha.subst_add n⟩

/-- A marking glued as an attached piece has its data. -/
lemma IsAttached.data_eq (ha : IsAttached e ε ε₂ ε') (n : ℕ) {D₁ D : VirtualTangleDiagram m}
    {D₂ : VirtualTangleDiagram (2 + 2)} {μ₁ : Marking D₁} {μ₂ : Marking D₂} {μ : Marking D}
    (G : GluedMarking (Fin 2) μ₁ μ₂ μ) (hl : G.left = attachLeft e) (hr : G.right = attachRight e)
    (hε₁ : D₁.isInward = ε) (hε₂ : D₂.isInward = ε₂) (hε : D.isInward = ε') :
    G.data n hε₁ hε₂ hε = ha.data n := by
  simp only [GluedMarking.data, IsAttached.data, hl, hr]

lemma isEmpty_marklessCircle_ofStripCrossing (r : Fin 4) (p : Bool) :
    IsEmpty (Marking.ofStripCrossing r p).MarklessCircle :=
  ⟨fun f => f.1.elim0⟩

/-- The complex of a marking vanishes outside its heights. -/
lemma isZero_homotopyCube {b : ℕ} {D : VirtualTangleDiagram b} (μ : Marking D) (n : ℕ)
    {δ : Fin b → Bool} (hδ : D.isInward = δ) {j : ℤ} (hj : j ∉ GluedMarking.heights D) :
    IsZero ((μ.homotopyCube n hδ).X j) :=
  Functor.map_isZero (finiteCohomology n (boundaryPotential n δ)).ι
    (Marking.isZero_chainsObj μ hδ
      ⟨fun x => hj (Finset.mem_image.2 ⟨x.1.1, Finset.mem_univ _, x.1.2⟩)⟩)

variable {r : Fin 4} {p : Bool}

/-- Gluing with the complex of a crossing at the ends `e`. -/
def attachFunctor (ha : IsAttached e ε (stripCrossing r p).isInward ε') (n : ℕ) :
    HomotopyCategory (CategoryTheory.Quotient (homotopic n (boundaryPotential n ε)))
        (ComplexShape.up ℤ) ⥤
      HomotopyCategory (CategoryTheory.Quotient (homotopic n (boundaryPotential n ε')))
        (ComplexShape.up ℤ) :=
  BoundedTotal.functor (glueFunctor (ha.data n)).flip
    ((Marking.ofStripCrossing r p).homotopyCube n rfl)
    (GluedMarking.heights (stripCrossing r p))

instance attachFunctor_additive (ha : IsAttached e ε (stripCrossing r p).isInward ε') (n : ℕ) :
    (attachFunctor ha n).Additive :=
  inferInstanceAs (BoundedTotal.functor _ _ _).Additive

/-- The functor sends the complex of a code to that of the code with the crossing attached. -/
theorem nonempty_attachFunctor_obj {D : VirtualTangleDiagram m}
    (h : ∀ c, D.isInward (e c) = slotLeaves p (innerSlot r c))
    (ha : IsAttached e ε (stripCrossing r p).isInward ε') (n : ℕ) (hε : D.isInward = ε)
    (hε' : (D.attachCrossing e r p h).isInward = ε') (μ : Marking D)
    (ν : Marking (D.attachCrossing e r p h)) :
    Nonempty ((attachFunctor ha n).obj
        ((HomotopyCategory.quotient _ _).obj (μ.homotopyCube n hε)) ≅
      (HomotopyCategory.quotient _ _).obj (ν.homotopyCube n hε')) := by
  obtain ⟨μ', G, hl, hr⟩ := exists_gluedMarking_attachCrossing D e r p h (Marking.oneOnEach D)
    (isEmpty_marklessCircle_oneOnEach D)
  have e₁ : Nonempty (BoundedTotal.total (glueFunctor (ha.data n)).flip
      ((Marking.ofStripCrossing r p).homotopyCube n rfl)
      (GluedMarking.heights (stripCrossing r p))
      ((Marking.oneOnEach D).homotopyCube n hε) ≅ μ'.homotopyCube n hε') :=
    ha.data_eq n G hl hr hε rfl hε' ▸ ⟨G.cubeIsoFlip n hε rfl hε'⟩
  obtain ⟨e₁⟩ := e₁
  obtain ⟨a⟩ := Marking.nonempty_tangleComplex_iso_marking n hε μ (Marking.oneOnEach D)
  obtain ⟨b⟩ := Marking.nonempty_tangleComplex_iso_marking n hε' μ' ν
  exact ⟨(attachFunctor ha n).mapIso
      (((finiteCohomology n _).ι.mapHomotopyCategory _).mapIso a) ≪≫
    (HomotopyCategory.quotient _ _).mapIso e₁ ≪≫
      ((finiteCohomology n _).ι.mapHomotopyCategory _).mapIso b⟩

/-- The functor commutes with the shifts. -/
theorem nonempty_attachFunctor_shift (ha : IsAttached e ε (stripCrossing r p).isInward ε')
    (n : ℕ) (q : ZMod 2) (s : ℤ)
    (X : HomotopyCategory (CategoryTheory.Quotient (homotopic n (boundaryPotential n ε)))
      (ComplexShape.up ℤ)) :
    Nonempty ((attachFunctor ha n).obj
        (((quotientShift n _ q s).mapHomotopyCategory _).obj X) ≅
      ((quotientShift n _ q s).mapHomotopyCategory _).obj ((attachFunctor ha n).obj X)) := by
  obtain ⟨K⟩ := X
  exact ⟨((HomotopyCategory.quotient _ _).mapIso
    (BoundedTotal.commuteIso (glueFunctor (ha.data n)).flip (quotientShift n _ q s)
      (quotientShift n _ q s) (shiftLeftAt (ha.data n) q s)
      (shiftLeftAt_naturality (ha.data n) q s) K)).symm⟩

end Canon.LinkHomology.KhovanovRozansky
