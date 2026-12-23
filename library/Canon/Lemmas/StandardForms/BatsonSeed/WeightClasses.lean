/-
The homology of the deformed complex for weights with invertible differences.
-/
import Canon.Lemmas.StandardForms.BatsonSeed.ClassLayering
import Canon.Lemmas.Khovanov.TotalHomology
import Canon.StandardForms.SplitAlong

/-!
# The homology of the deformed complex and split unions of sublinks

Over a commutative ring let the difference of any two different weights be a unit.  Then changing
crossings between components of different weights gives isomorphic deformed complexes, and on a
diagram without such crossings the perturbation is zero.  So the homology of the deformed complex
is the Khovanov homology of every split union of the sublinks of equal weight.

## Main results

* `StandardForms.BatsonSeed.exists_homology_equiv_classBalls`: the homology on some split union.
* `StandardForms.BatsonSeed.exists_splitUnionOfSublinks`: split unions and their diagrams exist.
* `StandardForms.BatsonSeed.nonempty_homology_equiv_splitUnionOfSublinks`: every split union.
-/

open scoped Manifold DirectSum
open Metric Diagram KhovanovB FilteredComplex

namespace StandardForms

namespace BatsonSeed

variable {n : ℕ} {R : Type*} [CommRing R]
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A filtered homotopy equivalence over a ring is one for the filtrations with the one step
`⊤`. -/
theorem filteredHomotopyEquiv_top_of_ring {M M' : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] {d : M →ₗ[R] M} {G : ℤ → Submodule R M} {d' : M' →ₗ[R] M'}
    {G' : ℤ → Submodule R M'} (h : FilteredHomotopyEquiv d G d' G') :
    FilteredHomotopyEquiv d (fun _ => ⊤) d' (fun _ => ⊤) := by
  obtain ⟨f, g, k, k', h1, h2, h3, h4, -, -, -, -⟩ := h
  exact ⟨f, g, k, k', h1, h2, h3, h4, fun _ _ _ => trivial, fun _ _ _ => trivial,
    fun _ _ _ => trivial, fun _ _ _ => trivial⟩

/-- **A change of a crossing between components of different weights** whose difference is a unit
gives an isomorphic deformed complex, for suitable signs. -/
theorem exists_signs_homotopyEquiv_crossingChange {P : PD} (hP : P.IsPlanar) {x : P.Crossing}
    (hP' : (P.crossingChange x).IsPlanar) (w : P.Component → R)
    {s : P.Crossing → ℤˣ} (hs : P.IsSignAssignment s)
    (hx : IsUnit (w (P.overComponent x) - w (P.underComponent x))) :
    ∃ s' : (P.crossingChange x).Crossing → ℤˣ, (P.crossingChange x).IsSignAssignment s' ∧
      FilteredHomotopyEquiv (batsonSeedDifferential R P s w) (fun _ => ⊤)
        (batsonSeedDifferential R (P.crossingChange x) s' w) (fun _ => ⊤) := by
  let s' : (P.crossingChange x).Crossing → ℤˣ := Function.update s x (-s x)
  have hweight : batsonSeedWeight (D := P.crossingChange x) s' w = batsonSeedWeight s w := by
    funext y
    simp only [batsonSeedWeight]
    exact P.weight_crossingChange x s w y
  have hunit : IsUnit (batsonSeedWeight s w x) := by
    refine IsUnit.mul ?_ hx
    rcases Int.units_eq_one_or (s x) with h | h <;> simp [h]
  refine ⟨s', P.signs_crossingChange x hs, ?_⟩
  have hdP := batsonSeedDifferential_eq_deformedMatrix (R := R) hP s w
  have hdP' := batsonSeedDifferential_eq_deformedMatrix (R := R) hP' s' w
  rw [hweight] at hdP'
  rw [hdP, hdP']
  exact filteredHomotopyEquiv_of_linearEquiv (changeChains P x hunit)
    (changeChains_vecMul P x hunit) fun _ _ => by simp

/-- **The homology on a split link.**  For weights with invertible differences the homology of the
deformed complex is the Khovanov homology of a link with the weight classes in disjoint balls and
the sublinks of equal weight those of the given link. -/
theorem exists_homology_equiv_classBalls {w : Fin n → R}
    (hw : ∀ a b, w a ≠ w b → IsUnit (w a - w b)) {P : PD} {o : P.Orientation}
    {e : P.Component ≃ Fin n} (hP : P.IsNumberedDiagramOfSphere o K e) {s : P.Crossing → ℤˣ}
    (hs : P.IsSignAssignment s) :
    ∃ (M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (p : ℕ → EuclideanSpace ℝ (Fin 3)) (r : ℕ → ℝ),
      (∀ a b, a ≠ b → Disjoint (closedBall (p a) (r a)) (closedBall (p b) (r b))) ∧
      (∀ i t, M i t ∈ closedBall (p (classIndex w i)) (r (classIndex w i))) ∧
      (∀ (m : ℕ) (f : Fin m ↪ Fin n) (a : ℕ), (∀ k, classIndex w (f k) = a) →
        (M.sublink f).toSphere.IsotopicB (K.sublink f)) ∧
      ∃ (Q : PD) (q : Q.Orientation), Q.IsDiagramOfSphere q M.toSphere ∧
        Nonempty ((LinearMap.ker (batsonSeedDifferential R P s fun a => w (e a)) ⧸
            (LinearMap.range (batsonSeedDifferential R P s fun a => w (e a))).submoduleOf
              (LinearMap.ker (batsonSeedDifferential R P s fun a => w (e a)))) ≃ₗ[R]
          ⨁ b : ℤ × ℤ, KhovanovB.homology R Q q b.1 b.2) := by
  obtain ⟨N, hN⟩ : ∃ N, (invertedCrossings (classIndex w) P e).card = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing P K with
  | _ N ih =>
  rcases (invertedCrossings (classIndex w) P e).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · obtain ⟨M, p, r, hK, hdisj, hmem, hsub⟩ := exists_classBalls_of_no_inverted hP h0
    obtain ⟨Q, q, g, hQ, hmix⟩ := exists_unmixed_numberedDiagram_of_classBalls (c := classIndex w)
      hK (fun i j hij => hdisj _ _ hij) hmem
    obtain ⟨sQ, hsQ⟩ := hQ.isDiagramOfSphere.isPlanar.exists_signs
    have hzero : batsonSeedDifferential R Q sQ (fun a => w (g a)) = differential R Q := by
      rw [batsonSeedDifferential, batsonSeedPerturbation, Finset.sum_eq_zero, add_zero]
      intro y _
      rw [batsonSeedWeight, show w (g (Q.overComponent y)) = w (g (Q.underComponent y)) from
        classIndex_eq_iff.1 (hmix y), sub_self, mul_zero, zero_smul]
    have hequiv := filteredHomotopyEquiv_batsonSeed hP hQ w hs hsQ
    rw [hzero] at hequiv
    obtain ⟨E⟩ := (filteredHomotopyEquiv_top_of_ring hequiv).nonempty_homologyEquiv
    obtain ⟨E'⟩ := nonempty_directSum_homology_equiv_totalHomology R hQ.isDiagramOfSphere.isPlanar q
    refine ⟨M, p, r, hdisj, hmem, hsub, Q, q, ?_, ⟨E.trans E'.symm⟩⟩
    obtain ⟨L₂, D₂, comp₂, par₂, hK₂, hD₂, hm₂, -⟩ := hQ
    exact ⟨L₂, hK.symm.trans hK₂, D₂, ⟨comp₂, par₂, hm₂⟩, hD₂⟩
  · obtain ⟨K₁, hP₁, hcard, hsub₁⟩ := exists_change_inverted hP hx
    have hne : classIndex w (e (P.underComponent x)) ≠ classIndex w (e (P.overComponent x)) :=
      (Finset.mem_filter.1 hx).2.ne
    obtain ⟨s', hs', hequiv⟩ := exists_signs_homotopyEquiv_crossingChange
      hP.isDiagramOfSphere.isPlanar hP₁.isDiagramOfSphere.isPlanar (fun a => w (e a)) hs
      (hw _ _ fun h => hne (classIndex_eq_iff.2 h.symm))
    obtain ⟨M, p, r, hdisj, hmem, hsub, Q, q, hQ, ⟨E⟩⟩ :=
      ih _ (hcard.trans_eq hN) hP₁ hs' rfl
    obtain ⟨E'⟩ := hequiv.nonempty_homologyEquiv
    exact ⟨M, p, r, hdisj, hmem, fun m f a hf => (hsub m f a hf).trans (hsub₁ m f a hf), Q, q,
      hQ, ⟨E'.trans E⟩⟩

/-- **Split unions of the sublinks of equal weight exist**, with diagrams. -/
theorem exists_splitUnionOfSublinks {ι : Type*}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (w : Fin n → ι) :
    ∃ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
        (o' : D'.Orientation),
      IsSplitUnionOfSublinks K w K' ∧ D'.IsDiagramOfSphere o' K' := by
  classical
  obtain ⟨P, o, e, hP⟩ := PD.exists_isNumberedDiagramOfSphere K
  obtain ⟨N, hN⟩ : ∃ N, (invertedCrossings (classIndex w) P e).card = N := ⟨_, rfl⟩
  obtain ⟨M, p, r, hdisj, hmem, hsub⟩ :
      ∃ (M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (p : ℕ → EuclideanSpace ℝ (Fin 3)) (r : ℕ → ℝ),
        (∀ a b, a ≠ b → Disjoint (closedBall (p a) (r a)) (closedBall (p b) (r b))) ∧
        (∀ i t, M i t ∈ closedBall (p (classIndex w i)) (r (classIndex w i))) ∧
        ∀ (m : ℕ) (f : Fin m ↪ Fin n) (a : ℕ), (∀ k, classIndex w (f k) = a) →
          (M.sublink f).toSphere.IsotopicB (K.sublink f) := by
    induction N using Nat.strong_induction_on generalizing P K with
    | _ N ih =>
    rcases (invertedCrossings (classIndex w) P e).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · obtain ⟨M, p, r, -, hdisj, hmem, hsub⟩ := exists_classBalls_of_no_inverted hP h0
      exact ⟨M, p, r, hdisj, hmem, hsub⟩
    · obtain ⟨K₁, hP₁, hcard, hsub₁⟩ := exists_change_inverted hP hx
      obtain ⟨M, p, r, hdisj, hmem, hsub⟩ := ih _ (hcard.trans_eq hN) K₁ _ _ _ hP₁ rfl
      exact ⟨M, p, r, hdisj, hmem, fun m f a hf => (hsub m f a hf).trans (hsub₁ m f a hf)⟩
  obtain ⟨D', o', e', hD'⟩ := PD.exists_isNumberedDiagramOfSphere (M.toSphere)
  have hext : ∀ {β : Type} (g : ℕ → β) (z : ι → β) (i : Fin n),
      Function.extend w (fun i => g (classIndex w i)) z (w i) = g (classIndex w i) :=
    fun g z i => Function.FactorsThrough.extend_apply
      (fun a b h => congrArg g (classIndex_eq_iff.2 h)) z i
  refine ⟨M.toSphere, D', o', ⟨M, Knot.Link.IsotopicB.refl _, ⟨M,
    Function.extend w (fun i => p (classIndex w i)) 0,
    Function.extend w (fun i => r (classIndex w i)) 0, Knot.Link.IsotopicB.refl _, ?_,
    fun i t => ?_⟩, fun m f a hf => ?_⟩, hD'.isDiagramOfSphere⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    simp only [hext]
    exact hdisj _ _ (classIndex_eq_iff.not.2 hij)
  · rw [hext, hext]
    exact hmem i t
  · rcases isEmpty_or_nonempty (Fin m) with h | h
    · exact hsub m f 0 fun k => isEmptyElim k
    · refine hsub m f (classIndex w (f (Classical.arbitrary _))) fun k => classIndex_eq_iff.2 ?_
      have h1 : w (f k) = a := (hf ▸ Set.mem_range_self k : f k ∈ w ⁻¹' {a})
      have h2 : w (f (Classical.arbitrary (Fin m))) = a :=
        (hf ▸ Set.mem_range_self _ : f (Classical.arbitrary (Fin m)) ∈ w ⁻¹' {a})
      exact h1.trans h2.symm

/-- **The homology of the deformed complex is the Khovanov homology of every split union of the
sublinks of equal weight**, for weights with invertible differences. -/
theorem nonempty_homology_equiv_splitUnionOfSublinks {w : Fin n → R}
    (hw : ∀ a b, w a ≠ w b → IsUnit (w a - w b)) {P : PD} {o : P.Orientation}
    {e : P.Component ≃ Fin n} (hP : P.IsNumberedDiagramOfSphere o K e) {s : P.Crossing → ℤˣ}
    (hs : P.IsSignAssignment s)
    {K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {D' : PD}
    {o' : D'.Orientation} (hK' : IsSplitUnionOfSublinks K w K')
    (hD' : D'.IsDiagramOfSphere o' K') :
    Nonempty ((LinearMap.ker (batsonSeedDifferential R P s fun a => w (e a)) ⧸
        (LinearMap.range (batsonSeedDifferential R P s fun a => w (e a))).submoduleOf
          (LinearMap.ker (batsonSeedDifferential R P s fun a => w (e a)))) ≃ₗ[R]
      ⨁ b : ℤ × ℤ, KhovanovB.homology R D' o' b.1 b.2) := by
  obtain ⟨M, p, r, hdisj, hmem, hsub, Q, q, hQ, ⟨E⟩⟩ := exists_homology_equiv_classBalls hw hP hs
  obtain ⟨L', hL', ⟨L'', p', r', hiso, hdisj', hmem'⟩, hsub'⟩ := hK'
  -- the balls of the split union, by the numbers of the classes
  let p'' : ℕ → EuclideanSpace ℝ (Fin 3) := fun k => if h : k < n then p' (w ⟨k, h⟩) else 0
  let r'' : ℕ → ℝ := fun k => if h : k < n then r' (w ⟨k, h⟩) else 0
  have hrep : ∀ i, p'' (classIndex w i) = p' (w i) ∧ r'' (classIndex w i) = r' (w i) := fun i => by
    have h : w (Quotient.mk (Setoid.ker w) i).out = w i := Quotient.mk_out (s := Setoid.ker w) i
    constructor <;> simp only [p'', r'', classIndex, Fin.is_lt, dif_pos, Fin.eta, h]
  have hMQ : L''.IsotopicB M := by
    refine isotopicB_of_classBalls (c := classIndex w) p'' r'' (fun i j hij => ?_) (fun i t => ?_)
      p r (fun i j hij => hdisj _ _ hij) hmem fun i m f hf => ?_
    · rw [(hrep i).1, (hrep i).2, (hrep j).1, (hrep j).2]
      exact hdisj' ⟨i, rfl⟩ ⟨j, rfl⟩ fun h => hij (classIndex_eq_iff.2 h)
    · rw [(hrep i).1, (hrep i).2]
      exact hmem' i t
    · have hf' : Set.range f = w ⁻¹' {w i} := by
        rw [hf]
        ext k
        exact classIndex_eq_iff
      refine Knot.Link.isotopic_of_isotopic_toSphere ?_
      exact ((Knot.Link.IsotopicB.toSphere (hiso.sublink f)).symm.trans (hsub' m f _ hf')).trans
        (hsub m f (classIndex w i) fun k =>
          (hf ▸ Set.mem_range_self k : f k ∈ classIndex w ⁻¹' {classIndex w i})).symm
  have hK'M : K'.IsotopicB M.toSphere :=
    hL'.trans (Knot.Link.IsotopicB.toSphere (hiso.trans hMQ))
  refine ⟨E.trans (DFinsupp.mapRange.linearEquiv fun b => ?_)⟩
  exact (nonempty_homologyEquiv_of_planarChain R (hQ.planarChain hD' hK'M.symm.equivalent)
    b.1 b.2).some

end BatsonSeed

end StandardForms
