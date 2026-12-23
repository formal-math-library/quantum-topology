import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.CutComplex
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.DividedPowerClasses
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Basic

/-!
# The higher Serre element of the classes of divided powers

The summand `E i ^ (a) ⊗ E j ^ (n) ⊗ E i ^ (b)` of a word is cut out by the idempotent of the two
outer blocks times that of the middle one. A split complex of the outer idempotents whose maps
towards larger `a` commute with the middle idempotent gives the vanishing of the higher Serre
element of the classes of divided powers.

## Main definitions

* `Canon.QuiverHecke.serreWord`, `Canon.QuiverHecke.outerIdempotent`,
  `Canon.QuiverHecke.middleIdempotent`.

## Main statements

* `Canon.higherSerre_quiverHeckeDividedClass_eq_zero_of_complex`
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe u

variable {I : Type u} {k : Type*} [CommRing k]

namespace QuiverHecke

/-- The word `i ^ a j ^ n i ^ b`. -/
def serreWord (i j : I) (n a b : ℕ) : List I :=
  List.replicate a i ++ (List.replicate n j ++ List.replicate b i)

end QuiverHecke

open TwoPresentation QuiverHecke GradedTwoQuiver GeneralizedCartanMatrix

variable {C : GeneralizedCartanMatrix I} (P : TwoKacMoodyParameters C k) (i j : I) (n : ℕ)

namespace QuiverHecke

/-- The idempotent of the divided power as a combination of diagrams of the quiver Hecke
category. -/
def dividedDiagram (r : ℕ) : (quiverHeckeCategory P).quiver.DiagramAlgebra k :=
  (quiverHeckeCategory P).quiver.staircaseLongest k i (Generator.dot i) (Generator.cross i i) r

/-- The idempotents of the divided powers of the outer blocks of `i ^ a j ^ n i ^ b`. -/
def outerIdempotent (a b : ℕ) : (quiverHeckeCategory P).quiver.DiagramAlgebra k :=
  (quiverHeckeCategory P).quiver.whisker k [] (List.replicate n j ++ List.replicate b i)
      (dividedDiagram P i a) *
    (quiverHeckeCategory P).quiver.whisker k (List.replicate a i ++ List.replicate n j) []
      (dividedDiagram P i b)

/-- The idempotent of the divided power of the middle block of `i ^ a j ^ n i ^ b`. -/
def middleIdempotent (a b : ℕ) : (quiverHeckeCategory P).quiver.DiagramAlgebra k :=
  (quiverHeckeCategory P).quiver.whisker k (List.replicate a i) (List.replicate b i)
    (dividedDiagram P j n)

end QuiverHecke

lemma dividedDiagram_mem (r : ℕ) :
    dividedDiagram P i r ∈
      (quiverHeckeCategory P).quiver.diagrams k (List.replicate r i) (List.replicate r i) :=
  (isNilHeckeStrand_quiverHeckeCategory P i).staircaseLongest_mem_diagrams r

lemma dividedDiagram_idem (r : ℕ) :
    (quiverHeckeCategory P).Congr PUnit.unit (List.replicate r i) (List.replicate r i)
      (dividedDiagram P i r * dividedDiagram P i r) (dividedDiagram P i r) :=
  (isNilHeckeStrand_quiverHeckeCategory P i).isIdempotent_staircaseLongest _ r

lemma whisker_mem_serreWord {a b : ℕ} :
    (quiverHeckeCategory P).quiver.whisker k [] (List.replicate n j ++ List.replicate b i)
        (dividedDiagram P i a) ∈
      (quiverHeckeCategory P).quiver.diagrams k (serreWord i j n a b) (serreWord i j n a b) ∧
    (quiverHeckeCategory P).quiver.whisker k (List.replicate a i ++ List.replicate n j) []
        (dividedDiagram P i b) ∈
      (quiverHeckeCategory P).quiver.diagrams k (serreWord i j n a b) (serreWord i j n a b) ∧
    middleIdempotent P i j n a b ∈
      (quiverHeckeCategory P).quiver.diagrams k (serreWord i j n a b) (serreWord i j n a b) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [serreWord] using whisker_mem_diagrams [] (List.replicate n j ++ List.replicate b i)
      (dividedDiagram_mem P i a)
  · have hb := whisker_mem_diagrams (List.replicate a i ++ List.replicate n j) []
      (dividedDiagram_mem P i b)
    simp only [List.append_nil, List.append_assoc] at hb
    exact hb
  · simpa [serreWord, middleIdempotent] using
      whisker_mem_diagrams (List.replicate a i) (List.replicate b i) (dividedDiagram_mem P j n)

lemma outerIdempotent_mem {a b : ℕ} :
    outerIdempotent P i j n a b ∈
      (quiverHeckeCategory P).quiver.diagrams k (serreWord i j n a b) (serreWord i j n a b) :=
  mul_mem_diagrams (whisker_mem_serreWord P i j n).1 (whisker_mem_serreWord P i j n).2.1

/-- The outer idempotent commutes with the middle one, modulo the relations. -/
lemma outerIdempotent_comm {a b : ℕ} :
    (quiverHeckeCategory P).Congr PUnit.unit (serreWord i j n a b) (serreWord i j n a b)
      (outerIdempotent P i j n a b * middleIdempotent P i j n a b)
      (middleIdempotent P i j n a b * outerIdempotent P i j n a b) := by
  obtain ⟨hL, hR, hM⟩ := whisker_mem_serreWord P i j n (a := a) (b := b)
  have hLM : (quiverHeckeCategory P).Congr PUnit.unit (serreWord i j n a b) (serreWord i j n a b)
      ((quiverHeckeCategory P).quiver.whisker k [] (List.replicate n j ++ List.replicate b i)
          (dividedDiagram P i a) * middleIdempotent P i j n a b)
      (middleIdempotent P i j n a b *
        (quiverHeckeCategory P).quiver.whisker k [] (List.replicate n j ++ List.replicate b i)
          (dividedDiagram P i a)) := by
    simpa [serreWord, middleIdempotent] using slide (S := quiverHeckeCategory P)
      (lam := PUnit.unit) (u := []) (m := []) (v := List.replicate b i)
      (dividedDiagram_mem P i a) (dividedDiagram_mem P j n)
  have hMR : (quiverHeckeCategory P).Congr PUnit.unit (serreWord i j n a b) (serreWord i j n a b)
      (middleIdempotent P i j n a b *
        (quiverHeckeCategory P).quiver.whisker k (List.replicate a i ++ List.replicate n j) []
          (dividedDiagram P i b))
      ((quiverHeckeCategory P).quiver.whisker k (List.replicate a i ++ List.replicate n j) []
          (dividedDiagram P i b) * middleIdempotent P i j n a b) := by
    simpa [serreWord, middleIdempotent] using slide (S := quiverHeckeCategory P)
      (lam := PUnit.unit) (u := List.replicate a i) (m := []) (v := [])
      (dividedDiagram_mem P j n) (dividedDiagram_mem P i b)
  have h₁ := hMR.symm.mul_left hL
  have h₂ := hLM.mul_right hR
  simp only [← mul_assoc] at h₁ h₂
  rw [outerIdempotent, ← mul_assoc]
  exact h₁.trans h₂

lemma middleIdempotent_idem {a b : ℕ} :
    (quiverHeckeCategory P).Congr PUnit.unit (serreWord i j n a b) (serreWord i j n a b)
      (middleIdempotent P i j n a b * middleIdempotent P i j n a b)
      (middleIdempotent P i j n a b) := by
  simpa [serreWord, middleIdempotent] using
    Congr.whisker (lam := PUnit.unit) (List.replicate a i) (List.replicate b i)
      (dividedDiagram_idem P j n)

/-- The product of three classes is the class of the idempotent of the three blocks. -/
lemma quiverHeckeDividedClass_mul_mul (a b : ℕ) :
    ∃ (he : outerIdempotent P i j n a b * middleIdempotent P i j n a b ∈
        (quiverHeckeCategory P).quiver.diagrams k (serreWord i j n a b) (serreWord i j n a b))
      (hee : (quiverHeckeCategory P).Congr PUnit.unit (serreWord i j n a b) (serreWord i j n a b)
        (outerIdempotent P i j n a b * middleIdempotent P i j n a b *
          (outerIdempotent P i j n a b * middleIdempotent P i j n a b))
        (outerIdempotent P i j n a b * middleIdempotent P i j n a b)),
      quiverHeckeDividedClass P i a * quiverHeckeDividedClass P j n *
          quiverHeckeDividedClass P i b =
        K0.of (diagramSummand (S := quiverHeckeCategory P) (lam := PUnit.unit) (mu := PUnit.unit)
          (Subsingleton.elim _ _) _ he hee) := by
  let q := (quiverHeckeCategory P).quiver
  let d := fun l r => dividedDiagram P l r
  obtain ⟨hL, hR, hM⟩ := whisker_mem_serreWord P i j n (a := a) (b := b)
  have hin_mem : q.whisker k [] (List.replicate b i) (d j n) *
      q.whisker k (List.replicate n j) [] (d i b) ∈
        q.diagrams k (List.replicate n j ++ List.replicate b i)
          (List.replicate n j ++ List.replicate b i) :=
    juxtapose_mem_diagrams (ha := dividedDiagram_mem P j n)
      (hb := dividedDiagram_mem P i b)
  have hin_idem := congr_juxtapose_idem (S := quiverHeckeCategory P) (lam := PUnit.unit)
    (mu := PUnit.unit) (hv := Subsingleton.elim _ _)
    (ha := dividedDiagram_mem P j n) (haa := dividedDiagram_idem P j n)
    (hb := dividedDiagram_mem P i b) (hbb := dividedDiagram_idem P i b)
  have hval : (quiverHeckeCategory P).Congr PUnit.unit (serreWord i j n a b) (serreWord i j n a b)
      (q.whisker k [] (List.replicate n j ++ List.replicate b i) (d i a) *
        q.whisker k (List.replicate a i) []
          (q.whisker k [] (List.replicate b i) (d j n) *
            q.whisker k (List.replicate n j) [] (d i b)))
      (outerIdempotent P i j n a b * middleIdempotent P i j n a b) := by
    have h : (quiverHeckeCategory P).Congr PUnit.unit (serreWord i j n a b) (serreWord i j n a b)
        (q.whisker k (List.replicate a i) (List.replicate b i) (d j n) *
          q.whisker k (List.replicate a i ++ List.replicate n j) [] (d i b))
        (q.whisker k (List.replicate a i ++ List.replicate n j) [] (d i b) *
          q.whisker k (List.replicate a i) (List.replicate b i) (d j n)) := by
      simpa [serreWord, q] using slide (S := quiverHeckeCategory P)
        (lam := PUnit.unit) (u := List.replicate a i) (m := []) (v := [])
        (dividedDiagram_mem P j n) (dividedDiagram_mem P i b)
    rw [map_mul, whisker_whisker, whisker_whisker, outerIdempotent, middleIdempotent, mul_assoc]
    simp only [List.append_nil]
    exact h.mul_left hL
  have he : outerIdempotent P i j n a b * middleIdempotent P i j n a b ∈
      q.diagrams k (serreWord i j n a b) (serreWord i j n a b) :=
    mul_mem_diagrams (outerIdempotent_mem P i j n) hM
  have hT : q.whisker k [] (List.replicate n j ++ List.replicate b i) (d i a) *
      q.whisker k (List.replicate a i) []
        (q.whisker k [] (List.replicate b i) (d j n) *
          q.whisker k (List.replicate n j) [] (d i b)) ∈
        q.diagrams k (serreWord i j n a b) (serreWord i j n a b) :=
    juxtapose_mem_diagrams (ha := dividedDiagram_mem P i a) (hb := hin_mem)
  have hidem := congr_juxtapose_idem (S := quiverHeckeCategory P) (lam := PUnit.unit)
    (mu := PUnit.unit) (hv := Subsingleton.elim _ _)
    (ha := dividedDiagram_mem P i a) (haa := dividedDiagram_idem P i a)
    (hb := hin_mem) (hbb := hin_idem)
  have hee := ((hval.symm.mul_right he).trans (hval.symm.mul_left hT)).trans (hidem.trans hval)
  refine ⟨he, hee, ?_⟩
  rw [mul_assoc]
  show K0.mul (quiverHeckeCategory P) PUnit.unit PUnit.unit PUnit.unit
    (K0.of (quiverHeckeDividedPower P i a))
    (K0.mul (quiverHeckeCategory P) PUnit.unit PUnit.unit PUnit.unit
      (K0.of (quiverHeckeDividedPower P j n)) (K0.of (quiverHeckeDividedPower P i b))) = _
  rw [quiverHeckeDividedPower_eq_strandSummand, quiverHeckeDividedPower_eq_strandSummand,
    quiverHeckeDividedPower_eq_strandSummand, K0.mul_of_of]
  unfold IsNilHeckeStrand.strandSummand
  rw [of_hcomp_diagramSummand, K0.mul_of_of, of_hcomp_diagramSummand]
  exact of_diagramSummand_congr rfl hval

/-- A split complex of the outer idempotents kills the higher Serre element. -/
theorem higherSerre_quiverHeckeDividedClass_eq_zero_of_complex {m : ℕ} (hm : 0 < m)
    (U V : ℕ → (quiverHeckeCategory P).quiver.DiagramAlgebra k)
    (hUmem : ∀ a < m, U a ∈ (quiverHeckeCategory P).quiver.diagrams k
      (serreWord i j n a (m - a)) (serreWord i j n (a + 1) (m - (a + 1))))
    (hVmem : ∀ a < m, V a ∈ (quiverHeckeCategory P).quiver.diagrams k
      (serreWord i j n (a + 1) (m - (a + 1))) (serreWord i j n a (m - a)))
    (hEU : ∀ a < m, (quiverHeckeCategory P).Congr PUnit.unit (serreWord i j n a (m - a))
      (serreWord i j n (a + 1) (m - (a + 1))) (outerIdempotent P i j n a (m - a) * U a) (U a))
    (hUE : ∀ a < m, (quiverHeckeCategory P).Congr PUnit.unit (serreWord i j n a (m - a))
      (serreWord i j n (a + 1) (m - (a + 1)))
      (U a * outerIdempotent P i j n (a + 1) (m - (a + 1))) (U a))
    (hEV : ∀ a < m, (quiverHeckeCategory P).Congr PUnit.unit
      (serreWord i j n (a + 1) (m - (a + 1))) (serreWord i j n a (m - a))
      (outerIdempotent P i j n (a + 1) (m - (a + 1)) * V a) (V a))
    (hVE : ∀ a < m, (quiverHeckeCategory P).Congr PUnit.unit
      (serreWord i j n (a + 1) (m - (a + 1))) (serreWord i j n a (m - a))
      (V a * outerIdempotent P i j n a (m - a)) (V a))
    (hFU : ∀ a < m, (quiverHeckeCategory P).Congr PUnit.unit (serreWord i j n a (m - a))
      (serreWord i j n (a + 1) (m - (a + 1))) (middleIdempotent P i j n a (m - a) * U a)
      (U a * middleIdempotent P i j n (a + 1) (m - (a + 1))))
    (hUU : ∀ a, a + 1 < m → (quiverHeckeCategory P).Congr PUnit.unit (serreWord i j n a (m - a))
      (serreWord i j n (a + 1 + 1) (m - (a + 1 + 1))) (U a * U (a + 1)) 0)
    (h₀ : (quiverHeckeCategory P).Congr PUnit.unit (serreWord i j n 0 (m - 0))
      (serreWord i j n 0 (m - 0)) (U 0 * V 0) (outerIdempotent P i j n 0 (m - 0)))
    (hmid : ∀ a, a + 1 < m → (quiverHeckeCategory P).Congr PUnit.unit
      (serreWord i j n (a + 1) (m - (a + 1))) (serreWord i j n (a + 1) (m - (a + 1)))
      (V a * U a + U (a + 1) * V (a + 1)) (outerIdempotent P i j n (a + 1) (m - (a + 1))))
    (hlast : ∀ a, a + 1 = m → (quiverHeckeCategory P).Congr PUnit.unit
      (serreWord i j n (a + 1) (m - (a + 1))) (serreWord i j n (a + 1) (m - (a + 1)))
      (V a * U a) (outerIdempotent P i j n (a + 1) (m - (a + 1)))) :
    higherSerre (quiverHeckeDividedClass P) i j n m = 0 := by
  let S := quiverHeckeCategory P
  let w : ℕ → List I := fun a => serreWord i j n a (m - a)
  have hw : ∀ a, (PUnit.unit : PUnit) + S.quiver.pathWeight (w a) = PUnit.unit :=
    fun a => Subsingleton.elim _ _
  choose he hee hx using fun a => quiverHeckeDividedClass_mul_mul P i j n a (m - a)
  have key := sum_of_pathSummand_cut_eq_zero (S := S) (m := m)
    (M := fun a => ⟨w a, hw a, 0⟩)
    (fun a => diagramArrow (hw a) (hw a) _ (outerIdempotent_mem P i j n))
    (fun a => diagramArrow (hw a) (hw a) _ (whisker_mem_serreWord P i j n).2.2)
    (fun a => if h : a < m then diagramArrow (hw a) (hw (a + 1)) _ (hUmem a h) else 0)
    (fun a => if h : a < m then diagramArrow (hw (a + 1)) (hw a) _ (hVmem a h) else 0)
    (fun a => diagramArrow_comp.trans (diagramArrow_congr (middleIdempotent_idem P i j n)))
    (fun a => diagramArrow_comp.trans
      ((diagramArrow_congr (outerIdempotent_comm P i j n)).trans diagramArrow_comp.symm))
    (fun a h => by
      simp only [dif_pos h]
      exact diagramArrow_comp.trans (diagramArrow_congr (hEU a h)))
    (fun a h => by
      simp only [dif_pos h]
      exact diagramArrow_comp.trans (diagramArrow_congr (hUE a h)))
    (fun a h => by
      simp only [dif_pos h]
      exact diagramArrow_comp.trans (diagramArrow_congr (hEV a h)))
    (fun a h => by
      simp only [dif_pos h]
      exact diagramArrow_comp.trans (diagramArrow_congr (hVE a h)))
    (fun a h => by
      simp only [dif_pos h]
      exact diagramArrow_comp.trans ((diagramArrow_congr (hFU a h)).trans diagramArrow_comp.symm))
    (fun a h => by
      simp only [dif_pos h, dif_pos (show a < m by omega)]
      refine diagramArrow_comp.trans ((diagramArrow_congr (hb := zero_mem _) (hUU a h)).trans ?_)
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.zero_mem _))
    (fun h => by
      simp only [dif_pos h]
      exact diagramArrow_comp.trans (diagramArrow_congr h₀))
    (fun a h => by
      simp only [dif_pos h, dif_pos (show a < m by omega)]
      refine Eq.trans ?_ (diagramArrow_congr (ha := add_mem (mul_mem_diagrams (hVmem a (by omega))
        (hUmem a (by omega))) (mul_mem_diagrams (hUmem (a + 1) h) (hVmem (a + 1) h))) (hmid a h))
      rfl)
    (fun a h => by
      simp only [dif_pos (show a < m by omega)]
      exact diagramArrow_comp.trans (diagramArrow_congr (hlast a h)))
    hm (fun a => by
      rw [diagramArrow_comp]
      exact diagramArrow_comp.trans (diagramArrow_congr (hee a)))
  rw [higherSerre, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (f := fun r s => (-1 : ℤ) ^ r • (quiverHeckeDividedClass P i r *
      quiverHeckeDividedClass P j n * quiverHeckeDividedClass P i s))]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) key
  rw [hx a]
  rfl

end Canon

end
