/-
The commutator of an odd and an even collapsing field.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.CollapseField
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualAnticommute

/-!
# Collapsing fields of degree zero

A collapsing field of degree zero puts one variable, of the same degree, in the place of a sublist.
Its collapses commute with those of an odd field on disjoint sublists, so in the commutator of the
two only the nested collapses remain; its commutator with a derivation has the derivatives inside
and after the collapse, and it commutes with operations in variables that it does not see.

## Main definitions

* `QuantisationTheory.BVBFV.IsEvenKernel`: a collapsing field of degree zero.
* `QuantisationTheory.BVBFV.singleValue`: a function of one variable on lists.
* `QuantisationTheory.BVBFV.nestedPairValue`: the image of one field inside a collapse of the other.

## Main results

* `QuantisationTheory.BVBFV.collapseField_comp`: the composite of two collapsing fields.
* `QuantisationTheory.BVBFV.tripleSum_disjointValue_comm`: disjoint collapses commute.
* `QuantisationTheory.BVBFV.derivation_collapseField_of_even`: the commutator with a derivation.

This file contains lemmas and auxiliary definitions only.
-/

universe u w

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {W : GradedSpace.{u}} {R : Type w} [CommRing R]

/-- The images have at most one entry and the same degree, or do not count for `f`. -/
def IsEvenKernel (τ : List W.Point → List (R × List W.Point)) (f : List W.Point → R) : Prop :=
  ∀ S, ∀ c ∈ τ S, c.2.length ≤ 1 ∧
    (W.listDegree c.2 = W.listDegree S ∨ ∀ pre post, f (pre ++ (c.2 ++ post)) = 0)

/-- The value of `h` on the entry of a list of one entry, zero on other lists. -/
def singleValue (h : W.Point → R) : List W.Point → R
  | [y] => h y
  | _ => 0

/-- The image of a collapse by `κ` inside a collapse by `τ`. -/
def nestedPairValue (κ τ : List W.Point → List (R × List W.Point)) (U : List W.Point)
    (g : List W.Point → R) : R :=
  splitSum (fun S S' => listKernelValue (κ S)
    (singleValue fun y => listKernelValue (τ (y :: S')) g)) U

/-- Two collapses on disjoint parts, that by `κ` made first. -/
def disjointValue (κ τ : List W.Point → List (R × List W.Point)) (f : List W.Point → R)
    (S S' T : List W.Point) : R :=
  listKernelValue (κ S) fun m => koszulSign R (W.listDegree m) (W.listDegree S') *
    listKernelValue (τ S') fun m' => f (m' ++ (m ++ T))

/-- **The composite of two collapsing fields**: disjoint collapses and nested ones. -/
theorem collapseField_comp {κ : List W.Point → List (R × List W.Point)}
    (hκ : ∀ S, ∀ c ∈ κ S, c.2.length ≤ 1) (τ : List W.Point → List (R × List W.Point))
    (f : List W.Point → R) (l : List W.Point) :
    collapseField κ (collapseField τ f) l = tripleSum (disjointValue κ τ f) l +
      splitSum (fun U T => nestedPairValue κ τ U fun m => f (m ++ T)) l := by
  have hstep : ∀ S T, (listKernelValue (κ S) fun m => collapseField τ f (m ++ T)) =
      splitSum (fun S' T' => disjointValue κ τ f S S' T') T +
        splitSum (fun S' T' => listKernelValue (κ S)
          (singleValue fun y => listKernelValue (τ (y :: S')) fun m' => f (m' ++ T'))) T := by
    intro S T
    simp only [disjointValue]
    rw [← listKernelValue_splitSum, ← listKernelValue_splitSum, ← listKernelValue_add]
    refine listKernelValue_congr fun c hc => ?_
    have hlen := hκ S c hc
    rcases c with ⟨a, _ | ⟨y, _ | ⟨y', m⟩⟩⟩
    · simp [collapseField, GradedSpace.listDegree, splitSum, singleValue]
    · simp only [collapseField, List.singleton_append, splitSum_cons]
      rw [add_comm]
      exact congrArg (· + _) (splitSum_congr fun _ _ _ => by simp [GradedSpace.listDegree])
    · simp at hlen
  calc collapseField κ (collapseField τ f) l
      = splitSum (fun S T => listKernelValue (κ S) fun m => collapseField τ f (m ++ T)) l := rfl
    _ = tripleSum (disjointValue κ τ f) l + tripleSum (fun S S' T => listKernelValue (κ S)
          (singleValue fun y => listKernelValue (τ (y :: S')) fun m' => f (m' ++ T))) l := by
        simp only [hstep, splitSum_add]
        rfl
    _ = _ := by
        rw [splitSum_assoc (fun S S' T => listKernelValue (κ S)
          (singleValue fun y => listKernelValue (τ (y :: S')) fun m' => f (m' ++ T)))]
        rfl

/-- **Disjoint collapses of an odd and an even field commute.** -/
theorem tripleSum_disjointValue_comm [Algebra ℝ R] {κ τ : List W.Point → List (R × List W.Point)}
    {f : List W.Point → R} (hf : f ∈ formalFunctionals W R) (hκ : IsOddKernel κ f)
    (hτ : IsEvenKernel τ f) (l : List W.Point) :
    tripleSum (disjointValue κ τ f) l = tripleSum (disjointValue τ κ f) l := by
  rw [splitSum_swap (disjointValue τ κ f)]
  refine congrArg (fun Ψ => tripleSum Ψ l) (funext fun S => funext fun S' => funext fun T => ?_)
  simp only [disjointValue, ← listKernelValue_const_mul]
  rw [listKernelValue_comm (τ S')]
  refine listKernelValue_congr fun c hc => listKernelValue_congr fun c' hc' => ?_
  obtain ⟨hlen, hdeg⟩ := hκ S c hc
  obtain ⟨hlen', hdeg'⟩ := hτ S' c' hc'
  rcases hdeg' with hd' | hd'
  · have hswap : f (c.2 ++ (c'.2 ++ T)) =
        koszulSign R (W.listDegree c.2) (W.listDegree c'.2) * f (c'.2 ++ (c.2 ++ T)) :=
      apply_append_comm hf hlen hlen' [] T
    rw [hswap, hd', koszulSign_comm (W.listDegree S') (W.listDegree S)]
    linear_combination (-(koszulSign R (W.listDegree c.2) (W.listDegree S') *
      f (c'.2 ++ (c.2 ++ T)))) * koszulSign_mul_self (R := R) (W.listDegree S) (W.listDegree S')
  · have h1 : f (c'.2 ++ (c.2 ++ T)) = 0 := by simpa using hd' [] (c.2 ++ T)
    have h2 : f (c.2 ++ (c'.2 ++ T)) = 0 := by simpa using hd' c.2 T
    simp [h1, h2]

/-- **The commutator with a derivation**: either the collapse takes in a differentiated entry or
its image is differentiated. -/
theorem derivation_collapseField_of_even {s : ℤ} (L : GradedMap W W s)
    {τ : List W.Point → List (R × List W.Point)} {f : List W.Point → R}
    (hτ : IsEvenKernel τ f) (l : List W.Point) :
    derivation L (collapseField τ f) l + splitSum (fun S T => listKernelValue (τ S)
        (singleValue fun y => ((L.apply y).map fun z => f (z :: T)).sum)) l =
      collapseField τ (derivation L f) l +
        splitSum (fun S T =>
          derivation L (fun S' => listKernelValue (τ S') fun m => f (m ++ T)) S) l := by
  rw [collapseField, derivation_splitSum, collapseField, ← splitSum_add, ← splitSum_add]
  refine splitSum_congr fun S T _ => ?_
  rw [derivation_listKernelValue, ← listKernelValue_const_mul, add_assoc, ← listKernelValue_add,
    add_comm]
  refine congrArg (· + _) (listKernelValue_congr fun c hc => ?_)
  obtain ⟨hlen, hdeg⟩ := hτ S c hc
  rcases c with ⟨a, _ | ⟨y, _ | ⟨y', m⟩⟩⟩
  · rcases hdeg with hd | hd
    · simp only [GradedSpace.listDegree, List.map_nil, List.sum_nil] at hd
      simp [GradedSpace.listDegree, ← hd, koszulSign, singleValue]
    · have h0 : f = (0 : R) • f := funext fun k => by simpa using hd [] k
      simp only [List.nil_append, singleValue]
      rw [h0, derivation_smul]
      simp
  · simp only [List.singleton_append, derivation_cons, singleValue]
    rcases hdeg with hd | hd
    · simp only [GradedSpace.listDegree, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero] at hd ⊢
      rw [hd, add_comm]
      rfl
    · have h0 : insertion y f = (0 : R) • insertion y f :=
        funext fun k => by simpa [insertion] using hd [] k
      have hz : derivation L (insertion y f) = 0 := by rw [h0, derivation_smul]; simp
      show _ * derivation L (insertion y f) T + _ = _
      simp [hz]
  · simp at hlen

/-- **Two entries that an even field does not see pass it.** -/
theorem collapseField_cons_cons_of_even [Algebra ℝ R]
    {τ : List W.Point → List (R × List W.Point)} {f : List W.Point → R}
    (hf : f ∈ formalFunctionals W R) (hτ : IsEvenKernel τ f) {a b : W.Point}
    (ha : ∀ S, τ (a :: S) = []) (hb : ∀ S, τ (b :: S) = []) (l : List W.Point) :
    collapseField τ f (a :: b :: l) = collapseField τ (fun k => f (a :: b :: k)) l := by
  simp only [collapseField, splitSum_cons, ha, hb, listDegree_cons]
  simp only [listKernelValue_nil, mul_zero, ← splitSum_add, zero_add]
  refine splitSum_congr fun S T _ => ?_
  simp only [← listKernelValue_const_mul]
  refine listKernelValue_congr fun c hc => ?_
  obtain ⟨hlen, hdeg⟩ := hτ S c hc
  have h1 : f (c.2 ++ ([a] ++ b :: T)) =
      koszulSign R (W.listDegree c.2) (W.degree a.1) * f ([a] ++ (c.2 ++ b :: T)) := by
    simpa [GradedSpace.listDegree] using apply_append_comm hf hlen (m' := [a]) le_rfl [] (b :: T)
  have h2 : f ([a] ++ (c.2 ++ ([b] ++ T))) =
      koszulSign R (W.listDegree c.2) (W.degree b.1) * f ([a] ++ ([b] ++ (c.2 ++ T))) := by
    simpa [GradedSpace.listDegree] using apply_append_comm hf hlen (m' := [b]) le_rfl [a] T
  simp only [List.singleton_append] at h1 h2
  rw [h1, h2]
  rcases hdeg with hd | hd
  · rw [hd, koszulSign_comm (W.listDegree S) (W.degree b.1),
      koszulSign_comm (W.listDegree S) (W.degree a.1)]
    linear_combination (f (a :: b :: (c.2 ++ T))) *
      koszulSign_mul_self (R := R) (W.degree a.1) (W.listDegree S) +
      (koszulSign R (W.degree a.1) (W.listDegree S) ^ 2 * f (a :: b :: (c.2 ++ T))) *
      koszulSign_mul_self (R := R) (W.degree b.1) (W.listDegree S)
  · have h0 : f (a :: b :: (c.2 ++ T)) = 0 := by simpa using hd [a, b] T
    simp [h0]

end QuantisationTheory.BVBFV
