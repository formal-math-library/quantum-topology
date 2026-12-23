import Canon.Other.Proofs.FiniteType.HomologySphere.Filtration
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Isotopy
import Canon.Other.Proofs.Lemmas.Braid.Word.NatGenerator
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.LinkingClass
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationUnique
import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Classes of homology spheres presented by closed braids

A braid with one framing number at each position presents the homology sphere obtained by surgery
on its closure, the component through a position framed by the number there. The class depends on
the braid and the numbers alone, and extends linearly to the group algebra of the braids.

## Main definitions

* `Canon.BraidGroup.IsClosureClass`: the braid and the numbers present the class.
* `Canon.BraidGroup.classMap`: the linear extension, zero on the braids that present no class.
* `Canon.BraidGroup.insertionBrackets`: the images of the products with `d` factors
  "conjugate of the Borromean braid minus one".

## Main results

* `Canon.BraidGroup.IsClosureClass.unique`: there is at most one class.
* `Canon.BraidGroup.isClosureClass_conj`, `Canon.BraidGroup.isClosureClass_stabilization`: the
  Markov moves keep it.
-/

noncomputable section

open scoped Manifold ContDiff commutatorElement

namespace Canon.BraidGroup

variable {n : ℕ} {β : BraidGroup n} {φ : Fin n → ℤ} {c c' : HomologySphereClass}

/-- Surgery on a closure of the braid, with framing number `φ p` on the component through the
position `p`, gives a homology sphere of the class `c`. -/
def IsClosureClass (β : BraidGroup n) (φ : Fin n → ℤ) (c : HomologySphereClass) : Prop :=
  ∃ (L : Link) (ν : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
    (hν : ∀ i, IsFraming (L.curve i) (ν i))
    (v : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
    (hv : ∀ i, IsFraming (L.curve i) (v i))
    (f : Fin n → Fin L.numComponents) (M : OrientedHomologySphere),
    β.IsLabelledClosure ⟨L, ν, hν⟩ f ∧
      (∀ p, SpatialFramedLink.framingNumber ⟨L, v, hv⟩ (f p) = φ p) ∧
      SpatialFramedLink.IsSurgeryPresentation ⟨L, v, hv⟩ M.orientation ∧ M.toClass = c

open Classical in
/-- The class presented by the braid with the numbers, as a basis element; zero if there is
none. -/
def closureClass (β : BraidGroup n) (φ : Fin n → ℤ) : HomologySphereClass →₀ ℚ :=
  if h : ∃ c, IsClosureClass β φ c then Finsupp.single h.choose 1 else 0

/-- The linear extension of `β ↦ closureClass β φ` to the group algebra. -/
def classMap (n : ℕ) (φ : Fin n → ℤ) :
    MonoidAlgebra ℚ (BraidGroup n) →ₗ[ℚ] HomologySphereClass →₀ ℚ :=
  Finsupp.linearCombination ℚ (fun β => closureClass β φ) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- A braid and numbers present at most one class. -/
theorem IsClosureClass.unique (h : IsClosureClass β φ c) (h' : IsClosureClass β φ c') :
    c = c' := by
  obtain ⟨L, ν, hν, v, hv, f, M, hc, hφ, hM, rfl⟩ := h
  obtain ⟨L', ν', hν', v', hv', f', M', hc', hφ', hM', rfl⟩ := h'
  obtain ⟨e, ψ, k, hk, he⟩ := hc.isIsotopicMatching hc'
  refine Quot.sound (hM.areOrientedHomeomorphic_of_isIsotopicUnoriented hM'
    (SpatialFramedLink.IsIsotopic.isIsotopicUnoriented ⟨e,
      SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := ⟨L, v, hv⟩) (G := ⟨L', v', hv'⟩)
        e ψ k hk fun i => ?_⟩))
  obtain ⟨p, rfl⟩ := hc.surjective i
  rw [he p, hφ', hφ]

theorem IsClosureClass.closureClass_eq (h : IsClosureClass β φ c) :
    closureClass β φ = Finsupp.single c 1 := by
  rw [closureClass, dif_pos ⟨c, h⟩, Exists.choose_spec (⟨c, h⟩ : ∃ c, _) |>.unique h]

theorem closureClass_of_not (h : ¬∃ c, IsClosureClass β φ c) : closureClass β φ = 0 :=
  dif_neg h

theorem closureClass_congr {m : ℕ} {β' : BraidGroup m} {φ' : Fin m → ℤ}
    (h : ∀ c, IsClosureClass β φ c ↔ IsClosureClass β' φ' c) :
    closureClass β φ = closureClass β' φ' := by
  by_cases hc : ∃ c, IsClosureClass β φ c
  · obtain ⟨c, hc⟩ := hc
    rw [hc.closureClass_eq, ((h c).1 hc).closureClass_eq]
  · rw [closureClass_of_not hc, closureClass_of_not fun ⟨c, hc'⟩ => hc ⟨c, (h c).2 hc'⟩]

/-- The framing numbers of a class are constant on the components. -/
theorem IsClosureClass.apply_toPerm (h : IsClosureClass β φ c) (p : Fin n) :
    φ (toPerm β p) = φ p := by
  obtain ⟨L, ν, hν, v, hv, f, M, hc, hφ, -, -⟩ := h
  rw [← hφ, ← hφ, (hc.apply_eq_iff _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left]

/-- Any word of the braid carries a presentation of the class on its closed link. -/
theorem IsClosureClass.exists_closedLink (h : IsClosureClass β φ c) {v : BraidWord n}
    (hv : ofWord v = β) :
    ∃ (w : Fin v.closedLink.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hw : ∀ i, IsFraming (v.closedLink.curve i) (w i)) (M : OrientedHomologySphere),
      (∀ p, SpatialFramedLink.framingNumber ⟨v.closedLink, w, hw⟩ (v.componentAt p) = φ p) ∧
        SpatialFramedLink.IsSurgeryPresentation ⟨v.closedLink, w, hw⟩ M.orientation ∧
        M.toClass = c := by
  obtain ⟨L, ν, hν, u, hu, f, M, hc, hφ, hM, hMc⟩ := h
  obtain ⟨e, ψ, k, hk, he⟩ := hc.isIsotopicMatching_closedLink hv
  obtain ⟨w, hw, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply v.closedLink fun j =>
    SpatialFramedLink.framingNumber ⟨L, u, hu⟩ (e.symm j)
  have hiso : SpatialFramedLink.IsIsotopic ⟨L, u, hu⟩ ⟨v.closedLink, w, hw⟩ :=
    ⟨e, SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := ⟨L, u, hu⟩)
      (G := ⟨v.closedLink, w, hw⟩) e ψ k hk fun i => (hn _).trans (by rw [e.symm_apply_apply])⟩
  refine ⟨w, hw, M, fun p => ?_, hM.of_isIsotopicUnoriented hiso.symm.isIsotopicUnoriented, hMc⟩
  rw [hn, ← he p, e.symm_apply_apply, hφ]

/-- An isotopy of closed links that matches the positions along `r` carries the class. -/
theorem IsClosureClass.of_isIsotopicMatching {m : ℕ} {v : BraidWord n} {w : BraidWord m}
    (h : IsClosureClass (ofWord v) φ c) {r : Fin m → Fin n}
    (hm : v.closedLink.IsIsotopicMatching w.closedLink (v.componentAt ∘ r) w.componentAt) :
    IsClosureClass (ofWord w) (φ ∘ r) c := by
  obtain ⟨u, hu, M, hφ, hM, hMc⟩ := h.exists_closedLink rfl
  obtain ⟨e, ψ, k, hk, he⟩ := hm
  obtain ⟨hg, hl⟩ := w.exists_isLabelledClosure_closedLink
  obtain ⟨u', hu', hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply w.closedLink fun j =>
    SpatialFramedLink.framingNumber ⟨v.closedLink, u, hu⟩ (e.symm j)
  have hiso : SpatialFramedLink.IsIsotopic ⟨v.closedLink, u, hu⟩ ⟨w.closedLink, u', hu'⟩ :=
    ⟨e, SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := ⟨v.closedLink, u, hu⟩)
      (G := ⟨w.closedLink, u', hu'⟩) e ψ k hk
      fun i => (hn _).trans (by rw [e.symm_apply_apply])⟩
  refine ⟨w.closedLink, _, _, u', hu', w.componentAt, M, hl, fun q => ?_,
    hM.of_isIsotopicUnoriented hiso.symm.isIsotopicUnoriented, hMc⟩
  rw [hn, ← he q, e.symm_apply_apply]
  exact hφ (r q)

private theorem IsClosureClass.conj (h : IsClosureClass β φ c) (g : BraidGroup n) :
    IsClosureClass (g⁻¹ * β * g) (φ ∘ toPerm g) c := by
  obtain ⟨v, rfl⟩ := ofWord_surjective β
  obtain ⟨w, hw⟩ := ofWord_surjective (g⁻¹ * ofWord v * g)
  rw [← hw]
  exact h.of_isIsotopicMatching (BraidWord.isIsotopicMatching_closedLink_conj g hw)

/-- Conjugate braids present one class, the numbers following the strands. -/
theorem isClosureClass_conj (g : BraidGroup n) :
    IsClosureClass (g⁻¹ * β * g) (φ ∘ toPerm g) c ↔ IsClosureClass β φ c := by
  refine ⟨fun h => ?_, fun h => h.conj g⟩
  have h' := h.conj g⁻¹
  rwa [map_inv, Function.comp_assoc, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one,
    Function.comp_id, show g⁻¹⁻¹ * (g⁻¹ * β * g) * g⁻¹ = β by group] at h'

theorem closureClass_conj (β g : BraidGroup n) (φ : Fin n → ℤ) :
    closureClass (g⁻¹ * β * g) (φ ∘ toPerm g) = closureClass β φ :=
  closureClass_congr fun _ => isClosureClass_conj g

/-- Stabilised braids present one class, the new strand framed as the last one. -/
theorem isClosureClass_stabilization {β : BraidGroup (n + 1)} {φ : Fin (n + 1) → ℤ} (o : Bool) :
    IsClosureClass (stabilization n.succ_pos β o) (Fin.snoc φ (φ (Fin.last n))) c ↔
      IsClosureClass β φ c := by
  obtain ⟨v, rfl⟩ := ofWord_surjective β
  obtain ⟨w, hw⟩ := ofWord_surjective (stabilization n.succ_pos (ofWord v) o)
  have hm := BraidWord.isIsotopicMatching_closedLink_stabilization v n.succ_pos o w hw
  rw [← hw]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.of_isIsotopicMatching hm
    rwa [show (Fin.snoc φ (φ (Fin.last n)) : Fin (n + 2) → ℤ) ∘ Fin.castSucc = φ from
      Fin.snoc_comp_castSucc] at this
  · convert h.of_isIsotopicMatching (r := Fin.lastCases (Fin.last n) id) ?_ using 1
    · funext q
      induction q using Fin.lastCases <;> simp
    · obtain ⟨e, ψ, k, hk, he⟩ := hm.symm
      refine ⟨e, ψ, k, hk, fun q => ?_⟩
      induction q using Fin.lastCases with
      | cast p => simpa using he p
      | last =>
        rw [Function.comp_apply, Fin.lastCases_last, he, Function.comp_apply,
          ← w.componentAt_toPerm (Fin.last n).castSucc, hw,
          (toPerm_stabilization_apply (ofWord v) o).1]

theorem closureClass_stabilization (β : BraidGroup (n + 1)) (φ : Fin (n + 1) → ℤ) (o : Bool) :
    closureClass (stabilization n.succ_pos β o) (Fin.snoc φ (φ (Fin.last n))) =
      closureClass β φ :=
  closureClass_congr fun _ => isClosureClass_stabilization o

theorem classMap_single (φ : Fin n → ℤ) (β : BraidGroup n) (r : ℚ) :
    classMap n φ (MonoidAlgebra.single β r) = r • closureClass β φ := by
  simp [classMap]

@[simp]
theorem classMap_of (φ : Fin n → ℤ) (β : BraidGroup n) :
    classMap n φ (MonoidAlgebra.of ℚ _ β) = closureClass β φ := by
  simp [classMap_single]

/-- The commutator of two full twists that share a strand, which closes to the Borromean
rings. -/
def borromeanBraid (n : ℕ) : BraidGroup n :=
  ⁅natGen n 0 ^ 2, natGen n 1 ^ 2⁆

/-- A braid times `d` factors "conjugate of the Borromean braid minus one". -/
def insertionProduct {d : ℕ} (β : BraidGroup n) (g : Fin d → BraidGroup n) :
    MonoidAlgebra ℚ (BraidGroup n) :=
  MonoidAlgebra.of ℚ _ β * (List.ofFn fun i =>
    MonoidAlgebra.of ℚ _ (g i * borromeanBraid n * (g i)⁻¹) - 1).prod

/-- The alternating sums of the classes of a braid with Borromean braids inserted at `d` of its
places. -/
def insertionBrackets (d : ℕ) : Set (HomologySphereClass →₀ ℚ) :=
  {x | ∃ (n : ℕ) (φ : Fin n → ℤ) (β : BraidGroup n) (g : Fin d → BraidGroup n),
    classMap n φ (insertionProduct β g) = x}

end Canon.BraidGroup

end
