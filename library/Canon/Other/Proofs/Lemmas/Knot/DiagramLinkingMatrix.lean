import Canon.Other.Proofs.Knot.LinkingNumber.DiagramMatrix
import Canon.Other.Proofs.Lemmas.Knot.BlackboardWrithe
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ComponentVisits
import Mathlib.Analysis.Real.Sqrt

/-!
# The linking matrix of a diagram of a framed link

The components of a diagram of a link correspond to those of the link. With its blackboard
framing the doubled linking matrix of the diagram is then twice the linking matrix of the framed
link that it represents, so the self-writhes are the framing numbers and the inertia indices are
those of the framed link, whichever directions the components are given.
-/

noncomputable section

open Matrix

namespace Canon

namespace IntegralForm

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

lemma realForm_apply (A : Matrix n n ℤ) (x : n → ℝ) :
    realForm A x = ∑ i, ∑ j, x i * ((A i j : ℝ) * x j) := by
  simp [realForm, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- Renumbering, positive multiples and changes of sign of basis vectors keep the indices of
inertia. -/
lemma indices_eq_of_apply_eq {A : Matrix n n ℤ} {B : Matrix m m ℤ} {d : ℤ} (hd : 0 < d)
    (κ : n ≃ m) (s : m → ℤˣ) (h : ∀ x y, A x y = d * ((s (κ x) * s (κ y) : ℤˣ) : ℤ) * B (κ x) (κ y)) :
    sigPos (realForm A) = sigPos (realForm B) ∧ sigNeg (realForm A) = sigNeg (realForm B) := by
  let c : m → ℝ := fun i => Real.sqrt d * ((s i : ℤ) : ℝ)
  have hs : ∀ i, ((s i : ℤ) : ℝ) * ((s i : ℤ) : ℝ) = 1 := fun i => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (by exact_mod_cast hd.le)
  have hc : ∀ i, c i ≠ 0 := fun i => mul_ne_zero
    (Real.sqrt_ne_zero'.2 (by exact_mod_cast hd)) (left_ne_zero_of_mul (hs i ▸ one_ne_zero))
  let f : (n → ℝ) ≃ₗ[ℝ] (m → ℝ) :=
    { toFun := fun x i => c i * x (κ.symm i)
      invFun := fun z a => (c (κ a))⁻¹ * z (κ a)
      left_inv := fun x => funext fun a => by simp [hc]
      right_inv := fun z => funext fun i => by simp [hc]
      map_add' := fun x y => funext fun i => by simp [mul_add]
      map_smul' := fun t x => funext fun i => by simp [mul_left_comm] }
  have e : QuadraticMap.Equivalent (realForm A) (realForm B) := by
    refine ⟨⟨f, fun x => ?_⟩⟩
    simp only [realForm_apply]
    rw [← κ.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← κ.sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [f, Equiv.symm_apply_apply, c, h]
    push_cast
    linear_combination ((s (κ a) : ℤ) : ℝ) * ((s (κ b) : ℤ) : ℝ) * (B (κ a) (κ b) : ℝ) * x a *
      x b * hq
  exact ⟨e.sigPos_eq, e.sigNeg_eq⟩

end IntegralForm

namespace LinkDiagram

variable {D D' : LinkDiagram} {L : Link} {F G : SpatialFramedLink}

namespace Visits

/-- Two visits lie on one component of the diagram exactly when their strands lie on one
component of the link. -/
theorem componentAt_eq_iff (V : D.Visits L) {v w : Fin D.numCrossings × Bool} :
    D.componentAt v = D.componentAt w ↔ (V.strand v).1 = (V.strand w).1 := by
  rw [componentAt, componentAt, D.componentOf_eq_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [IsProjectionOf.component, isUpper_inSlot] using
      IsProjectionOf.component_eq_of_rel (strand := V.strand)
        (fun c b => let ⟨c', b', he, hc, _⟩ := V.next c b; ⟨c', b', he, hc⟩) h
  · exact .trans _ _ _ (.rel _ _ (Or.inr (opposite_inSlot v.1 v.2)))
      (.trans _ _ _ (IsProjectionOf.rel_of_component_eq V.injective V.mem_range V.next h)
        (.symm _ _ (.rel _ _ (Or.inr (opposite_inSlot w.1 w.2)))))

/-- The components of a diagram of a link are matched with those of the link so that each strand
lies on its own component. -/
theorem exists_componentEquiv (V : D.Visits L) :
    ∃ κ : D.Component ≃ Fin L.numComponents, ∀ v, κ (D.componentAt v) = (V.strand v).1 := by
  classical
  choose pick hpick using D.exists_componentAt_eq
  let f : {S // S ∈ Finset.univ.image D.componentSlots} →
      {i : Fin L.numComponents // ∃ x, (V.strand x).1 = i} := fun x => ⟨_, pick x, rfl⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => ?_, fun ⟨i, v, hv⟩ => ?_⟩
    · have h' := V.componentAt_eq_iff.2 (congrArg Subtype.val h)
      rw [hpick, hpick] at h'
      exact Sum.inl_injective h'
    · rcases hx : D.componentAt v with x | k
      · exact ⟨x, Subtype.ext ((V.componentAt_eq_iff.1 ((hpick x).trans hx.symm)).trans hv)⟩
      · cases hx
  obtain ⟨g⟩ : Nonempty (Fin D.numFreeCircles ≃ {i : Fin L.numComponents //
      ¬ ∃ x, (V.strand x).1 = i}) := ⟨Fintype.equivOfCardEq <| by
    rw [Fintype.card_fin, V.free, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun i => not_exists.symm)⟩
  refine ⟨((Equiv.ofBijective f hf).sumCongr g).trans (Equiv.sumCompl _), fun v => ?_⟩
  rcases hx : D.componentAt v with x | k
  · simpa [f] using V.componentAt_eq_iff.1 ((hpick x).trans hx.symm)
  · cases hx

/-- The doubled linking matrix of a diagram is twice the linking matrix of the link with its
blackboard framing. -/
theorem doubledLinkingMatrix_eq (V : D.Visits L) (κ : D.Component ≃ Fin L.numComponents)
    (hκ : ∀ v, κ (D.componentAt v) = (V.strand v).1) (x y : D.Component) :
    D.doubledLinkingMatrix x y =
      2 * (L.blackboard V.generic.immersed).linkingMatrix (κ x) (κ y) := by
  classical
  have hat : ∀ v z, D.componentAt v = z ↔ (V.strand v).1 = κ z := fun v z => by
    rw [← hκ, κ.apply_eq_iff_eq]
  simp only [doubledLinkingMatrix, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    hat]
  by_cases hxy : x = y
  · subst hxy
    have e : (L.blackboard V.generic.immersed).linkingMatrix (κ x) (κ x) =
        (L.blackboard V.generic.immersed).framingNumber (κ x) := dif_pos rfl
    rw [e, V.framingNumber_blackboard, two_mul]
  · have h := κ.injective.ne hxy
    have e : (L.blackboard V.generic.immersed).linkingMatrix (κ x) (κ y) = L.linkingNumber h :=
      dif_neg h
    rw [e, ← V.linkingNumber_eq_sum_sign h, ← V.linkingNumber_eq_sum_sign h.symm,
      Link.linkingNumber, Link.linkingNumber, linkingNumber_comm (L.areDisjointLoops h), two_mul]

end Visits

/-- The diagonal of the doubled linking matrix holds twice the self-writhes. -/
theorem doubledLinkingMatrix_self (D : LinkDiagram) (x : D.Component) :
    D.doubledLinkingMatrix x x = 2 * D.selfWrithe x := by
  classical
  rw [doubledLinkingMatrix, selfWrithe, Finset.sum_filter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp_all [mul_comm]

end LinkDiagram

namespace SpatialFramedLink

/-- An isotopy of framed links keeps the linking matrix. -/
theorem IsIsotopicVia.linkingMatrix_eq {F G : SpatialFramedLink}
    {e : Fin F.numComponents ≃ Fin G.numComponents} (h : F.IsIsotopicVia G e)
    (i k : Fin F.numComponents) : G.linkingMatrix (e i) (e k) = F.linkingMatrix i k := by
  obtain ⟨ψ, g, H, K⟩ := h
  by_cases hik : i = k
  · subst hik
    simp [linkingMatrix, framingNumber_eq_of_isotopy e ψ g H K i]
  · simp [linkingMatrix, hik, Link.linkingNumber_eq_of_isotopy e ψ g H hik]

/-- The sign of a component in a reversal. -/
def reversalSign {n : ℕ} (r : Fin n → Bool) (i : Fin n) : ℤˣ := if r i then -1 else 1

/-- Reversing components changes the linking matrix by a sign for each of them. -/
theorem linkingMatrix_reverseComponents (F : SpatialFramedLink)
    (r : Fin F.numComponents → Bool) (i k : Fin F.numComponents) :
    (F.reverseComponents r).linkingMatrix i k =
      ((reversalSign r i * reversalSign r k : ℤˣ) : ℤ) * F.linkingMatrix i k := by
  by_cases hik : i = k
  · subst hik
    rw [Int.units_mul_self, Units.val_one, one_mul]
    rw [show F.linkingMatrix i i = F.framingNumber i from dif_pos rfl]
    exact (dif_pos rfl).trans (F.framingNumber_reverseComponents r i)
  · rw [mul_comm (reversalSign r i), show F.linkingMatrix i k = F.toLink.linkingNumber hik from
      dif_neg hik]
    exact (dif_neg hik).trans (F.linkingNumber_reverseComponents r hik)

/-- Unoriented isotopy changes the linking matrix by signs of components only. -/
theorem IsIsotopicUnoriented.exists_linkingMatrix_eq {F G : SpatialFramedLink}
    (h : F.IsIsotopicUnoriented G) : ∃ (e : Fin F.numComponents ≃ Fin G.numComponents)
      (s : Fin F.numComponents → ℤˣ), ∀ i k,
        G.linkingMatrix (e i) (e k) = ((s i * s k : ℤˣ) : ℤ) * F.linkingMatrix i k := by
  obtain ⟨r, e, he⟩ := h
  exact ⟨e, reversalSign r, fun i k =>
    (he.linkingMatrix_eq i k).trans (F.linkingMatrix_reverseComponents r i k)⟩

/-- Unoriented isotopy keeps the indices of inertia of the linking matrix. -/
theorem IsIsotopicUnoriented.inertia_eq {F G : SpatialFramedLink}
    (h : F.IsIsotopicUnoriented G) :
    sigPos (IntegralForm.realForm G.linkingMatrix) =
        sigPos (IntegralForm.realForm F.linkingMatrix) ∧
      sigNeg (IntegralForm.realForm G.linkingMatrix) =
        sigNeg (IntegralForm.realForm F.linkingMatrix) := by
  obtain ⟨e, s, hs⟩ := h.exists_linkingMatrix_eq
  refine IntegralForm.indices_eq_of_apply_eq one_pos e.symm s fun a b => ?_
  have := hs (e.symm a) (e.symm b)
  rw [e.apply_symm_apply, e.apply_symm_apply] at this
  rw [this, one_mul]

end SpatialFramedLink

namespace LinkDiagram

variable {D D' : LinkDiagram} {F G : SpatialFramedLink}

/-- A diagram of a framed link has, up to numbering, twice its linking matrix. -/
theorem RepresentsFramed.exists_componentEquiv (h : D.RepresentsFramed F) :
    ∃ κ : D.Component ≃ Fin F.numComponents,
      ∀ x y, D.doubledLinkingMatrix x y = 2 * F.linkingMatrix (κ x) (κ y) := by
  obtain ⟨L, hL, e, he⟩ := h
  obtain ⟨V⟩ := hL.nonempty_visits
  obtain ⟨κ, hκ⟩ := V.exists_componentEquiv
  exact ⟨κ.trans e, fun x y => (V.doubledLinkingMatrix_eq κ hκ x y).trans
    (congrArg (2 * ·) (he.linkingMatrix_eq (κ x) (κ y)).symm)⟩

/-- The inertia indices of a diagram of a framed link are those of its linking matrix. -/
theorem RepresentsFramed.indices_eq_inertia (h : D.RepresentsFramed F) :
    D.positiveIndex = sigPos (IntegralForm.realForm F.linkingMatrix) ∧
      D.negativeIndex = sigNeg (IntegralForm.realForm F.linkingMatrix) := by
  obtain ⟨κ, hκ⟩ := h.exists_componentEquiv
  exact IntegralForm.indices_eq_of_apply_eq two_pos κ 1 fun x y => by simpa using hκ x y

/-- Diagrams of framed links that differ by an isotopy and reversals have the same inertia
indices. -/
theorem RepresentsFramed.indices_eq (h : D.RepresentsFramed F) (h' : D'.RepresentsFramed G)
    (hFG : F.IsIsotopicUnoriented G) :
    D.positiveIndex = D'.positiveIndex ∧ D.negativeIndex = D'.negativeIndex := by
  rw [h.indices_eq_inertia.1, h.indices_eq_inertia.2, h'.indices_eq_inertia.1,
    h'.indices_eq_inertia.2, hFG.inertia_eq.1, hFG.inertia_eq.2]
  exact ⟨rfl, rfl⟩

/-- The self-writhes of a diagram of a framed link are its framing numbers. -/
theorem RepresentsFramed.exists_selfWrithe_eq (h : D.RepresentsFramed F) :
    ∃ κ : D.Component ≃ Fin F.numComponents, ∀ x, D.selfWrithe x = F.framingNumber (κ x) := by
  obtain ⟨κ, hκ⟩ := h.exists_componentEquiv
  refine ⟨κ, fun x => mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_⟩
  rw [← doubledLinkingMatrix_self, hκ, SpatialFramedLink.linkingMatrix, dif_pos rfl]

end LinkDiagram

end Canon
