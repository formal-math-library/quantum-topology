/-
The product of the signs against two outward fields is the same in all closings.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ParityNatural
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.RaisedField

/-!
# The product of two signs does not see the closing

Two outward fields which are the field along the ends from one height on differ in a compact part
of the manifold, and this part lies in every closing in the same way.  So when parities obey
excision, the product of the signs of a closing against the two fields is the same for all
closings.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Closing.fieldSign_mul_fieldSign_eq`: **the product of
  two signs is independent of the closing**.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

variable {E : TorusManifold}

namespace Closing

variable (κ : E.Closing)

/-- A point of the manifold lies in a solid torus at some distance from the core exactly when it
lies in the end at the corresponding height. -/
theorem incl_mem_image_tube_iff (i : Fin E.numEnds) (P : ℝ → Prop) (y : E.carrier) :
    κ.incl y ∈ κ.tubes.tube i '' {q | P ‖q.2‖} ↔
      y ∈ E.torusEnd i '' {p | P (Real.exp (-p.2))} := by
  constructor
  · rintro ⟨q, hq, hy⟩
    have h0 : q.2 ≠ 0 := fun h0 => (κ.range_incl.le ⟨y, rfl⟩)
      (hy ▸ (κ.tubes.tube_mem_coreSet_iff i q).2 h0)
    obtain ⟨⟨b, t⟩, rfl⟩ := range_coreCoordinates.ge h0
    obtain ⟨a, rfl⟩ : ∃ a, κ.coord i a = b := (κ.coord i).surjective b
    refine ⟨(a, t), ?_, κ.isOpenEmbedding_incl.injective ((κ.incl_torusEnd i (a, t)).trans hy)⟩
    rwa [mem_ofPred_eq, norm_snd_coreCoordinates] at hq
  · rintro ⟨⟨a, t⟩, hp, rfl⟩
    refine ⟨coreCoordinates (κ.coord i a, t), ?_, (κ.incl_torusEnd i (a, t)).symm⟩
    rwa [mem_ofPred_eq, norm_snd_coreCoordinates]

/-- The field of a closing at a point depends on the outward field at that point, and on its
height. -/
theorem capField_congr {Q Q' : E.OutwardField} (hb : Q.bound = Q'.bound) {x : κ.space.carrier}
    (h : ∀ y, κ.incl y = x → Q.toFun y = Q'.toFun y) : κ.capField Q x = κ.capField Q' x := by
  have hsum : (capBump Q : ℂ → ℝ) = capBump Q' := by simp only [capBump, hb]
  rw [capField, capField, hsum]
  congr 1
  by_cases hx : x ∈ range κ.incl
  · obtain ⟨y, rfl⟩ := hx
    rw [pushFieldZero_apply κ.isOpenEmbedding_incl.injective,
      pushFieldZero_apply κ.isOpenEmbedding_incl.injective, h y rfl]
  · rw [pushFieldZero_of_notMem_range _ hx, pushFieldZero_of_notMem_range _ hx]

variable (hexc : ∀ {Y Y' : TorusManifold}, Y.numEnds = 0 → Y'.numEnds = 0 →
  ∀ (G : Y.carrier → Y'.carrier) (U K : Set Y.carrier), IsOpen U → InjOn G U →
  (∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x) →
  (∀ x ∈ U, Y.orientation.PreservesAt Y'.orientation G x) → IsCompact K → K ⊆ U →
  ∀ (X₁ X₂ : Y.Field) (X₁' X₂' : Y'.Field),
  (∀ X ∈ [X₁, X₂], ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier)) ∧ ∀ x, X x ≠ 0) →
  (∀ X ∈ [X₁', X₂'], ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y'.carrier)) ∧ ∀ x, X x ≠ 0) →
  (∀ x ∉ K, X₁ x = X₂ x) → (∀ y ∉ G '' K, X₁' y = X₂' y) →
  (∀ x ∈ U, mfderiv (𝓡 3) (𝓡 3) G x (X₁ x) = X₁' (G x) ∧
    mfderiv (𝓡 3) (𝓡 3) G x (X₂ x) = X₂' (G x)) →
  Y.closedParity X₁ * Y.closedParity X₂ = Y'.closedParity X₁' * Y'.closedParity X₂')
include hexc

/-- The parities of the fields of two closings multiply alike when the outward fields have one
height. -/
private theorem closedParity_mul_eq (κ' : E.Closing) {Q₁ Q₂ : E.OutwardField}
    (hb : Q₁.bound = Q₂.bound) :
    κ.space.closedParity (κ.capField Q₁) * κ.space.closedParity (κ.capField Q₂) =
      κ'.space.closedParity (κ'.capField Q₁) * κ'.space.closedParity (κ'.capField Q₂) := by
  rcases isEmpty_or_nonempty E.carrier with hE | ⟨⟨e₀⟩⟩
  · have h : ∀ κ'' : E.Closing, κ''.capField Q₁ = κ''.capField Q₂ := fun κ'' =>
      funext fun x => κ''.capField_congr hb fun y => isEmptyElim y
    rw [h κ, h κ', Int.units_mul_self, Int.units_mul_self]
  let G : κ.space.carrier → κ'.space.carrier := extend κ.incl κ'.incl fun _ => κ'.incl e₀
  have hinj := κ.isOpenEmbedding_incl.injective
  have hG : ∀ y, G (κ.incl y) = κ'.incl y := fun y => hinj.extend_apply _ _ y
  have hG' : G ∘ κ.incl = κ'.incl := funext hG
  set r := Real.exp (-Q₁.bound) with hr
  have hrpos : 0 < r := Real.exp_pos _
  let C : Set κ.space.carrier := ⋃ i, κ.tubes.tube i '' {q | ‖q.2‖ ≤ r / 2}
  let O : Set κ.space.carrier := ⋃ i, κ.tubes.tube i '' {q | ‖q.2‖ < 3 / 4 * r}
  have hC : IsClosed C := isClosed_iUnion_of_finite fun i => by
    have h : {q : Circle × ℂ | ‖q.2‖ ≤ r / 2} = univ ×ˢ Metric.closedBall 0 (r / 2) := by
      ext q
      simp
    rw [h]
    exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      (κ.tubes.tube i).continuous).isClosed
  have hO : IsOpen O := isOpen_iUnion fun i => (κ.tubes.isOpenEmbedding_tube i).isOpenMap _
    (isOpen_lt continuous_snd.norm continuous_const)
  have hCO : C ⊆ O := iUnion_mono fun i => image_mono fun q (hq : ‖q.2‖ ≤ r / 2) =>
    lt_of_le_of_lt hq (by linarith)
  have hrange : ∀ x ∉ C, ∃ y, κ.incl y = x := fun x hx => by
    refine κ.range_incl.ge fun hc => hx ?_
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hc
    refine mem_iUnion.2 ⟨i, q, ?_, rfl⟩
    rw [mem_ofPred_eq, show q.2 = 0 from hq, norm_zero]
    positivity
  have hfar : ∀ y, κ.incl y ∉ C → ∀ κ'' : E.Closing, ∀ i q,
      κ''.tubes.tube i q = κ''.incl y → r / 2 ≤ ‖q.2‖ := fun y hy κ'' i q hq =>
    le_of_not_ge fun hle => hy (mem_iUnion.2 ⟨i, (κ.incl_mem_image_tube_iff i (· ≤ r / 2) y).2
      ((κ''.incl_mem_image_tube_iff i (· ≤ r / 2) y).1 ⟨q, hle, hq⟩)⟩)
  have hagree : ∀ y, κ.incl y ∈ O → Q₁.toFun y = Q₂.toFun y := fun y hy => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    obtain ⟨p, hp, rfl⟩ := (κ.incl_mem_image_tube_iff i (· < 3 / 4 * r) y).1 hi
    have hp' : Q₁.bound ≤ p.2 := by
      have : Real.exp (-p.2) < r := lt_trans hp (by linarith)
      rw [hr, Real.exp_lt_exp] at this
      linarith
    rw [Q₁.apply_torusEnd i p hp', Q₂.apply_torusEnd i p (hb ▸ hp')]
  have : CompactSpace κ.space.carrier := κ.space.compactSpace_of_numEnds_eq_zero κ.numEnds_eq
  have hderiv : ∀ Q : E.OutwardField, Q.bound = Q₁.bound → ∀ x ∈ Cᶜ,
      mfderiv (𝓡 3) (𝓡 3) G x (κ.capField Q x) = κ'.capField Q (G x) := fun Q hQ x hx => by
    obtain ⟨y, rfl⟩ := hrange x hx
    have hrad : (capBump Q).rOut = r / 2 := by rw [hr, ← hQ]; rfl
    rw [κ.capField_incl Q fun i q hq => hrad.le.trans (hfar y hx κ i q hq)]
    have h1 : κ'.capField Q (κ'.incl y) = mfderiv (𝓡 3) (𝓡 3) κ'.incl y (Q.toFun y) :=
      κ'.capField_incl Q fun i q hq => hrad.le.trans (hfar y hx κ' i q hq)
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3) G (κ.incl y) :=
      (isLocalDiffeomorphAt_of_comp_right (κ.isLocalDiffeomorph_incl y)
        (hG'.symm ▸ κ'.isLocalDiffeomorph_incl y)).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp y hd ((κ.isLocalDiffeomorph_incl y).mdifferentiableAt (by simp))
    rw [hG'] at h2
    have key : ∀ z, z = κ'.incl y → (κ'.capField Q z : EuclideanSpace ℝ (Fin 3)) =
        κ'.capField Q (κ'.incl y) := by rintro z rfl; rfl
    exact ((DFunLike.congr_fun h2 (Q.toFun y)).symm.trans h1.symm).trans (key _ (hG y)).symm
  refine hexc κ.numEnds_eq κ'.numEnds_eq G Cᶜ Oᶜ hC.isOpen_compl ?_ ?_ ?_
    hO.isClosed_compl.isCompact (compl_subset_compl.2 hCO) _ _ _ _ ?_ ?_ ?_ ?_
    fun x hx => ⟨hderiv Q₁ rfl x hx, hderiv Q₂ hb.symm x hx⟩
  · intro x hx z hz h
    obtain ⟨y, rfl⟩ := hrange x hx
    obtain ⟨w, rfl⟩ := hrange z hz
    rw [hG, hG] at h
    rw [κ'.isOpenEmbedding_incl.injective h]
  · intro x hx
    obtain ⟨y, rfl⟩ := hrange x hx
    exact isLocalDiffeomorphAt_of_comp_right (κ.isLocalDiffeomorph_incl y)
      (hG'.symm ▸ κ'.isLocalDiffeomorph_incl y)
  · intro x hx
    obtain ⟨y, rfl⟩ := hrange x hx
    exact Orientation.PreservesAt.of_comp_right (κ.preserves_incl y)
      (hG'.symm ▸ κ'.preserves_incl y)
      ((isLocalDiffeomorphAt_of_comp_right (κ.isLocalDiffeomorph_incl y)
        (hG'.symm ▸ κ'.isLocalDiffeomorph_incl y)).mdifferentiableAt (by simp))
      ((κ.isLocalDiffeomorph_incl y).mdifferentiableAt (by simp))
  · intro X hX
    rcases List.mem_pair.1 hX with rfl | rfl <;>
      exact ⟨κ.contMDiff_capField _, κ.capField_ne_zero _⟩
  · intro X hX
    rcases List.mem_pair.1 hX with rfl | rfl <;>
      exact ⟨κ'.contMDiff_capField _, κ'.capField_ne_zero _⟩
  · exact fun x hx => κ.capField_congr hb fun y hy => hagree y (hy ▸ not_not.1 hx)
  · exact fun z hz => κ'.capField_congr hb fun y hy =>
      hagree y (not_not.1 fun h => hz ⟨κ.incl y, h, (hG y).trans hy⟩)

/-- **The product of the signs against two fields does not depend on the closing.** -/
theorem fieldSign_mul_fieldSign_eq (κ' : E.Closing) (Q₁ Q₂ : E.OutwardField) :
    κ.fieldSign Q₁ * κ.fieldSign Q₂ = κ'.fieldSign Q₁ * κ'.fieldSign Q₂ := by
  have hseg {Y : TorusManifold} (X X' : Y.Field) := closedParity_eq_of_segment (Y := Y) X X'
  rw [← κ.fieldSign_raise Q₁ hseg _ (le_max_left _ Q₂.bound),
    ← κ.fieldSign_raise Q₂ hseg _ (le_max_right Q₁.bound _),
    ← κ'.fieldSign_raise Q₁ hseg _ (le_max_left _ Q₂.bound),
    ← κ'.fieldSign_raise Q₂ hseg _ (le_max_right Q₁.bound _)]
  simp only [fieldSign, mul_mul_mul_comm, Int.units_mul_self, one_mul]
  exact closedParity_mul_eq κ hexc κ' rfl

end Closing

end SeibergWitten.TorsionSide.TorusManifold

end
