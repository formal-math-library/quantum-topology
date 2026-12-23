import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.SplitUnion.Links
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaUnion
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.OmegaUnique
import Canon.Other.Proofs.Lemmas.Knot.Framing.BlowUpHeights
import Canon.Other.Proofs.Lemmas.Knot.DiagramIndices
import Canon.Other.Proofs.Lemmas.LinearAlgebra.InertiaBlocks
import Canon.Other.Proofs.Lemmas.LinearAlgebra.GaussSum.Parity
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideCongruence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.LinkingParity

/-!
# `Ω_n` does not see blow-ups

A split unknot with framing `±1` multiplies `[ι_n Ž]` by the class of that unknot and adds one
to the number of eigenvalues of that sign.

## Main results

* `Canon.FiniteType.LMO.isOmega_iff_of_isUnitCircleAdded`
-/

noncomputable section

open Matrix

namespace Canon

namespace SpatialFramedLink

variable {A U : SpatialFramedLink}

/-- Adding a split circle framed `f` adds the signs of `f` to the numbers of signs. -/
theorem sigma_join_circle (hap : A.IsApart U) (hcirc : ∀ i t, ‖U.curve i t‖ = 1)
    (hout : ∀ k t, 2 < ‖A.curve k t‖) (hU : U.numComponents = 1) {f : ℤ}
    (hf : ∀ i, U.framingNumber i = f) :
    (A.join U hap).sigmaPos = A.sigmaPos + (if 0 < f then 1 else 0) ∧
      (A.join U hap).sigmaNeg = A.sigmaNeg + (if f < 0 then 1 else 0) := by
  have : Subsingleton (Fin U.numComponents) := by rw [hU]; infer_instance
  let g : Fin A.numComponents ⊕ Fin U.numComponents ≃ Fin (A.join U hap).numComponents :=
    finSumFinEquiv
  have hne : ∀ a u, g (.inl a) ≠ g (.inr u) := fun a u => g.injective.ne Sum.inl_ne_inr
  have hzero : ∀ a u, (A.join U hap).linkingMatrix (g (.inl a)) (g (.inr u)) = 0 := fun a u => by
    refine (dif_neg (hne a u)).trans (linkingNumber_eq_zero_of_ball _ (R := 2) ?_ fun t => ?_)
    · show ∀ t, 2 < ‖(A.join U hap).curve (Fin.castAdd _ a) t‖
      rw [join_curve_left]; exact hout a
    · show ‖(A.join U hap).curve (Fin.natAdd _ u) t‖ ≤ 2
      rw [join_curve_right, hcirc]; norm_num
  have hblocks : (A.join U hap).linkingMatrix.submatrix g g =
      fromBlocks A.linkingMatrix 0 0 (diagonal fun _ => f) := by
    ext (a | u) (a' | u')
    · exact linkingMatrix_eq_of_curves (by simp [g.injective.eq_iff]) (join_curve_left hap a)
        (join_curve_left hap a') (join_framing_left hap a)
    · exact hzero a u'
    · rw [submatrix_apply, (A.join U hap).isSymm_linkingMatrix.apply]
      exact hzero a' u
    · obtain rfl := Subsingleton.elim u u'
      rw [submatrix_apply, fromBlocks_apply₂₂, diagonal_apply_eq]
      exact (linkingMatrix_eq_of_curves (L := U) (L' := A.join U hap) (i := u) (k := u)
        (i' := g (.inr u)) (k' := g (.inr u)) (by simp) (join_curve_right hap u)
        (join_curve_right hap u) (join_framing_right hap u)).trans ((dif_pos rfl).trans (hf u))
  have h := (MatrixCongruent.of_equiv (A.join U hap).linkingMatrix g).equivalent_realForm
  rw [hblocks] at h
  obtain ⟨hp, hm⟩ := IntegralForm.sigPos_fromBlocks A.linkingMatrix
    (diagonal fun _ : Fin U.numComponents => f)
  rw [sigmaPos, sigmaNeg, sigmaPos, sigmaNeg, ← h.sigPos_eq, ← h.sigNeg_eq, hp, hm,
    LinkDiagram.realForm_diagonal, QuadraticForm.sigPos_weightedSumSquares,
    QuadraticForm.sigNeg_weightedSumSquares]
  refine ⟨?_, ?_⟩ <;> split_ifs with hs <;> simp [hs, hU]

end SpatialFramedLink

namespace FiniteType.LMO

open SpatialFramedLink Kontsevich

variable {n : ℕ} {A B : SpatialFramedLink} {w x : TruncatedTrivalentAlgebra ℂ n}

/-- A blow-up multiplies `[ι_n Ž]` by the class of an unknot framed `±1` and adds that sign. -/
theorem exists_isIotaValue_mul_of_isUnitCircleAdded (h : A.IsUnitCircleAdded B)
    (hw : IsIotaValue n A w) :
    ∃ (f : ℤ) (v : TruncatedTrivalentAlgebra ℂ n), (f = 1 ∨ f = -1) ∧ IsUnknotValue n f v ∧
      IsIotaValue n B (w * v) ∧ B.sigmaPos = A.sigmaPos + (if 0 < f then 1 else 0) ∧
      B.sigmaNeg = A.sigmaNeg + (if f < 0 then 1 else 0) := by
  obtain ⟨U, hap, hUL, hn, hout, hB⟩ := h.exists_join
  have hU : U.numComponents = 1 := congrArg (fun L : Link => L.numComponents) hUL
  have hknot : U.toLink.IsUnknot := by rw [hUL]; exact Link.isIsotopicUnoriented_refl _
  have hcirc : ∀ i t, ‖U.curve i t‖ = 1 := fun i t => by
    suffices key : ∀ M : Link, M = Link.unlink 1 → ∀ j s, ‖M.curve j s‖ = 1 from key _ hUL i t
    rintro M rfl j s
    rw [CircleFraming.curve_unlink_one, HopfPair.horizontalCircle, EuclideanSpace.norm_eq,
      Fin.sum_univ_three]
    simp [sq_abs]
  obtain ⟨f, hf, hfn⟩ : ∃ f : ℤ, (f = 1 ∨ f = -1) ∧ ∀ i, U.framingNumber i = f := by
    rcases hn with hn | hn
    exacts [⟨1, .inl rfl, hn⟩, ⟨-1, .inr rfl, hn⟩]
  obtain ⟨G₁, J₁, hG₁, hJ₁, rfl⟩ := hw
  obtain ⟨G₂, hG₂, hM₂⟩ := U.exists_isIsotopic_isMorse
  obtain ⟨c, hapG, hiso, hlow⟩ :=
    exists_isIsotopic_join_below hap hcirc hout hG₁.symm hG₂.symm
  obtain ⟨J₂, hJ₂⟩ := (G₂.moved one_ne_zero c).exists_isModifiedKontsevichIntegral
    (isMorse_moved hM₂ c)
  have hv : IsIotaValue n U (iotaSeries n J₂) :=
    ⟨_, J₂, (isIsotopic_moved G₂ c).symm.trans hG₂, hJ₂, rfl⟩
  let F := G₁.join (G₂.moved one_ne_zero c) hapG
  let e : Fin G₁.numComponents ⊕ Fin (G₂.moved one_ne_zero c).numComponents ≃
      Fin F.numComponents := finSumFinEquiv
  have hH : IsHeightUnion e G₁.curve (G₂.moved one_ne_zero c).curve F.curve :=
    ⟨join_curve_left hapG, join_curve_right hapG, fun p q => hlow p.1 q.1 p.2 q.2⟩
  have hF : IsIotaValue n (A.join U hap) (iotaSeries n J₁ * iotaSeries n J₂) :=
    ⟨F, _, hiso.symm, hJ₁.union hH (join_framing_left hapG) (join_framing_right hapG) hJ₂,
      iotaSeries_unionSeries e J₁ J₂⟩
  obtain ⟨hp, hm⟩ := hB.inertia_eq
  obtain ⟨hsp, hsm⟩ := sigma_join_circle hap hcirc hout hU hfn
  exact ⟨f, _, hf, ⟨U, hknot, hfn, hv⟩, hF.of_isIsotopicUnoriented hB.symm,
    hp.symm.trans hsp, hm.symm.trans hsm⟩

/-- A unit and its inverse cancel around two other factors. -/
private lemma inv_mul_mul_cancel {M : Type*} [CommMonoid M] (a c : Mˣ) (w : M) :
    ((a⁻¹ * c : Mˣ) : M) * (w * a) = c * w := by
  rw [Units.val_mul, mul_comm w, mul_mul_mul_comm, Units.inv_mul, one_mul]

/-- `Ω_n` is the same before and after a blow-up. -/
theorem isOmega_iff_of_isUnitCircleAdded (h : A.IsUnitCircleAdded B) :
    IsOmega n A x ↔ IsOmega n B x := by
  obtain ⟨w, hw⟩ := exists_isIotaValue n A
  obtain ⟨f, v, hf, hv, hB, hp, hm⟩ := exists_isIotaValue_mul_of_isUnitCircleAdded h hw
  suffices key : ∀ a b : (TruncatedTrivalentAlgebra ℂ n)ˣ, IsUnknotValue n 1 a →
      IsUnknotValue n (-1) b →
      ((a⁻¹ ^ B.sigmaPos * b⁻¹ ^ B.sigmaNeg : _ˣ) : TruncatedTrivalentAlgebra ℂ n) * (w * v) =
        ((a⁻¹ ^ A.sigmaPos * b⁻¹ ^ A.sigmaNeg : _ˣ) : TruncatedTrivalentAlgebra ℂ n) * w by
    constructor
    · rintro ⟨a, b, w', ha, hb, hw', rfl⟩
      obtain rfl := hw'.unique hw
      exact ⟨a, b, _, ha, hb, hB, (key a b ha hb).symm⟩
    · rintro ⟨a, b, w', ha, hb, hw', rfl⟩
      obtain rfl := hw'.unique hB
      exact ⟨a, b, w, ha, hb, hw, key a b ha hb⟩
  intro a b ha hb
  rcases hf with rfl | rfl
  · obtain rfl := hv.unique ha
    rw [hp, hm, if_pos one_pos, if_neg (by decide), add_zero, pow_succ', mul_assoc,
      inv_mul_mul_cancel]
  · obtain rfl := hv.unique hb
    rw [hp, hm, if_neg (by decide), if_pos (by decide), add_zero, pow_succ',
      mul_left_comm (a⁻¹ ^ A.sigmaPos), inv_mul_mul_cancel]

end FiniteType.LMO

end Canon
