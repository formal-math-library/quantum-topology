/-
The weight of chord diagrams on strands for an invariant family in the proofs comes from the
official weight system of a Lie algebra.
-/
import Canon.Lemmas.StrandChord.LieWeight.Basic
import Canon.Published3.StrandChord.LieWeight

/-!
# The weight of chord diagrams for an invariant family

The proofs take the state sums of chord diagrams for a family of elements of any algebra.  An
orthonormal basis of a Lie algebra with an invariant form and a representation of the Lie algebra by
elements of an algebra give such a family, and the weight is then the image of the official weight
in the tensor power of the enveloping algebra.

## Main results

* `Published3.Links.LieWeight.isInvariantFamily`: the families that come from a Lie algebra.
* `Published3.Links.LieWeight.lieWeight_eq`: the comparison of the weights.
-/

open StrandChord
open scoped TensorProduct

noncomputable section

namespace Published3.Links.LieWeight

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L] {n : ℕ}
  (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L) (b : Module.Basis (Fin n) K L)
  (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
  {A : Type*} [Ring A] [Algebra K A] (φ : UniversalEnvelopingAlgebra K L →ₐ[K] A)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The elements of an algebra that represent an orthonormal basis. -/
def family (k : Fin n) : A :=
  φ (UniversalEnvelopingAlgebra.ι K (b k))

include hb in
/-- The coordinates in an orthonormal basis are the products with its members. -/
theorem sum_smul_eq (z : L) : ∑ k, B z (b k) • b k = z := by
  have h : (∑ k, ((B.flip (b k)).smulRight (b k)) : L →ₗ[K] L) = LinearMap.id :=
    b.ext fun i => by simp [hb]
  simpa using LinearMap.congr_fun h z

include hB hb in
/-- The elements that represent an orthonormal basis for an invariant form are an invariant
family. -/
theorem isInvariantFamily : Raw.IsInvariantFamily K (family b φ) := by
  have hs : B.flip = B := b.ext fun i => b.ext fun j => by
    refine (LinearMap.flip_apply B _ _).trans ?_
    rw [hb, hb]
    exact if_congr eq_comm rfl rfl
  refine ⟨fun i j k => B ⁅b i, b j⁆ (b k), fun i j k => ?_, fun i j => ?_⟩
  · show B ⁅b k, b j⁆ (b i) = -B ⁅b i, b j⁆ (b k)
    rw [← lie_skew, map_neg, LinearMap.neg_apply, hB, neg_neg, ← lie_skew, map_neg]
    exact congrArg Neg.neg (LinearMap.congr_fun₂ hs _ _).symm
  · have h := congrArg (fun z => φ (UniversalEnvelopingAlgebra.ι K z))
      (sum_smul_eq B b hb ⁅b i, b j⁆)
    simp only [map_sum, map_smul, LieHom.map_lie, Ring.lie_def, map_sub, map_mul] at h
    exact h.symm

omit [Fintype ι] in
/-- The labels of a state in the proofs are the images of the official ones. -/
theorem stateLabel_eq {x : Fin n → A} {β : Fin n → UniversalEnvelopingAlgebra K L}
    (hx : ∀ k, x k = φ (β k)) (D : Diagram ι) (σ : D.chords → Fin n) (z : ι × ℕ) :
    Raw.stateLabel (Raw.setEnd D.chords) x σ z = φ (strandLieWeight.label β D.chords σ 1 z) := by
  by_cases hz : z ∈ Raw.points D.chords
  · obtain ⟨c, hc, hzc⟩ := Raw.mem_points.1 hz
    obtain ⟨ε, rfl⟩ : ∃ ε, Raw.setEnd D.chords (⟨c, hc⟩, ε) = z := by
      have h : z ∈ s(Raw.setEnd D.chords (⟨c, hc⟩, false),
          Raw.setEnd D.chords (⟨c, hc⟩, true)) := by
        rwa [Raw.mk_setEnd]
      exact (Sym2.mem_iff.1 h).elim (fun h => ⟨false, h.symm⟩) fun h => ⟨true, h.symm⟩
    rw [Raw.stateLabel_apply (Raw.setEnd_injective D.isValid_chords),
      strandLieWeight.label_eq D.isValid_chords hc hzc, hx]
  · rw [strandLieWeight.label_eq_of_notMem hz, Raw.stateLabel_of_notMem, Pi.one_apply, map_one]
    rintro ⟨p, rfl⟩
    exact hz (Raw.setEnd_mem_points _ p)

/-- The value of a diagram in the proofs is the image of the official weight of its class. -/
theorem lieValue_eq (D : Diagram ι) : D.lieValue K (family b φ) =
    PiTensorProduct.map (fun _ => φ.toLinearMap)
      (strandLieWeight B hB b hb ι (ChordAlgebra.of K ι D)) := by
  refine Eq.trans ?_ (congrArg _ ((ChordAlgebra.lift_of K _ _ D).trans
    (strandLieWeight.value_eq_stateSum b D))).symm
  unfold strandLieWeight.stateSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hm := stateLabel_eq φ (x := family b φ) (fun _ => rfl) D σ
  refine Eq.trans (congrArg (PiTensorProduct.tprod K) (funext fun i => ?_))
    (PiTensorProduct.map_tprod _ _).symm
  have hle : D.count i ≤ 2 * D.degree := by
    by_contra h
    exact absurd (D.snd_lt_two_mul_degree ((D.mem_points_iff i _).2 (not_le.1 h))) (lt_irrefl _)
  refine (Raw.strandProd_eq_of_le hle fun k hk => ?_).trans ?_
  · rw [hm, strandLieWeight.label_eq_of_notMem, Pi.one_apply, map_one]
    exact fun h => hk.not_gt ((D.mem_points_iff i k).1 h)
  · refine Eq.trans (congrArg List.prod ?_) (map_list_prod φ _).symm
    rw [List.map_map]
    exact List.map_congr_left fun h _ => hm (i, h)

/-- The multiplicative map of the proofs on diagrams comes from the official weight. -/
theorem lieValueHom_eq (D : Diagram ι) : Diagram.lieValueHom K (family b φ) D =
    PiTensorProduct.map (fun _ => φ.toLinearMap)
      (strandLieWeight B hB b hb ι (ChordAlgebra.of K ι D)) :=
  lieValue_eq B hB b hb φ D

/-- **The weight of chord diagrams** in the proofs is the image of the official weight. -/
theorem lieWeight_eq (w : ChordAlgebra K ι) :
    ChordAlgebra.lieWeight K (isInvariantFamily B hB b hb φ) w =
      PiTensorProduct.map (fun _ => φ.toLinearMap) (strandLieWeight B hB b hb ι w) := by
  have h : (ChordAlgebra.lieWeight K (isInvariantFamily B hB b hb φ)).toLinearMap =
      PiTensorProduct.map (fun _ => φ.toLinearMap) ∘ₗ (strandLieWeight B hB b hb ι).toLinearMap :=
    LinearMap.ext_on_range (ChordAlgebra.span_range_of K) fun D =>
      (ChordAlgebra.lieWeight_of _ D).trans (lieValue_eq B hB b hb φ D)
  exact LinearMap.congr_fun h w

end Published3.Links.LieWeight
