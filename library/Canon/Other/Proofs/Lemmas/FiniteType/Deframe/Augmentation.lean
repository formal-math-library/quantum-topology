import Canon.Other.Proofs.FiniteType.Deframing

/-!
# Deframed diagrams and the constant weight system

The weight system with value one on every diagram is multiplicative under connected sum and is
one on the diagram `Θ`, so it kills every deframed diagram of positive order.
-/

noncomputable section

namespace Canon.FiniteType

open DirectSum

variable {R : Type*} [CommRing R] {X : Skeleton} {n i j : ℕ}

/-- The weight system with value one on every diagram. -/
def FramedChordSpace.augmentation : FramedChordSpace R X n →ₗ[R] R :=
  FramedChordSpace.lift (fun _ => 1) fun T => by simp

namespace FramedChordSpace

theorem augmentation_ofDiagram (D : ChordDiagram X n) :
    augmentation (ofDiagram R D) = 1 :=
  lift_ofDiagram _ _ D

theorem augmentation_connectSum (a : FramedChordSpace R Skeleton.circle i)
    (b : FramedChordSpace R Skeleton.circle j) :
    augmentation (connectSum a b) = augmentation a * augmentation b := by
  induction a using induction_on with
  | diagram D =>
    induction b using induction_on with
    | diagram D' =>
      obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective D'
      simp [connectSum_apply, closeUpEquiv_symm_ofDiagram, ChordDiagram.cutClass_mk,
        stack_ofDiagram, closeUpEquiv_ofDiagram, augmentation_ofDiagram]
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
    | smul r x hx => simp only [map_smul, hx, smul_eq_mul]; ring
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_mul]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_eq_mul, mul_assoc]

end FramedChordSpace

namespace CircleChordSum

/-- The constant weight system on all orders at once, a map of rings. -/
def augmentation : CircleChordSum R →+* R :=
  DirectSum.toSemiring (fun _ => FramedChordSpace.augmentation.toAddMonoidHom)
    (by
      show FramedChordSpace.augmentation (FramedChordSpace.circleOne (R := R)) = 1
      simp [FramedChordSpace.circleOne, FramedChordSpace.one,
          FramedChordSpace.augmentation_ofDiagram])
    fun a b => FramedChordSpace.augmentation_connectSum a b

@[simp] theorem augmentation_lof (x : FramedChordSpace R Skeleton.circle n) :
    augmentation (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n x) =
      FramedChordSpace.augmentation x :=
  DirectSum.toSemiring_of _ _ _ n x

theorem augmentation_component {y : CircleChordSum R} (hy : y ∈ circleGrading R n) :
    FramedChordSpace.augmentation (DirectSum.component R ℕ _ n y) = augmentation y := by
  obtain ⟨x, rfl⟩ := hy
  rw [DirectSum.component.lof_self, augmentation_lof]

end CircleChordSum

theorem deframeTotal_mem (w : Skeleton.circle.Component → List (Fin n)) :
    ChordDiagram.deframeTotal R w ∈ circleGrading R n := by
  refine Submodule.sum_mem _ fun J _ => ?_
  have h1 : -DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) 1
      (FramedChordSpace.ofDiagram R ChordDiagram.theta) ∈ circleGrading R 1 :=
    neg_mem ⟨_, rfl⟩
  have h := SetLike.mul_mem_graded (SetLike.pow_mem_graded (n - J.card) h1)
    (⟨_, rfl⟩ : DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) J.card
      (ChordWord.classOf R J.card fun c => subList J (w c)) ∈ circleGrading R J.card)
  have hle : J.card ≤ n := (Finset.card_le_univ J).trans_eq (Fintype.card_fin n)
  rwa [nsmul_eq_mul, mul_one, Nat.cast_id, Nat.sub_add_cancel hle] at h

/-- The constant weight system kills deframed diagrams of positive order. -/
theorem ChordSpace.augmentation_deframe (hn : 0 < n) (x : ChordSpace R Skeleton.circle n) :
    FramedChordSpace.augmentation (ChordSpace.deframe x) = 0 := by
  suffices h : FramedChordSpace.augmentation ∘ₗ ChordSpace.deframe =
      (0 : ChordSpace R Skeleton.circle n →ₗ[R] R) from LinearMap.congr_fun h x
  refine ChordSpace.linearMap_ext fun D => ?_
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  rw [LinearMap.comp_apply, LinearMap.zero_apply, ChordSpace.deframe_ofDiagram,
    ChordDiagram.deframe_mk, CircleChordSum.augmentation_component (deframeTotal_mem _),
    ChordDiagram.deframeTotal, map_sum]
  have key : ∀ J : Finset (Fin n), FramedChordSpace.augmentation
      (ChordWord.classOf R J.card fun c => subList J (w.word c)) = (1 : R) := fun J => by
    rw [show (fun c => subList J (w.word c)) = (w.subWord J).word from rfl,
      ChordWord.classOf_word _ (Fintype.card_coe J), FramedChordSpace.augmentation_ofDiagram]
  have h1 : FramedChordSpace.augmentation
      (FramedChordSpace.ofDiagram R ChordDiagram.theta) = (1 : R) :=
    FramedChordSpace.augmentation_ofDiagram _
  simp only [map_mul, map_pow, map_neg, CircleChordSum.augmentation_lof, key, h1, mul_one]
  have h2 := Finset.sum_pow_mul_eq_add_pow (1 : R) (-1 : R) (Finset.univ : Finset (Fin n))
  simpa [zero_pow hn.ne'] using h2

end Canon.FiniteType
