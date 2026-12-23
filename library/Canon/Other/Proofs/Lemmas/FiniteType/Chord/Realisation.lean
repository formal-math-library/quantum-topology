import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.AugmentationPower
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Combed
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Bands
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Chord diagrams in the graded group algebra of the pure braid group

Sending a chord to the class of a band element of the same pair gives a homomorphism from the
algebra of horizontal chord diagrams to the graded group algebra. An element of the group algebra
realises a chord diagram combination of degree `n` when it lies in the power `n` of the
augmentation ideal and represents its image.
-/

namespace Canon

open GradedCompletion BraidGroup
open MonoidAlgebra (single mapDomainAlgHom)

section Quotient

variable (R : Type*) [CommRing R] (G : Type*) [Group G]

/-- The series whose term of index `n` lies in the power `n + 1` of the augmentation ideal. -/
noncomputable def raisedIdeal : Ideal (gradedCompletion (augmentationPower R G)) where
  carrier := {f | ∀ n, component n f ∈ augmentationPower R G (n + 1)}
  add_mem' hf hg n := by rw [map_add]; exact Submodule.add_mem _ (hf n) (hg n)
  zero_mem' n := by simp
  smul_mem' f g hg n := by
    rw [smul_eq_mul, component_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    have := augmentationPower_mul_mem (component_mem p.1 f) (hg p.2)
    rwa [← hp, Nat.add_assoc]

instance : (raisedIdeal R G).IsTwoSided where
  mul_mem_of_left {f} g hf n := by
    rw [component_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    have := augmentationPower_mul_mem (hf p.1) (component_mem p.2 g)
    rwa [← hp, Nat.add_right_comm]

/-- The associated graded algebra of the group algebra, completed. -/
abbrev GradedQuotient : Type _ :=
  gradedCompletion (augmentationPower R G) ⧸ raisedIdeal R G

variable {R G}

/-- The class of an element of the power `n` in degree `n`. -/
noncomputable def gradedClass (n : ℕ) (x : augmentationPower R G n) : GradedQuotient R G :=
  Ideal.Quotient.mk _ (of n x)

theorem gradedClass_eq_iff {n : ℕ} {x y : augmentationPower R G n} :
    gradedClass n x = gradedClass n y ↔ (x : MonoidAlgebra R G) - y ∈
      augmentationPower R G (n + 1) := by
  rw [gradedClass, gradedClass, Ideal.Quotient.eq]
  constructor
  · intro h
    simpa using h n
  · intro h k
    rw [map_sub, component_of, component_of]
    split_ifs with hk
    · rw [hk]; exact h
    · simp

theorem gradedClass_add {n : ℕ} (x y : augmentationPower R G n) :
    gradedClass n (x + y) = gradedClass n x + gradedClass n y := by
  simp [gradedClass]

theorem gradedClass_smul {n : ℕ} (r : R) (x : augmentationPower R G n) :
    gradedClass n (r • x) = r • gradedClass n x := by
  rw [gradedClass, map_smul]
  rfl

theorem gradedClass_zero (n : ℕ) : gradedClass n (0 : augmentationPower R G n) = 0 := by
  simp [gradedClass]

theorem gradedClass_mul {i j : ℕ} (x : augmentationPower R G i) (y : augmentationPower R G j) :
    gradedClass i x * gradedClass j y =
      gradedClass (i + j) ⟨(x : MonoidAlgebra R G) * (y : MonoidAlgebra R G),
        augmentationPower_mul_mem x.2 y.2⟩ := by
  rw [gradedClass, gradedClass, gradedClass, ← map_mul]
  refine congrArg _ (GradedCompletion.ext fun k => ?_)
  rw [component_mul, component_of]
  split_ifs with hk
  · rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro p _ hne
      rw [component_of, component_of]
      split_ifs with h₁ h₂ <;> first | exact absurd (Prod.ext h₁ h₂) hne | simp
    · simp [hk]
  · refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [component_of, component_of]
    split_ifs with h₁ h₂ <;> first | omega | simp

theorem gradedClass_algebraMap (r : R) :
    gradedClass 0 (⟨algebraMap R (MonoidAlgebra R G) r, trivial⟩ : augmentationPower R G 0) =
      algebraMap R (GradedQuotient R G) r := by
  refine congrArg (Ideal.Quotient.mk _) (GradedCompletion.ext fun k => ?_)
  rw [component_of, component_algebraMap]

end Quotient

variable {R : Type*} [CommRing R] {m : ℕ}

open Classical in
/-- A representative of the chord between `a` and `b`: `g - 1` for a band element `g`. -/
noncomputable def bandRep (R : Type*) [CommRing R] (a b : Fin m) :
    MonoidAlgebra R (pureBraidGroup m) :=
  if h : a = b then 0 else groupDelta (exists_isBand h).choose

theorem bandRep_mem (a b : Fin m) : bandRep R a b ∈ augmentationPower R _ 1 := by
  unfold bandRep
  split_ifs
  · exact Submodule.zero_mem _
  · exact groupDelta_mem_one _

theorem bandRep_sub_mem {a b : Fin m} {g : pureBraidGroup m} (h : IsBand a b g) :
    bandRep R a b - groupDelta g ∈ augmentationPower R _ 2 := by
  rw [bandRep, dif_neg h.ne]
  exact h.delta_sub_mem (exists_isBand h.ne).choose_spec

/-- The image of a chord in the graded group algebra. -/
noncomputable def bandClass (a b : Fin m) : GradedQuotient R (pureBraidGroup m) :=
  gradedClass 1 ⟨bandRep R a b, bandRep_mem a b⟩

theorem bandClass_eq {a b : Fin m} {g : pureBraidGroup m} (h : IsBand a b g) :
    (bandClass a b : GradedQuotient R _) = gradedClass 1 ⟨groupDelta g, groupDelta_mem_one g⟩ :=
  gradedClass_eq_iff.mpr (bandRep_sub_mem h)

theorem commute_gradedClass_one {g h : pureBraidGroup m} (hc : Commute g h) :
    Commute (gradedClass 1 ⟨groupDelta g, groupDelta_mem_one (R := R) g⟩)
      (gradedClass 1 ⟨groupDelta h, groupDelta_mem_one h⟩) := by
  rw [Commute, SemiconjBy, gradedClass_mul, gradedClass_mul]
  refine congrArg _ (Subtype.ext ?_)
  simp [groupDelta, mul_sub, sub_mul, MonoidAlgebra.single_mul_single, hc.eq]
  abel

theorem isInfinitesimalBraidFamily_bandClass :
    IsInfinitesimalBraidFamily (bandClass (R := R) (m := m)) where
  symm a b := by
    rcases eq_or_ne a b with rfl | h
    · rfl
    obtain ⟨g, hg⟩ := exists_isBand h
    rw [bandClass_eq hg, bandClass_eq hg.symm]
  diag a := by
    rw [bandClass]
    exact (congrArg _ (Subtype.ext (by simp [bandRep]))).trans (gradedClass_zero 1)
  disjoint hab hcd hac had hbc hbd := by
    obtain ⟨g, h, hg, hh, hc⟩ := exists_bands_disjoint hab hcd hac had hbc hbd
    rw [bandClass_eq hg, bandClass_eq hh]
    exact commute_gradedClass_one hc
  fourTerm {a b c} hab hac hbc := by
    obtain ⟨g, h, k, hg, hh, hk, hc⟩ := exists_bands_fourTerm hab hac hbc
    rw [bandClass_eq hg, bandClass_eq hh, bandClass_eq hk, ← gradedClass_add]
    have e : gradedClass 1 ⟨groupDelta (h * k), groupDelta_mem_one (R := R) (h * k)⟩ =
        gradedClass 1
          (⟨groupDelta h, groupDelta_mem_one h⟩ + ⟨groupDelta k, groupDelta_mem_one k⟩) :=
      gradedClass_eq_iff.mpr (groupDelta_mul_sub_mem h k)
    rw [← e]
    exact commute_gradedClass_one hc

variable (R m) in
/-- The homomorphism from chord diagrams to the graded group algebra. -/
noncomputable def chordHom :
    HorizontalChordAlgebra R m →ₐ[R] GradedQuotient R (pureBraidGroup m) :=
  HorizontalChordAlgebra.lift bandClass isInfinitesimalBraidFamily_bandClass

/-- `x` lies in the power `n` of the augmentation ideal and represents the image of `a`. -/
def Realizes (n : ℕ) (a : HorizontalChordAlgebra R m)
    (x : MonoidAlgebra R (pureBraidGroup m)) : Prop :=
  ∃ h : x ∈ augmentationPower R _ n, chordHom R m a = gradedClass n ⟨x, h⟩

namespace Realizes

variable {n i j : ℕ} {a b : HorizontalChordAlgebra R m}
  {x y : MonoidAlgebra R (pureBraidGroup m)}

theorem mem (h : Realizes n a x) : x ∈ augmentationPower R _ n := h.1

theorem congr (h : Realizes n a x) (hy : y ∈ augmentationPower R _ n)
    (hxy : x - y ∈ augmentationPower R _ (n + 1)) : Realizes n a y :=
  ⟨hy, h.2.trans (gradedClass_eq_iff.mpr hxy)⟩

theorem sub_mem (h : Realizes n a x) (h' : Realizes n a y) :
    x - y ∈ augmentationPower R _ (n + 1) :=
  (gradedClass_eq_iff (x := ⟨x, h.1⟩) (y := ⟨y, h'.1⟩)).mp (h.2.symm.trans h'.2)

theorem add (h : Realizes n a x) (h' : Realizes n b y) : Realizes n (a + b) (x + y) :=
  ⟨Submodule.add_mem _ h.1 h'.1, by rw [map_add, h.2, h'.2, ← gradedClass_add]; rfl⟩

theorem smul (h : Realizes n a x) (r : R) : Realizes n (r • a) (r • x) :=
  ⟨Submodule.smul_mem _ _ h.1, by rw [map_smul, h.2, ← gradedClass_smul]; rfl⟩

theorem mul (h : Realizes i a x) (h' : Realizes j b y) : Realizes (i + j) (a * b) (x * y) :=
  ⟨augmentationPower_mul_mem h.1 h'.1, by rw [map_mul, h.2, h'.2, gradedClass_mul]⟩

theorem zero (n : ℕ) : Realizes n (0 : HorizontalChordAlgebra R m) 0 :=
  ⟨Submodule.zero_mem _, by rw [map_zero, ← gradedClass_zero n]; rfl⟩

theorem scalar (r : R) :
    Realizes 0 (algebraMap R (HorizontalChordAlgebra R m) r) (algebraMap R _ r) :=
  ⟨trivial, by rw [AlgHom.commutes, ← gradedClass_algebraMap]⟩

theorem chord {a b : Fin m} {g : pureBraidGroup m} (h : IsBand a b g) :
    Realizes 1 (Canon.chord a b : HorizontalChordAlgebra R m) (groupDelta g) :=
  ⟨groupDelta_mem_one g, by
    rw [chordHom, HorizontalChordAlgebra.lift_chord, bandClass_eq h]⟩

end Realizes

theorem exists_realizes {n : ℕ} {a : HorizontalChordAlgebra R m}
    (ha : a ∈ HorizontalChordAlgebra.degree R m n) : ∃ x, Realizes n a x := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => exact ⟨_, Realizes.scalar r⟩
  | add u v i _ _ hu hv =>
    obtain ⟨x, hx⟩ := hu; obtain ⟨y, hy⟩ := hv; exact ⟨_, hx.add hy⟩
  | mem_mul u hu i v _ hv =>
    obtain ⟨y, hy⟩ := hv
    obtain ⟨x, hx⟩ : ∃ x, Realizes 1 u x := by
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨⟨a, b⟩, rfl⟩ := hu
        rcases eq_or_ne a b with rfl | h
        · exact ⟨0, by simpa using Realizes.zero 1⟩
        · obtain ⟨g, hg⟩ := exists_isBand h
          exact ⟨_, Realizes.chord hg⟩
      | zero => exact ⟨0, Realizes.zero 1⟩
      | add u v _ _ hu hv =>
        obtain ⟨x, hx⟩ := hu; obtain ⟨y, hy⟩ := hv; exact ⟨_, hx.add hy⟩
      | smul r u _ hu => obtain ⟨x, hx⟩ := hu; exact ⟨_, hx.smul r⟩
    exact ⟨x * y, show Realizes i.succ (u * v) (x * y) from Nat.succ_eq_one_add i ▸ hx.mul hy⟩

theorem exists_mem_degree_realizes {n : ℕ} {x : MonoidAlgebra R (pureBraidGroup m)}
    (hx : x ∈ augmentationPower R _ n) :
    ∃ a ∈ HorizontalChordAlgebra.degree R m n, Realizes n a x := by
  induction n generalizing x with
  | zero =>
    refine ⟨_, SetLike.algebraMap_mem_graded (HorizontalChordAlgebra.degree R m)
      (MonoidAlgebra.lift R R _ 1 x), (Realizes.scalar _).congr hx ?_⟩
    rw [augmentationPower_one, mem_augmentationIdeal_iff, map_sub, AlgHom.commutes]
    simp
  | succ n ih =>
    rw [augmentationPower] at hx
    refine Submodule.mul_induction_on hx (fun u hu v hv => ?_) fun u v hu hv => ?_
    · obtain ⟨a, ha, hau⟩ := ih hu
      obtain ⟨b, hb, hbv⟩ : ∃ b ∈ HorizontalChordAlgebra.degree R m 1, Realizes 1 b v := by
        replace hv := augmentationIdeal_le_span_of_closure (closure_bands m) hv
        induction hv using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨g, t, ⟨a, b, hab⟩, rfl⟩ := hv
          refine ⟨_, HorizontalChordAlgebra.chord_mem_degree_one a b,
            (Realizes.chord hab).congr (mul_mem_augmentationPower_of_mem _ (groupDelta_mem_one t))
              ?_⟩
          rw [← Submodule.neg_mem_iff, neg_sub]
          exact single_mul_sub_mem g (groupDelta_mem_one t)
        | zero => exact ⟨0, Submodule.zero_mem _, Realizes.zero 1⟩
        | add u v _ _ hu hv =>
          obtain ⟨a, ha, hau⟩ := hu; obtain ⟨b, hb, hbv⟩ := hv
          exact ⟨_, Submodule.add_mem _ ha hb, hau.add hbv⟩
        | smul r u _ hu =>
          obtain ⟨a, ha, hau⟩ := hu
          exact ⟨_, Submodule.smul_mem _ r ha, hau.smul r⟩
      exact ⟨a * b, SetLike.mul_mem_graded ha hb, hau.mul hbv⟩
    · obtain ⟨a, ha, hau⟩ := hu; obtain ⟨b, hb, hbv⟩ := hv
      exact ⟨_, Submodule.add_mem _ ha hb, hau.add hbv⟩

theorem exists_realizes_addLast {n : ℕ} {a : HorizontalChordAlgebra R m}
    (ha : a ∈ HorizontalChordAlgebra.degree R m n) :
    ∃ x, Realizes n a x ∧
      Realizes n (HorizontalChordAlgebra.strandMap
        (fun j : Fin (m + 1) => Fin.lastCases none some j) a)
            (mapDomainAlgHom R R (pureInclusion m) x) := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    refine ⟨_, Realizes.scalar r, ?_⟩
    rw [AlgHom.commutes, AlgHom.commutes]
    exact Realizes.scalar r
  | add u v i _ _ hu hv =>
    obtain ⟨x, hx, hx'⟩ := hu
    obtain ⟨y, hy, hy'⟩ := hv
    exact ⟨_, hx.add hy, by rw [map_add, map_add]; exact hx'.add hy'⟩
  | mem_mul u hu i v _ hv =>
    obtain ⟨y, hy, hy'⟩ := hv
    obtain ⟨x, hx, hx'⟩ : ∃ x, Realizes 1 u x ∧
        Realizes 1 (HorizontalChordAlgebra.strandMap
          (fun j : Fin (m + 1) => Fin.lastCases none some j) u)
          (mapDomainAlgHom R R (pureInclusion m) x) := by
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨⟨a, b⟩, rfl⟩ := hu
        rcases eq_or_ne a b with rfl | h
        · exact ⟨0, by simpa using Realizes.zero 1, by simpa using Realizes.zero 1⟩
        · obtain ⟨g, hg⟩ := exists_isBand h
          refine ⟨_, Realizes.chord hg, ?_⟩
          rw [show HorizontalChordAlgebra.strandMap
              (fun j : Fin (m + 1) => Fin.lastCases none some j)
            (Canon.chord a b : HorizontalChordAlgebra R m) = Canon.chord a.castSucc b.castSucc from
              addLast_chord a b, mapDomain_groupDelta]
          exact Realizes.chord hg.pureInclusion
      | zero => exact ⟨0, Realizes.zero 1, by rw [map_zero, map_zero]; exact Realizes.zero 1⟩
      | add u v _ _ hu hv =>
        obtain ⟨x, hx, hx'⟩ := hu
        obtain ⟨y, hy, hy'⟩ := hv
        exact ⟨_, hx.add hy, by rw [map_add, map_add]; exact hx'.add hy'⟩
      | smul r u _ hu =>
        obtain ⟨x, hx, hx'⟩ := hu
        exact ⟨_, hx.smul r, by rw [map_smul, map_smul]; exact hx'.smul r⟩
    refine ⟨x * y, Nat.succ_eq_one_add i ▸ hx.mul hy, ?_⟩
    rw [map_mul, map_mul, Nat.succ_eq_one_add]
    exact hx'.mul hy'

end Canon
