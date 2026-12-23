import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ZeroOver
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.OpenPush
import Canon.Lemmas.MainEquivalence.TStructure.StableTruncations
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.Exhaustion

/-!
# Truncations along an increasing union of open parts

Let a prestack in groupoids be the union of an increasing sequence of open parts. If the crystals on
each part that vanish on the part before are the upper half of a t-structure, then so are the
crystals on the whole prestack that vanish on any of the parts.

## Main results

* `SatakeTheory.MainEquivalence.exists_tStructure_tower`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Pretriangulated SSet Triangulated Simplicial
open DerivedGeometry DerivedGeometry.ClassicalPrestack ZeroObject
open DerivedGeometry.Prestack (dgPointsMap underlyingPullback isStableCategory_qcoh
  preservesSmallColimits_underlyingPullback_field)
open LanglandsTheory.Kashiwara (CutOut)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

/-- A map is onto a full simplicial subset if its composite with a monomorphism is. -/
theorem range_eq_fullSubcomplex_of_comp {A B C : SSet.{u}} {g : A ⟶ B} {f : B ⟶ C} [Mono f]
    {P : Set (C _⦋0⦌)} (h : Subcomplex.range (g ≫ f) = InfinityCat.fullSubcomplex C P) :
    Subcomplex.range g = InfinityCat.fullSubcomplex B {b | f.app _ b ∈ P} := by
  refine le_antisymm (InfinityCat.range_le_fullSubcomplex _ fun w => ?_) fun n x hx => ?_
  · exact (InfinityCat.vertex_mem_fullSubcomplex_iff ((g ≫ f).app _ w)).1
      (h.le (op ⦋0⦌) ⟨w, rfl⟩)
  · obtain ⟨w, hw⟩ : f.app n x ∈ (Subcomplex.range (g ≫ f)).obj n := by
      refine h.ge n fun e => ?_
      rw [← NatTrans.naturality_apply]
      exact hx e
    exact ⟨w, (mono_iff_injective (f.app n)).1 inferInstance hw⟩

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

variable {U : ℕ → ObjectProperty X.obj} (hU : ∀ m {a b : X.obj}, (a ⟶ b) → U m a → U m b)
  (hmono : Monotone U)

/-- **Crystals extend from the members** of an increasing sequence of open parts to larger ones. -/
theorem exists_rightAdjoint_restrictMember {i j : ℕ} (h : i ≤ j) {S : Set X.obj}
    (hS : CutOut X S {a | U i a}) :
    ∃ (R : StableHomotopy (isStableCategory_qcoh (member hU i).deRham) ⥤
        StableHomotopy (isStableCategory_qcoh (member hU j).deRham))
      (_ : restrictMember hU hmono h ⊣ R), R.Full ∧ R.Faithful := by
  let f (m : ℕ) := dgPointsMap (deRhamMap (restrictPointsι X (U m) (hU m)))
  have hf (m : ℕ) : Mono (f m) := mono_dgPointsMap_restrictPointsι _ _
  let g := dgPointsMap (deRhamMap (memberMap hU hmono h))
  have hg : g ≫ f j = f i := (Prestack.dgPointsMap_comp _ _).symm
  have : Mono g := mono_of_mono_fac hg
  refine exists_rightAdjoint_of_cutOut (memberMap hU hmono h) (S := {a | a.obj ∈ S})
    (O := {a | U i a.obj}) (fun a ha => ?_) ?_
  · obtain ⟨t, ht⟩ := hS a.obj ha
    exact ⟨t, fun b φ hb => ht b.obj φ.hom hb⟩
  · refine (range_eq_fullSubcomplex_of_comp (g := g) (f := f j) ((congrArg _ hg).trans
      (range_dgPointsMap_restrictPointsι (U i) (hU i)))).trans (congrArg _ (Set.ext fun w => ?_))
    change U i (classicalPointAt ((f j).app _ w)) ↔ _
    rw [LanglandsTheory.classicalPointAt_dgPointsMap]
    rfl

/-- The points of a member with a property. -/
abbrev onMember (j : ℕ) (O : ObjectProperty X.obj) : Set (member hU j).obj :=
  {a | O ((restrictPointsι X (U j) (hU j)).obj a)}

/-- Restriction to a member sees the points of the member. -/
theorem zeroOver_restrictMember_iff {i j : ℕ} (h : i ≤ j) {O : ObjectProperty X.obj} (hO : O ≤ U i)
    (M : StableHomotopy (isStableCategory_qcoh (member hU j).deRham)) :
    ZeroOver (onMember hU i O) ((restrictMember hU hmono h).obj M) ↔
      ZeroOver (onMember hU j O) M := by
  refine (zeroOver_pullback_iff (G := memberMap hU hmono h) (O := onMember hU j O)).trans ?_
  rw [Set.inter_eq_left.2 fun a ha => ?_]
  exact ⟨⟨a.obj, hO _ ha⟩, rfl⟩

include hmono in
/-- Crystals on larger members that vanish on a member are the upper half of a t-structure. -/
theorem exists_tStructure_member {S : ℕ → Set X.obj} (hS : ∀ m, CutOut X (S m) {a | U m a})
    (hstep : ∀ m, ∃ t : TStructure (StableHomotopy (isStableCategory_qcoh
        (member hU (m + 1)).deRham)), ∀ n F, t.ge n F ↔ ZeroOver (onMember hU (m + 1) (U m)) F)
    {m j : ℕ} (h : m ≤ j) :
    ∃ t : TStructure (StableHomotopy (isStableCategory_qcoh (member hU j).deRham)),
      ∀ n, t.ge n = ZeroOver (onMember hU j (U m)) := by
  induction j, h using Nat.le_induction with
  | base =>
    let P : ObjectProperty (StableHomotopy (isStableCategory_qcoh (member hU m).deRham)) := IsZero
    have : P.IsClosedUnderIsomorphisms := ⟨fun e h => h.of_iso e.symm⟩
    have : P.IsStableUnderShift ℤ := ⟨fun a => ⟨fun M hM => (shiftFunctor _ a).map_isZero hM⟩⟩
    obtain ⟨t, ht⟩ := exists_tStructure_of_forall_triangle P fun M =>
      ⟨M, 0, 𝟙 M, 0, 0, contractible_distinguished M, fun Y f hY => hY.eq_of_tgt _ _, isZero_zero _⟩
    refine ⟨t, fun n => (ht n).2.trans (funext fun M => propext ?_)⟩
    rw [show onMember hU m (U m) = Set.univ from Set.eq_univ_of_forall fun a => a.property]
    exact isZero_iff_zeroOver_univ
  | succ j h ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := hstep j
    obtain ⟨R, adj, _, _⟩ := exists_rightAdjoint_restrictMember hU hmono j.le_succ (hS j)
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
      (hC := isStableCategory_qcoh (member hU (j + 1)).deRham)
      (hD := isStableCategory_qcoh (member hU j).deRham)
      (F := underlyingPullback (deRhamMap (memberMap hU hmono j.le_succ)))
      (preservesSmallColimits_underlyingPullback_field _)
    have ht' (n : ℤ) : t.ge n = (restrictMember hU hmono j.le_succ).kernel := by
      refine funext fun M => propext ((ht n M).trans ?_)
      refine Iff.trans ?_ isZero_iff_zeroOver_univ.symm
      rw [← zeroOver_restrictMember_iff hU hmono j.le_succ le_rfl,
        show onMember hU j (U j) = Set.univ from Set.eq_univ_of_forall fun a => a.property]
    obtain ⟨T, hT⟩ := exists_tStructure_inverseImage adj ht' hs
    exact ⟨T, fun n => (hT n).trans (funext fun M => propext
      (zeroOver_restrictMember_iff hU hmono j.le_succ (hmono h) M))⟩

include hmono in
/-- **Truncations along an increasing union of open parts.** If the crystals on each part that
vanish on the one before are the upper half of a t-structure, then so are the crystals that vanish
on a part. -/
theorem exists_tStructure_tower {S : ℕ → Set X.obj} (hS : ∀ m, CutOut X (S m) {a | U m a})
    (hcov : ∀ a : X.obj, IsReduced (X.p.obj a) → ∃ m, U m a)
    (hstep : ∀ m, ∃ t : TStructure (StableHomotopy (isStableCategory_qcoh
        (restrictPoints X (U (m + 1)) (hU _)).deRham)),
      ∀ n F, t.ge n F ↔ ZeroOver {a | U m ((restrictPointsι X _ (hU _)).obj a)} F) (m : ℕ) :
    ∃ t : TStructure (StableHomotopy (isStableCategory_qcoh X.deRham)),
      ∀ n F, t.ge n F ↔ ZeroOver {a | U m a} F := by
  choose t ht using fun j => exists_tStructure_member hU hmono hS hstep (Nat.le_add_right m j)
  have hm : Monotone fun j => U (m + j) := fun i j h => hmono (Nat.add_le_add_left h m)
  have hr {i j : ℕ} (h : i ≤ j) (n : ℤ) (M) : (t i).ge n
      ((restrictMember (fun j => hU (m + j)) hm h).obj M) ↔ (t j).ge n M := by
    rw [ht, ht]
    exact zeroOver_restrictMember_iff hU hmono (Nat.add_le_add_left h m)
      (hmono (Nat.le_add_right m i)) M
  have hle {i j : ℕ} (h : i ≤ j) (M) (hM : (t j).le 0 M) :
      (t i).le 0 ((restrictMember (fun j => hU (m + j)) hm h).obj M) := by
    obtain ⟨R, adj, _, _⟩ :=
      exists_rightAdjoint_restrictMember hU hmono (Nat.add_le_add_left h m) (hS (m + i))
    refine (((t i).isLE_iff_orthogonal 0 1 rfl _).2 fun Y f hY => ?_).le
    exact leftOrthogonal_map adj (P := (t i).ge 1) (fun Z g hZ =>
      ((t j).isLE_iff_orthogonal 0 1 rfl M).1 ⟨hM⟩ Z g ⟨(hr h 1 Z).1 hZ⟩) f hY.ge
  have hcov' (a : X.obj) (ha : IsReduced (X.p.obj a)) : ∃ j, U (m + j) a := by
    obtain ⟨n, hn⟩ := hcov a ha
    exact ⟨n, hmono (Nat.le_add_left n m) _ hn⟩
  obtain ⟨T, -, hT⟩ := exists_tStructure_of_exhaustion (fun j => hU (m + j)) hm hcov' t hle
    fun h M hM => (hr h 0 M).2 hM
  have hT' (n : ℤ) (F) (j : ℕ) : (t j).ge n ((toMember (fun j => hU (m + j)) j).obj F) ↔
      ZeroOver {a | U m a} F := by
    rw [ht]
    refine (zeroOver_pullback_iff (G := restrictPointsι X (U (m + j)) (hU _))
      (O := {a | U m a})).trans ?_
    rw [Set.inter_eq_left.2 fun a ha => ?_]
    exact ⟨⟨a, hmono (Nat.le_add_right m j) _ ha⟩, rfl⟩
  exact ⟨T, fun n F => (hT n F).trans ⟨fun h => (hT' n F 0).1 (h 0), fun h j => (hT' n F j).2 h⟩⟩

end SatakeTheory.MainEquivalence

end
