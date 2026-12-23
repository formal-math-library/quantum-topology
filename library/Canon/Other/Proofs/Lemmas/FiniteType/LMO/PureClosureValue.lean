import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.FramedAugmentation
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ClosedBraidBeads
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ClosedBraidLinear
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.LeadingSum

/-!
# The value of closures of pure braids modulo brackets

On one strand all diagrams of one order agree up to one bracket, so the correction by the hump is
one up to a bracket. Hence on closures of pure braids with framing numbers zero the class under
`ι_N` of a series with `2N` brackets is that of the glued series, the corrections left out.

## Main results

* `Canon.FiniteType.mem_bracketSpan_one_of_augmentation_eq_zero`
* `Canon.FiniteType.LMO.exists_linearMap_isIotaValue_of_pure`
-/

noncomputable section

open scoped commutatorElement

namespace Canon.FiniteType

open _root_.Canon.FiniteType.Gluing

section OneStrand

variable {R : Type*} [CommRing R] {d : ℕ}

/-- The classes of two orders of the ends on one strand differ by one bracket. -/
theorem classOf_append_sub_mem_bracketSpan {l l' : List (Fin d)} (h : l.Perm l') :
    ∀ pre : List (Fin d),
      ChordWord.classOf R d (fun _ : (Skeleton.strands 1).Component => pre ++ l) -
          ChordWord.classOf R d (fun _ : (Skeleton.strands 1).Component => pre ++ l') ∈
        bracketSpan R (Skeleton.strands 1) 1 d := by
  induction h with
  | nil => simp
  | cons a _ ih => exact fun pre => by simpa using ih (pre ++ [a])
  | swap a b l =>
    intro pre
    let L : List (Fin d) → (Skeleton.strands 1).Component →
        List (Fin d ⊕ Fin 0 × Fin d × Fin d) := fun w _ => w.map .inl
    have hL : ∀ w, bracketSum R d (L w) =
        ChordWord.classOf R d fun _ : (Skeleton.strands 1).Component => w := fun w => by
      rw [bracketSum, Fintype.sum_unique]
      simp [L, BracketWord.sign, BracketWord.expand_map_inl]
    have key := bracketSum_sub_swap_mem (R := R) (L (pre ++ b :: a :: l)) (.inr 0)
      (l := pre.map .inl) (l' := l.map .inl) (p := b) (q := a) (by simp [L])
      (Fintype.card_fin d) (Fintype.card_fin 0) fun e => e.elim0
    rwa [show Function.update (L (pre ++ b :: a :: l)) (.inr 0)
        (pre.map .inl ++ .inl a :: .inl b :: l.map .inl) = L (pre ++ a :: b :: l) by
      funext c
      rcases c with c | c
      · exact c.elim0
      · obtain rfl := Subsingleton.elim c 0
        simp [L], hL, hL, zero_add] at key
  | trans _ _ ih ih' => exact fun pre => by simpa using add_mem (ih pre) (ih' pre)

/-- A class on one strand of augmentation zero is one bracket. -/
theorem mem_bracketSpan_one_of_augmentation_eq_zero
    {x : FramedChordSpace R (Skeleton.strands 1) d} (hx : FramedChordSpace.augmentation x = 0) :
    x ∈ bracketSpan R (Skeleton.strands 1) 1 d := by
  set x₀ : FramedChordSpace R (Skeleton.strands 1) d := ChordWord.classOf R d
    fun _ : (Skeleton.strands 1).Component => List.finRange d ++ List.finRange d
  suffices h : ∀ y, y - FramedChordSpace.augmentation y • x₀ ∈
      bracketSpan R (Skeleton.strands 1) 1 d by simpa [hx] using h x
  intro y
  induction y using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    have hw : w.word = fun _ => w.word (.inr 0) := funext fun c => by
      rcases c with c | c
      · exact c.elim0
      · rw [Subsingleton.elim c 0]
    have hperm : (w.word (.inr 0)).Perm (List.finRange d ++ List.finRange d) :=
      List.perm_iff_count.2 fun a => by
        rw [List.count_append, List.count_eq_one_of_mem (List.nodup_finRange d)
          (List.mem_finRange a)]
        simpa using w.count_eq_two a
    rw [FramedChordSpace.augmentation_ofDiagram, one_smul, ← ChordWord.classOf_word_fin, hw]
    exact classOf_append_sub_mem_bracketSpan hperm []
  | zero => simp
  | add a b ha hb => simpa [add_smul, add_sub_add_comm] using add_mem ha hb
  | smul r a ha => simpa [smul_sub, smul_smul] using Submodule.smul_mem _ r ha

/-- Closing one strand keeps the augmentation. -/
theorem augmentation_glue_single (x : FramedChordSpace R (Skeleton.strands 1) d) :
    FramedChordSpace.augmentation (FramedChordSpace.glue (isGluing_single true) x) =
      FramedChordSpace.augmentation x := by
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [FramedChordSpace.glue_ofDiagram_mk, glueClass, map_zsmul,
      FramedChordSpace.augmentation_classOf (Fintype.card_fin d) fun a =>
        (count_glueWord (isGluing_single true) _ a).trans (w.count_eq_two a),
      FramedChordSpace.augmentation_ofDiagram]
    simp [glueSign, single]
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]

/-- A series on one strand that closes to a series of augmentations zero is one bracket. -/
theorem mem_bracketSeries_one_of_augmentation {x : ChordSeries R 1}
    (h : ∀ d, FramedChordSpace.augmentation (CircleChordSeries.component R d
      (ChordSeries.glueCircle (isGluing_single true) x)) = 0) : x ∈ bracketSeries R 1 1 :=
  mem_bracketSeries.2 fun d => by
    rw [← ChordSeries.lof_component]
    refine lof_mem_bracketPart (mem_bracketSpan_one_of_augmentation_eq_zero ?_)
    rw [← augmentation_glue_single, ← ChordSeries.component_glueCircle, h]

/-- A product of series that are one up to a bracket is one up to a bracket. -/
theorem prod_sub_one_mem_bracketSeries {m : ℕ} :
    ∀ {l : List (ChordSeries R m)}, (∀ a ∈ l, a - 1 ∈ bracketSeries R m 1) →
      l.prod - 1 ∈ bracketSeries R m 1
  | [], _ => by simp
  | a :: l, h => by
    rw [List.forall_mem_cons] at h
    rw [List.prod_cons, show a * l.prod - 1 = a * (l.prod - 1) + (a - 1) by
      rw [mul_sub, mul_one]; abel]
    exact add_mem (mul_mem_bracketSeries_left a (prod_sub_one_mem_bracketSeries h.2)) h.1

end OneStrand

namespace LMO

open Kontsevich Kontsevich.ClosedBraid CupTree BraidGroup

variable {n k : ℕ}

/-- A series on one strand that closes to the correction by the hump is one up to a bracket. -/
theorem sub_one_mem_bracketSeries_of_glueCircle_eq {x : ChordSeries ℂ 1}
    (hx : ChordSeries.glueCircle (isGluing_single true) x = humpInverse.deframe) :
    x - 1 ∈ bracketSeries ℂ 1 1 := by
  obtain ⟨H, ν, hH, hν⟩ := SpatialFramedLink.exists_nu
  refine mem_bracketSeries_one_of_augmentation fun d => ?_
  rw [map_sub, hx, DoubledZigzag.glueCircle_one, ← framingFactor_zero, map_sub, map_sub,
    ← eq_humpInverse hH hν,
    augmentation_deframe (component_zero_nu hH hν), augmentation_framingFactor]
  rcases d with _ | d <;> simp

/-- Circles of pure braids have self-writhe zero. -/
theorem closedBraidSelfWrithe_eq_zero_of_pure {u : BraidWord n} (hu : toPerm (ofWord u) = 1)
    (p : Fin n) : closedBraidSelfWrithe u (closedBraidCircle u p) = 0 := by
  rw [closedBraidSelfWrithe_eq_crossingCount,
    ← StrandBlocks.crossingCount_diag (ofWord u) (f := id) Function.injective_id p,
    crossingCount_ofWord, crossingCount_ofWord, BraidWord.crossingLabelSum_eq_sum,
    BraidWord.crossingLabelSum_eq_sum]
  refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
  simp [pairIndicator, closedBraidCircle_eq_iff, hu]

/-- For closures of pure braids with framing numbers zero the linear form is, on series with `2N`
brackets, the class of the glued series. -/
theorem exists_linearMap_isIotaValue_of_pure (N : ℕ) {u : BraidWord n}
    (hu : toPerm (ofWord u) = 1) {x : Fin k → Fin n}
    (hg : IsGluing (closureGluing (1 : Equiv.Perm (Fin n)) x)) :
    ∃ T : ChordSeries ℂ (n + n) →ₗ[ℂ] TruncatedTrivalentAlgebra ℂ N,
      (∀ d, 2 * N < d → ∀ y ∈ bracketSeries ℂ (n + n) d, T y = 0) ∧
      (∀ y ∈ bracketSeries ℂ (n + n) (2 * N), T y = iotaSeries N fun d =>
        FramedChordSpace.glue hg (ChordSeries.component ℂ (n + n) d y)) ∧
      ∀ (v : BraidWord n) (q : BraidGroup n), q ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆ →
        ofWord v = ofWord u * q →
        ∀ (a : Fin v.closedLink.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
          (ha : ∀ i, IsFraming (v.closedLink.curve i) (a i)),
          (∀ p, SpatialFramedLink.framingNumber ⟨v.closedLink, a, ha⟩ (v.componentAt p) = 0) →
            IsIotaValue N ⟨v.closedLink, a, ha⟩ (T (braidValue kzAssociator v)) := by
  obtain ⟨ν₁, hν₁⟩ := exists_mul_zigzagSeries_eq_one isDrinfeldSeries_kzSeries
  let ι : Fin k → Fin 1 ↪ Fin (n + n) := fun c =>
    ⟨fun _ => rightStrand (x c), Function.injective_of_subsingleton _⟩
  let B : ChordSeries ℂ (n + n) :=
    ((List.finRange k).map fun c => ChordSeries.extendStrands (ι c) (ν₁ ^ 2)).prod
  have hB1 : B - 1 ∈ bracketSeries ℂ (n + n) 1 := prod_sub_one_mem_bracketSeries fun b hb => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
    rw [← map_one (ChordSeries.extendStrands (ι c)), ← map_sub]
    refine extendStrands_mem_bracketSeries _ ?_
    rw [show ν₁ ^ 2 - 1 = (ν₁ + 1) * (ν₁ - 1) by noncomm_ring]
    exact mul_mem_bracketSeries_left _
      (sub_one_mem_bracketSeries_of_glueCircle_eq (glueCircle_eq_humpInverse_deframe hν₁))
  have hmem : ∀ c, ((ι c) 0, true) ∈ closureGluing (1 : Equiv.Perm (Fin n)) x c := fun c => by
    simp [closureGluing, ι]
  have hB : ∀ y : ChordSeries ℂ (n + n),
      (fun d => FramedChordSpace.glue hg (ChordSeries.component ℂ (n + n) d (B * y))) =
        (List.finRange k).foldr
          (fun c => CircleChordSeries.connectSumAt (.inl c) (humpInverse.deframe ^ 2))
          fun d => FramedChordSpace.glue hg (ChordSeries.component ℂ (n + n) d y) := fun y => by
    refine (ChordSeries.glue_component_prod_strands_mul hg ι id (fun _ => true) hmem
      (fun _ => ν₁ ^ 2) _ y).trans (List.foldr_ext _ _ _ fun c _ Y => ?_)
    congr 1
    rw [filter_finRange_eq_singleton (s := c) fun t => by simp]
    simp [ChordSeries.glueCircle_single_pow, glueCircle_eq_humpInverse_deframe hν₁]
  let T : ChordSeries ℂ (n + n) →ₗ[ℂ] TruncatedTrivalentAlgebra ℂ N :=
    { toFun := fun y => iotaSeries N fun d =>
        FramedChordSpace.glue hg (ChordSeries.component ℂ (n + n) d (B * y))
      map_add' := fun y y' => by
        simp [iotaSeries, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r y => by
        simp only [iotaSeries, Algebra.mul_smul_comm, map_smul, ← Finset.smul_sum,
          RingHom.id_apply]
        rfl }
  refine ⟨T, fun d hd y hy => iotaSeries_glue_eq_zero hg hd (mul_mem_bracketSeries_left B hy),
    fun y hy => iotaSeries_glue_eq_of_sub_mem hg ?_, fun v q hq hv a ha hφ => ?_⟩
  · rw [show B * y - y = (B - 1) * y by rw [sub_mul, one_mul]]
    have h := mul_mem_bracketSeries hB1 hy
    rwa [Nat.add_comm 1] at h
  have hπ : (BraidWord.track v).perm = 1 := by
    show (toPerm (ofWord v))⁻¹ = 1
    rw [hv, map_mul, toPerm_eq_one_of_mem_commutator hq, hu, mul_one, inv_one]
  have hp : IsGluing (closureGluing (BraidWord.track v).perm x) := by rw [hπ]; exact hg
  have h := isIotaValue_closedBraidSeries (G := ⟨v.closedLink, a, ha⟩)
    (Link.isIsotopicMatching_refl _ v.componentAt) N
  simp only [hφ] at h
  rw [iotaSeries_closedBraidSeries hp] at h
  have hw : ∀ c, (0 : ℤ) - closedBraidSelfWrithe v (closedBraidCircle v (x c)) = 0 := fun c => by
    rw [closedBraidSelfWrithe_eq_of_commutator hq hv,
      closedBraidSelfWrithe_eq_zero_of_pure hu, sub_zero]
  simp only [hw, framingFactor_zero, mul_one, hπ, Equiv.Perm.coe_one,
    Function.minimalPeriod_id] at h
  show IsIotaValue N _ (iotaSeries N fun d =>
    FramedChordSpace.glue hg (ChordSeries.component ℂ (n + n) d (B * braidValue kzAssociator v)))
  rw [hB]
  exact h

end LMO

end Canon.FiniteType

end
