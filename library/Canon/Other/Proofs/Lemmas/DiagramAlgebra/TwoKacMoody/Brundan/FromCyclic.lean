import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Adjunction
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.ToCyclic
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Homogeneity

/-!
# The map back from the cyclic categorified quantum group

The second cup and cap and the mates give images in the 2-Kac–Moody algebra for the generators of
`U(g)`. If these satisfy the relations of `U(g)`, then this map and `toCyclic` are inverse to each
other: on `U(g)` by the dotted curls, on `A` because inverses are unique.

## Main definitions

* `Canon.TwoKacMoody.Brundan.fromCyclic`: the map on generators.
* `Canon.TwoKacMoody.Brundan.isoOfRespects`: the isomorphism, given the relations of `U(g)` in `A`.
-/

noncomputable section

namespace Canon

namespace TwoKacMoody.Brundan

open CategorifiedQuantumGroup SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing k]
  {D : CartanDatum I} {R : RootDatum D X} {P : KLRParameters D k} (C : BubbleParameters R P)

/-- The image of a generator of `U(g)` with the weight `x` to its right. -/
def fromImage (x : X) : CategorifiedQuantumGroup.Generator I → (qA R).DiagramAlgebra k
  | .dot (pos i) => (qA R).slice k [] (.dot i) []
  | .dot (neg i) => dotDownDiagram k R i
  | .crossUp i j => (qA R).slice k [] (.cross i j) []
  | .crossDown i j => crossDownDiagram k R i j
  | .cup (pos i) => cupLDiagram C i x
  | .cup (neg i) => (qA R).slice k [] (.unit i) []
  | .cap (pos i) => (qA R).slice k [] (.counit i) []
  | .cap (neg i) => capLDiagram C i x

lemma fromImage_mem (x : X) (g : CategorifiedQuantumGroup.Generator I) :
    fromImage C x g ∈ (qA R).homogeneousDiagrams k x g.source g.target (g.degree R x) := by
  cases g with
  | crossUp i j => exact slice_mem_homogeneous_degree [] _ [] rfl rfl rfl
  | crossDown i j =>
    refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
      (mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
        (slice_mem_homogeneous_degree [] (.unit j) [neg i, neg j] rfl rfl rfl)
        (slice_mem_homogeneous_degree [neg j] (.unit i) [pos j, neg i, neg j] rfl rfl rfl) rfl)
        (slice_mem_homogeneous_degree [neg j, neg i] (.cross i j) [neg i, neg j] rfl rfl rfl) rfl)
      (slice_mem_homogeneous_degree [neg j, neg i, pos j] (.counit i) [neg j] rfl rfl rfl) rfl)
      (slice_mem_homogeneous_degree [neg j, neg i] (.counit j) [] rfl rfl rfl) ?_
    simp [TwoKacMoody.Generator.degree, CategorifiedQuantumGroup.Generator.degree, R.coroot_root,
      D.a_self]
    linear_combination D.symmetrizable i j
  | dot s =>
    cases s with
    | pos i => exact slice_mem_homogeneous_degree [] _ [] rfl rfl rfl
    | neg i =>
      refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
        (slice_mem_homogeneous_degree [] (.unit i) [neg i] rfl rfl rfl)
        (slice_mem_homogeneous_degree [neg i] (.dot i) [neg i] rfl rfl rfl) rfl)
        (slice_mem_homogeneous_degree [neg i] (.counit i) [] rfl rfl rfl) ?_
      simp [TwoKacMoody.Generator.degree, CategorifiedQuantumGroup.Generator.degree,
        SignedIndex.index, R.coroot_root, D.a_self]
      ring
  | cup s =>
    cases s with
    | neg i =>
      refine slice_mem_homogeneous_degree [] _ [] rfl rfl ?_
      simp [TwoKacMoody.Generator.degree, CategorifiedQuantumGroup.Generator.degree,
        SignedIndex.index, SignedIndex.sign]
    | pos i =>
      show cupLDiagram C i x ∈ _
      unfold cupLDiagram
      split_ifs with h <;> refine Submodule.smul_mem _ _ ?_
      · refine slice_mem_homogeneous_degree [] _ [] rfl rfl ?_
        simp [TwoKacMoody.Generator.degree, CategorifiedQuantumGroup.Generator.degree,
          SignedIndex.index, SignedIndex.sign]
        left
        omega
      · refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
          (slice_mem_homogeneous_degree [] (.unit i) [] rfl rfl rfl)
          (pow_mem_homogeneousDiagrams_nsmul (dotAt_mem_homogeneous [neg i] i [] rfl) _) rfl)
          (crossInv_mem_homogeneous x i i) ?_
        simp [TwoKacMoody.Generator.degree, CategorifiedQuantumGroup.Generator.degree,
          SignedIndex.index, SignedIndex.sign]
        rw [max_eq_left (by omega)]
        ring
  | cap s =>
    cases s with
    | pos i =>
      refine slice_mem_homogeneous_degree [] _ [] rfl rfl ?_
      simp [TwoKacMoody.Generator.degree, CategorifiedQuantumGroup.Generator.degree,
        SignedIndex.index, SignedIndex.sign]
    | neg i =>
      show capLDiagram C i x ∈ _
      unfold capLDiagram
      split_ifs with h <;> refine Submodule.smul_mem _ _ ?_
      · refine slice_mem_homogeneous_degree [] _ [] rfl rfl ?_
        simp [TwoKacMoody.Generator.degree, CategorifiedQuantumGroup.Generator.degree,
          SignedIndex.index, SignedIndex.sign]
        left
        omega
      · refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
          (crossInv_mem_homogeneous x i i)
          (pow_mem_homogeneousDiagrams_nsmul (dotAt_mem_homogeneous [] i [neg i] rfl) _) rfl)
          (slice_mem_homogeneous_degree [] (.counit i) [] rfl rfl rfl) ?_
        simp [TwoKacMoody.Generator.degree, CategorifiedQuantumGroup.Generator.degree,
          SignedIndex.index, SignedIndex.sign]
        rw [max_eq_left (by omega)]
        ring

/-- The map from `U(g)` to Rouquier's graded algebra `A` on generators. -/
def fromCyclic : GeneratorMap (cyclicPresentation C) (A R P) where
  pathWeight_eq x := (R.toGeneralized_seqWeight x).symm
  map := fromImage C
  map_mem := fromImage_mem C

/-- The map on combinations of diagrams. -/
def fromCyclicDiagrams (x : X) :
    (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k →ₐ[k] (qA R).DiagramAlgebra k :=
  (fromCyclic C).onDiagrams x

lemma fromCyclic_slice (x : X) (l : SignedSequence I) (g : CategorifiedQuantumGroup.Generator I)
    (r : SignedSequence I) :
    fromCyclicDiagrams C x ((CategorifiedQuantumGroup.quiver R).slice k l g r) =
      (qA R).whisker k l r (fromImage C (x + R.seqWeight r) g) :=
  (fromCyclic C).onDiagrams_slice x l g r

/-! ### On the generators of `U(g)` -/

lemma mul_mul_neg_of_eq {A : Type*} [Ring A] {e a b y : A} (h : e * (a * b) = y) :
    e * (a * -b) = -y := by
  rw [mul_neg, mul_neg, h]

lemma mul_neg_mul_of_eq {A : Type*} [Ring A] {e a b y : A} (h : e * (a * b) = y) :
    e * (-a * b) = -y := by
  rw [neg_mul, mul_neg, h]

lemma inv_smul_neg_neg_smul {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M] (c : Kˣ)
    (v : M) : ((c⁻¹ : Kˣ) : K) • -((-(c : K)) • v) = v := by
  simp [smul_smul]

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- A cup and enough dots meet the crossing in the other cup. -/
lemma cupN_pow_sideFE (x : X) (i : I) (h : R.coroot i x ≤ 0) :
    sl C x [] (.cup (neg i)) [] * sl C x [neg i] (.dot (pos i)) [] ^ (-R.coroot i x).toNat *
      (sl C x [neg i, pos i] (.cup (pos i)) [] * sl C x [neg i] (.crossUp i i) [neg i] *
        sl C x [] (.cap (neg i)) [pos i, neg i]) =
      ((C.c x i)⁻¹ : kˣ).1 • sl C x [] (.cup (pos i)) [] := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, -R.coroot i x = N :=
    ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  rw [show (-R.coroot i x).toNat = N by omega]
  cases N with
  | zero =>
    have h' := toU_relation C (u := []) (v := [neg i]) (lam := x)
      (w := x + R.seqWeight [neg i]) rfl (CyclicRelation.curlLeft _ i)
    rw [show x + R.seqWeight [neg i] + R.root i = x by simp [RootDatum.seqWeight], show (R.coroot i x + 1).toNat = 1 by omega,
      show (R.coroot i x).toNat = 0 by omega, Finset.sum_range_one, pow_zero, one_mul,
      scaledCounterclockwiseBubble, if_neg (by omega), fakeScaledCounterclockwiseBubble] at h'
    simp only [map_mul, map_smul, map_one, whisker_slice, toU_slice, mul_smul_comm, mul_one,
      List.append_nil, List.nil_append, List.cons_append] at h'
    have e : idU C x [pos i, neg i] * sl C x [] (.cup (neg i)) [pos i, neg i] =
        sl C x [] (.cup (neg i)) [pos i, neg i] := idU_mul_sl C _ _ _ rfl
    rw [← mul_assoc, ← mul_assoc, e] at h'
    have s : sl C x [] (.cup (neg i)) [] * sl C x [neg i, pos i] (.cup (pos i)) [] =
        sl C x [] (.cup (pos i)) [] * sl C x [] (.cup (neg i)) [pos i, neg i] :=
      sl_swap C [] rfl rfl rfl rfl
    rw [pow_zero, mul_one, ← mul_assoc, ← mul_assoc, s, mul_assoc, mul_assoc,
      ← mul_assoc (sl C x [] (.cup (neg i)) [pos i, neg i]), h', mul_smul_comm,
      sl_mul_idU C [] _ [] (x := [pos i, neg i]) rfl]
  | succ m =>
    have h0 := cupN_dots_sideFE C (lam := x) (i := i) (m := m) (by omega)
    have hc : idU C x [] * toU C x (counterclockwiseCircle k R i m) =
        ((C.c x i)⁻¹ : kˣ).1 • idU C x [] := by
      have h' := toU_relation C (u := []) (v := []) (lam := x) (by simp)
        (CyclicRelation.counterclockwiseDegreeZero x i (by omega))
      simp only [whisker_nil_nil, map_smul, map_one, List.append_nil, mul_smul_comm, mul_one] at h'
      rwa [show (-R.coroot i x - 1).toNat = m by omega] at h'
    rw [idU_mul_counterclockwiseCircle] at hc
    have hd := sideFE_dot C (lam := x) i
    rw [eq_sub_iff_add_eq] at hd
    rw [pow_succ, ← mul_assoc _ _ (sl C x [neg i] (.dot (pos i)) []), mul_assoc _
      (sl C x [neg i] (.dot (pos i)) []), ← hd, mul_add, ← mul_assoc _ _
      (sl C x [] (.dot (pos i)) [neg i]), h0, zero_mul, zero_add, ← mul_assoc, hc,
      smul_mul_assoc, idU_mul_sl C [] _ [] (x := []) rfl]

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The crossing meets enough dots and a cap in the other cap. -/
lemma sideFE_pow_capP (x : X) (i : I) (h : 0 ≤ R.coroot i x) :
    sl C x [neg i, pos i] (.cup (pos i)) [] * sl C x [neg i] (.crossUp i i) [neg i] *
        sl C x [] (.cap (neg i)) [pos i, neg i] *
        sl C x [] (.dot (pos i)) [neg i] ^ (R.coroot i x).toNat *
      sl C x [] (.cap (pos i)) [] = (-(C.c x i : k)) • sl C x [] (.cap (neg i)) [] := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, R.coroot i x = N := ⟨_, (Int.toNat_of_nonneg h).symm⟩
  rw [show (R.coroot i x).toNat = N by omega]
  cases N with
  | zero =>
    have h' := toU_relation C (u := [neg i]) (v := []) (lam := x) (by simp)
      (CyclicRelation.curlRight x i)
    rw [show (1 - R.coroot i x).toNat = 1 by omega, show (-R.coroot i x).toNat = 0 by omega,
      Finset.sum_range_one, pow_zero, one_mul, scaledClockwiseBubble, if_neg (by omega),
      fakeScaledClockwiseBubble] at h'
    simp only [map_mul, map_smul, map_one, whisker_slice, toU_slice, ← neg_smul,
      mul_smul_comm, mul_one, List.append_nil, List.nil_append, List.cons_append] at h'
    have e : idU C x [neg i, pos i] * sl C x [neg i, pos i] (.cup (pos i)) [] =
        sl C x [neg i, pos i] (.cup (pos i)) [] := idU_mul_sl C _ _ _ rfl
    rw [← mul_assoc, ← mul_assoc, e] at h'
    have s : sl C x [] (.cap (neg i)) [pos i, neg i] * sl C x [] (.cap (pos i)) [] =
        sl C x [neg i, pos i] (.cap (pos i)) [] * sl C x [] (.cap (neg i)) [] :=
      sl_swap C [] rfl rfl rfl rfl
    rw [pow_zero, mul_one, mul_assoc _ (sl C x [] (.cap (neg i)) [pos i, neg i]), s, ← mul_assoc,
      h', smul_mul_assoc, idU_mul_sl C [] _ [] (x := [neg i, pos i]) rfl]
  | succ m =>
    have h0 := sideFE_dots_capP C (lam := x) (i := i) (m := m) (by omega)
    have hc : idU C x [] * toU C x (clockwiseCircle k R i m) =
        (C.c x i : k) • idU C x [] := by
      have h' := toU_relation C (u := []) (v := []) (lam := x) (by simp)
        (CyclicRelation.clockwiseDegreeZero x i (by omega))
      simp only [whisker_nil_nil, map_smul, map_one, List.append_nil, mul_smul_comm, mul_one] at h'
      rwa [show (R.coroot i x - 1).toNat = m by omega] at h'
    rw [idU_mul_clockwiseCircle] at hc
    rw [pow_succ', ← mul_assoc _ (sl C x [] (.dot (pos i)) [neg i]), sideFE_dot, sub_mul, sub_mul,
      mul_assoc (sl C x [neg i] (.dot (pos i)) []) _ _,
      mul_assoc (sl C x [neg i] (.dot (pos i)) []) _ _, h0, mul_zero, zero_sub,
      mul_assoc (sl C x [] (.cap (neg i)) []) _ _, mul_assoc (sl C x [] (.cap (neg i)) []) _ _,
      hc, mul_smul_comm, sl_mul_idU C [] _ [] (x := []) rfl]
    exact (neg_smul _ _).symm

lemma toCyclic_cupL (x : X) (i : I) :
    idU C x [] * toU C x (toCyclicDiagrams C x (cupLDiagram C i x)) =
      sl C x [] (.cup (pos i)) [] := by
  unfold cupLDiagram
  split_ifs with h <;>
    simp only [map_smul, map_mul, map_pow, qA, toCyclic_slice, cyclicImage,
      RootDatum.seqWeight_nil, add_zero, whisker_nil_nil, whisker_slice, List.append_nil,
        toU_slice, if_pos]
  · rw [show (R.coroot i x).toNat - (R.coroot i x - 1).toNat = 1 by omega, Finset.sum_range_one,
      show (R.coroot i x).toNat - 1 - (R.coroot i x - 1).toNat - 0 = 0 by omega,
      scaledCounterclockwiseBubble, if_neg (by omega), fakeScaledCounterclockwiseBubble, pow_zero,
      mul_one, smul_mul_assoc, one_mul, map_smul, toU_slice, smul_smul, Units.mul_inv, one_smul,
      idU_mul_sl C [] _ [] (x := []) rfl]
  · have h1 := cupN_pow_sideFE C x i (by omega)
    simp only [crossFE, map_mul, map_neg, toU_slice, mul_smul_comm]
    rw [mul_mul_neg_of_eq (y := ((C.c x i)⁻¹ : kˣ).1 • sl C x [] (.cup (pos i)) [])]
    · refine (neg_smul _ _).trans ((congrArg _ (smul_neg _ _)).trans ((neg_neg _).trans ?_))
      rw [smul_smul, Units.mul_inv, one_smul]
    · rw [← h1]
      simp only [← mul_assoc]
      rw [idU_mul_sl C [] (.cup (neg i)) [] (x := []) rfl]

lemma toCyclic_capL (x : X) (i : I) :
    idU C x [neg i, pos i] * toU C x (toCyclicDiagrams C x (capLDiagram C i x)) =
      sl C x [] (.cap (neg i)) [] := by
  unfold capLDiagram
  split_ifs with h <;>
    simp only [map_smul, map_mul, map_pow, qA, toCyclic_slice, cyclicImage,
      RootDatum.seqWeight_nil, add_zero, whisker_nil_nil, whisker_slice, List.append_nil,
      toU_slice, if_pos]
  · rw [show (-R.coroot i x).toNat - (-R.coroot i x - 1).toNat = 1 by omega, Finset.sum_range_one,
      show (-R.coroot i x).toNat - 1 - (-R.coroot i x - 1).toNat - 0 = 0 by omega,
      scaledClockwiseBubble, if_neg (by omega), fakeScaledClockwiseBubble]
    simp only [pow_zero, one_mul, mul_smul_comm, mul_one, map_smul, toU_slice, smul_smul,
      Units.inv_mul, one_smul]
    rw [idU_mul_sl C [] _ [] (x := [neg i, pos i]) rfl]
  · have h1 := sideFE_pow_capP C x i (by omega)
    simp only [map_neg, mul_smul_comm, mul_assoc, List.nil_append]
    rw [mul_neg_mul_of_eq (y := (-(C.c x i : k)) • sl C x [] (.cap (neg i)) [])]
    · exact inv_smul_neg_neg_smul _ _
    · rw [← h1, ← idU_mul_toU_crossFE]
      simp only [mul_assoc]

/-- `toCyclic` undoes `fromCyclic` on the generators of `U(g)`. -/
lemma congr_toCyclic_fromImage (x : X) (g : CategorifiedQuantumGroup.Generator I) :
    (cyclicPresentation C).Congr x g.source g.target (toCyclicDiagrams C x (fromImage C x g))
      ((CategorifiedQuantumGroup.quiver R).slice k [] g []) := by
  have hmem : ∀ g, toCyclicDiagrams C x (fromImage C x g) ∈
      (CategorifiedQuantumGroup.quiver R).diagrams k g.source g.target := fun g =>
    (toCyclic C).onDiagrams_mem (lam := x)
      (homogeneousDiagrams_le _ _ _ _ (fromImage_mem C x g))
  have heq : ∀ g : CategorifiedQuantumGroup.Generator I,
      idU C x g.source * toU C x (toCyclicDiagrams C x (fromImage C x g)) = sl C x [] g [] →
        (cyclicPresentation C).Congr x g.source g.target (toCyclicDiagrams C x (fromImage C x g))
          ((CategorifiedQuantumGroup.quiver R).slice k [] g []) := fun g hg => by
    refine (congr_iff_toArrows (S := cyclicPresentation C) (hmem g)
      (slice_mem_diagrams_of_eq _ _ _ (by simp) (by simp))).2 ?_
    show idU C x g.source * toU C x _ = idU C x g.source * toU C x _
    rw [hg, toU_slice, idU_mul_sl C [] g [] (x := g.source) (by simp)]
  cases g with
  | crossUp i j => simp [fromImage, qA, toCyclic_slice, cyclicImage, Congr.refl]
  | crossDown i j =>
    have e := Congr.of_relation_sub (S := cyclicPresentation C)
      (CyclicRelation.crossCyclicLeft (C := C) x i j).relation
    simpa [fromImage, crossDownDiagram, qA, toCyclic_slice, cyclicImage, whisker_slice,
      CategorifiedQuantumGroup.Generator.source, CategorifiedQuantumGroup.Generator.target] using e
  | dot s =>
    cases s with
    | pos i => simp [fromImage, qA, toCyclic_slice, cyclicImage, Congr.refl]
    | neg i =>
      have e := Congr.of_relation_sub (S := cyclicPresentation C)
        (CyclicRelation.dotCyclicLeft (C := C) x i).relation
      simpa [fromImage, dotDownDiagram, qA, toCyclic_slice, cyclicImage, whisker_slice,
        CategorifiedQuantumGroup.dotAt, CategorifiedQuantumGroup.Generator.source,
        CategorifiedQuantumGroup.Generator.target] using e
  | cup s =>
    cases s with
    | pos i => exact heq (.cup (pos i)) (toCyclic_cupL C x i)
    | neg i => simp [fromImage, qA, toCyclic_slice, cyclicImage, Congr.refl]
  | cap s =>
    cases s with
    | pos i => simp [fromImage, qA, toCyclic_slice, cyclicImage, Congr.refl]
    | neg i => exact heq (.cap (neg i)) (toCyclic_capL C x i)

/-! ### On the generators of `A` -/

/-- A combination of diagrams starting at `s`, as a 2-arrow. -/
abbrev ar (x : X) (s : SignedSequence I) :
    (qA R).DiagramAlgebra k →ₗ[k] (A R P).Arrows x :=
  (A R P).localArrow x [] [] s

/-- The composite of the two maps on the diagrams of `A`. -/
def roundTrip (x : X) : (qA R).DiagramAlgebra k →ₐ[k] (qA R).DiagramAlgebra k :=
  (fromCyclicDiagrams C x).comp (toCyclicDiagrams C x)

lemma roundTrip_mem {x : X} {s t : SignedSequence I} {a : (qA R).DiagramAlgebra k}
    (ha : a ∈ (qA R).diagrams k s t) : roundTrip C x a ∈ (qA R).diagrams k s t :=
  (fromCyclic C).onDiagrams_mem ((toCyclic C).onDiagrams_mem ha)

lemma roundTrip_dot (x : X) (l : SignedSequence I) (i : I) (r : SignedSequence I) :
    roundTrip C x (dotAt k R.toGeneralized (Generator.degree R) l i r) =
      dotAt k R.toGeneralized (Generator.degree R) l i r := by
  rw [roundTrip, AlgHom.comp_apply, toCyclic_dot, CategorifiedQuantumGroup.dotAt,
    fromCyclic_slice]
  simp [fromImage, qA, whisker_slice, dotAt]

lemma roundTrip_sigma (x : X) (i j : I) :
    roundTrip C x (sigma k R.toGeneralized (Generator.degree R) i j) =
      sigma k R.toGeneralized (Generator.degree R) i j := by
  rw [roundTrip, AlgHom.comp_apply, toCyclic_sigma, crossEF, map_mul, map_mul, fromCyclic_slice,
    fromCyclic_slice, fromCyclic_slice]
  simp [fromImage, qA, whisker_slice, sigma]

lemma roundTrip_dottedCounit (x : X) (i : I) (m : ℕ) :
    roundTrip C x (dottedCounit k R.toGeneralized (Generator.degree R) i m) =
      dottedCounit k R.toGeneralized (Generator.degree R) i m := by
  rw [roundTrip, AlgHom.comp_apply, toCyclic_dottedCounit, map_mul, map_pow,
    CategorifiedQuantumGroup.dotAt, fromCyclic_slice, fromCyclic_slice]
  simp [fromImage, qA, whisker_slice, dottedCounit, dotAt]

lemma roundTrip_dottedUnit (x : X) (i : I) (m : ℕ) :
    roundTrip C x (dottedUnit k R.toGeneralized (Generator.degree R) i m) =
      dottedUnit k R.toGeneralized (Generator.degree R) i m := by
  rw [roundTrip, AlgHom.comp_apply, toCyclic_dottedUnit, map_mul, map_pow,
    CategorifiedQuantumGroup.dotAt, fromCyclic_slice, fromCyclic_slice]
  simp [fromImage, qA, whisker_slice, dottedUnit, dotAt]

lemma ar_mul {x : X} {s t : SignedSequence I} {a : (qA R).DiagramAlgebra k}
    (ha : a ∈ (qA R).diagrams k s t) (b : (qA R).DiagramAlgebra k) :
    ar (P := P) x s (a * b) = ar x s a * ar x t b :=
  (localArrow_mul (S := A R P) [] [] ha b).symm

lemma ar_relation {x : X} {s t : SignedSequence I} {r : (qA R).DiagramAlgebra k}
    (h : Relation R.toGeneralized (Generator.degree R) P.Q x s t r) :
    ar (P := P) x s r = 0 :=
  localArrow_eq_zero (S := A R P) [] (v := [])
    (by simpa using Congr.of_relation (S := A R P) h) h.mem_diagrams

variable {C} in
lemma ar_roundTrip_relation (hG : (fromCyclic C).Respects) {x : X} {s t : SignedSequence I}
    {r : (qA R).DiagramAlgebra k}
    (h : Relation R.toGeneralized (Generator.degree R) P.Q x s t r) :
    ar (P := P) x s (roundTrip C x r) = 0 :=
  localArrow_eq_zero (S := A R P) [] (v := [])
    (by simpa [roundTrip, toCyclicDiagrams, fromCyclicDiagrams] using
      hG.relations ((respects_toCyclic C).relations
        (Congr.of_relation (S := TwoKacMoody.presentation R.toGeneralized
          (Generator.degree R) P.Q) h)))
    (roundTrip_mem C h.mem_diagrams)

/-- A second left inverse of a column with a two-sided inverse is the inverse. -/
lemma eq_of_leftInverse {B : Type*} [Ring B] {ι : Type*} (s : Finset ι) {σ σ' a e₁ e₂ : B}
    {d c : ι → B} (h₁ : σ * σ' + ∑ m ∈ s, d m * c m = e₁) (ha : a * e₁ = a) (haσ : a * σ = e₂)
    (hσ' : e₂ * σ' = σ') (had : ∀ m ∈ s, a * d m = 0) : a = σ' := by
  rw [← ha, ← h₁, mul_add, ← mul_assoc, haσ, hσ', Finset.mul_sum,
    Finset.sum_eq_zero fun m hm => by rw [← mul_assoc, had m hm, zero_mul], add_zero]

/-- A second right inverse of a row with a two-sided inverse is the inverse. -/
lemma eq_of_rightInverse {B : Type*} [Ring B] {ι : Type*} (s : Finset ι) {σ σ' a e₁ e₂ : B}
    {d c : ι → B} (h₁ : σ' * σ + ∑ m ∈ s, c m * d m = e₁) (ha : e₁ * a = a) (haσ : σ * a = e₂)
    (hσ' : σ' * e₂ = σ') (had : ∀ m ∈ s, d m * a = 0) : a = σ' := by
  rw [← ha, ← h₁, add_mul, mul_assoc, haσ, hσ', Finset.sum_mul,
    Finset.sum_eq_zero fun m hm => by rw [mul_assoc, had m hm, mul_zero], add_zero]

/-- A second solution of the equations of an entry of an inverse row is that entry. -/
lemma eq_of_leftInverse_entry {B : Type*} [Ring B] {σ σ' a e₁ e₀ : B} {n m : ℕ} {d c : ℕ → B}
    (h₁ : σ * σ' + ∑ l ∈ Finset.range n, d l * c l = e₁) (ha : a * e₁ = a) (haσ : a * σ = 0)
    (hm : m < n) (had : ∀ l < n, a * d l = if m = l then e₀ else 0) (hc : e₀ * c m = c m) :
    a = c m := by
  rw [← ha, ← h₁, mul_add, ← mul_assoc, haσ, zero_mul, zero_add, Finset.mul_sum,
    Finset.sum_eq_single m, ← mul_assoc, had m hm, if_pos rfl, hc]
  · intro l hl hlm
    rw [← mul_assoc, had l (Finset.mem_range.1 hl), if_neg (Ne.symm hlm), zero_mul]
  · exact fun h => absurd (Finset.mem_range.2 hm) h

/-- A second solution of the equations of an entry of an inverse column is that entry. -/
lemma eq_of_rightInverse_entry {B : Type*} [Ring B] {σ σ' a e₁ e₀ : B} {n m : ℕ} {d c : ℕ → B}
    (h₁ : σ' * σ + ∑ l ∈ Finset.range n, c l * d l = e₁) (ha : e₁ * a = a) (haσ : σ * a = 0)
    (hm : m < n) (had : ∀ l < n, d l * a = if l = m then e₀ else 0) (hc : c m * e₀ = c m) :
    a = c m := by
  rw [← ha, ← h₁, add_mul, mul_assoc, haσ, mul_zero, zero_add, Finset.sum_mul,
    Finset.sum_eq_single m, mul_assoc, had m hm, if_pos rfl, hc]
  · intro l hl hlm
    rw [mul_assoc, had l (Finset.mem_range.1 hl), if_neg hlm, mul_zero]
  · exact fun h => absurd (Finset.mem_range.2 hm) h

lemma dottedCounit_mem (i : I) (m : ℕ) :
    dottedCounit k R.toGeneralized (Generator.degree R) i m ∈
      (qA R).diagrams k [pos i, neg i] [] :=
  homogeneousDiagrams_le _ _ _ _ (dottedCounit_mem_homogeneous (R := R) (0 : X) i m)

lemma dottedUnit_mem (i : I) (m : ℕ) :
    dottedUnit k R.toGeneralized (Generator.degree R) i m ∈
      (qA R).diagrams k [] [neg i, pos i] :=
  homogeneousDiagrams_le _ _ _ _ (dottedUnit_mem_homogeneous (R := R) (0 : X) i m)

lemma ar_mul_one {x : X} {s t : SignedSequence I} {a : (qA R).DiagramAlgebra k}
    (ha : a ∈ (qA R).diagrams k s t) : ar (P := P) x s a * ar x t 1 = ar x s a := by
  rw [← ar_mul ha, mul_one]

lemma ar_one_mul {x : X} {s : SignedSequence I} (a : (qA R).DiagramAlgebra k) :
    ar (P := P) x s 1 * ar x s a = ar x s a := by
  rw [← ar_mul (one_mem_diagrams s), one_mul]

variable {C}

/-- The two maps fix each entry of the inverse comparisons. -/
lemma ar_roundTrip_inverse (hG : (fromCyclic C).Respects) (x : X) (g : Generator I) :
    ar (P := P) x g.source (roundTrip C x ((qA R).slice k [] g [])) =
      ar x g.source ((qA R).slice k [] g []) := by
  have hmem := roundTrip_mem C (x := x) (slice_mem (R := R) (k := k) g)
  cases g with
  | dot i => rw [← dotAt, roundTrip_dot]
  | cross i j =>
    simp [roundTrip, qA, toCyclic_slice, cyclicImage, fromCyclic_slice, fromImage]
  | unit i =>
    simp [roundTrip, qA, toCyclic_slice, cyclicImage, fromCyclic_slice, fromImage]
  | counit i =>
    simp [roundTrip, qA, toCyclic_slice, cyclicImage, fromCyclic_slice, fromImage]
  | crossInv i j =>
    rcases eq_or_ne i j with rfl | hij
    · rcases le_or_gt 0 (R.coroot i x) with hn | hn
      · have h₁ := ar_relation (P := P) (Relation.rhoInv (R := R.toGeneralized)
          (deg := Generator.degree R) (Q := P.Q) x i)
        have h₂ := ar_roundTrip_relation hG (Relation.invRho x i)
        rw [toGeneralized_coroot, show (-R.coroot i x).toNat = 0 by omega, Finset.sum_range_zero,
          add_zero, map_sub, map_sub, map_one, sub_eq_zero, map_mul, roundTrip_sigma,
          ar_mul (s := [neg i, pos i]) (t := [pos i, neg i]) hmem] at h₂
        rw [toGeneralized_coroot, map_sub, sub_eq_zero, map_add, map_sum] at h₁
        rw [ar_mul (sigma_mem i i), Finset.sum_congr rfl fun m _ =>
          ar_mul (dottedCounit_mem i m) _] at h₁
        refine eq_of_leftInverse _ h₁ (ar_mul_one hmem) h₂ (ar_one_mul _) fun m hm => ?_
        have h₃ := ar_roundTrip_relation hG (Relation.crossInvDottedCounit x i m (by
          rw [toGeneralized_coroot]
          have := Finset.mem_range.1 hm
          omega))
        rwa [map_mul, roundTrip_dottedCounit,
          ar_mul (s := [neg i, pos i]) (t := [pos i, neg i]) hmem] at h₃
      · have h₁ := ar_relation (P := P) (Relation.invRho (R := R.toGeneralized)
          (deg := Generator.degree R) (Q := P.Q) x i)
        have h₂ := ar_roundTrip_relation hG (Relation.rhoInv x i)
        rw [toGeneralized_coroot, show (R.coroot i x).toNat = 0 by omega, Finset.sum_range_zero,
          add_zero, map_sub, map_sub, map_one, sub_eq_zero, map_mul, roundTrip_sigma,
          ar_mul (sigma_mem i i)] at h₂
        rw [toGeneralized_coroot, map_sub, sub_eq_zero, map_add, map_sum] at h₁
        rw [ar_mul (s := [neg i, pos i]) (t := [pos i, neg i])
            (slice_mem (R := R) (Generator.crossInv i i)), Finset.sum_congr rfl fun m _ =>
          ar_mul (s := [neg i, pos i]) (t := []) (slice_mem (R := R) (Generator.capInv i m)) _]
            at h₁
        refine eq_of_rightInverse _ h₁ (ar_one_mul _) h₂
          (ar_mul_one (slice_mem (R := R) (Generator.crossInv i i))) fun m hm => ?_
        have h₃ := ar_roundTrip_relation hG (Relation.dottedUnitCrossInv x i m (by
          rw [toGeneralized_coroot]
          have := Finset.mem_range.1 hm
          omega))
        rwa [map_mul, roundTrip_dottedUnit, ar_mul (dottedUnit_mem i m)] at h₃
    · have h₁ := ar_relation (P := P) (Relation.sigmaInv (R := R.toGeneralized)
        (deg := Generator.degree R) (Q := P.Q) x hij)
      have h₂ := ar_roundTrip_relation hG (Relation.invSigma x hij)
      rw [map_sub, map_sub, map_one, sub_eq_zero, map_mul, roundTrip_sigma,
        ar_mul (s := [neg j, pos i]) (t := [pos i, neg j]) hmem] at h₂
      rw [map_sub, sub_eq_zero, ar_mul (sigma_mem i j)] at h₁
      refine eq_of_leftInverse (∅ : Finset ℕ) (d := 0) (c := 0)
        (by rw [Finset.sum_empty, add_zero]; exact h₁)
        (ar_mul_one hmem) h₂ (ar_one_mul _) (by simp)
  | cupInv i m =>
    by_cases hm : (m : ℤ) < R.coroot i x
    · have h₁ := ar_relation (P := P) (Relation.rhoInv (R := R.toGeneralized)
        (deg := Generator.degree R) (Q := P.Q) x i)
      rw [toGeneralized_coroot, map_sub, sub_eq_zero, map_add, map_sum,
        ar_mul (sigma_mem i i), Finset.sum_congr rfl fun m _ =>
          ar_mul (dottedCounit_mem i m) _] at h₁
      have h₂ := ar_roundTrip_relation hG (Relation.cupInvSigma x i m hm)
      rw [map_mul, roundTrip_sigma, ar_mul (s := []) (t := [pos i, neg i]) hmem] at h₂
      refine eq_of_leftInverse_entry (e₀ := ar x [] 1) h₁ (ar_mul_one hmem) h₂ (by omega)
        (fun l hl => ?_) (ar_one_mul _)
      have h₃ := ar_roundTrip_relation hG (Relation.cupInvDottedCounit x i m l hm (by
        rw [toGeneralized_coroot]
        omega))
      rw [map_sub, map_sub, map_mul, roundTrip_dottedCounit,
        ar_mul (s := []) (t := [pos i, neg i]) hmem, sub_eq_zero] at h₃
      refine h₃.trans ?_
      split_ifs <;> simp
    · have h₁ := ar_relation (P := P) (Relation.cupInvOutside (R := R.toGeneralized)
        (deg := Generator.degree R) (Q := P.Q) x i m (by rw [toGeneralized_coroot]; omega))
      have h₂ := ar_roundTrip_relation hG (Relation.cupInvOutside x i m (by
        rw [toGeneralized_coroot]
        omega))
      exact h₂.trans h₁.symm
  | capInv i m =>
    by_cases hm : (m : ℤ) < -R.coroot i x
    · have h₁ := ar_relation (P := P) (Relation.invRho (R := R.toGeneralized)
        (deg := Generator.degree R) (Q := P.Q) x i)
      rw [toGeneralized_coroot, map_sub, sub_eq_zero, map_add, map_sum,
        ar_mul (s := [neg i, pos i]) (t := [pos i, neg i])
          (slice_mem (R := R) (Generator.crossInv i i)), Finset.sum_congr rfl fun l _ =>
          ar_mul (s := [neg i, pos i]) (t := []) (slice_mem (R := R) (Generator.capInv i l)) _]
            at h₁
      have h₂ := ar_roundTrip_relation hG (Relation.sigmaCapInv x i m hm)
      rw [map_mul, roundTrip_sigma, ar_mul (sigma_mem i i)] at h₂
      refine eq_of_rightInverse_entry (e₀ := ar x [] 1) h₁ (ar_one_mul _) h₂ (by omega)
        (fun l hl => ?_)
        (ar_mul_one (slice_mem (R := R) (Generator.capInv i m)))
      have h₃ := ar_roundTrip_relation hG (Relation.dottedUnitCapInv x i l m (by
        rw [toGeneralized_coroot]
        omega) hm)
      rw [map_sub, map_sub, map_mul, roundTrip_dottedUnit, ar_mul (dottedUnit_mem i l),
        sub_eq_zero] at h₃
      refine h₃.trans ?_
      split_ifs <;> simp
    · have h₁ := ar_relation (P := P) (Relation.capInvOutside (R := R.toGeneralized)
        (deg := Generator.degree R) (Q := P.Q) x i m (by rw [toGeneralized_coroot]; omega))
      have h₂ := ar_roundTrip_relation hG (Relation.capInvOutside x i m (by
        rw [toGeneralized_coroot]
        omega))
      exact h₂.trans h₁.symm

/-- `fromCyclic` undoes `toCyclic` on the generators of `A`. -/
lemma congr_fromCyclic_cyclicImage (hG : (fromCyclic C).Respects) (x : X) (g : Generator I) :
    (A R P).Congr x g.source g.target (fromCyclicDiagrams C x (cyclicImage C x g))
      ((qA R).slice k [] g []) := by
  have hg : roundTrip C x ((qA R).slice k [] g []) =
      fromCyclicDiagrams C x (cyclicImage C x g) := by
    simp [roundTrip, qA, toCyclic_slice]
  rw [← hg]
  refine (congr_iff_toArrows (S := A R P) (roundTrip_mem C (slice_mem g)) (slice_mem g)).2 ?_
  have h := ar_roundTrip_inverse hG x g
  rw [localArrow_apply, localArrow_apply, whisker_nil_nil, whisker_nil_nil, List.nil_append,
    List.append_nil] at h
  exact h

/-- The isomorphism of the two 2-categories, given that the relations of `U(g)` hold in `A`. -/
def isoOfRespects (hG : (fromCyclic C).Respects) :
    TwoPresentation.Iso (gradedTwoKacMoody R P) (cyclicPresentation C) :=
  GeneratorMap.toIso (respects_toCyclic C) hG (congr_fromCyclic_cyclicImage hG)
    (congr_toCyclic_fromImage C)

lemma isoOfRespects_generatorHom (hG : (fromCyclic C).Respects) (lam : X) (g : Generator I) :
    (isoOfRespects hG).hom lam _ _ _ ((gradedTwoKacMoody R P).generatorHom lam g) =
      Submodule.Quotient.mk ⟨cyclicImage C lam g, cyclicImage_mem C lam g⟩ :=
  GeneratorMap.onHom_generatorHom (respects_toCyclic C) lam g

end TwoKacMoody.Brundan

end Canon

end
