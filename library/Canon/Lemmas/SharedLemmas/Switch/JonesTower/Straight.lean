/-
The relative commutant of the second level: tangles with straight first string.
-/
import Canon.Lemmas.SharedLemmas.Switch.JonesTower.Identify
import Canon.Lemmas.PlanarAlgebra.ThroughString

/-!
# The relative commutants of the second level

Under the identification of the relative commutants of level `0` with the levels of the planar
algebra, the relative commutant of level `1` in level `i` corresponds to the span of the
tangles with straight first string: an element that commutes with the box `[cap 1]` of level
`1` is `δ⁻¹` times its image under closing the first string behind a new one, and a tangle with
straight first string splits into a closed network and a tangle on the right of the string,
which commutes with the boxes of level `1`.
-/

open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace SharedLemmas

open PlanarAlgebraB PlanarAlgebraB.GJS

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}
  [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {vec : V L →ₗ[ℂ] K} {π : List (Slice L) → K →L[ℂ] K}

omit [∀ k, InvolutiveStar (L k)] in
/-- No slice of a list of slices moved one string to the right touches the first string. -/
private theorem passWord_map_shift_one (v : List (Slice L)) :
    Presentation.straight.passWord (v.map (Slice.shift 1)) 0 = some 0 := by
  induction v with
  | nil => rfl
  | cons g v ih =>
    have hg : Presentation.straight.pass (g.shift 1) 0 = some 0 := by
      unfold Presentation.straight.pass
      exact if_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 g.1))
    show (Presentation.straight.pass (g.shift 1) 0).bind
      (Presentation.straight.passWord (v.map (Slice.shift 1))) = some 0
    rw [hg]
    exact ih

omit [∀ k, InvolutiveStar (L k)] in
/-- The list of slices on the right of the first string that closes the first string of a
tangle on `i + 1` strings behind a new first string. -/
private theorem valid_capLeft_shaded {i : ℕ} {w : List (Slice L)}
    (hw : Valid false (i + 1) w (i + 1)) :
    Valid true i (Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0])) i := by
  refine ⟨Nat.zero_le i, Valid.append (b := i + 2) (hw.shift_left 1) ⟨?_, ?_⟩⟩
  · show 0 + 2 ≤ i + 2
    omega
  · show i + 2 - 2 + 0 = i
    omega

omit [∀ k, InvolutiveStar (L k)] in
/-- Closing the first string of a list of slices behind a new first string gives a list of
slices on the right of the first string. -/
private theorem capLeftL_wd_shift (w : List (Slice L)) :
    capLeftL (WordCalc.wd w : V L) = WordCalc.wd
      ((Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0])).map (Slice.shift 1)) := by
  rw [capLeftL, shiftL_wd, ← WordCalc.wd_append, ← WordCalc.wd_append, List.map_cons,
    List.map_append, map_shift_map_shift]
  rfl

omit [∀ k, InvolutiveStar (L k)] in
/-- Closing the first string of the zero combination gives zero. -/
private theorem capLeftL_zero : capLeftL (0 : V L) = 0 := by
  rw [capLeftL, map_zero, mul_zero, zero_mul]

omit [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- The value of a combination of tangles with the first string closed behind a new first
string lies in the span of the tangles with straight first string. -/
private theorem evL_capLeftL_mem_straight (Φ : Presentation ℂ L P incl) {i : ℕ} {a : V L}
    (ha : a ∈ Hom (i + 1) (i + 1)) : evL Φ (i + 1) (capLeftL a) ∈ Φ.straight 1 (i + 1) := by
  unfold Hom at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    have hv' := (valid_capLeft_shaded hw).shift_left 1
    rw [capLeftL_wd_shift, evL_wd, ev_of_valid Φ hv']
    refine Algebra.subset_adjoin ⟨_, hv', fun p hp => ?_, rfl⟩
    obtain rfl : p = 0 := by omega
    exact passWord_map_shift_one _
  | zero =>
    rw [capLeftL_zero, map_zero]
    exact zero_mem _
  | add x y hx hy ihx ihy =>
    rw [capLeftL_add, map_add]
    exact add_mem ihx ihy
  | smul c x hx ih =>
    rw [capLeftL_smul, map_smul]
    exact Subalgebra.smul_mem _ ih c

/-- The element of the zero combination is zero. -/
private theorem elt_zero (R : IsRep Φ vec π) (h : Std Φ δ) : R.elt h (0 : V L) = 0 := by
  have h0 := R.elt_smul h (k := 0) (0 : ℂ) (zero_mem (boxes (L := L) 0))
  rwa [zero_smul, zero_smul] at h0

/-- The image of the zero combination is zero. -/
private theorem rep_elt_zero (R : IsRep Φ vec π) (h : Std Φ δ) :
    (R.data h).rep (R.elt h (0 : V L)) = 0 := by
  rw [elt_zero R h]
  exact map_zero (R.data h).repHom

/-- The image of a combination of tangles on `k` strings only depends on its value in the
planar algebra. -/
private theorem elt_congr (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {a b : V L}
    (ha : a ∈ Hom k k) (hb : b ∈ Hom k k) (hab : evL Φ k a = evL Φ k b) :
    R.elt h a = R.elt h b := by
  have hsub : a - b ∈ Hom k k := Submodule.sub_mem _ ha hb
  have h0 : R.elt h (a - b) = 0 := (R.elt_eq_zero_iff h hsub).mpr (by rw [map_sub, hab, sub_self])
  have hadd := R.elt_add h (hom_le_boxes (Nat.le_refl k) hsub) (hom_le_boxes (Nat.le_refl k) hb)
  rw [sub_add_cancel, h0, zero_add] at hadd
  exact hadd

/-- An operator that commutes with the images of the boxes of level `k` commutes with the
images of their combinations. -/
private theorem comm_rep_elt_of_mem_boxes (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ}
    {z : (R.data h).Space →L[ℂ] (R.data h).Space}
    (hcomm : ∀ x : List (Slice L), IsAt k x →
      z * (R.data h).rep (R.elt h (WordCalc.wd x)) =
        (R.data h).rep (R.elt h (WordCalc.wd x)) * z) {u : V L} (hu : u ∈ boxes k) :
    z * (R.data h).rep (R.elt h u) = (R.data h).rep (R.elt h u) * z := by
  unfold boxes at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact hcomm w hw
  | zero =>
    rw [rep_elt_zero R h, mul_zero, zero_mul]
  | add x y hx hy ihx ihy =>
    rw [R.elt_add h hx hy, TracialData.rep_add, mul_add, add_mul, ihx, ihy]
  | smul c x hx ih =>
    rw [R.elt_smul h c hx, TracialData.rep_smul, mul_smul_comm, smul_mul_assoc, ih]

/-- An operator that commutes with the images of the boxes of level `1` commutes with the von
Neumann algebra of level `1`. -/
theorem mem_relativeCommutant_one_of_comm (R : IsRep Φ vec π) (h : Std Φ δ) {i : ℕ}
    {z : (R.data h).Space →L[ℂ] (R.data h).Space} (hz : z ∈ tow R h i)
    (hcomm : ∀ x : List (Slice L), IsAt 1 x →
      z * (R.data h).rep (R.elt h (WordCalc.wd x)) =
        (R.data h).rep (R.elt h (WordCalc.wd x)) * z) :
    z ∈ Subfactor.relativeCommutant (tow R h 1) (tow R h i) := by
  have key : ∀ g ∈ tow R h 1, g * z = z * g := by
    intro g hg
    have hg' : g ∈ (R.data h).subAlg (R.lev h 1) := hg
    refine (VonNeumannAlgebra.mem_bicommutant_iff.mp hg' z fun a ha => ?_).symm
    obtain ⟨b, hb, rfl⟩ := StarSubalgebra.mem_map.mp ha
    obtain ⟨u, hu, rfl⟩ := (R.mem_lev_iff h).mp hb
    exact (comm_rep_elt_of_mem_boxes R h hcomm hu).symm
  refine StarSubalgebra.mem_inf.mpr ⟨?_, hz⟩
  rw [StarSubalgebra.mem_centralizer_iff]
  exact fun g hg => ⟨key g hg, key _ (star_mem (s := tow R h 1) hg)⟩

/-- If the image of a combination of tangles on `i + 1` strings commutes with level `1`, then
closing its first string behind a new first string multiplies its value by `δ`. -/
theorem evL_capLeftL_of_mem (R : IsRep Φ vec π) (h : Std Φ δ) {i : ℕ} {a : V L}
    (ha : a ∈ Hom (i + 1) (i + 1))
    (hmem : (R.data h).rep (R.elt h a) ∈
      Subfactor.relativeCommutant (tow R h 1) (tow R h (i + 1))) :
    evL Φ (i + 1) (capLeftL a) = (δ : ℂ) • evL Φ (i + 1) a := by
  have hcap1 : IsAt (L := L) 1 [Slice.cap 1] := ⟨Nat.le_refl 1, rfl⟩
  have hcapv : Valid (L := L) false (i + 1) [Slice.cap 1] (2 + (i + 1)) :=
    ⟨Nat.le_add_left 1 i, Nat.add_comm (i + 1) 2⟩
  have hcupv : Valid (L := L) false (2 + (i + 1)) [Slice.cup 1] (i + 1) :=
    ⟨by show 1 + 2 ≤ 2 + (i + 1); omega, by show 2 + (i + 1) - 2 + 0 = i + 1; omega⟩
  have hcapb : (WordCalc.wd [Slice.cap 1] : V L) ∈ boxes 1 :=
    Submodule.subset_span ⟨_, hcap1, rfl⟩
  have hcapH : (WordCalc.wd [Slice.cap 1] : V L) ∈ Hom (i + 1) (2 + (i + 1)) := wd_mem_hom hcapv
  have hcupH : (WordCalc.wd [Slice.cup 1] : V L) ∈ Hom (2 + (i + 1)) (i + 1) := wd_mem_hom hcupv
  have hle : i + 1 ≤ 2 + (i + 1) := Nat.le_add_left _ _
  have hcapb' : (WordCalc.wd [Slice.cap 1] : V L) ∈ boxes (i + 1) := hom_le_boxes hle hcapH
  have hab : a ∈ boxes (i + 1) := hom_le_boxes (Nat.le_refl _) ha
  have hsa : shiftL 2 a ∈ Hom (2 + (i + 1)) (2 + (i + 1)) := shiftL_mem_hom even_two ha
  have h1 : (WordCalc.wd [Slice.cap 1] : V L) * shiftL 2 a ∈ Hom (i + 1) (2 + (i + 1)) :=
    mul_mem_hom hcapH hsa
  have h2 : a * (WordCalc.wd [Slice.cap 1] : V L) ∈ Hom (i + 1) (2 + (i + 1)) :=
    mul_mem_hom ha hcapH
  -- the image of `a` commutes with the image of the cap
  have hc1 : (R.data h).rep (R.elt h (WordCalc.wd [Slice.cap 1])) ∈ tow R h 1 :=
    TracialData.rep_mem_subAlg ((R.mem_lev_iff h).mpr ⟨_, hcapb, rfl⟩)
  have hc :=
    ((StarSubalgebra.mem_centralizer_iff ℂ).mp (StarSubalgebra.mem_inf.mp hmem).1 _ hc1).1
  rw [← TracialData.rep_mul, ← TracialData.rep_mul] at hc
  have hc' := congrArg Subtype.val (R.rep_injective h hc)
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul, R.coe_elt h hcapb', R.coe_elt h hab,
    R.piL_mul_right h hcapH ha, R.piL_mul_left h ha hcapb'] at hc'
  -- hence the two products have the same vector, and their difference is negligible
  have hv := DFunLike.congr_fun hc' (vec 1)
  rw [R.piL_vec_one (hom_le_boxes hle h1), R.piL_vec_one (hom_le_boxes hle h2)] at hv
  have hnull : (WordCalc.wd [Slice.cap 1] : V L) * shiftL 2 a - a * WordCalc.wd [Slice.cap 1] ∈
      Null Φ (i + 1) (2 + (i + 1)) :=
    R.null_of_vec_eq_zero h hle (Submodule.sub_mem _ h1 h2) (by rw [map_sub, hv, sub_self])
  have h0 := evL_eq_zero_of_null h (Null.mul_right h hnull hcupH)
  -- the loop on the right of the first string is the loop parameter
  have hloop : Valid (L := L) false (i + 1) ([] ++ [Slice.cap 1, Slice.cup 1] ++ []) (i + 1) :=
    hcapv.append hcupv
  have e : evL Φ (i + 1) (WordCalc.wd [Slice.cap 1] * WordCalc.wd [Slice.cup 1] : V L) =
      (δ : ℂ) • 1 := by
    rw [← WordCalc.wd_append, evL_wd]
    have hl := ev_loop Φ h hloop
    rw [List.nil_append, List.append_nil] at hl
    rw [List.singleton_append, hl, List.nil_append, ev_nil]
  rw [sub_mul, map_sub, sub_eq_zero, mul_assoc a, evL_mul Φ ha (mul_mem_hom hcapH hcupH), e,
    mul_smul_comm, mul_one] at h0
  exact h0

/-- The image of a list of slices on the right of the first string commutes with level `1`. -/
private theorem rep_shift_one_mem (R : IsRep Φ vec π) (h : Std Φ δ) {i : ℕ}
    {v : List (Slice L)} (hv : Valid true i v i) :
    (R.data h).rep (R.elt h (WordCalc.wd (v.map (Slice.shift 1)))) ∈
      Subfactor.relativeCommutant (tow R h 1) (tow R h (i + 1)) := by
  have hv' : Valid false (i + 1) (v.map (Slice.shift 1)) (i + 1) := hv.shift_left 1
  have hb : (WordCalc.wd (v.map (Slice.shift 1)) : V L) ∈ boxes (i + 1) :=
    hom_le_boxes (Nat.le_refl _) (wd_mem_hom hv')
  refine mem_relativeCommutant_one_of_comm R h
    (TracialData.rep_mem_subAlg ((R.mem_lev_iff h).mpr ⟨_, hb, rfl⟩)) fun x hx => ?_
  have hx' : IsAt (i + 1) x := hx.mono (Nat.le_add_left 1 i)
  have hxb : (WordCalc.wd x : V L) ∈ boxes (i + 1) := Submodule.subset_span ⟨x, hx', rfl⟩
  have hvAt : IsAt (i + 1) (v.map (Slice.shift 1)) := isAt_of_valid hv' (Nat.le_refl _)
  have hd : deg (v.map (Slice.shift 1)) = 0 := by rw [deg_of_valid hv', Nat.sub_self]
  have e1 : mulW 0 (v.map (Slice.shift 1)) x = v.map (Slice.shift 1) ++ x := by
    rw [mulW, hd, map_shift_zero]
    exact List.append_nil _
  have e2 : mulW 0 x (v.map (Slice.shift 1)) = x ++ v.map (Slice.shift (deg x + 1)) := by
    rw [mulW, map_shift_map_shift]
    exact List.append_nil _
  have hval : Valid false (i + 1) (v.map (Slice.shift 1) ++ x) (deg x + (i + 1)) :=
    hv'.append hx'
  have hdeg : deg (v.map (Slice.shift 1) ++ x) = deg x := by
    rw [deg_of_valid hval, Nat.add_sub_cancel]
  -- the two operators commute: their products have one term each, and the terms are isotopic
  have hpi : π (v.map (Slice.shift 1)) * π x = π x * π (v.map (Slice.shift 1)) := by
    rw [R.pi_mul h hvAt hx', R.pi_mul h hx' hvAt, hd, Nat.zero_min, Nat.min_zero,
      Finset.range_one, Finset.sum_singleton, Finset.sum_singleton, e1, e2]
    refine R.pi_isotopic h (isAt_of_valid hval (Nat.le_add_left _ _)) ?_
    rw [hdeg]
    exact isotopic_one_comm hv hx
  rw [← TracialData.rep_mul, ← TracialData.rep_mul]
  congr 1
  apply Subtype.ext
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul, R.coe_elt h hb, R.coe_elt h hxb, piL_wd, piL_wd,
    hpi]

/-- The image of a combination of tangles on `i + 1` strings with its first string closed
behind a new first string commutes with level `1`. -/
theorem rep_capLeftL_mem (R : IsRep Φ vec π) (h : Std Φ δ) {i : ℕ} {a : V L}
    (ha : a ∈ Hom (i + 1) (i + 1)) :
    (R.data h).rep (R.elt h (capLeftL a)) ∈
      Subfactor.relativeCommutant (tow R h 1) (tow R h (i + 1)) := by
  unfold Hom at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [capLeftL_wd_shift]
    exact rep_shift_one_mem R h (valid_capLeft_shaded hw)
  | zero =>
    rw [capLeftL_zero, rep_elt_zero R h]
    exact zero_mem _
  | add x y hx hy ihx ihy =>
    rw [capLeftL_add, R.elt_add h (hom_le_boxes (Nat.le_refl _) (capLeftL_mem_hom hx))
      (hom_le_boxes (Nat.le_refl _) (capLeftL_mem_hom hy)), TracialData.rep_add]
    exact add_mem ihx ihy
  | smul c x hx ih =>
    rw [capLeftL_smul, R.elt_smul h c (hom_le_boxes (Nat.le_refl _) (capLeftL_mem_hom hx)),
      TracialData.rep_smul]
    exact Subalgebra.smul_mem _ ih c

/-- The image of a tangle with straight first string commutes with level `1`. -/
theorem rep_mem_of_straight (R : IsRep Φ vec π) (h : Std Φ δ) {i : ℕ} {w : List (Slice L)}
    (hw : Valid false (i + 1) w (i + 1))
    (hs : Presentation.straight.passWord w 0 = some 0) :
    (R.data h).rep (R.elt h (WordCalc.wd w)) ∈
      Subfactor.relativeCommutant (tow R h 1) (tow R h (i + 1)) := by
  -- the tangle splits into a closed network and a tangle on the right of the first string
  obtain ⟨wL, wR, n, n', hn, hn', hL, hR, iso⟩ :=
    IsotopicB.exists_split w hw (Nat.succ_pos i) hs
  have hR' : Valid true i wR i := by
    obtain rfl : n = i := by omega
    obtain rfl : n' = n := by omega
    exact hR
  have hv' : Valid false (i + 1) (wR.map (Slice.shift 1)) (i + 1) := hR'.shift_left 1
  have hval : Valid false (i + 1) (wL ++ wR.map (Slice.shift 1)) (i + 1) :=
    (IsotopicB.valid_iff iso).1 hw
  have hval0 : Valid false (i + 1) ([] ++ wL.map (Slice.shift 0) ++ wR.map (Slice.shift 1))
      (i + 1) := by
    rw [map_shift_zero]
    exact hval
  have hnil : Valid (L := L) false (i + 1) [] (i + 1) := rfl
  -- the closed network is a scalar
  have hnet : ev Φ (i + 1) ([] ++ wL.map (Slice.shift 0) ++ wR.map (Slice.shift 1)) =
      Φ.partitionFunction false (MonoidAlgebra.of ℂ _ (TangleB.ofWord wL hL)) •
        ev Φ (i + 1) ([] ++ wR.map (Slice.shift 1)) := by
    rw [ev_of_valid Φ hval0, ev_of_valid Φ (hnil.append hv')]
    exact Presentation.IsPlanar.toFun_ofWord_network h.cstar.1 rfl hnil hv' (Nat.zero_le _) hL
      hval0
  rw [map_shift_zero, List.nil_append, List.nil_append] at hnet
  have hev : evL Φ (i + 1) (WordCalc.wd w) =
      evL Φ (i + 1) (Φ.partitionFunction false (MonoidAlgebra.of ℂ _ (TangleB.ofWord wL hL)) •
        (WordCalc.wd (wR.map (Slice.shift 1)) : V L)) := by
    rw [map_smul, evL_wd, evL_wd, ← hnet]
    exact ev_isotopic Φ iso
  have hb : (WordCalc.wd (wR.map (Slice.shift 1)) : V L) ∈ Hom (i + 1) (i + 1) := wd_mem_hom hv'
  rw [elt_congr R h (wd_mem_hom hw) (Submodule.smul_mem _ _ hb) hev,
    R.elt_smul h _ (hom_le_boxes (Nat.le_refl _) hb), TracialData.rep_smul]
  exact Subalgebra.smul_mem _ (rep_shift_one_mem R h hR') _

/-- The image of a combination of tangles on `i + 1` strings whose value lies in the span of
the tangles with straight first string commutes with level `1`. -/
private theorem rep_mem_of_evL_mem_straight (R : IsRep Φ vec π) (h : Std Φ δ) {i : ℕ}
    {y : P (i + 1)} (hy : y ∈ Φ.straight 1 (i + 1)) :
    ∀ {a : V L}, a ∈ Hom (i + 1) (i + 1) → evL Φ (i + 1) a = y →
      (R.data h).rep (R.elt h a) ∈
        Subfactor.relativeCommutant (tow R h 1) (tow R h (i + 1)) := by
  unfold Presentation.straight at hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨w, hw, hstr, rfl⟩ := hy
    intro a ha hav
    rw [elt_congr R h ha (wd_mem_hom hw) (by rw [hav, evL_wd, ev_of_valid Φ hw])]
    exact rep_mem_of_straight R h hw (hstr 0 Nat.zero_lt_one)
  | algebraMap r =>
    intro a ha hav
    have h1 : evL Φ (i + 1) (1 : V L) = 1 := (evL_wd Φ (i + 1) []).trans (ev_nil Φ (i + 1))
    have hone : (1 : V L) ∈ Hom (i + 1) (i + 1) := one_mem_hom (i + 1)
    rw [elt_congr R h ha (Submodule.smul_mem _ r hone)
        (by rw [hav, map_smul, h1, Algebra.algebraMap_eq_smul_one]),
      R.elt_smul h r (hom_le_boxes (Nat.le_refl _) hone), R.elt_one h, TracialData.rep_smul,
      TracialData.rep_one]
    exact Subalgebra.smul_mem _ (one_mem _) r
  | add y₁ y₂ _ _ ih₁ ih₂ =>
    intro a ha hav
    obtain ⟨a₁, ha₁, e₁⟩ := exists_mem_hom_evL_eq Φ (i + 1) y₁
    have ha₂ : a - a₁ ∈ Hom (i + 1) (i + 1) := Submodule.sub_mem _ ha ha₁
    have e₂ : evL Φ (i + 1) (a - a₁) = y₂ := by rw [map_sub, hav, e₁, add_sub_cancel_left]
    have hadd := R.elt_add h (hom_le_boxes (Nat.le_refl _) ha₁)
      (hom_le_boxes (Nat.le_refl _) ha₂)
    rw [add_sub_cancel] at hadd
    rw [hadd, TracialData.rep_add]
    exact add_mem (ih₁ ha₁ e₁) (ih₂ ha₂ e₂)
  | mul y₁ y₂ _ _ ih₁ ih₂ =>
    intro a ha hav
    obtain ⟨a₁, ha₁, e₁⟩ := exists_mem_hom_evL_eq Φ (i + 1) y₁
    obtain ⟨a₂, ha₂, e₂⟩ := exists_mem_hom_evL_eq Φ (i + 1) y₂
    rw [elt_congr R h ha (mul_mem_hom ha₁ ha₂) (by rw [hav, evL_mul Φ ha₁ ha₂, e₁, e₂]),
      R.elt_mul h ha₁ ha₂, TracialData.rep_mul]
    exact mul_mem (ih₁ ha₁ e₁) (ih₂ ha₂ e₂)

variable {R : IsRep Φ vec π} {h : Std Φ δ}
  {Ω : ∀ i, Subfactor.relativeCommutant (tow R h 0) (tow R h i) ≃ₐ[ℂ] P i}

/-- **The relative commutant of level `1`** corresponds to the tangles with straight first
string. -/
theorem IsIdent.mem_straight_iff (hΩ : IsIdent R h Ω) (hδ : 1 < δ) :
    ∀ i : ℕ, 1 ≤ i → ∀ x : Subfactor.relativeCommutant (tow R h 0) (tow R h i),
      (x : (R.data h).Space →L[ℂ] (R.data h).Space) ∈
          Subfactor.relativeCommutant (tow R h 1) (tow R h i) ↔
        Ω i x ∈ Φ.straight 1 i := by
  intro i hi x
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨a, ha, hxa⟩ := exists_eq_rep R h hδ x
  rw [hΩ (j + 1) a ha x hxa, hxa]
  constructor
  · intro hmem
    have e := evL_capLeftL_of_mem R h ha hmem
    have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.pos.ne'
    have e' : evL Φ (j + 1) a = (δ : ℂ)⁻¹ • evL Φ (j + 1) (capLeftL a) := by
      rw [e, smul_smul, inv_mul_cancel₀ hδ0, one_smul]
    rw [e']
    exact Subalgebra.smul_mem _ (evL_capLeftL_mem_straight Φ ha) _
  · intro hmem
    exact rep_mem_of_evL_mem_straight R h hmem ha rfl

end SharedLemmas
