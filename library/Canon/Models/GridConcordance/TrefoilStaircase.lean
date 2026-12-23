/-
The staircase is the filtered hat complex of the left-handed trefoil.
-/
import Canon.Lemmas.Grid.HatTauTrefoilFive
import Canon.Lemmas.Grid.TrefoilFiveLink
import Canon.Lemmas.Grid.TotalAlexander
import Canon.Lemmas.GridConcordance.Algebra.TensorCancel
import Canon.Lemmas.GridConcordance.Hat.FiniteModel
import Canon.Lemmas.GridConcordance.Mirror.TildeModel
import Canon.Models.GridConcordance.TrefoilComplex

/-!
# The staircase of the left-handed trefoil

The filtered tilde complex of the five by five diagram of the left-handed trefoil retracts on the
dual of `trefoilComplex` tensored with `W⁴`, which has `48` generators, by tables of bit masks
that the kernel checks.  Cancelling `W⁴` gives `isHatKnotComplex_leftTrefoil`.
-/

open Grid Diagram

namespace GridConcordance

namespace TrefoilStaircase

/-- The left-handed staircase tensored with `W⁴`. -/
noncomputable abbrev stair : FilteredComplex := trefoilComplex.dual.tensor (wPower 4)

/-- The number of a generator of the staircase tensored with `W⁴`. -/
def stairRank (p : Fin 3 × (Fin 4 → Bool)) : ℕ :=
  16 * p.1.val + ∑ t, (p.2 t).toNat * 2 ^ t.val

/-- The masks of the differential of the staircase tensored with `W⁴`. -/
def stairD : List ℕ :=
  (List.range 48).map fun q => if 32 ≤ q then 2 ^ (q - 16) else 0

/-- The table of the projection of the tilde complex of the trefoil diagram onto the staircase
tensored with `W⁴`: the masks of the images of the states, in the order of `Grid.permRank`. -/
def trefoilTildeF : List ℕ :=
  [32768, 128, 2048, 0, 134222432, 2176, 8192, 8, 0, 0, 0, 134219368, 134219360, 524304, 10240,
   134219368, 0, 524304, 0, 0, 5120, 10368, 0, 5120, 16384, 32, 64, 0, 2, 96, 0, 0, 0, 0, 0,
   549755813888, 0, 34359738368, 134218784, 549755813888, 8589934592, 171798691840, 0,
   8796093022208, 8796093022210, 140737488355328, 274877906944, 35184372088832, 134218848, 4,
   4194562, 0, 34359869441, 9345853554950, 24576, 40, 134218784, 0, 9345848836098, 140737630963304,
   0, 17179869184, 4194562, 2645699854336, 4294967296, 68719476736, 0, 20237886160896,
   20203526553601, 70918535643410, 1116691496960, 7009386627072, 0, 0, 0, 9345849360388, 0,
   446676598785, 512, 9345848836112, 26624, 140737496744520, 412316991488, 35184374186000, 0,
   17626545782784, 512, 70368744177664, 1176821104640, 4535486513152, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   140737488356352, 0, 35184372089088, 0, 140737622573152, 140737488359424, 2147510400,
   35184376283138, 536876096, 0, 70369012613140, 70369012613140, 1073742344, 22299486978048,
   106102939189264, 0, 19791209562113, 19791209562113, 106102905635074, 549756338182, 8394312]

/-- The table of the inclusion of the staircase tensored with `W⁴` into the tilde complex of the
trefoil diagram: the masks of the images of the generators, in the order of `stairRank`. -/
def trefoilTildeG : List ℕ :=
  [1346878913858223519693111558144, 5070602400912917632443945844736, 562952100904960, 128,
   604462909816731437630976, 33554432, 67108864, 2, 2535301200456458943730894766080,
   321120920835136948273408, 633825300114114735932723691520, 4, 20282409622541136390610204754184,
   64, 16777216, 1, 309486229612298042280509440, 4835703278531239085146112,
   83402565690213591042547525961711616, 5387515088748907391684954030080,
   618972391202227312757112832, 10275869610989625978914304, 81129638414606681862919205945344,
   2720083094168101156552840, 5192316704263453981888510773166080,
   166161145164882428646087198857233920, 10384633505840693323693241042731008,
   10141204801825835247159172661248, 1298074369980674728184837688264192,
   183175511751868614447752261665032, 2596148429588534735100385112883584,
   40564819207303340847894519349318, 18446744073709551616, 1099511627776,
   4951835791098066317971816448, 79228171958997303470273331200, 36893488147419103232, 2345052209152,
   70368744177664, 618475554304, 1182897463726624997376, 1356782283067153147407259205632,
   2371559535113723183104, 8796227239936, 324597820516011951754759884505088,
   316912650057057491111668350976, 174085318024506601157689344, 35184372613128]

/-- The table of the homotopy between the identity of the tilde complex of the trefoil diagram and
the inclusion after the projection. -/
def trefoilTildeH : List ℕ :=
  [0, 0, 0, 0, 5070602400912917605986812821504, 8, 0, 0, 0, 0, 0, 5387515050969974956360988623872,
   5387515050969974956360988884992, 79228171958997303332834377728, 256,
   5387515050969974956360988624384, 0, 79228171958997303332834443264, 0, 0,
   316912650057057350374175801344, 524296, 0, 316912650057057350374179995648, 0, 0, 0, 0,
   4398046511104, 134217728, 0, 0, 0, 0, 0, 8589934592, 0, 0, 5387515050969974956429708361728, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 5387515055692341439230634098688, 0, 1346878762742493739090247155712, 0,
   75557863725914323419136, 1346878762742495990890060840960, 1073741824, 2147483648,
   5387515050969974956434003329024, 0, 25769803776, 5387515050970119071622079184896, 0, 0,
   1346878762743646660594854002688, 0, 0, 0, 0, 4951835788792223308758122496,
   4951760157141521099596496896, 9903520314283042199192993792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   18889465931478580855040, 0, 0, 0, 0, 0, 19342813113834066795298816, 0, 0, 0, 0,
   1237940039285380274899124224, 0, 0, 0, 0, 0, 79228162514264337593543950336, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 324518553658426726783156020576256, 0, 0, 0, 0, 0,
   20769187434139310514121985316880384, 0, 0, 19807040628566084398385987584,
   356526731314189519170947776512]

/-- The Maslov function of the trefoil diagram on the states, in the order of `Grid.permRank`. -/
def trefoilTildeM : List ℤ :=
  [(-4), (-3), (-3), (-2), (-2), (-3), (-3), (-2), (-2), (-1), (-1), (-2), (-2), (-1), (-3), (-2),
   0, (-1), (-1), (-2), (-2), (-3), (-1), (-2), (-3), (-2), (-2), (-1), (-1), (-2), (-2), (-1),
   (-1), 0, 0, (-1), (-1), 0, (-2), (-1), 1, 0, 0, (-1), (-1), (-2), 0, (-1), (-2), (-1), (-1), 0,
   0, (-1), (-3), (-2), (-2), (-1), (-1), (-2), 0, 1, (-1), 0, 2, 1, 1, 0, 0, (-1), 1, 0, (-1), 0,
   (-2), (-1), 1, 0, (-2), (-1), (-3), (-2), 0, (-1), (-1), 0, (-2), (-1), 1, 0, 2, 1, 1, 0, 0,
   (-1), 0, (-1), (-1), (-2), 0, (-1), (-1), (-2), (-2), (-3), (-1), (-2), 0, (-1), (-1), (-2), 0,
   (-1), 1, 0, 0, (-1), (-1), (-2)]

/-- The Alexander function of the trefoil diagram on the states, in the order of `Grid.permRank`. -/
def trefoilTildeA : List ℤ :=
  [(-5), (-4), (-4), (-3), (-3), (-3), (-4), (-3), (-3), (-2), (-2), (-2), (-3), (-2), (-3), (-2),
   (-1), (-1), (-3), (-3), (-3), (-3), (-2), (-2), (-4), (-3), (-3), (-2), (-2), (-2), (-3), (-2),
   (-2), (-2), (-1), (-2), (-2), (-1), (-2), (-2), 0, (-1), (-2), (-2), (-2), (-3), (-1), (-2),
   (-3), (-2), (-2), (-1), (-1), (-1), (-3), (-2), (-2), (-2), (-1), (-2), (-1), 0, (-1), (-1), 1,
   0, (-1), (-1), (-1), (-2), 0, (-1), (-3), (-2), (-3), (-2), (-1), (-1), (-3), (-2), (-3), (-3),
   (-1), (-2), (-2), (-1), (-2), (-2), 0, (-1), (-1), (-1), (-1), (-2), (-1), (-2), (-3), (-3),
   (-3), (-3), (-2), (-2), (-3), (-3), (-3), (-4), (-2), (-3), (-2), (-2), (-2), (-3), (-1), (-2),
   (-1), (-1), (-1), (-2), (-1), (-2)]

section MaskMap

variable {S T : Type*} [Fintype T]

/-- The linear map whose value on the element `s` has the mask at the index `rs s` of `L`. -/
noncomputable def maskMap (rs : S → ℕ) (rt : T → ℕ) (L : List ℕ) :
    (S →₀ ZMod 2) →ₗ[ZMod 2] (T →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun s => maskVec rt (L.getD (rs s) 0)

/-- A mask map on an element. -/
theorem maskMap_single (rs : S → ℕ) (rt : T → ℕ) (L : List ℕ) (s : S) :
    maskMap rs rt L (Finsupp.single s 1) = maskVec rt (L.getD (rs s) 0) := by
  rw [maskMap, Finsupp.linearCombination_single, one_smul]

/-- A mask map on a mask. -/
theorem maskMap_maskVec [Fintype S] (rs : S → ℕ) (rt : T → ℕ) (hinj : Function.Injective rs)
    {N : ℕ} (hN : ∀ s, rs s < N) (hcard : Fintype.card S = N) (L : List ℕ) (m : ℕ) :
    maskMap rs rt L (maskVec rs m) = maskVec rt (applyTable N L m) := by
  classical
  have himg : Finset.univ.image rs = Finset.range N := by
    refine Finset.eq_of_subset_of_card_le (fun r hr => ?_) ?_
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hr
      exact Finset.mem_range.2 (hN s)
    · rw [Finset.card_range, Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
  have h2 : maskVec rt (applyTable N L m) =
      ∑ r ∈ Finset.range N, if m.testBit r then maskVec rt (L.getD r 0) else 0 := by
    unfold applyTable
    rw [maskVec_xorSum, ← List.toFinset_range, List.sum_toFinset _ (List.nodup_range (n := N))]
    congr 1
    exact List.map_congr_left fun r _ => maskVec_ite rt _ _
  rw [h2, ← himg, Finset.sum_image fun a _ b _ h => hinj h]
  conv_lhs => rw [← Finsupp.univ_sum_single (maskVec rs m), map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [maskVec_apply]
  split_ifs
  · exact maskMap_single rs rt L s
  · rw [Finsupp.single_zero, map_zero]

/-- An element in the support of the value of a mask map is a bit of the mask. -/
theorem testBit_of_mem_support {rs : S → ℕ} {rt : T → ℕ} {L : List ℕ} {s : S} {t : T}
    (h : t ∈ (maskMap rs rt L (Finsupp.single s 1)).support) :
    (L.getD (rs s) 0).testBit (rt t) = true := by
  rw [Finsupp.mem_support_iff, maskMap_single, maskVec_apply] at h
  by_contra h'
  exact h (if_neg h')

end MaskMap

/-- The numbering of the generators is injective. -/
theorem stairRank_injective : Function.Injective stairRank := by
  intro a b
  revert a b
  decide +kernel

/-- The numbers of the generators are below `48`. -/
theorem stairRank_lt (p : Fin 3 × (Fin 4 → Bool)) : stairRank p < 48 := by
  revert p
  decide +kernel

/-- The staircase tensored with `W⁴` has `48` generators. -/
theorem card_stair : Fintype.card (Fin 3 × (Fin 4 → Bool)) = 48 := by simp

/-- The differential of the staircase tensored with `W⁴` has the table `stairD`. -/
theorem stair_d : stair.d = (maskMap stairRank stairRank stairD :
    (Fin 3 × (Fin 4 → Bool) →₀ ZMod 2) →ₗ[ZMod 2]
      (Fin 3 × (Fin 4 → Bool) →₀ ZMod 2)) := by
  have hD : ∀ i j : Fin 3,
      trefoilD (Finsupp.single j 1) i = if j = 1 ∧ i = 2 then 1 else 0 := by
    intro i j
    rw [trefoilD_single]
    fin_cases i <;> fin_cases j <;> simp
  have key : ∀ (i j : Fin 3) (w v : Fin 4 → Bool),
      (if w = v then (if j = 1 ∧ i = 2 then (1 : ZMod 2) else 0) else 0) =
        if (stairD.getD (stairRank (i, w)) 0).testBit (stairRank (j, v)) = true then 1 else 0 := by
    decide +kernel
  refine linearMap_ext_single fun (p : Fin 3 × (Fin 4 → Bool)) => Finsupp.ext fun q => ?_
  refine (tensor_wPower_entry trefoilComplex.dual 4 p q).trans ?_
  refine (if_congr Iff.rfl ((dualD_single_apply trefoilComplex p.1 q.1).trans (hD p.1 q.1))
    rfl).trans ((key p.1 q.1 p.2 q.2).trans ?_)
  exact (DFunLike.congr_fun (maskMap_single stairRank stairRank stairD p) q).symm

/-- The tilde differential has the table of the rectangles without `O`. -/
theorem tilde_d : (tildeComplex trefoilFive).d = (maskMap permRank permRank trefoilFiveHatTD :
    (Equiv.Perm (Fin 5) →₀ ZMod 2) →ₗ[ZMod 2] (Equiv.Perm (Fin 5) →₀ ZMod 2)) := by
  change tildeDifferential trefoilFive = _
  refine linearMap_ext_single fun x => ?_
  rw [maskMap_single, ← trefoilFiveHat_rectMask_empty,
    ← trefoilFive.rectCount_single_eq_maskVec permRank_injective_five, tildeDifferential_single,
    rectCount_single, ← Finset.sum_filter, Finset.filter_filter]
  refine Finset.sum_congr (Finset.filter_congr fun r _ => and_congr_right fun _ => ?_)
    fun _ _ => rfl
  simp only [TildeCond, rectContent, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
  exact forall_congr' fun i => by
    rcases RectB.chain_eq_zero_or_eq_one r.rect (i, trefoilFive.O i) with h | h <;> simp [h]

/-- The Maslov and Alexander functions of the diagram are the tables. -/
theorem tilde_values (x : Equiv.Perm (Fin 5)) :
    (tildeComplex trefoilFive).maslov x = trefoilTildeM.getD (permRank x) 0 ∧
      (tildeComplex trefoilFive).level x = trefoilTildeA.getD (permRank x) 0 := by
  have ht : ∀ x, trefoilFiveMaslov x = trefoilTildeM.getD (permRank x) 0 ∧
      trefoilFiveAlexander x = trefoilTildeA.getD (permRank x) 0 := by decide +kernel
  refine ⟨(trefoilFive_maslov x).trans (ht x).1, ?_⟩
  have h : ((trefoilFive.totalAlexander x : ℤ) : ℚ) = (trefoilFiveAlexander x : ℚ) := by
    rw [totalAlexander_cast, Finset.sum_congr rfl fun c _ => trefoilFive_alexander x c,
      Finset.sum_const, Finset.card_univ, trefoilFive_card_component, one_smul]
  exact (Int.cast_injective h).trans (ht x).2

/-- The gradings and levels of the staircase tensored with `W⁴`. -/
theorem stair_values (i : Fin 3) (w : Fin 4 → Bool) :
    stair.maslov (i, w) = (i.val : ℤ) - lowCount w ∧
      stair.level (i, w) = (i.val : ℤ) - 1 - lowCount w := by
  have h : ∀ i : Fin 3,
      -(![0, -1, -2] i : ℤ) = i.val ∧ -(![1, 0, -1] i : ℤ) = i.val - 1 := by
    decide
  exact ⟨congrArg (· + -(lowCount w : ℤ)) (h i).1,
    congrArg (· + -(lowCount w : ℤ)) (h i).2⟩

/-- A mask map out of the states of the trefoil diagram on a mask. -/
theorem maskMap_maskVec_perm {T : Type*} [Fintype T] (rt : T → ℕ) (L : List ℕ) (m : ℕ) :
    maskMap permRank rt L (maskVec (permRank : Equiv.Perm (Fin 5) → ℕ) m) =
      maskVec rt (applyTable 120 L m) :=
  maskMap_maskVec permRank rt permRank_injective_five permRank_lt_five card_perm_fin_five L m

/-- A mask map out of the generators of the staircase tensored with `W⁴` on a mask. -/
theorem maskMap_maskVec_stair {T : Type*} [Fintype T] (rt : T → ℕ) (L : List ℕ) (m : ℕ) :
    maskMap stairRank rt L (maskVec stairRank m) = maskVec rt (applyTable 48 L m) :=
  maskMap_maskVec stairRank rt stairRank_injective stairRank_lt card_stair L m

/-- The tilde complex of the trefoil diagram is equivalent to the staircase tensored with
`W⁴`. -/
theorem tilde_equivalent_stair : (tildeComplex trefoilFive).Equivalent stair := by
  have E1 : ∀ r < 120, applyTable 120 trefoilTildeF (trefoilFiveHatTD.getD r 0) =
      applyTable 48 stairD (trefoilTildeF.getD r 0) := by decide +kernel
  have E2 : ∀ q < 48, applyTable 48 trefoilTildeG (stairD.getD q 0) =
      applyTable 120 trefoilFiveHatTD (trefoilTildeG.getD q 0) := by decide +kernel
  have E3 : ∀ r < 120, applyTable 120 trefoilFiveHatTD (trefoilTildeH.getD r 0) ^^^
      applyTable 120 trefoilTildeH (trefoilFiveHatTD.getD r 0) =
      applyTable 48 trefoilTildeG (trefoilTildeF.getD r 0) ^^^ 2 ^ r := by decide +kernel
  have E4 : ∀ q < 48, applyTable 120 trefoilTildeF (trefoilTildeG.getD q 0) = 2 ^ q := by
    decide +kernel
  have T1 : ∀ r < 120, ∀ p : Fin 3 × (Fin 4 → Bool),
      (trefoilTildeF.getD r 0).testBit (stairRank p) = true →
        (p.1.val : ℤ) - lowCount p.2 = trefoilTildeM.getD r 0 ∧
        (p.1.val : ℤ) - 1 - lowCount p.2 ≤ trefoilTildeA.getD r 0 := by decide +kernel
  have T2 : ∀ r < 120, ∀ p : Fin 3 × (Fin 4 → Bool),
      (trefoilTildeG.getD (stairRank p) 0).testBit r = true →
        trefoilTildeM.getD r 0 = (p.1.val : ℤ) - lowCount p.2 ∧
        trefoilTildeA.getD r 0 ≤ (p.1.val : ℤ) - 1 - lowCount p.2 := by decide +kernel
  have T3 : ∀ r < 120, ∀ r' < 120, (trefoilTildeH.getD r 0).testBit r' = true →
      trefoilTildeM.getD r' 0 = trefoilTildeM.getD r 0 + 1 ∧
        trefoilTildeA.getD r' 0 ≤ trefoilTildeA.getD r 0 := by decide +kernel
  let f := maskMap (S := Equiv.Perm (Fin 5)) permRank stairRank trefoilTildeF
  let g := maskMap (T := Equiv.Perm (Fin 5)) stairRank permRank trefoilTildeG
  let h := maskMap (S := Equiv.Perm (Fin 5)) (T := Equiv.Perm (Fin 5)) permRank permRank
    trefoilTildeH
  let D := maskMap (S := Equiv.Perm (Fin 5)) (T := Equiv.Perm (Fin 5)) permRank permRank
    trefoilFiveHatTD
  let D' := maskMap (S := Fin 3 × (Fin 4 → Bool)) (T := Fin 3 × (Fin 4 → Bool)) stairRank
    stairRank stairD
  have e1 : f ∘ₗ D = D' ∘ₗ f := linearMap_ext_single fun x => by
    simp only [LinearMap.comp_apply, f, D, D']
    rw [maskMap_single, maskMap_single, maskMap_maskVec_perm, maskMap_maskVec_stair,
      E1 _ (permRank_lt_five x)]
  have e2 : g ∘ₗ D' = D ∘ₗ g := linearMap_ext_single fun p => by
    simp only [LinearMap.comp_apply, g, D, D']
    rw [maskMap_single, maskMap_single, maskMap_maskVec_perm, maskMap_maskVec_stair,
      E2 _ (stairRank_lt p)]
  have e3 : D ∘ₗ h + h ∘ₗ D = g ∘ₗ f - LinearMap.id := linearMap_ext_single fun x => by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
      f, g, h, D]
    rw [maskMap_single, maskMap_single, maskMap_single, maskMap_maskVec_perm,
      maskMap_maskVec_perm, maskMap_maskVec_stair, ← maskVec_xor,
      E3 _ (permRank_lt_five x), maskVec_xor, maskVec_two_pow _ permRank_injective_five,
      ZModModule.sub_eq_add]
  have e4 : D' ∘ₗ 0 + 0 ∘ₗ D' = f ∘ₗ g - LinearMap.id := linearMap_ext_single fun p => by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.zero_apply, map_zero, add_zero, f, g]
    rw [maskMap_single, maskMap_maskVec_perm, E4 _ (stairRank_lt p),
      maskVec_two_pow _ stairRank_injective,
      sub_self]
  have fg : ∀ x, ∀ p ∈ (f (Finsupp.single x 1)).support,
      stair.maslov p = (tildeComplex trefoilFive).maslov x + 0 ∧
        stair.level p ≤ (tildeComplex trefoilFive).level x := by
    rintro x ⟨i, w⟩ hp
    obtain ⟨t1, t2⟩ := T1 _ (permRank_lt_five x) (i, w) (testBit_of_mem_support hp)
    exact ⟨((stair_values i w).1.trans (t1.trans (tilde_values x).1.symm)).trans
        (add_zero _).symm,
      ((stair_values i w).2.trans_le t2).trans_eq (tilde_values x).2.symm⟩
  have gg : ∀ p, ∀ x ∈ (g (Finsupp.single p 1)).support,
      (tildeComplex trefoilFive).maslov x = stair.maslov p + 0 ∧
        (tildeComplex trefoilFive).level x ≤ stair.level p := by
    rintro ⟨i, w⟩ x hx
    obtain ⟨t1, t2⟩ := T2 _ (permRank_lt_five x) (i, w) (testBit_of_mem_support hx)
    exact ⟨((tilde_values x).1.trans (t1.trans (stair_values i w).1.symm)).trans
        (add_zero _).symm,
      ((tilde_values x).2.trans_le t2).trans_eq (stair_values i w).2.symm⟩
  have hg' : ∀ x, ∀ y ∈ (h (Finsupp.single x 1)).support,
      (tildeComplex trefoilFive).maslov y = (tildeComplex trefoilFive).maslov x + 1 ∧
        (tildeComplex trefoilFive).level y ≤ (tildeComplex trefoilFive).level x := by
    intro x y hy
    obtain ⟨t1, t2⟩ := T3 _ (permRank_lt_five x) _ (permRank_lt_five y)
      (testBit_of_mem_support hy)
    exact ⟨((tilde_values y).1.trans t1).trans (congrArg (· + 1) (tilde_values x).1.symm),
      ((tilde_values y).2.trans_le t2).trans_eq (tilde_values x).2.symm⟩
  refine ⟨(tildeComplex trefoilFive).isComplex, stair.isComplex, f, g, h, 0,
    fun e v hv => add_zero e ▸ FilteredComplex.mem_grading_of_forall (tildeComplex trefoilFive)
      stair f (fun x p hp => (fg x p hp).1) e v hv,
    fun e v hv => add_zero e ▸ FilteredComplex.mem_grading_of_forall stair
      (tildeComplex trefoilFive) g (fun p x hx => (gg p x hx).1) e v hv,
    FilteredComplex.mem_grading_of_forall (tildeComplex trefoilFive) (tildeComplex trefoilFive) h
      fun x y hy => (hg' x y hy).1,
    fun _ _ _ => zero_mem _,
    FilteredComplex.mem_filtration_of_forall (tildeComplex trefoilFive) stair f
      fun x p hp => (fg x p hp).2,
    FilteredComplex.mem_filtration_of_forall stair (tildeComplex trefoilFive) g
      fun p x hx => (gg p x hx).2,
    FilteredComplex.mem_filtration_of_forall (tildeComplex trefoilFive)
      (tildeComplex trefoilFive) h fun x y hy => (hg' x y hy).2,
    fun _ _ _ => zero_mem _, ?_, ?_, ?_, ?_⟩
  · exact ((congrArg (f ∘ₗ ·) tilde_d).trans e1).trans (congrArg (· ∘ₗ f) stair_d).symm
  · exact ((congrArg (g ∘ₗ ·) stair_d).trans e2).trans (congrArg (· ∘ₗ g) tilde_d).symm
  · exact (congrArg (fun d => d ∘ₗ h + h ∘ₗ d) tilde_d).trans e3
  · exact (congrArg (fun d => d ∘ₗ 0 + 0 ∘ₗ d) stair_d).trans e4

end TrefoilStaircase

open TrefoilStaircase in
/-- The left-handed staircase is a filtered hat complex of every diagram of the trefoil
`trefoilFive`: the hat complex with any column is equivalent to it. -/
theorem trefoilFive_hat_equivalent_staircase (i : Fin 5) :
    FilteredHomotopyEquivalent (hatGrading trefoilFive i) (hatFiltration trefoilFive i)
      (hatDifferential trefoilFive i) trefoilComplex.dual.grading trefoilComplex.dual.filtration
      trefoilComplex.dual.d := by
  obtain ⟨C, hC, -⟩ := exists_hatModel presents_leftTrefoil i
  have hG := presents_leftTrefoil.comp_eq
  have e := (tildeComplex_equivalent_tensor_wPower hG hC).symm.trans tilde_equivalent_stair
  have : Nonempty (wPower 4).Generator := ⟨fun _ => false⟩
  exact hC.trans (FilteredComplex.Equivalent.of_tensor_zero_d (V := wPower 4) rfl
    (fun _ _ h => h) e)

end GridConcordance
