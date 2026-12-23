/-
The demands of an exact certificate of a lattice.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.GridClauses
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.IncidenceClauses
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.StrictCertificate

/-!
# Exact certificates of lattices

For a representation with exact matrices the demands of a lattice code are met exactly when its
data are a strict certificate, once the short list is chosen.  So a passing test proves a
certificate and strict certificates over algebraic numbers have passing tests.

## Main definitions

* `LowDimensionalTopology.Exact.latticeDemands`.

## Main results

* `LowDimensionalTopology.Exact.isStrictCertificate_of_meets`, `LowDimensionalTopology.Exact.exists_meets_of_strict`.
-/

open Real Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord NormalSurfaces.Conjugacy
open FreeGroup (invRev)

noncomputable section

namespace LowDimensionalTopology.Exact

/-- The sum of the squared lengths of two horospherical vectors. -/
def sumSelfNum (b c : Vec) : Num :=
  numAdd (numNeg (lorentzNum b b)) (numNeg (lorentzNum c c))

/-- The clause on the radii. -/
def radiusClause (L : LatticeCode) : List Alternative :=
  [posAlt [numSub L.bigRadius (numConst 1 0), numSub L.room (numConst 1 0),
    numSub L.bigRadius L.room,
    numSub (numMul (numMul (numConst 2 0) L.coverCosh) L.bigRadius)
      (numAdd (numMul L.bigRadius L.bigRadius) (numConst 1 0))]]

/-- A number that is positive when the covered ball reaches beyond the band. -/
def bandNum (L : LatticeCode) (c : CuspCode) : Num :=
  numSub (numMul (numMul (numConst 4 0) L.coverCosh) c.null.1)
    (numAdd (numConst 2 0) (numAdd
      (numMul (numMul (numConst 2 0) (numMul c.null.1 c.null.1)) L.room)
      (numMul (numMul c.null.1 c.null.1) (sumSelfNum c.fstVec c.sndVec))))

/-- A number that is positive when long translations separate the balls. -/
def boundNum (P : Presentation) (Ms : List Mat) (L : LatticeCode) (c : CuspCode)
    (f f' t : GenWord) : Num :=
  numAdd (numMul (numMul (numConst 2 0) (sumSelfNum c.fstVec c.sndVec))
      (numSub (numConst 1 0) (numMul (numMul L.bigRadius L.bigRadius)
        (lorentzNum (orbit P Ms (invRev f)) (orbit P Ms (t ++ invRev f'))))))
    (numMul (numMul (numMul (lorentzNum (orbit P Ms (t ++ invRev f')) c.null)
      (lorentzNum (orbit P Ms (t ++ invRev f')) c.null)) (gramNum c.fstVec c.sndVec))
      (numConst (((c.bound : ℤ) + 1) * ((c.bound : ℤ) + 1)) 0))

/-- The clauses on the sizes at one cusp. -/
def sizeClauses (P : Presentation) (Ms : List Mat) (L : LatticeCode) (c : CuspCode) : Demands :=
  [posAlt [bandNum L c]] :: c.cuspList.flatMap fun f => c.cuspList.flatMap fun f' =>
    c.stabList.map fun t => [posAlt [boundNum P Ms L c f f' t]]

/-- **The demands of a lattice code.** -/
def latticeDemands (P : Presentation) (Ms : List Mat) (L : LatticeCode) : Demands :=
  radiusClause L ::
    (L.cusps.flatMap fun c =>
      cuspClauses P Ms c ++ cuspListClauses P Ms L c ++ sizeClauses P Ms L c) ++
    listClauses P Ms L ++
    ((List.range L.cusps.length).flatMap fun i => (List.range L.cusps.length).flatMap fun j =>
      apartClauses P Ms L i j) ++
    generationClauses P Ms L ++ (L.nearList.map fun u => faithfulClause P Ms u) ++
    gridClauses P Ms L

variable {θ : ℝ} {P : Presentation} {Ms : List Mat}
    {ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}

/-- The stabiliser of a cusp of the data. -/
theorem stab_data (L : LatticeCode) (j : Fin L.cusps.length) :
    (L.data θ P).stab j = wordsSubgroup P L.cusps[j].stabGens := by
  rw [LatticeData.stab, wordsSubgroup]
  congr 1
  ext x
  simp [LatticeCode.data, CuspCode.stabGens, or_assoc, eq_comm]

/-- Independent horospherical vectors have positive length. -/
theorem sumSelf_pos {n b c : ℝ × EuclideanSpace ℝ (Fin 3)} (hn : IsFutureNull n)
    (hb : lorentzProd b n = 0) (hc : lorentzProd c n = 0) (hg : 0 < gram b c) :
    0 < -lorentzProd b b + -lorentzProd c c := by
  have h1 := lorentzProd_self_nonpos hn hb
  have h2 := lorentzProd_self_nonpos hn hc
  rw [gram] at hg
  rcases h1.lt_or_eq with h1 | h1
  · linarith
  · rw [h1, zero_mul] at hg
    linarith [sq_nonneg (lorentzProd b c)]

variable (L : LatticeCode)

/-- The radii. -/
theorem meetsClause_radiusClause_iff :
    MeetsClause θ P (radiusClause L) ↔ 1 < numVal θ L.bigRadius ∧ 1 < numVal θ L.room ∧
      numVal θ L.room < numVal θ L.bigRadius ∧
        (numVal θ L.bigRadius + (numVal θ L.bigRadius)⁻¹) / 2 < numVal θ L.coverCosh := by
  simp only [radiusClause, meetsClause_cons, meetsClause_nil, or_false, meetsAlternative_posAlt,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true, numVal_sub,
    numVal_mul, numVal_add, numVal_const, Int.cast_one, Int.cast_ofNat, Nat.cast_zero, zero_add,
    div_one, sub_pos]
  refine and_congr_right fun hQ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [div_lt_iff₀ two_pos]
  constructor <;> intro h <;> nlinarith
      [mul_inv_cancel₀ (show numVal θ L.bigRadius ≠ 0 by linarith)]

/-- The band. -/
theorem bandNum_iff {c : CuspCode} (hn : IsFutureNull (vecVal θ c.null)) :
    0 < numVal θ (bandNum L c) ↔ ((level (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos) (vecVal θ
        c.null))⁻¹ +
      level (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos) (vecVal θ c.null) * numVal θ L.room +
          level (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos) (vecVal θ c.null) *
        (-lorentzProd (vecVal θ c.fstVec) (vecVal θ c.fstVec) +
          -lorentzProd (vecVal θ c.sndVec) (vecVal θ c.sndVec)) / 2) / 2 <
        numVal θ L.coverCosh := by
  have he : 0 < numVal θ c.null.1 := hn.2
  simp only [bandNum, sumSelfNum, numVal_sub, numVal_mul, numVal_add, numVal_neg, numVal_const,
    Int.cast_ofNat, Nat.cast_zero, zero_add, div_one, sub_pos, lorentz_vecVal, level_base_vecVal]
  rw [div_lt_iff₀ two_pos]
  constructor <;> intro h <;> nlinarith [mul_inv_cancel₀ he.ne']

/-- The bound. -/
theorem boundNum_iff (h : Realizes θ P Ms ρ) {c : CuspCode}
    (hS : 0 < -lorentzProd (vecVal θ c.fstVec) (vecVal θ c.fstVec) +
      -lorentzProd (vecVal θ c.sndVec) (vecVal θ c.sndVec)) (f f' t : GenWord) :
    0 < numVal θ (boundNum P Ms L c f f' t) ↔
      numVal θ L.bigRadius ^ 2 * cosh (dist (ρ (listedVal P f)⁻¹ (mk' (0 : EuclideanSpace ℝ (Fin 2))
          1 one_pos))
          (ρ (listedVal P t * (listedVal P f')⁻¹) (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))) <
        1 + level (ρ (listedVal P t * (listedVal P f')⁻¹)
            (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) (vecVal θ c.null) ^ 2 *
          gram (vecVal θ c.fstVec) (vecVal θ c.sndVec) * ((c.bound : ℝ) + 1) ^ 2 /
            (2 * (-lorentzProd (vecVal θ c.fstVec) (vecVal θ c.fstVec) +
              -lorentzProd (vecVal θ c.sndVec) (vecVal θ c.sndVec))) := by
  rw [← listedVal_invRev, ← listedVal_invRev, ← listedVal_append, h.cosh_dist_orbit,
    h.level_orbit, ← numVal_gramNum, lorentz_vecVal, lorentz_vecVal] at *
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ (mul_pos two_pos hS)]
  simp only [boundNum, sumSelfNum, numVal_sub, numVal_mul, numVal_add, numVal_neg, numVal_const,
    Int.cast_ofNat, Int.cast_one, Int.cast_mul, Int.cast_add, Int.cast_natCast, Nat.cast_zero,
    zero_add, div_one]
  constructor <;> intro h <;> nlinarith

/-- Far in the data. -/
theorem farAlt_iff (h : Realizes θ P Ms ρ) (hQ : 1 < numVal θ L.bigRadius) (w : GenWord) :
    MeetsAlternative θ P (farAlt L P Ms w) ↔
      (L.data θ P).twiceCosh < cosh (dist (ρ (listedVal P w) (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1
      one_pos)) (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) := by
  simp [farAlt, farNum_pos_iff hQ, h.cosh_dist_base, LatticeData.twiceCosh, LatticeCode.data]

/-- High in the data. -/
theorem highAlt_iff (x : Num) :
    MeetsAlternative θ P (highAlt L x) ↔ numVal θ L.bigRadius < numVal θ x := by
  simp [highAlt]

/-- Integers within a bound are counted from the least. -/
theorem exists_range_eq {b : ℕ} {k : ℤ} (hk : |k| ≤ b) :
    ∃ i < 2 * b + 1, k = (i : ℤ) - b := by
  rw [abs_le] at hk
  exact ⟨(k + b).toNat, by omega, by omega⟩

/-- The value of a word between two representatives. -/
theorem listedVal_between (c : CuspCode) (f f' t : GenWord) (i k : ℕ) :
    listedVal P (c.between f f' t i k) = listedVal P f *
      (listedVal P c.fstGen ^ ((i : ℤ) - c.bound) * listedVal P c.sndGen ^ ((k : ℤ) - c.bound) *
        listedVal P t) * (listedVal P f')⁻¹ := by
  simp [CuspCode.between, listedVal_powWord, mul_assoc]

/-- **Met demands give a strict certificate.** -/
theorem isStrictCertificate_of_meets (h : Realizes θ P Ms ρ)
    (hm : Meets θ P (latticeDemands P Ms L)) {K : Subgroup (listedGroup P)}
    (hK : ∀ c ∈ L.cusps, listedVal P c.fstGen ∈ K) :
    (L.data θ P).IsStrictCertificate ρ K L.gridSide L.gridSize := by
  simp only [latticeDemands, meets_cons, meets_append, meets_flatMap, meets_map,
    meetsClause_radiusClause_iff, List.mem_range] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨hQ, hq, hqQ, hball⟩, hcusps⟩, hlist⟩, hapart⟩, hgen⟩, hfaith⟩, hgrid⟩ := hm
  have hcusp : ∀ j : Fin L.cusps.length, (L.cusps[j]).IsExact θ P ρ := fun j =>
    (meets_cuspClauses_iff h _).1 (hcusps _ (List.getElem_mem j.2)).1.1
  have hcl := fun j : Fin L.cusps.length => (hcusps _ (List.getElem_mem j.2)).1.2
  have hsize := fun j : Fin L.cusps.length => (hcusps _ (List.getElem_mem j.2)).2
  simp only [cuspListClauses, meets_append, meets_flatMap, meets_map, meets_cons, meets_nil,
    and_true, meetsClause_cons, meetsClause_cosetAlts, meetsClause_listedAlts, meetsClause_map,
    farAlt_iff L h hQ, highAlt_iff, meetsAlternative_posAlt, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, imp_true_iff, numVal_sub, sub_pos, List.mem_range] at hcl
  simp only [listClauses, meets_cons, meets_append, meets_flatMap, meets_map, meetsClause_cons,
    meetsClause_listedAlts, listedVal_nil, listedVal_invRev, farAlt_iff L h hQ] at hlist
  simp only [sizeClauses, meets_cons, meets_flatMap, meets_map, meetsClause_cons, meetsClause_nil,
    or_false, meetsAlternative_posAlt, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    imp_true_iff, and_true] at hsize
  simp only [generationClauses, meets_append, meets_map, meetsClause_cons, meetsClause_nil,
    or_false, meetsClause_listedAlts, meetsAlternative_posAlt, meetsAlternative_memAlt,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true, numVal_neg,
    neg_pos, List.mem_range] at hgen
  have hnull : ∀ j, IsFutureNull ((L.data θ P).null j) := fun j => (hcusp j).isFutureNull
  obtain ⟨hlarge, hcubes⟩ := (meets_gridClauses_iff h L (one_pos.trans hQ) (one_pos.trans hq)
    (le_trans (by positivity) hball.le) hnull).1 hgrid
  refine
    { one_lt_bigRadius := hQ
      one_lt_room := hq
      room_lt := hqQ
      ball_lt := hball
      isFutureNull := hnull
      fstVec_perp := fun j => (hcusp j).fstVec_perp
      sndVec_perp := fun j => (hcusp j).sndVec_perp
      gram_pos := fun j => (hcusp j).gram_pos
      isTranslation_fst := fun j => (hcusp j).isTranslation_fst
      isTranslation_snd := fun j => (hcusp j).isTranslation_snd
      fstGen_mem := fun j => hK _ (List.getElem_mem j.2)
      stabList_fix := fun j => (hcusp j).stabList_fix
      stab_eq := fun j p hp => (hcusp j).stab_eq p (stab_data L j ▸ hp)
      one_mem := hlist.1.1.1
      inv_mem := ?_
      mul_mem := ?_
      mul_coset_mem := ?_
      mul_inv_mem := ?_
      bound_lt := ?_
      eq_or_apart := ?_
      grid_large := hlarge
      cubes := hcubes
      band_lt := fun j => (bandNum_iff L (hcusp j).isFutureNull).1 (hsize j).1
      coverList_ball := ?_
      coverList_cusp := ?_
      coverCusps_ball := ?_
      coverCusps_cusp := ?_
      exists_coset := ?_
      closure_eq_top := ?_
      eq_one_of_map_eq_one := ?_ }
  · rintro _ hu
    obtain ⟨u, hu', rfl⟩ := mem_valueSet.1 hu
    exact hlist.1.1.2 u hu'
  · rintro _ hu _ hv
    obtain ⟨u, hu', rfl⟩ := mem_valueSet.1 hu
    obtain ⟨v, hv', rfl⟩ := mem_valueSet.1 hv
    rw [← listedVal_append]
    exact hlist.1.2 u hu' v hv'
  · rintro j _ hu _ hf
    obtain ⟨u, hu', rfl⟩ := mem_valueSet.1 hu
    obtain ⟨f, hf', rfl⟩ := mem_valueSet.1 hf
    rw [← listedVal_append, h.nullAt_data, stab_data]
    change _ ∨ numVal θ L.bigRadius < level (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos) _ ∨ _
    rw [level_base_vecVal]
    exact (hcl j).1.1.1.1 u hu' f hf'
  · rintro j _ hx _ hx' _ hy k l hk hl
    obtain ⟨f, hf, rfl⟩ := mem_valueSet.1 hx
    obtain ⟨f', hf', rfl⟩ := mem_valueSet.1 hx'
    obtain ⟨t, ht, rfl⟩ := mem_valueSet.1 hy
    obtain ⟨i, hi, rfl⟩ := exists_range_eq hk
    obtain ⟨m, hm, rfl⟩ := exists_range_eq hl
    have := (hcl j).1.1.1.2 f hf f' hf' t ht i hi m hm
    rwa [listedVal_between] at this
  · rintro j _ hx _ hx' _ hy
    obtain ⟨f, hf, rfl⟩ := mem_valueSet.1 hx
    obtain ⟨f', hf', rfl⟩ := mem_valueSet.1 hx'
    obtain ⟨t, ht, rfl⟩ := mem_valueSet.1 hy
    exact (boundNum_iff L h (sumSelf_pos (hnull j) (hcusp j).fstVec_perp (hcusp j).sndVec_perp
      (hcusp j).gram_pos) f f' t).1 ((hsize j).2 f hf f' hf' t ht)
  · rintro i j _ hx _ hx'
    obtain ⟨f, hf, rfl⟩ := mem_valueSet.1 hx
    obtain ⟨f', hf', rfl⟩ := mem_valueSet.1 hx'
    have := hapart i i.2 j j.2
    simp only [apartClauses, meets_append, meets_flatMap, meets_map, meetsClause_cons,
      meetsAlternative_posAlt, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff,
      and_true, numVal_sub, sub_pos, LatticeCode.cuspAt_val] at this
    rw [h.nullAt_data, h.nullAt_data, lorentz_vecVal]
    refine (this.1 f hf f' hf').imp (fun hlt => by simpa using hlt) fun hin => ?_
    by_cases hij : i = j
    · subst hij
      rw [stab_data]
      simpa using hin
    · simp [Fin.val_ne_of_ne hij] at hin
  · rintro _ hw
    obtain ⟨w, hw', rfl⟩ := mem_valueSet.1 hw
    exact hlist.2 w hw'
  · rintro _ hw j
    obtain ⟨w, hw', rfl⟩ := mem_valueSet.1 hw
    have := (hcl j).1.1.2 w hw'
    rw [listedVal_invRev, ← h.level_orbit] at this
    rw [stab_data]
    exact this
  · rintro j _ hf
    obtain ⟨f, hf', rfl⟩ := mem_valueSet.1 hf
    rw [h.nullAt_data, stab_data]
    change numVal θ L.bigRadius < level (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos) _ ∨ _
    rw [level_base_vecVal]
    exact (hcl j).1.2 f hf'
  · rintro i _ hx j
    obtain ⟨f, hf, rfl⟩ := mem_valueSet.1 hx
    have := hapart i i.2 j j.2
    simp only [apartClauses, meets_append, meets_map, meetsClause_cons, meetsClause_nil, or_false,
      meetsAlternative_posAlt, meetsAlternative_zeroAlt, eqObligations_iff, List.forall_mem_cons,
      List.not_mem_nil, false_imp_iff, imp_true_iff, and_true, numVal_sub, sub_pos,
      LatticeCode.cuspAt_val] at this
    rw [h.nullAt_data]
    refine (this.2 f hf).imp id fun hlt => ?_
    simpa [LatticeCode.data, lorentz_vecVal] using hlt
  · intro j
    obtain ⟨f, hf, hlt⟩ := (hcl j).2
    refine ⟨_, mem_valueSet.2 ⟨f, hf, rfl⟩, ?_⟩
    rw [h.nullAt_data]
    change level (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos) _ < numVal θ L.bigRadius
    rwa [level_base_vecVal]
  · rw [eq_top_iff, ← closure_generators P, Subgroup.closure_le]
    rintro _ ⟨k, hk, rfl⟩
    refine (Subgroup.closure_le _).2 ?_ (hgen.2 k hk)
    rintro _ ⟨u, hu, rfl⟩
    refine Subgroup.subset_closure ⟨hgen.1.2 u hu, ?_⟩
    have hne := hgen.1.1 u hu
    change cosh (dist (ρ (listedVal P u) (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))
        (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) <
      (numVal θ L.bigRadius ^ 2 + (numVal θ L.bigRadius ^ 2)⁻¹) / 2
    rw [h.cosh_dist_base]
    refine lt_of_le_of_ne (not_lt.1 fun hlt => hne.not_gt ((farNum_pos_iff hQ _).2 hlt))
        fun he => ?_
    refine hne.ne ?_
    have hq2 : numVal θ L.bigRadius ^ 2 ≠ 0 := by positivity
    simp only [farNum, numVal_sub, numVal_mul, numVal_add, numVal_const, Int.cast_ofNat,
      Int.cast_one, Nat.cast_zero, zero_add, div_one, he]
    field_simp
    ring
  · rintro _ hx
    obtain ⟨u, hu, rfl⟩ := mem_valueSet.1 hx
    exact (meetsClause_faithfulClause h u).1 (hfaith u hu)

/-- A strict certificate with a short list that is short and generates meets the demands. -/
theorem meets_of_strict (h : Realizes θ P Ms ρ) {K : Subgroup (listedGroup P)}
    (hs : (L.data θ P).IsStrictCertificate ρ K L.gridSide L.gridSize)
    (hshort : ∀ u ∈ L.shortList, listedVal P u ∈ valueSet P L.nearList ∧
      cosh (dist (ρ (listedVal P u) (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))
          (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) < (L.data θ P).twiceCosh)
    (hgen : wordsSubgroup P L.shortList = ⊤) : Meets θ P (latticeDemands P Ms L) := by
  have hQ : 1 < numVal θ L.bigRadius := hs.one_lt_bigRadius
  have hinj := hs.isCertificate.injective
  have hexact : ∀ j : Fin L.cusps.length, (L.cusps[j]).IsExact θ P ρ := fun j => by
    have hnn := hs.isFutureNull j
    refine ⟨hnn, hs.fstVec_perp j, hs.sndVec_perp j, hs.gram_pos j, hs.isTranslation_fst j,
      hs.isTranslation_snd j, hs.stabList_fix j, hinj ?_, fun p hp => hs.stab_eq j p
        ((stab_data L j).symm ▸ hp)⟩
    rw [map_mul, map_mul]
    refine linearRep_injective (ContinuousLinearMap.ext fun z => ?_)
    refine (((hs.isTranslation_fst j).mul hnn.1 (hs.fstVec_perp j) (hs.sndVec_perp j)
      (hs.isTranslation_snd j)) z).trans ?_
    rw [add_comm ((L.data θ P).fstVec j)]
    exact (((hs.isTranslation_snd j).mul hnn.1 (hs.sndVec_perp j) (hs.fstVec_perp j)
      (hs.isTranslation_fst j)) z).symm
  simp only [latticeDemands, meets_cons, meets_append, meets_flatMap, meets_map,
    meetsClause_radiusClause_iff, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨⟨hQ, hs.one_lt_room, hs.room_lt, hs.ball_lt⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    change j < L.cusps.length at hj
    let j' : Fin L.cusps.length := ⟨j, hj⟩
    refine ⟨⟨(meets_cuspClauses_iff h _).2 (hexact j'), ?_⟩, ?_⟩
    · simp only [cuspListClauses, meets_append, meets_flatMap, meets_map, meets_cons, meets_nil,
        and_true, meetsClause_cons, meetsClause_cosetAlts, meetsClause_listedAlts, meetsClause_map,
        farAlt_iff L h hQ, highAlt_iff, meetsAlternative_posAlt, List.forall_mem_cons,
        List.not_mem_nil, false_imp_iff, imp_true_iff, numVal_sub, sub_pos]
      refine ⟨⟨⟨⟨fun u hu f hf => ?_, fun f hf f' hf' t ht i hi k hk => ?_⟩, fun w hw => ?_⟩,
        fun f hf => ?_⟩, ?_⟩
      · have := hs.mul_coset_mem j' _ (mem_valueSet.2 ⟨u, hu, rfl⟩) _
          (mem_valueSet.2 ⟨f, hf, rfl⟩)
        rw [← listedVal_append, h.nullAt_data, stab_data] at this
        change _ ∨ numVal θ L.bigRadius < level (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos) _ ∨ _
            at this
        rw [level_base_vecVal] at this
        exact this
      · rw [listedVal_between]
        refine hs.mul_inv_mem j' _ (mem_valueSet.2 ⟨f, hf, rfl⟩) _
          (mem_valueSet.2 ⟨f', hf', rfl⟩) _ (mem_valueSet.2 ⟨t, ht, rfl⟩) _ _ ?_ ?_ <;>
        · rw [List.mem_range] at hi hk
          change |_| ≤ ((L.cusps[j].bound : ℕ) : ℤ)
          rw [abs_le]
          omega
      · have := hs.coverList_cusp _ (mem_valueSet.2 ⟨w, hw, rfl⟩) j'
        rw [stab_data] at this
        rw [listedVal_invRev, ← h.level_orbit]
        exact this
      · have := hs.coverCusps_ball j' _ (mem_valueSet.2 ⟨f, hf, rfl⟩)
        rw [h.nullAt_data, stab_data] at this
        change numVal θ L.bigRadius <
          level (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos) _ ∨ _ at this
        rw [level_base_vecVal] at this
        exact this
      · obtain ⟨_, hx, hlt⟩ := hs.exists_coset j'
        obtain ⟨f, hf, rfl⟩ := mem_valueSet.1 hx
        refine ⟨f, hf, ?_⟩
        rw [h.nullAt_data] at hlt
        change level (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos) _ < numVal θ L.bigRadius at hlt
        rwa [level_base_vecVal] at hlt
    · simp only [sizeClauses, meets_cons, meets_flatMap, meets_map, meetsClause_cons,
        meetsClause_nil, or_false, meetsAlternative_posAlt, List.forall_mem_cons, List.not_mem_nil,
        false_imp_iff, imp_true_iff, and_true]
      refine ⟨(bandNum_iff _ (hexact j').isFutureNull).2 (hs.band_lt j'),
          fun f hf f' hf' t ht => ?_⟩
      exact (boundNum_iff _ h (sumSelf_pos (hexact j').isFutureNull (hexact j').fstVec_perp
        (hexact j').sndVec_perp (hexact j').gram_pos) f f' t).2 (hs.bound_lt j' _
          (mem_valueSet.2 ⟨f, hf, rfl⟩) _ (mem_valueSet.2 ⟨f', hf', rfl⟩) _
          (mem_valueSet.2 ⟨t, ht, rfl⟩))
  · simp only [listClauses, meets_cons, meets_append, meets_flatMap, meets_map, meetsClause_cons,
      meetsClause_listedAlts, listedVal_nil, listedVal_invRev, farAlt_iff L h hQ]
    refine ⟨⟨⟨hs.one_mem, fun u hu => hs.inv_mem _ (mem_valueSet.2 ⟨u, hu, rfl⟩)⟩,
      fun u hu v hv => ?_⟩, fun w hw => hs.coverList_ball _ (mem_valueSet.2 ⟨w, hw, rfl⟩)⟩
    rw [listedVal_append]
    exact hs.mul_mem _ (mem_valueSet.2 ⟨u, hu, rfl⟩) _ (mem_valueSet.2 ⟨v, hv, rfl⟩)
  · intro i hi j hj
    let i' : Fin L.cusps.length := ⟨i, hi⟩
    let j' : Fin L.cusps.length := ⟨j, hj⟩
    have hi' : L.cuspAt i = L.cusps[i'] :=
      LatticeCode.cuspAt_val L i'
    have hj' : L.cuspAt j = L.cusps[j'] :=
      LatticeCode.cuspAt_val L j'
    simp only [apartClauses, meets_append, meets_flatMap, meets_map, meetsClause_cons,
      meetsClause_nil, or_false, meetsAlternative_posAlt, meetsAlternative_zeroAlt,
      eqObligations_iff, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff,
      and_true, numVal_sub, sub_pos, hi', hj']
    refine ⟨fun f hf f' hf' => ?_, fun f hf => ?_⟩
    · refine (hs.eq_or_apart i' j' _ (mem_valueSet.2 ⟨f, hf, rfl⟩) _
        (mem_valueSet.2 ⟨f', hf', rfl⟩)).imp (fun hlt => ?_) ?_
      · rw [h.nullAt_data, h.nullAt_data, lorentz_vecVal] at hlt
        simpa using hlt
      · rintro ⟨he, hmem⟩
        rw [stab_data] at hmem
        obtain rfl : i = j := congrArg Fin.val he
        simpa using hmem
    · have := hs.coverCusps_cusp i' _ (mem_valueSet.2 ⟨f, hf, rfl⟩) j'
      rw [h.nullAt_data] at this
      refine this.imp id fun hlt => ?_
      simpa [LatticeCode.data, lorentz_vecVal] using hlt
  · simp only [generationClauses, meets_append, meets_map, meetsClause_cons, meetsClause_nil,
      or_false, meetsClause_listedAlts, meetsAlternative_posAlt, meetsAlternative_memAlt,
      List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true, numVal_neg,
      neg_pos]
    refine ⟨⟨fun u hu => ?_, fun u hu => (hshort u hu).1⟩, fun k _ => hgen ▸ Subgroup.mem_top _⟩
    have hlt := (hshort u hu).2
    rw [h.cosh_dist_base] at hlt
    change _ < (numVal θ L.bigRadius ^ 2 + (numVal θ L.bigRadius ^ 2)⁻¹) / 2 at hlt
    have hq2 : 0 < numVal θ L.bigRadius ^ 2 := by positivity
    rw [lt_div_iff₀ two_pos] at hlt
    simp only [farNum, numVal_sub, numVal_mul, numVal_add, numVal_const, Int.cast_ofNat,
      Int.cast_one, Nat.cast_zero, zero_add, div_one]
    nlinarith [mul_inv_cancel₀ hq2.ne']
  · exact fun u hu => (meetsClause_faithfulClause h u).2
      (hs.eq_one_of_map_eq_one _ (mem_valueSet.2 ⟨u, hu, rfl⟩))
  · exact (meets_gridClauses_iff h L (one_pos.trans hQ)
      (one_pos.trans hs.one_lt_room) (le_trans (by positivity) hs.ball_lt.le)
        hs.isFutureNull).2 ⟨hs.grid_large, hs.cubes⟩

open Classical in
/-- **A strict certificate meets the demands with a suitable short list.** -/
theorem exists_meets_of_strict (h : Realizes θ P Ms ρ) {K : Subgroup (listedGroup P)}
    (hs : (L.data θ P).IsStrictCertificate ρ K L.gridSide L.gridSize) :
    ∃ l, Meets θ P (latticeDemands P Ms { L with shortList := l }) := by
  refine ⟨L.nearList.filter fun u => decide
    (cosh (dist (ρ (listedVal P u) (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))
    (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) < (L.data θ P).twiceCosh),
    meets_of_strict _ h hs (fun u hu => ?_) ?_⟩
  · obtain ⟨hu, hlt⟩ := List.mem_filter.1 hu
    exact ⟨mem_valueSet.2 ⟨u, hu, rfl⟩, of_decide_eq_true hlt⟩
  · rw [eq_top_iff, ← hs.closure_eq_top, Subgroup.closure_le]
    rintro x ⟨hx, hshort⟩
    obtain ⟨u, hu, rfl⟩ := mem_valueSet.1 hx
    exact Subgroup.subset_closure ⟨u, List.mem_filter.2 ⟨hu, decide_eq_true hshort⟩, rfl⟩

end LowDimensionalTopology.Exact
