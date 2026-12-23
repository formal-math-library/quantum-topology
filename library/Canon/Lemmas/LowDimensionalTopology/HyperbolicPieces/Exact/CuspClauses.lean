/-
The clauses on the cusps of an exact certificate.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.Clauses

/-!
# Clauses of the cusps

For one cusp the clauses say that its vectors are null and horospherical, that the two generators
act as the translations, that the list fixes the null vector and that the translations and the
list make up the stabiliser.  For the last, the products of the listed elements with the
generators and their inverses return to the list modulo the translations.

## Main definitions

* `LowDimensionalTopology.Exact.cuspClauses`, `LowDimensionalTopology.Exact.CuspCode.IsExact`.

## Main results

* `LowDimensionalTopology.Exact.meets_cuspClauses_iff`.
-/

open Real Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord NormalSurfaces.Conjugacy
open FreeGroup (invRev)

noncomputable section

namespace LowDimensionalTopology.Exact

/-- Combinations of two commuting elements. -/
theorem mem_closure_pair_iff_zpow {G : Type*} [Group G] {x y p : G} (hxy : Commute x y) :
    p ∈ Subgroup.closure ({x, y} : Set G) ↔ ∃ k l : ℤ, p = x ^ k * y ^ l := by
  refine ⟨fun hp => ?_, ?_⟩
  · induction hp using Subgroup.closure_induction with
    | mem u hu =>
      obtain rfl | rfl := hu
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    | one => exact ⟨0, 0, by simp⟩
    | mul u v _ _ hu hv =>
      obtain ⟨k, l, rfl⟩ := hu
      obtain ⟨k', l', rfl⟩ := hv
      exact ⟨k + k', l + l', by
        rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (y ^ l), ← (hxy.zpow_zpow k' l).eq,
          mul_assoc, mul_assoc]⟩
    | inv u _ hu =>
      obtain ⟨k, l, rfl⟩ := hu
      exact ⟨-k, -l, by rw [mul_inv_rev, ← zpow_neg, ← zpow_neg, (hxy.zpow_zpow (-k) (-l)).eq]⟩
  · rintro ⟨k, l, rfl⟩
    exact mul_mem
      (zpow_mem (Subgroup.subset_closure (show x ∈ ({x, y} : Set G) from Or.inl rfl)) k)
      (zpow_mem (Subgroup.subset_closure (show y ∈ ({x, y} : Set G) from Or.inr rfl)) l)

/-- A finite list of cosets that generators and their inverses permute holds what they
generate. -/
theorem exists_mul_mem_of_letters {G : Type*} [Group G] (A : Subgroup G) (T S : Set G)
    (hone : ∃ t ∈ T, t ∈ A)
    (hmul : ∀ t ∈ T, ∀ g ∈ S, (∃ t' ∈ T, t * g * t'⁻¹ ∈ A) ∧ ∃ t' ∈ T, t * g⁻¹ * t'⁻¹ ∈ A)
    {p : G} (hp : p ∈ Subgroup.closure S) : ∃ t ∈ T, p * t⁻¹ ∈ A := by
  induction hp using Subgroup.closure_induction_right with
  | one =>
    obtain ⟨t, ht, htA⟩ := hone
    exact ⟨t, ht, by simpa using htA⟩
  | mul_right x _ y hy ih =>
    obtain ⟨t, ht, hx⟩ := ih
    obtain ⟨t', ht', hy'⟩ := (hmul t ht y hy).1
    exact ⟨t', ht', by simpa [mul_assoc] using mul_mem hx hy'⟩
  | mul_inv_cancel x _ y hy ih =>
    obtain ⟨t, ht, hx⟩ := ih
    obtain ⟨t', ht', hy'⟩ := (hmul t ht y hy).2
    exact ⟨t', ht', by simpa [mul_assoc] using mul_mem hx hy'⟩

/-- The Gram determinant of two exact vectors. -/
def gramNum (b c : Vec) : Num :=
  numSub (numMul (lorentzNum b b) (lorentzNum c c)) (numMul (lorentzNum b c) (lorentzNum b c))

/-- The equations of a cusp. -/
def CuspCode.equations (c : CuspCode) (P : Presentation) (Ms : List Mat) : List Num :=
  [lorentzNum c.null c.null, lorentzNum c.fstVec c.null, lorentzNum c.sndVec c.null] ++
    (translationEquations P Ms c.null c.fstVec c.fstGen ++
      translationEquations P Ms c.null c.sndVec c.sndGen) ++
    c.stabList.flatMap fun t => eqObligations (c.nullVec P Ms t) c.null

/-- The clauses of a cusp. -/
def cuspClauses (P : Presentation) (Ms : List Mat) (c : CuspCode) : Demands :=
  [((c.equations P Ms, [c.null.1, gramNum c.fstVec c.sndVec]),
      [([], (c.fstGen ++ c.sndGen) ++ invRev (c.sndGen ++ c.fstGen))])] ::
    c.stabList.map (memAlt [c.fstGen, c.sndGen]) ::
      c.stabList.flatMap fun t => (c.stabGens ++ c.stabGens.map invRev).map fun g =>
        c.stabList.map fun t' => memAlt [c.fstGen, c.sndGen] (t ++ g ++ invRev t')

/-- The conditions of a cusp. -/
structure CuspCode.IsExact (c : CuspCode) (θ : ℝ) (P : Presentation)
    (ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)) : Prop where
  /-- The vector is null and future. -/
  isFutureNull : IsFutureNull (vecVal θ c.null)
  /-- The first vector is horospherical. -/
  fstVec_perp : lorentzProd (vecVal θ c.fstVec) (vecVal θ c.null) = 0
  /-- The second vector is horospherical. -/
  sndVec_perp : lorentzProd (vecVal θ c.sndVec) (vecVal θ c.null) = 0
  /-- The two vectors are independent. -/
  gram_pos : 0 < gram (vecVal θ c.fstVec) (vecVal θ c.sndVec)
  /-- The first generator is the first translation. -/
  isTranslation_fst : IsTranslation (vecVal θ c.null) (vecVal θ c.fstVec)
    (ρ (listedVal P c.fstGen))
  /-- The second generator is the second translation. -/
  isTranslation_snd : IsTranslation (vecVal θ c.null) (vecVal θ c.sndVec)
    (ρ (listedVal P c.sndGen))
  /-- The list fixes the null vector. -/
  stabList_fix : ∀ t ∈ valueSet P c.stabList,
    linearRep (ρ t) (vecVal θ c.null) = vecVal θ c.null
  /-- The translations commute. -/
  commute : Commute (listedVal P c.fstGen) (listedVal P c.sndGen)
  /-- The stabiliser is that of translations times the list. -/
  stab_eq : ∀ p ∈ wordsSubgroup P c.stabGens, ∃ k l : ℤ, ∃ t ∈ valueSet P c.stabList,
    p = listedVal P c.fstGen ^ k * listedVal P c.sndGen ^ l * t

variable {θ : ℝ} {P : Presentation} {Ms : List Mat}
    {ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}

/-- The words of a pair generate the subgroup of their values. -/
theorem wordsSubgroup_pair (u v : GenWord) :
    wordsSubgroup P [u, v] = Subgroup.closure {listedVal P u, listedVal P v} := by
  rw [wordsSubgroup]
  congr 1
  ext x
  simp [eq_comm]

/-- The value of the Gram determinant. -/
theorem numVal_gramNum (b c : Vec) :
    numVal θ (gramNum b c) = gram (vecVal θ b) (vecVal θ c) := by
  simp [gram, gramNum, lorentz_vecVal, sq]

/-- An alternative holds with its equations, inequalities and memberships. -/
theorem meetsAlternative_mk {zs ps : List Num} {ms : List Membership} :
    MeetsAlternative θ P ((zs, ps), ms) ↔ ((∀ x ∈ zs, numVal θ x = 0) ∧
      ∀ x ∈ ps, 0 < numVal θ x) ∧ ∀ m ∈ ms, listedVal P m.2 ∈ wordsSubgroup P m.1 :=
  Iff.rfl

/-- **The clauses of a cusp say that it is exact.** -/
theorem meets_cuspClauses_iff (h : Realizes θ P Ms ρ) (c : CuspCode) :
    Meets θ P (cuspClauses P Ms c) ↔ c.IsExact θ P ρ := by
  have hfst : listedVal P c.fstGen ∈ wordsSubgroup P c.stabGens :=
    Subgroup.subset_closure ⟨_, List.mem_cons_self, rfl⟩
  have hsnd : listedVal P c.sndGen ∈ wordsSubgroup P c.stabGens :=
    Subgroup.subset_closure ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  have hT : ∀ t ∈ c.stabList, listedVal P t ∈ wordsSubgroup P c.stabGens := fun t ht =>
    Subgroup.subset_closure ⟨t, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht), rfl⟩
  have hfix : ∀ t, linearRep (ρ (listedVal P t)) (vecVal θ c.null) =
      vecVal θ (c.nullVec P Ms t) := fun t => h.linearRep_word t _
  simp only [cuspClauses, meets_cons, meets_flatMap, meets_map, meetsClause_map, meetsClause_cons,
    meetsClause_nil, or_false, meetsAlternative_memAlt, meetsAlternative_mk,
    CuspCode.equations, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, imp_true_iff, and_true, List.forall_mem_flatMap, eqObligations_iff,
    translationEquations_iff h, numVal_gramNum, ← lorentz_vecVal, wordsSubgroup_nil,
    Subgroup.mem_bot, wordsSubgroup_pair, listedVal_append, listedVal_invRev, mul_inv_eq_one,
    List.forall_mem_map]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hn, hb, hc⟩, hx, hy⟩, hT'⟩, hpos, hgram⟩, hcomm⟩, hone, hmul⟩
    have hxy : Commute (listedVal P c.fstGen) (listedVal P c.sndGen) := hcomm
    refine ⟨⟨hn, hpos⟩, hb, hc, hgram, hx, hy, ?_, hxy, fun p hp => ?_⟩
    · rintro _ hs
      obtain ⟨t, ht, rfl⟩ := mem_valueSet.1 hs
      rw [hfix, hT' t ht]
    · obtain ⟨_, ⟨t, ht, rfl⟩, hpt⟩ := exists_mul_mem_of_letters _
        {x | ∃ t ∈ c.stabList, listedVal P t = x} _
        (by obtain ⟨t, ht, hA⟩ := hone; exact ⟨_, ⟨t, ht, rfl⟩, hA⟩)
        (by
          rintro _ ⟨t, ht, rfl⟩ _ ⟨g, hg, rfl⟩
          obtain ⟨t', ht', hA⟩ := (hmul t ht).1 g hg
          obtain ⟨t'', ht'', hA'⟩ := (hmul t ht).2 g hg
          exact ⟨⟨_, ⟨t', ht', rfl⟩, hA⟩, _, ⟨t'', ht'', rfl⟩, hA'⟩) hp
      obtain ⟨k, l, hkl⟩ := (mem_closure_pair_iff_zpow hxy).1 hpt
      exact ⟨k, l, _, mem_valueSet.2 ⟨t, ht, rfl⟩, by rw [← hkl, inv_mul_cancel_right]⟩
  · intro he
    have hmem : ∀ p ∈ wordsSubgroup P c.stabGens, ∃ t ∈ c.stabList, p * (listedVal P t)⁻¹ ∈
        Subgroup.closure {listedVal P c.fstGen, listedVal P c.sndGen} := fun p hp => by
      obtain ⟨k, l, _, hs, rfl⟩ := he.stab_eq p hp
      obtain ⟨t, ht, rfl⟩ := mem_valueSet.1 hs
      exact ⟨t, ht, (mem_closure_pair_iff_zpow he.commute).2 ⟨k, l, mul_inv_cancel_right _ _⟩⟩
    refine ⟨⟨⟨⟨⟨⟨he.isFutureNull.1, he.fstVec_perp, he.sndVec_perp⟩, he.isTranslation_fst,
      he.isTranslation_snd⟩, fun t ht => ?_⟩, he.isFutureNull.2, he.gram_pos⟩, he.commute⟩,
      ?_, fun t ht => ⟨fun g hg => ?_, fun g hg => ?_⟩⟩
    · rw [← hfix, he.stabList_fix _ (mem_valueSet.2 ⟨t, ht, rfl⟩)]
    · obtain ⟨t, ht, hA⟩ := hmem 1 (one_mem _)
      exact ⟨t, ht, by simpa using inv_mem hA⟩
    · exact hmem _ (mul_mem (hT t ht) (Subgroup.subset_closure ⟨g, hg, rfl⟩))
    · exact hmem _ (mul_mem (hT t ht) (inv_mem (Subgroup.subset_closure ⟨g, hg, rfl⟩)))

end LowDimensionalTopology.Exact
