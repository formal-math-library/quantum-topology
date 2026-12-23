/-
Small vertices pass the test of small vertices.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SmallKindTest

/-!
# Completeness of the test of small vertices

A small vertex without fibre whose mark is that of a Klein vertex, a mirrored cusp or a Moebius
vertex with the parities of its kind has an isomorphism with the model that carries the model
mark to its mark, and so a passing certificate.

## Main results

* `LowDimensionalTopology.Refuter.exists_modelTest`, `LowDimensionalTopology.Refuter.exists_smallKindTest`.
-/

open DihedralGroup LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred
open NormalSurfaces.Conjugacy (GenWord)

noncomputable section

namespace LowDimensionalTopology.Refuter

variable {c : PieceCode} {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
  {v : Fin c.1.toGraphCode.numVertices}

/-- An isomorphism with a model that keeps the words and the parities has a certificate. -/
theorem exists_modelTest (hχ : IsCodeParity c χ) {M : SmallModelData}
    (e : listedGroup M.1 ≃* listedGroup (c.1.toGraphCode.vertex v))
    {vs : List GenWord} (hlen : M.2.1.length = vs.length)
    (hwords : ∀ i < M.2.1.length, e (listedVal _ (M.2.1.getD i [])) = listedVal _ (vs.getD i []))
    (hbits : ∀ p ∈ M.2.2,
      χ (c.1.toGraphCode.incl v (e (listedVal _ [(p.1, true)]))) = parityVal p.2) :
    ∃ κ, modelTest c v M vs κ = true := by
  obtain ⟨i, hi, hsub⟩ := exists_isoTest e
  obtain ⟨ds, hds⟩ := exists_conjImagesTest (Q := c.1.toGraphCode.vertex v)
    (us := M.2.1.map (substitute i.1.1.1)) (vs := vs) []
    (by simpa using hlen) fun k hk => by
      rw [List.length_map] at hk
      rw [listedVal_nil, one_mul, inv_one, mul_one,
        List.getD_eq_getElem (M.2.1.map (substitute i.1.1.1)) [] (by simpa using hk),
        List.getElem_map, ← hsub, ← hwords k hk, List.getD_eq_getElem _ _ hk]
  refine ⟨(i, [], ds), ?_⟩
  simp only [modelTest, hi, hds, Bool.true_and, List.all_eq_true, List.mem_range,
    decide_eq_true_eq]
  intro k hk
  rw [List.getD_eq_getElem _ _ hk]
  refine parityVal_injective ?_
  rw [← parity_listedVal hχ, ← hbits _ (List.getElem_mem hk), hsub, listedVal_substitute_single]

/-- **A small vertex with the mark of its kind passes the test.** -/
theorem exists_smallKindTest (hχ : IsCodeParity c χ) (hs : c.isSmall v = true)
    (hf : (c.kind v).2.1 = none) {mk : MarkedEnd (listedGroup (c.1.toGraphCode.vertex v))}
    (hmk : MarkedCode.IsMarkOf _ (c.1.endWords ((v : ℕ), 0)) mk)
    (h : IsSmallModel c χ v mk) : ∃ κ, smallKindTest c v κ = true := by
  suffices key : ∀ klein right : Bool, decide ((c.kind v).2.2 = some true) = klein →
      (c.1.endWords ((v : ℕ), 0)).1 = right → (klein && right) = false →
      (∃ κ, modelTest c v (smallModel klein right) (smallTargets c v klein right) κ = true) →
      ∃ κ, smallKindTest c v κ = true by
    rcases h with ⟨hb, hm0, ι, a, t, rfl, hK, ha, ht, hpar⟩ | ⟨hcusp, ι, r, rfl, hinj, hC, hpar⟩ |
      ⟨hb, -, ι, g, rfl, hM, hodd, w, hw, hwval⟩
    · obtain ⟨ι₀, h0, h1, hK₀⟩ := exists_isKleinVertex_listed
      obtain ⟨φ, -, hφa, hφt⟩ := hK₀.exists_equiv hK 1 1
      rw [Units.val_one, zpow_one] at hφa hφt
      refine key true false (by simp [hb]) hmk.1 rfl
        (exists_modelTest hχ (M := smallModel true false)
        (vs := smallTargets c v true false) φ
        (by simp [smallModel, smallTargets, EndWords.gens, hmk.1, hm0]) (fun i hi => ?_)
        fun p hp => ?_)
      · simp only [smallModel, cond_true, List.length_cons, List.length_nil] at hi
        simp only [smallModel, smallTargets, cond_true, EndWords.gens, hmk.1, cond_false, hm0,
          Bool.true_or, List.append_nil]
        interval_cases i
        · exact hφa.trans (ha.symm.trans hmk.2.1)
        · refine Eq.trans ?_ (hφt.trans (ht.symm.trans hmk.2.2))
          exact congrArg φ (listedVal_append (P := kleinPresentation) [(1, true)] [(1, true)])
      · simp only [smallModel, cond_true, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> exact hpar _
    · have hk : (c.kind v).2.2 = some false ∧ (c.1.endWords ((v : ℕ), 0)).1 = false := by
        simpa [PieceCode.isCusp] using hcusp
      obtain ⟨ι₀, h0, h1, hinj₀, hC₀⟩ := exists_isMirroredCusp_listed
      obtain ⟨φ, hφr, hφ⟩ := hC₀.exists_equiv_torusMap hinj₀ hC hinj (M := 1) (by simp)
      have hφι : ∀ y, φ (ι₀ y) = ι y := fun y => by
        simpa [GraphSystems.torusMap_one] using DFunLike.congr_fun hφ y
      refine key false false (by simp [hk.1]) hk.2 rfl
        (exists_modelTest hχ (M := smallModel false false)
        (vs := smallTargets c v false false) φ
        (by simp [smallModel, smallTargets, EndWords.gens, hk.2]) (fun i hi => ?_) fun p hp => ?_)
      · simp only [smallModel, cond_false, List.length_cons, List.length_nil] at hi
        simp only [smallModel, smallTargets, cond_false, EndWords.gens, hk.2, Bool.or_self,
          List.append_nil]
        interval_cases i
        · exact (congrArg φ h0.symm).trans ((hφι _).trans hmk.2.1)
        · exact (congrArg φ h1.symm).trans ((hφι _).trans hmk.2.2)
      · simp only [smallModel, cond_false, List.mem_cons, List.not_mem_nil, or_false] at hp
        have hr : χ (c.1.toGraphCode.incl v r) ≠ 1 := fun e => hC.not_mem ((hpar r).1 e)
        rcases hp with rfl | rfl | rfl
        · exact (hpar _).2 ⟨firstVec, (hφι _).symm.trans (congrArg φ h0)⟩
        · exact (hpar _).2 ⟨secondVec, (hφι _).symm.trans (congrArg φ h1)⟩
        · exact (congrArg (fun z => χ (c.1.toGraphCode.incl v z)) hφr).trans
            ((show ∀ a : Multiplicative (ZMod 2), a ≠ 1 → a = parityVal true by decide) _ hr)
    · obtain ⟨ι₀, h0, h1, h2, hM₀⟩ := exists_isMoebiusVertex_listed
      obtain ⟨φ, -, hφ, hφg⟩ := hM₀.exists_equiv_annulusMap hM 1 1
      have hφι : ∀ y, φ (ι₀ y) = ι y := fun y => by
        simpa [annulusMap_one] using DFunLike.congr_fun hφ y
      refine key false true (by simp [hb]) hmk.1 rfl
        (exists_modelTest hχ (M := smallModel false true)
        (vs := smallTargets c v false true) φ
        (by simp [smallModel, smallTargets, EndWords.gens, hmk.1, hw]) (fun i hi => ?_)
        fun p hp => ?_)
      · simp only [smallModel, cond_false, cond_true, List.length_cons, List.length_nil] at hi
        simp only [smallModel, smallTargets, cond_false, EndWords.gens, hmk.1, cond_true, hw,
          Bool.false_or, List.cons_append, List.nil_append]
        interval_cases i
        · exact (congrArg φ ((listedVal_append _ _).trans h0.symm)).trans ((hφι _).trans hmk.2.1)
        · exact (congrArg φ h1.symm).trans ((hφι _).trans hmk.2.2.1)
        · exact (congrArg φ h2.symm).trans ((hφι _).trans hmk.2.2.2)
        · exact (congrArg φ h1.symm).trans ((hφι _).trans hwval.symm)
      · simp only [smallModel, cond_false, cond_true, List.mem_cons, List.not_mem_nil, or_false]
          at hp
        subst hp
        exact (congrArg (fun z => χ (c.1.toGraphCode.incl v z))
          ((congrArg φ h1.symm).trans (hφι _))).trans
          ((show ∀ a : Multiplicative (ZMod 2), a ≠ 1 → a = parityVal true by decide) _ (hodd 0))
  intro klein right hk hr hkr ⟨κ, hκ⟩
  refine ⟨κ, ?_⟩
  simp only [smallKindTest, hs, hf, Option.isNone_none, hk, hr, hκ, hkr, Bool.not_false,
    Bool.and_self]

end LowDimensionalTopology.Refuter
