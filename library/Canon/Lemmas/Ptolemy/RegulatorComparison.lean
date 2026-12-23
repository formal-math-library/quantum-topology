/-
The chain map of coset tuples whose value is the regulator up to faces.
-/
import Canon.Lemmas.Ptolemy.CocycleVanishing
import Canon.Lemmas.Ptolemy.CosetChainMap
import Canon.Lemmas.Ptolemy.Hexagon.Quadruple
import Canon.Lemmas.Ptolemy.Hexagon.TupleFaces

/-!
# The comparison of the cocycle with the regulator

If the defect of decorated tetrahedra is constant along paths it vanishes, since the five fillings
over the faces of five cosets in general position form a cycle relative to cosets. Then the chain
map given by the edges and faces with principal logarithms has as value in degree three the
regulator of the classes, up to the corrections of the faces.

## Main results

* `Ptolemy.chainDefect_eq_zero`: the vanishing.
* `Ptolemy.exists_comparisonMap`: the chain map.
-/

noncomputable section

open Matrix SingularSubdivision CubeTriangulation Finset
open scoped Real ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

namespace Ptolemy

open EquivariantChain Jet

variable {n : ℕ}


/-- The principal logarithms restrict to those of the faces. -/
theorem faceLogs_log_cosetDet (q : Fin 4 → Coset n) (a : Fin 4) :
    faceLogs (fun p : Index n => Complex.log (cosetDet q p.1)) a =
      cosetTripleLog (q ∘ a.succAbove) := by
  funext t
  have ht : ∑ i, (Fin.insertNth (α := fun _ => ℕ) a 0 t.val : Fin 4 → ℕ) i = n := by
    rw [Fin.sum_univ_succAbove _ a]
    simp [t.property.1]
  have hne : ∀ i, (Fin.insertNth (α := fun _ => ℕ) a 0 t.val : Fin 4 → ℕ) i ≠ n := by
    intro i hi
    have h3 := t.property.1
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨j, rfl⟩
    · simp only [Fin.insertNth_apply_same] at hi
      exact t.property.2 0 (by rw [Fin.sum_univ_three] at h3; omega)
    · exact t.property.2 j (by simpa using hi)
  rw [faceLogs, indexLog, dif_pos ⟨ht, hne⟩, cosetTripleLog]
  refine congrArg Complex.log (Eq.symm ?_)
  have hsum : t.val 0 + t.val 1 + t.val 2 = n := (Fin.sum_univ_three t.val).symm.trans t.property.1
  refine (tripleDet_cosetCols (q := q) (Fin.strictMono_succAbove a (show (0 : Fin 3) < 1 by decide))
    (Fin.strictMono_succAbove a (show (1 : Fin 3) < 2 by decide)) hsum).trans ?_
  congr 1
  funext k
  rcases Fin.eq_self_or_eq_succAbove a k with rfl | ⟨j, rfl⟩
  · simp [(Fin.succAbove_ne _ _).symm]
  · fin_cases j <;> simp

/-- The principal logarithms are logarithms. -/
theorem isCosetLog_log {q : Fin 4 → Coset n}
    (hq : ∀ t : Fin 4 → ℕ, ∑ i, t i = n → cosetDet q t ≠ 0) :
    IsCosetLog q fun p => Complex.log (cosetDet q p.1) :=
  fun p => Complex.exp_log (hq p.1 p.2.1)

/-- The filling of the sphere with principal logarithms. -/
def principalFilling (q : Fin 4 → Coset n) : CosetChains n 3 :=
  CosetChains.ofChain n 3
    (filling (fun i => (q i).out) fun p => Complex.log (cosetDet q p.1))

/-- Relative to cosets the sphere is bounded by the four faces. -/
theorem boundary_principalFilling {q : Fin 4 → Coset n}
    (hq : ∀ t : Fin 4 → ℕ, ∑ i, t i = n → cosetDet q t ≠ 0) :
    CosetChains.boundary n 2 (principalFilling q) =
      ∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) • cosetFace (q ∘ a.succAbove) := by
  have hℓ : IsCosetLog (fun i => (((q i).out : SpecialLinearGroup (Fin n) ℂ) : Coset n))
      fun p => Complex.log (cosetDet q p.1) := by
    simpa only [QuotientGroup.out_eq'] using isCosetLog_log hq
  have hv : ∀ v, CosetChains.ofChain n 2
      (triangleChain (vertexTriangle (fun i => (q i).out) v)) = 0 := fun v => by
    refine CosetChains.ofChain_succ_single_eq_zero n 1 _ fun s t => ?_
    have h : ∀ x, (vertexTriangle (fun i => (q i).out) v x : Coset n) =
        (cornerFrame (fun i => (q i).out) v (v.succAbove 0) : Coset n) := fun x =>
      (coset_eq_of_sameCoset (sameCoset_triangleMat
        (by rw [Matrix.SpecialLinearGroup.det_coe]; exact isUnit_one)
        (sameCoset_cornerFrame _ _ _ _) (sameCoset_cornerFrame _ _ _ _) x)).symm
    exact (h _).trans (h _).symm
  rw [principalFilling, CosetChains.boundary_ofChain_apply, sbdry_filling hℓ, sphere, map_sub,
    map_sum, map_sum]
  simp only [map_zsmul, hv, smul_zero, Finset.sum_const_zero, sub_zero, faceLogs_log_cosetDet]
  rfl

/-- Alternating sums of the faces of the faces of five vanish. -/
theorem sum_sum_face_eq_zero {X A : Type*} [AddCommGroup A] (Φ : (Fin 3 → X) → A)
    (Q : Fin 5 → X) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • ∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) •
      Φ ((Q ∘ i.succAbove) ∘ a.succAbove) = 0 := by
  refine Eq.trans ?_ (DecoratedSimplex.sum_sum_succAbove fun e : Fin 3 → Fin 5 => Φ (Q ∘ e))
  simp only [Finset.smul_sum, smul_smul]
  rfl

/-- A generic five-tuple. -/
theorem exists_mem_cosetTuples_four :
    ∃ Q : Fin 5 → Coset n,
      (cosetTuples (G := SpecialLinearGroup (Fin n) ℂ) (n := n) fun a => ⟨a, fun _ => rfl⟩).mem
        4 Q := by
  set T := cosetTuples (G := SpecialLinearGroup (Fin n) ℂ) (n := n) fun a => ⟨a, fun _ => rfl⟩
  have step : ∀ k, (∃ x, T.mem k x) → ∃ x, T.mem (k + 1) x := by
    rintro k ⟨x, hx⟩
    obtain ⟨y, hy⟩ := T.exists_cone {x} (by simpa using hx)
    exact ⟨_, hy x (Finset.mem_singleton_self x)⟩
  exact step 3 (step 2 (step 1 (step 0 ⟨_, T.single_mem ((1 : SpecialLinearGroup (Fin n) ℂ) : _)⟩)))

/-- **The defect vanishes** when it is constant along paths. -/
theorem chainDefect_eq_zero (hn : 2 ≤ n)
    (hpath : IsPathConstant (n := n) fun q ℓ => chainDefect (fun i => (q i).out) ℓ)
    {q : Fin 4 → Coset n} {ℓ : Index n → ℂ} (hℓ : IsCosetLog q ℓ) :
    chainDefect (fun i => (q i).out) ℓ = 0 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨Q, hQ⟩ := exists_mem_cosetTuples_four (n := n)
  have hface : ∀ i : Fin 5, ∀ t : Fin 4 → ℕ, ∑ l, t l = n → cosetDet (Q ∘ i.succAbove) t ≠ 0 :=
    fun i => (cosetTuples_mem_three_iff _).1
      ((cosetTuples (G := SpecialLinearGroup (Fin n) ℂ) (n := n)
        fun a => ⟨a, fun _ => rfl⟩).comp_mem _
        (Fin.strictMono_succAbove i) hQ)
  refine eq_zero_of_pathConstant_of_fiveTerm hpath hface ?_ hℓ
  have hvalue : ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) •
      CosetChains.value n (principalFilling (Q ∘ i.succAbove)) = 0 := by
    have h : CosetChains.boundary n 2
        (∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • principalFilling (Q ∘ i.succAbove)) = 0 := by
      simp only [map_sum, map_zsmul, boundary_principalFilling (hface _)]
      exact sum_sum_face_eq_zero cosetFace Q
    obtain ⟨u, hu⟩ := CosetChains.exists_boundary_eq n 2 _ h
    simp only [← map_zsmul, ← map_sum, ← hu]
    exact CosetChains.value_boundary n u
  have hreg : ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) •
      ExtendedBloch.regulatorHom (cosetClass (Q ∘ i.succAbove)) = 0 := by
    simp only [← map_zsmul, ← map_sum, sum_cosetClass_eq_zero_of_mem hn Q hQ, map_zero]
  simp only [principalFilling, CosetChains.value_ofChain] at hvalue
  simp only [chainDefect, faceLogs_log_cosetDet, logRegulator_log hn, smul_sub,
    Finset.sum_sub_distrib, hvalue, hreg, sum_sum_face_eq_zero (fun x => faceCorrection
      (cosetTripleLog x)) Q, sub_zero]

/-- **The comparison map**: a chain map of generic tuples whose value in degree three is the
regulator of the classes up to an invariant function of the faces. -/
theorem exists_comparisonMap (hn : 2 ≤ n)
    (hpath : IsPathConstant (n := n) fun q ℓ => chainDefect (fun i => (q i).out) ℓ) :
    ∃ (ψ : ∀ k, (cosetTuples (G := SpecialLinearGroup (Fin n) ℂ) (n := n)
        fun a => ⟨a, fun _ => rfl⟩).Simplex k →
        CosetChains n k)
      (η : (Fin 3 → Coset n) → ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)),
      EquivariantChain.IsChainMap (G := SpecialLinearGroup (Fin n) ℂ)
        (fun k x => (cosetTuples (G := SpecialLinearGroup (Fin n) ℂ) (n := n)
          fun a => ⟨a, fun _ => rfl⟩).boundary k
          (Finsupp.single x 1))
        (CosetChains.boundary n) ψ ∧
      (∀ y, ψ 0 ⟨fun _ => y, CuspChains.TupleSystem.single_mem _ y⟩ = CosetChains.point n y) ∧
      (∀ (a : SpecialLinearGroup (Fin n) ℂ) y, η (a • y) = η y) ∧
      ∀ x, CosetChains.value n (ψ 3 x) = ExtendedBloch.regulatorHom (cosetClass x.1) +
        ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • η (x.1 ∘ i.succAbove) := by
  set T := cosetTuples (G := SpecialLinearGroup (Fin n) ℂ) (n := n) fun a => ⟨a, fun _ => rfl⟩
  have hpair : ∀ x : T.Simplex 1, ∀ i j, i + j = n → cosetPairDet (x.1 0) (x.1 1) i j ≠ 0 := by
    intro x i j hij
    have ht : ∑ l, (Pi.single 0 i + Pi.single 1 j : Fin 4 → ℕ) l = n := by
      simp [Finset.sum_add_distrib, hij]
    refine (tripleDet_cosetCols_pair (q := ![x.1 0, x.1 1, x.1 1, x.1 1]) (i := 0) (j := 1)
      (by decide) 0 hij).trans_ne ((cosetDet_ne_zero_iff _ ht).2 (top_le_iff.1 ?_))
    refine (x.2 ![i, j] (by simpa using hij)).ge.trans (iSup_le fun l => ?_)
    fin_cases l
    · exact le_trans (le_of_eq (by simp)) (le_iSup _ (0 : Fin 4))
    · exact le_trans (le_of_eq (by simp)) (le_iSup _ (1 : Fin 4))
  have hlin : ∀ {k} (f : T.Simplex k → CosetChains n k) (x : T.Simplex (k + 1)),
      Finsupp.linearCombination ℤ f (T.boundary k (Finsupp.single x 1)) =
        ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • f (T.face x i) := fun f x => by
    simp only [CuspChains.TupleSystem.boundary_single, map_sum, map_smul,
      Finsupp.linearCombination_single, one_smul]
  obtain ⟨ψ, hψ, hψ₀, -, hψ₂⟩ := CosetChains.exists_chainMap
    (fun x : T.Simplex 1 => cosetEdge (x.1 0) (x.1 1)) (fun x : T.Simplex 2 => cosetFace x.1)
    (fun a x => cosetEdge_smul a (hpair x)) (fun a x => cosetFace_smul a x.2)
    (fun x => boundary_cosetEdge (hpair x))
    (fun x => by
      rw [boundary_cosetFace x.2, hlin]
      rfl)
  refine ⟨ψ, fun x => faceCorrection (cosetTripleLog x), hψ, fun y => hψ₀ _,
    fun a y => congrArg faceCorrection (cosetTripleLog_smul a y), fun x => ?_⟩
  have hq := (cosetTuples_mem_three_iff _).1 x.2
  have hd : CosetChains.boundary n 2 (ψ 3 x - principalFilling x.1) = 0 := by
    rw [map_sub, hψ.comm, hlin, hψ₂, boundary_principalFilling hq]
    exact sub_self _
  obtain ⟨u, hu⟩ := CosetChains.exists_boundary_eq n 2 _ hd
  have hval : CosetChains.value n (ψ 3 x) = CosetChains.value n (principalFilling x.1) := by
    rw [← sub_eq_zero, ← map_sub, ← hu, CosetChains.value_boundary]
  have h0 := chainDefect_eq_zero hn hpath (isCosetLog_log hq)
  rw [chainDefect] at h0
  simp only [faceLogs_log_cosetDet, logRegulator_log hn, sub_eq_zero] at h0
  rw [hval, principalFilling, CosetChains.value_ofChain, ← h0]
  abel

end Ptolemy

end
