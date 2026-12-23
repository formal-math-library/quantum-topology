import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Change.WordAutomorphism
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TupleDegree.Composition
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.HandleConj
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.HandleSign
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.WordDegree

/-!
# The degree of the handle map of a difference near commutator `-1`

On tuples whose first handle is on the positive sides of the gauge the gauge is trivial and the
commutator is `-1` only at the handle `(i, j)`. So the degree there of the handle map of a
difference is the sign of the handle map times the degree of the difference, which a homotopy of
the first map to a word map makes a determinant of exponent sums.

## Main results

* `Canon.CassonHeegaard.handleMap_update_unit`
* `Canon.CassonHeegaard.tupleDegree_handleMap_differenceMap`
-/

noncomputable section

open Matrix Set Function
open scoped commutatorElement ContDiff

namespace Canon.CassonHeegaard

open QuaternionExample (unit coe_unit)

variable {g : ℕ} {i₀ : Fin g}

/-- The handle map takes the tuple with first handle `(i, j)`, trivial elsewhere, to the tuple
with commutator `-1`. -/
theorem handleMap_update_unit (hi₀ : (i₀ : ℕ) = 0) :
    handleMap (update (update (1 : SUTwoTuple (Fin g × Fin 2)) (i₀, 0) (unit 0)) (i₀, 1) (unit 1)) =
      update (1 : SUTwoTuple (Fin g × Fin 2)) (i₀, 1) negOne := by
  have hI : gauge (unit 0) (unit 1) = 1 := (gauge_eq_one_iff _ _).2 (funext fun l => by
    fin_cases l <;> simp [gaugeVector, firstRow, suTwoUnit])
  have hC : ⁅unit 0, unit 1⁆ = negOne := firstRow_injective (by
    rw [firstRow_commutator hI]
    simp [firstRow, suTwoUnit, negOne, ofRow])
  funext ⟨i, b⟩
  by_cases hi : (i : ℕ) = 0
  · obtain rfl : i = i₀ := Fin.ext (hi.trans hi₀.symm)
    fin_cases b <;> simp [handleMap, hi₀, hI, hC]
  · have hne : i ≠ i₀ := fun h => hi (h ▸ hi₀)
    simp [handleMap, hi, hne]

/-- Near commutator `-1` the degree of the handle map of a difference is its sign times the
determinant of the exponent sums of words to which the first map is homotopic. -/
theorem tupleDegree_handleMap_differenceMap (hi₀ : (i₀ : ℕ) = 0) {d : ℝ} (hd : 0 < d) {σ : ℤ}
    (hσ : ∀ x : SUTwoTuple (Fin g × Fin 2), InGauge (x (i₀, 0)) (x (i₀, 1)) →
      halfTrace ⁅x (i₀, 0), x (i₀, 1)⁆ < d - 1 →
      (SignType.sign (differentialMatrix handleMap x).det : ℤ) = σ)
    {F : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)} (hF : IsSmoothFamily F)
    {R : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
    (hR : IsSmoothFamily fun _ => R) {w : Fin g × Fin 2 → FreeGroup (Fin g × Fin 2)}
    (hw : differenceMap (F 0) R = wordMap w) :
    tupleDegree (fun z => handleMap (differenceMap (F 1) R z))
        {z | halfTrace ⁅F 1 z (i₀, 0), F 1 z (i₀, 1)⁆ < d - 1 ∧
          0 < (firstRow (F 1 z (i₀, 0))).1.im ∧ 0 < (firstRow (F 1 z (i₀, 1))).2.re}
        (update (1 : SUTwoTuple (Fin g × Fin 2)) (i₀, 1) negOne) =
      σ * (exponentMatrix w).det := by
  classical
  have := CharacterVariety.compactSpace_suTwo
  have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
  obtain rfl : i₀ = ⟨0, hg⟩ := Fin.ext hi₀
  set x₀ : SUTwoTuple (Fin g × Fin 2) :=
    update (update (1 : SUTwoTuple (Fin g × Fin 2)) (⟨0, hg⟩, 0) (unit 0)) (⟨0, hg⟩, 1) (unit 1)
  set c₁ : SUTwoTuple (Fin g × Fin 2) := update 1 (⟨0, hg⟩, 1) negOne
  have hx₀ : handleMap x₀ = c₁ := handleMap_update_unit hi₀
  set Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2) :=
    fun t => differenceMap (F t) R
  have hΦ : IsSmoothFamily Φ := hF.differenceMap hR
  have hΦ1 : IsSmoothFamily fun _ => Φ 1 := fun i => (hΦ i).reparam contDiff_const
  have hγ : IsSmoothFamily fun _ => handleMap (g := g) := isSmoothFamily_handleMap
  set U₀ : Set (SUTwoTuple (Fin g × Fin 2)) := {x | halfTrace ⁅x (⟨0, hg⟩, 0), x (⟨0, hg⟩, 1)⁆ <
    d - 1 ∧ 0 < (firstRow (x (⟨0, hg⟩, 0))).1.im ∧ 0 < (firstRow (x (⟨0, hg⟩, 1))).2.re}
  have hW : {z | halfTrace ⁅F 1 z (⟨0, hg⟩, 0), F 1 z (⟨0, hg⟩, 1)⁆ < d - 1 ∧
      0 < (firstRow (F 1 z (⟨0, hg⟩, 0))).1.im ∧ 0 < (firstRow (F 1 z (⟨0, hg⟩, 1))).2.re} =
      Φ 1 ⁻¹' U₀ := by
    ext z
    simp [Φ, U₀, differenceMap]
  have hU₀ : IsOpen U₀ := by
    have hrow : ∀ a b, Continuous fun A : SUTwoGroup => (A : Matrix (Fin 2) (Fin 2) ℂ) a b :=
      fun a b => continuous_subtype_val.matrix_elem a b
    have hc : Continuous fun x : SUTwoTuple (Fin g × Fin 2) =>
        halfTrace ⁅x (⟨0, hg⟩, 0), x (⟨0, hg⟩, 1)⁆ := by
      refine Complex.continuous_re.comp ((hrow 0 0).comp ?_)
      simp only [commutatorElement_def]
      fun_prop
    exact IsOpen.and (isOpen_lt hc continuous_const) (IsOpen.and
      (isOpen_lt continuous_const (Complex.continuous_im.comp
        ((hrow 0 0).comp (continuous_apply ((⟨0, hg⟩ : Fin g), (0 : Fin 2))))))
      (isOpen_lt continuous_const (Complex.continuous_re.comp
        ((hrow 0 1).comp (continuous_apply ((⟨0, hg⟩ : Fin g), (1 : Fin 2)))))))
  have hhalf : halfTrace negOne = -1 := halfTrace_neg_one coe_negOne
  have hInG : InGauge (x₀ (⟨0, hg⟩, 0)) (x₀ (⟨0, hg⟩, 1)) := by
    have h := congrFun hx₀ (⟨0, hg⟩, 0)
    simp [handleMap, c₁] at h
    refine ⟨h, ?_, ?_⟩ <;> simp [x₀, firstRow, suTwoUnit]
  have hC₀ : halfTrace ⁅x₀ (⟨0, hg⟩, 0), x₀ (⟨0, hg⟩, 1)⁆ < d - 1 := by
    have h := congrFun hx₀ (⟨0, hg⟩, 1)
    simp [handleMap, c₁] at h
    rw [h, hhalf]
    linarith
  have hx₀U : x₀ ∈ U₀ := ⟨hC₀, hInG.2.1, hInG.2.2⟩
  have hdet : (differentialMatrix handleMap x₀).det ≠ 0 :=
    det_differentialMatrix_handleMap_ne_zero hg (by simp [x₀]) (by simp [x₀])
  obtain ⟨V, hV, hx₀V, hinj, hdetV⟩ := exists_injOn_nhds hγ hdet
  set U := V ∩ U₀
  have huniq : ∀ x ∈ U₀, handleMap x = c₁ → x = x₀ := by
    intro x hx e
    refine eq_of_handleMap_eq hg ⟨?_, hx.2.1, hx.2.2⟩ hInG (e.trans hx₀.symm)
    simpa [handleMap, c₁] using congrFun e (⟨0, hg⟩, 0)
  have hsol : Φ 1 ⁻¹' U₀ ∩ (handleMap ∘ Φ 1) ⁻¹' {c₁} =
      Φ 1 ⁻¹' {x₀} := by
    ext z
    exact ⟨fun hz => huniq _ hz.1 hz.2, fun hz => by
      rw [mem_preimage, mem_singleton_iff] at hz
      exact ⟨show Φ 1 z ∈ U₀ by rw [hz]; exact hx₀U,
        show handleMap (Φ 1 z) = _ by rw [hz, hx₀]⟩⟩
  have hcpt : IsCompact (Φ 1 ⁻¹' {x₀}) :=
    (isClosed_singleton.preimage hΦ1.continuous).isCompact
  rw [hW, show (fun z => handleMap (differenceMap (F 1) R z)) = handleMap ∘ Φ 1 from rfl]
  have hsub : Φ 1 ⁻¹' {x₀} ⊆ univ ∩ Φ 1 ⁻¹' U := fun z hz => ⟨trivial, by
    rw [mem_preimage, mem_singleton_iff] at hz
    show Φ 1 z ∈ U
    rw [hz]
    exact ⟨hx₀V, hx₀U⟩⟩
  have hopen : IsOpen (univ ∩ Φ 1 ⁻¹' U) :=
    isOpen_univ.inter ((hV.inter hU₀).preimage hΦ1.continuous)
  rw [tupleDegree_mono (φ := handleMap ∘ Φ 1) (hU₀.preimage hΦ1.continuous) hopen
      (fun z hz => hz.2.2) (hγ.comp hΦ1) (hsol ▸ hcpt) (hsol ▸ hsub),
    tupleDegree_comp_left hγ hΦ1 (hV.inter hU₀) (hinj.mono inter_subset_left)
      (fun x hx => hdetV x hx.1) ⟨hx₀V, hx₀U⟩ hx₀ isOpen_univ
      (by rwa [inter_eq_right.2 hsub]),
    hσ x₀ hInG hC₀,
    ← tupleDegree_mono isOpen_univ hopen (subset_univ _) hΦ1 (by rwa [univ_inter])
      (inter_subset_right.trans hsub)]
  congr 1
  have hhom := tupleDegree_eq_of_homotopy (𝒲 := univ) (γ := fun _ => x₀) hΦ contDiff_const
    isOpen_univ (by
      refine (isCompact_Icc.prod isCompact_univ).of_isClosed_subset ?_ fun p hp => ⟨hp.1, trivial⟩
      exact (isClosed_Icc.preimage continuous_fst).inter
        (isClosed_univ.inter (isClosed_eq hΦ.continuous_uncurry continuous_const)))
  simp only [preimage_univ, show Φ 0 = wordMap w from hw] at hhom
  rw [← hhom, tupleDegree_wordMap (Fintype.equivFin _) w]
  congr 1
  ext i k
  simp only [exponentMatrix, Matrix.of_apply]
  induction w i using FreeGroup.induction_on with
  | C1 => simp [exponentSum]
  | of j => simp [exponentSum]
  | inv_of j h => simp_all [exponentSum]
  | mul a b ha hb => simp_all [exponentSum]

end Canon.CassonHeegaard

end
