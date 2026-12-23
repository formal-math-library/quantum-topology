import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Balanced
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.FromDegree
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.GlobalBasis
import Canon.Other.Proofs.QuantumGroup.Crystal.Global

/-!
# The global bases of `U⁻` and of `V(λ)`

For a labelling of `B(∞)` by its own elements, compatible with every `V(λ)`, the global vectors of
the labels are a basis of `f` and the images of those of the surviving labels one of `V(λ)`, so
both triples are balanced and these bases consist of the global elements.

## Main statements

* `Canon.NegativeHalf.dividedPowerForm_eq_span_integralForm`
* `Canon.NegativeHalf.CrystalLabelling.isBalanced_and_exists_globalFamily`
* `Canon.NegativeHalf.CrystalLabelling.isBalanced_and_exists_globalFamily_module`
-/

noncomputable section

namespace Canon

open CrystalLattice QuantumGroup

variable {I : Type*} {D : CartanDatum I}

lemma integralLaurentHom_mem_rationalLaurent (p : LaurentPolynomial ℤ) :
    integralLaurentHom p ∈ rationalLaurent :=
  mem_rationalLaurent_of_mem_integralLaurent ⟨p, rfl⟩

namespace NegativeHalf

/-- The integral form lies in the `ℚ[q, q⁻¹]`-form. -/
lemma mem_dividedPowerForm_of_mem_integralForm {x : NegativeHalf D} (hx : x ∈ integralForm D) :
    x ∈ dividedPowerForm D rationalLaurent := by
  show x ∈ Algebra.adjoin _ _
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact Algebra.subset_adjoin hy
  | algebraMap p =>
    rw [algebraMap_laurent]
    exact Subalgebra.algebraMap_mem _
      (⟨_, integralLaurentHom_mem_rationalLaurent p⟩ : rationalLaurent)
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

/-- The `ℚ[q, q⁻¹]`-form is the span of the integral form. -/
lemma dividedPowerForm_eq_span_integralForm :
    dividedPowerForm D rationalLaurent =
      Submodule.span rationalLaurent (integralForm D : Set (NegativeHalf D)) := by
  refine le_antisymm ?_
    (Submodule.span_le.2 fun x hx => mem_dividedPowerForm_of_mem_integralForm hx)
  rw [dividedPowerForm, Algebra.adjoin_eq_span]
  refine Submodule.span_mono fun x hx => ?_
  have h : Submonoid.closure _ ≤ (integralForm D).toSubsemiring.toSubmonoid :=
    Submonoid.closure_le.2 Algebra.subset_adjoin
  exact h hx

/-- The integral form spans `f` over `ℚ(q)`. -/
lemma span_integralForm_eq_top :
    Submodule.span (RatFunc ℚ) (integralForm D : Set (NegativeHalf D)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  induction x using NegativeHalf.induction_left with
  | one => exact Submodule.subset_span (one_mem _)
  | theta i x ih =>
    induction ih using Submodule.span_induction with
    | mem y hy =>
      refine Submodule.subset_span (mul_mem ?_ hy)
      rw [← dividedPower_one i]
      exact dividedPower_mem_integralForm i 1
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
    | smul c u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
  | add a b ha hb => exact add_mem ha hb
  | smul c a ha => exact Submodule.smul_mem _ c ha

end NegativeHalf

lemma mem_span_rationalLaurent_of_mem_span_integralLaurent {M : Type*} [AddCommGroup M]
    [Module (RatFunc ℚ) M] {T : Set M} {x : M} (hx : x ∈ Submodule.span integralLaurent T) :
    x ∈ Submodule.span rationalLaurent T := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => simp
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul c a _ ha =>
    exact Submodule.smul_mem _
      (⟨_, mem_rationalLaurent_of_mem_integralLaurent c.2⟩ : rationalLaurent) ha

namespace NegativeHalf.CrystalLabelling

variable (C : CrystalLabelling D (crystalSet D)) (H : ∀ n, C.IsCompatible n)
  (hvec : ∀ b : crystalSet D,
    ∃ m : C.vec b ∈ crystalLattice D, reduce (⟨C.vec b, m⟩ : crystalLattice D) = b.1)

include H

lemma integralForm_subset_span_globalVec :
    (integralForm D : Set (NegativeHalf D)) ⊆
      Submodule.span rationalLaurent (Set.range (C.globalVec H)) := fun _ hx =>
  mem_span_rationalLaurent_of_mem_span_integralLaurent (C.mem_span_globalVec H hx)

lemma span_globalVec_eq_dividedPowerForm :
    Submodule.span rationalLaurent (Set.range (C.globalVec H)) =
      dividedPowerForm D rationalLaurent := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨b, rfl⟩
    exact mem_dividedPowerForm_of_mem_integralForm (C.isGlobal_globalVec H b).mem_integralForm
  · rw [dividedPowerForm_eq_span_integralForm, Submodule.span_le]
    exact C.integralForm_subset_span_globalVec H

lemma span_globalVec_eq_top :
    Submodule.span (RatFunc ℚ) (Set.range (C.globalVec H)) = ⊤ := by
  rw [← top_le_iff, ← span_integralForm_eq_top, Submodule.span_le]
  exact (C.integralForm_subset_span_globalVec H).trans
    (Submodule.span_le_restrictScalars rationalLaurent (RatFunc ℚ) _)

lemma span_globalVec_eq_crystalLattice :
    Submodule.span regularAtZero (Set.range (C.globalVec H)) = crystalLattice D := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx =>
    ((C.isNearlyOrthonormal_globalVec H).mem_iff
      (by rw [C.span_globalVec_eq_top H]; trivial)).2 (C.bilin_mem hx hx)
  rintro _ ⟨b, rfl⟩
  exact (C.isGlobal_globalVec H b).mem

include hvec

lemma reduce_globalVec (b : crystalSet D) :
    reduce (⟨_, (C.isGlobal_globalVec H b).mem⟩ : crystalLattice D) = b.1 := by
  obtain ⟨m, hm⟩ := hvec b
  exact (reduce_eq_reduce_iff.2 (C.isGlobal_globalVec H b).sub_mem).trans hm

/-- The triple of `U⁻` is balanced, and its global elements are bases. -/
theorem isBalanced_and_exists_globalFamily :
    IsBalanced (dividedPowerForm D rationalLaurent) (crystalLattice D)
        (bar '' (crystalLattice D : Set (NegativeHalf D))) ∧
      ∃ G : crystalSet D → NegativeHalf D,
        (∀ b : crystalSet D, IsGlobalElement bar (dividedPowerForm D rationalLaurent : Set _)
            (crystalLattice D) b.1 (G b) ∧
          ∀ x, IsGlobalElement bar (dividedPowerForm D rationalLaurent : Set _)
            (crystalLattice D) b.1 x → x = G b) ∧
        (LinearIndependent rationalLaurent G ∧
          Submodule.span rationalLaurent (Set.range G) = dividedPowerForm D rationalLaurent) ∧
        LinearIndependent (RatFunc ℚ) G ∧ Submodule.span (RatFunc ℚ) (Set.range G) = ⊤ := by
  let B := Module.Basis.mk (C.isNearlyOrthonormal_globalVec H).linearIndependent
    (C.span_globalVec_eq_top H).ge
  have hB : ⇑B = C.globalVec H := Module.Basis.coe_mk _ _
  refine exists_globalFamily B (β := (bar (D := D)).toAddMonoidHom) bar_toAddMonoidHom_smul
    (fun b => by rw [hB]; exact (C.isGlobal_globalVec H b).bar_eq)
    (by rw [hB, C.span_globalVec_eq_dividedPowerForm H])
    (by rw [hB, C.span_globalVec_eq_crystalLattice H])
    (fun b => by rw [hB]; exact (C.isGlobal_globalVec H b).mem) (Set.ext fun z => ?_)
  simp only [hB, C.reduce_globalVec H hvec, Set.mem_range]
  exact ⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩

variable (n : I → ℕ)

/-- The image of a global vector is congruent to every word of its class. -/
lemma projHighestWeight_globalVec_sub_wordVector (hD : ∀ η, IsCrystalDegree D η)
    {b : crystalSet D} {w : List I}
    (hw : reduce ⟨_, foldr_mem_wordLattice (kashiwaraF D) 1 w⟩ = b.1) :
    projHighestWeight D n (C.globalVec H b) - QuantumGroup.wordVector D n w ∈
      qMul (highestWeightCrystalLattice D n) := by
  have h1 := (H n).projHighestWeight_mem_qMul
    (reduce_eq_reduce_iff.1 ((C.reduce_globalVec H hvec b).trans hw.symm))
  rw [map_sub] at h1
  have h2 := add_mem h1 (proj_wordVector_sub hD n w)
  rwa [NegativeHalf.wordVector, sub_add_sub_cancel] at h2

omit hvec in
lemma projHighestWeight_globalVec_sub_vec (b : crystalSet D) :
    projHighestWeight D n (C.globalVec H b) - projHighestWeight D n (C.vec b) ∈
      qMul (highestWeightCrystalLattice D n) := by
  rw [← map_sub]
  exact (H n).projHighestWeight_mem_qMul (C.isGlobal_globalVec H b).sub_mem

omit hvec in
lemma isNearlyOrthonormal_projHighestWeight_globalVec :
    IsNearlyOrthonormal (polarisation D n)
      fun b : C.surviving n => projHighestWeight D n (C.globalVec H b) :=
  (H n).orth.of_congr (fun _ hv _ hw => (H n).bilin_mem hv hw)
    (fun _ => (H n).projHighestWeight_mem (C.vec_mem _))
    fun b => C.projHighestWeight_globalVec_sub_vec H n b

omit hvec in
lemma projHighestWeight_mem_span_globalVec {x : NegativeHalf D}
    (hx : x ∈ dividedPowerForm D rationalLaurent) :
    projHighestWeight D n x ∈ Submodule.span rationalLaurent
      (Set.range fun b : C.surviving n => projHighestWeight D n (C.globalVec H b)) := by
  rw [← C.span_globalVec_eq_dividedPowerForm H] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, rfl⟩ := hy
    by_cases hb : b ∈ C.surviving n
    · exact Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩
    · rw [C.projHighestWeight_globalVec H hb]
      exact zero_mem _
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul c u _ hu => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c hu

/-- The triple of `V(λ)` is balanced, and its global elements are bases. -/
theorem isBalanced_and_exists_globalFamily_module (hD : ∀ η, IsCrystalDegree D η) :
    IsBalanced (highestWeightRationalForm D n) (highestWeightCrystalLattice D n)
        (highestWeightBar D n '' (highestWeightCrystalLattice D n : Set _)) ∧
      ∃ G : highestWeightCrystalSet D n → HighestWeightModule D n,
        (∀ z : highestWeightCrystalSet D n,
          IsGlobalElement (highestWeightBar D n) (highestWeightRationalForm D n : Set _)
            (highestWeightCrystalLattice D n) z.1 (G z) ∧
          ∀ x, IsGlobalElement (highestWeightBar D n) (highestWeightRationalForm D n : Set _)
            (highestWeightCrystalLattice D n) z.1 x → x = G z) ∧
        (LinearIndependent rationalLaurent G ∧
          Submodule.span rationalLaurent (Set.range G) = highestWeightRationalForm D n) ∧
        LinearIndependent (RatFunc ℚ) G ∧ Submodule.span (RatFunc ℚ) (Set.range G) = ⊤ := by
  set e := fun b : C.surviving n => projHighestWeight D n (C.globalVec H b)
  have horth := C.isNearlyOrthonormal_projHighestWeight_globalVec H n
  have hVA : Submodule.span rationalLaurent (Set.range e) = highestWeightRationalForm D n := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨b, rfl⟩
      exact ⟨_, mem_dividedPowerForm_of_mem_integralForm
        (C.isGlobal_globalVec H b).mem_integralForm, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact C.projHighestWeight_mem_span_globalVec H n hx
  have htop : Submodule.span (RatFunc ℚ) (Set.range e) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    obtain ⟨x, rfl⟩ := QuantumGroup.projHighestWeight_surjective (D := D) (n := n) v
    have hx : x ∈ Submodule.span (RatFunc ℚ) (Set.range (C.globalVec H)) := by
      rw [C.span_globalVec_eq_top H]; trivial
    have h1 := Submodule.mem_map_of_mem (f := projHighestWeight D n) hx
    rw [Submodule.map_span, ← Set.range_comp] at h1
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨b, rfl⟩
    exact Submodule.span_le_restrictScalars rationalLaurent (RatFunc ℚ) _
      (C.projHighestWeight_mem_span_globalVec H n
        (mem_dividedPowerForm_of_mem_integralForm (C.isGlobal_globalVec H b).mem_integralForm))
  have hmem : ∀ b, e b ∈ highestWeightCrystalLattice D n := fun b =>
    (H n).projHighestWeight_mem (C.isGlobal_globalVec H b).mem
  have hL : Submodule.span regularAtZero (Set.range e) = highestWeightCrystalLattice D n := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun x hx =>
      (horth.mem_iff (by rw [htop]; trivial)).2 ((H n).bilin_mem hx hx)
    rintro _ ⟨b, rfl⟩
    exact hmem b
  let B := Module.Basis.mk horth.linearIndependent htop.ge
  have hB : ⇑B = e := Module.Basis.coe_mk _ _
  refine exists_globalFamily B (β := highestWeightBar D n) highestWeightBar_scalar_smul
    (fun b => by
      rw [hB, highestWeightBar_projHighestWeight, (C.isGlobal_globalVec H b).bar_eq])
    (by rw [hB, hVA]) (by rw [hB, hL]) (fun b => by rw [hB]; exact hmem b) (Set.ext fun z => ?_)
  simp only [hB, Set.mem_range]
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨-, w, hw⟩ := b.1.2
    have hs := C.projHighestWeight_globalVec_sub_wordVector H hvec n hD hw
    refine ⟨fun h0 => b.2 ?_, w, (reduce_eq_reduce_iff.2 hs).symm⟩
    simpa [e] using sub_mem (reduce_eq_zero_iff.1 h0) (C.projHighestWeight_globalVec_sub_vec H n b)
  · rintro ⟨hz0, w, rfl⟩
    have hwB : reduce ⟨_, foldr_mem_wordLattice (kashiwaraF D) 1 w⟩ ∈ crystalSet D := by
      refine ⟨fun h0 => hz0 (reduce_eq_zero_iff.2 ?_), w, rfl⟩
      have h2 := sub_mem ((H n).projHighestWeight_mem_qMul (reduce_eq_zero_iff.1 h0))
        (proj_wordVector_sub hD n w)
      rwa [NegativeHalf.wordVector, sub_sub_cancel] at h2
    have h2 := C.projHighestWeight_globalVec_sub_wordVector H hvec n hD (b := ⟨_, hwB⟩) rfl
    refine ⟨⟨⟨_, hwB⟩, fun hq => hz0 (reduce_eq_zero_iff.2 ?_)⟩, reduce_eq_reduce_iff.2 h2⟩
    have h3 := sub_mem (add_mem (C.projHighestWeight_globalVec_sub_vec H n ⟨_, hwB⟩) hq) h2
    simp only [sub_add_cancel, sub_sub_cancel] at h3
    exact h3

end NegativeHalf.CrystalLabelling

end Canon

end
