/-
The first black strand commutes with the functors of crossed red strands.
-/
import Canon.Lemmas.FurtherTheory.Webster.BesideFunctors
import Canon.Lemmas.FloerLinks.Webster.BelowBounded
import Canon.Lemmas.KLR.StrandAddition
import Canon.Lemmas.ShortProofs.Webster.BraidingLines
import Canon.Models.FurtherTheory.Webster.OneBlack.Derived

/-!
# The first black strand beside a crossing of red strands

Drawing a new black strand on the right of all others is tensoring with a bimodule. Without black
strands the bimodule of a crossing of two red strands is the line of one diagram, and with the new
strand it is free on that diagram below the place of the strand. So the new strand can be drawn
before or after the crossing: the derived functors commute.

## Main results

* `FurtherTheory.Webster.strandBimodule`: the bimodule of the new strand.
* `FurtherTheory.Webster.nonempty_strand_crossing_iso`: the derived functors commute.
-/

universe u v

open CategoryTheory MulOpposite BalancedTensorProduct
open RightGradedModuleCat (GradedBimodule)

noncomputable section

namespace FurtherTheory.Webster

open FloerLinks.Webster

section Box

variable {k : Type v} [Field k] {P P' R R' : Type u} [Ring P] [Algebra k P] [Ring P'] [Algebra k P']
  [Ring R] [Algebra k R] [Ring R'] [Algebra k R'] {𝒟 : ℤ → Submodule k P}
  {𝒟' : ℤ → Submodule k P'} {ℛ : ℤ → Submodule k R} {ℛ' : ℤ → Submodule k R'}
  {B : GradedBimodule 𝒟 𝒟' ℤ} {Y : GradedBimodule ℛ ℛ' ℤ} {c : B.carrier}
  (hc : Function.Bijective fun r : k => algebraMap k P r • c) (x : Y.carrier)

/-- The map of a line that sends its generator to `x`. -/
def lineHom : B.carrier →+ Y.carrier :=
  AddMonoidHom.mk' (fun b => algebraMap k R ((Equiv.ofBijective _ hc).symm b) • x) fun a b => by
    rw [← add_smul, ← map_add, (Equiv.symm_apply_eq _).2]
    rw [Equiv.ofBijective_apply, map_add, add_smul]
    exact congrArg₂ (· + ·) ((Equiv.ofBijective _ hc).apply_symm_apply a).symm
      ((Equiv.ofBijective _ hc).apply_symm_apply b).symm

/-- The value at a multiple of the generator. -/
theorem lineHom_smul (r : k) : lineHom hc x (algebraMap k P r • c) = algebraMap k R r • x :=
  congrArg (fun r => algebraMap k R r • x) ((Equiv.ofBijective _ hc).symm_apply_apply r)

/-- The value at the generator. -/
theorem lineHom_self : lineHom hc x c = x := by
  have h := lineHom_smul hc x 1
  rwa [map_one, map_one, one_smul, one_smul] at h

variable {ι : P →ₙₐ[k] R} {ι' : P' →ₙₐ[k] R'} {x}

/-- If the crossing of a box between algebras of scalars is a line, and below the box there is a
free module on one element `x`, this is the crossing with strands beside it. -/
def crossBesideOfLine (hP : Function.Surjective (algebraMap k P))
    (hP' : Function.Surjective (algebraMap k P')) (hl : ι 1 • x = x) (hr : op (ι' 1) • x = x)
    (hgen : ∀ y, ι 1 • y = y → ∃ b : R', y = op b • x)
    (hrel : ∀ b : R', op b • x = 0 → ι' 1 * b = 0) (hdeg : ∀ z, c ∈ B.deg z → x ∈ Y.deg z) :
    CrossBeside ι ι' B Y where
  κ := lineHom hc x
  κ_smul a b := by
    obtain ⟨r, rfl⟩ := hP a
    obtain ⟨t, rfl⟩ := hc.2 b
    beta_reduce
    rw [← mul_smul, ← map_mul, lineHom_smul, lineHom_smul, map_mul, mul_smul,
      Algebra.algebraMap_eq_smul_one (A := P), map_smul, Algebra.smul_def, mul_smul,
      ← mul_smul (ι 1), ← Algebra.commutes, mul_smul, hl]
  κ_op_smul a b := by
    obtain ⟨r, rfl⟩ := hP' a
    obtain ⟨t, rfl⟩ := hc.2 b
    beta_reduce
    rw [← B.central, ← mul_smul, ← map_mul, lineHom_smul, lineHom_smul, map_mul, mul_smul,
      Algebra.algebraMap_eq_smul_one (A := P'), map_smul, Algebra.smul_def,
      Algebra.commutes (A := R'), op_mul, mul_smul, ← Y.central, ← smul_comm _ (op (ι' 1)) x, hr]
  κ_mem z b hb := by
    obtain ⟨r, rfl⟩ := hc.2 b
    beta_reduce at hb ⊢
    rw [lineHom_smul]
    by_cases h : r = 0
    · rw [h, map_zero, zero_smul]
      exact zero_mem _
    · refine Y.algebraMap_smul_mem r (hdeg z ?_)
      have h1 := B.algebraMap_smul_mem r⁻¹ hb
      rwa [← mul_smul, ← map_mul, inv_mul_cancel₀ h, map_one, one_smul] at h1
  injective := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨y, rfl⟩ : ∃ y : BesideStrip ι', z = tmulHom P' B.carrier (BesideStrip ι') c y := by
      clear hz
      induction z using tmul_induction with
      | zero => exact ⟨0, (map_zero _).symm⟩
      | tmul b y =>
        obtain ⟨r, rfl⟩ := hc.2 b
        exact ⟨algebraMap k P' r • y, by rw [← tmulHom_balanced, ← B.central]⟩
      | add a b ha hb =>
        obtain ⟨y, rfl⟩ := ha
        obtain ⟨y', rfl⟩ := hb
        exact ⟨y + y', (map_add _ _ _).symm⟩
    rw [boxTensor_tmul, lineHom_self] at hz
    rw [show y = 0 from BesideStrip.ext (y.one_mul_val.symm.trans (hrel _ hz)), map_zero]
  exists_eq y hy := by
    obtain ⟨b, rfl⟩ := hgen y hy
    refine ⟨tmulHom P' B.carrier (BesideStrip ι') c
      (BesideStrip.mk (ι' 1 * b) (by rw [← mul_assoc, ← map_mul, one_mul])), ?_⟩
    rw [boxTensor_tmul, lineHom_self, BesideStrip.val_mk]
    rw [op_mul, mul_smul, hr]

end Box

open KLR KLR.CupCap QuantumGroup KLR.WStendhalDiagram KLR.WStendhalExamples FoamCat.Webster
open KLRAlgebra (lo hi)
open KLR.StendhalTriple (onePos)

section Line

variable {I : Type u} {l : ℕ} (lam : Fin l → I → ℕ) (m : Fin (l - 1))

/-- The crossing of two red strands as a diagram without black strands. -/
def redCrossing : WStendhalModule.Index lam (crossingPerm m) (0 : Multiset I) :=
  ⟨(bare lam).relabel _, bare lam, WStendhalDiagram.mk [redCross m (bare lam)] ⟨rfl, rfl, rfl⟩
    ⟨(mul_one _).trans (Equiv.swap_inv _ _).symm, (inversions_swap_lo_hi m).symm⟩⟩

/-- There is no other diagram of that crossing. -/
theorem subsingleton_index_crossing :
    Subsingleton (WStendhalModule.Index lam (crossingPerm m) (0 : Multiset I)) := by
  refine ShortProofs.Webster.subsingleton_index_of_word [m] fun ms hl hp => ?_
  rw [show inversions (crossingPerm m) = 1 from inversions_swap_lo_hi m,
    List.length_eq_one_iff] at hl
  obtain ⟨a, rfl⟩ := hl
  rw [List.map_singleton, List.prod_singleton, Equiv.swap_inv] at hp
  have h1 := Equiv.congr_fun hp (lo a)
  rw [Equiv.swap_apply_left, Equiv.swap_apply_def] at h1
  have h2 : (lo a : ℕ) = a := rfl
  have h3 : (hi a : ℕ) = a + 1 := rfl
  have h4 : (lo m : ℕ) = m := rfl
  have h5 : (hi m : ℕ) = m + 1 := rfl
  refine congrArg (fun b => [b]) (Fin.ext ?_)
  split_ifs at h1 with h h' <;> simp only [Fin.ext_iff] at * <;> omega

/-- A new black strand is on the right of all red strands. -/
theorem bare_addStrand (i : I) : (bare lam).addStrand i = onePos lam i l := by
  have := KLRAlgebra.Seq.subsingleton_of_forall_eq (KLRAlgebra.forall_eq_singleton i)
  refine StendhalTriple.ext (Subsingleton.elim (α := KLRAlgebra.Seq ({i} : Multiset I)) _ _)
    (OrderHom.ext _ _ (funext fun m => Fin.ext ?_))
  rw [StendhalTriple.addStrand_kappa]
  exact ((StendhalTriple.onePos_kappa l m).trans (if_pos m.isLt)).symm

variable {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The unit without black strands goes to the idempotent of that arrangement. -/
theorem addStrand_one_eq_idem (i : I) : (TensorProductAlgebra.addStrand Q lam (0 : Multiset I) i 1 :
    TensorProductAlgebra Q lam ({i} : Multiset I)) =
      TensorProductAlgebra.idem Q lam (onePos lam i l) := by
  rw [← TensorProductAlgebra.idem_eq_one_zero Q lam (bare lam)]
  exact (TensorProductAlgebra.addStrand_idem Q lam i _).trans
    (congrArg (TensorProductAlgebra.idem Q lam) (bare_addStrand lam i))

end Line

variable {I : Type u} (C : CartanDatum I) (D : ℕ) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] {l : ℕ}
  (lam : Fin l → I → ℕ)

/-- The bimodule of diagrams that begin with a new black strand of colour `i` on the right of all
others. -/
abbrev strandBimodule (ν : Multiset I) (i : I) :
    GradedBimodule (grading C Q D lam ν) (grading C Q D lam (ν + {i})) ℤ :=
  besideBimodule (TensorProductAlgebra.addStrand Q lam ν i) fun _ _ h =>
    TensorProductAlgebra.addStrand_mem_grading Q lam i _ _ h

variable [Fintype I] [DecidableEq I] [NeZero D] (i : I) (m : Fin (l - 1))

/-- The bimodule of a crossing with the new strand is that without it, followed by the strand. -/
def crossBesideStrand : CrossBeside (TensorProductAlgebra.addStrand Q lam (0 : Multiset I) i)
    (TensorProductAlgebra.addStrand Q (lam ∘ ⇑(crossingPerm m)⁻¹) (0 : Multiset I) i)
    (crossingBimodule C D Q lam m 0) (crossingBimodule C D Q lam m (0 + {i})) := by
  have h : IsFreeCorner Q (onePos lam i l) (onePos (lam ∘ ⇑(crossingPerm m)⁻¹) i l)
      (bareCrossing Q lam i m l) := isFreeCorner_bareCrossing le_rfl (by have := m.isLt; omega)
  have := subsingleton_index_crossing lam m
  have hne := ShortProofs.Webster.braidingClass_of_ne_zero Q (w := crossingPerm m)
    ((inversions_swap_lo_hi m).trans_lt (by norm_num)) (redCrossing lam m)
  have hl := addStrand_one_eq_idem lam Q i
  have hr := addStrand_one_eq_idem (lam ∘ ⇑(crossingPerm m)⁻¹) Q i
  refine crossBesideOfLine (c := braidingClass Q lam (crossingPerm m) 0
      (WStendhalModule.of (redCrossing lam m))) (x := bareCrossing Q lam i m l) ⟨fun r t hrt => ?_,
      fun b => ?_⟩
    (TensorProductAlgebra.algebraMap_zero_bijective Q lam).2
    (TensorProductAlgebra.algebraMap_zero_bijective Q _).2 ?_ ?_ ?_ ?_ ?_
  · refine smul_left_injective k hne ?_
    exact (algebraMap_smul_braiding Q r _).symm.trans (hrt.trans (algebraMap_smul_braiding Q t _))
  · obtain ⟨r, hb⟩ := ShortProofs.Webster.exists_smul_eq (x := redCrossing lam m) Q b
    exact ⟨r, (algebraMap_smul_braiding Q r _).trans hb⟩
  · exact (congrArg (fun a : TensorProductAlgebra Q lam ({i} : Multiset I) =>
      a • bareCrossing Q lam i m l) hl).trans h.left
  · exact (congrArg (fun b : TensorProductAlgebra Q (lam ∘ ⇑(crossingPerm m)⁻¹)
      ({i} : Multiset I) => op b • bareCrossing Q lam i m l) hr).trans h.right
  · exact fun y hy => h.exists_eq y ((congrArg (· • y) hl).symm.trans hy)
  · exact fun b hb => (congrArg (· * b) hr).trans (h.idem_mul_eq_zero b hb)
  · intro z hz
    obtain rfl : z = crossingDegree C D lam m (redCrossing lam m).2.2 :=
      Finsupp.single_left_injective hne
        ((BraidingBimodule.components_of_mem (C := scaledDatum C D) (pair := redPair C D lam)
          hz).symm.trans (BraidingBimodule.components_mk (redCrossing lam m)))
    exact BraidingBimodule.mk_toSpan_mem_deg (C := scaledDatum C D) (pair := redPair C D lam)
      (Q := Q) (w := crossingPerm m) (onePos lam i l, [redCross m (onePos lam i l)], onePos lam i l)

omit [Fintype I] [DecidableEq I] in
/-- Without black strands every module is projective. -/
theorem isSemisimpleRing_zero :
    IsSemisimpleRing (TensorProductAlgebra Q lam (0 : Multiset I)) :=
  (RingEquiv.ofBijective (algebraMap k _)
    (TensorProductAlgebra.algebraMap_zero_bijective Q lam)).isSemisimpleRing

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- Without black strands a block has resolutions in `C↑`. -/
theorem hasUpperResolutions_zero : HasUpperResolutions C Q D lam 0 := by
  have := isSemisimpleRing_zero Q lam
  exact hasUpperResolutions_of_hasFiniteGlobalDimension
    (hasFiniteGlobalDimension_of_isSemisimpleRing _)

/-- **The new black strand can be drawn before or after a crossing of red strands.** -/
theorem nonempty_strand_crossing_iso {I k : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {D : ℕ} [NeZero D] [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
    [Fact (IsParameterPolynomials C Q)] {l : ℕ} {lam : Fin l → I → ℕ} {i : I}
    (hlam : ∀ a, 1 ≤ lam a i) (m : Fin (l - 1))
    {F : ScaledDerivedCategory C Q D lam 0 ⥤
      ScaledDerivedCategory C Q D lam (0 + ({i} : Multiset I))}
    (hF : IsDerivedTensor (strandBimodule C D Q lam 0 i) F)
    {F' : ScaledDerivedCategory C Q D (lam ∘ ⇑(crossingPerm m)⁻¹) 0 ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑(crossingPerm m)⁻¹) (0 + ({i} : Multiset I))}
    (hF' : IsDerivedTensor (strandBimodule C D Q (lam ∘ ⇑(crossingPerm m)⁻¹) 0 i) F')
    {K : ScaledDerivedCategory C Q D lam 0 ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑(crossingPerm m)⁻¹) 0}
    (hK : IsDerivedTensor (crossingBimodule C D Q lam m 0) K)
    {L : ScaledDerivedCategory C Q D lam (0 + ({i} : Multiset I)) ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑(crossingPerm m)⁻¹) (0 + ({i} : Multiset I))}
    (hL : IsDerivedTensor (crossingBimodule C D Q lam m (0 + ({i} : Multiset I))) L) :
    Nonempty (F ⋙ L ≅ K ⋙ F') := by
  have := isSemisimpleRing_zero Q (lam ∘ ⇑(crossingPerm m)⁻¹)
  have := Module.projective_of_isSemisimpleRing
    (TensorProductAlgebra Q (lam ∘ ⇑(crossingPerm m)⁻¹) (0 : Multiset I))
    (BesideStrip (TensorProductAlgebra.addStrand Q (lam ∘ ⇑(crossingPerm m)⁻¹) (0 : Multiset I) i))
  exact nonempty_comp_iso_of_crossBeside (crossBesideStrand C D Q lam i m) _ _
    (hasUpperResolutions_zero C D Q _) (hasUpperResolutions_zero C D Q _)
    (KhovanovStudies.WebsterDerived.hasUpperResolutions_oneBlack i hlam) hF hF' hK hL

end FurtherTheory.Webster

end
