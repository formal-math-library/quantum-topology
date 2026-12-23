/-
A subfactor calculus presents a subfactor planar algebra on labelled tangles.
-/
import Canon.Lemmas.PlanarAlgebra.SubfactorLink.Closed
import Canon.Lemmas.PlanarAlgebra.PresentationBasics
import Canon.Lemmas.PlanarAlgebra.Embedding.VertexFacts
import Canon.PlanarAlgebra.SubfactorPlanarAlgebra
import Canon.PlanarAlgebra.Trace

/-!
# The presentation of a subfactor calculus on its own boxes

The boxes of a subfactor calculus with as many input as output strings are the levels of a
filtered star algebra.  Labelling the boxes of tangles by these boxes themselves and evaluating
gives a presentation of this filtered algebra, which is a subfactor planar algebra.

## Main definitions and results

* `PlanarEmbedding.SubfactorCalculus.stringHom`: one more string on the right.
* `PlanarEmbedding.SubfactorCalculus.presentation`: the presentation.
* `PlanarEmbedding.SubfactorCalculus.presentation_isSubfactorPlanarAlgebra`: it is a subfactor
  planar algebra.
* `PlanarEmbedding.SubfactorCalculus.presentation_loopParameter`: its loop parameter is `δ`.
-/

noncomputable section

namespace PlanarEmbedding

open PlanarAlgebraB (Slice Valid TangleB AnnularTangle)

namespace SubfactorCalculus

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  (K : SubfactorCalculus W)

/-- A box labels a box with the same strings. -/
theorem label_mem (k : ℕ) (l : K.EndBox k) : EndBox.val l ∈ K.gr false (k + k) :=
  EndBox.val_mem l

/-- One more string on the right, as a map of algebras. -/
def stringHom (k : ℕ) : K.EndBox k →ₐ[ℂ] K.EndBox (k + 1) where
  toFun := EndBox.addStrand
  map_one' := EndBox.addStrand_one
  map_mul' := EndBox.addStrand_mul
  map_zero' := EndBox.ext (by rw [EndBox.val_addStrand, map_zero, map_zero, map_zero])
  map_add' x y := EndBox.ext (by simp only [EndBox.val_addStrand, map_add])
  commutes' r := by
    refine EndBox.ext ?_
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, EndBox.val_addStrand,
      map_smul, map_smul, map_smul, EndBox.val_one, EndBox.val_one, K.idn_succ]

/-- One more string on the right loses nothing. -/
theorem stringHom_injective (k : ℕ) : Function.Injective (K.stringHom k) := by
  intro x y h
  refine EndBox.ext (smul_right_injective _ (show (K.δ : ℂ) ≠ 0 by exact_mod_cast K.δ_pos.ne') ?_)
  have h' : K.cup k (EndBox.val x) = K.cup k (EndBox.val y) := congrArg EndBox.val h
  simpa only [K.cap_cup_self (EndBox.val_mem _) (Nat.le_add_right k k)] using congrArg (K.cap k) h'

/-- The value of a tangle labelled by boxes is a box. -/
def valHom (k : ℕ) : TangleB K.EndBox false k k →* K.EndBox k where
  toFun T := EndBox.of (K.tangleVal K.label_mem T) (K.tangleVal_mem K.label_mem T)
  map_one' := EndBox.ext (K.tangleVal_one K.label_mem)
  map_mul' T T' := EndBox.ext (K.tangleVal_comp K.label_mem T T')

/-- The underlying box of a value. -/
theorem val_valHom {k : ℕ} (T : TangleB K.EndBox false k k) :
    EndBox.val (K.valHom k T) = K.tangleVal K.label_mem T := rfl

/-- The value of a single box is its label. -/
theorem valHom_box {k : ℕ} (l : K.EndBox k) : K.valHom k (TangleB.box l) = l :=
  EndBox.ext (K.tangleVal_box K.label_mem l)

/-- An annular tangle acts linearly on the values. -/
theorem exists_linearMap_valHom_act {j k : ℕ} (A : AnnularTangle K.EndBox j k) :
    ∃ F : K.EndBox j →ₗ[ℂ] K.EndBox k,
      ∀ T : TangleB K.EndBox false j j, K.valHom k (A.act T) = F (K.valHom j T) := by
  obtain ⟨u, v, p, c, hu, hpc, hsp, hv, hA⟩ := A.exists_act_eq_context
  rw [tangleShade_eq] at hsp
  have hy := K.tangleOp_mem (x := fun _ l => EndBox.val l) K.label_mem (hv.add_right k)
    (K.idn_mem (s := false) k)
  have hy' := K.mem_of_eq hy (show c + k = p + j + (c + k - (p + j)) by omega)
  set y := K.tangleOp (fun _ l => EndBox.val l) v (K.idn false k)
  have hmem : ∀ X : K.EndBox j, K.tangleOp (fun _ l => EndBox.val l) u
      (K.actAt p j j (EndBox.val X) y) ∈ K.gr false (k + k) := fun X =>
    K.tangleOp_mem K.label_mem (hu.add_right k) (K.mem_of_eq
      (K.actAt_mem hsp.symm (EndBox.val_mem X) hy') (by omega))
  refine ⟨{ toFun := fun X => EndBox.of _ (hmem X)
            map_add' := fun X Y => EndBox.ext ?_
            map_smul' := fun r X => EndBox.ext ?_ }, fun T => ?_⟩
  · simp only [EndBox.val_of, map_add, LinearMap.add_apply]
  · simp only [EndBox.val_of, map_smul, LinearMap.smul_apply, RingHom.id_apply]
  · obtain ⟨⟨t, ht⟩⟩ := T
    obtain ⟨h', e⟩ := hA t ht
    refine EndBox.ext ((congrArg (K.tangleVal K.label_mem) e).trans ?_)
    show K.tangleOp _ (u ++ t.map (Slice.shift p) ++ v) (K.idn false k) = _
    rw [SliceCalculus.tangleOp_append, SliceCalculus.tangleOp_append,
      K.tangleOp_shift K.label_mem ht hsp.symm hy']
    rfl

/-- The presentation exists. -/
theorem exists_presentation :
    ∃ Φ : PlanarAlgebraB.Presentation ℂ K.EndBox K.EndBox K.stringHom,
      ∀ (k : ℕ) (T : TangleB K.EndBox false k k),
        Φ.toFun k (MonoidAlgebra.of ℂ _ T) = K.valHom k T :=
  PlanarAlgebraB.Presentation.exists_of_monoidHom K.valHom
    (fun k y => ⟨MonoidAlgebra.of ℂ _ (TangleB.box y), by
      rw [MonoidAlgebra.lift_of, K.valHom_box]⟩)
    K.stringHom_injective
    (fun _ T => EndBox.ext (K.tangleVal_addStrand K.label_mem T))
    fun _ _ A => K.exists_linearMap_valHom_act A

/-- The presentation of the boxes by tangles labelled with themselves. -/
def presentation : PlanarAlgebraB.Presentation ℂ K.EndBox K.EndBox K.stringHom :=
  K.exists_presentation.choose

/-- The presentation takes a tangle to its value. -/
theorem presentation_of {k : ℕ} (T : TangleB K.EndBox false k k) :
    K.presentation.toFun k (MonoidAlgebra.of ℂ _ T) = K.valHom k T :=
  K.exists_presentation.choose_spec k T

/-- The number of a combination of closed networks. -/
def netValue (s : Bool) : MonoidAlgebra ℂ (TangleB K.EndBox s 0 0) →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ (TangleB K.EndBox s 0 0) (K.netHom K.label_mem s)

/-- The number of a single closed network. -/
theorem netValue_of {s : Bool} (T : TangleB K.EndBox s 0 0) :
    K.netValue s (MonoidAlgebra.of ℂ _ T) = K.netHom K.label_mem s T :=
  MonoidAlgebra.lift_of _ _

/-- The scalars embed into every level. -/
theorem algebraMap_injective (k : ℕ) : Function.Injective (algebraMap ℂ (K.EndBox k)) := by
  induction k with
  | zero =>
    intro a b h
    have h' := congrArg (fun z => K.coeff (EndBox.val z)) h
    simpa [Algebra.algebraMap_eq_smul_one, K.coeff_unit] using h'
  | succ k ih =>
    intro a b h
    exact ih (K.stringHom_injective k (by rw [AlgHom.commutes, AlgHom.commutes, h]))

/-- The partition function is the number of a combination of networks. -/
theorem partitionFunction_eq (s : Bool) (y : MonoidAlgebra ℂ (TangleB K.EndBox s 0 0)) :
    K.presentation.partitionFunction s y = K.netValue s y := by
  cases s with
  | false =>
    refine K.presentation.partitionFunction_false_eq (K.algebraMap_injective 0) y _ ?_
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add f g hf hg => simp only [map_add, hf, hg]
    | single T c =>
      rw [show MonoidAlgebra.single T c = c • MonoidAlgebra.of ℂ _ T by simp, map_smul, map_smul,
        presentation_of, netValue_of, Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_smul]
      refine congrArg (c • ·) (EndBox.ext ?_)
      rw [val_valHom, map_smul]
      exact K.eq_coeff_smul (K.tangleVal_mem K.label_mem T)
  | true =>
    refine K.presentation.partitionFunction_true_eq (K.algebraMap_injective 1) y _ ?_
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp only [MonoidAlgebra.mapDomain_zero, map_zero]
    | add f g hf hg => simp only [MonoidAlgebra.mapDomain_add, map_add, hf, hg]
    | single T c =>
      rw [MonoidAlgebra.mapDomain_single,
        show MonoidAlgebra.single T.addStrandLeft c =
          c • MonoidAlgebra.of ℂ (TangleB K.EndBox false 1 1) T.addStrandLeft by simp,
        show MonoidAlgebra.single T c = c • MonoidAlgebra.of ℂ _ T by simp, map_smul, map_smul,
        presentation_of, netValue_of, Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_smul]
      refine congrArg (c • ·) (EndBox.ext ?_)
      rw [val_valHom, map_smul]
      exact K.tangleVal_addStrandLeft_closed K.label_mem T

/-- Closing all strings of a combination of tangles is the closure of its value. -/
theorem netValue_closure {k : ℕ} (y : MonoidAlgebra ℂ (TangleB K.EndBox false k k)) :
    K.netValue false (MonoidAlgebra.mapDomain (TangleB.closure k) y) =
      EndBox.closure K k (K.presentation.toFun k y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp only [MonoidAlgebra.mapDomain_zero, map_zero]
  | add f g hf hg => simp only [MonoidAlgebra.mapDomain_add, map_add, hf, hg]
  | single T c =>
    rw [MonoidAlgebra.mapDomain_single,
      show MonoidAlgebra.single T c = c • MonoidAlgebra.of ℂ _ T by simp,
      show MonoidAlgebra.single (TangleB.closure k T) c =
        c • MonoidAlgebra.of ℂ (TangleB K.EndBox false 0 0) (TangleB.closure k T) by simp,
      map_smul, map_smul, map_smul, presentation_of, netValue_of, netHom_apply,
      K.tangleVal_closure K.label_mem T, EndBox.closure_apply, val_valHom]

/-- The value of a closed loop. -/
theorem netHom_loop (s : Bool) :
    K.netHom K.label_mem s (TangleB.closeRight (1 : TangleB K.EndBox s 1 1)) = (K.δ : ℂ) := by
  rw [netHom_apply, K.tangleVal_closeRight_one K.label_mem, K.tangleVal_one K.label_mem]
  show K.coeff (K.cap 0 (K.cup 0 (K.unit s))) = _
  rw [K.cap_cup_self (K.unit_mem s) le_rfl, map_smul, K.coeff_unit, smul_eq_mul, mul_one]

/-- The loop parameter is the loop value. -/
theorem presentation_loopParameter (s : Bool) :
    K.presentation.loopParameter s = (K.δ : ℂ) := by
  rw [PlanarAlgebraB.Presentation.loopParameter, partitionFunction_eq, netValue_of, netHom_loop]

/-- The presentation is spherical. -/
theorem presentation_isSpherical : K.presentation.IsSpherical := by
  intro s T
  rw [partitionFunction_eq, partitionFunction_eq, netValue_of, netValue_of,
    K.netHom_closeLeft K.label_mem T]

/-- The presentation is a planar algebra. -/
theorem presentation_isPlanar : K.presentation.IsPlanar := by
  have h0 : (1 : K.EndBox 0) ≠ 0 := EndBox.one_ne_zero
  have hδ : (K.δ : ℂ) ≠ 0 := by exact_mod_cast K.δ_pos.ne'
  have : Nontrivial (K.EndBox 1) :=
    ⟨1, 0, fun h => h0 (K.stringHom_injective 0 (by rw [map_one, map_zero]; exact h))⟩
  refine ⟨finrank_eq_one (1 : K.EndBox 0) h0 fun z => ⟨_, (EndBox.eq_coeff_smul_one z).symm⟩,
    ?_, ?_, ?_⟩
  · have e : K.presentation.straight 1 1 = ⊥ := by
      refine le_bot_iff.1 (Algebra.adjoin_le ?_)
      rintro z ⟨w, hw, hp, rfl⟩
      obtain ⟨c, hc⟩ :=
        K.exists_eq_smul_idn_of_straight K.label_mem hw (hp 0 Nat.one_pos)
      refine Algebra.mem_bot.2 ⟨c, EndBox.ext ?_⟩
      rw [Algebra.algebraMap_eq_smul_one, map_smul, EndBox.val_one, presentation_of, val_valHom]
      exact hc.symm
    rw [e]
    exact Subalgebra.finrank_bot
  · intro h
    have h' := congrArg (fun z => K.coeff (EndBox.val z)) h
    simp only [presentation_of, val_valHom, map_zero] at h'
    exact hδ ((K.netHom_loop false).symm.trans h')
  · intro h
    rw [presentation_of] at h
    have h' := congrArg EndBox.val h
    rw [val_valHom, K.tangleVal_addStrandLeft_closed K.label_mem, K.netHom_loop true] at h'
    refine hδ (K.algebraMap_injective 1 ?_)
    refine EndBox.ext ?_
    rw [Algebra.algebraMap_eq_smul_one, map_smul, EndBox.val_one, map_zero (algebraMap ℂ _)]
    exact h'

/-- The presentation is non-degenerate. -/
theorem presentation_isNondegenerate : K.presentation.IsNondegenerate := by
  intro k y hy
  by_contra hne
  set X := K.presentation.toFun k y with hX
  obtain ⟨A, hA⟩ := PlanarAlgebraB.AnnularTangle.exists_act_eq_closure_mul (TangleB.box (star X))
  have e : ∀ z : MonoidAlgebra ℂ (TangleB K.EndBox false k k),
      MonoidAlgebra.mapDomain A.act z = MonoidAlgebra.mapDomain (TangleB.closure k)
        (z * MonoidAlgebra.of ℂ _ (TangleB.box (star X))) := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp only [zero_mul, MonoidAlgebra.mapDomain_zero]
    | add f g hf hg => simp only [add_mul, MonoidAlgebra.mapDomain_add, hf, hg]
    | single T c =>
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one,
        MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, hA]
  have h0 : K.presentation.partitionFunction false (MonoidAlgebra.mapDomain A.act y) = 0 :=
    K.presentation.partitionFunction_false_eq (K.algebraMap_injective 0) _ 0
      (by rw [hy A, map_zero])
  rw [partitionFunction_eq, e, netValue_closure, map_mul, presentation_of, valHom_box, ← hX,
    EndBox.closure_mul_comm] at h0
  obtain ⟨r, hr, hr'⟩ := EndBox.closure_star_mul_self_pos hne
  rw [hr'] at h0
  exact hr.ne' (by exact_mod_cast h0)

/-- The presenting map respects adjoints. -/
theorem presentation_starCombination (k : ℕ)
    (y : MonoidAlgebra ℂ (TangleB K.EndBox false k k)) :
    K.presentation.toFun k (TangleB.starCombination y) = star (K.presentation.toFun k y) := by
  refine K.presentation.toFun_starCombination_of_star k (fun T => ?_) y
  rw [presentation_of, presentation_of]
  exact EndBox.ext (K.tangleVal_star K.label_mem (fun _ _ => rfl) T)

/-- The presentation has a positive partition function. -/
theorem presentation_positive (k : ℕ) (y : MonoidAlgebra ℂ (TangleB K.EndBox false k k)) :
    ∃ r : ℝ, 0 ≤ r ∧ K.presentation.partitionFunction (PlanarAlgebraB.shade false k)
      (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (TangleB.starCombination y * y)) =
        (r : ℂ) := by
  have key : ∀ z : MonoidAlgebra ℂ (TangleB K.EndBox false k k),
      K.netValue (PlanarAlgebraB.shade false k)
          (MonoidAlgebra.mapDomain (TangleB.closureLeft k) z) =
        K.netValue false (MonoidAlgebra.mapDomain (TangleB.closure k) z) := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp only [MonoidAlgebra.mapDomain_zero, map_zero]
    | add f g hf hg => simp only [MonoidAlgebra.mapDomain_add, map_add, hf, hg]
    | single T c =>
      have h := K.presentation_isSpherical.partitionFunction_closure_eq_closureLeft k false T
      rw [partitionFunction_eq, partitionFunction_eq] at h
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single]
      simp only [MonoidAlgebra.of_apply] at h
      rw [show MonoidAlgebra.single (TangleB.closureLeft k T) c =
          c • MonoidAlgebra.single (TangleB.closureLeft k T) (1 : ℂ) by simp,
        show MonoidAlgebra.single (TangleB.closure k T) c =
          c • MonoidAlgebra.single (TangleB.closure k T) (1 : ℂ) by simp,
        map_smul, map_smul, h]
  rw [partitionFunction_eq, key, netValue_closure, map_mul, presentation_starCombination]
  rcases eq_or_ne (K.presentation.toFun k y) 0 with h | h
  · exact ⟨0, le_rfl, by rw [h, mul_zero, map_zero, Complex.ofReal_zero]⟩
  · obtain ⟨r, hr, e⟩ := EndBox.closure_star_mul_self_pos h
    exact ⟨r, hr.le, e⟩

/-- **The boxes of a subfactor calculus form a subfactor planar algebra on labelled tangles.** -/
theorem presentation_isSubfactorPlanarAlgebra :
    K.presentation.IsSubfactorPlanarAlgebra where
  finrank_eq_one := ⟨K.presentation_isPlanar.1, K.presentation_isPlanar.2.1⟩
  isCStar := ⟨K.presentation_isPlanar, fun _ => inferInstance, K.presentation_isNondegenerate,
    K.presentation_starCombination, K.presentation_positive⟩
  isSpherical := K.presentation_isSpherical

end SubfactorCalculus

end PlanarEmbedding

end
