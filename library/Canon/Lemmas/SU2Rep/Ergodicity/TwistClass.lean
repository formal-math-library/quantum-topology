/-
The twist flows on the classes of representations of a surface group.
-/
import Canon.Lemmas.SU2Rep.Ergodicity.HandleTransitive
import Canon.Lemmas.SU2Rep.Ergodicity.TwistAutomorphism
import Canon.Lemmas.SU2Rep.Liouville
import Canon.Lemmas.SU2Rep.LiouvilleInvariance
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Twist flows on classes of representations

The twist flows of tuples act on the representations of a group with standard generators, commute
with conjugation, keep irreducibility, and carry families with smooth entries to such families,
also when the time varies smoothly.

## Main definitions

* `SU2Rep.IsStandardGenerators.twistHom`, `SU2Rep.IsStandardGenerators.twistClass`

## Main results

* `SU2Rep.IsStandardGenerators.isIrreducible_twistHom`
* `SU2Rep.IsStandardGenerators.continuous_twistClass`
* `SU2Rep.IsStandardGenerators.contDiffOn_twistHom`
-/

open Matrix WittenVolume Topology
open scoped ContDiff

noncomputable section

namespace SU2Rep

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ}

/-- The twist of a representation along a curve by the flow at time `t`. -/
def IsStandardGenerators.twistHom (hab : IsStandardGenerators a b) (T : TwistCurve g) (t : ℝ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : Γ →* specialUnitaryGroup (Fin 2) ℂ :=
  (hab.exists_hom_of_relator (x := twistFlow T t (ρ ∘ standardTuple a b))
    (by rw [relator_twistFlow]; exact hab.relator_comp_eq_one ρ)).choose

/-- The values of a twisted representation on the standard generators. -/
theorem IsStandardGenerators.twistHom_comp (hab : IsStandardGenerators a b) (T : TwistCurve g)
    (t : ℝ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    hab.twistHom T t ρ ∘ standardTuple a b = twistFlow T t (ρ ∘ standardTuple a b) :=
  (hab.exists_hom_of_relator (x := twistFlow T t (ρ ∘ standardTuple a b))
    (by rw [relator_twistFlow]; exact hab.relator_comp_eq_one ρ)).choose_spec

/-- The flows of representations are additive in the time. -/
theorem IsStandardGenerators.twistHom_add (hab : IsStandardGenerators a b) (T : TwistCurve g)
    (s t : ℝ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    hab.twistHom T (s + t) ρ = hab.twistHom T s (hab.twistHom T t ρ) :=
  hab.hom_ext_tuple (by rw [twistHom_comp, twistHom_comp, twistHom_comp, twistFlow_add])

/-- At time zero the flow of representations is the identity. -/
theorem IsStandardGenerators.twistHom_zero (hab : IsStandardGenerators a b) (T : TwistCurve g)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : hab.twistHom T 0 ρ = ρ :=
  hab.hom_ext_tuple (by rw [twistHom_comp, twistFlow_zero])

/-- The flows of representations commute with conjugation. -/
theorem IsStandardGenerators.twistHom_conj (hab : IsStandardGenerators a b) (T : TwistCurve g)
    (t : ℝ) (p : specialUnitaryGroup (Fin 2) ℂ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    hab.twistHom T t (conj p ρ) = conj p (hab.twistHom T t ρ) := by
  refine hab.hom_ext_tuple ?_
  rw [twistHom_comp]
  show twistFlow T t (fun q => p * (ρ ∘ standardTuple a b) q * p⁻¹) =
    fun q => p * (hab.twistHom T t ρ ∘ standardTuple a b) q * p⁻¹
  rw [twistFlow_conj, twistHom_comp]

/-- The value of a representation on a curve is the value of the curve at its tuple. -/
theorem IsStandardGenerators.twistHom_curveValue (hab : IsStandardGenerators a b)
    (T : TwistCurve g) (t : ℝ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    hab.twistHom T t ρ (curveValue T (standardTuple a b)) =
      ρ (curveValue T (standardTuple a b)) := by
  rw [map_curveValue, map_curveValue, twistHom_comp, curveValue_twistFlow]

/-- Twisting keeps irreducibility. -/
theorem IsStandardGenerators.isIrreducible_twistHom (hab : IsStandardGenerators a b)
    (T : TwistCurve g) (t : ℝ) {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (h : IsIrreducible ρ) :
    IsIrreducible (hab.twistHom T t ρ) := by
  rw [isIrreducible_iff_forall_conj] at h ⊢
  intro p hp
  have hfix : conj p (hab.twistHom T t ρ) = hab.twistHom T t ρ := MonoidHom.ext hp
  refine h p fun γ => DFunLike.congr_fun (?_ : conj p ρ = ρ) γ
  calc conj p ρ = conj p (hab.twistHom T (-t) (hab.twistHom T t ρ)) := by
        rw [← hab.twistHom_add, neg_add_cancel, hab.twistHom_zero]
    _ = hab.twistHom T (-t) (hab.twistHom T t ρ) := by rw [← hab.twistHom_conj, hfix]
    _ = ρ := by rw [← hab.twistHom_add, neg_add_cancel, hab.twistHom_zero]

/-- The twist flow on classes of representations. -/
def IsStandardGenerators.twistClass (hab : IsStandardGenerators a b) (T : TwistCurve g) (t : ℝ) :
    RepSpace Γ → RepSpace Γ :=
  Quotient.map (hab.twistHom T t) fun ρ _ ⟨p, hp⟩ =>
    ⟨p, by rw [← hab.twistHom_conj, hp]⟩

/-- The twist of the class of a representation. -/
theorem IsStandardGenerators.twistClass_mk (hab : IsStandardGenerators a b) (T : TwistCurve g)
    (t : ℝ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    hab.twistClass T t (RepSpace.mk ρ) = RepSpace.mk (hab.twistHom T t ρ) := rfl

/-- The flows of classes are additive in the time. -/
theorem IsStandardGenerators.twistClass_add (hab : IsStandardGenerators a b) (T : TwistCurve g)
    (s t : ℝ) (x : RepSpace Γ) :
    hab.twistClass T (s + t) x = hab.twistClass T s (hab.twistClass T t x) := by
  induction x using Quotient.inductionOn with | _ ρ => ?_
  exact congrArg RepSpace.mk (hab.twistHom_add T s t ρ)

/-- At time zero the flow of classes is the identity. -/
theorem IsStandardGenerators.twistClass_zero (hab : IsStandardGenerators a b) (T : TwistCurve g)
    (x : RepSpace Γ) : hab.twistClass T 0 x = x := by
  induction x using Quotient.inductionOn with | _ ρ => ?_
  exact congrArg RepSpace.mk (hab.twistHom_zero T ρ)

/-- The flow of classes keeps the trace function of its curve. -/
theorem IsStandardGenerators.trace_twistClass (hab : IsStandardGenerators a b)
    (T : TwistCurve g) (t : ℝ) (x : RepSpace Γ) :
    RepSpace.trace (curveValue T (standardTuple a b)) (hab.twistClass T t x) =
      RepSpace.trace (curveValue T (standardTuple a b)) x := by
  induction x using Quotient.inductionOn with | _ ρ => ?_
  show RepSpace.trace _ (RepSpace.mk _) = RepSpace.trace _ (RepSpace.mk ρ)
  rw [repSpaceTrace_mk, repSpaceTrace_mk, hab.twistHom_curveValue]

/-- The flow of classes keeps irreducible classes. -/
theorem IsStandardGenerators.twistClass_mem_irreducibleLocus (hab : IsStandardGenerators a b)
    (T : TwistCurve g) (t : ℝ) {x : RepSpace Γ} (hx : x ∈ irreducibleLocus Γ) :
    hab.twistClass T t x ∈ irreducibleLocus Γ := by
  obtain ⟨ρ, rfl, hρ⟩ := hx
  exact ⟨_, rfl, hab.isIrreducible_twistHom T t hρ⟩

attribute [local instance] homTopology

/-- A family of representations is continuous when its values on standard generators are. -/
theorem IsStandardGenerators.continuous_of_standardTuple (hab : IsStandardGenerators a b)
    {X : Type*} [TopologicalSpace X] {f : X → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hf : ∀ q, Continuous fun x => f x (standardTuple a b q)) : Continuous f := by
  refine isInducing_homTopology.continuous_iff.2 (continuous_pi fun γ => ?_)
  obtain ⟨w, rfl⟩ := hab.1 γ
  induction w using FreeGroup.induction_on with
  | C1 => simpa using continuous_const
  | of k =>
    rcases k with i | i
    · simpa using hf (i, 0)
    · simpa using hf (i, 1)
  | inv_of k ih => simpa [Function.comp_def] using continuous_inv_su2.comp ih
  | mul v w ihv ihw => simpa [Function.comp_def, Pi.mul_def] using ihv.mul ihw

/-- The flow on classes is continuous in the time and the class. -/
theorem IsStandardGenerators.continuous_twistClass (hab : IsStandardGenerators a b)
    (T : TwistCurve g) : Continuous fun q : ℝ × RepSpace Γ => hab.twistClass T q.1 q.2 := by
  have hq : IsQuotientMap (Prod.map id RepSpace.mk :
      ℝ × (Γ →* specialUnitaryGroup (Fin 2) ℂ) → ℝ × RepSpace Γ) :=
    (IsOpenQuotientMap.id.prodMap ⟨Quotient.mk_surjective, continuous_repSpaceMk,
      isOpenMap_repSpaceMk⟩).isQuotientMap
  refine hq.continuous_iff.2 (continuous_repSpaceMk.comp
    (hab.continuous_of_standardTuple fun q => ?_))
  have hval : ∀ r, Continuous fun p : ℝ × (Γ →* specialUnitaryGroup (Fin 2) ℂ) =>
      (p.2 ∘ standardTuple a b) r :=
    fun r => (continuous_hom_apply _).comp continuous_snd
  have hc : Continuous fun p : ℝ × (Γ →* specialUnitaryGroup (Fin 2) ℂ) =>
      twistPower p.1 (curveValue T (p.2 ∘ standardTuple a b)) :=
    continuous_twistPower.comp (continuous_fst.prodMk
      (((continuous_hom_apply (curveValue T (standardTuple a b))).comp continuous_snd).congr
        fun p => map_curveValue p.2 T _))
  have hci := continuous_inv_su2.comp hc
  have hd : (fun p : ℝ × (Γ →* specialUnitaryGroup (Fin 2) ℂ) =>
      hab.twistHom T p.1 p.2 (standardTuple a b q)) = fun p =>
      twistFlow T p.1 (p.2 ∘ standardTuple a b) q := funext fun p =>
    congrFun (hab.twistHom_comp T p.1 p.2) q
  show Continuous fun p : ℝ × (Γ →* specialUnitaryGroup (Fin 2) ℂ) =>
    hab.twistHom T p.1 p.2 (standardTuple a b q)
  rw [hd]
  cases T with
  | first i =>
    simp only [twistFlow, twistMove, Function.update_apply]
    split_ifs
    exacts [(hval _).mul hci, hval q]
  | second i =>
    simp only [twistFlow, twistMove, Function.update_apply]
    split_ifs
    exacts [(hval _).mul hci, hval q]
  | mix i j hij =>
    simp only [twistFlow, twistMove, Function.update_apply]
    split_ifs
    exacts [hc.mul (hval _), (hc.mul (hval _)).mul hci, (hval _).mul hci, hval q]

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set E}

/-- The one-parameter subgroups depend smoothly on the time and the element. -/
theorem contDiffOn_twistPower {τ : E → ℝ} {C : E → specialUnitaryGroup (Fin 2) ℂ}
    (hτ : ContDiffOn ℝ ∞ τ V) (hC : ∀ p q, ContDiffOn ℝ ∞ (fun x => (C x).1 p q) V)
    (p q : Fin 2) : ContDiffOn ℝ ∞ (fun x => (twistPower (τ x) (C x)).1 p q) V := by
  let := Matrix.linftyOpNormedRing (n := Fin 2) (α := ℂ)
  let := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := Fin 2) (α := ℂ)
  let := Matrix.linftyOpNormedAlgebra (R := ℂ) (n := Fin 2) (α := ℂ)
  have hM : ContDiffOn ℝ ∞ (fun x => (τ x / 2 : ℝ) • ((C x).1 - star (C x).1)) V := by
    have e : (fun x => (τ x / 2 : ℝ) • ((C x).1 - star (C x).1)) = fun x => ∑ i, ∑ j,
        ((τ x / 2 : ℝ) • ((C x).1 i j - (starRingEnd ℂ) ((C x).1 j i))) •
          Matrix.single i j (1 : ℂ) := by
      funext x
      conv_lhs => rw [Matrix.matrix_eq_sum_single ((τ x / 2 : ℝ) • ((C x).1 - star (C x).1))]
      simp [Matrix.smul_single, Matrix.star_apply]
    rw [e]
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((hτ.div_const 2).smul ((hC i j).sub
        (Complex.conjCLE.contDiff.comp_contDiffOn (hC j i)))).smul contDiffOn_const
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → _) :=
    AnalyticOnNhd.contDiff fun z _ => NormedSpace.exp_analytic z
  exact (LinearMap.toContinuousLinearMap
    ({ toFun := fun M => M p q, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ)).contDiff.comp_contDiffOn (hexp.comp_contDiffOn hM)

/-- A family of representations has smooth entries when its values on standard generators do. -/
theorem IsStandardGenerators.contDiffOn_of_standardTuple (hab : IsStandardGenerators a b)
    {ρ : E → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (h : ∀ r p q, ContDiffOn ℝ ∞ (fun x => (ρ x (standardTuple a b r)).1 p q) V) (γ : Γ) :
    ∀ p q : Fin 2, ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V := by
  obtain ⟨w, rfl⟩ := hab.1 γ
  induction w using FreeGroup.induction_on with
  | C1 => intro p q; simpa using contDiffOn_const
  | of k =>
    rcases k with i | i
    · simpa using h (i, 0)
    · simpa using h (i, 1)
  | inv_of k ih => intro p q; simpa using contDiffOn_su2_inv ih p q
  | mul v w ihv ihw =>
    intro p q
    simp only [map_mul]
    exact contDiffOn_su2_mul ihv ihw p q

/-- **Smooth dependence.**  Twisting a family with smooth entries for a smooth time gives a family
with smooth entries. -/
theorem IsStandardGenerators.contDiffOn_twistHom (hab : IsStandardGenerators a b)
    (T : TwistCurve g) {τ : E → ℝ} (hτ : ContDiffOn ℝ ∞ τ V)
    {ρ : E → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V) (γ : Γ)
    (p q : Fin 2) : ContDiffOn ℝ ∞ (fun x => (hab.twistHom T (τ x) (ρ x) γ).1 p q) V := by
  refine hab.contDiffOn_of_standardTuple (fun r p q => ?_) γ p q
  have hc : ∀ p q, ContDiffOn ℝ ∞
      (fun x => (twistPower (τ x) (curveValue T (ρ x ∘ standardTuple a b))).1 p q) V := by
    simp only [← map_curveValue]
    exact contDiffOn_twistPower hτ (hρ _)
  have hci := contDiffOn_su2_inv hc
  have hd : (fun x => (hab.twistHom T (τ x) (ρ x) (standardTuple a b r)).1 p q) =
      fun x => (twistFlow T (τ x) (ρ x ∘ standardTuple a b) r).1 p q := funext fun x =>
    congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 p q)
      (congrFun (hab.twistHom_comp T (τ x) (ρ x)) r)
  rw [hd]
  cases T with
  | first i =>
    simp only [twistFlow, twistMove, Function.update_apply]
    split_ifs
    exacts [contDiffOn_su2_mul (hρ _) hci p q, hρ _ p q]
  | second i =>
    simp only [twistFlow, twistMove, Function.update_apply]
    split_ifs
    exacts [contDiffOn_su2_mul (hρ _) hci p q, hρ _ p q]
  | mix i j hij =>
    simp only [twistFlow, twistMove, Function.update_apply]
    split_ifs
    exacts [contDiffOn_su2_mul hc (hρ _) p q,
      contDiffOn_su2_mul (contDiffOn_su2_mul hc (hρ _)) hci p q,
      contDiffOn_su2_mul (hρ _) hci p q, hρ _ p q]

end Smooth

end SU2Rep
