/-
The functions on a universal base that are invariant under the isometries of the odd line.
-/
import Canon.Lemmas.Supergeometry.ConnectedValues
import Canon.Lemmas.Supergeometry.UniversalOddPathForms
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Twist-invariant functions are closed forms

A change `θ ↦ ε θ + η` of the odd coordinate multiplies a form of degree `q` by `ε ^ q` and adds
`η` times its exterior derivative. So the functions on a universal base that every isometry
multiplies by the twist of degree `n` are the closed forms of parity `n`; that invariance forces
closedness is seen on the universal base of `X × ℝ`, where `η` can be `dt`.

## Main results

* `Supermanifold.UniversalOddPath.onGlobal_reparam`: the effect of an isometry.
* `Supermanifold.UniversalOddPath.isTwistInvariant_iff`: invariance is closedness and parity.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (OddIsometry)

namespace UniversalOddPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  (U : UniversalOddPath I X)

/-- The exterior derivative of a component, linearly in the function. -/
def componentDeriv (q : ℕ) :
    U.base.functions ⊤ →ₗ[ℝ] ((x : X) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ) :=
  Manifold.extDerivLinear I X q ∘ₗ
    { toFun := fun a => ⟨(U.forms a).1 q, (U.forms a).2 q⟩
      map_add' := fun a b => Subtype.ext (congrFun (congrArg Subtype.val (map_add U.forms a b)) q)
      map_smul' := fun c a =>
        Subtype.ext (congrFun (congrArg Subtype.val (map_smul U.forms c a)) q) }

/-- A function with prescribed exterior derivative of its forms. -/
theorem exists_forms_eq_extDeriv (a : U.base.functions ⊤) :
    ∃ b, (U.forms b).1 0 = 0 ∧
      ∀ q, (U.forms b).1 (q + 1) = Manifold.extDeriv I ((U.forms a).1 q) := by
  let η : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ
    | 0 => 0
    | q + 1 => Manifold.extDeriv I ((U.forms a).1 q)
  have hη : η ∈ allForms I X := fun q => by
    cases q with
    | zero => exact zero_mem _
    | succ q => exact ((U.forms a).2 q).extDeriv
  exact ⟨U.forms.symm ⟨η, hη⟩, by rw [LinearEquiv.apply_symm_apply],
    fun q => by rw [LinearEquiv.apply_symm_apply]⟩

/-- A function is twist-invariant if a change of the odd coordinate multiplies it by the power of
its sign. -/
theorem isTwistInvariant_iff_reparam {n : ℤ} {a : U.base.functions ⊤} : U.IsTwistInvariant n a ↔
    ∀ {S : Supermanifold.{u}} (f f' : Supermanifold.Hom S U.base) (g : OddIsometry (S.functions ⊤)),
      U.eval.comp f' = (U.eval.comp f).reparam g →
        f'.onGlobal a = g.sign ^ n.natAbs * f.onGlobal a := by
  have e {S : Supermanifold.{u}} (g : OddIsometry (S.functions ⊤)) : OddFamily.multiplier n 1
      (fun _ : Fin 1 => OddFamily.lineIsometry (.id S) g) = g.sign ^ n.natAbs :=
    (OddFamily.multiplier_one n _).trans
      (congrArg (· ^ n.natAbs) (OddFamily.sign_lineIsometry (.id S) g))
  refine ⟨fun h S f f' g hg => ?_, fun h S f f' k => ?_⟩
  · exact (h f f' (EuclideanBordism.singleHom (.id S) g hg)).trans
      (congrArg (· * _) ((EuclideanBordism.twist_single _ n).trans (e g)))
  · obtain ⟨g, hg, ht⟩ := EuclideanBordism.exists_eq_reparam k
    rw [EuclideanBordism.twist_single, ht, e, h f f' g hg]

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X]

/-- **The effect of a change of the odd coordinate** on a function whose forms have the parity
of `n`. -/
theorem onGlobal_reparam {S : Supermanifold.{u}} (f f' : Supermanifold.Hom S U.base)
    (h : OddIsometry (S.functions ⊤)) (hf : U.eval.comp f' = (U.eval.comp f).reparam h) {n : ℤ}
    {a b : U.base.functions ⊤} (ha : ∀ q : ℕ, ¬Even ((q : ℤ) - n) → (U.forms a).1 q = 0)
    (hb0 : (U.forms b).1 0 = 0)
    (hb : ∀ q, (U.forms b).1 (q + 1) = Manifold.extDeriv I ((U.forms a).1 q)) :
    f'.onGlobal a = h.sign ^ n.natAbs * (f.onGlobal a + h.translation * f.onGlobal b) := by
  set e := h.sign ^ n.natAbs with he
  refine (U.eval.comp f').ext_of_const_mul fun x => ?_
  obtain ⟨χ, hχ, ⟨R⟩⟩ := U.exists_eq_sum_monomial a x
  refine ⟨χ, hχ, ?_⟩
  set c := ∑ q ∈ Finset.range R.bound,
    ∑ s, U.eval.monomial 1 (Fin.cons (R.factor q s) (R.args q s)) with hc
  have hcd : c = (U.eval.onGlobal χ).coeff * a + (U.eval.onGlobal χ).const * b := by
    refine U.ext_forms fun q => ?_
    cases q with
    | zero =>
      funext y
      simp only [hc, map_sum, map_add, Submodule.coe_sum, Submodule.coe_add, Finset.sum_apply,
        Pi.add_apply, U.forms_monomial, (U.forms_coeff_mul χ a).1, U.forms_const_mul, hb0]
      rw [Pi.zero_apply, smul_zero, add_zero]
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun s _ => ?_
      rw [Pi.single_eq_of_ne (Nat.succ_ne_zero p).symm]
      rfl
    | succ q =>
      have hd := congrArg (U.componentDeriv q) R.eq_sum
      simp only [map_sum] at hd
      have hl : U.componentDeriv q ((U.eval.onGlobal χ).const * a) =
          (U.forms ((U.eval.onGlobal χ).coeff * a)).1 (q + 1) +
            (U.forms ((U.eval.onGlobal χ).const * b)).1 (q + 1) := by
        show Manifold.extDeriv I ((U.forms ((U.eval.onGlobal χ).const * a)).1 q) = _
        rw [funext (U.forms_const_mul χ a q), (U.forms_coeff_mul χ a).2,
          funext (U.forms_const_mul χ b (q + 1)), hb]
        exact Manifold.extDeriv_fun_smul χ.contMDiff ((U.forms a).2 q)
      rw [hl] at hd
      simp only [hc, map_sum, map_add, Submodule.coe_sum, Submodule.coe_add, Finset.sum_apply,
        Pi.add_apply, hd, U.forms_monomial]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => ?_
      show _ = Manifold.extDeriv I ((U.forms (U.eval.monomial (R.factor p s) (R.args p s))).1 q)
      rw [U.forms_monomial]
      by_cases hp : q = p
      · subst hp
        rw [Pi.single_eq_same, Pi.single_eq_same, Manifold.extDeriv_smul_diffWedge]
        exact funext fun y => one_smul ℝ _
      · rw [Pi.single_eq_of_ne (by simpa using hp), Pi.single_eq_of_ne hp]
        exact (map_zero (Manifold.extDerivLinear I X q)).symm
  have hA : f'.onGlobal ((U.eval.onGlobal χ).const * a) =
      e * (f.onGlobal ((U.eval.onGlobal χ).const * a) + h.translation * f.onGlobal c) := by
    simp only [R.eq_sum, hc, map_sum, OddPath.onGlobal_monomial, hf, OddPath.monomial_reparam,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => ?_
    have hq : Even ((q : ℤ) - n) := by
      by_contra hq
      exact (R.size_eq_zero q (ha q hq) ▸ s : Fin 0).elim0
    rw [h.sign_pow_congr (l := n.natAbs) (by rw [Int.even_iff] at hq; omega), he]
  have hχ' : f'.onGlobal.toAlgHom (U.eval.onGlobal χ).const =
      f.onGlobal.toAlgHom (U.eval.onGlobal χ).const +
        h.translation * f.onGlobal.toAlgHom (U.eval.onGlobal χ).coeff := by
    rw [← (U.eval.comp_onGlobal f' χ).1, hf, ((U.eval.comp f).reparam_onGlobal h χ).1,
      (U.eval.comp_onGlobal f χ).1, (U.eval.comp_onGlobal f χ).2]
  rw [map_mul f'.onGlobal.toAlgHom, hχ', hcd] at hA
  rw [(U.eval.comp_onGlobal f' χ).1, hχ', hA, map_mul f.onGlobal.toAlgHom,
    map_add f.onGlobal.toAlgHom, map_mul f.onGlobal.toAlgHom, map_mul f.onGlobal.toAlgHom]
  set A := f.onGlobal.toAlgHom (U.eval.onGlobal χ).const
  set B := f.onGlobal.toAlgHom (U.eval.onGlobal χ).coeff
  have hA0 : (S.functions ⊤).parity A = A := by
    rw [← f.onGlobal.map_parity, (U.eval.parity_onGlobal χ).1]
  have hB1 : (S.functions ⊤).parity B = -B := by
    rw [← f.onGlobal.map_parity, (U.eval.parity_onGlobal χ).2, map_neg]
  have hec : ∀ z, Commute e z := fun z =>
    Commute.pow_left ((S.functions ⊤).even_comm _ z h.parity_sign) _
  have hz : h.translation * B * h.translation = 0 := by
    rw [mul_assoc, (S.functions ⊤).odd_comm _ h.translation hB1, h.parity_translation,
      neg_mul, mul_neg, ← mul_assoc, h.translation_mul_self, zero_mul, neg_zero]
  rw [← mul_assoc, ← (hec (A + h.translation * B)).eq, mul_assoc]
  refine congrArg (e * ·) ?_
  rw [add_mul, mul_add A, mul_add (h.translation * B), mul_add h.translation,
    ← mul_assoc (h.translation * B) h.translation, hz, zero_mul, add_zero,
    ← mul_assoc A h.translation, (S.functions ⊤).even_comm _ h.translation hA0, mul_assoc,
    ← mul_assoc h.translation B]
  abel

/-- Closed forms of parity `n` are twist-invariant. -/
theorem isTwistInvariant_of_mem {n : ℤ} {a : U.base.functions ⊤}
    (ha : (U.forms a).1 ∈ closedFormsOfParity I X n) : U.IsTwistInvariant n a := by
  refine U.isTwistInvariant_iff_reparam.2 fun f f' g hg =>
    (U.onGlobal_reparam f f' g hg (b := 0) (fun q => (ha.2 q).2) ?_ fun q => ?_).trans ?_
  · rw [map_zero]; rfl
  · rw [map_zero, (ha.2 q).1]; rfl
  · exact congrArg _ (by rw [map_zero f.onGlobal.toAlgHom, mul_zero, add_zero])

omit [IsManifold I ∞ X] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] in
/-- A form that is its own negative is zero. -/
theorem eq_zero_of_eq_neg_form {q : ℕ} {η : (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (h : η = -η) : η = 0 := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : η x v = -η x v := DFunLike.congr_fun (congrFun h x) v
  show η x v = 0
  linarith

/-- An invariant function has the parity of the twist. -/
theorem forms_eq_zero_of_isTwistInvariant {n : ℤ} {a : U.base.functions ⊤}
    (ha : U.IsTwistInvariant n a) (q : ℕ) (hq : ¬Even ((q : ℤ) - n)) :
    (U.forms a).1 q = 0 := by
  have h := U.isTwistInvariant_iff_reparam.1 ha (.id U.base) (parityHom U.base)
    (.reflection _) U.eval.comp_parityHom
  rw [Hom.onGlobal_id_apply] at h
  have h' : (U.base.functions ⊤).parity a = (-1) ^ n.natAbs * a :=
    (U.base.restrict_refl _ _).symm.trans h
  have h3 := congrArg (fun c => (U.forms c).1 q) h'
  simp only [U.forms_parity] at h3
  rw [Int.even_sub, Int.even_coe_nat, ← Int.natAbs_even] at hq
  by_cases hn : Even n.natAbs
  · have hqo : Odd q := Nat.not_even_iff_odd.1 fun he => hq ⟨fun _ => hn, fun _ => he⟩
    rw [hn.neg_one_pow, one_mul, hqo.neg_one_pow, neg_one_smul] at h3
    exact eq_zero_of_eq_neg_form h3.symm
  · have hqe : Even q := by
      by_contra he
      exact hq ⟨fun he' => absurd he' he, fun hn' => absurd hn' hn⟩
    rw [(Nat.not_even_iff_odd.1 hn).neg_one_pow, hqe.neg_one_pow, one_smul, neg_one_mul,
      map_neg] at h3
    exact eq_zero_of_eq_neg_form h3

/-- An invariant function is closed, given a universal family over `X × ℝ`. -/
theorem extDeriv_eq_zero_of_isTwistInvariant
    (hX : Nonempty (UniversalOddPath (I.prod 𝓘(ℝ)) (X × ℝ))) {n : ℤ} {a : U.base.functions ⊤}
    (ha : U.IsTwistInvariant n a) (q : ℕ) : Manifold.extDeriv I ((U.forms a).1 q) = 0 := by
  obtain ⟨V⟩ := hX
  let pr : C^∞⟮I.prod 𝓘(ℝ), X × ℝ; I, X⟯ := ⟨Prod.fst, contMDiff_fst⟩
  let t : C^∞⟮I.prod 𝓘(ℝ), X × ℝ; ℝ⟯ := ⟨Prod.snd, contMDiff_snd⟩
  obtain ⟨φ, hφ, -⟩ := U.existsUnique_classify (V.eval.push pr)
  let h : OddIsometry (V.base.functions ⊤) :=
    OddIsometry.ofParts 1 (V.eval.onGlobal t).coeff (map_one _) (one_mul 1)
      (V.eval.parity_onGlobal t).2
  obtain ⟨f', hf', -⟩ := U.existsUnique_classify ((U.eval.comp φ).reparam h)
  obtain ⟨b, hb0, hb⟩ := U.exists_forms_eq_extDeriv a
  have h1 := U.onGlobal_reparam φ f' h hf' (U.forms_eq_zero_of_isTwistInvariant ha) hb0 hb
  have h2 := U.isTwistInvariant_iff_reparam.1 ha φ f' h hf'
  simp only [h, OddIsometry.sign_ofParts, OddIsometry.translation_ofParts, one_pow,
    one_mul] at h1 h2
  have h3 : (V.eval.onGlobal t).coeff * φ.onGlobal b = 0 := add_eq_left.1 (h1.symm.trans h2)
  have h4 := congrArg (fun c => (V.forms c).1 (q + 2)) h3
  simp only [(V.forms_coeff_mul t _).2, U.forms_onGlobal V pr φ hφ, map_zero] at h4
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h5 := DFunLike.congr_fun (congrFun h4 (x, 0))
    (Fin.cons ((0 : E), (1 : ℝ)) fun i => ((v i : E), (0 : ℝ)))
  simp only [pullbackForms, hb] at h5
  have hts : ∀ w : E × ℝ,
      Manifold.extDeriv (I.prod 𝓘(ℝ)) (zeroForm t) (x, 0) ![w] = w.2 := fun w =>
    (Manifold.differential_apply (t.contMDiff.mdifferentiableAt (by simp)) w).trans
      (congrArg (fun L : E × ℝ →L[ℝ] ℝ => L w) mfderiv_snd)
  rw [Manifold.wedgeOne_apply, Finset.sum_eq_single (0 : Fin (q + 2))] at h5
  · simp only [Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero,
      Manifold.pullback_apply] at h5
    rw [ContinuousLinearMap.mul_apply'] at h5
    have hpr : ∀ w : E, mfderiv (I.prod 𝓘(ℝ)) I pr (x, (0 : ℝ)) (w, (0 : ℝ)) = w := fun w =>
      congrArg (fun L : E × ℝ →L[ℝ] E => L (w, (0 : ℝ))) mfderiv_fst
    refine Eq.trans ?_ h5
    refine ((congrArg (· * _) (hts ((0 : E), (1 : ℝ)))).trans ((one_mul _).trans ?_)).symm
    exact congrArg _ (funext fun i => hpr (v i))
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    refine (congrArg ((-1 : ℤ) ^ ((j.succ : Fin (q + 2)) : ℕ) • ·) ?_).trans (smul_zero _)
    exact (congrArg (· * _) (hts ((v j : E), (0 : ℝ)))).trans (zero_mul _)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **Twist-invariant functions are the closed forms of the parity of the twist.** -/
theorem isTwistInvariant_iff (hX : Nonempty (UniversalOddPath (I.prod 𝓘(ℝ)) (X × ℝ))) {n : ℤ}
    (a : U.base.functions ⊤) :
    U.IsTwistInvariant n a ↔ (U.forms a).1 ∈ closedFormsOfParity I X n :=
  ⟨fun ha => ⟨(U.forms a).2, fun q =>
    ⟨U.extDeriv_eq_zero_of_isTwistInvariant hX ha q, U.forms_eq_zero_of_isTwistInvariant ha q⟩⟩,
    fun ha => U.isTwistInvariant_of_mem ha⟩

end UniversalOddPath

end Supermanifold
