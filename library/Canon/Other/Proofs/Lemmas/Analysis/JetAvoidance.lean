import Canon.Other.Proofs.Lemmas.Analysis.AffineFamily
import Canon.Other.Proofs.Lemmas.Analysis.SurfaceJet
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Avoiding degenerations of surfaces by polynomial displacements

A surface is displaced by a weighted polynomial vector field. The jets of the displacement at
boundedly many distinct points where the weight does not vanish take all values, so few
coefficients lead to a given degeneration, one that asks more equations of the jets than the points
and the further unknowns have freedom.

## Main results

* `Canon.exists_polyField_surfaceJet_eq`: all jets occur.
* `Canon.dimH_setOf_exists_surfaceJet_lt`: a degeneration happens for few coefficients.
-/

noncomputable section

open Set Filter Topology Module
open scoped ContDiff

namespace Canon

open SurfaceJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- The degree of the polynomials whose jets at `n` points take all values. -/
abbrev jetDegree (n : ℕ) : ℕ := 4 * (4 * n) + 4 * 0 + 3

variable (E) in
/-- The coefficients of the polynomial vector fields with free jets at `n` points. -/
abbrev JetCoefficients (n : ℕ) : Type _ :=
  Fin (finrank ℝ (polyFunctions E (jetDegree n))) → E

/-- A basis polynomial. -/
def jetMonomial (n : ℕ) (i : Fin (finrank ℝ (polyFunctions E (jetDegree n)))) : E → ℝ :=
  (Module.finBasis ℝ (polyFunctions E (jetDegree n)) i).1

/-- The vector field of the coefficients. -/
def polyField {n : ℕ} (a : JetCoefficients E n) (p : E) : E := ∑ i, jetMonomial n i p • a i

/-- The basis polynomials are smooth. -/
lemma contDiff_jetMonomial (n : ℕ) (i) : ContDiff ℝ ∞ (jetMonomial (E := E) n i) :=
  polyFunctions.contDiff (Module.finBasis ℝ (polyFunctions E (jetDegree n)) i).2

/-- The vector fields depend smoothly on coefficients and point. -/
lemma contDiff_polyField (n : ℕ) :
    ContDiff ℝ ∞ fun q : JetCoefficients E n × E => polyField q.1 q.2 :=
  ContDiff.sum fun i _ => ((contDiff_jetMonomial n i).comp contDiff_snd).smul
    ((contDiff_apply ℝ E i).comp contDiff_fst)

/-- The jet of a sum of multiples of vectors. -/
lemma surfaceJet_sum_smul {ι : Type*} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Finset ι} {g : ι → ℝ × ℝ → ℝ} (hg : ∀ i ∈ s, ContDiffAt ℝ ∞ (g i) 0) (v : ι → V) :
    surfaceJet (fun y => ∑ i ∈ s, g i y • v i) = fun j => ∑ i ∈ s, surfaceJet (g i) j • v i := by
  induction s using Finset.cons_induction with
  | empty =>
    funext j
    have e : partialParam (fun _ : ℝ × ℝ => (0 : V)) = fun _ => 0 := by
      funext y
      simp [partialParam]
    have e' : partialTime (fun _ : ℝ × ℝ => (0 : V)) = fun _ => 0 := by
      funext y
      simp [partialTime]
    fin_cases j <;> simp [surfaceJet, e, e']
  | cons a s ha ih =>
    have h : ∀ i ∈ s, ContDiffAt ℝ ∞ (g i) 0 := fun i hi => hg i (Finset.mem_cons.2 (.inr hi))
    have h₁ := (hg a (Finset.mem_cons_self a s))
    simp only [Finset.sum_cons]
    rw [surfaceJet_add (f := fun y => g a y • v a) (g := fun y => ∑ i ∈ s, g i y • v i)
      (h₁.smul contDiffAt_const)
      (ContDiffAt.sum fun i hi => (h i hi).smul contDiffAt_const), ih h]
    funext j
    have := congrFun (surfaceJet_clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (v a)) h₁) j
    simpa using this

/-- The jets of weighted polynomial vector fields at distinct points take all values. -/
theorem exists_polyField_surfaceJet_eq {n k : ℕ} (hk : k ≤ n) {f : Fin k → ℝ × ℝ → E}
    (hf : ∀ l, ContDiffAt ℝ ∞ (f l) 0) (hinj : ∀ l, Function.Injective (fderiv ℝ (f l) 0))
    (hne : Function.Injective fun l => f l 0) {w : Fin k → E → ℝ}
    (hw : ∀ l, ContDiffAt ℝ ∞ (w l) (f l 0)) (hw0 : ∀ l, w l (f l 0) ≠ 0)
    (c : Fin k → Fin 7 → E) :
    ∃ a : JetCoefficients E n,
      ∀ l, surfaceJet (fun y => w l (f l y) • polyField a (f l y)) = c l := by
  let e := Module.finBasis ℝ E
  have hp : ∀ j, ∃ φ ∈ polyFunctions E (jetDegree n), ∀ l,
      surfaceJet (fun y => w l (f l y) * φ (f l y)) = fun i => e.coord j (c l i) := fun j => by
    choose g hg hgj using fun l =>
      exists_weighted_surfaceJet_eq (hf l) (hinj l) (hw l) (hw0 l) fun i => e.coord j (c l i)
    obtain ⟨φ, hφ, hφl⟩ := exists_mul_sub_vanishes (r := 4) hne
      (w := fun _ _ => (1 : ℝ)) (d := 0) (fun _ => polyFunctions.const_mem 1 0)
      (fun _ => one_ne_zero) hg
    refine ⟨φ, polyFunctions.mono (by unfold jetDegree; omega) hφ, fun l => ?_⟩
    have hs : ∀ {ψ : E → ℝ} {d}, ψ ∈ polyFunctions E d →
        ContDiffAt ℝ ∞ (fun y => w l (f l y) * ψ (f l y)) 0 := fun h =>
      ((hw l).comp 0 (hf l)).mul ((polyFunctions.contDiff h).contDiffAt.comp 0 (hf l))
    have h0 := surfaceJet_eq_zero_of_vanishesToOrder le_rfl
      (((hφl l).comp (hf l)).mul_left (f := fun y => w l (f l y)) ((hw l).comp 0 (hf l)))
    have hsum := surfaceJet_add (g := fun y => w l (f l y) * (1 * φ (f l y) - g l (f l y)))
      (hs (hg l)) (((hw l).comp 0 (hf l)).mul (((hφl l).comp (hf l)).1))
    rw [h0, add_zero, hgj l] at hsum
    rw [← hsum]
    congr 1
    funext y
    ring
  choose φ hφ hφj using hp
  let B := Module.finBasis ℝ (polyFunctions E (jetDegree n))
  let a : JetCoefficients E n := fun i => ∑ j, B.repr ⟨φ j, hφ j⟩ i • e j
  refine ⟨a, fun l => ?_⟩
  have key : ∀ x, polyField a x = ∑ j, φ j x • e j := fun x => by
    have hj : ∀ j, φ j x = ∑ i, B.repr ⟨φ j, hφ j⟩ i * jetMonomial n i x := fun j => by
      have h := congrArg (fun z : polyFunctions E (jetDegree n) => (z : E → ℝ) x)
        (B.sum_repr ⟨φ j, hφ j⟩).symm
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at h
      exact h
    simp only [polyField, a, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hj j, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  simp only [key, Finset.smul_sum, smul_smul]
  rw [surfaceJet_sum_smul (g := fun j y => w l (f l y) * φ j (f l y))
    (fun j _ => ((hw l).comp 0 (hf l)).mul
    ((polyFunctions.contDiff (hφ j)).contDiffAt.comp 0 (hf l)))]
  funext i
  simp only [congrFun (hφj _ l) i, Basis.coord_apply]
  exact e.sum_repr (c l i)

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] in
/-- The partial derivative of a family in a direction is a smooth family. -/
lemma contDiffOn_family_partial {O : Set (X × ℝ × ℝ)} (hO : IsOpen O) {F : X × ℝ × ℝ → E}
    (hF : ContDiffOn ℝ ∞ F O) (v : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (fun q => fderiv ℝ F q (0, v)) O ∧
      ∀ q ∈ O, fderiv ℝ (fun y => F (q.1, y)) q.2 v = fderiv ℝ F q (0, v) := by
  refine ⟨(hF.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const, fun q hq => ?_⟩
  have hd := (hF.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hq)
  have h : HasFDerivAt (fun y => F (q.1, y))
      ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ X (ℝ × ℝ))) q.2 :=
    hd.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)
  rw [h.fderiv]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The jet of a smooth family of surfaces is a smooth family. -/
lemma contDiffOn_surfaceJet {O : Set (X × ℝ × ℝ)} (hO : IsOpen O) {U : Set X}
    (hU : ∀ x ∈ U, (x, (0 : ℝ × ℝ)) ∈ O) {F : X × ℝ × ℝ → E} (hF : ContDiffOn ℝ ∞ F O) :
    ContDiffOn ℝ ∞ (fun x => surfaceJet fun y => F (x, y)) U := by
  have hc : ∀ {G : X × ℝ × ℝ → E}, ContDiffOn ℝ ∞ G O →
      ContDiffOn ℝ ∞ (fun x => G (x, 0)) U := fun hG =>
    hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn hU
  have key : ∀ (v : ℝ × ℝ) {G : X → ℝ × ℝ → E} {H : X × ℝ × ℝ → E},
      ContDiffOn ℝ ∞ H O → (∀ q ∈ O, G q.1 q.2 = H q) →
      ∀ q ∈ O, fderiv ℝ (G q.1) q.2 v = fderiv ℝ H q (0, v) := fun v G H hH hGH q hq => by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun y => H (q.1, y)) ?_]
    · exact (contDiffOn_family_partial hO hH v).2 q hq
    · have : ∀ᶠ y in 𝓝 q.2, (q.1, y) ∈ O :=
        (Continuous.tendsto' (f := fun y => (q.1, y)) (by fun_prop) q.2 q rfl).eventually
          (hO.mem_nhds hq)
      exact this.mono fun y hy => hGH (q.1, y) hy
  let P := fun (G : X × ℝ × ℝ → E) q => fderiv ℝ G q (0, ((0 : ℝ), (1 : ℝ)))
  let T := fun (G : X × ℝ × ℝ → E) q => fderiv ℝ G q (0, ((1 : ℝ), (0 : ℝ)))
  have sP : ∀ {G}, ContDiffOn ℝ ∞ G O → ContDiffOn ℝ ∞ (P G) O := fun hG =>
    (contDiffOn_family_partial hO hG _).1
  have sT : ∀ {G}, ContDiffOn ℝ ∞ G O → ContDiffOn ℝ ∞ (T G) O := fun hG =>
    (contDiffOn_family_partial hO hG _).1
  have e1 := key (0, 1) (G := fun x y => F (x, y)) hF fun _ _ => rfl
  have e2 := key (1, 0) (G := fun x y => F (x, y)) hF fun _ _ => rfl
  have e3 := key (0, 1) (G := fun x => partialParam fun y => F (x, y)) (sP hF) e1
  have e4 := key (1, 0) (G := fun x => partialParam fun y => F (x, y)) (sP hF) e1
  have e5 := key (1, 0) (G := fun x => partialTime fun y => F (x, y)) (sT hF) e2
  have e6 := key (0, 1) (G := fun x => partialParam (partialParam fun y => F (x, y)))
    (sP (sP hF)) e3
  refine contDiffOn_pi.2 fun i => ?_
  fin_cases i
  · exact hc hF
  · exact (hc (sP hF)).congr fun x hx => e1 (x, 0) (hU x hx)
  · exact (hc (sT hF)).congr fun x hx => e2 (x, 0) (hU x hx)
  · exact (hc (sP (sP hF))).congr fun x hx => e3 (x, 0) (hU x hx)
  · exact (hc (sT (sP hF))).congr fun x hx => e4 (x, 0) (hU x hx)
  · exact (hc (sT (sT hF))).congr fun x hx => e5 (x, 0) (hU x hx)
  · exact (hc (sP (sP (sP hF)))).congr fun x hx => e6 (x, 0) (hU x hx)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [Nontrivial E]

/-- There are coefficients other than zero. -/
theorem finrank_jetCoefficients_pos (n : ℕ) : 0 < finrank ℝ (JetCoefficients E n) := by
  have : Nontrivial (polyFunctions E (jetDegree n)) :=
    nontrivial_of_ne ⟨fun _ => 1, polyFunctions.const_mem 1 _⟩ 0 fun h =>
      one_ne_zero (congrFun (congrArg Subtype.val h) (0 : E))
  have : Nonempty (Fin (finrank ℝ (polyFunctions E (jetDegree n)))) :=
    Fin.pos_iff_nonempty.1 finrank_pos
  exact finrank_pos

/-- A degeneration that asks more equations of the jets at distinct weighted points than the
family has variables happens for few coefficients. -/
theorem dimH_setOf_exists_surfaceJet_lt {n k : ℕ} (hk : k ≤ n) {U : Set X} (hU : IsOpen U)
    {O : Fin k → Set (X × ℝ × ℝ)} (hO : ∀ l, IsOpen (O l))
    (hUO : ∀ x ∈ U, ∀ l, (x, (0 : ℝ × ℝ)) ∈ O l) {f : Fin k → X × ℝ × ℝ → E}
    (hf : ∀ l, ContDiffOn ℝ ∞ (f l) (O l))
    (hinj : ∀ x ∈ U, ∀ l, Function.Injective (fderiv ℝ (fun y => f l (x, y)) 0))
    (hne : ∀ x ∈ U, Function.Injective fun l => f l (x, 0))
    {w : X × E → ℝ} (hw : ContDiff ℝ ∞ w) (hw0 : ∀ x ∈ U, ∀ l, w (x, f l (x, 0)) ≠ 0)
    {L : X → (Fin k → Fin 7 → E) →L[ℝ] V} (hL : ContDiffOn ℝ 1 L U)
    (hsurj : ∀ x ∈ U, Function.Surjective (L x)) {b : X → V} (hb : ContDiffOn ℝ 1 b U)
    (hdim : finrank ℝ X < finrank ℝ V) :
    dimH {a : JetCoefficients E n | ∃ x ∈ U, L x (fun l => surfaceJet fun y =>
        f l (x, y) + w (x, f l (x, y)) • polyField a (f l (x, y))) + b x = 0} <
      finrank ℝ (JetCoefficients E n) := by
  have hP := finrank_jetCoefficients_pos (E := E) n
  let m : ∀ l, Fin (finrank ℝ (polyFunctions E (jetDegree n))) → X × ℝ × ℝ → ℝ :=
    fun l i q => w (q.1, f l q) * jetMonomial n i (f l q)
  have hm : ∀ l i, ContDiffOn ℝ ∞ (m l i) (O l) := fun l i =>
    (hw.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk (hf l))).mul
      ((contDiff_jetMonomial n i).comp_contDiffOn (hf l))
  let J : X → JetCoefficients E n →L[ℝ] Fin k → Fin 7 → E := fun x =>
    ContinuousLinearMap.pi fun l => ContinuousLinearMap.pi fun j =>
      ∑ i, (surfaceJet (fun y => m l i (x, y)) j) • ContinuousLinearMap.proj i
  let c : X → Fin k → Fin 7 → E := fun x l => surfaceJet fun y => f l (x, y)
  have hgerm : ∀ x ∈ U, ∀ l {F : X × ℝ × ℝ → E}, ContDiffOn ℝ ∞ F (O l) →
      ContDiffAt ℝ ∞ (fun y => F (x, y)) 0 := fun x hx l F hF =>
    (hF.contDiffAt ((hO l).mem_nhds (hUO x hx l))).comp (0 : ℝ × ℝ)
      (contDiffAt_const.prodMk contDiffAt_id)
  have hmgerm : ∀ x ∈ U, ∀ l i, ContDiffAt ℝ ∞ (fun y => m l i (x, y)) 0 := fun x hx l i =>
    ((hm l i).contDiffAt ((hO l).mem_nhds (hUO x hx l))).comp (0 : ℝ × ℝ)
      (contDiffAt_const.prodMk contDiffAt_id)
  have hJ : ∀ x ∈ U, ∀ a l, J x a l =
      surfaceJet fun y => w (x, f l (x, y)) • polyField a (f l (x, y)) := fun x hx a l => by
    have e : (fun y => w (x, f l (x, y)) • polyField a (f l (x, y))) =
        fun y => ∑ i, m l i (x, y) • a i := by
      funext y
      simp [polyField, m, Finset.smul_sum, smul_smul]
    rw [e, surfaceJet_sum_smul (fun i _ => hmgerm x hx l i)]
    funext j
    simp [J]
  have hJsurj : ∀ x ∈ U, Function.Surjective (J x) := fun x hx c => by
    obtain ⟨a, ha⟩ := exists_polyField_surfaceJet_eq hk (fun l => hgerm x hx l (hf l))
      (hinj x hx) (hne x hx) (w := fun _ p => w (x, p))
      (fun _ => (hw.comp (contDiff_const.prodMk contDiff_id)).contDiffAt) (hw0 x hx) c
    exact ⟨a, funext fun l => (hJ x hx a l).trans (ha l)⟩
  have hJc : ContDiffOn ℝ 1 J U := by
    refine contDiffOn_clm_apply.2 fun a => contDiffOn_pi.2 fun l => contDiffOn_pi.2 fun j => ?_
    simp only [J, ContinuousLinearMap.coe_pi', FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply]
    refine ContDiffOn.sum fun i _ => ContDiffOn.smul ?_ contDiffOn_const
    exact (contDiffOn_pi.1 (contDiffOn_surfaceJet (hO l) (fun x hx => hUO x hx l) (hm l i)) j).of_le
      (by simp)
  have hc : ContDiffOn ℝ 1 c U := contDiffOn_pi.2 fun l =>
    (contDiffOn_surfaceJet (hO l) (fun x hx => hUO x hx l) (hf l)).of_le (by simp)
  refine lt_of_le_of_lt (dimH_mono ?_) (dimH_setOf_exists_affine_eq_zero_lt hU
    (A := fun x => (L x).comp (J x)) (b := fun x => L x (c x) + b x) (hL.clm_comp hJc)
    ((hL.clm_apply hc).add hb) (fun x hx => (hsurj x hx).comp (hJsurj x hx)) hdim hP)
  rintro a ⟨x, hx, ha⟩
  refine ⟨x, hx, ?_⟩
  rw [← ha, ← add_assoc, ContinuousLinearMap.comp_apply, ← map_add, add_comm (J x a)]
  congr 2
  funext l
  rw [surfaceJet_add (hgerm x hx l (hf l)) ?_, Pi.add_apply, hJ x hx a l]
  exact ((hw.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.comp 0
    (hgerm x hx l (hf l))).smul (((contDiff_polyField n).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt.comp 0 (hgerm x hx l (hf l)))

end Canon

end
