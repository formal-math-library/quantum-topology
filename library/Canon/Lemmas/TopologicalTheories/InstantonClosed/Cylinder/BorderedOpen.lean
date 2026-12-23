/-
Uniquely solvable bordered equations on the cylinder stay so under small changes of the operator.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingIndex
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Bordered equations with unique solutions form an open set

A bordered equation `v' + A(t) v + B(t) v = f - Ψ p`, `Q v + M p = y` on bounded paths, `A`
continuous on each test vector, passes to uniform limits, so it is closed.  If its right hand sides have finite codimension and it has
exactly one solution for data in a space `T₀`, it therefore has a bounded solution operator on the
closure `X` of `T₀`.  Every equation with a uniformly close `B`, whose difference keeps `X`, then
has exactly one solution in `X` as well, by an operator which is continuous in `B`.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsWeak.of_tendsto`: uniform limits of solutions.
* `FarTopology.InstantonClosed.Cylinder.exists_solutionOperator`: the solution operator.
* `FarTopology.InstantonClosed.Cylinder.exists_solutionOperator_near`: nearby equations.
* `FarTopology.InstantonClosed.Cylinder.exists_solutionOperator_nhds`: continuous families.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S H P Y : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {i : S →ₗ[ℝ] H} {B B' : ℝ →ᵇ (H →L[ℝ] H)}

/-- Uniform limits of solutions are solutions. -/
theorem IsWeak.of_tendsto {A : S →ₗ[ℝ] H} {f v : ℕ → ℝ →ᵇ H} {g w : ℝ →ᵇ H}
    (h : ∀ n, IsWeak i A B (f n) (v n)) (hf : Tendsto f atTop (𝓝 g))
    (hv : Tendsto v atTop (𝓝 w)) : IsWeak i A B g w :=
  mem_weakGraph.1 ((isClosed_weakGraph (A := fun _ => A) (fun _ => continuous_const) B).mem_of_tendsto
    (hf.prodMk_nhds hv) (Eventually.of_forall fun n => h n))

variable {A : ℝ → S →ₗ[ℝ] H}

variable {Ψ : P →L[ℝ] (ℝ →ᵇ H)} {Q : (ℝ →ᵇ H) →L[ℝ] Y} {M : P →L[ℝ] Y}

variable [CompleteSpace H] [CompleteSpace P]

/-- **The solution operator.**  If the right hand sides have finite codimension, the homogeneous
bordered equation has only the zero solution and data in `T₀` have solutions in `T₀`, then data in
the closure of `T₀` have exactly one solution there, given by a bounded operator. -/
theorem exists_solutionOperator [FiniteDimensional ℝ Y] {T₀ : Submodule ℝ (ℝ →ᵇ H)}
    (hA : ∀ φ, Continuous fun t => A t φ)
    (hfin : FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i A B))
    (hinj : ∀ (x : ℝ →ᵇ H) p, IsWeakPath i A B ⇑(-Ψ p) x → Q x + M p = 0 → x = 0 ∧ p = 0)
    (hsol : ∀ f ∈ T₀, ∀ y, ∃ x ∈ T₀, ∃ p, IsWeakPath i A B ⇑(f - Ψ p) x ∧ Q x + M p = y) :
    ∃ R : T₀.topologicalClosure × Y →L[ℝ] T₀.topologicalClosure × P, ∀ w x,
      (IsWeakPath i A B ⇑((w.1 : ℝ →ᵇ H) - Ψ x.2) (x.1 : ℝ →ᵇ H) ∧ Q x.1 + M x.2 = w.2) ↔
        x = R w := by
  set G := weakGraph i A B
  have : CompleteSpace G := (isClosed_weakGraph hA B).completeSpace_coe
  let Γ : G × P →L[ℝ] (ℝ →ᵇ H) × Y :=
    (ContinuousLinearMap.fst ℝ _ _ ∘L G.subtypeL ∘L ContinuousLinearMap.fst ℝ _ _ +
      Ψ ∘L ContinuousLinearMap.snd ℝ _ _).prod
    (Q ∘L ContinuousLinearMap.snd ℝ _ _ ∘L G.subtypeL ∘L ContinuousLinearMap.fst ℝ _ _ +
      M ∘L ContinuousLinearMap.snd ℝ _ _)
  have hΓ : ∀ v, Γ v = ((v.1 : (ℝ →ᵇ H) × (ℝ →ᵇ H)).1 + Ψ v.2,
      Q (v.1 : (ℝ →ᵇ H) × (ℝ →ᵇ H)).2 + M v.2) := fun v => rfl
  have hker : Γ.ker = ⊥ := LinearMap.ker_eq_bot'.2 fun v hv => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hΓ v).symm.trans hv)
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hw : IsWeakPath i A B ⇑(-Ψ v.2) (v.1 : (ℝ →ᵇ H) × (ℝ →ᵇ H)).2 :=
      eq_neg_of_add_eq_zero_left h1 ▸ v.1.2
    obtain ⟨hx, hp⟩ := hinj _ _ hw h2
    rw [hp, map_zero, add_zero] at h1
    exact Prod.ext (Subtype.ext (Prod.ext h1 hx)) hp
  have hclosed : IsClosed (Γ.range : Set ((ℝ →ᵇ H) × Y)) := by
    obtain ⟨V, hV⟩ := (pathRightHandSides i A B).exists_isCompl
    have : FiniteDimensional ℝ V :=
      (Submodule.quotientEquivOfIsCompl _ V hV).finiteDimensional
    have : FiniteDimensional ℝ (((ℝ →ᵇ H) × Y) ⧸ Γ.range) :=
      Module.Finite.of_surjective (Γ.range.mkQ ∘ₗ LinearMap.prodMap V.subtype LinearMap.id) <| by
        rintro ⟨f, y⟩
        obtain ⟨r, hr, u, hu, rfl⟩ := Submodule.mem_sup.1
          (hV.sup_eq_top.ge (Submodule.mem_top (x := f)))
        obtain ⟨v, hv⟩ := mem_pathRightHandSides.1 hr
        refine ⟨(⟨u, hu⟩, y - Q v), (Submodule.Quotient.eq Γ.range).2 ?_⟩
        exact ⟨((⟨(-r, -v), neg_mem (show (r, v) ∈ G from hv)⟩ : G), (0 : P)), by simp [hΓ]⟩
    obtain ⟨W, hW⟩ := Γ.range.exists_isCompl
    have : FiniteDimensional ℝ W := (Submodule.quotientEquivOfIsCompl _ W hW).finiteDimensional
    exact Γ.closed_complemented_range_of_isCompl_of_ker_eq_bot W hW
      W.closed_of_finiteDimensional hker
  set X := T₀.topologicalClosure
  have hT₀ : ∀ f ∈ T₀, ∀ y, ∃ v, Γ v = (f, y) ∧ (v.1 : (ℝ →ᵇ H) × (ℝ →ᵇ H)).2 ∈ T₀ :=
    fun f hf y => by
      obtain ⟨x, hx, p, hw, hy⟩ := hsol f hf y
      exact ⟨(⟨(f - Ψ p, x), hw⟩, p), by simp [hΓ, hy], hx⟩
  have hmem : ∀ w : X × Y, ((w.1 : ℝ →ᵇ H), w.2) ∈ Γ.range := fun w =>
    closure_minimal (t := (fun f => (f, w.2)) ⁻¹' (Γ.range : Set ((ℝ →ᵇ H) × Y)))
      (fun f hf => let ⟨v, hv, _⟩ := hT₀ f hf w.2; ⟨v, hv⟩)
      (hclosed.preimage (Continuous.prodMk_left w.2)) w.1.2
  let e := Γ.equivRange (LinearMap.ker_eq_bot.1 hker) hclosed
  let R₀ : X × Y →L[ℝ] G × P := (e.symm : Γ.range →L[ℝ] G × P) ∘L
    ((X.subtypeL.prodMap (ContinuousLinearMap.id ℝ Y)).codRestrict _ hmem)
  have hR₀ : ∀ w, Γ (R₀ w) = ((w.1 : ℝ →ᵇ H), w.2) := fun w =>
    congrArg Subtype.val (e.apply_symm_apply _)
  have hX : ∀ w, (R₀ w).1.1.2 ∈ X := fun w => by
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 w.1.2
    refine mem_closure_of_tendsto (((continuous_snd.comp (continuous_subtype_val.comp
      continuous_fst)).comp R₀.continuous).tendsto w |>.comp
        (f := fun k => ((⟨u k, T₀.le_topologicalClosure (hu k)⟩ : X), w.2))
          ((tendsto_subtype_rng.2 hlim).prodMk_nhds tendsto_const_nhds)) ?_
    refine Eventually.of_forall fun k => ?_
    obtain ⟨v, hv, hvT⟩ := hT₀ _ (hu k) w.2
    have he : R₀ (⟨u k, T₀.le_topologicalClosure (hu k)⟩, w.2) = v :=
      LinearMap.ker_eq_bot.1 hker ((hR₀ _).trans hv.symm)
    simp only [Function.comp_apply, he]
    exact hvT
  let R : X × Y →L[ℝ] X × P :=
    ((ContinuousLinearMap.snd ℝ _ _ ∘L G.subtypeL ∘L ContinuousLinearMap.fst ℝ _ _ ∘L
      R₀).codRestrict X hX).prod (ContinuousLinearMap.snd ℝ _ _ ∘L R₀)
  refine ⟨R, fun w x => ⟨fun ⟨hw, hy⟩ => ?_, ?_⟩⟩
  · have h : Γ (⟨((w.1 : ℝ →ᵇ H) - Ψ x.2, (x.1 : ℝ →ᵇ H)), hw⟩, x.2) = Γ (R₀ w) := by
      rw [hR₀, hΓ]
      simp [hy]
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (LinearMap.ker_eq_bot.1 hker h)
    exact Prod.ext (Subtype.ext (congrArg (fun v : G => v.1.2) h1)) h2
  · rintro rfl
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hΓ _).symm.trans (hR₀ w))
    refine ⟨?_, h2⟩
    show IsWeakPath i A B ⇑((w.1 : ℝ →ᵇ H) - Ψ (R₀ w).2) (R₀ w).1.1.2
    rw [show (w.1 : ℝ →ᵇ H) = _ from h1.symm, add_sub_cancel_right]
    exact (R₀ w).1.2

variable {X : Submodule ℝ (ℝ →ᵇ H)} [CompleteSpace X]

omit [CompleteSpace H] in
/-- **Nearby equations.**  With a term `B'` close to `B`, whose difference keeps `X`, the bordered
equation still has exactly one solution in `X` for all data, by an operator close to that of
`B`. -/
theorem exists_solutionOperator_near {R : X × Y →L[ℝ] X × P}
    (hR : ∀ w x, (IsWeakPath i A B ⇑((w.1 : ℝ →ᵇ H) - Ψ x.2) (x.1 : ℝ →ᵇ H) ∧
      Q x.1 + M x.2 = w.2) ↔ x = R w)
    (hmap : ∀ x ∈ X, mulOp (B' - B) x ∈ X) (hB' : ‖B' - B‖ * ‖R‖ ≤ 1 / 2) :
    ∃ R' : X × Y →L[ℝ] X × P,
      (∀ w x, (IsWeakPath i A B' ⇑((w.1 : ℝ →ᵇ H) - Ψ x.2) (x.1 : ℝ →ᵇ H) ∧
        Q x.1 + M x.2 = w.2) ↔ x = R' w) ∧
        ‖R' - R‖ ≤ 2 * ‖R‖ ^ 2 * ‖B' - B‖ := by
  set δ : X →L[ℝ] X := (mulOp (B' - B) ∘L X.subtypeL).codRestrict X fun x => hmap x x.2
  have hδ : ∀ x, ((δ x : X) : ℝ →ᵇ H) = mulOp (B' - B) x := fun x => rfl
  set E : X × P →L[ℝ] X × P := R ∘L ContinuousLinearMap.inl ℝ X Y ∘L δ ∘L
    ContinuousLinearMap.fst ℝ X P with hE
  have hEx : ∀ x : X × P, E x = R (δ x.1, 0) := fun x => rfl
  have hEle : ∀ x, ‖E x‖ ≤ ‖R‖ * ‖B' - B‖ * ‖x‖ := fun x => by
    rw [hEx, mul_assoc]
    refine (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg R))
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    exact ((mulOp (B' - B)).le_opNorm _).trans (mul_le_mul (norm_mulOp_le _) (le_max_left _ _)
      (norm_nonneg _) (norm_nonneg (B' - B)))
  have hlt : ‖-E‖ < 1 := by
    rw [ContinuousLinearMap.opNorm_neg]
    refine (E.opNorm_le_bound (by positivity) hEle).trans_lt ?_
    rw [mul_comm]
    linarith
  set U := Units.oneSub (-E) hlt
  set R' : X × Y →L[ℝ] X × P := (↑U⁻¹ : X × P →L[ℝ] X × P) ∘L R
  have hU : ∀ z, (U : X × P →L[ℝ] X × P) z = z + E z := fun z => by simp [U]
  have hfix : ∀ w x, x + E x = R w ↔ x = R' w := fun w x => by
    rw [← hU]
    constructor
    · intro h
      rw [show R' w = (↑U⁻¹ : X × P →L[ℝ] X × P) (R w) from rfl, ← h,
        ← mul_apply_eq_comp, U.inv_mul, one_apply_eq_self]
    · rintro rfl
      show (U * ↑U⁻¹ : X × P →L[ℝ] X × P) (R w) = R w
      rw [U.mul_inv, one_apply_eq_self]
  refine ⟨R', fun w x => ?_, ?_⟩
  · rw [← hfix, hEx]
    refine Iff.trans ?_ (eq_sub_iff_add_eq (a := x) (b := R w))
    rw [← map_sub, ← hR]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, Submodule.coe_sub, hδ]
    refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · convert h.change ⇑B using 1
      funext t
      simp
      abel
    · convert h.change ⇑B' using 1
      funext t
      simp
      abel
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have hx : R' w + E (R' w) = R w := (hfix w _).2 rfl
    have hdiff : (R' - R) w = -E (R' w) := by
      rw [sub_apply, ← hx]
      abel
    have hb : ‖R' w‖ ≤ 2 * (‖R‖ * ‖w‖) := by
      have h1 : ‖R' w‖ ≤ ‖R w‖ + ‖E (R' w)‖ := by
        conv_lhs => rw [eq_sub_of_add_eq hx]
        exact norm_sub_le _ _
      nlinarith [R.le_opNorm w, hEle (R' w), norm_nonneg (R' w)]
    rw [hdiff, norm_neg]
    refine (hEle _).trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_)
    ring

omit [CompleteSpace H] in
/-- **Families.**  Near a parameter at which the bordered equation has exactly one solution in `X`
for all data it has solution operators, which depend continuously on the parameter. -/
theorem exists_solutionOperator_nhds {Z : Type*} [TopologicalSpace Z]
    {B : Z → ℝ →ᵇ (H →L[ℝ] H)} (hB : Continuous B)
    (hmap : ∀ z z', ∀ x ∈ X, mulOp (B z' - B z) x ∈ X) {z₀ : Z} {R₀ : X × Y →L[ℝ] X × P}
    (hR₀ : ∀ w x, (IsWeakPath i A (B z₀) ⇑((w.1 : ℝ →ᵇ H) - Ψ x.2) (x.1 : ℝ →ᵇ H) ∧
      Q x.1 + M x.2 = w.2) ↔ x = R₀ w) :
    ∃ V ∈ 𝓝 z₀, ∃ R : Z → X × Y →L[ℝ] X × P, ContinuousOn R V ∧ ∀ z ∈ V, ∀ w x,
      (IsWeakPath i A (B z) ⇑((w.1 : ℝ →ᵇ H) - Ψ x.2) (x.1 : ℝ →ᵇ H) ∧ Q x.1 + M x.2 = w.2) ↔
        x = R z w := by
  classical
  have hd : ∀ z₁, Continuous fun z => ‖B z - B z₁‖ := fun z₁ =>
    (hB.dist continuous_const).congr fun z => dist_eq_norm (B z) (B z₁)
  have hd0 : ∀ z, ‖B z - B z‖ = 0 := fun z => (dist_eq_norm (B z) (B z)).symm.trans (dist_self _)
  set V := {z | ‖B z - B z₀‖ * ‖R₀‖ < 1 / 2}
  have hV : V ∈ 𝓝 z₀ :=
    (isOpen_lt ((hd z₀).mul_const _) continuous_const).mem_nhds
      (show ‖B z₀ - B z₀‖ * ‖R₀‖ < 1 / 2 by rw [hd0, zero_mul]; norm_num)
  set R : Z → X × Y →L[ℝ] X × P := fun z => if hz : ‖B z - B z₀‖ * ‖R₀‖ ≤ 1 / 2 then
    (exists_solutionOperator_near hR₀ (hmap z₀ z) hz).choose else R₀
  have hR : ∀ z ∈ V, ∀ w x, (IsWeakPath i A (B z) ⇑((w.1 : ℝ →ᵇ H) - Ψ x.2) (x.1 : ℝ →ᵇ H) ∧
      Q x.1 + M x.2 = w.2) ↔ x = R z w := fun z (hz : ‖B z - B z₀‖ * ‖R₀‖ < 1 / 2) => by
    simp only [R, dif_pos hz.le]
    exact (exists_solutionOperator_near hR₀ (hmap z₀ z) hz.le).choose_spec.1
  refine ⟨V, hV, R, fun z hz => ?_, hR⟩
  show Tendsto R (𝓝[V] z) (𝓝 (R z))
  refine (tendsto_iff_norm_sub_tendsto_zero (E := X × Y →L[ℝ] X × P)).2 ?_
  have h0 : Tendsto (fun z' => ‖B z' - B z‖) (𝓝[V] z) (𝓝 0) := by
    simpa only [hd0] using ((hd z).tendsto z).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun z' => norm_nonneg (R z' - R z)) ?_
    (by simpa using h0.const_mul (2 * ‖R z‖ ^ 2))
  filter_upwards [(by simpa using h0.mul_const ‖R z‖ :
      Tendsto (fun z' => ‖B z' - B z‖ * ‖R z‖) (𝓝[V] z) (𝓝 0)).eventually
        (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)), self_mem_nhdsWithin] with z' hz' hmem
  obtain ⟨R', hR', hle⟩ := exists_solutionOperator_near (hR z hz) (hmap z z') hz'
  rwa [show R z' = R' from ContinuousLinearMap.ext fun w =>
    (hR' w _).1 ((hR z' hmem w _).2 rfl)]

end FarTopology.InstantonClosed.Cylinder
