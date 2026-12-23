/-
The loops of a triangulated punctured surface in the deck group.
-/
import Canon.Lemmas.Covering.LiftConjugation
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.Stabilizer
import Canon.Lemmas.Skein.RogerYang.Independence.SpinFraming
import Canon.Lemmas.Teichmuller.Penner.DeckLoop
import Canon.Lemmas.Teichmuller.Penner.IsotopySurface

/-!
# Free loops in the deck group

The fundamental group of a triangulated punctured surface is its deck group. A free loop goes to
the conjugacy class of the inverse of the deck transformation that moves a lift forward; at a
decorated point its length is read off the matrix of that class, and the loops around the
punctures are the generators of the stabilisers of the cusps and their inverses.

## Main statements

* `IsQuotientCoveringMap.isConj_deckEquiv`: the class of a free loop.
* `Teichmuller.IsVectorModel.exists_stabilizer_of_punctureCircle`: a loop around a puncture.
* `Teichmuller.IsVectorModel.exists_punctureCircle_of_stabilizer`: the loop of a cusp.
-/

open UpperHalfPlane Topology Filter FareySet FareySet.IdealTriangulation Teichmuller
  CategoryTheory FundamentalGroup
open scoped MatrixGroups

namespace IsQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → X} (hp : IsQuotientCoveringMap p G)

/-- A free loop is sent to the class of the inverse of the deck transformation that moves one of
its lifts forward. -/
theorem isConj_deckEquiv {x : X} (e : p ⁻¹' {x}) {γ : FundamentalGroup X x} {c : C(Circle, X)}
    (h : RepresentsLoop γ c) {l : C(ℝ, E)}
    (hl : ∀ s : ℝ, p (l s) = c (Circle.exp (2 * Real.pi * s))) {a : G} (ha : a • l 0 = l 1) :
    IsConj (hp.deckEquiv e γ) a⁻¹ := by
  have hcov := hp.isCoveringMap
  have := hp.isCancelSMul
  obtain ⟨q, hq⟩ := representsLoop_iff_exists_hom.1 h
  have hq' : toArrow γ ≫ q = q ≫ toArrow (circleClass c) := by rw [← hq]; simp
  set e₁ := hcov.monodromy (q : Path.Homotopic.Quotient x (c 1)) e
  have hmon : hcov.monodromy (q : Path.Homotopic.Quotient x (c 1))
      (hcov.monodromy (γ : Path.Homotopic.Quotient x x) e) =
        hcov.monodromy (Path.Homotopic.Quotient.mk (circleLoop c)) e₁ := by
    rw [← hcov.monodromy_trans_apply, ← hcov.monodromy_trans_apply]
    exact congrArg (fun f => hcov.monodromy f e) hq'
  obtain ⟨b, hb⟩ : ∃ b : G, b • l 0 = (e₁ : E) :=
    hp.apply_eq_iff_mem_orbit.1 (show p (e₁ : E) = p (l 0) by rw [e₁.2, hl]; simp)
  -- the loop lifts along a translate of the lift
  have hloop : (hcov.monodromy (Path.Homotopic.Quotient.mk (circleLoop c)) e₁).1 = b • l 1 := by
    have hpc : Continuous fun t : unitInterval => b • l t := by
      have := hp.toContinuousConstSMul
      fun_prop
    have hlift : p ∘ (fun t : unitInterval => b • l t) = circleLoop c := funext fun t => by
      simp only [Function.comp_apply, hp.map_smul, hl]
      rfl
    exact (congrArg (fun Γ : C(unitInterval, E) => Γ 1)
      ((hcov.eq_liftPath_iff' (Γ := ⟨_, hpc⟩)
        ((circleLoop c).source.trans e₁.2.symm)).2 ⟨hlift, by simpa using hb⟩)).symm.trans (by simp)
  -- monodromy commutes with the deck group
  set k := hp.deckEquiv e γ
  have hk : (hcov.monodromy (γ : Path.Homotopic.Quotient x x) e).1 = k⁻¹ • e.1 :=
    hp.deckEquiv_eq_iff.1 rfl
  have hk' : (hcov.monodromy (q : Path.Homotopic.Quotient x (c 1))
      (hcov.monodromy (γ : Path.Homotopic.Quotient x x) e)).1 = k⁻¹ • e₁.1 := by
    have e2 : hcov.monodromy (γ : Path.Homotopic.Quotient x x) e = hp.toPermFiber x k⁻¹ e :=
      Subtype.ext (hk.trans (hp.toPermFiber_apply_apply_coe x k⁻¹ e).symm)
    rw [e2, hp.monodromy_toPermFiber, hp.toPermFiber_apply_apply_coe]
  have heq : k⁻¹ * b = b * a := IsCancelSMul.right_cancel _ _ (l 0) (by
    rw [mul_smul, mul_smul, hb, ← hk', ha, ← hloop, hmon])
  refine isConj_iff.2 ⟨b⁻¹, ?_⟩
  have e3 : k = b * a⁻¹ * b⁻¹ := by
    rw [← inv_inj, ← mul_left_inj b, heq]
    group
  rw [e3]
  group

end IsQuotientCoveringMap

namespace Teichmuller

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {π : E → S} {cusp : C → Filter E} {ι : Type*}
  {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar} {T : IdealTriangulation G π cusp ι}
  {u : C → ℝ × ℝ} {Φ : E ≃ₜ ℍ} {x : DecoratedSpace j}

/-- Matrices of conjugate deck transformations, one of them inverted, have traces equal up to
sign. -/
theorem IsVectorModel.abs_trace_eq (hm : IsVectorModel T j u Φ x) {a b k : G}
    (hk : b * k * b⁻¹ = a⁻¹) {M N : SL(2, ℝ)}
    (hM : ∀ c, mobVec M (u c) = u (k • c) ∨ mobVec M (u c) = -u (k • c))
    (hN : ∀ c, mobVec N (u c) = u (a • c) ∨ mobVec N (u c) = -u (a • c)) :
    |M 0 0 + M 1 1| = |N 0 0 + N 1 1| := by
  obtain ⟨B, hB⟩ := hm.exists_matrix b
  have hinv : ∀ {a : G} {N : SL(2, ℝ)},
      (∀ c, mobVec N (u c) = u (a • c) ∨ mobVec N (u c) = -u (a • c)) →
        ∀ e, Φ (a⁻¹ • e) = N⁻¹ • Φ e := fun {a N} hN e => by
    rw [eq_inv_smul_iff, ← hm.map_smul a N hN, smul_inv_smul]
  have hall : ∀ e : E, (B * M * B⁻¹) • Φ e = N⁻¹ • Φ e := fun e => by
    rw [mul_smul, mul_smul, ← hinv hB, ← hm.map_smul k M hM, ← hm.map_smul b B hB, ← hinv hN,
      ← mul_smul, ← mul_smul, ← hk, mul_assoc]
  have htr : ∀ A : SL(2, ℝ), A⁻¹ 0 0 + A⁻¹ 1 1 = A 0 0 + A 1 1 := fun A => by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, add_comm]
  have hconj : (B * M * B⁻¹) 0 0 + (B * M * B⁻¹) 1 1 = M 0 0 + M 1 1 := by
    rw [← Matrix.trace_fin_two, ← Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_cycle,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      one_mul]
  rw [← hconj, ← htr N]
  rcases sl2_eq_one_or_neg_one_of_eventually_fix (N⁻¹⁻¹ * (B * M * B⁻¹)) UpperHalfPlane.I
    (Eventually.of_forall fun z => by
      rw [← Φ.apply_symm_apply z, mul_smul, hall, inv_smul_smul]) with e | e
  · rw [← inv_mul_eq_one.1 e]
  · rw [inv_mul_eq_iff_eq_mul, mul_neg, mul_one] at e
    rw [e]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, ← neg_add, abs_neg]

/-- The deck transformation of one turn around a puncture generates the stabiliser of a cusp
over it, up to inversion. -/
theorem IsVectorModel.exists_stabilizer_of_turn {g n : ℕ}
    (hS : Surface.IsPuncturedSurface j g n) (hm : IsVectorModel T j u Φ x) {c : C(Circle, S)}
    {E' : ℂ → Sbar} (hE : IsOpenEmbedding E') (hv : E' 0 ∉ Set.range j)
    (hmem : ∀ z ≠ 0, E' z ∈ Set.range j) (hc : ∀ z : Circle, j (c z) = E' z) :
    ∃ (l : C(ℝ, E)) (a : G) (d : C), (∀ s : ℝ, π (l s) = c (Circle.exp (2 * Real.pi * s))) ∧
      a • l 0 = l 1 ∧ Tendsto (fun e => j (π e)) (cusp d) (𝓝 (E' 0)) ∧
      ∀ t, MulAction.stabilizer G d = Subgroup.zpowers t → a = t ∨ a = t⁻¹ := by
  have := t2Space_of_isPuncturedSurface hS
  obtain ⟨hpA, -⟩ := hm.forget_eq
  obtain ⟨Δ, hΔ, hΔmem⟩ := exists_isUniformization_developed T Φ hm.map_smul hm.exists_matrix
  obtain ⟨D, hD, hDs, hDf⟩ := hpA.exists_measurableSet
  obtain ⟨u₀, hu₀⟩ := hΔ.2.1.surjective (c 1)
  obtain ⟨γ, F, L, -⟩ := hΔ.exists_isEndLift_of_chart hS.2.1 hv hE rfl
    (fun z => hmem _ (Complex.exp_ne_zero z)) (z₀ := 0) (u₀ := u₀) (by rw [hu₀, hc]; simp)
  obtain ⟨cc, hcc, ⟨ε, hε, hγ⟩, -⟩ := L.exists_isCuspChart_turn_tendsto hD hDs hDf
  let l : C(ℝ, E) := (Φ.symm : C(ℍ, E)).comp ((⟨F, L.continuous_lift⟩ : C(ℂ, ℍ)).comp
    ⟨fun s : ℝ => (2 * Real.pi * s : ℝ) * Complex.I, by fun_prop⟩)
  have hl : ∀ s : ℝ, π (l s) = c (Circle.exp (2 * Real.pi * s)) := fun s => by
    refine hS.2.1.injective ?_
    rw [hc, Circle.coe_exp]
    exact L.proj_apply _
  -- the deck transformation of one turn
  obtain ⟨a, ha⟩ : ∃ a : G, a • l 0 = l 1 :=
    T.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 (show π (l 1) = π (l 0) by simp [hl])
  obtain ⟨N, hN⟩ := hm.exists_matrix a
  have hNγ : ∀ z : ℍ, N • z = γ • z := by
    refine hΔ.smul_eq_smul ((hΔmem N).2 ⟨a, hN⟩) L.mem (?_ : N • F 0 = γ • F 0)
    have e := hm.map_smul a N hN (l 0)
    rw [ha] at e
    simp [l] at e
    rw [← e, ← L.apply_add]
    simp
  have haΦ : ∀ w : ℍ, Φ (a • Φ.symm (cc • w)) = cc • trans ε • w := fun w => by
    rw [hm.map_smul a N hN, Φ.apply_symm_apply, hNγ, hγ]
  -- the end of the coordinate runs into a cusp
  set endF := map (fun w : ℍ => Φ.symm (cc • w)) atImInfty with hendF
  have hlim : Tendsto (fun w : ℍ => j (π (Φ.symm (cc • w)))) atImInfty (𝓝 (E' 0)) :=
    hcc.tendsto_atImInfty
  have hleave : Tendsto π endF (cocompact S) := by
    refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
    rw [hendF, eventually_map]
    filter_upwards [hlim.eventually ((hK.image hS.2.1.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨y, _, hy⟩ => hv ⟨y, hy⟩)] with w hw hwK
    exact hw ⟨_, hwK, rfl⟩
  have hconn : ∀ A ∈ endF, ∃ B ∈ endF, B ⊆ A ∧ IsPreconnected B := by
    intro A hA
    obtain ⟨Y, hY⟩ := (atImInfty_mem _).1 hA
    refine ⟨Φ.symm '' cuspHoroball cc (max Y 0), ?_, ?_,
      (isPreconnected_cuspHoroball cc (le_max_right _ _)).image _
        Φ.symm.continuous.continuousOn⟩
    · refine (atImInfty_mem _).2 ⟨max Y 0 + 1, fun w hw => ⟨cc • w, ?_, rfl⟩⟩
      exact smul_mem_cuspHoroball.2 (lt_of_lt_of_le (lt_add_one _) hw)
    · rintro _ ⟨z, hz, rfl⟩
      have h := hY (cc⁻¹ • z) ((le_max_left Y 0).trans (le_of_lt hz))
      simpa using h
  have : endF.NeBot := map_neBot
  obtain ⟨d, hd⟩ := T.exists_le_cusp endF inferInstance hleave hconn
  obtain ⟨q, g', s, hqd, hs, hgu, -, -⟩ := hm.exists_coordinate d
  have hq : q.1 = E' 0 := tendsto_nhds_unique (f := fun e => j (π e)) (l := endF)
    (hqd.mono_left hd) hlim
  have had : a • d = d := by
    by_contra hne
    have h1 : map (fun e : E => a • e) endF ≤ endF := by
      rw [hendF, map_map]
      have : Tendsto (fun w : ℍ => trans ε • w) atImInfty atImInfty :=
        atImInfty_basis.tendsto_right_iff.2 fun A _ => (atImInfty_mem _).2
          ⟨A, fun w hw => show A ≤ (trans ε • w).im by rwa [trans_smul_im]⟩
      have e : (fun e : E => a • e) ∘ (fun w : ℍ => Φ.symm (cc • w)) =
          (fun w : ℍ => Φ.symm (cc • w)) ∘ fun w => trans ε • w := funext fun w => by
        simp only [Function.comp_apply]
        rw [← haΦ, Φ.symm_apply_apply]
      rw [e, ← map_map]
      exact map_mono this
    have h2 : map (fun e : E => a • e) endF ≤ cusp (a • d) ⊓ cusp d :=
      le_inf ((map_mono hd).trans_eq (T.map_smul_cusp a d)) (h1.trans hd)
    rw [(T.disjoint_cusp _ _ hne).eq_bot] at h2
    exact (inferInstance : (map (fun e : E => a • e) endF).NeBot).ne (le_bot_iff.1 h2)
  -- the coordinate of the turn is a coordinate at the vector of the cusp
  have hle : map (fun w : ℍ => cc • w) atImInfty ≤ map (fun w : ℍ => g' • w) atImInfty := by
    have h := map_mono (m := Φ) hd
    rw [hm.map_cusp, hendF, map_map] at h
    rw [← comap_horoHeight_mobVec g' hs.ne']
    rcases hgu with e | e <;> rw [e] <;> simpa [Function.comp_def, horoHeight_neg] using h
  set K := g'⁻¹ * cc with hK
  have h10 : K 1 0 = 0 := by
    obtain ⟨A, hA⟩ := (atImInfty_mem _).1 (Filter.le_def.1 hle {z : ℍ | 1 < (g'⁻¹ • z).im}
      ((atImInfty_mem _).2 ⟨2, fun w hw => by simpa using (one_lt_two : (1 : ℝ) < 2).trans_le hw⟩))
    refine lower_left_eq_zero_of_forall_im (Y := A) one_pos fun w hw => ?_
    rw [hK, mul_smul]
    exact hA w hw.le
  have h00 : K 0 0 ≠ 0 := fun h => by
    have := sl2_det K
    rw [h, h10] at this
    simp at this
  have hcu : mobVec cc (s / K 0 0, 0) = u d ∨ mobVec cc (s / K 0 0, 0) = -u d := by
    have e : mobVec cc (s / K 0 0, 0) = mobVec g' (s, 0) := by
      conv_lhs => rw [show cc = g' * K by rw [hK, mul_inv_cancel_left], mobVec_mul]
      congr 1
      simp [mobVec, h10, mul_div_cancel₀, h00]
    rwa [e]
  refine ⟨l, a, d, hl, ha, hq ▸ hqd, fun t ht => ?_⟩
  have hcoord : IsCuspCoordinate j (π ∘ Φ.symm) ⟨E' 0, hv⟩ cc := hcc.isCuspCoordinate hΔ
  rcases hε with rfl | rfl
  · exact hm.eq_or_eq_inv_of_stabilizer ht had hcoord (div_ne_zero hs.ne' h00) hcu haΦ
  · have had' : a⁻¹ • d = d := inv_smul_eq_iff.2 had.symm
    have ha' : ∀ w : ℍ, Φ (a⁻¹ • Φ.symm (cc • w)) = cc • trans 1 • w := fun w => by
      have h := haΦ (trans 1 • w)
      rw [← mul_smul (trans (-1)), ← trans_add, neg_add_cancel, trans_zero, one_smul] at h
      have h' : Φ.symm (cc • w) = a • Φ.symm (cc • trans 1 • w) := by
        rw [← h, Φ.symm_apply_apply]
      rw [h', inv_smul_smul, Φ.apply_symm_apply]
    rcases hm.eq_or_eq_inv_of_stabilizer ht had' hcoord (div_ne_zero hs.ne' h00) hcu ha' with e | e
    · exact Or.inr (inv_eq_iff_eq_inv.1 e)
    · exact Or.inl (inv_inj.1 e)

/-- **A loop around a puncture** is a generator of the stabiliser of a cusp over it, up to
conjugation and inversion. -/
theorem IsVectorModel.exists_stabilizer_of_punctureCircle {g n : ℕ}
    (hS : Surface.IsPuncturedSurface j g n) (hm : IsVectorModel T j u Φ x) {x₀ : S}
    (e₀ : π ⁻¹' {x₀}) {γ : FundamentalGroup S x₀} {c : C(Circle, S)} (h : RepresentsLoop γ c)
    {E' : ℂ → Sbar} (hE : IsOpenEmbedding E') (hv : E' 0 ∉ Set.range j)
    (hmem : ∀ z ≠ 0, E' z ∈ Set.range j) (hc : ∀ z : Circle, j (c z) = E' z) :
    ∃ d t, MulAction.stabilizer G d = Subgroup.zpowers t ∧
      Tendsto (fun e => j (π e)) (cusp d) (𝓝 (E' 0)) ∧
      (IsConj (T.isQuotientCoveringMap.deckEquiv e₀ γ) t ∨
        IsConj (T.isQuotientCoveringMap.deckEquiv e₀ γ) t⁻¹) := by
  obtain ⟨l, a, d, hl, ha, hd, ht'⟩ := hm.exists_stabilizer_of_turn hS hE hv hmem hc
  obtain ⟨k, T₀, pat, hpat⟩ := T.exists_isPatternUnder hS.isOfType
  obtain ⟨t, ht, -⟩ := hpat.exists_stabilizer_eq_zpowers d
  have hconj := T.isQuotientCoveringMap.isConj_deckEquiv e₀ h hl ha
  refine ⟨d, t, ht, hd, ?_⟩
  rcases ht' t ht with rfl | rfl
  · exact Or.inr hconj
  · rw [inv_inv] at hconj
    exact Or.inl hconj

/-- **The loop of a cusp.**  A generator of the stabiliser of a cusp is, up to inversion, the
class of a circle around its puncture. -/
theorem IsVectorModel.exists_punctureCircle_of_stabilizer {g n : ℕ}
    (hS : Surface.IsPuncturedSurface j g n) (hm : IsVectorModel T j u Φ x) {x₀ : S}
    (e₀ : π ⁻¹' {x₀}) {d : C} {t : G} (ht : MulAction.stabilizer G d = Subgroup.zpowers t) :
    ∃ (E' : ℂ → Sbar) (c : C(Circle, S)), IsOpenEmbedding E' ∧ E' 0 ∉ Set.range j ∧
      Tendsto (fun e => j (π e)) (cusp d) (𝓝 (E' 0)) ∧
      (∀ z ≠ 0, E' z ∈ Set.range j) ∧ (∀ z : Circle, j (c z) = E' z) ∧
      (RepresentsLoop ((T.isQuotientCoveringMap.deckEquiv e₀).symm t) c ∨
        RepresentsLoop ((T.isQuotientCoveringMap.deckEquiv e₀).symm t⁻¹) c) := by
  obtain ⟨pt, hpt, hrange, horb⟩ := T.exists_punctureMap hS
  have hmem : pt d ∉ Set.range j := by
    rw [← Set.mem_compl_iff, ← hrange]
    exact Set.mem_range_self d
  have := t2Space_of_isPuncturedSurface hS
  obtain ⟨E', hE, hE0, hEU⟩ := exists_chart_of_isPuncturedSurface hS (x := pt d)
    ((hS.2.2.1.sdiff (t := {pt d})).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl))
  have hEmem : ∀ z ≠ 0, E' z ∈ Set.range j := fun z hz => by
    by_contra h
    exact hEU (Set.mem_range_self z) ⟨h, fun h' => hz (hE.injective (h'.trans hE0.symm))⟩
  choose ρ hρ using fun z : Circle => hEmem z (by simp)
  have hρc : Continuous ρ := by
    rw [hS.2.1.isInducing.continuous_iff]
    exact (hE.continuous.comp continuous_subtype_val).congr fun z => (hρ z).symm
  let c : C(Circle, S) := ⟨ρ, hρc⟩
  obtain ⟨l, a, d', hl, ha, hd', hgen⟩ := hm.exists_stabilizer_of_turn hS hE (by rwa [hE0]) hEmem
    (c := c) hρ
  have : PathConnectedSpace S :=
    T.isQuotientCoveringMap.surjective.pathConnectedSpace T.isQuotientCoveringMap.continuous
  obtain ⟨γ, hγ⟩ := exists_representsLoop x₀ c
  set ψ := T.isQuotientCoveringMap.deckEquiv e₀
  -- the two cusps lie over one puncture
  have hpd : pt d' = pt d := by
    have := T.cusp_neBot d'
    rw [← hE0]
    exact tendsto_nhds_unique (hpt d') hd'
  obtain ⟨b, rfl⟩ := (horb d' d).1 hpd
  have hst : MulAction.stabilizer G d' = Subgroup.zpowers (b⁻¹ * t * b) := by
    refine SetLike.ext fun y => ?_
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_zpowers_iff]
    have e : y • d' = d' ↔ b * y * b⁻¹ ∈ MulAction.stabilizer G (b • d') := by
      simp [MulAction.mem_stabilizer_iff, mul_smul]
    rw [e, ht, Subgroup.mem_zpowers_iff]
    refine exists_congr fun m => ?_
    have hpow : (b⁻¹ * t * b) ^ m = b⁻¹ * t ^ m * b := by
      simpa using conj_zpow (a := b⁻¹) (b := t) (i := m)
    rw [hpow]
    constructor <;> intro hy
    · rw [hy]; group
    · rw [← hy]; group
  have hconj := T.isQuotientCoveringMap.isConj_deckEquiv e₀ hγ hl ha
  have key : ∀ t' : G, IsConj (ψ γ) t' → RepresentsLoop (ψ.symm t') c := fun t' h' => by
    rw [hγ.iff_isConj]
    have := (ψ.symm : G →* FundamentalGroup S x₀).map_isConj h'
    simpa using this
  refine ⟨E', c, hE, by rwa [hE0], by rw [hE0]; exact hpt _, hEmem, hρ, ?_⟩
  rcases hgen _ hst with rfl | rfl
  · refine Or.inr (key _ (hconj.trans ?_))
    exact isConj_iff.2 ⟨b, by group⟩
  · refine Or.inl (key _ (hconj.trans ?_))
    exact isConj_iff.2 ⟨b, by group⟩

end Teichmuller
