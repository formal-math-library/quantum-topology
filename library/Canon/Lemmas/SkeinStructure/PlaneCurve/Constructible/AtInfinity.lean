/-
Real algebraic sets outside large sublevel sets.
-/
import Canon.Lemmas.RealAlgebraic.Trivialisation
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Integral

/-!
# Algebraic sets at infinity

Let a polynomial have compact sublevel sets on an algebraic set `A`.  Above a bound all its level
sets in `A` are moved to one another continuously, so the one-point compactification is covered by
`A` and a contractible open set around the added point, which meet in a level set times a half
line.  So `A` has homology of finite type and its Euler characteristic is the compactly supported
one plus that of a high level set.

## Main results

* `SkeinStructure.Constructible.exists_eulerCharacteristic_eq_chi_add_chi_level`.
-/

open Set Topology Filter AlgebraicTopology MvPolynomial RealAlgebraic
open scoped ContinuousMap

noncomputable section

namespace SkeinStructure.Constructible

variable {σ : Type} [Fintype σ]

/-- Above a bound the level sets of a polynomial in an algebraic set are moved to any one of them
by maps continuous in the level. -/
theorem exists_levelTrivialisation {A : Set (σ → ℝ)} (hA : IsAlgebraic A) (ρ : MvPolynomial σ ℝ) :
    ∃ T : ℝ, ∀ R : Ioi T, ∃ F G : Ioi T → (σ → ℝ) → (σ → ℝ),
      Continuous (fun z : Ioi T × (σ → ℝ) => F z.1 z.2) ∧
      Continuous (fun z : Ioi T × (σ → ℝ) => G z.1 z.2) ∧
      (∀ t x, G t (F t x) = x ∧ F t (G t x) = x) ∧
      (∀ t x, F t x ∈ A ↔ x ∈ A) ∧ ∀ t x, eval (F t x) ρ = t ↔ eval x ρ = R := by
  classical
  obtain ⟨p, rfl⟩ := hA
  let i := Fintype.equivFin σ
  let e : (σ → ℝ) ≃ₜ (Fin (Fintype.card σ) → ℝ) := Homeomorph.piCongrLeft (Y := fun _ => ℝ) i
  have he : ∀ (q : MvPolynomial σ ℝ) (t : ℝ) x,
      eval (withParameter t (e x)) (rename (fun j => some (i j)) q) = eval x q := fun q t x => by
    rw [eval_rename]
    congr 2
    ext j
    show Equiv.piCongrLeft (fun _ => ℝ) i x (i j) = x j
    exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) i x j
  obtain ⟨E, hE⟩ := exists_trivialisation (Fintype.card σ)
    {rename (fun j => some (i j)) p, rename (fun j => some (i j)) ρ - X none}
  obtain ⟨T, hT⟩ := E.exists_le
  refine ⟨T, fun R => ?_⟩
  obtain ⟨F, G, hF, hG, hFG, -, h0⟩ := hE (Ioi T) isPreconnected_Ioi
    (Set.disjoint_left.2 fun t ht htE => (hT t htE).not_gt ht) R
  refine ⟨fun t x => e.symm (F t (e x)), fun t x => e.symm (G t (e x)),
    e.symm.continuous.comp (hF.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))),
    e.symm.continuous.comp (hG.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))),
    fun t x => by simp [(hFG t (e x)).1, (hFG t (e x)).2], fun t x => ?_, fun t x => ?_⟩
  · have h := h0 _ (Finset.mem_insert_self _ _) t (e x)
    rw [← e.apply_symm_apply (F t (e x)), he, he] at h
    exact h
  · have h := h0 _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) t (e x)
    rw [← e.apply_symm_apply (F t (e x)), map_sub, map_sub, he, he, sub_eq_zero, sub_eq_zero,
      eval_X, eval_X] at h
    exact h

/-- A compact algebraic set has homology of finite type. -/
theorem exists_isHomologyFinite_of_isAlgebraic {A : Set (σ → ℝ)} (hA : IsAlgebraic A)
    (hc : IsCompact A) : ∃ N, IsHomologyFinite A N := by
  obtain ⟨U, hU, hAU, r, hr, hrm, hrid⟩ := hA.isNbhdRetract
  exact exists_isHomologyFinite_of_retraction hc hU hAU
    ⟨fun p => ⟨r p, hrm p.2⟩, (continuousOn_iff_continuous_domRestrict.1 hr).subtype_mk _⟩
    fun p => Subtype.ext (hrid p.2)

/-- The level of a point. -/
private def level {A : Set (σ → ℝ)} (ρ : MvPolynomial σ ℝ) (a : A) : ℝ :=
  eval (a : σ → ℝ) ρ

omit [Fintype σ] in
/-- The level is continuous. -/
private theorem continuous_level {A : Set (σ → ℝ)} (ρ : MvPolynomial σ ℝ) :
    Continuous (level (A := A) ρ) :=
  (MvPolynomial.continuous_eval ρ).comp continuous_subtype_val

omit [Fintype σ] in
/-- A neighbourhood of the added point is made by the points of high level. -/
private theorem isOpen_aboveLevel {A : Set (σ → ℝ)} {ρ : MvPolynomial σ ℝ} (hA : IsClosed A)
    (hρ : ∀ R : ℝ, IsCompact (A ∩ {x | eval x ρ ≤ R})) (B : ℝ) :
    IsOpen ({a : A | level ρ a ≤ B}.image ((↑) : A → OnePoint A))ᶜ := by
  refine OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_le (continuous_level ρ) continuous_const, ?_⟩
  rw [hA.isClosedEmbedding_subtypeVal.isEmbedding.isCompact_iff]
  convert hρ B using 1
  ext x
  simp [level, and_comm]

/-- **Algebraic sets at infinity.**  For a polynomial with compact sublevel sets on an algebraic
set `A` and every high enough level, `A` has homology of finite type and its Euler characteristic
is the compactly supported one plus that of the level set. -/
theorem exists_eulerCharacteristic_eq_chi_add_chi_level {A : Set (σ → ℝ)} (hA : IsAlgebraic A)
    (ρ : MvPolynomial σ ℝ) (hρ : ∀ R : ℝ, IsCompact (A ∩ {x | eval x ρ ≤ R})) :
    ∃ T : ℝ, ∀ R > T, (∃ N, IsHomologyFinite A N) ∧
      eulerCharacteristic A = chi A + chi (A ∩ {x | eval x ρ = R}) := by
  classical
  obtain ⟨T, hT⟩ := exists_levelTrivialisation hA ρ
  refine ⟨T, fun R hR => ?_⟩
  obtain ⟨F, G, hF, hG, hFG, hFA, hFρ⟩ := hT ⟨R, hR⟩
  set L := A ∩ {x | eval x ρ = R} with hL
  have hLa : IsAlgebraic L := by
    refine hA.inter ⟨ρ - C R, Set.ext fun x => ?_⟩
    simp [sub_eq_zero]
  have hLc : IsCompact L := (hρ R).of_isClosed_subset hLa.isClosed
    (inter_subset_inter_right _ fun x hx => le_of_eq hx)
  -- the open cover of the one-point compactification
  set Ω := OnePoint A
  set U : Set Ω := range ((↑) : A → Ω) with hU
  set V : Set Ω := ({a : A | level ρ a ≤ R}.image ((↑) : A → Ω))ᶜ with hV
  have hUo : IsOpen U := OnePoint.isOpen_range_coe
  have hVo : IsOpen V := isOpen_aboveLevel hA.isClosed hρ R
  have hinfV : (OnePoint.infty : Ω) ∈ V := by simp [hV]
  have hcoeV : ∀ a : A, (a : Ω) ∈ V ↔ R < level ρ a := fun a => by simp [hV]
  have hUV : interior U ∪ interior V = univ := by
    rw [hUo.interior_eq, hVo.interior_eq]
    refine eq_univ_of_forall fun v => ?_
    induction v using OnePoint.rec with
    | infty => exact Or.inr hinfV
    | coe a => exact Or.inl ⟨a, rfl⟩
  -- the high levels are products
  let W : Set A := {a | R < level ρ a}
  have hmemT : ∀ a : W, level ρ a.1 ∈ Ioi T := fun a => hR.trans a.2
  let down : W → σ → ℝ := fun a => G ⟨_, hmemT a⟩ (a.1 : σ → ℝ)
  have hdownc : Continuous down :=
    hG.comp ((((continuous_level ρ).comp continuous_subtype_val).subtype_mk hmemT).prodMk
      (continuous_subtype_val.comp continuous_subtype_val))
  have hdown : ∀ a : W, down a ∈ L := fun a => by
    refine ⟨(hFA ⟨_, hmemT a⟩ _).1 ?_, (hFρ ⟨_, hmemT a⟩ _).1 ?_⟩ <;> rw [(hFG _ _).2]
    · exact a.1.2
    · rfl
  have hupA : ∀ (t : Ioi T) (l : L), F t l ∈ A := fun t l => (hFA t _).2 l.2.1
  have hupρ : ∀ (t : Ioi T) (l : L), eval (F t l) ρ = t := fun t l => (hFρ t _).2 l.2.2
  let lift : Ioi R → Ioi T := fun t => ⟨t, hR.trans t.2⟩
  let eW : W ≃ₜ L × Ioi R :=
    { toFun := fun a => (⟨down a, hdown a⟩, ⟨level ρ a.1, a.2⟩)
      invFun := fun z => ⟨⟨F (lift z.2) z.1, hupA _ _⟩,
        show R < eval (F (lift z.2) z.1) ρ by rw [hupρ]; exact z.2.2⟩
      left_inv := fun a => Subtype.ext <| Subtype.ext ((hFG _ _).2)
      right_inv := fun z => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext (hupρ _ _))
        show G ⟨eval (F (lift z.2) z.1) ρ, _⟩ (F (lift z.2) z.1) = z.1
        exact (congrArg (fun t => G t (F (lift z.2) z.1))
          (Subtype.ext (hupρ _ _) : _ = lift z.2)).trans (hFG _ _).1
      continuous_toFun := (hdownc.subtype_mk hdown).prodMk
        (((continuous_level ρ).comp continuous_subtype_val).subtype_mk _)
      continuous_invFun := ((hF.comp (((continuous_subtype_val.comp continuous_snd).subtype_mk
        _).prodMk (continuous_subtype_val.comp continuous_fst))).subtype_mk _).subtype_mk _ }
  have : ContractibleSpace (Ioi R) :=
    (convex_Ioi R).contractibleSpace ⟨R + 1, mem_Ioi.2 (lt_add_one R)⟩
  let eUV : ↥(U ∩ V) ≃ₜ W :=
    ((OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage W).trans
      (Homeomorph.setCongr (by
        ext v
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨⟨a, rfl⟩, (hcoeV a).2 ha⟩
        · rintro ⟨⟨a, rfl⟩, ha⟩
          exact ⟨a, (hcoeV a).1 ha, rfl⟩))).symm
  obtain ⟨hE⟩ := ContractibleSpace.hequiv_unit (Ioi R)
  let eI : ↥(U ∩ V) ≃ₕ L := (eUV.trans eW).toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl L).prodCongr hE).trans
      (Homeomorph.prodPUnit L).toHomotopyEquiv)
  -- the neighbourhood of the added point contracts
  let push : W → Ioi R → A := fun a t => ⟨F (lift t) (down a), (hFA _ _).2 (hdown a).1⟩
  have hpushc : Continuous fun z : W × Ioi R => push z.1 z.2 :=
    (hF.comp (((continuous_subtype_val.comp continuous_snd).subtype_mk _).prodMk
      (hdownc.comp continuous_fst))).subtype_mk _
  have hpushρ : ∀ a t, level ρ (push a t) = t := fun a t =>
    (hFρ (lift t) _).2 (hdown a).2
  have hτ : ∀ (s : unitInterval) (a : W), (s : ℝ) < 1 → R + (level ρ a.1 - R) / (1 - s) ∈ Ioi R :=
    fun s a hs => by
      simp only [mem_Ioi, lt_add_iff_pos_right]
      exact div_pos (sub_pos.2 a.2) (sub_pos.2 hs)
  let Hfun : unitInterval × V → Ω := fun z =>
    match (z.2 : Ω) with
    | some a => if h : (z.1 : ℝ) < 1 ∧ R < level ρ a then
        ((push ⟨a, h.2⟩ ⟨_, hτ z.1 ⟨a, h.2⟩ h.1⟩ : A) : Ω) else OnePoint.infty
    | none => OnePoint.infty
  have hHmem : ∀ z, Hfun z ∈ V := by
    rintro ⟨s, v, hv⟩
    induction v using OnePoint.rec with
    | infty => exact hinfV
    | coe a =>
      show (if h : _ then _ else _) ∈ V
      split_ifs with h
      · exact (hcoeV _).2 (by rw [hpushρ]; exact hτ _ _ h.1)
      · exact hinfV
  have hHc : Continuous Hfun := by
    refine continuous_iff_continuousAt.2 ?_
    rintro ⟨s, v, hv⟩
    -- near a point sent to infinity the images have high levels
    have key : ∀ {z₀ : unitInterval × V}, Hfun z₀ = OnePoint.infty →
        (∀ B : ℝ, ∀ᶠ z in 𝓝 z₀, ∀ a : A, (z.2 : Ω) = a → (z.1 : ℝ) < 1 →
          B < R + (level ρ a - R) / (1 - z.1)) → ContinuousAt Hfun z₀ := by
      intro z₀ h₀ hbig O hO
      rw [h₀] at hO
      obtain ⟨K, ⟨hKcl, hKc⟩, hK⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hO
      obtain ⟨B, hB⟩ := hKc.bddAbove_image (continuous_level ρ).continuousOn
      refine mem_map.2 ?_
      filter_upwards [hbig B] with z hz
      obtain ⟨s', v', hv'⟩ := z
      induction v' using OnePoint.rec with
      | infty => exact hK (Or.inr rfl)
      | coe a =>
        show (if h : _ then _ else _) ∈ O
        split_ifs with h
        · refine hK (Or.inl ⟨_, fun hmem => ?_, rfl⟩)
          have := hB ⟨_, hmem, rfl⟩
          rw [hpushρ] at this
          linarith [hz a rfl h.1]
        · exact hK (Or.inr rfl)
    induction v using OnePoint.rec with
    | infty =>
      refine key rfl fun B => ?_
      have h1 : IsOpen {z : unitInterval × V |
          (z.2 : Ω) ∈ ({a : A | level ρ a ≤ max B R}.image ((↑) : A → Ω))ᶜ} :=
        (isOpen_aboveLevel hA.isClosed hρ _).preimage (continuous_subtype_val.comp continuous_snd)
      filter_upwards [h1.mem_nhds fun ⟨a, _, h⟩ => OnePoint.coe_ne_infty a h] with z hz a ha h1
      have hlt : max B R < level ρ a := not_le.1 fun h => hz ⟨a, h, ha.symm⟩
      have hpos : 0 ≤ level ρ a - R := by linarith [le_max_right B R]
      have : level ρ a - R ≤ (level ρ a - R) / (1 - z.1) := by
        rw [le_div_iff₀ (sub_pos.2 h1)]
        exact mul_le_of_le_one_right hpos (by linarith [z.1.2.1])
      linarith [le_max_left B R]
    | coe a₀ =>
      have ha₀ : R < level ρ a₀ := (hcoeV a₀).1 hv
      let emb : unitInterval × W → unitInterval × V := fun z => (z.1, ⟨(z.2.1 : Ω), (hcoeV _).2 z.2.2⟩)
      have hWV : IsOpenEmbedding fun a : W => ((a.1 : A) : Ω) :=
        OnePoint.isOpenEmbedding_coe.comp
          (isOpen_lt continuous_const (continuous_level ρ)).isOpenEmbedding_subtypeVal
      have hemb : IsOpenEmbedding emb := IsOpenEmbedding.id.prodMap
        (⟨hWV.isEmbedding.codRestrict V fun a => (hcoeV _).2 a.2, by
          convert hWV.isOpen_range.preimage continuous_subtype_val using 1
          ext v
          simp [Set.range, Subtype.ext_iff]⟩ :
          IsOpenEmbedding fun a : W => (⟨((a.1 : A) : Ω), (hcoeV _).2 a.2⟩ : V))
      rw [show ((s, ⟨(a₀ : Ω), hv⟩) : unitInterval × V) = emb (s, ⟨a₀, ha₀⟩) from rfl]
      by_cases hs : (s : ℝ) < 1
      · refine hemb.continuousAt_iff.1 ?_
        let O : Set (unitInterval × W) := {z | (z.1 : ℝ) < 1}
        have hO : IsOpen O :=
          isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
        have hc : Continuous fun z : O =>
            ((push z.1.2 ⟨_, hτ z.1.1 z.1.2 z.2⟩ : A) : Ω) := by
          refine OnePoint.continuous_coe.comp (hpushc.comp
            ((continuous_snd.comp continuous_subtype_val).prodMk (Continuous.subtype_mk ?_ _)))
          refine continuous_const.add (Continuous.div ?_ ?_ fun z => (sub_pos.2 z.2).ne')
          · exact ((continuous_level ρ).comp (continuous_subtype_val.comp
              (continuous_snd.comp continuous_subtype_val))).sub continuous_const
          · exact continuous_const.sub (continuous_subtype_val.comp
              (continuous_fst.comp continuous_subtype_val))
        refine (continuousOn_iff_continuous_domRestrict.2 (hc.congr fun z => ?_)).continuousAt
          (hO.mem_nhds hs)
        exact (dif_pos (c := (z.1.1 : ℝ) < 1 ∧ R < level ρ z.1.2.1)
          (t := fun h => ((push ⟨z.1.2.1, h.2⟩ ⟨_, hτ z.1.1 ⟨z.1.2.1, h.2⟩ h.1⟩ : A) : Ω))
          (e := fun _ => OnePoint.infty) ⟨z.2, z.1.2.2⟩).symm
      · refine key (dif_neg fun h => hs h.1) fun B => ?_
        have h1 : ∀ᶠ z in 𝓝 (emb (s, ⟨a₀, ha₀⟩)),
            1 - (z.1 : ℝ) < (level ρ a₀ - R) / 2 / (|B - R| + 1) := by
          refine (isOpen_lt (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
            continuous_const).mem_nhds ?_
          show 1 - (s : ℝ) < _
          have : 0 < (level ρ a₀ - R) / 2 / (|B - R| + 1) :=
            div_pos (half_pos (sub_pos.2 ha₀)) (by positivity)
          linarith [not_lt.1 hs]
        have h2 : ∀ᶠ z in 𝓝 (emb (s, ⟨a₀, ha₀⟩)), (z.2 : Ω) ∈
            ((↑) : A → Ω) '' {a : A | R + (level ρ a₀ - R) / 2 < level ρ a} :=
          ((OnePoint.isOpenEmbedding_coe.isOpenMap _
            (isOpen_lt continuous_const (continuous_level ρ))).preimage
              (continuous_subtype_val.comp continuous_snd)).mem_nhds
            ⟨a₀, show R + (level ρ a₀ - R) / 2 < level ρ a₀ by linarith, rfl⟩
        filter_upwards [h1, h2] with z hz1 hz2 a ha hz
        obtain ⟨b, hb, hbz⟩ := hz2
        obtain rfl : b = a := OnePoint.coe_injective (hbz.trans ha)
        have hb' : R + (level ρ a₀ - R) / 2 < level ρ b := hb
        rw [lt_div_iff₀ (by positivity)] at hz1
        have hlt : |B - R| + 1 < (level ρ b - R) / (1 - z.1) := by
          rw [lt_div_iff₀ (sub_pos.2 hz), mul_comm]
          linarith
        linarith [le_abs_self (B - R)]
  have : ContractibleSpace V := by
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨⟨OnePoint.infty, hinfV⟩, ⟨?_⟩⟩
    exact
      { toFun := fun z => ⟨Hfun z, hHmem z⟩
        continuous_toFun := hHc.subtype_mk _
        map_zero_left := by
          rintro ⟨v, hv⟩
          refine Subtype.ext ?_
          induction v using OnePoint.rec with
          | infty => rfl
          | coe a =>
            show (if h : _ then _ else _) = (a : Ω)
            rw [dif_pos ⟨by norm_num, (hcoeV a).1 hv⟩]
            refine congrArg _ (Subtype.ext ?_)
            show F ⟨R + (level ρ a - R) / (1 - ((0 : unitInterval) : ℝ)), _⟩ (G _ _) = _
            simp only [Icc.coe_zero, sub_zero, div_one, add_sub_cancel]
            exact (hFG _ _).2
        map_one_left := by
          rintro ⟨v, hv⟩
          refine Subtype.ext ?_
          induction v using OnePoint.rec with
          | infty => rfl
          | coe a => exact dif_neg fun h => by simp at h }
  obtain ⟨M, hM⟩ : ∃ M, IsHomologyFinite Ω M := by
    obtain ⟨e, P, -, -, h⟩ := exists_sphereModel σ
    obtain ⟨hKa, hKc, ⟨f⟩⟩ := h A hA
    obtain ⟨M, hM⟩ := exists_isHomologyFinite_of_isAlgebraic hKa hKc
    exact ⟨M, hM.of_homeomorph f.symm⟩
  obtain ⟨k, hk⟩ := exists_isHomologyFinite_of_isAlgebraic hLa hLc
  set N := max (max M k) 1
  have fI : IsHomologyFinite ↥(U ∩ V) N :=
    (hk.of_homotopyEquiv eI).mono ((le_max_right _ _).trans (le_max_left _ _))
  have fU : IsHomologyFinite U N :=
    (hM.mono ((le_max_left _ _).trans (le_max_left _ _))).left_of_cover hUV fI
  let eA : A ≃ₜ U := OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph
  obtain ⟨-, hχ⟩ := IsHomologyFinite.of_cover U V hUV fU
    ((isHomologyFinite_of_contractibleSpace (X := V)).mono (le_max_right _ _)) fI
  refine ⟨⟨N, fU.of_homeomorph eA.symm⟩, ?_⟩
  rw [eulerCharacteristic_eq_of_homotopyEquiv eI, ← eulerCharacteristic_eq_of_homeomorph eA,
    PlaneCurve.eulerCharacteristic_eq_one V] at hχ
  rw [chi_eq_closedValue hA, closedValue, chi_eq_closedValue hLa, closedValue_of_isCompact hLa hLc]
  change eulerCharacteristic Ω = _ at hχ
  linarith

end SkeinStructure.Constructible

end
