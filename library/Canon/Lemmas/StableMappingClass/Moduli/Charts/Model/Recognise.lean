/-
Curves near a stable curve in the model family: neighbourhoods and nearby isomorphisms.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Limit
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.Member
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.TestPoints
import Canon.Lemmas.StableMappingClass.Moduli.Charts.RecognitionBase
import Canon.Lemmas.StableMappingClass.Moduli.Charts.SliceData
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.ChangeCoordinates

/-!
# What recognition gives for the model family

When the curves nearly within `C` are model curves with small parameters, the classes of the
model family near the origin fill a neighbourhood of the class of `C`, and every automorphism `γ`
of `C` is near isomorphisms between nearby curves of the family: the curve at `a`, read by its
map composed with the inverse of `γ`, is recognised as the curve at some `a'`, and the
isomorphisms so obtained tend to an automorphism which has to be `γ`.

## Main results

* `CoverDiscs.exists_iso_curveFamily`, `CoverDiscs.nhds_curveFamily`.
-/

open Set Metric Filter Topology Function

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)
  (hN : ∃ f P r, F.Normalises f P r)

/-- **Neighbourhoods.**  The classes of the model family near the origin fill a neighbourhood of
the class of its curve there. -/
theorem nhds_curveFamily
    (hnhds : ∀ U ∈ 𝓝 (0 : Param F.crit C.nodes n),
      {x | ∃ w ∈ U, ∃ hw : ‖w‖ < 1 / 8, StableNodalCurve.Moduli.mk (F.curve w hN hw) = x} ∈
        𝓝 (StableNodalCurve.Moduli.mk C)) :
    ∀ V ∈ 𝓝 (0 : Fin F.paramDim → ℂ),
      (fun a => StableNodalCurve.Moduli.mk (F.curveFamily hN a)) '' V ∈
        𝓝 (StableNodalCurve.Moduli.mk (F.curveFamily hN 0)) := by
  intro V hV
  obtain ⟨φ, hφ, -⟩ := F.exists_iso_curveFamily_zero hN
  rw [← mk_eq_mk_iff.2 ⟨φ, hφ⟩]
  have hU : F.paramEquiv.symm ⁻¹' V ∈ 𝓝 (0 : Param F.crit C.nodes n) :=
    F.paramEquiv.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  refine mem_of_superset (hnhds _ hU) ?_
  rintro x ⟨w, hwV, hw, rfl⟩
  refine ⟨F.paramEquiv.symm w, hwV, ?_⟩
  have h : F.familyParam (F.paramEquiv.symm w) = w := by
    rw [F.familyParam_eq (by simpa using hw), ContinuousLinearEquiv.apply_symm_apply]
  simp only [curveFamily]
  congr 2

variable {H : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), C.carrier → F.Carrier w hw}
  (hH : ∀ r, 0 < r → r ≤ 1 / 2 → ∀ ε > (0 : ℝ), ∀ᶠ w in 𝓝 0, ∀ (hw : ‖w‖ < 1 / 8)
    (D : StableNodalCurve g n) (e : F.Carrier w hw ≃ₜ D.carrier)
    (ι : Fin D.nodes ≃ F.keptNode w), F.IsModelCurve w hw D e ι →
      IsNearlyWithinBy F.isModelCurve_base.modelCoord r ε D fun x => e (H w hw x))
  (heq : ∀ w hw, ∀ x ∈ F.testSet (3 / 2), H w hw x = F.corePoint w hw x)
  (hrec : ∀ O : Set (C.carrier × C.carrier), IsOpen O → (∀ x, (x, x) ∈ O) →
    ∀ U ∈ 𝓝 (0 : Param F.crit C.nodes n), ∀ η > (0 : ℝ), ∃ ρ ∈ Ioo (0 : ℝ) 1, ∃ ε > (0 : ℝ),
      ∀ (D : StableNodalCurve g n) (h : C.carrier → D.carrier),
        IsNearlyWithinBy F.siteCoord ρ ε D h →
        ∃ w ∈ U, ∃ (hw : ‖w‖ < 1 / 8)
          (e : RiemannSurface.Biholomorph (F.curve w hN hw).carrier D.carrier),
          IsNodalIso (F.curve w hN hw) D e ∧
          ∀ x : F.core, (∀ i, (x : C.carrier) ∉ F.openDisc (.inr i) η) →
            ∃ y, ((x : C.carrier), y) ∈ O ∧ h y = e.toEquiv (F.ofCore w hw x))

include hH heq hrec in
/-- For every automorphism `γ`, small parameters have small parameters with an isomorphism that
moves a point near `γ⁻¹ z` to `z`, for all test points `z`. -/
theorem eventually_exists_iso_near {γ : Equiv.Perm C.carrier} (hγ : γ ∈ automorphisms C)
    {O : Set (C.carrier × C.carrier)} (hO : IsOpen O) (hdiag : ∀ x, (x, x) ∈ O)
    {V : Set (Fin F.paramDim → ℂ)} (hV : V ∈ 𝓝 0) :
    ∀ᶠ a in 𝓝 (0 : Fin F.paramDim → ℂ), ∃ a' ∈ V, ∃ e,
      IsNodalIso (F.curveFamily hN a) (F.curveFamily hN a') e ∧
      ∀ z ∈ F.testSet (3 / 2), ∃ y, (z, y) ∈ O ∧
        e.toEquiv (H (F.familyParam a) (F.norm_familyParam_lt a) (γ.symm y)) =
          H (F.familyParam a') (F.norm_familyParam_lt a') z := by
  have hU : F.paramEquiv.symm ⁻¹' V ∈ 𝓝 (0 : Param F.crit C.nodes n) :=
    F.paramEquiv.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨ρ, hρ, ε, hε, hρε⟩ := hrec O hO hdiag _ hU 1 one_pos
  obtain ⟨c, hc, rfl⟩ := mem_automorphisms.1 hγ
  obtain ⟨r, hr, hr0, hr1⟩ := ((eventually_isNearlyWithinBy_comp_iso hc.symm
    F.isModelCurve_base.isCoordinateSystem_modelCoord F.isCoordinateSystem_specialPoint hρ.1
    hρ.2.le).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  filter_upwards [F.eventually_isNearlyWithinBy_curveFamily hN hH ⟨hr0, hr1⟩ hε] with a ha
  obtain ⟨w, hwV, hw, e, he, hy⟩ := hρε _ _ (hr ε _ _ ha)
  have h : F.familyParam (F.paramEquiv.symm w) = w := by
    rw [F.familyParam_eq (by simpa using hw), ContinuousLinearEquiv.apply_symm_apply]
  have key : ∀ (w' : Param F.crit C.nodes n) (hw' : ‖w'‖ < 1 / 8), w' = w →
      ∃ e', IsNodalIso (F.curveFamily hN a) (F.curve w' hN hw') e' ∧
        ∀ z ∈ F.testSet (3 / 2), ∃ y, (z, y) ∈ O ∧
          e'.toEquiv (H (F.familyParam a) (F.norm_familyParam_lt a) (c.toEquiv.symm y)) =
            H w' hw' z := by
    rintro w' hw' rfl
    refine ⟨biholSymm e, he.symm, fun z hz => ?_⟩
    have hzc := F.testSet_subset_core (by norm_num) hz
    obtain ⟨y, hyO, hye⟩ := hy ⟨z, hzc⟩ fun i hi =>
      hz (.inr i) (image_mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num))) hi)
    refine ⟨y, hyO, ?_⟩
    rw [heq w' hw' z hz, F.corePoint_eq hw' hzc]
    exact (Equiv.symm_apply_eq e.toEquiv).2 hye
  exact ⟨_, hwV, key _ (F.norm_familyParam_lt _) h⟩

include hH heq hrec in
/-- **Nearby isomorphisms.**  When finitely many automorphisms are separated by test points,
every automorphism is near isomorphisms between nearby curves of the model family. -/
theorem exists_iso_curveFamily [Finite (automorphisms C)]
    (hsep : ∀ γ ∈ automorphisms C, ∀ δ ∈ automorphisms C, γ ≠ δ →
      ∃ x ∈ F.testSet (3 / 2), γ x ∈ F.testSet (3 / 2) ∧ γ x ≠ δ x) :
    ∀ γ ∈ automorphisms C, ∀ T : Finset (C.carrier × Set C.carrier),
      (∀ t ∈ T, t.1 ∈ F.testSet (3 / 2) ∧ t.2 ∈ 𝓝 (γ t.1)) →
      ∀ V ∈ 𝓝 (0 : Fin F.paramDim → ℂ), ∀ᶠ a in 𝓝 0, ∃ a' ∈ V, ∃ e,
        IsNodalIso (F.curveFamily hN a) (F.curveFamily hN a') e ∧
        ∀ t ∈ T, Carries (D := F.curveFamily hN)
          (fun a => H (F.familyParam a) (F.norm_familyParam_lt a)) e t.1 t.2 := by
  intro γ hγ T hT V hV
  have := C.compactSpace
  have hspec : ∀ x ∈ F.testSet (3 / 2), x ∉ C.branchSet ∪ range C.mark := fun x hx h => by
    rw [← range_specialPoint, ← F.siteCentre_eq_specialPoint] at h
    obtain ⟨s, rfl⟩ := h
    exact hx _ ⟨0, mem_closedBall_self (by norm_num), rfl⟩
  -- the other automorphisms move a test point away from where `γ` moves it
  have hex : ∀ δ : {δ : automorphisms C // (δ : Equiv.Perm C.carrier) ≠ γ},
      ∃ (z : C.carrier) (A B : Set C.carrier), z ∈ F.testSet (3 / 2) ∧ A ∈ 𝓝 z ∧ IsCompact A ∧
        (∀ y ∈ A, γ.symm y ∉ C.branchSet ∪ range C.mark ∧
          B ∈ 𝓝 ((δ.1 : Equiv.Perm C.carrier) (γ.symm y))) ∧
        z ∉ B ∧ IsCompact (insert z B) ∧ Disjoint (insert z B) (C.branchSet ∪ range C.mark) := by
    rintro ⟨⟨δ, hδ⟩, hne⟩
    obtain ⟨x, hx, hγx, hxd⟩ := hsep γ hγ δ hδ (Ne.symm hne)
    obtain ⟨A, B, hA, hB, hAB, hc, hs⟩ := exists_disjoint_compact_nhds (hspec _ hγx)
      (notMem_special_of_mem_automorphisms hδ (hspec _ hx)) hxd
    obtain ⟨B', hB', hB's, hB'c⟩ := local_compact_nhds hB
    obtain ⟨cγ, -, rfl⟩ := mem_automorphisms.1 hγ
    obtain ⟨cδ, -, rfl⟩ := mem_automorphisms.1 hδ
    have hpre : (fun y => cδ.toEquiv (cγ.toEquiv.symm y)) ⁻¹' interior B' ∈ 𝓝 (cγ.toEquiv x) :=
      (cδ.mdifferentiable_toFun.continuous.comp
        cγ.mdifferentiable_invFun.continuous).continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds (by
            simpa using mem_interior_iff_mem_nhds.2 hB'))
    obtain ⟨A', hA', hA's, hA'c⟩ := local_compact_nhds (inter_mem hA hpre)
    have hzA : cγ.toEquiv x ∈ A := mem_of_mem_nhds hA
    refine ⟨_, A', B', hγx, hA', hA'c, fun y hy => ⟨notMem_special_of_mem_automorphisms
      ((automorphisms C).inv_mem hγ) (disjoint_left.1 hs (Or.inl (hA's hy).1)),
      mem_interior_iff_mem_nhds.1 (hA's hy).2⟩,
      fun h => disjoint_left.1 hAB hzA (hB's h), hB'c.insert _, ?_⟩
    exact hs.mono_left (insert_subset (Or.inl hzA) fun y hy => Or.inr (hB's hy))
  choose z A B hz hA hAc hδA hzB hKc hKs using hex
  set O : Set (C.carrier × C.carrier) := (⋃ δ, {z δ} ×ˢ (interior (A δ))ᶜ)ᶜ with hOdef
  have hO : IsOpen O := (isClosed_iUnion_of_finite fun δ =>
    isClosed_singleton.prod isOpen_interior.isClosed_compl).isOpen_compl
  have hdiag : ∀ x, (x, x) ∈ O := fun x h => by
    obtain ⟨δ, hxz, hxA⟩ := mem_iUnion.1 h
    have he : x = z δ := hxz
    exact hxA (mem_interior_iff_mem_nhds.2 (he ▸ hA δ))
  by_contra hbad
  rw [not_eventually] at hbad
  have hstep : ∀ j : ℕ, ∃ a a' e, ‖a‖ < 1 / ((j : ℝ) + 1) ∧ ‖a'‖ < 1 / ((j : ℝ) + 1) ∧ a' ∈ V ∧
      (¬∃ a' ∈ V, ∃ e, IsNodalIso (F.curveFamily hN a) (F.curveFamily hN a') e ∧
        ∀ t ∈ T, Carries (D := F.curveFamily hN)
          (fun a => H (F.familyParam a) (F.norm_familyParam_lt a)) e t.1 t.2) ∧
      IsNodalIso (F.curveFamily hN a) (F.curveFamily hN a') e ∧
      ∀ x ∈ F.testSet (3 / 2), ∃ y, (x, y) ∈ O ∧
        e.toEquiv (H (F.familyParam a) (F.norm_familyParam_lt a) (γ.symm y)) =
          H (F.familyParam a') (F.norm_familyParam_lt a') x := fun j => by
    have hsmall : {a : Fin F.paramDim → ℂ | ‖a‖ < 1 / ((j : ℝ) + 1)} ∈ 𝓝 0 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp; positivity)
    obtain ⟨a, hfail, ⟨a', ⟨ha'V, ha'⟩, e, he⟩, ha⟩ := (hbad.and_eventually
      ((F.eventually_exists_iso_near hN hH heq hrec hγ hO hdiag (inter_mem hV hsmall)).and
        hsmall)).exists
    exact ⟨a, a', e, ha, ha', ha'V, hfail, he⟩
  choose a a' e hna hna' ha'V hfail he hey using hstep
  have hto : ∀ {b : ℕ → Fin F.paramDim → ℂ}, (∀ j, ‖b j‖ < 1 / ((j : ℝ) + 1)) →
      Tendsto b atTop (𝓝 0) := fun hb =>
    squeeze_zero_norm (fun j => (hb j).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, hφ, δ, hδ, hl⟩ := F.exists_tendsToIso_curveFamily hN hH a a' e (hto hna) (hto hna') he
  -- the limit is `γ`
  have hδγ : δ = γ := by
    by_contra hne
    set d : {δ : automorphisms C // (δ : Equiv.Perm C.carrier) ≠ γ} := ⟨⟨δ, hδ⟩, hne⟩
    have hN' : ∀ y ∈ A d, ∃ N ∈ 𝓝 (γ.symm y), ∀ᶠ k in atTop,
        MapsTo (fun q => (e (φ k)).toEquiv
          (H (F.familyParam (a (φ k))) (F.norm_familyParam_lt _) q)) N
          (H (F.familyParam (a' (φ k))) (F.norm_familyParam_lt _) '' B d) := fun y hy =>
      hl _ (hδA d y hy).1 _ (hδA d y hy).2
    choose! N hNn hNe using hN'
    have hγc : Continuous γ.symm := by
      obtain ⟨c, -, rfl⟩ := mem_automorphisms.1 hγ
      exact c.mdifferentiable_invFun.continuous
    obtain ⟨s, hs, hcover⟩ := (hAc d).elim_nhds_subcover (fun y => γ.symm ⁻¹' N y) fun y hy =>
      hγc.continuousAt.preimage_mem_nhds (hNn y hy)
    obtain ⟨k, hk, hinj⟩ := (((Filter.eventually_all_finset s).2 fun y hy => hNe y (hs y hy)).and
      (((hto hna').comp hφ.tendsto_atTop).eventually
        (F.eventually_injOn_curveFamily hN hH (hKc d) (hKs d)))).exists
    obtain ⟨y, hyO, hye⟩ := hey (φ k) _ (hz d)
    have hyA : y ∈ A d := by
      by_contra hy
      exact hyO (mem_iUnion.2 ⟨d, rfl, fun hy' => hy (interior_subset hy')⟩)
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (hcover hyA)
    obtain ⟨b, hb, hbe⟩ := hk i hi hyi
    exact hzB d (hinj (mem_insert_of_mem _ hb) (mem_insert _ _) (hbe.trans hye) ▸ hb)
  subst hδγ
  have hall : ∀ᶠ k in atTop, ∀ t ∈ T, Carries (D := F.curveFamily hN)
      (fun a => H (F.familyParam a) (F.norm_familyParam_lt a)) (e (φ k)) t.1 t.2 := by
    refine (Filter.eventually_all_finset T).2 fun t ht => ?_
    obtain ⟨N, hN, hev⟩ := hl t.1 (hspec _ (hT t ht).1) t.2 (hT t ht).2
    exact hev.mono fun k hk => hk (mem_of_mem_nhds hN)
  obtain ⟨k, hk⟩ := hall.exists
  exact hfail (φ k) ⟨_, ha'V _, e (φ k), he _, hk⟩

end StableMappingClass.Moduli.CoverDiscs
