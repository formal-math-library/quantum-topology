/-
Every stable curve is the centre of a chart of the moduli space.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.ContourMap.Injective
import Canon.Lemmas.StableMappingClass.Moduli.Charts.FiniteAutomorphisms
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Main
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.BallFamily
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Closed
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Count
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Limit
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.LimitMap
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Extend
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Recognise
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Retract
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Retraction.Recognised
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.ParameterMap
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Separate
import Canon.Lemmas.StableMappingClass.Moduli.Charts.IsoLimit
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.Main
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Recognition
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Normalisation
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Hausdorff

/-!
# Charts of the moduli space

A stable curve with a normalised cover which has many poles on every component and separates its
automorphisms by test points has a chart; such a cover exists because the automorphism group is
finite and the discs may be shrunk.

## Main results

* `CoverDiscs.Normalises.exists_isSliceData`.
* `exists_modelSliceData`, `exists_orbifoldChart`.
-/

open Set Metric Filter Topology Function Module

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {C : StableNodalCurve g n}

namespace CoverDiscs

variable {F : CoverDiscs C} {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ}

/-- Where the normalised family is defined over unmoved poles, the model curves have the expected
number of functions with simple poles. -/
theorem Normalises.hasExpectedDimension_of_mem (hF : F.Normalises f P r)
    (hmany : ∀ x, 2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 +
      2 * C.nodes ≤ ((P : Set C.carrier) ∩ connectedComponent x).ncard)
    {M : ℕ} {y : Fin M → C.carrier} {O : Set (FamilyParam F P M)}
    (hdom : IsFamilyDomain F f P r y O)
    (hM : M = finrank ℂ (polarFunctions C.node fun p : P => (p : C.carrier)))
    {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8) (hO : ((w, 0) : FamilyParam F P M) ∈ O) :
    hF.HasExpectedDimension w hw := by
  have hdim := hdom.isNormalisedFamily.finrank_polarFunctions hO hw
  rw [Fintype.card_fin, show (fun p : P => F.ofCore w hw ⟨movedPole P p (0 : (P → ℂ) × (Fin M → ℂ)),
      hdom.isNormalisedFamily.pole_mem_core hO p⟩) = fun p : P =>
        F.ofCore w hw ⟨p, hF.mem_core p.2⟩ from
    funext fun p => congrArg (F.ofCore w hw) (Subtype.ext (movedPole_zero P p))] at hdim
  have h2 := hF.finrank_polarFunctions_add_genus hmany
  simp only [HasExpectedDimension]
  rw [hdim, hM]
  omega

/-- A cover with many poles has on `C` itself the expected number of functions with simple poles. -/
theorem Normalises.hasExpectedDimension_zero (hF : F.Normalises f P r) (hf0 : ∀ p ∈ P, f p = 0)
    (hmany : ∀ x, 2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 +
      2 * C.nodes ≤ ((P : Set C.carrier) ∩ connectedComponent x).ncard) :
    hF.HasExpectedDimension (F.familyParam 0) (F.norm_familyParam_lt 0) := by
  obtain ⟨M, y, O, hM, hdom, -⟩ := hF.exists_isCoverFamily hf0 hmany
  refine hF.hasExpectedDimension_of_mem hmany hdom hM _ ?_
  rw [F.familyParam_eq (by simp), map_zero]
  exact hdom.zero_mem

/-- **The data of a chart.**  A normalised cover with many poles gives the data of a chart at `C`
but for the separation of automorphisms, which then completes them; without it they show that
there are finitely many automorphisms.  The maps into the curves are the inclusion of the core at
the test points. -/
theorem Normalises.exists_isSliceData (hF : F.Normalises f P r) (hf0 : ∀ p ∈ P, f p = 0)
    (hg : 2 < 2 * g + n)
    (hmany : ∀ x, 2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 +
      2 * C.nodes ≤ ((P : Set C.carrier) ∩ connectedComponent x).ncard) :
    Finite (automorphisms C) ∧
      ((∀ γ ∈ automorphisms C, ∀ δ ∈ automorphisms C, γ ≠ δ →
          ∃ x ∈ F.testSet (3 / 2), γ x ∈ F.testSet (3 / 2) ∧ γ x ≠ δ x) →
        ∃ (k : ℕ) (h : ∀ a, C.carrier → (F.curveFamily ⟨f, P, r, hF⟩ a).carrier)
          (Λ : (Fin F.paramDim → ℂ) × (Fin k → ℂ) → Fin F.paramDim → ℂ)
          (U : Set (Fin F.paramDim → ℂ)),
          IsSliceData (3 * g + n - 3) C (F.curveFamily ⟨f, P, r, hF⟩) h (F.testSet (3 / 2)) Λ
              F.smoothing U ∧
            (∀ a, ∀ x ∈ F.testSet (3 / 2),
              h a x = F.corePoint (F.familyParam a) (F.norm_familyParam_lt a) x) ∧
            ∀ a ∈ U, ‖F.paramEquiv a‖ < 1 / 8) := by
  classical
  have := C.compactSpace
  have hN : ∃ f P r, F.Normalises f P r := ⟨f, P, r, hF⟩
  obtain ⟨H, hnear, hHeq, hcore, hzero⟩ := F.exists_limitMap_testSet
  let h : ∀ a, C.carrier → (F.curveFamily hN a).carrier :=
    fun a => H (F.familyParam a) (F.norm_familyParam_lt a)
  obtain ⟨M, y, O, hM, hdom, hG⟩ := hF.exists_isCoverFamily hf0 hmany
  -- coordinates on the directions of the poles and values
  obtain ⟨k, hk, eV, -⟩ : ∃ k, k = finrank ℂ ((P → ℂ) × (Fin M → ℂ)) ∧
      ∃ _ : (Fin k → ℂ) ≃L[ℂ] (P → ℂ) × (Fin M → ℂ), True :=
    ⟨_, rfl, (Module.finBasis ℂ ((P → ℂ) × (Fin M → ℂ))).equivFunL.symm, trivial⟩
  let Λ := F.coordinateMap eV (F.contourParam f r (F.coreValue (F.normalisedFamily f P y)))
  obtain ⟨N, hNo, h0N, -, hd, hfix, hnode⟩ := hG.exists_contourMap hF
  obtain ⟨hdiff, happly, hinj, hderiv⟩ := F.coordinateMap_spec eV hNo h0N hd hfix hnode
    fun v hv => hG.injective_fderiv_contourParam hF hf0
      (hF.isGenericCover hf0).ncard_critical hv
  have hdim : 3 * g + n - 3 + k = F.paramDim := by
    have hk' : k = P.card + M := by
      simp [hk, Module.finrank_prod]
    have h' : 3 * g + n - 3 + (P.card + M) = F.paramDim := by
      rw [hM]
      exact hF.add_finrank_eq_paramDim hg hmany
    omega
  have hbase : ∃ e : RiemannSurface.Biholomorph C.carrier (F.curveFamily hN 0).carrier,
      IsNodalIso C (F.curveFamily hN 0) e ∧ ∀ x, h 0 x = e.toEquiv x := by
    obtain ⟨e, he, hx⟩ := F.exists_iso_curveFamily_zero hN
    exact ⟨e, he, fun x => hx H (fun x => congrFun hzero x) x⟩
  have hlim := F.exists_tendsToIso_curveFamily hN hnear
  have hrigid := hG.exists_rigid hdom hF hf0 eV hnear hHeq
  have hrecB : ∀ O : Set (C.carrier × C.carrier), IsOpen O → (∀ x, (x, x) ∈ O) →
      ∀ U ∈ 𝓝 (0 : Param F.crit C.nodes n), ∀ η > (0 : ℝ), ∃ ρ ∈ Ioo (0 : ℝ) 1, ∃ ε > (0 : ℝ),
        ∀ (D : StableNodalCurve g n) (h : C.carrier → D.carrier),
          IsNearlyWithinBy F.siteCoord ρ ε D h → ∃ w ∈ U, ∃ (hw : ‖w‖ < 1 / 8)
            (e : RiemannSurface.Biholomorph (F.curve w hN hw).carrier D.carrier),
            IsNodalIso (F.curve w hN hw) D e ∧
            ∀ x : F.core, (∀ i, (x : C.carrier) ∉ F.openDisc (.inr i) η) →
              ∃ y, ((x : C.carrier), y) ∈ O ∧ h y = e.toEquiv (F.ofCore w hw x) :=
    fun O hO hd U hU η hη =>
      (hF.exists_recognition hf0 hmany hO hd hU hη).imp fun ρ hρ => hρ.imp_right fun hρ' =>
        hρ'.imp fun ε hε => hε.imp_right fun h D h' hh =>
          let ⟨w, hwU, hw, e, he, _, hy⟩ := h D h' hh
          ⟨w, hwU, hw, e, he, hy⟩
  have hnhds : ∀ U ∈ 𝓝 (0 : Param F.crit C.nodes n),
      {x | ∃ w ∈ U, ∃ hw : ‖w‖ < 1 / 8, StableNodalCurve.Moduli.mk (F.curve w hN hw) = x} ∈
        𝓝 (StableNodalCurve.Moduli.mk C) := fun U hU => hF.mk_curve_mem_nhds hf0 hmany hU
  have hfin := finite_automorphisms_of_family hbase hlim hdiff happly hinj hdim hrigid
  refine ⟨hfin, fun hsep => ?_⟩
  let U : Set (Fin F.paramDim → ℂ) :=
    (fun a => ((F.paramEquiv a, 0) : FamilyParam F P M)) ⁻¹' O
  have hUo : IsOpen U := hdom.isOpen.preimage (F.paramEquiv.continuous.prodMk continuous_const)
  have hU0 : (0 : Fin F.paramDim → ℂ) ∈ U := by
    show (F.paramEquiv 0, (0 : (P → ℂ) × (Fin M → ℂ))) ∈ O
    rw [map_zero]
    exact hdom.zero_mem
  have hUs : ∀ a ∈ U, ‖F.paramEquiv a‖ < 1 / 8 := fun a ha =>
    hdom.norm_lt ((F.paramEquiv a, 0) : FamilyParam F P M) ha
  have hdimU : ∀ a ∈ U, hF.HasExpectedDimension (F.familyParam a) (F.norm_familyParam_lt a) :=
    fun a ha => hF.hasExpectedDimension_of_mem hmany hdom hM _ (by
      rw [F.familyParam_eq (hUs a ha)]
      exact ha)
  have hcore' : ∀ a ∈ U, ∀ x (hx : x ∈ F.testSet (3 / 2)),
      H (F.familyParam a) (F.norm_familyParam_lt a) x = F.ofCore (F.familyParam a)
        (F.norm_familyParam_lt a) ⟨x, F.testSet_subset_core (by norm_num) hx⟩ :=
    fun a _ x hx => by rw [hHeq _ _ x hx, F.corePoint_eq]
  refine ⟨k, h, Λ, U,
    { isOpen := hUo
      zero_mem := hU0
      base := hbase
      continuousOn := (F.continuousOn_mk_curveFamily hN).mono hUs
      nhds := F.nhds_curveFamily hN hnhds
      injOn := fun K hK hKs => F.eventually_injOn_curveFamily hN hnear hK hKs
      limit := hlim
      isOpen_test := F.isOpen_testSet (by norm_num)
      test_subset := disjoint_left.2 fun x hx => notMem_special_of_mem_testSet
        (fun b hb => ?_) (by norm_num : (0 : ℝ) ≤ 3 / 2) hx
      separate := hsep
      differentiable := hdiff
      apply_zero := happly
      injective_deriv := hinj
      finrank := hdim
      retract := hG.exists_retract hF eV hnear hHeq fun W hW hd U hU η hη =>
        (hG.eventually_exists_recognised hF hf0 hmany hnear hcore hzero hW hd hU
          hη).filter_mono nhdsWithin_le_nhds
      rigid := hrigid
      exists_iso := F.exists_iso_curveFamily hN hnear hHeq hrecB hsep
      closed := F.exists_nodalIso_carries hN
        hUo hUs H hcore'
      nonzero := F.smoothing_ne_zero
      deriv_eq_zero := hderiv
      extend := fun a ha hl b hb e he =>
        hF.exists_extend_curveFamily hf0 hUo hUs hcore' hdimU ha hl hb he
      ballFamily := fun φ hφ hmem => F.isBallFamily_curveFamily hN hφ
        (fun b hb => hUs _ (hmem b hb).1)
        fun b hb => (hmem b hb).2
      lift := fun B hB a ha hiso =>
        hF.exists_lift_curveFamily hf0 hB (hUs a ha) (hdimU a ha) hiso },
      fun a x hx => hHeq _ _ x hx, hUs⟩
  rcases hb with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩
  · exact ⟨.inl (.inr (j, false)), (F.coord_branch j false).symm⟩
  · exact ⟨.inl (.inr (j, true)), (F.coord_branch j true).symm⟩
  · exact ⟨.inr i, (F.coord_mark i).symm⟩

end CoverDiscs

/-- Through every stable curve passes a model family with the data of a chart, its maps the
inclusion of the test points and its parameters small, of a cover with enough functions. -/
theorem exists_modelSliceData (hg : 2 < 2 * g + n) (C : StableNodalCurve g n) :
    ∃ (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r) (k : ℕ)
      (h : ∀ a, C.carrier → (F.curveFamily hN a).carrier)
      (Λ : (Fin F.paramDim → ℂ) × (Fin k → ℂ) → Fin F.paramDim → ℂ)
      (U : Set (Fin F.paramDim → ℂ)),
      IsSliceData (3 * g + n - 3) C (F.curveFamily hN) h (F.testSet (3 / 2)) Λ F.smoothing U ∧
        (∀ a, ∀ x ∈ F.testSet (3 / 2),
          h a x = F.corePoint (F.familyParam a) (F.norm_familyParam_lt a) x) ∧
        (∀ a ∈ U, ‖F.paramEquiv a‖ < 1 / 8) ∧
        ∃ f P r, ∃ hF : F.Normalises f P r, (∀ p ∈ P, f p = 0) ∧
          hF.HasExpectedDimension (F.familyParam 0) (F.norm_familyParam_lt 0) := by
  classical
  obtain ⟨F, f, P, r, hF, hf0, hmany⟩ := exists_coverDiscs C
    (2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 + 2 * C.nodes)
  have := (hF.exists_isSliceData hf0 hg hmany).1
  obtain ⟨F', r', hF', hsep⟩ := hF.exists_separate
  obtain ⟨-, hdata⟩ := hF'.exists_isSliceData hf0 hg hmany
  obtain ⟨k, h, Λ, U, H, hh, hU⟩ := hdata hsep
  exact ⟨F', ⟨f, P, r', hF'⟩, k, h, Λ, U, H, hh, hU, f, P, r', hF', hf0,
    hF'.hasExpectedDimension_zero hf0 hmany⟩

/-- **Charts.**  Every stable curve is the centre of an orbifold chart of its moduli space which
carries ball families, lifts them and knows the automorphism groups. -/
theorem exists_orbifoldChart (hg : 2 < 2 * g + n) (C : StableNodalCurve g n) :
    ∃ c : OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n),
      c.toFun 0 = StableNodalCurve.Moduli.mk C ∧
      (∀ v ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun v →
        Nat.card (automorphisms C') = c.stabilizerCard v) ∧
      HasFamilies c ∧ LiftsFamilies c ∧ HasNodalHyperplanes c := by
  have := t2Space g n
  obtain ⟨F, hN, k, h, Λ, U, H, -⟩ := exists_modelSliceData hg C
  exact H.exists_orbifoldChart

end StableMappingClass.Moduli
