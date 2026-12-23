/-
Model: the hat group over the integers of the diagram of the trefoil.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Lemmas.FurtherNotions.KnotFloer.HatGroup
import Canon.Lemmas.FurtherNotions.SuturedPaths.SignedDiscs
import Canon.Models.FurtherNotions.KnotFloer.TrefoilPaths
import Canon.Models.FurtherNotions.KnotFloer.WaveCounts

/-!
# The hat group of the diagram of the trefoil

The diagram of genus one of the right-handed trefoil is admissible, and the complex structure is
regular for the disks that avoid the first basepoint.  The one such disk joins the second crossing
to the third.  So the hat group over the integers is free for the complex structure and, since it
does not depend on the path, for a generic path.

## Main results

* `FurtherNotions.KnotFloer.Trefoil.isAdmissible`: the diagram is admissible.
* `FurtherNotions.KnotFloer.Trefoil.holdsForGenericPath`: generic paths have a free hat group.
* `FurtherNotions.KnotFloer.Trefoil.hatDifferential_zPoint`: the disks that avoid the second basepoint.
* `FurtherNotions.KnotFloer.Trefoil.isKnotDiagram_analyticDiagram`: the diagram with its basepoints.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis FarFloer FarFloer.Based FurtherTheory
open FurtherTheory.TrefoilDiagram

noncomputable section

namespace FurtherNotions.KnotFloer.Trefoil

/-- The data of the diagram. -/
abbrev data : Based.AnalyticData (hatDiagram analyticDiagram Nat.one_pos) :=
  hatData analyticDiagram Nat.one_pos

/-- **The diagram of the trefoil is admissible**: it has no periodic domains. -/
theorem isAdmissible : analyticDiagram.IsAdmissible := by
  have h : (AnalyticBridge.pointed analyticDiagram Nat.one_pos).IsAdmissible := isAdmissible_diagram
  have := (PointedDiagram.isAdmissible_ofComplex_iff (a := analyticDiagram.lower)
    (b := analyticDiagram.upper) (w' := fun _ : Fin 1 => analyticDiagram.basepoint)
    analyticDiagram.isDiagram Nat.one_pos (fun _ _ => ⟨rfl, rfl⟩) fun _ => rfl).1 h
  rwa [range_const] at this

/-- **The complex structure is regular** for the hat complex: its one disk that avoids the basepoint
fills the other lens. -/
theorem isHatRegular_wavePath {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :
    (hatDiagram analyticDiagram Nat.one_pos).IsHatRegular p wavePath := by
  intro x y φ hfree u hu hne
  obtain ⟨i, rfl⟩ := gen_bijective.2 x
  obtain ⟨j, rfl⟩ := gen_bijective.2 y
  have hpath := (AnalyticBridge.data analyticDiagram Nat.one_pos).isPath_complexStructurePath
  obtain ⟨wt, hwt⟩ := SuturedPaths.exists_weight_lt_of_disc data hpath
    (isAdmissible_hatDiagram _ _ isAdmissible)
  have hij : i ≠ j := fun h => by
    subst h
    exact lt_irrefl _ (hwt _ _ φ hfree u hu hne)
  obtain ⟨G, hG⟩ := FloerCount.exists_metric_forall_domain_nonneg_and_energy_le
    (AnalyticBridge.pointed analyticDiagram Nat.one_pos)
  obtain ⟨g, hg, hg0, -⟩ := (hG (AnalyticBridge.data analyticDiagram Nat.one_pos) _ hpath (gen i)
    (gen j) φ).1 u hu
  obtain ⟨h1, h2, -⟩ := domain_markedPoints hg
  have hw : g wPoint = 0 :=
    ((hg _ (mem_offCurves_of_mem_markedPoints (Or.inl rfl)) 0).1 ((hfree 0 0).2 rfl)).symm
  have hz : 0 ≤ g zPoint := hg0 _ (mem_offCurves_of_mem_markedPoints (Or.inr (Or.inl rfl)))
  obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 2 := by
    rw [hw] at h1
    rw [h2] at hz
    revert hij h1 hz
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨f, hf, hf₁, hf₀⟩ := exists_domain_lens (s := -1) (by norm_num) lens_neg_one_I
  obtain ⟨M, hball, hclosed⟩ := exists_lensModel (by norm_num) lens_neg_one_I hf hf₁ hf₀
  have huniq := (subsingleton_whitneyClass 1 2).allEq
  obtain ⟨O, hO, hreg⟩ := FloerCount.exists_unparametrizedModuli_eq_singleton
    (AnalyticBridge.data analyticDiagram Nat.one_pos) hp hp' (x := gen 1) (y := gen 2) hf
    (fun ψ _ => huniq ψ _) M (fun q hq h => hf₁ q hq (hball ▸ h))
    fun q hq h => hf₀ q hq (hclosed ▸ h)
  obtain rfl := huniq φ (lensClass (by norm_num) lens_neg_one_I)
  exact hreg u hu

/-- **Two generators joined by a unit cancel**: the homology is free on the others. -/
theorem free_cyclesModBoundaries {G : Type*} {c : G → G → ℤ} {s t : G} {u : ℤˣ} (hu : c s t = u)
    (h0 : ∀ x y, c x y ≠ 0 → x = s ∧ y = t) : Module.Free ℤ (CyclesModBoundaries
      (Finsupp.linearCombination ℤ fun x => ∑ᶠ y, Finsupp.single y (c x y))) := by
  set δ := Finsupp.linearCombination ℤ fun x => ∑ᶠ y, Finsupp.single y (c x y)
  have hδ : ∀ v, δ v = Finsupp.single t (v s * u) := fun v => by
    refine LinearMap.congr_fun (g := Finsupp.lsingle t ∘ₗ ((u : ℤ) • Finsupp.lapply s))
      (Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_) v |>.trans ?_
    · refine (Finsupp.linearCombination_single ℤ 1 x).trans ((one_smul ℤ _).trans
        ((finsum_eq_single _ t fun y hy => ?_).trans (congrArg (Finsupp.single t) ?_)))
      · rw [Finsupp.single_eq_zero]
        by_contra h
        exact hy (h0 x y h).2
      · by_cases h : x = s
        · simp [h, hu]
        · have : c x t = 0 := by
            by_contra h'
            exact h (h0 x t h').1
          simp [this, Finsupp.single_eq_of_ne (Ne.symm h)]
    · simp [mul_comm]
  have hs : ∀ v, δ v = 0 ↔ v s = 0 := fun v => by
    rw [hδ, Finsupp.single_eq_zero, mul_eq_zero, or_iff_left u.ne_zero]
  let f : ↥(LinearMap.ker δ) →ₗ[ℤ] ({z | z ≠ s ∧ z ≠ t} →₀ ℤ) :=
    Finsupp.lsubtypeDomain {z | z ≠ s ∧ z ≠ t} ∘ₗ (LinearMap.ker δ).subtype
  have hf : Function.Surjective f := fun v => by
    refine ⟨⟨v.mapDomain Subtype.val, (hs _).2 ?_⟩, Finsupp.ext fun z => ?_⟩
    · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨z, hz⟩ => z.2.1 hz
    · exact Finsupp.mapDomain_apply Subtype.val_injective v z
  have hk : (LinearMap.range δ).submoduleOf (LinearMap.ker δ) = LinearMap.ker f := by
    ext ⟨v, hv⟩
    constructor
    · rintro ⟨w, hw⟩
      refine Finsupp.ext fun z => ?_
      exact (DFunLike.congr_fun (hw.symm.trans (hδ w)) z.1).trans (Finsupp.single_eq_of_ne z.2.2)
    · intro h
      refine ⟨Finsupp.single s (v t * u), (hδ _).trans (Finsupp.ext fun z => ?_)⟩
      rw [Finsupp.single_eq_same, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        mul_one]
      by_cases hz : z = t
      · rw [hz, Finsupp.single_eq_same]; rfl
      rw [Finsupp.single_eq_of_ne hz]
      by_cases hz' : z = s
      · rw [hz']; exact ((hs v).1 hv).symm
      · exact (DFunLike.congr_fun h ⟨z, hz', hz⟩).symm
  exact Module.Free.of_equiv
    ((Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hf)).symm

open Classical in
/-- For the complex structure and every coherent system of orientations the hat group over the
integers is free. -/
theorem free_wavePath (or : analyticDiagram.Orientations) :
    Module.Free ℤ (analyticDiagram.integralHomology or wavePath .hat univ) := by
  obtain ⟨ε, hε⟩ := exists_signedCount_waves (AnalyticBridge.data analyticDiagram Nat.one_pos)
    (fun _ h => h) or
  have : Finite ↥(univ : Set analyticDiagram.Generator) :=
    Finite.of_surjective (fun i => ⟨gen i, mem_univ _⟩) fun x =>
      (gen_bijective.2 x.1).imp fun i hi => Subtype.ext hi
  let c : ↥(univ : Set analyticDiagram.Generator) → ↥(univ : Set analyticDiagram.Generator) →
      ℤ → ℤ := fun x y => AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk
    (range ∘ lowerCurve) (range ∘ upperCurve) wPoint wavePath x.1.1 y.1.1
    fun φ O => CoherentOrientation.diskSign or (x := x.1) (y := y.1) wavePath φ O
  have hP := fun i j φ => isCounted_waves_iff (Or.inl rfl) (i := i) (j := j) φ
  have hc : ∀ i j, c ⟨gen i, mem_univ _⟩ ⟨gen j, mem_univ _⟩ 0 = if ∃ φ,
      AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk (range ∘ lowerCurve)
        (range ∘ upperCurve) wPoint (x := (gen i).1) (y := (gen j).1) φ 0 then (ε j : ℤ) else 0 :=
    fun i j => (if_neg (lt_irrefl 0)).trans (hε i j _ fun φ h => by
      obtain ⟨rfl, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := (hP i j φ).1 h <;> rfl)
  obtain ⟨e⟩ := nonempty_levelHomology_hat_equiv (c' := fun x y => c x y 0) (Equiv.refl _)
    fun _ _ => rfl
  have := free_cyclesModBoundaries (c := fun x y => c x y 0) (s := ⟨gen 1, mem_univ _⟩)
    (t := ⟨gen 2, mem_univ _⟩) (u := ε 2) ((hc 1 2).trans (if_pos ?_)) fun x y h => ?_
  · exact Module.Free.of_equiv e.symm.toIntLinearEquiv
  · exact (exists_class_from_middle 2).elim fun φ =>
      ⟨φ, (hP 1 2 φ).2 ⟨rfl, Or.inr ⟨rfl, markedPoints_ne.1⟩⟩⟩
  · obtain ⟨i, hi⟩ := gen_bijective.2 x.1
    obtain ⟨j, hj⟩ := gen_bijective.2 y.1
    obtain rfl : x = ⟨gen i, mem_univ _⟩ := Subtype.ext hi.symm
    obtain rfl : y = ⟨gen j, mem_univ _⟩ := Subtype.ext hj.symm
    by_contra hn
    refine h ((hc i j).trans (if_neg ?_))
    rintro ⟨φ, hφ⟩
    obtain ⟨rfl, ⟨-, hw⟩ | ⟨rfl, -⟩⟩ := (hP i j φ).1 hφ
    exacts [hw rfl, hn ⟨rfl, rfl⟩]

/-- **Generic paths** are regular and have a free hat group over the integers, for every coherent
system of orientations. -/
theorem holdsForGenericPath (or : analyticDiagram.Orientations) :
    analyticDiagram.HoldsForGenericPath fun J =>
      IsRegularPath J ∧ Module.Free ℤ (analyticDiagram.integralHomology or J .hat univ) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨U, hU, hU0, G, hG, hGd, h⟩ := AnalyticBridge.holdsForGenericPath_and_data
    (D := analyticDiagram) Nat.one_pos
      FurtherTheory.TrefoilDiagram.holdsForGenericPath_isRegularPath
    (holdsForGenericPath_hat_equiv (D := analyticDiagram) Nat.one_pos isAdmissible hp hp' or
      (AnalyticBridge.data analyticDiagram Nat.one_pos).isPath_complexStructurePath
      (isHatRegular_wavePath hp hp'))
  have := free_wavePath or
  exact ⟨U, hU, hU0, G, hG, hGd, fun J hJ => ⟨(h J hJ).1, (h J hJ).2.elim
    fun e : analyticDiagram.integralHomology or wavePath .hat univ ≃+ _ =>
      Module.Free.of_equiv e.toIntLinearEquiv⟩⟩

/-- The differential of the disks that avoid the second basepoint sends the middle crossing to the
first one. -/
theorem hatDifferential_zPoint
    {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)}
    (hJ : IsRegularPath J) :
    IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk (range ∘ lowerCurve)
      (range ∘ upperCurve) zPoint J = Finsupp.lsingle (gen 0) ∘ₗ Finsupp.lapply (gen 1) := by
  classical
  have hcount : ∀ i j, diskCount SymmetricProductSpace.mk (range ∘ lowerCurve)
      (range ∘ upperCurve) J (gen i).1 (gen j).1 (fun φ => HasClassMultiplicity
        SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve) zPoint φ 0) =
      if i = 1 ∧ j = 0 then 1 else 0 := fun i j => by
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact diskCount_eq_one hJ.odd_pointed (by simp [height])
        ((multiplicity_zPoint_iff _ 0).2 (by simp))
    · refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg ?_
      rintro ⟨hμ, hw⟩
      have h1 := (isMaslovIndex_iff φ 1).1 hμ
      have h2 := (multiplicity_zPoint_iff φ 0).1 hw
      revert h h1 h2
      fin_cases i <;> fin_cases j <;> simp [height]
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  obtain ⟨i, rfl⟩ := gen_bijective.2 x
  refine (Finsupp.linearCombination_single _ (1 : ZMod 2) (gen i)).trans ((one_smul _ _).trans ?_)
  refine (finsum_eq_single _ (gen 0) fun y hy => ?_).trans ?_
  · obtain ⟨j, rfl⟩ := gen_bijective.2 y
    exact Finsupp.single_eq_zero.2 ((hcount i j).trans (if_neg fun h => hy (by rw [h.2])))
  · refine (congrArg (Finsupp.single (gen 0)) (hcount i 0)).trans ?_
    show _ = Finsupp.single (gen 0) (Finsupp.single (gen i) (1 : ZMod 2) (gen 1))
    rw [Finsupp.single_apply]
    simp [gen_bijective.1.eq_iff]

/-- The trefoil on its diagram. -/
theorem isKnotDiagram_analyticDiagram : Manifold3.IsKnotDiagram analyticDiagram.genus 1
    analyticDiagram.lowerBody analyticDiagram.upperBody
    (fun i => analyticDiagram.inclusion ∘ analyticDiagram.lower i)
    (fun i => analyticDiagram.inclusion ∘ analyticDiagram.upper i)
    (fun _ => analyticDiagram.inclusion analyticDiagram.basepoint)
    (fun _ => analyticDiagram.inclusion zPoint) Manifold3.TrefoilDiagram.knot := by
  have hc : ∀ q, (fun _ : Fin 1 => embedding q) = ![embedding q] := fun q => funext fun i => by
    fin_cases i; rfl
  have h := isKnotDiagram
  rw [← hc, ← hc] at h
  exact h

end FurtherNotions.KnotFloer.Trefoil
