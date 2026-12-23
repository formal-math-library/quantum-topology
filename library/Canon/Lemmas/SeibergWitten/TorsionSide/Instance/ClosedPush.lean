/-
The series of a closed piece depends only on the class of the datum.
-/
import Canon.Lemmas.GroupRing.ConeSeries.Basic
import Canon.Lemmas.Manifold.PeriodLift
import Canon.Lemmas.SeibergWitten.Chambers.HarmonicLine
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Degree
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Closed

/-!
# The series of a closed piece

The degree of a field depends only on its structure and on the classes of the maps to the circle.
The form of every field is suitable, so two data, for first Betti number one with periods of one
sign, have for each structure one count, and the signed numbers of their monopoles of a class are
one number, a fixed sign times the sum of these counts.

## Main results

* `SeibergWitten.degree_eq_of_isWindingHom`: the degree and the class of the map.
* `SeibergWitten.TorsionSide.TorusManifold.Data.mapSeries_relClass_eq`
-/

open scoped Manifold ContDiff Quaternion
open Set Filter MeasureTheory Module Manifold AlgebraicTopology CategoryTheory GroupRing

noncomputable section

namespace SeibergWitten

section Degree

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

/-- **The degree depends only on the class of the map to the circle.** -/
theorem degree_eq_of_isWindingHom (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {F F' : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) (hF' : ContMDiff I 𝓘(ℝ, ℂ) ∞ F')
    {α : (((singularHomologyFunctor (ModuleCat ℤ) 1).obj
      (ModuleCat.of ℤ (ULift ℤ))).obj (TopCat.of M)) →+ ℤ}
    (h : IsWindingHom F α) (h' : IsWindingHom F' α) :
    IsTuraevClass.degree o he F u = IsTuraevClass.degree o he F' u := by
  have hdiv : (fun x => F x / F' x) = fun x => F x * starRingEnd ℂ (F' x) := funext fun x => by
    rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, h'.2.1]
    simp
  have hc : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => starRingEnd ℂ (F' x) :=
    Complex.conjCLE.contDiff.comp_contMDiff hF'
  have hG : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => F x * starRingEnd ℂ (F' x) :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hF.prodMk_space hc)
  have hw := isWindingHom_div h h'
  rw [sub_self, hdiv] at hw
  obtain ⟨g, hg, hge⟩ := FrameHodge.exists_eq_frameDeriv_of_isWindingHom_zero (e := e) hG hw
  have hang : ∀ x i, angularForm I F x (fun _ => e i x) =
      angularForm I F' x (fun _ => e i x) + frameDeriv e i g x := fun x i => by
    rw [← hge x i, angularForm_mul I (hF.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp)) (h.2.1 x) (by simp [h'.2.1]),
      ContinuousAlternatingMap.add_apply,
      CircleLattice.angularForm_conj hF' h'.2.1]
    simp
  obtain ⟨iA, hA⟩ := (frameTwoForm_areaComponent_mem_closedTwoForms he hu hu0 0).2 g hg
    (HasCompactSupport.of_compactSpace _)
  simp only [frameTwoForm_apply_succ] at iA hA
  have hn := contMDiff_direction he u hu hu0
  have := isLocallyFiniteMeasure_frameVolume he
  have i1 : Integrable (fun x => ∑ k : Fin 3, angularForm I F' x (fun _ => e k x) *
      areaComponent e (direction he u) (k + 1) (k + 2) x) (frameVolume e) :=
    (continuous_finsetSum _ fun k _ => (contMDiff_angularForm_frame he hF' k).continuous.mul
      (contMDiff_areaComponent he hn _ _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold IsTuraevClass.degree
  rw [integral_wedgeOne_angularForm_halfChernForm o he ho hF he u hu hu0,
    integral_wedgeOne_angularForm_halfChernForm o he ho hF' he u hu hu0]
  congr 1
  have hfun : (fun x => ∑ k : Fin 3, angularForm I F x (fun _ => e k x) *
      areaComponent e (direction he u) (k + 1) (k + 2) x) = fun x =>
      ∑ k : Fin 3, angularForm I F' x (fun _ => e k x) *
        areaComponent e (direction he u) (k + 1) (k + 2) x +
      ∑ k : Fin 3, frameDeriv e k g x * areaComponent e (direction he u) (k + 1) (k + 2) x := by
    funext x
    simp only [hang, add_mul, Finset.sum_add_distrib]
  rw [hfun, integral_add i1 iA, hA, add_zero]

end Degree

/-- A finite set has a part whose elements are pairwise unrelated and to which all are related. -/
theorem exists_finset_representatives {α : Type*} (r : α → α → Prop) (s : Finset α)
    (hrefl : ∀ a ∈ s, r a a) (hsymm : ∀ {a b}, r a b → r b a) :
    ∃ t ⊆ s, (∀ a ∈ t, ∀ b ∈ t, a ≠ b → ¬ r a b) ∧ ∀ a ∈ s, ∃ b ∈ t, r a b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨t, hts, ht, hcov⟩ := ih fun b hb => hrefl b (Finset.mem_insert_of_mem hb)
    by_cases h : ∃ b ∈ t, r a b
    · refine ⟨t, hts.trans (Finset.subset_insert _ _), ht, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      exacts [h, hcov x hx]
    · push Not at h
      refine ⟨insert a t, Finset.insert_subset_insert _ hts, fun x hx y hy hxy => ?_,
        fun x hx => ?_⟩
      · rcases Finset.mem_insert.1 hx with hx | hx <;> rcases Finset.mem_insert.1 hy with hy | hy
        · exact absurd (hx.trans hy.symm) hxy
        · exact hx ▸ h y hy
        · exact hy ▸ fun h' => h x hx (hsymm h')
        · exact ht x hx y hy hxy
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ⟨x, Finset.mem_insert_self _ _, hrefl x (Finset.mem_insert_self _ _)⟩
        · obtain ⟨y, hy, hxy⟩ := hcov x hx
          exact ⟨y, Finset.mem_insert_of_mem hy, hxy⟩

namespace TorsionSide.TorusManifold

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}
  [CompactSpace P.carrier] [ConnectedSpace P.carrier]

namespace Data

/-- **The classes of homologous fields** for two data of one basis are equal. -/
theorem fieldClass_eq_of_homologous (d d' : P.Data b) (m : P.H) {u u' : P.Field}
    (hu : IsEndField d.isFrame d.endField u) (hu' : IsEndField d'.isFrame d'.endField u')
    (h : SmoothEulerStructure.Homologous (𝓡 3) u u') :
    d.fieldClass m u = d'.fieldClass m u' := by
  have : LocallyConnectedSpace P.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) P.carrier
  have key : ∀ j, d.degree u j = d'.degree u' j := fun j => by
    show IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u = _
    rw [degree_eq_of_isWindingHom P.orientation d.isFrame d.orientation_eq hu.contMDiff hu.ne_zero
      (d.contMDiff_circleMap j) (d'.contMDiff_circleMap j) (d.isWindingHom_circleMap j)
      (d'.isWindingHom_circleMap j)]
    exact (integral_wedgeOne_halfChernForm_eq_of_homologous P.orientation d.isFrame
      d.orientation_eq (d'.contMDiff_circleMap j) (d'.isWindingHom_circleMap j).2.1 hu.contMDiff
      hu.ne_zero hu'.contMDiff hu'.ne_zero h).trans
      (integral_wedgeOne_halfChernForm_eq_of_frames P.orientation d.isFrame d.orientation_eq
        d'.isFrame d'.orientation_eq (d'.contMDiff_circleMap j)
        (d'.isWindingHom_circleMap j).2.1 hu'.contMDiff hu'.ne_zero)
  exact Finset.sum_congr rfl fun j _ => by rw [key j]

variable (d : P.Data b)

/-- **The series of a closed piece depends only on the direction of the class.**  Two data, for
first Betti number one with periods of one sign, whose signs are one fixed sign times the signs
of the monopoles, have the same series. -/
theorem mapSeries_relClass_eq (hP : P.numEnds = 0) (m : P.H) {d d' : P.Data b}
    (hsign : n = 1 → ∀ j, 0 < d.periods j * d'.periods j) {sgn : d.Zero → ℤ} {sgn' : d'.Zero → ℤ}
    {ε : ℤ}
    (hsgn : ∀ (p : EndSolution d.isFrame d.endField d.form d.reference)
      (c : Configuration d.isFrame),
      (∀ᵐ x ∂frameVolume d.frame,
        c.1 x = (p.1.2 x, fun i => frameDeriv d.frame i p.1.2 x)) →
        sgn (Quot.mk _ p) = ε * monopoleSign d.isFrame p.1.1 c)
    (hsgn' : ∀ (p : EndSolution d'.isFrame d'.endField d'.form d'.reference)
      (c : Configuration d'.isFrame),
      (∀ᵐ x ∂frameVolume d'.frame,
        c.1 x = (p.1.2 x, fun i => frameDeriv d'.frame i p.1.2 x)) →
        sgn' (Quot.mk _ p) = ε * monopoleSign d'.isFrame p.1.1 c) :
    mapSeries (d.relClass m) sgn = mapSeries (d'.relClass m) sgn' := by
  classical
  funext h
  have hfin : ∀ (d₀ : P.Data b) h, {z | d₀.relClass m z = h}.Finite := fun d₀ h =>
    (d₀.finite_relClass_le_of_numEnds_eq_zero hP m (b.constr ℤ d₀.periods h)).subset fun _ hz => by
      simp only [mem_ofPred_eq] at hz ⊢
      rw [hz]
  have hEF : ∀ (d₀ : P.Data b) {v : P.Field}, IsEndField d.isFrame d.endField v →
      IsEndField d₀.isFrame d₀.endField v := fun d₀ v hv =>
    d₀.isEndField_of_numEnds_eq_zero hP hv.contMDiff hv.ne_zero
  set S : Finset P.Field := (hfin d h).toFinset.image d.zeroField ∪
    (hfin d' h).toFinset.image d'.zeroField with hS
  have hSF : ∀ v ∈ S, IsEndField d.isFrame d.endField v ∧ d.fieldClass m v = h := by
    intro v hv
    rcases Finset.mem_union.1 hv with hv | hv <;> obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
    · exact ⟨d.isEndField_zeroField z, (hfin d h).mem_toFinset.1 hz⟩
    · refine ⟨d.isEndField_of_numEnds_eq_zero hP (d'.isEndField_zeroField z).contMDiff
        (d'.isEndField_zeroField z).ne_zero, ?_⟩
      exact (fieldClass_eq_of_homologous d d' m (d.isEndField_of_numEnds_eq_zero hP
        (d'.isEndField_zeroField z).contMDiff (d'.isEndField_zeroField z).ne_zero)
        (d'.isEndField_zeroField z) (.of_isRelativeVectorField (isRelativeVectorField_of_contMDiff
          (d'.isEndField_zeroField z).contMDiff (d'.isEndField_zeroField z).ne_zero))).trans
        ((hfin d' h).mem_toFinset.1 hz)
  have hrefl : ∀ v ∈ S, SmoothEulerStructure.Homologous (𝓡 3) v v := fun v hv =>
    .of_isRelativeVectorField
      (isRelativeVectorField_of_contMDiff (hSF v hv).1.contMDiff (hSF v hv).1.ne_zero)
  obtain ⟨T, hTS, hT, hcov⟩ :=
    exists_finset_representatives _ S hrefl fun h => h.symm
  have hdis : Pairwise fun i j : T =>
      ¬ SmoothEulerStructure.Homologous (𝓡 3) i.1 j.1 := fun i j hij =>
    hT i.1 i.2 j.1 j.2 fun e => hij (Subtype.ext e)
  -- both sides are the sum of the counts over the representatives
  have side : ∀ (d₀ : P.Data b) (s₀ : d₀.Zero → ℤ),
      (∀ (p : EndSolution d₀.isFrame d₀.endField d₀.form d₀.reference)
        (c : Configuration d₀.isFrame),
        (∀ᵐ x ∂frameVolume d₀.frame,
          c.1 x = (p.1.2 x, fun i => frameDeriv d₀.frame i p.1.2 x)) →
          s₀ (Quot.mk _ p) = ε * monopoleSign d₀.isFrame p.1.1 c) →
      (∀ z, d₀.relClass m z = h → d₀.zeroField z ∈ S) → ∀ N : T → ℤ,
      (∀ i : T, IsMonopoleCount d₀.isFrame i.1 (d₀.form i.1) (N i)) →
        mapSeries (d₀.relClass m) s₀ h = ε * ∑ i, N i := by
    intro d₀ s₀ hs₀ hzS N hN
    refine (finite_and_finsum_eq_sum_monopoleCount (A := {z : d₀.Zero | d₀.relClass m z = h})
      d₀.form_conjugate d₀.contMDiff_form_frame d₀.contMDiff_reference (fun i : T => i.1)
      (fun i => hEF d₀ (hSF _ (hTS i.2)).1) hdis (fun p => ⟨fun hp => ?_, ?_⟩) hs₀ hN).2
    · obtain ⟨g, hg, hg1, hgc, -⟩ :=
        (endZero_mk_eq_iff (Quot.out (Quot.mk _ p : d₀.Zero)) p).1 (Quot.out_eq _)
      obtain ⟨v, hv, hhom⟩ := hcov _ (hzS _ hp)
      exact ⟨⟨v, hv⟩, (homologous_of_conjugation d₀.isFrame
        (d₀.isEndField_zeroField _).contMDiff (d₀.isEndField_zeroField _).ne_zero
        p.2.1.contMDiff p.2.1.ne_zero hg.continuous hg1 hgc).trans hhom⟩
    · rintro ⟨i, hi⟩
      show d₀.relClass m _ = h
      rw [relClass_mk, ← (hSF _ (hTS i.2)).2]
      exact (fieldClass_eq_of_homologous d d₀ m (hSF _ (hTS i.2)).1 p.2.1 hi.symm).symm
  have hcount : ∀ i : T, ∃ N : ℤ, IsMonopoleCount d.isFrame i.1 (d.form i.1) N ∧
      IsMonopoleCount d'.isFrame i.1 (d'.form i.1) N := fun i => by
    have hi := (hSF _ (hTS i.2)).1
    have hi' := hEF d' hi
    obtain ⟨N, h1, h2⟩ := exists_count_eq_of_periods hP hsign hi hi' (hrefl _ (hTS i.2))
      (d.isSuitable_form hP hi 0) (d'.isSuitable_form hP hi' 0)
    exact ⟨N, (h1 N).2 rfl, (h2 N).2 rfl⟩
  choose N hN hN' using hcount
  rw [side d sgn hsgn (fun z hz => Finset.mem_union_left _
      (Finset.mem_image_of_mem _ ((hfin d h).mem_toFinset.2 hz))) N hN,
    side d' sgn' hsgn' (fun z hz => Finset.mem_union_right _
      (Finset.mem_image_of_mem _ ((hfin d' h).mem_toFinset.2 hz))) N hN']

end Data

end TorsionSide.TorusManifold

end SeibergWitten

end
