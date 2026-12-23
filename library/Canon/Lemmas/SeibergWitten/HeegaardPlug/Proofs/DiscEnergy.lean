/-
Holomorphic discs raise the action of a field of the plug.
-/
import Canon.FloerAnalysis.PositivityEnergy.Proofs
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.System
import Canon.Lemmas.FloerAnalysis.GenericCurves.FlatTuples
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BasepointForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscIndex
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LinePrimitive
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PuncturedArea

/-!
# Discs and the action

The area of a holomorphic disc of a Heegaard diagram, for the differential of the one-form of a
field of the plug, is the difference of the actions of its ends plus its multiplicity at the
basepoint. This number is positive, if the disc is not constant.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.action_lt_of_isHolomorphicDisk`
* `SeibergWitten.HeegaardPlug.PlugField.lt_of_discCount_ne_zero`
-/

open Complex Filter FloerTheory.AbsoluteGrading FloerAnalysis FloerAnalysis.Duality HeegaardFloer
open HeegaardFloer.CurveFamily Manifold Metric FurtherProofs.TautFoliation Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ} {x y : E.SymProduct}

/-- The class of a holomorphic disc that is not constant has a domain that is not negative and not
zero. -/
theorem exists_isDomain_of_mem_moduliSpace
    {φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x y}
    {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) (complexStructurePath _)
      (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x y φ) (hne : ∃ w, u w ≠ x) :
    ∃ f, IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f ∧
      (∀ p ∈ offCurves (range ∘ E.lower) (range ∘ E.upper), 0 ≤ f p) ∧
        ∃ p ∈ offCurves (range ∘ E.lower) (range ∘ E.upper), f p ≠ 0 := by
  obtain ⟨w, hw⟩ := hne
  have hd : 0 < E.genus + 1 - 1 := Nat.pos_of_ne_zero fun h0 => hw <| by
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (u w)
    obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective x
    exact hp.symm.trans ((congrArg _ (funext fun i => absurd i.2 (by omega))).trans hq)
  obtain ⟨hx, hy⟩ := endpoints_mem hu.2.choose
  obtain ⟨G, hG⟩ := exists_metric_forall_domain_nonneg_and_energy_le_proved
    (AnalyticBridge.pointed E hd)
  obtain ⟨f, hf, hpos, h0⟩ := (hG (AnalyticBridge.data E hd) _
    (AnalyticBridge.data E hd).isPath_complexStructurePath ⟨x, hx⟩ ⟨y, hy⟩ φ).1 u hu
  refine ⟨f, hf, hpos, ?_⟩
  by_contra! h
  exact hw (h0 h w)

variable [CompactSpace Y] {thin : Set (E.Surface × ℝ)}

/-- The actions of the ends of a holomorphic disc that is not constant. -/
theorem PlugField.lt_of_mem_moduliSpace (F : PlugField (-o) E.inclusion E.upper E.lower c thin T L)
    (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
    (hF : ∀ t, F.density (F.short (t, 0)) = 1)
    {φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x y}
    {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) (complexStructurePath _)
      (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x y φ) (hne : ∃ w, u w ≠ x) {n : ℤ}
    (hn : IsClassMultiplicity (range ∘ E.lower) (range ∘ E.upper) E.basepoint φ n) :
    F.action y < F.action x + n := by
  obtain ⟨f, hf, hpos, p, hp, hfp⟩ := exists_isDomain_of_mem_moduliSpace hu hne
  obtain ⟨hx, hy⟩ := endpoints_mem hu.2.choose
  have hl := isPointedSystem_lower E
  have hu := isPointedSystem_upper E
  have := hl.isOfType.compactSpace
  have := hl.isOfType.connectedSpace
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families E
  have hw := RationalGrading.basepoint_mem_offCurves E
  obtain ⟨p, hp, hpz, hfp⟩ : ∃ p ∈ offCurves (range ∘ E.lower) (range ∘ E.upper),
      p ≠ E.basepoint ∧ f p ≠ 0 := by
    by_cases hpz : p = E.basepoint
    · have h0 : (0 : ℂ) ∈ c.target := hD.closedBall_subset (mem_closedBall_self zero_le_two)
      have h1 : ∀ᶠ p in 𝓝 (c.symm 0), f p = f E.basepoint ∧
          p ∈ offCurves (range ∘ E.lower) (range ∘ E.upper) := by
        rw [hz]
        exact (hf.eventually_eq ha hb hw).and ((isOpen_offCurves (fun k => ha.isClosed_range k)
          fun k => hb.isClosed_range k).mem_nhds hw)
      obtain ⟨w, ⟨⟨h2, h3⟩, h4⟩, h5⟩ := ((((c.symm.continuousAt h0).eventually h1).and
        (c.open_target.mem_nhds h0)).filter_mono nhdsWithin_le_nhds |>.and
          (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
      exact ⟨c.symm w, h3, fun h => h5 (c.symm.injOn h4 h0 (h.trans hz.symm)),
        h2.trans_ne (hpz ▸ hfp)⟩
    · exact ⟨p, hp, hpz, hfp⟩
  have hlim := F.tendsto_formInChartB_pageForm hD.mem_maximalAtlas hD.closedBall_subset hD.lt
    hD.irrational hF hz
  have key := neg_lt_of_isDomain ha hb hab (fun k => (hl.isSmoothEmbedding k).contMDiff)
    (fun k => (hu.isSmoothEmbedding k).contMDiff) hf hpos hw hp hpz hfp
    (fun x hx => contDiffWithinAt_pageForm (hz ▸ hx))
    (fun x hx => extDeriv_pageForm_pos hD.mem_maximalAtlas hD.closedBall_subset hD.lt (hz ▸ hx))
    (fun k hk => (hlim.eventually_const_lt (neg_lt_neg hk)).mono fun w hw => hw.le)
    (F.isPrimitiveAlong_upper hD) (F.isPrimitiveAlong_lower hD)
  have hA {x : E.SymProduct} (hx : x ∈ torus (range ∘ E.lower) ∩ torus (range ∘ E.upper)) :
      F.action x = tupleSum (F.linePart 1 (3 / 2)) x - tupleSum (F.linePart 2 (3 / 2)) x := by
    rw [tupleSum, tupleSum, ← Multiset.sum_map_sub, PlugField.action]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => ?_)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (GenericCurves.mem_circleSet_of_mem_torus hx.1 hp)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (GenericCurves.mem_circleSet_of_mem_torus hx.2 hp)
    exact F.lineLength_eq hD hi hj
  rw [hA hx, hA hy, (hf _ hw n).1 hn]
  linarith

/-- **Holomorphic discs raise the action**, if they are not constant. -/
theorem PlugField.action_lt_of_isHolomorphicDisk
    (F : PlugField (-o) E.inclusion E.upper E.lower c thin T L)
    (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
    (hF : ∀ t, F.density (F.short (t, 0)) = 1) {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}
    (hu : IsWhitneyDisk (torus fun j => range (E.upper j)) (torus fun j => range (E.lower j)) y x u)
    (h : IsHolomorphicDisk 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) (complexStructurePath _) u) {n : ℕ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (E.upper j))
      (fun j => range (E.lower j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) n) :
    (∀ w, u w = x) ∨ F.action y < F.action x + n := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  obtain ⟨w, hw⟩ := not_forall.1 hne
  exact F.lt_of_mem_moduliSpace hD hz hF (φ := classEquiv (Quot.mk _ ⟨u, hu⟩))
    ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, isWhitneyDisk_halfTurn hu, rfl,
      isHolomorphicDisk_halfTurn (fun _ _ => rfl) h⟩
    ⟨negDisk w, (DFunLike.congr_fun (halfTurn_halfTurn u) w).trans_ne hw⟩
    ((hasClassMultiplicity_classEquiv_iff _ _).2 (hz ▸ hn))

/-- **The differential lowers the action.** -/
theorem PlugField.lt_of_discCount_ne_zero {s : Manifold.VectorFieldClass (𝓡 3) Y}
    (F : PlugField (-o) E.inclusion E.upper E.lower c thin T L)
    (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint) (or : E.Orientations)
    (hF : ∀ t, F.density (F.short (t, 0)) = 1) {x y : E.spinGenerators s} {n : ℤ}
    (h : discCount or s x y n ≠ 0) : F.action y.1.1 < F.action x.1.1 + n := by
  rw [discCount, AnalyticDiagram.integralHomology.count] at h
  rw [if_neg fun h1 => h (if_pos h1)] at h
  obtain ⟨φ, hφ, O, u, hu, -⟩ : ∃ φ : WhitneyClass (torus (range ∘ E.lower))
      (torus (range ∘ E.upper)) x.1.1 y.1.1, AnalyticDiagram.integralHomology.IsCounted
        SymmetricProductSpace.mk (range ∘ E.lower) (range ∘ E.upper) E.basepoint φ n ∧
          (unparametrizedModuli 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) (complexStructurePath E.SymProduct)
            (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1.1 y.1.1 φ).Nonempty := by
    by_contra hne
    refine h (finsum_eq_zero_of_forall_eq_zero fun φ => ?_)
    split_ifs with hφ
    · exact finsum_mem_eq_zero_of_forall_eq_zero fun O hO => absurd ⟨φ, hφ, O, hO⟩ hne
    · rfl
  refine F.lt_of_mem_moduliSpace hD hz hF hu ?_ ((hφ.2 _).2 rfl)
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families E
  by_contra! hne
  obtain ⟨c, c', hc⟩ := GLUA.exists_ne_of_isMaslovIndex ha hb hab x.1.2 ((hφ.1 1).2 rfl) one_ne_zero
    hu.2.choose hu.2.choose_spec.1
  exact hc ((hne c).trans (hne c').symm)

end SeibergWitten.HeegaardPlug
