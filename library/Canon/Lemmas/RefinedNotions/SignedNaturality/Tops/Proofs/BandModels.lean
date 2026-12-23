/-
The models of short steps with signs.
-/
import Canon.Lemmas.FloerApplications.Signs.Translate.Proofs.Counts
import Canon.Lemmas.FloerTheory.RectangleSigns.TorusValues.Proofs.CornerCount
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandCounts
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.BandCycles
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.MoveModels

/-!
# The models of short steps with signs

In the quadruple of a short step there is, near the complex structure, one rigid triangle at the
tops of the three waves and one from each generator to its small translate.  With the absolute signs
they count units, and the tops are cycles.

## Main results

* `RefinedNotions.SignedNaturality.exists_nhds_ncard_bandTop`: one triangle at the tops.
* `RefinedNotions.SignedNaturality.eventually_isMoveModel`: the model of a short step.
-/

open Set Filter Topology HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Isotopy
open FurtherProofs.FloerNaturality (holdsForGenericTriangleFamily_isFamilyOver)
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} {z : Finset D.Surface} {Q : Set D.Surface}
  {G : Fin D.d → ℝ × ℝ → D.Surface} {r φ η : ℝ}

/-- **One triangle at the tops** of three waves, near the complex structure. -/
theorem exists_nhds_ncard_bandTop (hr : 0 < r) (hη : 0 < η) (hφ : Real.sin φ ≠ 0)
    (h : IsBandModel D (z : Set D.Surface) Q G ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))])
    (Δ : MultiAnalyticData (bandQuadruple h)) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
        (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ (bandQuadruple h).curve 1)
            (range ∘ (bandQuadruple h).curve 2) (range ∘ (bandQuadruple h).curve 3)
            Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ K, P K ∧ (rigidTriangles (range ∘ (bandQuadruple h).curve 1)
            (range ∘ (bandQuadruple h).curve 2) (range ∘ (bandQuadruple h).curve 3) D.w K
            (bandTop h 0 1).1 (bandTop h 1 2).1 (bandTop h 0 2).1).ncard = 1 := by
  obtain ⟨T⟩ := nonempty_bandTriangles h hr
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨hfred, hindex⟩ := Δ.hasTriangleFredholm_and_index_complexStructurePath hp hp'
    (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) 1
  have hoff : ∀ q ∈ T.outside, ∀ i : Fin 4, q ∉ circleSet ((bandQuadruple h).curve i) :=
    fun q hq i hm => hq.2 (mem_iUnion.2 ⟨i, hm⟩)
  refine exists_nhds_forall_generic (hJ₀ 1 2).1 (hJ₀ 2 3).1 fun J hJ hlim K hK hKlim =>
    (FloerTheory.RectangleSigns.eventually_ncard_edgeRegions (M := bandQuadruple h) (i := 1) (j := 2)
      (l := 3) { T with } (by decide) (by decide) (by decide) T.disjoint
      (isAdmissible_bandQuadruple h) hp hp' Δ hfred hindex (bandTop h 0 1) (bandTop h 1 2)
      (bandTop h 0 2) T.top₁ T.top₂ T.top₃ (range_subset_iff.2 T.w_mem_outside)
      T.compl_subset_closure (fun q hq => ⟨hoff q hq 1, hoff q hq 2, hoff q hq 3⟩)
      (fun q hq k hk => hq.1 (mem_iUnion.2 ⟨k, hk⟩)) hJ hlim hK hKlim).mono fun n hn => ?_
  rwa [T.rigidTriangles_eq hr hη hφ Δ (hK n)]

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The tops of the waves are cycles near the complex structure, where they are modulo two. -/
theorem exists_nhds_discs_bandTop (hk : D.k = 1) (m : Fin D.k) {Q' : Set D.Surface}
    {v : Fin 3 → ℝ × ℝ} (h : IsBandModel D Q' Q G v) (Δ : MultiAnalyticData (bandQuadruple h))
    {l l' : Fin 3} (hl : l.succ ≠ l'.succ) :
    ∃ V ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)), ∀ P ∈ V,
      Δ.IsRegularPath 3 l.succ l'.succ hl P →
        ((bandQuadruple h).pair l.succ l'.succ hl).hatDifferential P
            (Finsupp.single (bandTop h l l') 1) = 0 →
          ∀ y, (absoluteRule _ _).discs (D := bandQuadruple h) m P (bandTop h l l') y = 0 := by
  obtain ⟨G', hG', -⟩ := exists_isBandPair_wave (D := (bandQuadruple h).pair l.succ l'.succ hl)
    h.bands_w (h.small l) (h.small l') (h.wave_ne fun e => hl (congrArg _ e)) (fun _ => rfl)
    fun _ => rfl
  exact exists_nhds_discs_eq_zero (D := bandQuadruple h) hk hl hG' Δ m _

/-- **The model of a short step** with the absolute signs, for all small third waves. -/
theorem eventually_isMoveModel (hk : D.k = 1) (m : Fin D.k) {η₀ : ℝ} (hr : 0 < r) (hη₀ : 0 < η₀)
    (hφ : Real.sin φ ≠ 0) (hz : ∀ p ∈ z, p ∉ circleSet D.lower)
    (h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
      ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))]) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀, ∀ Δ : MultiAnalyticData (bandQuadruple (h η hη)),
      ∃ J, (absoluteRule _ _).IsMoveModel m Δ J (bandTop (h η hη) 0 1) (bandTop (h η hη) 1 2)
        (bandTop (h η hη) 0 2) := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  refine ((FarFloer.Signs.eventually_translateCounts hη₀ hz h).and
    (eventually_bandComputations_of_fredholm hp hp' (fun _ Δ _ _ _ h₁ h₂ h₃ =>
      Δ.hasTriangleFredholm_and_index_complexStructurePath hp hp' h₁ h₂ h₃ 1) D z Q G r φ η₀ hr hη₀
      hφ hz h)).mono fun η hη' hη => ?_
  have hT := hη'.1 hη
  have hC := hη'.2 hη
  generalize h η hη = M at hT hC ⊢
  intro Δ
  obtain ⟨O₁, hO₁, e, htr, hsmall⟩ := hT Δ
  obtain ⟨O₂, hO₂, htop⟩ := exists_nhds_ncard_bandTop hr hη.1 hφ M Δ
  have hlt (p : {p : Fin 3 × Fin 3 // p.1 < p.2}) : p.1.1.succ < p.1.2.succ :=
    Fin.succ_lt_succ_iff.2 p.2
  choose V hV hVc using fun p => exists_nhds_discs_bandTop hk m M Δ (hlt p).ne
  -- regular paths for which the tops are cycles modulo two
  obtain ⟨J, hJ⟩ := HS.exists_paths Δ
    (inter_mem (inter_mem hO₁ hO₂) (iInter_mem.2 hV))
    (fun (a : Option {p : Fin 3 × Fin 3 // p.1 < p.2}) i j hij J => a.elim
      (Δ.IsRegularPath 3 i j hij.ne J) fun p => i = p.1.1.succ → j = p.1.2.succ →
        ((bandQuadruple M).pair _ _ (hlt p).ne).hatDifferential J
          (Finsupp.single (bandTop M p.1.1 p.1.2) 1) = 0) fun a i j hij => by
    obtain _ | p := a
    · exact Δ.holdsForGenericPath_isRegularPath hp hp' hij.ne
    · by_cases hp : i = p.1.1.succ ∧ j = p.1.2.succ
      · obtain ⟨rfl, rfl⟩ := hp
        obtain ⟨S, hS, hd, hSP⟩ := hC.cycle Δ p.1.1 p.1.2 p.2
        exact ⟨S, hS, hd, fun J hJ _ _ => hSP J hJ⟩
      · exact HS.holdsForGenericPath_of_forall _ fun J h₁ h₂ => absurd ⟨h₁, h₂⟩ hp
  have hreg (i j : Fin 4) (hij : i < j) : Δ.IsRegularPath 3 i j hij.ne (J i j) :=
    (hJ i j hij).2.2 none
  have hcyc (p : {p : Fin 3 × Fin 3 // p.1 < p.2}) (y) :
      (absoluteRule D.Surface D.d).discs (D := bandQuadruple M) m (J p.1.1.succ p.1.2.succ)
        (bandTop M p.1.1 p.1.2) y = 0 :=
    hVc p _ (mem_iInter.1 (hJ _ _ (hlt p)).1.2 p) (hreg _ _ (hlt p))
      ((hJ _ _ (hlt p)).2.2 (some p) rfl rfl) y
  have h01 := hreg 0 1 (by decide)
  have h12 := hreg 1 2 (by decide)
  have h23 := hreg 2 3 (by decide)
  have h13 := hreg 1 3 (by decide)
  have h03 := hreg 0 3 (by decide)
  refine ⟨J, hreg, hcyc ⟨(0, 1), by decide⟩, hcyc ⟨(1, 2), by decide⟩, hcyc ⟨(0, 2), by decide⟩,
    ?_, ?_⟩
  · obtain ⟨K, hK, hone⟩ := htop _ (hJ 1 2 (by decide)).1.1.2 _ (hJ 2 3 (by decide)).1.1.2 _
      (hJ 1 3 (by decide)).1.1.2 h12.path h23.path h13.path _
      (holdsForGenericTriangleFamily_isFamilyOver Δ (by decide) (by decide) (by decide) h12.path
        h23.path h13.path)
    obtain ⟨ψ, hw, hμ, -⟩ := hC.top
    refine ⟨K, hK, ?_, fun v hv => by_contra fun hne => hv ?_⟩
    · have := isUnit_triangles_of_ncard_eq_one (m := m) hk h12 h23 h13 hK 1 hone
      rwa [SignRule.twist_one] at this
    · exact HS.eq_top_of_rigid (M.hasPrescribedJumps (bandTop M 0 1)) hw hμ hC.degree
        (SignRule.nonempty_rigidTriangles hk (by decide) (by decide) (by decide) hne)
  · obtain ⟨K, hK, hone⟩ := hsmall _ (hJ 0 1 (by decide)).1.1.1 _ (hJ 1 3 (by decide)).1.1.1 _
      (hJ 0 3 (by decide)).1.1.1 h01.path h13.path h03.path _
      (holdsForGenericTriangleFamily_isFamilyOver Δ (by decide) (by decide) (by decide) h01.path
        h13.path h03.path)
    obtain ⟨-, T, -, hT⟩ := id hK
    refine ⟨K, hK, SignRule.hasUnitDiagonal_of_translate _ hk m Δ hT htr fun x => ?_⟩
    have := isUnit_triangles_of_ncard_eq_one (m := m) hk h01 h13 h03 hK 1 (hone x)
    rwa [SignRule.twist_one] at this

end RefinedNotions.SignedNaturality
