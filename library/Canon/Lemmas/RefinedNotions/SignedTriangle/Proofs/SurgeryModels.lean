/-
Signed models of the surgery triangle exist.
-/
import Canon.Lemmas.FloerTheory.InfinityPrime.Proofs.CopyRegions
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopCycles
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.BandCycles
import Canon.Lemmas.RefinedNotions.SignedTriangle.PairProperties
import Canon.Lemmas.RefinedNotions.SignedTriangle.Proofs.SurgeryModel
import Canon.Lemmas.RefinedNotions.SignedTriangle.Proofs.TopProduct
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.SubordinateTable

/-!
# Signed models of the surgery triangle exist

At small widths the quadruple of a frame for the surgery triangle has regular paths and families for
which the absolute signs, or these twisted by a character that tells the two triangles at the tops
apart, count as the surgery triangle needs: the first two tops are cycles with product zero, and
each generator of the first and of the last pair has one triangle to its copy.

## Main results

* `RefinedNotions.SignedNaturality.exists_nhds_discs_topFirst`,
  `RefinedNotions.SignedNaturality.exists_nhds_discs_topSecond`: the tops are cycles.
* `RefinedNotions.SignedNaturality.exists_isSurgeryModel`: the models.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame
open FloerAnalysis.Degeneration (Gen Cls)
open FloerTheory.InfinityPrime
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F : TriangleFrame S t} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

/-- Two of the families bound lenses in the bands. -/
theorem isLensFamily_auxBand (hε20 : ε < 1 / 20) (hr : ε ≤ F.radius) {a b : Fin 4} (hab : a < b) :
    IsLensFamily (curveUnion (range ∘ F.auxFamilies hε hε' a))
      (curveUnion (range ∘ F.auxFamilies hε hε' b)) (F.auxBand ε a b) := by
  have hH := F.isBandFamily_auxBand hε hε20 hab
  have hlast := fun c x hx => image_mono F.cross_half_subset
    (F.range_auxFamilies_last_subset_half hε hε' (by linarith) hr c (a := x) hx)
  refine FurtherProofs.ContactClass.isLensFamily_of_pairing 1 (W := ∅) (i₀ := Fin.last t)
    (em := Fin.castSucc) (Fin.range_castSucc.trans (ext fun i => Fin.lt_last_iff_ne_last))
    ⟨hH.isBand, hH.eq_of_apply_eq, fun i p hp h => hH.notMem i p hp (Or.inl ?_)⟩
    (F.isPositiveAt_auxBand hε hε20 hab)
    (fun i => (F.range_auxFamilies_castSucc hε hε' a i).trans (F.range_auxBand ε a b i).1.symm)
    fun i => (F.range_auxFamilies_castSucc hε hε' b i).trans (F.range_auxBand ε a b i).2.symm
  obtain h | h | h := h
  exacts [h.elim, hlast _ _ h, hlast _ _ h]

/-- Two of the upper families have a table of their lenses. -/
theorem exists_lensTable_upper (hε20 : ε < 1 / 20) (hr : ε ≤ F.radius) {a b : Fin 4} (ha : a ≠ 0)
    (hab : a < b) : ∃ T : RegionTable (range ∘ F.auxFamilies hε hε' a)
        (range ∘ F.auxFamilies hε hε' b) (range fun _ : Fin 1 => F.base) (Fin t × Bool)
        ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' a b)),
      (∀ c, T.region c = bandLenses (F.auxBand ε a b c.1) c.2) ∧
      (∀ c k, T.quarter (.inl c) k = (lensQuarter c.2 k).map (Prod.mk c.1)) ∧
      (∀ c ∉ range (Sum.inl : Fin t × Bool → _), ∀ k, T.quarter c k = none) ∧
      ∀ x ∈ torus (range ∘ F.auxFamilies hε hε' a) ∩ torus (range ∘ F.auxFamilies hε hε' b),
        LensTable.IsBandChoice T Sum.inl x := by
  have hmark : F.auxMarked ε a b = range fun _ : Fin 1 => F.base := by
    ext x
    simp [auxMarked, ha]
  rw [← hmark]
  obtain ⟨T, hT⟩ := F.exists_isAuxTable hε hε' hε20 hr hab
  exact ⟨T, hT.region, hT.quarter, hT.quarter_other, fun x hx =>
    hT.choice (F.isCurveFamily_auxFamilies hε hε' (by linarith) hr a) hx⟩

variable [Nonempty S] {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  (h : F.IsSmall Q K circ lo hi ch q hε hε') {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}
  [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The first top is a cycle** near the complex structure, where it is one modulo two. -/
theorem exists_nhds_discs_topFirst (hε20 : ε < 1 / 20) (Δ : MultiAnalyticData (F.quadruple h hS hc))
    (m : Fin (F.quadruple h hS hc).k) (θ : (F.quadruple h hS hc).Generator 1 2) :
    ∃ V ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (F.quadruple h hS hc).Surface
        (F.quadruple h hS hc).d)), ∀ P ∈ V, Δ.IsRegularPath 3 1 2 (by decide) P →
      ((F.quadruple h hS hc).pair 1 2 (by decide)).hatDifferential P (Finsupp.single θ 1) = 0 →
        ∀ y, (absoluteRule (F.quadruple h hS hc).Surface (F.quadruple h hS hc).d).discs m P θ y =
          0 := by
  obtain ⟨T, hreg, hq, hq', hT⟩ := exists_lensTable_upper (F := F) (hε := hε) (hε' := hε') hε20
    h.le_radius (a := 1) (b := 2) (by decide) (by decide)
  exact exists_nhds_discs_eq_zero_of_table (D := F.quadruple h hS hc) (i := 1) (j := 2) rfl
    (by decide) (T := T) Sum.inl_injective hq hq' (fun x => hT x.1 x.2) (l := Fin.castSucc)
    (isLensFamily_auxBand hε20 h.le_radius (a := 1) (b := 2) (by decide))
    (fun i => (F.range_auxFamilies_castSucc hε hε' 1 i).trans (F.range_auxBand ε 1 2 i).1.symm)
    (fun i => (F.range_auxFamilies_castSucc hε hε' 2 i).trans (F.range_auxBand ε 1 2 i).2.symm)
    hreg Δ m θ

/-- **The second top is a cycle** near the complex structure, where it is one modulo two. -/
theorem exists_nhds_discs_topSecond (hε20 : ε < 1 / 20)
    (Δ : MultiAnalyticData (F.quadruple h hS hc)) (m : Fin (F.quadruple h hS hc).k)
    (θ : (F.quadruple h hS hc).Generator 2 3) :
    ∃ V ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (F.quadruple h hS hc).Surface
        (F.quadruple h hS hc).d)), ∀ P ∈ V, Δ.IsRegularPath 3 2 3 (by decide) P →
      ((F.quadruple h hS hc).pair 2 3 (by decide)).hatDifferential P (Finsupp.single θ 1) = 0 →
        ∀ y, (absoluteRule (F.quadruple h hS hc).Surface (F.quadruple h hS hc).d).discs m P θ y =
          0 := by
  obtain ⟨T, hreg, hq, hq', hT⟩ := exists_lensTable_upper (F := F) (hε := hε) (hε' := hε') hε20
    h.le_radius (a := 2) (b := 3) (by decide) (by decide)
  exact exists_nhds_discs_eq_zero_of_table (D := F.quadruple h hS hc) (i := 2) (j := 3) rfl
    (by decide) (T := T) Sum.inl_injective hq hq' (fun x => hT x.1 x.2) (l := Fin.castSucc)
    (isLensFamily_auxBand hε20 h.le_radius (a := 2) (b := 3) (by decide))
    (fun i => (F.range_auxFamilies_castSucc hε hε' 2 i).trans (F.range_auxBand ε 2 3 i).1.symm)
    (fun i => (F.range_auxFamilies_castSucc hε hε' 3 i).trans (F.range_auxBand ε 2 3 i).2.symm)
    hreg Δ m θ

omit [Nonempty S] [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A character that is a product of signs of the ends keeps the cycles. -/
theorem SignRule.discs_twist_eq_zero {N : ℕ} {D : MultiDiagram N} {σ : SignRule D.Surface D.d}
    {m : Fin D.k} {i j : Fin N} {χ χ' : ClassCharacter D.Surface D.d} (hχ' : χ' = 1 ∨ χ' = χ)
    (h : ∃ e : D.Generator i j → ℤˣ, ∀ {x x'} (φ : Cls (D.curve i) (D.curve j) x x'),
      χ.disc φ = e x * e x') {P : D.PathOn} {x x' : D.Generator i j} (h0 : σ.discs m P x x' = 0) :
    (σ.twist χ').discs m P x x' = 0 := by
  obtain rfl | rfl := hχ'
  · rwa [SignRule.twist_one]
  obtain ⟨e, he⟩ := h
  refine Eq.trans ?_ ((smul_finsum ((e x * e x' : ℤˣ) : ℤ) (M := ℤ) _).symm.trans
    ((congrArg _ h0).trans (smul_zero _)))
  exact finsum_congr fun t => congrArg (fun s : ℤˣ => (s : ℤ) * σ.disc t.1) (he t.1.1.1)

variable (F) in
/-- **Signed models of the surgery triangle exist** at small widths. -/
theorem exists_isSurgeryModel (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hcoarse : ∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base}
      φ → (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
      ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0)
    (hfar : HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q) :
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
      ∀ (h : F.IsSmall Q K circ lo hi ch q hε hε')
        (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
        (Δ : MultiAnalyticData (F.quadruple h hS hc))
        (g : (F.quadruple h hS hc).Generator 0 1 ⊕ (F.quadruple h hS hc).Generator 0 3 ≃
          (F.quadruple h hS hc).Generator 0 2),
        (∀ x (s u : Fin (t + 1) → ℝ),
          SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (s k))) =
            Sum.elim Subtype.val Subtype.val x →
          SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (u k))) = (g x).1 →
            SameWindows (circleSet F.lower ∩ circleSet F.coarseSystem) circ lo hi s u) →
        ∀ (m : Fin (F.quadruple h hS hc).k) (χ : ClassCharacter S (t + 1)),
          IsTopCharacter F hε hε' χ →
          ∀ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (F.quadruple h hS hc).Surface
            (F.quadruple h hS hc).d)),
          ∀ R : ∀ i j : Fin 4, i < j → (F.quadruple h hS hc).PathOn → Prop,
            (∀ i j (hij : i < j), (Δ.pairData i j hij.ne).HoldsForGenericPath (R i j hij)) →
          ∃ J χ', (∀ i j (hij : i < j), J i j ∈ O ∧ R i j hij (J i j)) ∧ (χ' = 1 ∨ χ' = χ) ∧
            ((absoluteRule S (t + 1)).twist χ').IsSurgeryModel (M := F.quadruple h hS hc) m Δ J
              (h.topFirst hS hc) (h.topSecond hS hc) g := by
  have : CompactSpace S := hS.compactSpace
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨ε₁, hε₁, hcopy⟩ := exists_copyRegions F hS hfar hcoarse
  obtain ⟨ε₂, hε₂, hadm⟩ := F.exists_admissible (hS := hS) hfar hcoarse
  refine ⟨min (min ε₁ ε₂) (min (1 / 20) (F.radius / 2)), lt_min (lt_min hε₁ hε₂)
    (lt_min (by norm_num) (half_pos F.radius_pos)),
    fun ε hε hε' hlt h hc Δ g hg m χ hχ O hO R hR => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hl₁, hl₂⟩, hε20, hlr⟩ := hlt
  have hM := (hadm ε hε hε' hl₂ h hc).1
  obtain ⟨hfirst, hsecond⟩ := hcopy ε hε hε' hl₁ h hc
  have h01 : (0 : Fin 4) < 1 := by decide
  have h02 : (0 : Fin 4) < 2 := by decide
  have h03 : (0 : Fin 4) < 3 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h13 : (1 : Fin 4) < 3 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  have : Finite ((F.quadruple h hS hc).Generator 0 1) :=
    ((F.quadruple h hS hc).pair 0 1 h01.ne).finite_generator
  have : Finite ((F.quadruple h hS hc).Generator 0 3) :=
    ((F.quadruple h hS hc).pair 0 3 h03.ne).finite_generator
  obtain ⟨O₁, hO₁, hone₁⟩ := exists_nhds_forall_card_copy Δ h01.ne h12.ne h02.ne hp hp' hM rfl m id
    (h.topFirst hS hc) (fun x => g (Sum.inl x)) fun x => by
      obtain ⟨s, hs⟩ := exists_reading x
      obtain ⟨u, hu⟩ := exists_reading (g (Sum.inl x))
      exact hfirst x _ s u hs hu (hg (Sum.inl x) s u hs hu)
  obtain ⟨O₂, hO₂, hone₂⟩ := exists_nhds_forall_card_copy Δ h02.ne h23.ne h03.ne hp hp' hM rfl m
    (fun y => g (Sum.inr y)) (h.topSecond hS hc) id fun y => by
      obtain ⟨s, hs⟩ := exists_reading y
      obtain ⟨u, hu⟩ := exists_reading (g (Sum.inr y))
      exact hsecond y _ s u hs hu (hg (Sum.inr y) s u hs hu)
  obtain ⟨O₃, hO₃, htop⟩ := exists_nhds_triangles_tops h (by linarith) hlr.le hM Δ m hχ
  obtain ⟨V₁, hV₁, hcyc₁⟩ := exists_nhds_discs_topFirst h hε20 Δ m (h.topFirst hS hc)
  obtain ⟨V₂, hV₂, hcyc₂⟩ := exists_nhds_discs_topSecond h hε20 Δ m (h.topSecond hS hc)
  obtain ⟨J, hJ⟩ := HS.exists_paths Δ
    (inter_mem (inter_mem hO₁ hO₂) (inter_mem (inter_mem hO₃ hO) (inter_mem hV₁ hV₂)))
    (fun (a : Fin 4) i j hij => ![Δ.IsRegularPath 3 i j hij.ne, R i j hij,
      fun J => i = 1 → j = 2 → ((F.quadruple h hS hc).pair 1 2 h12.ne).hatDifferential J
        (Finsupp.single (h.topFirst hS hc) 1) = 0,
      fun J => i = 2 → j = 3 → ((F.quadruple h hS hc).pair 2 3 h23.ne).hatDifferential J
        (Finsupp.single (h.topSecond hS hc) 1) = 0] a) fun a i j hij => by
      fin_cases a
      exacts [Δ.holdsForGenericPath_isRegularPath hp hp' hij.ne, hR i j hij,
        holdsForGenericPath_imp (h.holdsForGenericPath_topFirst (by linarith) hlr.le hS hc Δ) i j
          hij.ne,
        holdsForGenericPath_imp (h.holdsForGenericPath_topSecond (by linarith) hlr.le hS hc Δ) i j
          hij.ne]
  have hreg (i j : Fin 4) (hij : i < j) : Δ.IsRegularPath 3 i j hij.ne (J i j) := (hJ i j hij).2.2 0
  obtain ⟨L, hL, χ', hχ', h0⟩ := htop J hreg (hJ 1 2 h12).1.2.1.1 (hJ 2 3 h23).1.2.1.1
    (hJ 1 3 h13).1.2.1.1
  have hgen {i j l : Fin 4} (hij : i < j) (hjl : j < l) (hil : i < l) :=
    FurtherProofs.FloerNaturality.holdsForGenericTriangleFamily_isFamilyOver Δ hij.ne hjl.ne
      hil.ne (hreg i j hij).path (hreg j l hjl).path (hreg i l hil).path
  obtain ⟨L₁, hL₁, hc₁⟩ := hone₁ _ (hJ 0 1 h01).1.1.1 _ (hJ 1 2 h12).1.1.1 _ (hJ 0 2 h02).1.1.1
    (hreg 0 1 h01).path (hreg 1 2 h12).path (hreg 0 2 h02).path _ (hgen h01 h12 h02)
  obtain ⟨L₂, hL₂, hc₂⟩ := hone₂ _ (hJ 0 2 h02).1.1.2 _ (hJ 2 3 h23).1.1.2 _ (hJ 0 3 h03).1.1.2
    (hreg 0 2 h02).path (hreg 2 3 h23).path (hreg 0 3 h03).path _ (hgen h02 h23 h03)
  refine ⟨J, χ', fun i j hij => ⟨(hJ i j hij).1.2.1.2, (hJ i j hij).2.2 1⟩, hχ', hreg,
    fun x => ?_, fun x => ?_, ⟨L, hL, h0⟩,
    ⟨L₁, hL₁, fun x => isUnit_triangles_of_natCard (hreg 0 1 h01) (hreg 1 2 h12) (hreg 0 2 h02) hL₁
      χ' (hc₁ x)⟩,
    ⟨L₂, hL₂, fun y => isUnit_triangles_of_natCard (hreg 0 2 h02) (hreg 2 3 h23) (hreg 0 3 h03) hL₂
      χ' (hc₂ y)⟩⟩
  · exact SignRule.discs_twist_eq_zero (D := F.quadruple h hS hc) (i := 1) (j := 2) hχ' hχ.first
      (hcyc₁ _ (hJ 1 2 h12).1.2.2.1 (hreg 1 2 h12) ((hJ 1 2 h12).2.2 2 rfl rfl) x)
  · exact SignRule.discs_twist_eq_zero (D := F.quadruple h hS hc) (i := 2) (j := 3) hχ' hχ.second
      (hcyc₂ _ (hJ 2 3 h23).1.2.2.2 (hreg 2 3 h23) ((hJ 2 3 h23).2.2 3 rfl rfl) x)

end RefinedNotions.SignedNaturality
