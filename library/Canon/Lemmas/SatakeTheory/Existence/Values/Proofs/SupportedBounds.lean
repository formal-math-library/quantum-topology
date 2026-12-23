import Canon.ClassicalLanglands.DModule.ComponentShift
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OpenSupport
import Canon.Lemmas.SatakeTheory.Values.Proofs.ModuleCrystals
import Canon.Lemmas.SatakeTheory.Values.Proofs.ModuleSupports

/-!
# Bounds of crystals supported in a part of one dimension

Let a closed subset of a smooth separated scheme lie in the part of dimension `d`.  The bounds at
smooth charts of a crystal supported there are the bounds of the cohomology of its complex of
D-modules.

## Main results

* `SatakeTheory.IsCrystalComparison.withCohomology_dModulesOff_iff`: supports.
* `SatakeTheory.IsCrystalComparison.hasChartBound_iff`: bounds.
-/

universe u w

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory LanglandsTheory.CrystalPoint
open ClassicalLanglands (dimensionLocus)
open LanglandsTheory.Kashiwara (zeroCrystals)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {W : (smoothSeparatedFiniteType k).FullSubcategory}

/-- An irreducible chart that meets the part of dimension `d` has dimension `d`. -/
theorem ringKrullDim_eq_of_mem_dimensionLocus [IsAlgClosed k] {d : ℕ} {c : ReductionPoint W.obj}
    [IsDomain c.1.obj] [IsOpenImmersion c.2.left] {x : W.obj.left} (hx : x ∈ Set.range c.2.left)
    (hxd : x ∈ dimensionLocus W.obj d) : ringKrullDim c.1.obj = d := by
  have := W.property.1
  let V := dimensionLocus W.obj d
  have hV : IsClosed (V : Set W.obj.left) := ClassicalLanglands.isClosed_of_cover
    (ClassicalLanglands.pairwise_disjoint_dimensionLocus _)
    (ClassicalLanglands.iSup_dimensionLocus _) d
  let Y : Over (Spec (CommRingCat.of k)) := Over.mk (V.ι ≫ W.obj.hom)
  have : SmoothOfRelativeDimension d Y.hom :=
    ClassicalLanglands.ProperComparison.smoothOfRelativeDimension_dimensionLocus W.obj d
  have hc : Set.range c.2.left ⊆ V := by
    let e : (c.1.obj ⧸ nilradical c.1.obj) ≃+* c.1.obj :=
      (Ideal.quotEquivOfEq (nilradical_eq_zero c.1.obj)).trans (RingEquiv.quotientBot _)
    have := e.toMulEquiv.isDomain c.1.obj
    have : PreconnectedSpace (Spec (CommRingCat.of (c.1.obj ⧸ nilradical c.1.obj))) :=
      inferInstanceAs (PreconnectedSpace (PrimeSpectrum (c.1.obj ⧸ nilradical c.1.obj)))
    let j : Spec (CommRingCat.of (c.1.obj ⧸ nilradical c.1.obj)) ⟶ W.obj.left := c.2.left
    obtain ⟨y, rfl⟩ := hx
    have h : IsClopen (j ⁻¹' V) := ⟨hV.preimage j.continuous, V.isOpen.preimage j.continuous⟩
    rintro _ ⟨z, rfl⟩
    exact (h.eq_univ ⟨y, hxd⟩).ge (Set.mem_univ z)
  let q := IsOpenImmersion.lift V.ι c.2.left (hc.trans_eq V.range_ι.symm)
  have hq : q ≫ V.ι = c.2.left := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (q ≫ V.ι) := hq ▸ ‹_›
  let c' : ReductionPoint Y := ⟨c.1, Over.homMk q (by
    change q ≫ V.ι ≫ W.obj.hom = _
    rw [reassoc_of% hq]
    exact Over.w c.2)⟩
  have : IsOpenImmersion c'.2.left := .of_comp q V.ι
  have : IsDomain c'.1.obj := ‹IsDomain c.1.obj›
  exact ringKrullDim_eq_of_isOpenImmersion c'

/-- **Supports of crystals are seen at the smooth open charts** outside them. -/
theorem isSupportedIn_iff_vanishesOn [CharZero k] [IsAlgClosed k]
    {F : (QCoh (schemePrestack W.obj).deRham : SSet.{u + 1}) _⦋0⦌} (Y : W.obj.left.Opens) :
    IsSupportedIn (schemePrestack W.obj) F {b | ¬ Set.range b.2.left ⊆ Y} ↔ VanishesOn Y F := by
  have := W.property.1
  refine ⟨fun h c hs _ hcY => ?_, fun h => (isSupportedIn_iff _ _).2 fun z hs _ _ hav => ?_⟩
  · have : Algebra.FiniteType k ((ofReductionPoint W.obj).obj c).alg := c.1.property
    refine homologyVanishes_of_openCharts_vanish ((range_ofReductionPoint c).trans_subset hcY)
      fun c' hs' hd' _ hcY' n => ?_
    have : Mono c'.2 := Over.mono_of_mono_left c'.2
    have : Mono ((ofReductionPoint W.obj).obj c').pt.2 := mono_comp
      ((algSpec (CommRingCat.of k)).map ((resolvedReductionIso k).inv.app c'.1.obj).op) c'.2
    exact (isSupportedIn_iff _ _).1 h ((ofReductionPoint W.obj).obj c') hs' hd'
      (hasFiniteRationalFibres_of_mono _)
      (avoidsPoints_of_range_subset ((range_ofReductionPoint c').trans_subset hcY')) n
  · have : Algebra.FiniteType k ((schemePrestack W.obj).p.obj z.pt) :=
      Algebra.FiniteType.equiv inferInstance (CommAlgCat.algEquivOfIso
        (eqToIso z.p_pt ≪≫ resolvedReductionOfReduced (k := k) z.alg)).symm
    exact homologyVanishes_of_openCharts_vanish (range_subset_of_avoidsPoints hav)
      fun c hs' _ ho hcY => h c hs' ho hcY

/-- Subobjects of D-modules without sections over an open part have none. -/
theorem dModulesOff_of_mono [CharZero k] {U : W.obj.left.Opens} {M N : DModule W.obj} (i : M ⟶ N)
    [Mono i] (hN : dModulesOff W U N) : dModulesOff W U M :=
  fun V hV hVU => (hN V hV hVU).of_mono ((SmoothCrystals.openSections hV).map i)

variable [CharZero k] [HasDerivedCategory.{w} (DModule W.obj)]
  {E : DerivedCategory (DModule W.obj) ⥤ HoCrystals (schemePrestack W.obj)}
  (hE : IsCrystalComparison W E) {K : DerivedCategory (DModule W.obj)}
  {F : (QCoh (schemePrestack W.obj).deRham : SSet.{u + 1}) _⦋0⦌} (e : E.obj K ≅ hoObj F)
  {U : W.obj.left.Opens}

include hE e

/-- Supports of the cohomology are supports of the crystal. -/
theorem IsCrystalComparison.withCohomology_dModulesOff_iff :
    withCohomology (dModulesOff W U) K ↔
      F ∈ zeroCrystals (schemePrestack W.obj) {a | Set.range a.2.left ⊆ U} :=
  (hE.vanishesOn_iff e U).symm.trans (mem_zeroCrystals_iff_vanishesOn U).symm

/-- **Bounds at charts are bounds of the cohomology** for supports in the part of one dimension. -/
theorem IsCrystalComparison.hasChartBound_iff [IsAlgClosed k] {d : ℕ}
    (hU : (U : Set W.obj.left)ᶜ ⊆ dimensionLocus W.obj d) (hK : withCohomology (dModulesOff W U) K)
    (s : ℤ) : HasChartBound (schemePrestack W.obj) s F ↔ K.IsGE (d - s) := by
  have := W.property.1
  have hF := (hE.vanishesOn_iff e U).2 hK
  have hd : ∀ c : ReductionPoint W.obj, IsDomain c.1.obj → IsOpenImmersion c.2.left →
      ¬ Set.range c.2.left ⊆ U → ringKrullDim c.1.obj = d := fun c _ _ h => by
    obtain ⟨x, hx, hxU⟩ := Set.not_subset.1 h
    exact ringKrullDim_eq_of_mem_dimensionLocus hx (hU hxU)
  refine ⟨fun h => (DerivedCategory.isGE_iff _ _).2 fun i hi => ?_, fun _ b y hy n hn => ?_⟩
  · have := hE.isZero_homology e (n := -i) fun c hs hdom hc => ?_
    · rwa [neg_neg] at this
    by_cases hcU : Set.range c.2.left ⊆ U
    · exact hF c hs hc hcU _
    have : Mono c.2 := Over.mono_of_mono_left c.2
    have : Mono ((ofReductionPoint W.obj).obj c).pt.2 := mono_comp
      ((algSpec (CommRingCat.of k)).map ((resolvedReductionIso k).inv.app c.1.obj).op) c.2
    have : Algebra.Smooth k ((ofReductionPoint W.obj).obj c).alg := hs
    have : IsDomain ((ofReductionPoint W.obj).obj c).alg := hdom
    have hv := h d _ (isSmoothQuasiFiniteChart_dgPoint (z := (ofReductionPoint W.obj).obj c)
      (hasFiniteRationalFibres_of_mono _) (hd c hdom hc hcU)) (-i) (by lia)
    unfold ValueVanishes at hv
    rwa [tupleOf_sectionValue] at hv
  · obtain ⟨z, -, hs, hdom, hfin, hdim, hv⟩ := exists_point_of_chart hy
    refine hv F n (homologyVanishes_of_openCharts (U := ⊤) (fun _ _ => trivial)
      (fun c a hcs hcd hco _ ha m hm => ?_) hfin hdim hn)
    by_cases hcU : Set.range c.2.left ⊆ U
    · exact hF c hcs hco hcU m
    have h : (a : WithBot ℕ∞) = d := ha.symm.trans (hd c hcd hco hcU)
    obtain rfl : a = d := by exact_mod_cast h
    exact (hE.chartsVanish_iff e m).2 ((DerivedCategory.isGE_iff K (a - s)).1 inferInstance _
      (by lia)) c hcs hco

end SatakeTheory

end
