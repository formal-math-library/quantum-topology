import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.TopBimoduleTransferClosedRigidity

/-!
# The top cohomology of Hom out of `D_{Y←X}` is `D_{X→Y}` along an immersion

Let `f : X ⟶ Y` be an immersion of smooth schemes over an algebraically closed field of
characteristic zero and `W` the part of `X` of dimension `n` over that of `Y` of dimension `m`.
In an adapted chart both the top cohomology of the homomorphisms out of `D_{Y←X}` and `D_{X→Y}` are
generated from the right by one section with the same annihilator and the same translates, so they
are isomorphic there, and, the automorphisms of `D_{X→Y}` being constants, on all of `W`.

## Main results

* `ClassicalLanglands.SixOperations.exists_immersionChart`
* `ClassicalLanglands.SixOperations.nonempty_isoOn_topBimodule_transferBimodule`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace SatakePackage.ClassicalLanglands.SixOperations

open _root_.ClassicalLanglands

open SatakePackage

attribute [local instance] sectionsAlgebra

open SheafRightQuotient _root_.ClassicalLanglands.SixOperations.SheafRightQuotient RelativeBimodule
  ImmersionChart

/-- The top cohomology of Hom out of a bimodule, as a bimodule, is a sheaf. -/
theorem SheafRightQuotient.isSheaf_topBimodule {X : TopCat.{u}}
    {R R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {T : RelativeBimodule (𝟙 X) R.obj R'.obj}
    {I : SheafOfModules.{u} R ⥤ CochainComplex (SheafOfModules.{u} R) ℤ} {d : ℕ}
    (η : HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) 0 ⟶ I)
    [∀ M, QuasiIso (η.app M)] (hI : ∀ M q, Injective ((I.obj M).X q))
    (h : ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (e : T.carrier.obj (op U))
      (a : Fin d → R.obj.obj (op U)),
      IsPresentedBy T e a ∧ (∀ i i', Commute (a i) (a i')) ∧ IsLocallyRightRegular R a) :
    TopCat.Presheaf.IsSheaf (topBimodule η hI h).carrier.presheaf :=
  ((topFunctor T I d).obj (SheafOfModules.unit R)).isSheaf

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

/-- The irreducible components of an open part of a smooth scheme are open. -/
theorem isOpen_of_mem_irreducibleComponents_toTopCat [Smooth X.hom] (W : X.left.Opens)
    {Z : Set ((Opens.toTopCat X.left.toTopCat).obj W)}
    (hZ : Z ∈ irreducibleComponents ((Opens.toTopCat X.left.toTopCat).obj W)) : IsOpen Z := by
  refine isOpen_of_mem_irreducibleComponents_of_nhds (fun x => ?_) hZ
  let C : Set X.left := irreducibleComponent x.1
  have hC : C ∈ irreducibleComponents X.left := irreducibleComponent_mem_irreducibleComponents _
  exact ⟨W.inclusion' ⁻¹' C,
    (Scheme.isOpen_of_mem_irreducibleComponents_of_smooth X.hom hC).preimage
      W.inclusion'.hom.continuous,
    mem_irreducibleComponent,
    hC.1.isPreirreducible.preimage W.isOpenEmbedding⟩

variable [CharZero k] [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) [IsImmersion f.left]

omit [CharZero k] in
/-- Every point of the part of dimensions `p` lies in an adapted chart with `p.1` coordinates
along `X` and `p.2 - p.1` equations. -/
theorem exists_immersionChart {p : ℕ × ℕ} {x : X.left} (hx : x ∈ dimensionPairLocus f p) :
    ∃ c : ImmersionChart f p.1 (p.2 - p.1), x ∈ c.source := by
  obtain ⟨U, hU, hxU, hle, h⟩ :=
    exists_adapted_affineOpen f le_rfl (subset_coborder ⟨x, rfl⟩ : f.left x ∈ f.left.coborderRange)
  rcases h with hbot | ⟨-, -, r, d, c, hker⟩
  · have hx' : x ∈ f.left ⁻¹ᵁ U := hxU
    rw [hbot] at hx'
    exact hx'.elim
  · let c₀ : ImmersionChart f r d := ⟨U, hU, hle, c, hker⟩
    have hX := c₀.source_le_dimensionLocus (show x ∈ c₀.source from hxU)
    have hY := c₀.target_le_dimensionLocus hxU
    obtain rfl : r = p.1 := by_contra fun h => ((pairwise_disjoint_dimensionLocus X h).le
      (show x ∈ dimensionLocus X r ⊓ dimensionLocus X p.1 from ⟨hX, hx.1⟩)).elim
    have hd : p.1 + d = p.2 := by_contra fun h => ((pairwise_disjoint_dimensionLocus Y h).le
      (show f.left x ∈ dimensionLocus Y (p.1 + d) ⊓ dimensionLocus Y p.2 from ⟨hY, hx.2⟩)).elim
    obtain rfl : d = p.2 - p.1 := by omega
    exact ⟨c₀, hxU⟩

variable {f} in
/-- In an adapted chart the top cohomology of Hom out of `D_{Y←X}` on an open `W` is `D_{X→Y}`. -/
theorem ImmersionChart.nonempty_isoOn_topBimodule {r d : ℕ} (c : ImmersionChart f r d)
    (W : X.left.Opens)
    (hT : IsPresentedBy (transferBimoduleLeft f) c.leftGenerator c.pulledEquations)
    (hreg : IsLocallyRightRegular (differentialOperatorSheaf Y) c.equations)
    {I : SheafOfModules.{u} (restrictSheafRing W
        (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)) ⥤
      CochainComplex (SheafOfModules.{u} (restrictSheafRing W
        (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))) ℤ}
    (η : HomologicalComplex.single _ (ComplexShape.up ℤ) 0 ⟶ I) [∀ M, QuasiIso (η.app M)]
    (hI : ∀ M q, Injective ((I.obj M).X q))
    (h : IsPresentedByPullbacks (transferBimoduleLeft f) W d) :
    Nonempty (IsoOn (topBimodule η hI h.exists_presentation)
      ((rightBimodule f).restrictSheafOpen (id_comp_inclusion' W)) (traceOpen W c.source)) :=
  SheafRightQuotient.nonempty_isoOn_topBimodule (T := transferBimoduleLeft f)
    (T' := rightBimodule f) (b := c.equations) W le_rfl (isSheaf_transferBimodule f)
    (pullbackOperator f c.source) hT c.commute_equations hreg
    c.isRightGeneratedBy_pullbackOperator
    (fun _ hV q _ hy => c.moduleGerm_pullbackOperator_eq_zero_iff hV q hy)
    (fun _ hV s _ hy => by
      obtain ⟨V', hV', hyV', b, hb⟩ := c.exists_isCommonTranslate hV s hy
      exact ⟨V', hV', hyV', b, hb.commute, hb.rightMul_eq, hb.smul_eq⟩)
    η hI h.exists_presentation

/-- The top cohomology of Hom out of `D_{Y←X}` on an open covered by adapted charts. -/
private theorem nonempty_isoOn_topBimodule_of_charts [IsAlgClosed k] {r d : ℕ} (W : X.left.Opens)
    (hW : ∀ {x : X.left}, x ∈ W → ∃ c : ImmersionChart f r d, x ∈ c.source)
    (hpres : ∀ c : ImmersionChart f r d,
      IsPresentedBy (transferBimoduleLeft f) c.leftGenerator c.pulledEquations ∧
        IsLocallyRightRegular (differentialOperatorSheaf Y) c.equations)
    {I : SheafOfModules.{u} (restrictSheafRing W
        (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)) ⥤
      CochainComplex (SheafOfModules.{u} (restrictSheafRing W
        (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))) ℤ}
    (η : HomologicalComplex.single _ (ComplexShape.up ℤ) 0 ⟶ I) [∀ M, QuasiIso (η.app M)]
    (hI : ∀ M q, Injective ((I.obj M).X q))
    (h : IsPresentedByPullbacks (transferBimoduleLeft f) W d) :
    Nonempty (IsoOn (topBimodule η hI h.exists_presentation)
      (((transferBimodule f).overInverseImage (isSheaf_transferBimodule f)).restrictSheafOpen
        (id_comp_inclusion' W)) ⊤) := by
  refine nonempty_isoOn_top_of_local
    (S := (restrictSheafRing W (differentialOperatorSheaf X)).obj)
    (restrictedScalars W) (commute_constantOn_restrictedScalars W)
    (SheafRightQuotient.isSheaf_topBimodule η hI h.exists_presentation) ?_
    (fun Z hZ => isOpen_of_mem_irreducibleComponents_toTopCat W hZ) (fun x => ?_) fun x => ?_
  · exact ((restrictModules W (differentialOperatorSheaf X)).obj
      ⟨(transferBimodule f).carrier, isSheaf_transferBimodule f⟩).isSheaf
  · obtain ⟨c, hx⟩ := hW x.2
    exact ⟨traceOpen W c.source, hx,
      c.nonempty_isoOn_topBimodule W (hpres c).1 (hpres c).2 η hI h⟩
  · obtain ⟨c, hx⟩ := hW x.2
    exact ⟨traceOpen W c.source, hx,
      fun U hU hirr hne a => c.existsUnique_eq_scalar_restrict W hU hirr hne a⟩

/-- **The top cohomology of Hom out of `D_{Y←X}` on a part of dimensions `p` is `D_{X→Y}`**, given
that adapted charts present `D_{Y←X}` by their equations. -/
theorem nonempty_isoOn_topBimodule_transferBimodule [IsAlgClosed k] {p : ℕ × ℕ}
    (hpres : ∀ c : ImmersionChart f p.1 (p.2 - p.1),
      IsPresentedBy (transferBimoduleLeft f) c.leftGenerator c.pulledEquations ∧
        IsLocallyRightRegular (differentialOperatorSheaf Y) c.equations)
    {I : SheafOfModules.{u} (restrictSheafRing (dimensionPairLocus f p)
        (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)) ⥤
      CochainComplex (SheafOfModules.{u} (restrictSheafRing (dimensionPairLocus f p)
        (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))) ℤ}
    (η : HomologicalComplex.single _ (ComplexShape.up ℤ) 0 ⟶ I) [∀ M, QuasiIso (η.app M)]
    (hI : ∀ M q, Injective ((I.obj M).X q))
    (h : IsPresentedByPullbacks (transferBimoduleLeft f) (dimensionPairLocus f p) (p.2 - p.1)) :
    Nonempty (IsoOn (topBimodule η hI h.exists_presentation)
      (((transferBimodule f).overInverseImage (isSheaf_transferBimodule f)).restrictSheafOpen
        (id_comp_inclusion' (dimensionPairLocus f p))) ⊤) :=
  nonempty_isoOn_topBimodule_of_charts f (dimensionPairLocus f p)
    (fun hx => exists_immersionChart f hx) hpres η hI h

end SatakePackage.ClassicalLanglands.SixOperations

end
