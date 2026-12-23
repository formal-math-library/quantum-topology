import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.SliceSplitting
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.BoundaryBound
import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.AffineSplitting
import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.NilpotentFieldsSimple

/-!
# Self-extensions of `IC_ν` split

The chart at `t^ν` meets the closure of the cell of `ν` in the coordinate subspace `σ = 0` along
which the fields of the cell group act nilpotently on equivariant modules. So on this chart an
extension of `IC_ν` by itself in the Satake category splits, and then it splits, as a self
extension of a simple module that lives there is seen on the chart.

## Main results

* `LanglandsSatake.exists_retraction_of_selfExtension`: the case `l = m` of the hypothesis of
  `MatrixRealisation.isSumOfIntersectionCohomologyAtLevels_of_extensions`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands Semipurity SatakePackage.Semipurity Opposite TopologicalSpace
  Topology LanglandsStatement LanglandsStatement.MatrixRealisation
  SatakePackage.LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  sectionsAlgebra operatorsRing

/-- An extension of modules that vanish on an open vanishes there. -/
theorem isZeroOn_of_shortExact {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))} (hS : S.ShortExact)
    {W : X.left.Opens} (h₁ : IsZeroOn S.X₁ W) (h₃ : IsZeroOn S.X₃ W) : IsZeroOn S.X₂ W :=
  fun V hV => by
    have := h₁ V hV
    have := h₃ V hV
    refine subsingleton_of_forall_eq 0 fun s => ?_
    obtain ⟨a, rfl⟩ := (exact_sections_of_shortExact hS V s).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim a 0, map_zero]

section Sections

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ N) (U : X.left.Opens)

/-- A map on sections. -/
def sectionsFun : sectionsModule X M U → sectionsModule X N U :=
  f.val.app (op U)

/-- A map on sections is additive. -/
theorem sectionsFun_add (x y : sectionsModule X M U) :
    sectionsFun f U (x + y) = sectionsFun f U x + sectionsFun f U y :=
  (f.val.app (op U)).hom.map_add x y

/-- A map on sections is linear over the operators. -/
theorem sectionsFun_smul (P : differentialOperatorsOn X U) (x : sectionsModule X M U) :
    sectionsFun f U (P • x) = P • sectionsFun f U x :=
  (f.val.app (op U)).hom.map_smul P x

end Sections

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {ν : X →+ ℤ}

include hG in
/-- **Self-extensions of `IC_ν` in the Satake category split.** -/
theorem exists_retraction_of_selfExtension (hν : P.IsDominant ν)
    {A M B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    {i : A ⟶ M} {q : M ⟶ B} {w : i ≫ q = 0} (hS : (ShortComplex.mk i q w).ShortExact)
    (hM : ρ.IsSatakeModule P N M) (hA : ρ.IsIntersectionCohomology P N ν A)
    (hB : ρ.IsIntersectionCohomology P N ν B) : ∃ r, i ≫ r = 𝟙 A := by
  have : Algebra.Smooth k H := hG.1
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : QuasiSeparatedSpace (ρ.latticeAmbient N k).left :=
    quasiSeparatedSpace_of_quasiSeparated (ρ.latticeAmbient N k).hom
  obtain ⟨j⟩ := IsIntersectionCohomology.nonempty_iso hG P ρ hν hB hA
  let T : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))) :=
    ShortComplex.mk i (q ≫ j.hom) (by rw [← Category.assoc, w, zero_comp])
  let T₀ := ShortComplex.mk i q w
  have hMq := hM.1.isQuasicoherent
  have hS' : T.ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := T₀) (S₂ := T) (Iso.refl _) (Iso.refl _) j
      (by simp [T, T₀]) (by simp [T, T₀])) hS
  let F := fun j => (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some
  have hb := hA.1
  refine (exists_slice_cellFields F ν N hG hν hb).elim fun d h => h.elim fun p h => h.elim
    fun e h => h.elim fun v h => ?_
  obtain ⟨hd, horigin, hvσ, hvz, hvz', hbr, hnil, htan⟩ := h
  have hU := isAffineOpen_cellOpen F ν N
  have hxU := loopClosedPoint_mem_cellOpen F ν hb
  have hx₀ : ρ.loopClosedPoint N (P.loopPoint ν) ∈ ρ.schubertCell P N ν :=
    ((ρ.schubertCell_inter_closedPoints hG P hν).superset ⟨_, ⟨hb, 1, by simp⟩, rfl⟩).1
  have hirr := ρ.isIrreducible_schubertCell hG P hν hb
  have hdimν : topologicalKrullDim ↥(closure (ρ.schubertCell P N ν)) ≤ (d : ℕ) := by
    rw [ρ.closure_schubertCell hG P hν]
    exact ρ.topologicalKrullDim_schubertVariety_le hG P hν
      ((ρ.schubertPoints_nonempty_iff P).2 hb) hd
  have hout : ∀ l, ∀ x ∈ (ρ.latticeAmbient N k).left.basicOpen (e (MvPolynomial.X (Sum.inr l))),
      x ∉ closure (ρ.schubertCell P N ν) := fun l x hx hxc =>
    (mem_closure_iff_of_slice hU e hvσ hvz hvz'
      (htan _ (ρ.preimage_ambientAction_schubertCell hG P hν)) hxU hx₀ horigin hirr hdimν
      ((ρ.latticeAmbient N k).left.basicOpen_le _ hx)).1 hxc l hx
  obtain ⟨hAq, hAsimple⟩ := IsIntersectionCohomology.isSimpleDModule hG P ρ hν hA
  have : Simple (⟨A, hAq⟩ : DModule (ρ.latticeAmbient N k)) := hAsimple
  have hne : ∀ W : (ρ.latticeAmbient N k).left.Opens,
      ρ.loopClosedPoint N (P.loopPoint ν) ∈ W → ¬ IsZeroOn A W := fun W hW h0 =>
    hA.2.subset_of_isZeroOn (ρ.isLocallyClosed_schubertCell P ν) hirr W.isOpen.isClosed_compl
      (fun V hV => h0 V fun y hy => not_not.1 (hV hy)) hx₀ hW
  have := nontrivial_sectionsModule_of_not_isZeroOn hAq hne hU hxU
  obtain ⟨a, ha⟩ := exists_ne (0 : sectionsModule (ρ.latticeAmbient N k) A (cellOpen F ν N))
  have hUc := fun (V : (ρ.latticeAmbient N k).left.Opens) (hV : IsAffineOpen V) =>
    isCompact_inf_of_smooth hV (cellOpen F ν N)
  have hA0 := hA.2.isZeroOn
  have hM0 : IsZeroOn M ⟨(closure (ρ.schubertCell P N ν))ᶜ, isClosed_closure.isOpen_compl⟩ :=
    isZeroOn_of_shortExact hS' hA0 hA0
  have : Epi (q ≫ j.hom) := hS'.epi_g
  have hσ {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
      (hB : isQuasicoherentDModule _ B)
      (hB0 : IsZeroOn B ⟨(closure (ρ.schubertCell P N ν))ᶜ, isClosed_closure.isOpen_compl⟩)
      (l : Fin p) (m : sectionsModule (ρ.latticeAmbient N k) B (cellOpen F ν N)) :
      ∃ n : ℕ, mulOn _ _ (e (MvPolynomial.X (Sum.inr l)) ^ n) • m = 0 :=
    ClassicalLanglands.exists_pow_smul_eq_zero hB hU _ m ((hB0 _ (hout l)).elim _ 0)
  refine (exists_rightInverse_of_slice (k := k)
    (D := differentialOperatorsOn (ρ.latticeAmbient N k) (cellOpen F ν N))
    (A := sectionsModule (ρ.latticeAmbient N k) A (cellOpen F ν N))
    (E := sectionsModule (ρ.latticeAmbient N k) M (cellOpen F ν N))
    (differentialFrameOn _ hU (sliceCoordinates e)) (coe_differentialFrameOn_coeff _ hU _)
    (fun c => functionOperators_algebraMap (U := cellOpen F ν N) c)
    (x := fun i => e (MvPolynomial.X i)) (adjoin_slice_eq_top e)
    (w := fun i => (sliceField e hU i).1) (fun _ => rfl) (sliceField_mul_mulOn e hU)
    (sliceField_commute e hU) (vectorFieldDerivation_sliceField_coord e hU)
    (IsSimpleDModule.isSimpleModule_sectionsModule hU ⟨hAq, hAsimple⟩ hUc)
    (span_killed_eq_top e hvz hvz' hbr
      (hnil A hAq (IsIntersectionCohomology.isInvariantAlong hG P ρ hν hA)))
    (fun t ht a => sliceField_smul_eq_zero e hU hvσ hvz hvz' ht a) (hσ hAq hA0)
    (span_killed_eq_top e hvz hvz' hbr (hnil M hMq hM.2.2))
    (fun t ht a => sliceField_smul_eq_zero e hU hvσ hvz hvz' ht a) (hσ hMq hM0)
    (q := sectionsFun (q ≫ j.hom) _) (sectionsFun_add _ _)
    (sectionsFun_smul _ _) (app_surjective_of_epi hU _ hMq hAq)).elim
    fun φ hφ => exists_retraction_of_sections (A := ⟨A, hAq⟩) (E := ⟨M, hMq⟩) hU ha hS' φ hφ

end SatakePackage.LanglandsSatake
