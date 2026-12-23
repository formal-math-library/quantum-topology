/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Dimension
import Canon.Lemmas.LanglandsSatake.Weight.ComponentTopology
import Canon.Lemmas.RingTheory.KrullDimensionMinimal
import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.Correspond
import Canon.Lemmas.SatakeTheory.PinningPart2.LevelRestriction
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.ClopenPart
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.LowestLine
import Canon.Lemmas.SatakeTheory.PinningPart2.ThetaStrata
import Canon.Lemmas.Topology.KrullDimensionCover

/-!
# The line of lowest classes of the image of `IC_μ` along a closed immersion

Along a closed immersion `e` of a lattice ambient, such as a constant graft, the intersection
cohomology of a Schubert variety keeps what the chart of a twisted product needs of its second
factor: in the degree `n - ⟨2ρ, μ⟩` the classes out of `O_n` are a line, which reaches the classes
with supports in the image of the Schubert variety, there are none below, the extensions by `O_n`
on the image have the parity of this degree and those of `O_n` vanish below it.

## Main results

* `SatakeTheory.exists_lowest_class_image`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSatake

namespace SatakeTheory

open MatrixRealisation

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  sectionsAlgebra SheafOfModules.hasExt

/-- A subset of the part of dimension `n` of a smooth scheme has dimension at most `n`. -/
theorem topologicalKrullDim_le_of_subset_dimensionLocus {k : Type u} [Field k] [CharZero k]
    {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] {S : Set Y.left} {n : ℕ}
    (hS : S ⊆ dimensionLocus Y n) : topologicalKrullDim S ≤ n := by
  refine (topologicalKrullDim_mono hS).trans ?_
  refine topologicalKrullDim_le_of_subset_iUnion_range
    (fun V : {V : Y.left.Opens // IsAffineOpen V ∧
      Nonempty (CoordinateSystem k Γ(Y.left, V) (Fin n))} => V.2.1.fromSpec)
    (fun V => V.2.1.fromSpec.isOpenEmbedding) (fun x hx => ?_) fun V => ?_
  · obtain ⟨m, V, hV, hxV, hVa, hc⟩ := exists_coordinateChart (X := Y) (U := ⊤) (x := x) trivial
    obtain rfl : m = n := dimensionLocus_unique (hV hxV).2 hx
    exact Set.mem_iUnion.2 ⟨⟨V, hVa, hc⟩, hVa.range_fromSpec.ge hxV⟩
  · obtain ⟨c⟩ := V.2.2
    have : Algebra.Smooth k Γ(Y.left, V.1) := smooth_sections (k := k) V.2.1
    refine (topologicalKrullDim_subspace_le _ _).trans ?_
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans_le
      (ringKrullDim_le_of_forall_minimalPrimes fun q hq =>
        (c.ringKrullDim_quotient_minimalPrime hq).le)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {a : ℕ} {μ : X →+ ℤ}
  (hμ : P.IsDominant μ)
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
  (hB : ρ.IsIntersectionCohomology P a μ B)
include hG hμ hB

/-- **The line of lowest classes of the image of `IC_μ`**, with what the chart of a twisted product
needs of its second factor. -/
theorem exists_lowest_class_image {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [IsProper Y.hom] (e : ρ.latticeAmbient a k ⟶ Y) [IsClosedImmersion e.left] {m : ℕ}
    (hm : ρ.schubertVariety P a μ ⊆ dimensionLocus (ρ.latticeAmbient a k) m)
    (hreach : ∀ (s : ℕ) (v : Ext.{u} (structureModuleOfDim (ρ.latticeAmbient a k) m) B s),
      (s : ℤ) + μ P.twoRho = m → v ≠ 0 → Reaches
        (isClosed_closure : IsClosed (ρ.schubertVariety P a μ)).isLocallyClosed v
        (structureModuleOfDim (ρ.latticeAmbient a k) m))
    {n : ℕ} (hn : e.left '' ρ.schubertVariety P a μ ⊆ dimensionLocus Y n) :
    ∃ i' : ℕ, (i' : ℤ) + μ P.twoRho = n ∧
      ∃ β : Ext.{u} (structureModuleOfDim Y n) ((pushforwardDModule e).obj B) i',
        (∀ x, ∃ c : k, c • β = x) ∧
        (∀ q < i', Subsingleton
          (Ext.{u} (structureModuleOfDim Y n) ((pushforwardDModule e).obj B) q)) ∧
        Reaches (e.left.isClosedEmbedding.isClosedMap _
          (isClosed_closure : IsClosed (ρ.schubertVariety P a μ))).isLocallyClosed β
          (structureModuleOfDim Y n) ∧
        (∀ q, Odd (q + i') → Subsingleton (Ext.{u}
          ((extendByZero (e.left.isClosedEmbedding.isClosedMap _
            (isClosed_closure : IsClosed (ρ.schubertVariety P a μ))).isLocallyClosed).obj
            ((pushforwardDModule e).obj B)) (structureModuleOfDim Y n) q)) ∧
        ∀ q < i', Subsingleton (Ext.{u}
          ((extendByZero (e.left.isClosedEmbedding.isClosedMap _
            (isClosed_closure : IsClosed (ρ.schubertVariety P a μ))).isLocallyClosed).obj
            (structureModuleOfDim Y n)) (structureModuleOfDim Y n) q) := by
  have := hG.1
  let Z := ρ.schubertVariety P a μ
  have hZ : IsClosed Z := isClosed_closure
  have hD : IsClosed (e.left '' Z) := e.left.isClosedEmbedding.isClosedMap _ hZ
  obtain ⟨s, hs, hbelow, v, hv0, hv⟩ := exists_lowest_ext hG P ρ hμ hB hm
  have hne : (ρ.schubertPoints P a μ).Nonempty := (ρ.schubertPoints_nonempty_iff P).2 hB.1
  obtain ⟨d, hd, hdge⟩ := exists_le_topologicalKrullDim_schubertCell hG P ρ hne hμ
  have hdim : topologicalKrullDim Z ≤ d := topologicalKrullDim_schubertVariety_le hG P ρ hμ hne hd
  have himage : topologicalKrullDim (e.left '' Z) = topologicalKrullDim Z :=
    ((e.left.isClosedEmbedding.isEmbedding.homeomorphImage Z).isHomeomorph.topologicalKrullDim_eq
      _).symm
  have hdn : d ≤ n := by
    have h : (d : WithBot ℕ∞) ≤ n := hdge.trans ((topologicalKrullDim_mono Set.sdiff_subset).trans
      (himage.ge.trans (topologicalKrullDim_le_of_subset_dimensionLocus hn)))
    exact_mod_cast h
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i + m = s + n := ⟨n - d, by omega⟩
  have hsupp : ∀ x, x ∉ Z → IsZero ((SheafOfModules.stalkAb
      (differentialOperatorSheaf (ρ.latticeAmbient a k)) x).obj B) := fun x hx =>
    Semipurity.isZero_stalkAb_of_isZeroOn (V := ⟨Zᶜ, hZ.isOpen_compl⟩)
      (fun W hW => hB.2.2.1 W (hW.trans fun _ hy h =>
        hy ((ρ.closure_schubertCell hG P (N := a) hμ).subset h))) hx
  have hZne : Z.Nonempty := by
    by_contra h
    have h0 : topologicalKrullDim ↥(ρ.schubertCell P a μ) = ⊥ := by
      have : IsEmpty ↥(ρ.schubertCell P a μ) :=
        ⟨fun x => h ⟨x.1, Set.sdiff_subset x.2⟩⟩
      exact topologicalKrullDim_eq_bot_of_isEmpty
    rw [h0] at hdge
    exact (WithBot.coe_ne_bot (le_bot_iff.1 hdge)).elim
  have : IsLocallyNoetherian (ρ.latticeAmbient a k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient a k).hom
  have : CompactSpace (ρ.latticeAmbient a k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient a k).hom
  have : IsNoetherian (ρ.latticeAmbient a k).left := { }
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have : IsNoetherian Y.left := { }
  obtain ⟨β, hβ, hβbelow, hβreach⟩ := exists_class_image_of_subset e hB.2.1 hZne hm hn hsupp hZ
    hi hv hbelow (hreach s v hs hv0) fun r hr =>
      subsingleton_ext_structureModuleOfDim_of_topologicalKrullDim_le hZ.isLocallyClosed hm hdim
        (by omega)
  refine ⟨i, by omega, β, hβ, hβbelow, hβreach, fun q hq => ?_, fun q hq =>
    subsingleton_ext_structureModuleOfDim_of_topologicalKrullDim_le hD.isLocallyClosed hn
      (himage.trans_le hdim) (by omega)⟩
  have := isIso_restrictToClosed hD fun y hy => CupTransfer.isZero_stalkAb_pushforward e
    (fun x hx => Set.mem_image_of_mem e.left hx) hsupp hD hy
  have := subsingleton_ext_image_of_subset e hB.2.1 hZne hm hn hsupp (q := q) fun l hl => by
    refine subsingleton_ext_of_lowest_parity hG P ρ hμ hB hs ?_
    rw [Nat.odd_iff] at hq ⊢
    omega
  refine subsingleton_of_forall_eq 0 fun w => ?_
  have h := congrArg (fun z => (Ext.mk₀ (inv (restrictToClosed
      ((pushforwardDModule e).obj B) hD))).comp z (zero_add q))
    (Subsingleton.elim ((Ext.mk₀ (restrictToClosed ((pushforwardDModule e).obj B) hD)).comp w
      (zero_add q)) 0)
  simp only [Ext.comp_zero] at h
  exact (Ext.mk₀_id_comp w).symm.trans ((congrArg (fun f => (Ext.mk₀ f).comp w (zero_add q))
    (IsIso.inv_hom_id (restrictToClosed ((pushforwardDModule e).obj B) hD)).symm).trans
    ((Ext.mk₀_comp_mk₀_assoc _ _ w).symm.trans h))

end SatakeTheory

end
