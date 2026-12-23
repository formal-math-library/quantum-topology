import Canon.Lemmas.SatakeTheory.ConvolutionNotions.LoopOrbit
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LiftDuality
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.OpenIntermediate

/-!
# Lifts of intermediate extensions to graphs of loops

Over the opens of a cover of the lattices the graphs of loops are a closed subvariety, smooth over
the lattices, and the lift of a module is the direct image of its inverse image. So the graphs over
an irreducible subvariety form an irreducible set, and the lift of the intermediate extension of its
structure sheaf is that of this set. The lifts of the simple modules of the Satake category are
therefore simple, and delta modules near the graphs over an orbit.

## Main results

* `SatakeTheory.isIrreducible_graphLocus_inter_preimage`: the graphs over a subvariety.
* `SatakeTheory.isIntermediateExtensionOfStructure_graphLift`: the lift.
* `SatakeTheory.isIntermediateExtensionOfStructure_graphLift_schubertCell`: the lift of `IC_m`.
* `SatakeTheory.isSimpleDModule_graphLift`: lifts of simple modules are simple.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace DerivedGeometry Opposite
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsSatake LanglandsStatement
open AlgebraicGeometry (LoopGroup)

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient

/-- The zero module is the intermediate extension of the structure sheaf of the empty set. -/
theorem isIntermediateExtensionOfStructure_of_isZero {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsZero M) {Y : Set X.left}
    (hY : Y = ∅) : IsIntermediateExtensionOfStructure X Y M := by
  subst hY
  refine isIntermediateExtensionOfStructure_iff.2 ⟨isHolonomicDModule_of_isZero hM, fun V _ => ?_,
    fun _ _ _ => ⟨fun f => hM.eq_of_tgt _ _, fun f => hM.eq_of_src _ _⟩, fun _ h => h.elim⟩
  have h (s : dSections M V) : s = 0 := congr(($((IsZero.iff_id_eq_zero M).1 hM)).val.app (op V) s)
  exact ⟨fun s t => (h s).trans (h t).symm⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H)

section Subvariety

variable {M N : ℕ} {S : Set (ρ.latticeAmbient (M + N) k).left} (hS : IsLocallyClosed S)
  (hSN : S ⊆ closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))

include hG P hS hSN

/-- **The graphs over an irreducible subvariety form an irreducible set.** -/
theorem isIrreducible_graphLocus_inter_preimage (hirr : IsIrreducible S) :
    IsIrreducible ((graphLocus ρ M (M + N) : Set (graphAmbient ρ M (M + N)).left) ∩
      (graphLattice ρ M (M + N)).left ⁻¹' S) := by
  have : Algebra.Smooth k H := hG.1
  let q := (graphLattice ρ M (M + N)).left
  let Z := (graphLocus ρ M (M + N) : Set (graphAmbient ρ M (M + N)).left) ∩ q ⁻¹' S
  have : JacobsonSpace (ρ.latticeAmbient (M + N) k).left :=
    LocallyOfFiniteType.jacobsonSpace (ρ.latticeAmbient (M + N) k).hom
  have : JacobsonSpace (graphAmbient ρ M (M + N)).left :=
    LocallyOfFiniteType.jacobsonSpace (graphAmbient ρ M (M + N)).hom
  have hpt {T : Set (ρ.latticeAmbient (M + N) k).left} (hT : IsOpen T) (h : (S ∩ T).Nonempty) :
      ∃ g, ρ.IsBounded N g ∧ ρ.loopClosedPoint (M + N) g ∈ S ∩ T := by
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints h (hS.inter hT.isLocallyClosed)
    obtain ⟨g, hg, rfl⟩ := (closure_boundedPoints_inter_closedPoints hG P ρ (L := M + N) (N := N)
      (by omega)).subset ⟨hSN hy.1, hyc⟩
    exact ⟨g, hg, hy⟩
  have hopen {O : Set (graphAmbient ρ M (M + N)).left} (hO : IsOpen O) (h : (Z ∩ O).Nonempty) :
      ∃ T, IsOpen T ∧ (S ∩ T).Nonempty ∧ S ∩ T ⊆ q '' (Z ∩ O) := by
    choose U Y i hgU hic hid hrange hover using
      fun g : {g : LoopGroup k H k // ρ.IsBounded N g} => exists_graphChart hG P ρ M N g.2
    obtain ⟨x, ⟨hxE, hxS⟩, hxO⟩ := h
    obtain ⟨g, hg⟩ := Opens.mem_iSup.1 (closure_boundedPoints_subset hG P ρ (S := ⨆ g, U g)
      (fun g hg => Opens.mem_iSup.2 ⟨⟨g, hg⟩, hgU ⟨g, hg⟩⟩) (hSN hxS))
    obtain ⟨z, hz⟩ := hrange g ⟨x, hg⟩ ((coe_graphLocus ρ M N).subset hxE)
    let r : (Y g).obj.left ⟶ (graphAmbient ρ M (M + N)).left := toSchemeHom (i g) ≫ (q ⁻¹ᵁ U g).ι
    have hr : Smooth (toSchemeHom (i g) ≫ (q ⁻¹ᵁ U g).ι ≫ q) := (hid g).smooth
    have hrz : r z = x := congrArg (q ⁻¹ᵁ U g).ι hz
    refine ⟨_, (toSchemeHom (i g) ≫ (q ⁻¹ᵁ U g).ι ≫ q).isOpenMap _
      (hO.preimage r.continuous), ⟨q x, hxS, z, (congrArg (· ∈ O) hrz).mpr hxO, congrArg q hrz⟩, ?_⟩
    · rintro _ ⟨hwS, w, hw, rfl⟩
      exact ⟨r w, ⟨⟨(coe_graphLocus ρ M N).ge (hover g w (hSN hwS)), hwS⟩, hw⟩, rfl⟩
  have horb {g} (hg : ρ.IsBounded N g) {O : Set (graphAmbient ρ M (M + N)).left} (hO : IsOpen O)
      (h : ρ.loopClosedPoint (M + N) g ∈ q '' (Z ∩ O)) :
      ((loopOrbit ρ M hg).left ⁻¹' O).Nonempty := by
    have hgc := ((closure_boundedPoints_inter_closedPoints hG P ρ (L := M + N) (N := N)
      (by omega)).ge ⟨g, hg, rfl⟩).2
    obtain ⟨x, ⟨hxZ, hxO⟩, hx⟩ := h
    obtain ⟨y, ⟨⟨hyZ, hyO⟩, hy⟩, hyc⟩ := nonempty_inter_closedPoints
      (Z := Z ∩ O ∩ q ⁻¹' {ρ.loopClosedPoint (M + N) g}) ⟨x, ⟨hxZ, hxO⟩, hx⟩
      ((((graphLocus ρ M (M + N)).isClosed.isLocallyClosed.inter (hS.preimage q.continuous)).inter
        hO.isLocallyClosed).inter (IsClosed.preimage q.continuous hgc).isLocallyClosed)
    obtain ⟨w, rfl⟩ := mem_range_loopOrbit ρ M hG P hg ((coe_graphLocus ρ M N).subset hyZ.1) hyc hy
    exact ⟨w, hyO⟩
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := JetAlgebra.isDomain_of_smooth k H (2 * M)
  have hJ : IrreducibleSpace (affineJetScheme k H (2 * M)).left :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (JetAlgebra k H (2 * M))))
  have hmem {g} (hg : ρ.IsBounded N g) (hgS : ρ.loopClosedPoint (M + N) g ∈ S)
      (w : (affineJetScheme k H (2 * M)).left) : (loopOrbit ρ M hg).left w ∈ Z := by
    refine ⟨(coe_graphLocus ρ M N).ge (loopOrbit_mem_loopGraphLocus ρ M hg w), ?_⟩
    refine (congrArg (· ∈ S) ?_).mpr hgS
    exact (congrArg (fun f => f.left w) (loopOrbit_graphLattice ρ M hg)).trans
      (toBaseOver_comp_apply _ w)
  refine ⟨?_, fun O₁ O₂ h₁ h₂ hZ₁ hZ₂ => ?_⟩
  · obtain ⟨g, hg, hgS⟩ := hpt isOpen_univ (hirr.nonempty.mono fun _ h => ⟨h, trivial⟩)
    obtain ⟨w⟩ := hJ.toNonempty
    exact ⟨_, hmem hg hgS.1 w⟩
  · obtain ⟨T₁, hT₁, hn₁, hs₁⟩ := hopen h₁ hZ₁
    obtain ⟨T₂, hT₂, hn₂, hs₂⟩ := hopen h₂ hZ₂
    obtain ⟨g, hg, hgS, hg₁, hg₂⟩ := hpt (hT₁.inter hT₂) (hirr.2 _ _ hT₁ hT₂ hn₁ hn₂)
    have hc := (loopOrbit ρ M hg).left.continuous
    obtain ⟨w, hw₁, hw₂⟩ := nonempty_preirreducible_inter (h₁.preimage hc) (h₂.preimage hc)
      (horb hg h₁ (hs₁ ⟨hgS, hg₁⟩)) (horb hg h₂ (hs₂ ⟨hgS, hg₂⟩))
    exact ⟨_, hmem hg hgS w, hw₁, hw₂⟩

/-- **The lift of an intermediate extension is one**, of the graphs over the subvariety. -/
theorem isIntermediateExtensionOfStructure_graphLift
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k))}
    (hA0 : levelModules ρ M N A)
    (hA : IsIntermediateExtensionOfStructure (ρ.latticeAmbient (M + N) k) S A) :
    IsIntermediateExtensionOfStructure (graphAmbient ρ M (M + N))
      (graphLocus ρ M (M + N) ∩ (graphLattice ρ M (M + N)).left ⁻¹' S)
      ((graphLift ρ M (M + N)).obj A) := by
  have := smooth_graphAmbient ρ M (M + N)
  refine isIntermediateExtensionOfStructure_of_forall_exists
    (isHolonomicDModule_graphLift ρ (isHolonomic_of_isIntermediateExtension hA)) fun x => ?_
  have hchart := fun g : {g : LoopGroup k H k // ρ.IsBounded N g} =>
    exists_graphChart hG P ρ M N g.2
  choose U Y i hgU hic hid hrange hover using hchart
  let q := (graphLattice ρ M (M + N)).left
  let W : (ρ.latticeAmbient (M + N) k).left.Opens :=
    ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩
  by_cases hxW : q x ∈ W
  · let V := q ⁻¹ᵁ W
    let j : Over.mk (V.ι ≫ (graphAmbient ρ M (M + N)).hom) ⟶ graphAmbient ρ M (M + N) :=
      Over.homMk V.ι rfl
    have hj : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion V.ι)
    have : Smooth (Over.mk (V.ι ≫ (graphAmbient ρ M (M + N)).hom)).hom :=
      inferInstanceAs (Smooth (V.ι ≫ _))
    refine ⟨_, j, hj, V.opensRange_ι.ge hxW, isIntermediateExtensionOfStructure_of_isZero
      (isZero_restrictDModules_obj j (isZeroOn_graphLift_compl ρ A) V.opensRange_ι.le) ?_⟩
    exact Set.eq_empty_of_forall_notMem fun y hy => y.2 (hSN hy.2)
  obtain ⟨g, hg⟩ := Opens.mem_iSup.1 (closure_boundedPoints_subset hG P ρ (S := ⨆ g, U g)
    (fun g hg => Opens.mem_iSup.2 ⟨⟨g, hg⟩, hgU ⟨g, hg⟩⟩) (not_not.1 hxW))
  let Z := graphVariety ρ M (M + N)
  let Vg : Z.obj.left.Opens := q ⁻¹ᵁ U g
  let j := openInclusion Z Vg
  have hj : IsOpenImmersion j.hom.left := inferInstanceAs (IsOpenImmersion Vg.ι)
  refine ⟨_, j.hom, hj, ⟨⟨x, hg⟩, rfl⟩, ?_⟩
  let p := (i g ≫ j).hom ≫ graphLattice ρ M (M + N)
  have : IsClosedImmersion (toSchemeHom (i g)) := hic g
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * M)) p.left := by
    change SmoothOfRelativeDimension _ ((toSchemeHom (i g) ≫ _) ≫ _)
    rw [Category.assoc]
    exact hid g
  have hZ : smoothSeparated k (graphAmbient ρ M (M + N)) := Z.property
  have hB : smoothSeparated k (ρ.latticeAmbient (M + N) k) := (ambientVariety ρ (M + N)).property
  let i' : Y g ⟶ restrictOpen ⟨graphAmbient ρ M (M + N), hZ⟩ Vg := i g
  have : IsClosedImmersion (toSchemeHom i') := hic g
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * M))
      ((i' ≫ openInclusion ⟨graphAmbient ρ M (M + N), hZ⟩ Vg).hom ≫
        graphLattice ρ M (M + N)).left :=
    ‹SmoothOfRelativeDimension (jetsDimension k H (2 * M)) p.left›
  obtain ⟨e⟩ := nonempty_restrict_graphLift_iso ρ M (M + N) hZ hB W
    (isHolonomic_of_isIntermediateExtension hA) hA0.2 Vg i'
    (fun y hy => hrange g y ((coe_graphLocus ρ M N).subset hy)) fun y hy => by
      by_contra h
      exact hy ((coe_graphLocus ρ M N).ge (hover g y (not_not.1 h)))
  refine IsIntermediateExtensionOfStructure.of_iso ?_ e.symm
  have hset : j.hom.left ⁻¹' ((graphLocus ρ M (M + N) : Set (graphAmbient ρ M (M + N)).left) ∩
      q ⁻¹' S) = (i g).hom.left '' (p.left ⁻¹' S) := by
    ext y
    refine ⟨fun hy => ?_, ?_⟩
    · obtain ⟨z, rfl⟩ := hrange g y ((coe_graphLocus ρ M N).subset hy.1)
      exact ⟨z, hy.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(coe_graphLocus ρ M N).ge (hover g z (hSN hz)), hz⟩
  have := (Y g).property.1
  have := (restrictOpen Z Vg).property.1
  have : IsClosedImmersion (i g).hom.left := hic g
  have := hB.2.2
  have := LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient (M + N) k).hom
  have : CompactSpace (ρ.latticeAmbient (M + N) k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient (M + N) k).hom
  have : IsNoetherian (ρ.latticeAmbient (M + N) k).left := { }
  have : QuasiCompact p.left := by
    have : QuasiCompact (p.left ≫ (ρ.latticeAmbient (M + N) k).hom) := by
      rw [Over.w]
      exact (Y g).property.2.2
    have : IsSeparated (ρ.latticeAmbient (M + N) k).hom := hB.2.1
    exact QuasiCompact.of_comp _ (ρ.latticeAmbient (M + N) k).hom
  have : Smooth p.left := SmoothOfRelativeDimension.smooth (jetsDimension k H (2 * M)) _
  have h := (hA.transferPullback p).pushforwardDModule (i g).hom (hS.preimage p.left.continuous)
  rw [← hset] at h
  exact h

end Subvariety

variable {P ρ} {a b : ℕ} (hab : a ≤ b)
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  (hA : windowModules ρ P a b A)

include hG hab hA

/-- **The lift of `IC_m` is the intermediate extension of the graphs over the orbit of `m`**, an
irreducible set. -/
theorem isIntermediateExtensionOfStructure_graphLift_schubertCell {m : X →+ ℤ}
    (hm : P.IsDominant m) (hI : ρ.IsIntersectionCohomology P b m A) :
    IsIntermediateExtensionOfStructure (graphAmbient ρ a b)
        (graphLocus ρ a b ∩ (graphLattice ρ a b).left ⁻¹' ρ.schubertCell P b m)
        ((graphLift ρ a b).obj A) ∧
      IsIrreducible ((graphLocus ρ a b : Set (graphAmbient ρ a b).left) ∩
        (graphLattice ρ a b).left ⁻¹' ρ.schubertCell P b m) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hc := ρ.isLocallyClosed_schubertCell P (N := a + N) m
  have hi := ρ.isIrreducible_schubertCell hG P hm hI.1
  have h0 := levelModules_of_windowModules hA
  have hN := hI.2.subset_of_isZeroOn hc hi isClosed_closure h0.2
  exact ⟨isIntermediateExtensionOfStructure_graphLift hG P ρ hc hN h0 hI.2,
    isIrreducible_graphLocus_inter_preimage hG P ρ hc hN hi⟩

/-- **The lifts of simple modules are simple.** -/
theorem isSimpleDModule_graphLift (hS : IsSimpleDModule A) :
    IsSimpleDModule ((graphLift ρ a b).obj A) := by
  have := smooth_graphAmbient ρ a b
  obtain ⟨m, hm, hI⟩ := ρ.exists_isIntersectionCohomology_of_mono hG P (𝟙 A) hA.1 hS
  obtain ⟨h, hi⟩ := isIntermediateExtensionOfStructure_graphLift_schubertCell hG hab hA hm hI
  exact h.isSimpleDModule ((graphLocus ρ a b).isClosed.isLocallyClosed.inter
    ((ρ.isLocallyClosed_schubertCell P m).preimage (graphLattice ρ a b).left.continuous)) hi

end SatakeTheory

end
