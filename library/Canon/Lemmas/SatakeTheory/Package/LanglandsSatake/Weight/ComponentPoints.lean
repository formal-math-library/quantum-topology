import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Iso
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.CriticalDegree
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExactCodimension
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.ComponentTopology
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellDimension
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellIntersectionCohomology

/-!
# Classes of the components of intersections of orbits in the open stratum

Every component of `S_l ∩ Gr^{≤m}` has dimension `⟨ρ, l + m⟩`, more than any stratum of the
boundary, so its generic point in the lattice ambient lies in `S_l ∩ Gr^m`, where `IC_m` is a
delta module of codimension `n - ⟨2ρ, m⟩`. So each component gives a class of its extensions by
`O` in the critical degree.

## Main results

* `LanglandsSatake.exists_finset_points_card_irreducibleComponents_le`: the generic points.
* `LanglandsSatake.card_irreducibleComponents_le_finrank_ext`: the classes.
-/

noncomputable section

universe u v w

open CategoryTheory Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  Semipurity TopologicalSpace Topology

namespace SatakePackage.LanglandsSatake

open SatakePackage

/-- Components of a space embedded as the closed points of a locally closed subset have their
generic points in it, no two in common. -/
theorem exists_generic_of_isEmbedding {T : Type v} {α : Type w} [TopologicalSpace T]
    [TopologicalSpace α] [QuasiSober α] {f : T → α} (hf : IsEmbedding f)
    {A : Set α} (hA : IsLocallyClosed A) (hsub : Set.range f ⊆ A) :
    ∃ η : irreducibleComponents T → α, Function.Injective η ∧
      ∀ C, η C ∈ A ∧ topologicalKrullDim (C : Set T) ≤ topologicalKrullDim
          ↥(A ∩ closure {η C}) := by
  have hi : ∀ C : irreducibleComponents T, IsIrreducible (closure (f '' (C : Set T))) := fun C =>
    (C.2.1.image f hf.continuous.continuousOn).closure
  have hgen : ∀ C, closure ({(hi C).genericPoint} : Set α) = closure (f '' (C : Set T)) := fun C =>
    ((hi C).isGenericPoint_genericPoint isClosed_closure).def
  refine ⟨fun C => (hi C).genericPoint, fun C C' h => ?_, fun C => ⟨?_, ?_⟩⟩
  · have h' : closure (f '' (C : Set T)) = closure (f '' (C' : Set T)) := by
      rw [← hgen C, ← hgen C', show (hi C).genericPoint = (hi C').genericPoint from h]
    have := congrArg (f ⁻¹' ·) h'
    simp only [← hf.isInducing.closure_eq_preimage_closure_image,
      (isClosed_of_mem_irreducibleComponents _ C.2).closure_eq,
      (isClosed_of_mem_irreducibleComponents _ C'.2).closure_eq] at this
    exact Subtype.ext this
  · obtain ⟨x, hx⟩ := C.2.1.nonempty
    refine coborder_inter_closure.subset ⟨?_, ?_⟩
    · exact (specializes_iff_mem_closure.2
        ((hgen C).superset (subset_closure ⟨x, hx, rfl⟩))).mem_open
        hA.isOpen_coborder (subset_coborder (hsub ⟨x, rfl⟩))
    · exact closure_mono ((Set.image_subset_range _ _).trans hsub)
        ((hgen C).subset (subset_closure rfl))
  · rw [IsHomeomorph.topologicalKrullDim_eq _ (hf.homeomorphImage (C : Set T)).isHomeomorph]
    exact (IsEmbedding.inclusion (show f '' (C : Set T) ⊆ A ∩ closure {(hi C).genericPoint} from
      fun y hy => ⟨hsub (Set.image_subset_range _ _ hy), (hgen C).superset (subset_closure hy)⟩)
      ).isInducing.topologicalKrullDim_le

/-- A part of top dimension through a point of a smaller locally closed piece fits into it. -/
theorem topologicalKrullDim_closure_inter_le {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] {η : X} {P : Set X}
    (hP : IsLocallyClosed P) (hη : η ∈ P) (A : Set X) :
    topologicalKrullDim ↥(A ∩ closure {η}) ≤ topologicalKrullDim ↥(P ∩ closure {η}) := by
  refine (IsEmbedding.inclusion (Set.inter_subset_right : A ∩ closure {η} ⊆ _)).isInducing
    |>.topologicalKrullDim_le.trans ((topologicalKrullDim_le_inter_of_isOpen f isClosed_closure
      isIrreducible_singleton.closure hP.isOpen_coborder
      ⟨η, subset_closure rfl, subset_coborder hη⟩).trans ?_)
  exact (IsEmbedding.inclusion (show closure {η} ∩ coborder P ⊆ P ∩ closure {η} from fun y hy =>
    ⟨coborder_inter_closure.subset
      ⟨hy.2, closure_mono (Set.singleton_subset_iff.2 hη) hy.1⟩, hy.1⟩)).isInducing
      |>.topologicalKrullDim_le

open MatrixRealisation SatakePackage.LanglandsStatement.MatrixRealisation

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {m : X →+ ℤ}

include hG in
/-- **The generic points of the components of `S_l ∩ Gr^{≤m}`** lie in `S_l ∩ Gr^m` and span
subsets of dimension `⟨ρ, l + m⟩` there. -/
theorem exists_finset_points_card_irreducibleComponents_le (hm : P.IsDominant m)
    (hne : (ρ.schubertPoints P N m).Nonempty) (l : X →+ ℤ) {e : ℕ}
    (he : (2 * e : ℤ) = (l + m) P.twoRho) :
    ∃ t : Finset (ρ.latticeAmbient N k).left,
      (∀ η ∈ t, η ∈ ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N m ∧
        (e : WithBot ℕ∞) ≤ topologicalKrullDim
          ↥(ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N m ∩ closure {η})) ∧
      Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) ≤
        t.card := by
  classical
  by_cases hl : P.grassmannianPoint l ∈ closure (P.arcOrbit m)
  swap
  · have : IsEmpty ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)) := Set.isEmpty_coe_sort.2
      (Set.not_nonempty_iff_eq_empty.1 fun h =>
        hl ((P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm).1.1 h))
    have : IsEmpty (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) :=
      ⟨fun C => C.2.1.nonempty.elim fun x _ => isEmptyElim x⟩
    exact ⟨∅, by simp, by simp⟩
  obtain ⟨d, hd, hcomp⟩ := (P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm).2 hl
  obtain rfl : d = e := by omega
  have := finite_irreducibleComponents_semiInfiniteOrbit_inter hG P ρ hne l
  have := Fintype.ofFinite (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)))
  obtain ⟨f, hf, hr⟩ := exists_isEmbedding_semiInfiniteOrbit_inter hG P ρ hne l
  have hS := ρ.isLocallyClosed_semiInfiniteCell P N l
  obtain ⟨η, hinj, hη⟩ := exists_generic_of_isEmbedding hf
    (hS.inter (isClosed_closure : IsClosed (ρ.schubertVariety P N m)).isLocallyClosed)
    (hr.subset.trans Set.inter_subset_left)
  obtain ⟨s, hs, hcov⟩ := ρ.exists_finset_schubertVariety_eq hG P hm hne
  refine ⟨Finset.univ.image η, fun x hx => ?_, ?_⟩
  swap
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_eq_fintype_card]
  obtain ⟨C, -, rfl⟩ := Finset.mem_image.1 hx
  have hle : (d : WithBot ℕ∞) ≤
      topologicalKrullDim ↥(ρ.semiInfiniteCell P N l ∩ ρ.schubertVariety P N m ∩ closure {η C}) :=
          by
    refine le_trans ?_ (hη C).2
    rw [← hcomp C.1 C.2, pointsDimension]
    exact (IsHomeomorph.topologicalKrullDim_eq _
      (IsEmbedding.subtypeVal.homeomorphImage C.1).isHomeomorph).ge
  obtain ⟨ν, hν, hην⟩ := Set.mem_iUnion₂.1 (hcov.subset (hη C).1.2)
  obtain ⟨hνdom, hνle⟩ := (hs ν).1 hν
  have hP := ρ.isLocallyClosed_semiInfiniteCell_inter_schubertCell P (N := N) l ν
  have hbound := hle.trans (topologicalKrullDim_closure_inter_le (ρ.latticeAmbient N k).hom hP
    ⟨(hη C).1.1, hην⟩ _)
  obtain rfl : ν = m := by
    by_contra hνm
    obtain ⟨e', he', -⟩ := (P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hνdom).2
      (ρ.grassmannianPoint_mem_of_stratum_nonempty hG P hνdom ⟨_, (hη C).1.1, hην⟩)
    obtain ⟨n, hn, hn'⟩ := P.exists_twoRho_eq_two_mul hG hνle
    have hn0 : n ≠ 0 := fun h0 => hνm (sub_eq_zero.1 (hn' h0)).symm
    rw [AddMonoidHom.sub_apply] at hn
    rw [AddMonoidHom.add_apply] at hd he'
    have hle' : d ≤ e' := by
      exact_mod_cast hbound.trans ((IsEmbedding.inclusion Set.inter_subset_left).isInducing
        |>.topologicalKrullDim_le.trans
          (ρ.topologicalKrullDim_semiInfiniteCell_inter_schubertCell_le hG P hνdom he'.ge))
    omega
  exact ⟨⟨(hη C).1.1, hην⟩, hbound⟩

include hG in
/-- **Each component of `S_l ∩ Gr^{≤m}` gives a class of `IC_m` on `S_l ∩ Gr^m` in the critical
degree.** -/
theorem card_irreducibleComponents_le_finrank_ext
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hm : P.IsDominant m) (hA : ρ.IsIntersectionCohomology P N m A) (l : X →+ ℤ) {n₀ q : ℕ}
    (hn₀ : ρ.schubertCell P N m ⊆ dimensionLocus (ρ.latticeAmbient N k) n₀)
    (hq : (q : ℤ) = n₀ - l P.twoRho)
    (hZ : IsLocallyClosed (ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N m)) :
    Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) ≤
      Module.finrank k (Ext.{u} ((extendByZero hZ).obj A)
        (structureModule (ρ.latticeAmbient N k)) q) := zeta% reduceProj% clean% by
  have hne := (ρ.schubertPoints_nonempty_iff P).2 hA.1
  have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : IsNoetherian (ρ.latticeAmbient N k).left := { }
  by_cases hl : P.grassmannianPoint l ∈ closure (P.arcOrbit m)
  swap
  · have : IsEmpty ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)) := Set.isEmpty_coe_sort.2
      (Set.not_nonempty_iff_eq_empty.1 fun h =>
        hl ((P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm).1.1 h))
    have : IsEmpty (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) :=
      ⟨fun C => C.2.1.nonempty.elim fun x _ => isEmptyElim x⟩
    simp
  obtain ⟨e, he, -⟩ := (P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm).2 hl
  obtain ⟨d, hd, hdge⟩ := exists_le_topologicalKrullDim_schubertCell hG P ρ hne hm
  have hdle : topologicalKrullDim ↥(ρ.schubertCell P N m) ≤ (d : WithBot ℕ∞) :=
    (IsEmbedding.inclusion Set.sdiff_subset).isInducing.topologicalKrullDim_le.trans
      (ρ.topologicalKrullDim_schubertVariety_le hG P hm hne hd)
  have hchart := fun {x} (hx : x ∈ ρ.schubertCell P N m) => exists_hasDeltaChart_codimension hA.2
    (ρ.isLocallyClosed_schubertCell P m) (ρ.isIrreducible_schubertCell hG P hm hA.1) hn₀
    hdle hdge hx
  obtain ⟨t, ht, hcard⟩ :=
    exists_finset_points_card_irreducibleComponents_le hG P ρ hm hne l he
  obtain ⟨x, hx⟩ := (ρ.isIrreducible_schubertCell hG P hm hA.1).nonempty
  have hdn := (hchart hx).1
  rw [AddMonoidHom.add_apply] at he
  refine hcard.trans (card_le_finrank_ext_of_delta_cover (n := n₀) (s := n₀ - d) (d := e)
    hA.2.isHolonomic.1 hZ (fun y hy => ?_)
    (ρ.topologicalKrullDim_semiInfiniteCell_inter_schubertCell_le hG P hm
      (by rw [AddMonoidHom.add_apply]; omega)) (by omega) t ht).2
  obtain ⟨U, hyU, hU, c, S, hS, hdisj, hE⟩ := (hchart hy.2).2
  exact ⟨U, hyU, hU, c, S, hS, fun i hi => (hdisj i hi).mono_left Set.inter_subset_right, hE⟩

end SatakePackage.LanglandsSatake
