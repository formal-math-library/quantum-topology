import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.ComponentPoints

/-!
# Extensions of intersection cohomology on the open stratum and components

The extensions by `O` of `IC_m` with supports in `S_l ∩ Gr^m` have in the critical degree exactly
the dimension of the set of irreducible components of `S_l ∩ Gr^{≤m}`: no more, as `IC_m` is a
delta module there and the components have dimension `⟨ρ, l + m⟩`, and no fewer, as each gives
a class.

## Main results

* `LanglandsSatake.finite_and_finrank_ext_eq_card_irreducibleComponents`
-/

noncomputable section

universe u

open CategoryTheory Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  SatakePackage.LanglandsStatement Semipurity SatakePackage.Semipurity TopologicalSpace Topology

namespace SatakePackage.LanglandsSatake

open SatakePackage

open MatrixRealisation

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {m : X →+ ℤ}

include hG in
/-- **The extensions of `IC_m` on `S_l ∩ Gr^m` in the critical degree count the components.** -/
theorem finite_and_finrank_ext_eq_card_irreducibleComponents
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hm : P.IsDominant m) (hA : ρ.IsIntersectionCohomology P N m A) (l : X →+ ℤ) {n₀ q : ℕ}
    (hn₀ : ρ.schubertCell P N m ⊆ dimensionLocus (ρ.latticeAmbient N k) n₀)
    (hq : (q : ℤ) = n₀ - l P.twoRho)
    (hZ : IsLocallyClosed (ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N m)) :
    Module.Finite k (Ext.{u} ((extendByZero hZ).obj A)
        (structureModule (ρ.latticeAmbient N k)) q) ∧
      Module.finrank k (Ext.{u} ((extendByZero hZ).obj A)
          (structureModule (ρ.latticeAmbient N k)) q) =
        Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) := by
  have hne := (ρ.schubertPoints_nonempty_iff P).2 hA.1
  have hlow := card_irreducibleComponents_le_finrank_ext hG P ρ hm hA l hn₀ hq hZ
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : IsNoetherian (ρ.latticeAmbient N k).left := { }
  rcases (ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N m).eq_empty_or_nonempty with hemp | hne'
  · have : Subsingleton (Ext.{u} ((extendByZero hZ).obj A)
        (structureModule (ρ.latticeAmbient N k)) q) := subsingleton_of_forall_eq 0 fun α => by
      rw [← Ext.mk₀_id_comp α, (isZero_extendByZero_of_empty hZ hemp A).eq_of_src (𝟙 _) 0,
        Ext.mk₀_zero, Ext.zero_comp]
    rw [Module.finrank_zero_of_subsingleton] at hlow ⊢
    exact ⟨inferInstance, by omega⟩
  obtain ⟨e, he, hcomp⟩ := (P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm).2
    (ρ.grassmannianPoint_mem_of_stratum_nonempty hG P hm hne')
  obtain ⟨d, hd, hdge⟩ := exists_le_topologicalKrullDim_schubertCell hG P ρ hne hm
  have hdle : topologicalKrullDim ↥(ρ.schubertCell P N m) ≤ (d : WithBot ℕ∞) :=
    (IsEmbedding.inclusion Set.sdiff_subset).isInducing.topologicalKrullDim_le.trans
      (ρ.topologicalKrullDim_schubertVariety_le hG P hm hne hd)
  have hchart := fun {x} (hx : x ∈ ρ.schubertCell P N m) => exists_hasDeltaChart_codimension hA.2
    (ρ.isLocallyClosed_schubertCell P m) (ρ.isIrreducible_schubertCell hG P hm hA.1) hn₀
    hdle hdge hx
  have hdn := (hchart hne'.some_mem.2).1
  rw [AddMonoidHom.add_apply] at he
  obtain ⟨t, ht, hfin, hle⟩ := exists_finrank_ext_le_card_of_delta_cover (n := n₀) (s := n₀ - d)
    (d := e) hA.2.isHolonomic.1 hZ (fun y hy => by
      obtain ⟨U, hyU, hU, c, S, hS, hdisj, hE⟩ := (hchart hy.2).2
      exact ⟨U, n₀ - d, hyU, le_rfl, hU, c, S, hS,
        fun i hi => (hdisj i hi).mono_left Set.inter_subset_right, hE⟩)
    (ρ.topologicalKrullDim_semiInfiniteCell_inter_schubertCell_le hG P hm
      (by rw [AddMonoidHom.add_apply]; omega)) (q := q) (by omega)
  obtain ⟨f, hf, hr⟩ := exists_isEmbedding_semiInfiniteOrbit_inter hG P ρ hne l
  refine ⟨hfin, le_antisymm (hle.trans (hf.card_le_card_irreducibleComponents
    ((ρ.isLocallyClosed_semiInfiniteCell P N l).inter
      (isClosed_closure : IsClosed (ρ.schubertVariety P N m)).isLocallyClosed)
    hr (fun D hD => ?_) t fun η hη => ⟨⟨(ht η hη).1.1, Set.sdiff_subset (ht η hη).1.2⟩,
      (ht η hη).2.trans (IsEmbedding.inclusion ?_).isInducing.topologicalKrullDim_le⟩)) hlow⟩
  · rw [← hcomp D hD, pointsDimension]
    exact (IsHomeomorph.topologicalKrullDim_eq _
      (IsEmbedding.subtypeVal.homeomorphImage D).isHomeomorph).le
  · exact fun x hx => ⟨⟨hx.1.1, Set.sdiff_subset hx.1.2⟩, hx.2⟩

end SatakePackage.LanglandsSatake

end
