import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.JetOrbitCostalk
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.PairSquares
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.BoundaryBound

/-!
# The costalks of a module on pairs invariant under jets

A module on the product of two lattice ambients invariant under the product of the two actions by
jets has its costalk at a rational point over the cells of `ν` and `μ` in degrees at least
`⟨2ρ, ν⟩ + ⟨2ρ, μ⟩`: the orbit of the point is dense in the product of the two Schubert varieties.

## Main results

* `LanglandsSatake.exists_orbitSection`: the orbit map of a rational point, through the source of
  the action.
* `LanglandsSatake.exists_immersion_schubertCell`: an affine piece of a cell.
* `LanglandsSatake.exists_isGE_costalk_pair`
-/

noncomputable section

universe w w' u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands Topology
  TopologicalSpace

open LanglandsStatement (MatrixRealisation)
open SatakePackage.LanglandsStatement (jacobsonSpace_latticeAmbient)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  sectionsAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- The orbit map of a rational point factors through the source of the action over the point. -/
theorem exists_orbitSection {N : ℕ}
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ ρ.latticeAmbient N k) :
    ∃ s : parameterSpace (k := k) (JetAlgebra k H (2 * N)) ⟶
        familySource ρ (JetAlgebra k H (2 * N)) N,
      (s ≫ ρ.ambientProjection N _ =
        (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * N)))))
          (Category.comp_id _) : parameterSpace (k := k) (JetAlgebra k H (2 * N)) ⟶
            Over.mk (𝟙 (Spec (CommRingCat.of k)))) ≫ x) ∧
      ∀ φ : JetAlgebra k H (2 * N) →ₐ[k] k,
        ∃ c : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶
            parameterSpace (k := k) (JetAlgebra k H (2 * N)),
          c ≫ s ≫ ρ.ambientAction N = x ≫ (ρ.jetTranslation N φ).hom := zeta% clean% by
  let J := JetAlgebra k H (2 * N)
  let pt := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  have : IsIso (prod.lift (ρ.ambientProjection N J) (familyParameter ρ J N)) :=
    isIso_familySource_lift ρ J N
  let π : parameterSpace (k := k) J ⟶ pt :=
    Over.homMk (parameterSpace (k := k) J).hom (Category.comp_id _)
  refine ⟨prod.lift (π ≫ x) (𝟙 _) ≫ inv (prod.lift (ρ.ambientProjection N J)
    (familyParameter ρ J N)), ?_, fun φ => ?_⟩
  · have e : inv (prod.lift (ρ.ambientProjection N J) (familyParameter ρ J N)) ≫
        ρ.ambientProjection N J = prod.fst := (IsIso.inv_comp_eq _).2 (prod.lift_fst _ _).symm
    rw [Category.assoc, e, prod.lift_fst]
    rfl
  · let c : pt ⟶ parameterSpace (k := k) J :=
      Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
        change Spec.map _ ≫ Spec.map _ = 𝟙 _
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
          show φ.toRingHom.comp (algebraMap k J) = RingHom.id k from φ.comp_algebraMap]
        exact Spec.map_id _)
    have hc : c ≫ π = 𝟙 pt := Over.OverMorphism.ext (Over.w c)
    let q : ρ.latticeAmbient N k ⟶ pt :=
      Over.homMk (ρ.latticeAmbient N k).hom (Category.comp_id _)
    have hq : x ≫ q = 𝟙 pt := Over.OverMorphism.ext (Over.w x)
    have hsl : ρ.jetSlice N φ ≫ familyParameter ρ J N = q ≫ c :=
      Over.OverMorphism.ext (ρ.ambientMap_hom N _ _ _)
    have hx : c ≫ prod.lift (π ≫ x) (𝟙 _) ≫
        inv (prod.lift (ρ.ambientProjection N J) (familyParameter ρ J N)) =
          x ≫ ρ.jetSlice N φ := by
      rw [← Category.assoc, IsIso.comp_inv_eq]
      ext
      · rw [Category.assoc, prod.lift_fst, reassoc_of% hc, Category.assoc, Category.assoc,
          prod.lift_fst, ρ.jetSlice_projection, Category.comp_id]
      · rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.assoc, Category.assoc,
          prod.lift_snd, hsl, reassoc_of% hq, Category.id_comp]
    refine ⟨c, ?_⟩
    rw [Category.assoc, reassoc_of% hx, ρ.jetSlice_action]

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X)

include hG

/-- A Schubert cell contains an immersed affine piece of dimension at least `⟨2ρ, ν⟩`. -/
theorem exists_immersion_schubertCell {N : ℕ} {ν : X →+ ℤ} (hν : P.IsDominant ν)
    (hne : (ρ.schubertPoints P N ν).Nonempty) :
    ∃ (δ : ℕ) (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : Algebra.FiniteType k R)
      (_ : Nontrivial R) (f : parameterSpace (k := k) R ⟶ ρ.latticeAmbient N k),
      (δ : ℤ) = ν P.twoRho ∧ IsPreimmersion f.left ∧
        Set.range f.left ⊆ ρ.schubertCell P N ν ∧ (δ : WithBot ℕ∞) ≤ ringKrullDim R := by
  obtain ⟨δ, hδ, hdim⟩ := exists_le_topologicalKrullDim_schubertVariety hG P ρ hν hne
  have hb := (ρ.schubertPoints_nonempty_iff P).1 hne
  have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : IsNoetherian (ρ.latticeAmbient N k).left := { }
  have hcell : (δ : WithBot ℕ∞) ≤ topologicalKrullDim ↥(ρ.schubertCell P N ν) := by
    rw [← ρ.closure_schubertCell hG P hν] at hdim
    exact hdim.trans (topologicalKrullDim_closure_le (ρ.latticeAmbient N k).hom
      (ρ.isLocallyClosed_schubertCell P ν))
  obtain ⟨Z, i, _, _, hi⟩ := ρ.exists_smooth_immersion_schubertCell hG P (N := N) hν
  have hZi : IsIrreducible (Set.univ : Set Z.left) := by
    have : IrreducibleSpace ↥(Set.range i.left) := by
      rw [hi]
      exact Subtype.irreducibleSpace (ρ.isIrreducible_schubertCell hG P hν hb)
    exact @IrreducibleSpace.isIrreducible_univ _ _
      (i.left.isEmbedding.toHomeomorph.irreducibleSpace_iff.2 this)
  obtain ⟨z, -⟩ := hZi.nonempty
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, -⟩ :=
    Z.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  have hV : IsAffineOpen V := hV
  let R := Γ(Z.left, V)
  let : Algebra k R := (Spec.preimage (hV.fromSpec ≫ Z.hom)).hom.toAlgebra
  have hs : Spec.map (CommRingCat.ofHom (algebraMap k R)) = hV.fromSpec ≫ Z.hom :=
    Spec.map_preimage _
  have : Algebra.FiniteType k R := RingHom.finiteType_algebraMap.1
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{u})).1
        (by rw [Spec.map_preimage]; infer_instance))
  have : Nonempty V := ⟨⟨z, hzV⟩⟩
  have : IsPreimmersion hV.fromSpec :=
    have := hV.isOpenImmersion_fromSpec
    inferInstance
  let f : parameterSpace (k := k) R ⟶ ρ.latticeAmbient N k :=
    (Over.homMk hV.fromSpec hs.symm : parameterSpace (k := k) R ⟶ Z) ≫ i
  refine ⟨δ, R, inferInstance, inferInstance, inferInstance, inferInstance, f, hδ, ?_, ?_, ?_⟩
  · exact inferInstanceAs (IsPreimmersion (hV.fromSpec ≫ i.left))
  · rintro _ ⟨t, rfl⟩
    exact hi.subset ⟨_, rfl⟩
  · have h₁ : topologicalKrullDim ↥(ρ.schubertCell P N ν) ≤
        topologicalKrullDim ↥(Set.univ : Set Z.left) := by
      rw [← hi]
      exact (IsHomeomorph.topologicalKrullDim_eq _
        (i.left.isEmbedding.toHomeomorph.isHomeomorph)).ge.trans
        (Homeomorph.Set.univ Z.left).symm.isInducing.topologicalKrullDim_le
    refine hcell.trans (h₁.trans ((topologicalKrullDim_le_inter_of_isOpen Z.hom isClosed_univ hZi
      V.isOpen ⟨z, trivial, hzV⟩).trans ?_))
    rw [Set.univ_inter, ← hV.range_fromSpec, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact (IsHomeomorph.topologicalKrullDim_eq _
      hV.fromSpec.isEmbedding.toHomeomorph.isHomeomorph).ge

variable {M N : ℕ}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf
    (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k)))]
  [HasDerivedCategory.{w'}
    (SheafOfModules.{u} (differentialOperatorSheaf (Over.mk (𝟙 (Spec (CommRingCat.of k))))))]
  [Smooth (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k).hom]
  [Smooth (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom]
  [QuasiCompact (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom]

/-- **Costalks on pairs.** At a rational point over the cells of dominant `ν` and `μ` the costalk
of a module invariant under the product of the actions by jets is in degrees at least
`⟨2ρ, ν⟩ + ⟨2ρ, μ⟩`. -/
theorem exists_isGE_costalk_pair
    {E : SheafOfModules.{u} (differentialOperatorSheaf
      (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k))}
    (hinv : IsInvariantAlong (prod.map (ρ.ambientAction M) (ρ.ambientAction N))
      (prod.map (ρ.ambientProjection M (JetAlgebra k H (2 * M)))
        (ρ.ambientProjection N (JetAlgebra k H (2 * N)))) E)
    {ν μ : X →+ ℤ} (hν : P.IsDominant ν) (hμ : P.IsDominant μ)
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k)
    (hx₁ : (x ≫ prod.fst).left (IsLocalRing.closedPoint k) ∈ ρ.schubertCell P M ν)
    (hx₂ : (x ≫ prod.snd).left (IsLocalRing.closedPoint k) ∈ ρ.schubertCell P N μ) :
    ∃ δ ε : ℕ, (δ : ℤ) = ν P.twoRho ∧ (ε : ℤ) = μ P.twoRho ∧
      ((shriekPullback x).obj ((DerivedCategory.singleFunctor _ 0).obj E)).IsGE
        ((δ : ℤ) + ε) := zeta% clean% by
  let J := JetAlgebra k H (2 * M)
  let J' := JetAlgebra k H (2 * N)
  let pt := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  have := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := JetAlgebra.isDomain_of_smooth k H (2 * M)
  have := JetAlgebra.isDomain_of_smooth k H (2 * N)
  -- rational points are determined by their closed points, and are closed
  have hpt : ∀ {L : ℕ} (y : pt ⟶ ρ.latticeAmbient L k),
      IsClosed ({y.left (IsLocalRing.closedPoint k)} : Set (ρ.latticeAmbient L k).left) :=
    fun y => (pointEquivClosedPoint _ ⟨y.left, Over.w y⟩).2
  have hpt' : ∀ {L : ℕ} (y y' : pt ⟶ ρ.latticeAmbient L k),
      y.left (IsLocalRing.closedPoint k) = y'.left (IsLocalRing.closedPoint k) → y = y' :=
    fun y y' h => Over.OverMorphism.ext (congrArg Subtype.val ((pointEquivClosedPoint _).injective
      (a₁ := ⟨y.left, Over.w y⟩) (a₂ := ⟨y'.left, Over.w y'⟩) (Subtype.ext h)))
  have hcell : ∀ {L : ℕ} {l : X →+ ℤ}, P.IsDominant l → ∀ y : pt ⟶ ρ.latticeAmbient L k,
      y.left (IsLocalRing.closedPoint k) ∈ ρ.schubertCell P L l →
      y.left (IsLocalRing.closedPoint k) ∈ ρ.schubertPoints P L l := fun hl y hy =>
    (ρ.schubertCell_inter_closedPoints hG P hl).subset ⟨hy, hpt y⟩
  obtain ⟨s₁, hs₁, hc₁⟩ := exists_orbitSection ρ (x ≫ prod.fst)
  obtain ⟨s₂, hs₂, hc₂⟩ := exists_orbitSection ρ (x ≫ prod.snd)
  let T := parameterSpace (k := k) J ⨯ parameterSpace (k := k) J'
  have : IrreducibleSpace T.left := irreducibleSpace_parameterProd J J'
  obtain ⟨η, hη⟩ : ∃ η, IsGenericPoint η (Set.univ : Set T.left) :=
    QuasiSober.sober (IrreducibleSpace.isIrreducible_univ _) isClosed_univ
  let ξ := (prod.map s₁ s₂).left η
  let a := prod.map (ρ.ambientAction M) (ρ.ambientAction N)
  let p := prod.map (ρ.ambientProjection M J) (ρ.ambientProjection N J')
  have hW : ∀ z : pt ⟶ ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k,
      (z ≫ prod.fst).left (IsLocalRing.closedPoint k) ∈ ρ.schubertCell P M ν →
      (z ≫ prod.snd).left (IsLocalRing.closedPoint k) ∈ ρ.schubertCell P N μ →
      z.left (IsLocalRing.closedPoint k) ∈ closure {a.left ξ} := fun z h₁ h₂ => by
    obtain ⟨φ, hφ⟩ := exists_jetTranslation_apply_eq hG P ρ hν hx₁ (hpt _) (hcell hν _ h₁)
    obtain ⟨ψ, hψ⟩ := exists_jetTranslation_apply_eq hG P ρ hμ hx₂ (hpt _) (hcell hμ _ h₂)
    obtain ⟨c₁, e₁⟩ := hc₁ φ
    obtain ⟨c₂, e₂⟩ := hc₂ ψ
    have he : z = prod.lift c₁ c₂ ≫ prod.map s₁ s₂ ≫ a := by
      apply Limits.prod.hom_ext
      · refine (hpt' _ _ ?_).trans (show _ = (prod.lift c₁ c₂ ≫ prod.map s₁ s₂ ≫ a) ≫ prod.fst by
          simp only [a, Category.assoc, prod.map_fst, prod.map_fst_assoc, prod.lift_fst_assoc]
          exact e₁.symm)
        exact hφ.symm
      · refine (hpt' _ _ ?_).trans (show _ = (prod.lift c₁ c₂ ≫ prod.map s₁ s₂ ≫ a) ≫ prod.snd by
          simp only [a, Category.assoc, prod.map_snd, prod.map_snd_assoc, prod.lift_snd_assoc]
          exact e₂.symm)
        exact hψ.symm
    rw [he]
    change (prod.map s₁ s₂ ≫ a).left ((prod.lift c₁ c₂).left _) ∈ _
    exact (hη.specializes (Set.mem_univ _)).map (prod.map s₁ s₂ ≫ a).left.continuous |>.mem_closure
  have hne₁ : (ρ.schubertPoints P M ν).Nonempty := ⟨_, hcell hν _ hx₁⟩
  have hne₂ : (ρ.schubertPoints P N μ).Nonempty := ⟨_, hcell hμ _ hx₂⟩
  obtain ⟨δ, R, _, _, _, _, f, hδ, _, hf, hR⟩ := exists_immersion_schubertCell ρ hG P hν hne₁
  obtain ⟨ε, S, _, _, _, _, g, hε, _, hg, hS⟩ := exists_immersion_schubertCell ρ hG P hμ hne₂
  have hd : ((δ + ε : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim ↥(closure {a.left ξ}) :=
    (by rw [Nat.cast_add]; exact add_le_add hR hS : _ ≤ ringKrullDim R + ringKrullDim S).trans
      (ringKrullDim_add_le_topologicalKrullDim f g isClosed_closure
        fun z h₁ h₂ => hW z (hf h₁) (hg h₂))
  have hξ : p.left ξ = x.left (IsLocalRing.closedPoint k) := by
    have e : prod.map s₁ s₂ ≫ p = (Over.homMk T.hom (Category.comp_id _) : T ⟶ pt) ≫ x := by
      apply Limits.prod.hom_ext
      · rw [Category.assoc, prod.map_fst, prod.map_fst_assoc, hs₁, ← Category.assoc,
          Category.assoc _ x]
        exact congrArg (· ≫ x ≫ prod.fst) (Over.OverMorphism.ext (Over.w (prod.fst : T ⟶ _)))
      · rw [Category.assoc, prod.map_snd, prod.map_snd_assoc, hs₂, ← Category.assoc,
          Category.assoc _ x]
        exact congrArg (· ≫ x ≫ prod.snd) (Over.OverMorphism.ext (Over.w (prod.snd : T ⟶ _)))
    change (prod.map s₁ s₂ ≫ p).left η = _
    rw [e]
    exact congrArg x.left (Subsingleton.elim (α := PrimeSpectrum k) _ _)
  have : Smooth (familySource ρ J M).hom := ρ.smooth_latticeAmbient_jets M
  have : Smooth (familySource ρ J' N).hom := ρ.smooth_latticeAmbient_jets N
  have : Smooth (familySource ρ J M ⨯ familySource ρ J' N).hom := by
    rw [show (familySource ρ J M ⨯ familySource ρ J' N).hom =
      (Over.prodLeftIsoPullback _ _).hom ≫ pullback.fst _ _ ≫ (familySource ρ J M).hom by
        rw [← Category.assoc, Over.prodLeftIsoPullback_hom_fst, Over.w]]
    infer_instance
  have := ρ.smooth_ambientAction M
  have := ρ.smooth_ambientAction N
  have := ρ.smooth_ambientProjection M
  have := ρ.smooth_ambientProjection N
  have : Flat a.left := prop_prod_map_left @Flat.{u} _ _ inferInstance inferInstance
  have : Flat p.left := prop_prod_map_left @Flat.{u} _ _ inferInstance inferInstance
  have key := isGE_shriekPullback_of_isInvariantAlong hinv x hξ (hW x hx₁ hx₂) hd
  exact ⟨δ, ε, hδ, hε, by simpa using key⟩

end SatakePackage.LanglandsSatake

end
