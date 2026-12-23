import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.ProductTorsors
import Canon.Lemmas.LanglandsSpectral.LS.GroupClasses
import Canon.Lemmas.MainEquivalence.Parabolic.ReducedSources

/-!
# Reductions to isomorphic groups

A torsor under an affine group is one under each isomorphic group, with the same total space. Its
vector bundles and its maps to other torsors do not change.

## Main definitions and results

* `MainEquivalence.mapOfGroupIso`, `MainEquivalence.alongOfGroupIso`: maps of torsors.
* `MainEquivalence.nonempty_associatedBundle_ofGroupIso`: the vector bundles.
* `MainEquivalence.ReducesAlong.of_groupIso`: modifications whose source has a reduction.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard

namespace MainEquivalence

section Torsors

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] {Y Y' : Over B} {f : Y' ⟶ Y}
  {Q : SchemeTorsor G' Y'} (e : G ⟶ G') [IsMonHom e] [IsIso e]

/-- A map of torsors, read through an isomorphism of groups. -/
def mapOfGroupIso {P : SchemeTorsor G' Y} (m : MapOver f Q P) :
    MapOver f (ofGroupIso Q e) (ofGroupIso P e) where
  hom := m.hom
  isPullback := m.isPullback
  act_hom := by
    change (lift (fst Q.tot G) (snd Q.tot G ≫ e) ≫ Q.act) ≫ m.hom =
      lift (fst Q.tot G ≫ m.hom) (snd Q.tot G) ≫ lift (fst P.tot G) (snd P.tot G ≫ e) ≫ P.act
    rw [Category.assoc, m.act_hom, comp_lift_assoc, comp_lift_assoc]
    simp

variable {e} {e' : G' ⟶ G} [IsMonHom e'] [IsIso e']

/-- A map out of a torsor that is read through an isomorphism of groups, as one out of the
torsor. -/
def mapToGroupIso (h : e' ≫ e = 𝟙 G') {P : SchemeTorsor G Y} (m : MapOver f (ofGroupIso Q e) P) :
    MapOver f Q (ofGroupIso P e') where
  hom := m.hom
  isPullback := m.isPullback
  act_hom := by
    have key (n : Q.tot ⟶ P.tot) (h₁ : (lift (fst Q.tot G) (snd Q.tot G ≫ e) ≫ Q.act) ≫ n =
        lift (fst Q.tot G ≫ n) (snd Q.tot G) ≫ P.act) : Q.act ≫ n =
          lift (fst Q.tot G' ≫ n) (snd Q.tot G') ≫
            lift (fst P.tot G') (snd P.tot G' ≫ e') ≫ P.act := by
      simpa [h, comp_lift_assoc] using congrArg (lift (fst Q.tot G') (snd Q.tot G' ≫ e') ≫ ·) h₁
    exact key m.hom m.act_hom

end Torsors

section Groups

variable {k H H₁ H₂ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {π₁ : H →ₐc[k] H₁} {π₂ : H →ₐc[k] H₂}

/-- The group maps of an isomorphism and its inverse. -/
theorem groupMap_symm_comp (σ : H₁ ≃ₐc[k] H₂) :
    groupMap (σ.symm : H₂ →ₐc[k] H₁) ≫ groupMap (σ : H₁ →ₐc[k] H₂) = 𝟙 _ :=
  (algHomEquivSpec_comp _ _).symm.trans
    ((congrArg algHomEquivSpec (AlgHom.ext σ.symm_apply_apply)).trans algHomEquivSpec_id)

/-- Isomorphic Hopf algebras have isomorphic groups. -/
instance isIso_groupMap (σ : H₁ ≃ₐc[k] H₂) : IsIso (groupMap (σ : H₁ →ₐc[k] H₂)) :=
  ⟨groupMap (σ.symm : H₂ →ₐc[k] H₁), groupMap_symm_comp σ.symm, groupMap_symm_comp σ⟩

variable {Y : Over (Spec (CommRingCat.of k))} {Q : SchemeTorsor (hopfGroup k H₁) Y}
  {P : SchemeTorsor (hopfGroup k H) Y} (u : TorsorMapAlong π₁ Q P) (σ : H₁ ≃ₐc[k] H₂)
  (h : ∀ a, σ (π₁ a) = π₂ a)

/-- A map of torsors along a map of groups, read through an isomorphism of the smaller group. -/
def alongOfGroupIso : TorsorMapAlong π₂ (ofGroupIso Q (groupMap (σ : H₁ →ₐc[k] H₂))) P where
  hom := u.hom
  hom_proj := u.hom_proj
  act_hom := by
    have h₁ : groupMap (σ : H₁ →ₐc[k] H₂) ≫ groupMap π₁ = groupMap π₂ :=
      (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec (AlgHom.ext h))
    change (lift (fst Q.tot _) (snd Q.tot _ ≫ groupMap (σ : H₁ →ₐc[k] H₂)) ≫ Q.act) ≫ u.hom =
      lift (fst Q.tot _ ≫ u.hom) (snd Q.tot _ ≫ groupMap π₂) ≫ P.act
    rw [Category.assoc, u.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc,
      h₁]

omit [HopfAlgebra k H] [CommRing H] in
/-- **The vector bundles of a torsor** do not change if the torsor is read through an isomorphism of
groups. -/
theorem nonempty_associatedBundle_ofGroupIso (W : FDComod.{u, u} k H₁) :
    Nonempty (Q.associatedBundle W ≅ (ofGroupIso Q (groupMap (σ : H₁ →ₐc[k] H₂))).associatedBundle
      (restrictRep (σ : H₁ →ₐc[k] H₂) W)) := by
  let w : TorsorMapAlong (BialgHom.id k H₁) Q Q := ⟨𝟙 _, Category.id_comp _, by
    have h : algHomEquivSpec (BialgHom.id k H₁ : H₁ →ₐ[k] H₁) = 𝟙 _ := algHomEquivSpec_id
    rw [h, Category.comp_id, Category.comp_id, Category.comp_id, lift_fst_snd, Category.id_comp]⟩
  let w' := alongOfGroupIso (π₂ := (σ : H₁ →ₐc[k] H₂)) w σ fun _ => rfl
  have := w'.isIso_bundleRestrict W
  exact ⟨asIso (w'.bundleRestrict W)⟩

end Groups

section Sources

variable {k H H₁ H₂ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {π₁ : H →ₐc[k] H₁} {π₂ : H →ₐc[k] H₂}
  {X : Over (Spec (CommRingCat.of k))} {I : Type u} [Fintype I] {R : Type u} [CommRing R]
  [Algebra k R] {A : Type u} [CommRing A] [Algebra k A]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {Q : SchemeTorsor (hopfGroup k H₁) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {u : TorsorMapAlong π₁ Q P} {σ : H₁ ≃ₐc[k] H₂} {h : ∀ a, σ (π₁ a) = π₂ a}

/-- **Reductions to isomorphic groups**: the source of a modification reduces to a group if it does
so to an isomorphic one. -/
theorem ReducesAlong.of_groupIso {N : Modification A x P}
    (hN : ReducesAlong (alongOfGroupIso u σ h) N) : ReducesAlong u N := by
  obtain ⟨S, o, w, how⟩ := hN
  let e := groupMap (σ : H₁ →ₐc[k] H₂)
  let e' := groupMap (σ.symm : H₂ →ₐc[k] H₁)
  let j := offToBase x N.map
  let r : MapOver (𝟙 _) (ofGroupIso (Q.pullback j) e) ((ofGroupIso Q e).pullback j) :=
    (MapOver.ofPullback (ofGroupIso Q e) j).lift (mapOfGroupIso e (MapOver.ofPullback Q j)) (𝟙 _)
      (Category.id_comp _)
  let o' : MapOver (graphsComplementι (paramTuple x N.map)) (Q.pullback j) (ofGroupIso S e') :=
    mapToGroupIso (groupMap_symm_comp σ) (r.compOver o (Category.id_comp _))
  refine ⟨ofGroupIso S e', o', alongOfGroupIso w σ.symm fun a => ?_, ?_⟩
  · rw [← h, σ.symm_apply_apply]
  · let u' := alongOfGroupIso u σ h
    have h₁ : r.hom ≫ (MapOver.ofPullback (ofGroupIso Q e) j).hom = (MapOver.ofPullback Q j).hom :=
      MapOver.lift_hom_fst _ (mapOfGroupIso e (MapOver.ofPullback Q j)) _ (Category.id_comp _)
    have h₂ : r.hom ≫ (u'.pullback j).hom = (u.pullback j).hom := by
      refine (P.isPullback_pullbackFst j).hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (r.hom ≫ ·)
          (u'.pullback_hom_pullbackFst j).symm).trans ((Category.assoc _ _ _).symm.trans ?_))
        exact (congrArg (· ≫ u.hom) h₁).trans (u.pullback_hom_pullbackFst j)
      · refine (Category.assoc _ _ _).trans ((congrArg (r.hom ≫ ·) (u'.pullback j).hom_proj).trans
          (r.isPullback.w.trans ((Category.comp_id _).trans (u.pullback j).hom_proj.symm)))
    exact (Category.assoc _ _ _).trans ((congrArg (r.hom ≫ ·) how).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ N.off.hom) h₂)))

end Sources

end MainEquivalence
