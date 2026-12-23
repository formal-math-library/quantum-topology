import Canon.Lemmas.MainEquivalence.Parabolic.PoleTargets

/-!
# Modifications of the fibres of a family

A modification of a family of torsors over a point of the parameters is a modification of the fibre
of the family at that point.  The orders of its poles do not change.

## Main results

* `MainEquivalence.HasPolesLE.fibre`: the poles of the modification of the fibre.
* `MainEquivalence.exists_fibreModification`: the modification of the fibre.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor HopfAlgebra
  ClassicalLanglands LanglandsStatement BeilinsonDrinfeldGrassmannian

/-- **Maps from the restriction of a torsor** over a smaller part, for a torsor that maps to it. -/
theorem AlgebraicGeometry.SchemeTorsor.MapOver.exists_restrict {B : Scheme.{u}} {G : Over B}
    [GrpObj G] {Y Y' U U' V : Over B} {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'}
    {S : SchemeTorsor G V} {f : Y' ⟶ Y} (e : MapOver f Q P) {j : U ⟶ Y} {j' : U' ⟶ Y'} {ι : U ⟶ V}
    {ι' : U' ⟶ V} [Mono ι] {g : U' ⟶ U}
    (h : g ≫ ι = ι') (w : g ≫ j = j' ≫ f) (o : MapOver ι (P.pullback j) S) :
    ∃ o' : MapOver ι' (Q.pullback j') S, ∀ {T : Over B} {p : T ⟶ (Q.pullback j').tot}
      {q : T ⟶ (P.pullback j).tot}, q ≫ P.pullbackFst j = p ≫ Q.pullbackFst j' ≫ e.hom →
        q ≫ (P.pullback j).proj ≫ ι = p ≫ (Q.pullback j').proj ≫ ι' → q ≫ o.hom = p ≫ o'.hom := by
  refine ⟨(e.restrict g w).compOver o h, fun {T p q} h₁ h₂ ↦ ?_⟩
  have h₃ : q = p ≫ (e.restrict g w).hom := by
    refine (P.isPullback_pullbackFst j).hom_ext ?_ ((cancel_mono ι).1 ?_)
    · rw [h₁, Category.assoc, MapOver.restrict_hom_fst]
    · rw [Category.assoc, h₂, Category.assoc, Category.assoc, MapOver.restrict_hom_proj_assoc, h]
  rw [h₃]
  exact Category.assoc _ _ _

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {L : Type u} [CommRing L]
  [HopfAlgebra k L] {R A : Type u} [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {Q : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {E : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}

/-- The restrictions to the discs of the torsors of a family and of its fibre. -/
theorem exists_hom_discRestriction_fibre {f : R →ₐ[k] A}
    (θ : MapOver (X ◁ algHomEquivSpec f) E Q)
    (hy : ∀ i, paramTuple (paramTuple x f) (AlgHom.id k A) i =
      algHomEquivSpec (AlgHom.id k A) ≫ paramTuple x f i) :
    ∃ (s : AffineTorsor.Hom (discHom hy) (discTorsor x Q f)
        (discTorsor (paramTuple x f) E (AlgHom.id k A)))
      (t : AffineTorsor.Hom (puncturedHom hy) (puncturedTorsor x Q f)
        (puncturedTorsor (paramTuple x f) E (AlgHom.id k A))),
      (∀ e, (discToPunctured (paramTuple x f) E (AlgHom.id k A)).toAlgHom (s.toAlgHom e) =
        t.toAlgHom ((discToPunctured x Q f).toAlgHom e)) ∧
      algHomEquivSpec t.toAlgHom ≫ (puncturedRestriction x Q f).point =
        (puncturedRestriction (paramTuple x f) E (AlgHom.id k A)).point ≫ θ.hom := by
  have hD : algHomEquivSpec (discHom hy) ≫ discToBase x f =
      discToBase (paramTuple x f) (AlgHom.id k A) ≫ X ◁ algHomEquivSpec f := by
    rw [discToBase, discHom_comp_discι_assoc, discToBase, Category.assoc]
  have hP : algHomEquivSpec (puncturedHom hy) ≫ puncturedι (paramTuple x f) ≫ discToBase x f =
      (puncturedι _ ≫ discToBase (paramTuple x f) (AlgHom.id k A)) ≫ X ◁ algHomEquivSpec f := by
    rw [puncturedHom_comp_puncturedι_assoc, hD, Category.assoc]
  obtain ⟨s, hs⟩ := (discRestriction x Q f).exists_hom
    (discRestriction (paramTuple x f) E (AlgHom.id k A)) θ hD
  obtain ⟨t, ht⟩ := (puncturedRestriction x Q f).exists_hom
    (puncturedRestriction (paramTuple x f) E (AlgHom.id k A)) θ hP
  exact ⟨s, t, (discRestriction x Q f).hom_hom_eq_of_mapOver (.idMap Q rfl) (by
    rw [MapOver.idMap_hom, Category.comp_id, hs, reassoc_of% discToPunctured_point,
      discToPunctured_point, ht]) fun e ↦ (puncturedHom_algebraMap hy e).symm, ht⟩

/-- **The poles of a modification of a family over a point** are those of the modification of the
fibre. -/
theorem HasPolesLE.fibre {M : Modification A x Q} (θ : MapOver (X ◁ algHomEquivSpec M.map) E Q)
    {off : MapOver (graphsComplementι (paramTuple (paramTuple x M.map) (AlgHom.id k A)))
      (E.pullback (offToBase (paramTuple x M.map) (AlgHom.id k A))) M.source}
    (h : ∀ {T : Over (Spec (CommRingCat.of k))}
      {p : T ⟶ (E.pullback (offToBase (paramTuple x M.map) (AlgHom.id k A))).tot}
      {q : T ⟶ (Q.pullback (offToBase x M.map)).tot},
      q ≫ Q.pullbackFst _ = p ≫ E.pullbackFst _ ≫ θ.hom →
        q ≫ (Q.pullback _).proj ≫ graphsComplementι _ =
          p ≫ (E.pullback _).proj ≫ graphsComplementι _ → q ≫ M.off.hom = p ≫ off.hom)
    {n : ℕ} {c : Fin n → Fin n → L} (hc : FDComod.IsComatrix (k := k) c) {a : I → ℤ}
    (ha : HasPolesLE a c M.off) : HasPolesLE a c off := by
  obtain ⟨v, ψ, hψ, hle⟩ := ha
  obtain ⟨v'⟩ := exists_affineRestriction M.source
    (discι (paramTuple (paramTuple x M.map) (AlgHom.id k A)))
  obtain ⟨ψ', hψ'⟩ := exists_isAffineModel off v'
  have hy (i) : paramTuple (paramTuple x M.map) (AlgHom.id k A) i =
    algHomEquivSpec (AlgHom.id k A) ≫ paramTuple x M.map i := rfl
  obtain ⟨s, t, h₁, ht⟩ := exists_hom_discRestriction_fibre θ hy
  obtain ⟨b, hb⟩ := v.exists_hom v' (ψ := discHom hy) (.idMap M.source rfl) (by
    rw [discHom_comp_discι, Modification.whiskerLeft_algHomEquivSpec_id])
  have h₂ : (algHomEquivSpec t.toAlgHom ≫ complementPoint x Q M.map) ≫ M.off.hom =
      complementPoint (paramTuple x M.map) E (AlgHom.id k A) ≫ off.hom := by
    refine h ?_ ?_
    · rw [Category.assoc, complementPoint_fst, ht, reassoc_of% complementPoint_fst]
    · have h₀ : algHomEquivSpec t.toAlgHom ≫ algHomEquivSpec (IsScalarTower.toAlgHom k _ _) =
          algHomEquivSpec (IsScalarTower.toAlgHom k _ _) ≫ algHomEquivSpec (puncturedHom hy) := by
        rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
        exact congrArg algHomEquivSpec (AlgHom.ext fun e ↦ t.map_algebraMap e)
      rw [complementPoint_proj_ι, Category.assoc, complementPoint_proj_ι, reassoc_of% h₀,
        puncturedHom_comp_puncturedι_assoc, discHom_comp_discι,
        Modification.whiskerLeft_algHomEquivSpec_id, Category.comp_id]
  have h₃ := v.hom_hom_eq_of_mapOver (.idMap M.source rfl) (b₁ := b) (c₁ := ψ') (b₂ := ψ) (c₂ := t)
    (by
      rw [MapOver.idMap_hom, Category.comp_id, hb, MapOver.idMap_hom, Category.comp_id, hψ', hψ,
        ← h₂, Category.assoc])
    fun e ↦ (puncturedHom_algebraMap hy e).symm
  have h₄ (l : I → ℕ) : (∏ i, pointDiscIdeal (paramTuple x M.map) i ^ l i).map (discHom hy) =
      ∏ i, pointDiscIdeal (paramTuple (paramTuple x M.map) (AlgHom.id k A)) i ^ l i := by
    refine (map_prod (Ideal.mapHom _) _ _).trans (Finset.prod_congr rfl fun i _ ↦ ?_)
    exact (map_pow (Ideal.mapHom _) _ _).trans
      (congrArg (· ^ l i) (map_pointDiscIdeal_discHom hy i))
  refine ⟨v', ψ', hψ', fun p q hpq ↦ ?_⟩
  rw [← h₄, ← h₄]
  exact smul_rowsImage_le_of_hom hc (puncturedHom_algebraMap hy) h₁ h₃ (hle p q hpq)

/-- **Modifications of a family over a point** are modifications of the fibre, with the same
poles. -/
theorem exists_fibreModification (M : Modification A x Q)
    (θ : MapOver (X ◁ algHomEquivSpec M.map) E Q) :
    ∃ off : MapOver (graphsComplementι (paramTuple (paramTuple x M.map) (AlgHom.id k A)))
        (E.pullback (offToBase (paramTuple x M.map) (AlgHom.id k A))) M.source,
      (∀ {n : ℕ} {c : Fin n → Fin n → L} (_ : FDComod.IsComatrix (k := k) c) {a : I → ℤ},
        HasPolesLE a c M.off → HasPolesLE a c off) ∧
      ∀ {T : Over (Spec (CommRingCat.of k))}
        {p : T ⟶ (E.pullback (offToBase (paramTuple x M.map) (AlgHom.id k A))).tot}
        {q : T ⟶ (Q.pullback (offToBase x M.map)).tot},
        q ≫ Q.pullbackFst _ = p ≫ E.pullbackFst _ ≫ θ.hom →
          q ≫ (Q.pullback _).proj ≫ graphsComplementι _ =
            p ≫ (E.pullback _).proj ≫ graphsComplementι _ → q ≫ M.off.hom = p ≫ off.hom := by
  obtain ⟨off, hoff⟩ := θ.exists_restrict (j := offToBase x M.map)
    (j' := offToBase (paramTuple x M.map) (AlgHom.id k A))
    (g := graphsComplementMap (algHomEquivSpec (AlgHom.id k A)) (paramTuple x M.map)
      (paramTuple (paramTuple x M.map) (AlgHom.id k A)) fun _ ↦ rfl) (by
        rw [graphsComplementMap_ι, Modification.whiskerLeft_algHomEquivSpec_id, Category.comp_id])
      (by rw [offToBase, graphsComplementMap_ι_assoc, offToBase, Category.assoc]) M.off
  exact ⟨off, fun hc _ ha ↦ ha.fibre θ hoff hc, hoff⟩

end MainEquivalence
