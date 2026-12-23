import Canon.Lemmas.MainEquivalence.Parabolic.LeviFamilies
import Canon.Lemmas.MainEquivalence.Parabolic.ReducedModifications

/-!
# Modifications of isomorphic torsors

An isomorphism of torsors moves their modifications. In particular a modification of a torsor that
is induced along a composite of two homomorphisms is one of the torsor that is induced in two steps.

## Main definition

* `LanglandsStatement.Modification.ofIso`: a modification of an isomorphic torsor.

## Main results

* `MainEquivalence.exists_iso_isPush`: modifications of a torsor that is induced in two steps.
* `MainEquivalence.HasPolesLE.ofIso`: their poles.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  LanglandsSpectral AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement
  LanglandsTheory.BunPicard

section Restriction

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {U Y : Over B} {P P' : SchemeTorsor G Y}
  (θ : P ≅ P') (j : U ⟶ Y)

/-- The restriction of an isomorphism of torsors. -/
def AlgebraicGeometry.SchemeTorsor.restrictIso : MapOver (𝟙 U) (P.pullback j) (P'.pullback j) :=
  (MapOver.ofIso θ).restrict (𝟙 U) (by simp)

variable {j} in
@[reassoc]
theorem AlgebraicGeometry.SchemeTorsor.restrictIso_hom_symm :
    (restrictIso θ j).hom ≫ (restrictIso θ.symm j).hom = 𝟙 _ := by
  refine (P.isPullback_pullbackFst _).hom_ext ?_ ?_
  · rw [Category.assoc, restrictIso, restrictIso, MapOver.restrict_hom_fst,
      MapOver.restrict_hom_fst_assoc, Category.id_comp]
    refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
    exact (SchemeTorsor.comp_hom _ _).symm.trans
      ((congrArg SchemeTorsor.Hom.hom θ.hom_inv_id).trans (SchemeTorsor.id_hom _))
  · rw [Category.assoc, restrictIso, restrictIso, MapOver.restrict_hom_proj,
      MapOver.restrict_hom_proj_assoc, Category.comp_id, Category.comp_id, Category.id_comp]

end Restriction

namespace LanglandsStatement.Modification

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {I : Type u} [Fintype I]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {R : Type u} [CommRing R] [Algebra k R]
  {A : Type u} [CommRing A] [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P P' : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}

/-- A modification of an isomorphic torsor. -/
def ofIso (θ : P ≅ P') (m : Modification A x P') : Modification A x P where
  map := m.map
  source := m.source
  off := (restrictIso θ _).compOver m.off (Category.id_comp _)

theorem ofIso_ofIso_symm (θ : P ≅ P') (m : Modification A x P) : (m.ofIso θ.symm).ofIso θ = m := by
  obtain ⟨f, N, off⟩ := m
  exact congrArg (Modification.mk f N) (MapOver.ext (restrictIso_hom_symm_assoc θ off.hom))

/-- Isomorphisms of torsors keep inverse images of modifications. -/
theorem IsPush.ofIso [IsSeparated X.hom] {g : A →ₐ[k] B} {m : Modification A x P'}
    {m' : Modification B x P'} (h : m.IsPush g m') (θ : P ≅ P') :
    (m.ofIso θ).IsPush g (m'.ofIso θ) := by
  obtain ⟨f, N, off⟩ := m
  obtain ⟨f', N', off'⟩ := m'
  obtain ⟨(hg : g.comp f = f'), (n : MapOver (X ◁ algHomEquivSpec g) N' N),
    (hn : off'.hom ≫ n.hom = (offMap x P' hg).hom ≫ off.hom)⟩ := h
  have h : (restrictIso θ (offToBase x f')).hom ≫ (offMap x P' hg).hom =
      (offMap x P hg).hom ≫ (restrictIso θ (offToBase x f)).hom := by
    refine (P'.isPullback_pullbackFst _).hom_ext ?_ ?_
    · rw [Category.assoc, offMap_hom_fst, Category.assoc, restrictIso, restrictIso,
        MapOver.restrict_hom_fst, MapOver.restrict_hom_fst, offMap_hom_fst_assoc]
    · rw [Category.assoc, (offMap x P' hg).isPullback.w, Category.assoc, restrictIso, restrictIso,
        MapOver.restrict_hom_proj, MapOver.restrict_hom_proj_assoc, Category.comp_id,
        Category.id_comp, (offMap x P hg).isPullback.w]
  have key : ((restrictIso θ (offToBase x f')).hom ≫ off'.hom) ≫ n.hom =
      (offMap x P hg).hom ≫ (restrictIso θ (offToBase x f)).hom ≫ off.hom := by
    rw [Category.assoc, hn, reassoc_of% h]
  exact ⟨hg, n, key⟩

end LanglandsStatement.Modification

namespace MainEquivalence

/-- Maps out of the restriction of an induced torsor are determined on the torsor. -/
theorem mapOver_ext_of_pullback {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] {π : G ⟶ G'}
    [IsMonHom π] [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]
    {U Y Z : Over B} {E : SchemeTorsor G Y} {j : U ⟶ Y} {F : SchemeTorsor G' Z} {f : U ⟶ Z}
    {m n : MapOver f ((inducedAlong π E).pullback j) F}
    (h : ∀ {q : (E.pullback j).tot ⟶ ((inducedAlong π E).pullback j).tot},
      q ≫ (inducedAlong π E).pullbackFst j = E.pullbackFst j ≫ toInducedAlong π E →
        q ≫ ((inducedAlong π E).pullback j).proj = (E.pullback j).proj → q ≫ m.hom = q ≫ n.hom) :
    m.hom = n.hom := by
  let a := inducedMapOver π (MapOver.ofPullback E j)
  let l := (MapOver.ofPullback (inducedAlong π E) j).lift a (𝟙 U) (Category.id_comp _)
  have : IsIso l.hom := IsPullback.isIso_fst_of_isIso l.isPullback
  have hl : l.hom ≫ (inducedAlong π E).pullbackFst j = a.hom := MapOver.lift_hom_fst ..
  have h₁ := h (q := toInducedAlong π _ ≫ l.hom)
    (by rw [Category.assoc, hl, toInducedAlong_inducedMapOver]; rfl)
    (by rw [Category.assoc, l.isPullback.w, Category.comp_id, toInducedAlong_proj])
  refine (cancel_epi l.hom).1 (congrArg MapOver.hom (SatakeTheory.Tori.mapOver_ext_of_induced π
    (m := l.compOver m (Category.id_comp _)) (n := l.compOver n (Category.id_comp _)) ?_))
  exact (Category.assoc _ _ _).symm.trans (h₁.trans (Category.assoc _ _ _))

section Composite

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Fintype I] {G M N : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj M] [GrpObj N]
  {i : M ⟶ G} {r : G ⟶ N} [IsMonHom i] [IsMonHom r] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] [IsAffineHom N.hom] [Flat N.hom]
  [LocallyOfFinitePresentation N.hom] {R : Type u} [CommRing R] [Algebra k R]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}

/-- The modification of the torsor induced along a composite is the one induced in two steps. -/
theorem isPush_inducedModification_comp {A : Type u} [CommRing A] [Algebra k A]
    {Q : SchemeTorsor M (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {θ : inducedAlong (i ≫ r) Q ≅ inducedAlong r (inducedAlong i Q)}
    (hθ : toInducedAlong (i ≫ r) Q ≫ θ.hom.hom = toInducedAlong i Q ≫ toInducedAlong r _)
    (m : Modification A x Q) : Modification.IsPush (AlgHom.id k A)
      ((inducedModification r (inducedModification i m)).ofIso θ)
      (inducedModification (i ≫ r) m) := by
  obtain ⟨f, T, off⟩ := m
  obtain ⟨n, hn⟩ := SatakeTheory.Tori.exists_inducedComposite i r T
    (f := X ◁ algHomEquivSpec (AlgHom.id k A)) Modification.whiskerLeft_algHomEquivSpec_id
  have hg : (AlgHom.id k A).comp f = f := AlgHom.id_comp f
  refine ⟨hg, n, ?_⟩
  have key : (inducedOff (i ≫ r) off).hom ≫ n.hom = (restrictIso θ (offToBase x f)).hom ≫
      (inducedOff r (inducedOff i off)).hom := by
    refine mapOver_ext_of_pullback (f := graphsComplementι (paramTuple x f))
      (m := (inducedOff (i ≫ r) off).compOver n
        (by rw [Modification.whiskerLeft_algHomEquivSpec_id, Category.comp_id]))
      (n := (restrictIso θ (offToBase x f)).compOver (inducedOff r (inducedOff i off))
        (Category.id_comp _)) fun {q} h₁ h₂ ↦ ?_
    let p := ((inducedAlong i Q).isPullback_pullbackFst (offToBase x f)).lift
      (Q.pullbackFst _ ≫ toInducedAlong i Q) (Q.pullback _).proj (by
        rw [Category.assoc, toInducedAlong_proj]
        exact (Q.isPullback_pullbackFst _).w)
    have h₃ : p ≫ (inducedAlong i Q).pullbackFst _ = Q.pullbackFst _ ≫ toInducedAlong i Q :=
      IsPullback.lift_fst ..
    have h₄ : p ≫ ((inducedAlong i Q).pullback _).proj = (Q.pullback _).proj :=
      IsPullback.lift_snd ..
    have h₅ := comp_inducedOff (i ≫ r) off (p := 𝟙 _) (q := q) (by rw [h₁, Category.id_comp])
      (by rw [h₂, Category.id_comp])
    have h₆ := comp_inducedOff i off (p := 𝟙 _) (q := p) (by rw [h₃, Category.id_comp])
      (by rw [h₄, Category.id_comp])
    have h₇ := comp_inducedOff r (inducedOff i off) (p := p)
      (q := q ≫ (restrictIso θ (offToBase x f)).hom) (by
        rw [Category.assoc, restrictIso, MapOver.restrict_hom_fst, reassoc_of% h₁, reassoc_of% h₃]
        exact congrArg (_ ≫ ·) hθ) (by
        rw [Category.assoc, restrictIso, MapOver.restrict_hom_proj, Category.comp_id, h₂, h₄])
    change q ≫ (inducedOff (i ≫ r) off).hom ≫ n.hom =
      q ≫ (restrictIso θ (offToBase x f)).hom ≫ (inducedOff r (inducedOff i off)).hom
    rw [← Category.assoc, h₅, ← Category.assoc q, h₇, Category.assoc, Category.assoc,
      Category.id_comp, hn, reassoc_of% h₆]
  refine key.trans ((Category.id_comp _).symm.trans (congrArg (· ≫ _) ?_))
  exact (Modification.offMap_id hg).symm

/-- **A torsor induced along a composite** is the one induced in two steps: its modifications that
come from the middle torsor and there from the first one come from the first one. -/
theorem exists_iso_isPush {π : M ⟶ N} [IsMonHom π] (h : i ≫ r = π)
    (Q : SchemeTorsor M (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))) :
    ∃ θ : inducedAlong π Q ≅ inducedAlong r (inducedAlong i Q),
      ∀ {A : Type u} [CommRing A] [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]
        {f : A →ₐ[k] B} {g : Modification A x (inducedAlong π Q)}
        {m : Modification B x (inducedAlong i Q)} {m' : Modification B x Q},
        (g.ofIso θ.symm).IsPush f (inducedModification r m) →
        m.IsPush (AlgHom.id k B) (inducedModification i m') →
        g.IsPush f (inducedModification π m') := by
  subst h
  obtain ⟨θ, hθ⟩ := SatakeTheory.Tori.exists_inducedComposite i r Q rfl
  refine ⟨θ.toIso rfl, fun {A _ _ B _ _ f g m m'} h₁ h₂ ↦ ?_⟩
  have h₃ := (h₁.comp (isPush_inducedModification r h₂)).ofIso (θ.toIso rfl)
  rw [Modification.ofIso_ofIso_symm] at h₃
  exact h₃.comp (isPush_inducedModification_comp (θ := θ.toIso rfl) hθ m')

end Composite

/-- Isomorphisms of torsors keep the poles of modifications. -/
theorem HasPolesLE.ofIso {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
    {L : Type u} [CommRing L] [HopfAlgebra k L] {A : Type u} [CommRing A] [Algebra k A]
    {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)} {n : ℕ} {d : Fin n → Fin n → L}
    {P P' : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} (hd : FDComod.IsComatrix (k := k) d) {a : I → ℤ}
    {m : Modification A x P'} (h : HasPolesLE a d m.off) (θ : P ≅ P') :
    HasPolesLE a d (m.ofIso θ).off := by
  obtain ⟨f, N, off⟩ := m
  have hid {Y : Over (Spec (CommRingCat.of k))}
      {T T' : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k))) Y} (e : T ≅ T') :
      ∃ j : TorsorMapAlong (BialgHom.id k L) T T', j.hom = e.hom.hom :=
    ⟨⟨e.hom.hom, e.hom.hom_proj, by
      have h : algHomEquivSpec (BialgHom.id k L : L →ₐ[k] L) = 𝟙 _ := algHomEquivSpec_id
      rw [h, Category.comp_id]
      exact e.hom.act_hom⟩, rfl⟩
  obtain ⟨j, hj⟩ := hid θ
  obtain ⟨j', hj'⟩ := hid (Iso.refl N)
  refine HasPolesLE.of_torsorMapAlong (off := off) (r := BialgHom.id k L) j j'
    (fun {T p q} h₁ h₂ ↦ ?_) hd h
  have h₃ : q = p ≫ (restrictIso θ (offToBase x f)).hom := by
    refine (P'.isPullback_pullbackFst _).hom_ext ?_ ?_
    · rw [h₁, Category.assoc, restrictIso, MapOver.restrict_hom_fst, hj]
      rfl
    · rw [h₂, Category.assoc, restrictIso, MapOver.restrict_hom_proj, Category.comp_id]
  have h₄ : (Iso.refl N).hom.hom = 𝟙 N.tot := SchemeTorsor.id_hom N
  rw [h₃, hj', h₄, Category.comp_id]
  exact Category.assoc _ _ _

end MainEquivalence
