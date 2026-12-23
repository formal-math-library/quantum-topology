import Canon.Lemmas.LanglandsSpectral.LS.GroupResidueDuality
import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalBundle
import Canon.Lemmas.MainEquivalence.Parabolic.LeviFamilies
import Canon.Lemmas.MainEquivalence.Parabolic.ReducedModifications
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup

/-!
# Modifications whose source has a reduction

A modification of a torsor that has a reduction along a map of groups is one of the torsor induced
by the reduction, with the same poles. If it comes from a modification of the reduction, then its
source has a reduction that agrees with the given one off the points.

## Main definitions and results

* `MainEquivalence.ReducesTo`, `MainEquivalence.ReducesAlong`: the source has a reduction that
  extends that of the torsor.
* `MainEquivalence.exists_mapOver_reducesTo`: the modification of the induced torsor.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard
open HopfAlgebra.BorelTorus

namespace MainEquivalence

section Along

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R] {A : Type u} [CommRing A]
  [Algebra k A] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {Q : SchemeTorsor (hopfGroup k H₁) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {P : SchemeTorsor (hopfGroup k H₂) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}

/-- The source of a modification has the reduction `S` along a map of groups, and `S` agrees with
the reduction of the torsor off the points. -/
def ReducesTo (u : TorsorMapAlong φ Q P) (M : Modification A x P)
    (S : SchemeTorsor (hopfGroup k H₁) (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))) : Prop :=
  ∃ (o : MapOver (graphsComplementι (paramTuple x M.map)) (Q.pullback (offToBase x M.map)) S)
    (w : TorsorMapAlong φ S M.source),
    o.hom ≫ w.hom = (u.pullback (offToBase x M.map)).hom ≫ M.off.hom

/-- The source of a modification has a reduction along a map of groups that agrees with that of the
torsor off the points. -/
def ReducesAlong (u : TorsorMapAlong φ Q P) (M : Modification A x P) : Prop :=
  ∃ S, ReducesTo u M S

end Along

section Induced

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Fintype I] {G G' : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj G']
  {R : Type u} [CommRing R] [Algebra k R] {A : Type u} [CommRing A] [Algebra k A] {B : Type u}
  [CommRing B] [Algebra k B] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {Q : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {E P : SchemeTorsor G' (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}

/-- A map of torsors off the points is compatible with inverse images. -/
theorem comp_offMap_restrict (θ : MapOver (𝟙 _) E P) {f : R →ₐ[k] A} {g : A →ₐ[k] B}
    {f' : R →ₐ[k] B} (hg : g.comp f = f') (h₀ : 𝟙 _ ≫ offToBase x f = offToBase x f ≫ 𝟙 _)
    {T : Over (Spec (CommRingCat.of k))} {q : T ⟶ (E.pullback (offToBase x f')).tot}
    {v : T ⟶ (P.pullback (offToBase x f')).tot}
    (h : q ≫ E.pullbackFst _ ≫ θ.hom = v ≫ P.pullbackFst _)
    (h' : q ≫ (E.pullback _).proj = v ≫ (P.pullback _).proj) :
    q ≫ (offMap x E hg).hom ≫ (θ.restrict (𝟙 _) h₀).hom = v ≫ (offMap x P hg).hom := by
  refine (P.isPullback_pullbackFst (offToBase x f)).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, MapOver.restrict_hom_fst, offMap_hom_fst_assoc, h,
      Category.assoc, offMap_hom_fst]
  · rw [Category.assoc, Category.assoc, MapOver.restrict_hom_proj, Category.comp_id,
      (offMap x E hg).isPullback.w, reassoc_of% h', Category.assoc, (offMap x P hg).isPullback.w]

variable {π : G ⟶ G'} [IsMonHom π] [IsAffineHom G'.hom] [Flat G'.hom]
  [LocallyOfFinitePresentation G'.hom]

/-- A modification that comes from the torsor of a reduction has a source with a reduction. -/
theorem exists_mapOver_of_isPush (θ : MapOver (𝟙 _) (inducedAlong π Q) P) (M : Modification A x P)
    (h₀ : 𝟙 _ ≫ offToBase x M.map = offToBase x M.map ≫ 𝟙 _) {f : A →ₐ[k] B}
    {m : Modification B x Q}
    (h : Modification.IsPush f
      ⟨M.map, M.source, (θ.restrict (𝟙 _) h₀).compOver M.off (Category.id_comp _)⟩
      (inducedModification π m))
    {v : (Q.pullback (offToBase x (f.comp M.map))).tot ⟶
      (P.pullback (offToBase x (f.comp M.map))).tot}
    (hv : v ≫ P.pullbackFst _ = Q.pullbackFst _ ≫ toInducedAlong π Q ≫ θ.hom)
    (hv' : v ≫ (P.pullback _).proj = (Q.pullback _).proj) :
    ∃ (o : MapOver (graphsComplementι (paramTuple x (f.comp M.map)))
        (Q.pullback (offToBase x (f.comp M.map))) m.source)
      (n : MapOver (𝟙 _) (inducedAlong π m.source) (M.source.pullback (X ◁ algHomEquivSpec f))),
      o.hom ≫ toInducedAlong π m.source ≫ n.hom = v ≫ (M.push f).off.hom := by
  obtain ⟨g', S, o⟩ := m
  obtain ⟨hg, n, hn⟩ := h
  change f.comp M.map = g' at hg
  subst hg
  let n₁ : MapOver (X ◁ algHomEquivSpec f) (inducedAlong π S) M.source := n
  let n' := (MapOver.ofPullback M.source (X ◁ algHomEquivSpec f)).lift n₁ (𝟙 _)
    (Category.id_comp _)
  obtain ⟨q, hq, hq'⟩ := ((inducedAlong π Q).isPullback_pullbackFst
    (offToBase x (f.comp M.map))).exists_lift (Q.pullbackFst _ ≫ toInducedAlong π Q)
    (Q.pullback _).proj (by
      rw [Category.assoc, toInducedAlong_proj, (Q.isPullback_pullbackFst _).w])
  have h₁ := comp_offMap_restrict (q := q) (v := v) θ (f := M.map) (g := f) rfl h₀ (by
    rw [reassoc_of% hq, hv]) (hq'.trans hv'.symm)
  have h₂ : q ≫ (inducedOff π o).hom = 𝟙 _ ≫ o.hom ≫ toInducedAlong π S :=
    comp_inducedOff π o (hq.trans (Category.id_comp _).symm) (hq'.trans (Category.id_comp _).symm)
  have h₃ : n'.hom ≫ M.source.pullbackFst (X ◁ algHomEquivSpec f) = n₁.hom :=
    MapOver.lift_hom_fst _ _ _ _
  have h₄ : (M.push f).off.hom ≫ M.source.pullbackFst (X ◁ algHomEquivSpec f) =
      (offMap x P (f := M.map) (g := f) rfl).hom ≫ M.off.hom := MapOver.lift_hom_fst _ _ _ rfl
  have h₅ : (inducedOff π o).hom ≫ n₁.hom = (offMap x (inducedAlong π Q) (f := M.map) (g := f)
      rfl).hom ≫ (θ.restrict (𝟙 _) h₀).hom ≫ M.off.hom := hn
  rw [Category.id_comp] at h₂
  refine ⟨o, n', (M.source.isPullback_pullbackFst (X ◁ algHomEquivSpec f)).hom_ext ?_ ?_⟩
  · rw [Category.assoc, Category.assoc, h₃, ← reassoc_of% h₂, h₅, reassoc_of% h₁]
    exact ((Category.assoc _ _ _).trans (congrArg (v ≫ ·) h₄)).symm
  · have h₆ : (M.push f).off.hom ≫ (M.source.pullback (X ◁ algHomEquivSpec f)).proj =
        (P.pullback (offToBase x (f.comp M.map))).proj ≫ graphsComplementι _ :=
      (M.push f).off.isPullback.w
    rw [Category.assoc, Category.assoc, n'.isPullback.w, Category.comp_id, toInducedAlong_proj,
      o.isPullback.w, ← reassoc_of% hv']
    exact ((Category.assoc _ _ _).trans (congrArg (v ≫ ·) h₆)).symm

end Induced

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver isMonHom_algHomEquivSpec

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CommRing H₁] [HopfAlgebra k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R] {A : Type u} [CommRing A]
  [Algebra k A] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {Q : SchemeTorsor (hopfGroup k H₁) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {P : SchemeTorsor (hopfGroup k H₂) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}

/-- **Modifications of a torsor with a reduction** as modifications of the induced torsor, with the
reduction of the source. -/
theorem exists_mapOver_reducesTo (u : TorsorMapAlong φ Q P) (M : Modification A x P) :
    ∃ off : MapOver (graphsComplementι (paramTuple x M.map))
        ((inducedAlong (groupMap φ) Q).pullback (offToBase x M.map)) M.source,
      (∀ {n : ℕ} {c : Fin n → Fin n → H₂} (_ : FDComod.IsComatrix (k := k) c) {a : I → ℤ},
        HasPolesLE a c M.off → HasPolesLE a c off) ∧
      ∀ {B : Type u} [CommRing B] [Algebra k B] {f : A →ₐ[k] B} {m : Modification B x Q},
        Modification.IsPush f ⟨M.map, M.source, off⟩ (inducedModification (groupMap φ) m) →
          ReducesTo u (M.push f) m.source := by
  obtain ⟨θ, hθ⟩ := SatakeTheory.Tori.exists_mapOver_of_equivariant (groupMap φ) rfl u.hom u.hom_proj
    u.act_hom
  let κ := θ.restrict (j := offToBase x M.map) (j' := offToBase x M.map) (𝟙 _)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  refine ⟨κ.compOver M.off (Category.id_comp _), fun {_ c} hc {a} h ↦ ?_, fun {B _ _ f m} h ↦ ?_⟩
  · have hid : algHomEquivSpec ((BialgHom.id k H₂ : H₂ →ₐc[k] H₂) : H₂ →ₐ[k] H₂) = 𝟙 _ :=
      algHomEquivSpec_id
    refine HasPolesLE.of_torsorMapAlong (r := BialgHom.id k H₂) (off := M.off)
      ⟨θ.hom, θ.isPullback.w.trans (Category.comp_id _), ?_⟩ ⟨𝟙 _, Category.id_comp _, ?_⟩
      (fun {T p q} h h' ↦ ?_) hc h
    · rw [hid, Category.comp_id, θ.act_hom]
    · rw [hid, Category.comp_id, Category.comp_id, Category.comp_id, lift_fst_snd,
        Category.id_comp]
    · have h₁ : q = p ≫ κ.hom := (P.isPullback_pullbackFst (offToBase x M.map)).hom_ext
        (by rw [Category.assoc, MapOver.restrict_hom_fst, h])
        (by rw [Category.assoc, MapOver.restrict_hom_proj, Category.comp_id, h'])
      rw [h₁, Category.comp_id, Category.assoc]
      rfl
  · let v := u.pullback (offToBase x (f.comp M.map))
    obtain ⟨o, n, hn⟩ := exists_mapOver_of_isPush θ M _ h (v := v.hom) (by
      rw [hθ]
      exact (u.pullback_hom_pullbackFst _).symm) v.hom_proj
    let w : TorsorMapAlong φ m.source (M.source.pullback (X ◁ algHomEquivSpec f)) :=
      ⟨toInducedAlong _ m.source ≫ n.hom, by
        rw [Category.assoc, n.isPullback.w, Category.comp_id, toInducedAlong_proj], by
        rw [reassoc_of% act_toInducedAlong (groupMap φ) m.source, n.act_hom, comp_lift_assoc,
          lift_fst_assoc, lift_snd, Category.assoc]⟩
    have hw : w.hom = toInducedAlong _ m.source ≫ n.hom := rfl
    obtain ⟨c, hc⟩ : ∃ c, c = @CategoryStruct.comp.{u, u + 1} := ⟨_, rfl⟩
    refine ⟨o, w, ?_⟩
    rw [hw, ← hc]
    rw [← hc] at hn
    exact id hn

/-- Modifications of a torsor with a reduction have a source with a reduction if, as modifications
of the induced torsor, they come from it. -/
theorem exists_mapOver_inducedAlong (u : TorsorMapAlong φ Q P) (M : Modification A x P) :
    ∃ off : MapOver (graphsComplementι (paramTuple x M.map))
        ((inducedAlong (groupMap φ) Q).pullback (offToBase x M.map)) M.source,
      (∀ {n : ℕ} {c : Fin n → Fin n → H₂} (_ : FDComod.IsComatrix (k := k) c) {a : I → ℤ},
        HasPolesLE a c M.off → HasPolesLE a c off) ∧
      ∀ {B : Type u} [CommRing B] [Algebra k B] {f : A →ₐ[k] B} {m : Modification B x Q},
        Modification.IsPush f ⟨M.map, M.source, off⟩ (inducedModification (groupMap φ) m) →
          ReducesAlong u (M.push f) :=
  (exists_mapOver_reducesTo u M).imp fun _ h => ⟨h.1, fun h' => ⟨_, h.2 h'⟩⟩

end MainEquivalence
