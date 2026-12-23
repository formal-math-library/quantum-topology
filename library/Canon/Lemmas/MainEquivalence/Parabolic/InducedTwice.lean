import Canon.Lemmas.MainEquivalence.Parabolic.LeviFamilies
import Canon.Lemmas.SatakeTheory.Tori.InducedComposite

/-!
# Torsors induced along a section

Let `M → G → M` be maps of affine groups whose composite is the identity. A torsor under `M` is that
of the torsor under `G` which it induces. For a torsor under `G` that is induced from `M`, every
modification gives one of the torsor under `M`.

## Main results

* `MainEquivalence.inducedTwiceIso`: a torsor under `M` is that of the torsor which it induces.
* `MainEquivalence.leviPart`, `MainEquivalence.isPush_leviPart`: the modification under `M`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  LanglandsSpectral AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement
  LanglandsTheory.BunPicard

namespace MainEquivalence

section Torsors

variable {B : Scheme.{u}} {G M : Over B} [GrpObj G] [GrpObj M] {i : M ⟶ G} {r : G ⟶ M}
  [IsMonHom i] [IsMonHom r] [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] (h : i ≫ r = 𝟙 M)
  {Y : Over B} (N : SchemeTorsor M Y)

/-- A torsor under `M` is that of the torsor which it induces along a section `M → G`. -/
def inducedTwiceIso : N ≅ inducedAlong r (inducedAlong i N) :=
  have hp : (toInducedAlong i N ≫ toInducedAlong r (inducedAlong i N)) ≫
      (inducedAlong r (inducedAlong i N)).proj = N.proj ≫ 𝟙 Y := by simp
  have ha := (SatakeTheory.Tori.act_toInducedAlong_toInducedAlong i r N).trans
    (congrArg (fun f ↦ lift _ (snd _ _ ≫ f) ≫ _) h)
  MapOver.toIso (f := 𝟙 Y)
    ⟨_, isPullback_of_equivariant _ hp (by simpa using ha), by simpa using ha⟩ rfl

theorem inducedTwiceIso_hom : (inducedTwiceIso h N).hom.hom =
    toInducedAlong i N ≫ toInducedAlong r (inducedAlong i N) :=
  rfl

@[reassoc]
theorem inducedTwiceIso_inv_comp :
    (inducedTwiceIso h N).inv.hom ≫ toInducedAlong i N ≫ toInducedAlong r (inducedAlong i N) =
      𝟙 _ := by
  rw [← inducedTwiceIso_hom h, ← SchemeTorsor.comp_hom, Iso.inv_hom_id, SchemeTorsor.id_hom]

@[reassoc]
theorem comp_inducedTwiceIso_inv :
    toInducedAlong i N ≫ toInducedAlong r (inducedAlong i N) ≫ (inducedTwiceIso h N).inv.hom =
      𝟙 _ := by
  rw [← Category.assoc, ← inducedTwiceIso_hom h, ← SchemeTorsor.comp_hom, Iso.hom_inv_id,
    SchemeTorsor.id_hom]

end Torsors

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {I : Type u} [Fintype I]
  {G M : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj M] {i : M ⟶ G} {r : G ⟶ M}
  [IsMonHom i] [IsMonHom r] [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {R : Type u} [CommRing R]
  [Algebra k R] {A : Type u} [CommRing A] [Algebra k A]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {Q : SchemeTorsor M (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}

section Induced

variable {f : R →ₐ[k] A} {N : SchemeTorsor M (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  (off : MapOver (graphsComplementι (paramTuple x f)) (Q.pullback (offToBase x f)) N)
  {T : Over (Spec (CommRingCat.of k))} {p : T ⟶ (Q.pullback (offToBase x f)).tot}
  {q : T ⟶ ((inducedAlong i Q).pullback (offToBase x f)).tot}
  {q' : T ⟶ ((inducedAlong r (inducedAlong i Q)).pullback (offToBase x f)).tot}

/-- The identification of the torsors induced in two steps extends that of the torsors. -/
theorem comp_inducedOff_inducedOff
    (h : q' ≫ (inducedAlong r _).pullbackFst _ = p ≫ Q.pullbackFst _ ≫ toInducedAlong i Q ≫
      toInducedAlong r (inducedAlong i Q))
    (h' : q' ≫ ((inducedAlong r (inducedAlong i Q)).pullback _).proj = p ≫ (Q.pullback _).proj) :
    q' ≫ (inducedOff r (inducedOff i off)).hom =
      p ≫ off.hom ≫ toInducedAlong i N ≫ toInducedAlong r _ := by
  let q := ((inducedAlong i Q).isPullback_pullbackFst (offToBase x f)).lift
    (p ≫ Q.pullbackFst _ ≫ toInducedAlong i Q) (p ≫ (Q.pullback _).proj) (by
      rw [Category.assoc, Category.assoc, toInducedAlong_proj, Category.assoc]
      exact congrArg (p ≫ ·) (Q.isPullback_pullbackFst _).w)
  have h₁ : q ≫ (inducedAlong i Q).pullbackFst _ = p ≫ Q.pullbackFst _ ≫ toInducedAlong i Q :=
    IsPullback.lift_fst ..
  have h₂ : q ≫ ((inducedAlong i Q).pullback _).proj = p ≫ (Q.pullback _).proj :=
    IsPullback.lift_snd ..
  rw [comp_inducedOff r (inducedOff i off) (p := q) (by rw [reassoc_of% h₁, h]) (h'.trans h₂.symm),
    ← Category.assoc q, comp_inducedOff i off h₁ h₂]
  simp

/-- The reductions of the torsors induced in a modification agree off the graphs. -/
theorem comp_inducedOff_comp_reduction (h : i ≫ r = 𝟙 M)
    (h₁ : q ≫ (inducedAlong i Q).pullbackFst _ = q' ≫ (inducedAlong r _).pullbackFst _ ≫
      (inducedTwiceIso h Q).inv.hom ≫ toInducedAlong i Q)
    (h₂ : q ≫ ((inducedAlong i Q).pullback _).proj = q' ≫ ((inducedAlong r _).pullback _).proj) :
    q' ≫ (inducedOff r (inducedOff i off)).hom ≫ (inducedTwiceIso h N).inv.hom ≫
      toInducedAlong i N = q ≫ (inducedOff i off).hom := by
  let p := (Q.isPullback_pullbackFst (offToBase x f)).lift
    (q' ≫ (inducedAlong r _).pullbackFst _ ≫ (inducedTwiceIso h Q).inv.hom)
    (q' ≫ ((inducedAlong r _).pullback _).proj) (by
      rw [Category.assoc, Category.assoc, SchemeTorsor.Hom.hom_proj, Category.assoc]
      exact congrArg (q' ≫ ·) ((inducedAlong r _).isPullback_pullbackFst _).w)
  have h₃ : p ≫ Q.pullbackFst _ = q' ≫ (inducedAlong r _).pullbackFst _ ≫
      (inducedTwiceIso h Q).inv.hom := IsPullback.lift_fst ..
  have h₄ : p ≫ (Q.pullback _).proj = q' ≫ ((inducedAlong r _).pullback _).proj :=
    IsPullback.lift_snd ..
  rw [comp_inducedOff i off (h₁.trans (by rw [reassoc_of% h₃])) (h₂.trans h₄.symm),
    ← Category.assoc, comp_inducedOff_inducedOff off (p := p) (by
      rw [reassoc_of% h₃, inducedTwiceIso_inv_comp, Category.comp_id]) h₄.symm]
  simp only [Category.assoc]
  rw [comp_inducedTwiceIso_inv_assoc]

end Induced

variable (h : i ≫ r = 𝟙 M)

section Off

variable {f : R →ₐ[k] A} {N : SchemeTorsor G (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  (off : MapOver (graphsComplementι (paramTuple x f)) ((inducedAlong i Q).pullback (offToBase x f))
    N)

/-- The identification of the torsors under `M`, for a torsor which is induced from one. -/
def leviOff : MapOver (graphsComplementι (paramTuple x f)) (Q.pullback (offToBase x f))
    (inducedAlong r N) :=
  ((MapOver.ofIso (inducedTwiceIso h Q)).restrict (𝟙 _) (by simp)).compOver (inducedOff r off)
    (Category.id_comp _)

theorem inducedOff_leviOff : (inducedOff r (inducedOff i (leviOff h off))).hom =
    (inducedOff r off).hom ≫ toInducedAlong i _ ≫ toInducedAlong r _ := by
  let θ := (MapOver.ofIso (inducedTwiceIso h Q)).restrict (j := offToBase x f)
    (j' := offToBase x f) (𝟙 _) (by simp)
  let p := (Q.isPullback_pullbackFst (offToBase x f)).lift
    ((inducedAlong r (inducedAlong i Q)).pullbackFst _ ≫ (inducedTwiceIso h Q).inv.hom)
    ((inducedAlong r (inducedAlong i Q)).pullback _).proj (by
      rw [Category.assoc, SchemeTorsor.Hom.hom_proj]
      exact ((inducedAlong r _).isPullback_pullbackFst _).w)
  have h₁ : p ≫ Q.pullbackFst _ = (inducedAlong r (inducedAlong i Q)).pullbackFst _ ≫
      (inducedTwiceIso h Q).inv.hom := IsPullback.lift_fst ..
  have h₂ : p ≫ (Q.pullback _).proj = ((inducedAlong r (inducedAlong i Q)).pullback _).proj :=
    IsPullback.lift_snd ..
  have hp : p ≫ θ.hom = 𝟙 _ := by
    refine ((inducedAlong r _).isPullback_pullbackFst _).hom_ext ?_ ?_
    · rw [Category.assoc, MapOver.restrict_hom_fst, reassoc_of% h₁, Category.id_comp]
      exact (congrArg (_ ≫ ·) (inducedTwiceIso_inv_comp h Q)).trans (Category.comp_id _)
    · rw [Category.assoc, MapOver.restrict_hom_proj, Category.comp_id, h₂, Category.id_comp]
  have h₃ := comp_inducedOff_inducedOff (i := i) (r := r) (leviOff h off) (p := p) (q' := 𝟙 _)
    (by rw [reassoc_of% h₁, inducedTwiceIso_inv_comp]; simp) (by rw [h₂, Category.id_comp])
  have h₄ : p ≫ (leviOff h off).hom = (inducedOff r off).hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp).trans (Category.id_comp _))
  rw [← h₄, Category.assoc, ← h₃, Category.id_comp]

end Off

/-- The modification of a torsor under `M` of a modification of the torsor induced from it. -/
def leviPart (m : Modification A x (inducedAlong i Q)) : Modification A x Q :=
  ⟨m.map, inducedAlong r m.source, leviOff h m.off⟩

variable [IsSeparated X.hom]

/-- The modification under `M` of the modification induced from the one under `M`. -/
theorem isPush_leviPart (m : Modification A x (inducedAlong i Q)) :
    Modification.IsPush (AlgHom.id k A)
      (inducedModification r (inducedModification i (leviPart h m))) (inducedModification r m) := by
  let N := inducedAlong r m.source
  have h₁ : (offMap x (inducedAlong r (inducedAlong i Q)) (AlgHom.id_comp m.map)).hom = 𝟙 _ :=
    Modification.offMap_id _
  exact ⟨AlgHom.id_comp _, (MapOver.ofIso (inducedTwiceIso h N)).compOver (.idMap _ rfl)
    (by rw [Category.comp_id, Modification.whiskerLeft_algHomEquivSpec_id]),
    (congrArg ((inducedOff r m.off).hom ≫ ·) (Category.comp_id _)).trans
      ((inducedOff_leviOff h m.off).symm.trans ((Category.id_comp _).symm.trans
        (congrArg (· ≫ _) h₁.symm)))⟩

end MainEquivalence
