import Canon.DerivedGeometry.ClassicalStack
import Canon.Lemmas.MainEquivalence.Parabolic.LeviModification

/-!
# Families of modifications that come from the Levi quotient

Let `P → M` be a map of affine groups with a section. Modifications of a torsor under `P` induce
modifications of its torsor under `M`. Conversely, a family of modifications under `M` over the
points of a prestack comes from a family under `P`, if its members are in bounded position.

## Main definitions and results

* `MainEquivalence.inducedModification`, with `MainEquivalence.isPush_inducedModification`: the
  modification of the induced torsors.
* `MainEquivalence.ContainsLattice.of_isPush`: the bound is kept by inverse images.
* `MainEquivalence.exists_leviModifications`: families of modifications under `P`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  LanglandsSpectral DerivedGeometry BeilinsonDrinfeldGrassmannian
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard

namespace MainEquivalence

section Induced

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Fintype I] {G M : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj M]
  (π : G ⟶ M) [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {R : Type u} [CommRing R] [Algebra k R] {A : Type u} [CommRing A] [Algebra k A]
  {B : Type u} [CommRing B] [Algebra k B] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}

/-- The modification of the induced torsors. -/
def inducedModification (m : Modification A x P) : Modification A x (inducedAlong π P) :=
  ⟨m.map, inducedAlong π m.source, inducedOff π m.off⟩

/-- Inverse images of modifications induce inverse images. -/
theorem isPush_inducedModification {g : A →ₐ[k] B} {m : Modification A x P}
    {m' : Modification B x P} (h : m.IsPush g m') :
    (inducedModification π m).IsPush g (inducedModification π m') := by
  obtain ⟨hg, n, hn⟩ := h
  refine ⟨hg, inducedMapOver π n, ?_⟩
  let a := inducedMapOver π (MapOver.ofPullback P (offToBase x m.map))
  let a' := inducedMapOver π (MapOver.ofPullback P (offToBase x m'.map))
  let l := a.lift (.ofPullback (inducedAlong π P) _) (𝟙 _) (Category.id_comp _)
  let l' := a'.lift (.ofPullback (inducedAlong π P) _) (𝟙 _) (Category.id_comp _)
  let o := inducedMapOver π (offMap x P hg)
  have hl : l'.hom ≫ o.hom = (offMap x (inducedAlong π P) hg).hom ≫ l.hom := by
    refine a.isPullback.hom_ext ?_ ?_
    · have h₁ : o.hom ≫ a.hom = a'.hom :=
        (congrArg MapOver.hom (inducedMapOver_compOver (offMap x P hg) (.ofPullback P _)
          (complementMap_toBase x hg))).symm.trans (congrArg (fun m ↦ (inducedMapOver π m).hom)
            (MapOver.ext (offMap_hom_fst hg)))
      rw [Category.assoc, h₁, MapOver.lift_hom_fst, Category.assoc, MapOver.lift_hom_fst]
      exact (offMap_hom_fst hg).symm
    · rw [Category.assoc, o.isPullback.w, reassoc_of% l'.isPullback.w, Category.assoc,
        l.isPullback.w, Category.comp_id]
      exact (offMap x (inducedAlong π P) hg).isPullback.w.symm
  have h₂ : (inducedMapOver π m'.off).hom ≫ (inducedMapOver π n).hom =
      o.hom ≫ (inducedMapOver π m.off).hom := by
    have h₃ := congrArg MapOver.hom (inducedMapOver_compOver (π := π) m'.off n rfl)
    have h₄ := congrArg MapOver.hom (inducedMapOver_compOver (π := π) (offMap x P hg) m.off
      (complementMap_ι x hg))
    exact h₃.symm.trans ((congrArg (fun m ↦ (inducedMapOver π m).hom) (MapOver.ext hn)).trans h₄)
  change (l'.hom ≫ (inducedMapOver π m'.off).hom) ≫ (inducedMapOver π n).hom =
    (offMap x (inducedAlong π P) hg).hom ≫ l.hom ≫ (inducedMapOver π m.off).hom
  rw [Category.assoc, h₂, reassoc_of% hl]

end Induced

section Bounds

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {L : Type u} [CommRing L] [HopfAlgebra k L] {A : Type u} [CommRing A] [Algebra k A]
  {B : Type u} [CommRing B] [Algebra k B] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {Q : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {n : ℕ} {d : Fin n → Fin n → L}

/-- **The bound of a modification by a lattice is kept by inverse images.** -/
theorem ContainsLattice.of_isPush (hc : FDComod.IsComatrix (k := k) d) {g : A →ₐ[k] B}
    {m : Modification A x Q} {m' : Modification B x Q} (h : ContainsLattice d m.off)
    (hp : m.IsPush g m') : ContainsLattice d m'.off := by
  obtain ⟨v, ψ, hψ, hle⟩ := h
  obtain ⟨v'⟩ := exists_affineRestriction m'.source (discι (paramTuple x m'.map))
  obtain ⟨ψ', hψ'⟩ := exists_isAffineModel m'.off v'
  obtain ⟨hg, n, hn⟩ := hp
  obtain ⟨b, hb⟩ := hψ.exists_change hg n hn hψ'
  let _ : Algebra (discRing (paramTuple x m.map)) (discRing (paramTuple x m'.map)) :=
    (discHom (paramTuple_comp hg)).toRingHom.toAlgebra
  refine ⟨v', ψ', hψ', ?_⟩
  rw [rowsImage_eq_span hc (fun _ ↦ rfl) ψ ψ' b (puncturedChange x Q hg) hb,
    rowsImage_eq_span hc (fun _ ↦ rfl) (discToPunctured x Q m.map) (discToPunctured x Q m'.map)
      (discChange x Q hg) (puncturedChange x Q hg) (puncturedChange_comm x Q hg)]
  exact Submodule.span_mono (Set.image_mono hle)

end Bounds

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H L : Type u} [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L] {i : H →ₐc[k] L}
  (r : L →ₐc[k] H) [IsMonHom (algHomEquivSpec (r : L →ₐ[k] H))]
  [IsAffineHom ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {n : ℕ} {d : Fin n → Fin n → L}

/-- **Families of bounded modifications of the torsor under `M` come from families of Levi
modifications.** -/
theorem exists_leviModifications {W : ClassicalPrestack k} (hir : ∀ a, i (r a) = a)
    (hd : KeepsIntegralPoints i r d) (hc : FDComod.IsComatrix (k := k) d)
    (hsec : ∀ {A : CommAlgCat.{u} k} (f : R →ₐ[k] A), ∃ σ : HomAlong i (AlgHom.id k _)
      (discTorsor x P f) (discTorsor x (inducedAlong (algHomEquivSpec (r : L →ₐ[k] H)) P) f),
        σ.toAlgHom.comp (discAlong r x P f).toAlgHom = AlgHom.id k _)
    (q : ∀ w : W.obj, Modification (W.p.obj w) x
      (inducedAlong (algHomEquivSpec (r : L →ₐ[k] H)) P))
    (hq : ∀ {w w' : W.obj} (φ : w ⟶ w'), (q w).IsPush (W.p.map φ).hom (q w'))
    (hb : ∀ w, ContainsLattice d (q w).off) :
    ∃ m : ∀ w : W.obj, Modification (W.p.obj w) x P,
      (∀ w, IsLeviModification i r (m w).off) ∧
      (∀ w, (q w).IsPush (AlgHom.id k _)
        (inducedModification (algHomEquivSpec (r : L →ₐ[k] H)) (m w))) ∧
      ∀ {w w' : W.obj} (φ : w ⟶ w'), (m w).IsPush (W.p.map φ).hom (m w') := by
  choose N o ho hp using fun w ↦ exists_isLeviModification r hir (hsec (q w).map) (q w).off
  refine ⟨fun w ↦ ⟨(q w).map, N w, o w⟩, ho, hp, fun {w w'} φ ↦ ?_⟩
  refine (ho w).isPush r hd hc (ho w') ((hb w').of_isPush hc (hp w')) ?_
  have h := ((hq φ).of_iso (hp w).symm).comp (hp w')
  rwa [AlgHom.id_comp] at h

end MainEquivalence
