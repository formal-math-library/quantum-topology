import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedStack
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.AlongRestriction
import Canon.Lemmas.LanglandsStatement.Hecke.ModificationDetermined
import Canon.Lemmas.MainEquivalence.Parabolic.InducedModification

/-!
# Modifications of torsors under a parabolic that come from its Levi quotient

Let `P → M` be a map of affine groups with a section, and let `P` also denote a torsor on a curve
times an affine base. Each modification of its torsor under `M` along a tuple of points comes from a
modification of `P` that is induced from `M` near the points. Between such modifications there are
the same maps as between those under `M`, as long as the latter are in bounded position.

## Main results

* `MainEquivalence.IsLeviModification`: the modifications induced from `M` near the points.
* `MainEquivalence.exists_isLeviModification`: existence over each modification under `M`.
* `MainEquivalence.IsLeviModification.isPush`: maps of Levi modifications.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard

namespace MainEquivalence

section Induced

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Fintype I] {G M : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj M]
  (π : G ⟶ M) [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {R : Type u} [CommRing R] [Algebra k R] {A : Type u} [CommRing A] [Algebra k A]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}

section Off

variable {f : R →ₐ[k] A} {N : SchemeTorsor G (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  (off : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N)

/-- The identification of the induced torsors off the graphs. -/
def inducedOff : MapOver (graphsComplementι (paramTuple x f))
    ((inducedAlong π P).pullback (offToBase x f)) (inducedAlong π N) :=
  ((inducedMapOver π (.ofPullback P _)).lift (.ofPullback (inducedAlong π P) _) (𝟙 _)
    (Category.id_comp _)).compOver (inducedMapOver π off) (Category.id_comp _)

omit [IsSeparated X.hom] in
/-- The identification of the induced torsors extends that of the torsors. -/
theorem comp_inducedOff {T : Over (Spec (CommRingCat.of k))}
    {p : T ⟶ (P.pullback (offToBase x f)).tot}
    {q : T ⟶ ((inducedAlong π P).pullback (offToBase x f)).tot}
    (h : q ≫ (inducedAlong π P).pullbackFst _ = p ≫ P.pullbackFst _ ≫ toInducedAlong π P)
    (h' : q ≫ ((inducedAlong π P).pullback _).proj = p ≫ (P.pullback _).proj) :
    q ≫ (inducedOff π off).hom = p ≫ off.hom ≫ toInducedAlong π N := by
  let a := inducedMapOver π (MapOver.ofPullback P (offToBase x f))
  let l := a.lift (.ofPullback (inducedAlong π P) _) (𝟙 _) (Category.id_comp _)
  have hl : q ≫ l.hom = p ≫ toInducedAlong π _ := a.isPullback.hom_ext
    (by
      rw [Category.assoc, MapOver.lift_hom_fst, Category.assoc, toInducedAlong_inducedMapOver]
      exact h)
    (by rw [Category.assoc, l.isPullback.w, Category.comp_id, h', Category.assoc,
      toInducedAlong_proj])
  change q ≫ l.hom ≫ (inducedMapOver π off).hom = _
  rw [reassoc_of% hl, toInducedAlong_inducedMapOver]

end Off

end Induced

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H L : Type u} [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L] {i : H →ₐc[k] L}
  (r : L →ₐc[k] H) [IsMonHom (algHomEquivSpec (r : L →ₐ[k] H))]
  [IsAffineHom ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  {A : Type u} [CommRing A] [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]
  (x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X))
  (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k))))

/-- The map to the induced torsor. -/
def alongInduced {Y : Over (Spec (CommRingCat.of k))}
    (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y) :
    TorsorMapAlong r P (inducedAlong (algHomEquivSpec (r : L →ₐ[k] H)) P) :=
  ⟨toInducedAlong _ P, toInducedAlong_proj _ P, act_toInducedAlong _ P⟩

/-- The map to the induced torsor on the disc. -/
def discAlong (f : R →ₐ[k] A) : HomAlong r (AlgHom.id k _)
    (discTorsor x (inducedAlong (algHomEquivSpec (r : L →ₐ[k] H)) P) f) (discTorsor x P f) :=
  (exists_homAlong_point (alongInduced r P) (discRestriction x _ f)
    (discRestriction x P f)).choose

/-- The map to the induced torsor on the punctured disc. -/
def puncturedAlong (f : R →ₐ[k] A) : HomAlong r (AlgHom.id k _)
    (puncturedTorsor x (inducedAlong (algHomEquivSpec (r : L →ₐ[k] H)) P) f)
    (puncturedTorsor x P f) :=
  (exists_homAlong_point (alongInduced r P) (puncturedRestriction x _ f)
    (puncturedRestriction x P f)).choose

/-- The map to the induced torsor on the disc, as points of the torsors. -/
theorem discAlong_point (f : R →ₐ[k] A) :
    algHomEquivSpec (discAlong r x P f).toAlgHom ≫ (discRestriction x _ f).point =
      (discRestriction x P f).point ≫ toInducedAlong _ P :=
  (exists_homAlong_point (alongInduced r P) (discRestriction x _ f)
    (discRestriction x P f)).choose_spec

/-- The map to the induced torsor on the punctured disc, as points of the torsors. -/
theorem puncturedAlong_point (f : R →ₐ[k] A) :
    algHomEquivSpec (puncturedAlong r x P f).toAlgHom ≫ (puncturedRestriction x _ f).point =
      (puncturedRestriction x P f).point ≫ toInducedAlong _ P :=
  (exists_homAlong_point (alongInduced r P) (puncturedRestriction x _ f)
    (puncturedRestriction x P f)).choose_spec

/-- The maps to the induced torsor on the disc and the punctured disc agree. -/
theorem puncturedAlong_comp (f : R →ₐ[k] A) :
    (puncturedAlong r x P f).toAlgHom.comp (discToPunctured x _ f).toAlgHom =
      (discToPunctured x P f).toAlgHom.comp (discAlong r x P f).toAlgHom := by
  refine (discRestriction x _ f).point_ext ?_ (AlgHom.ext fun s ↦ ?_)
  · rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc,
      discToPunctured_point, puncturedAlong_point, discAlong_point, ← Category.assoc,
      discToPunctured_point]
  · simp [HomAlong.map_algebraMap, AffineTorsor.Hom.map_algebraMap]

variable {x P} {f : R →ₐ[k] A} {f' : R →ₐ[k] B} {g : A →ₐ[k] B} (hg : g.comp f = f')

/-- The maps to the induced torsor on the discs commute with changes of parameters. -/
theorem discChange_comp_discAlong :
    (discChange x P hg).toAlgHom.comp (discAlong r x P f).toAlgHom =
      (discAlong r x P f').toAlgHom.comp (discChange x _ hg).toAlgHom := by
  refine (discRestriction x _ f).point_ext ?_ (AlgHom.ext fun s ↦ ?_)
  · rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc,
      discAlong_point, discChange_point, discAlong_point, ← Category.assoc, discChange_point]
  · simp [HomAlong.map_algebraMap, AffineTorsor.Hom.map_algebraMap]

/-- The map to the induced torsor on the punctured disc, as points off the graphs. -/
theorem puncturedAlong_complementPoint {N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
    (off : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N) :
    (algHomEquivSpec (puncturedAlong r x P f).toAlgHom ≫ complementPoint x _ f) ≫
        (inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) off).hom =
      complementPoint x P f ≫ off.hom ≫ toInducedAlong _ N := by
  refine comp_inducedOff _ off ?_ ?_
  · rw [Category.assoc, complementPoint_fst, puncturedAlong_point, ← Category.assoc,
      complementPoint_fst]
  · rw [Category.assoc, complementPoint_proj, complementPoint_proj, ← algHomEquivSpec_comp_assoc]
    congr 2
    exact AlgHom.ext fun s ↦ by simp [HomAlong.map_algebraMap]

/-- The maps of a modification and of the induced one on the discs agree. -/
theorem comp_eq_of_isAffineModel {N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
    {off : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N}
    {e : AffineRestriction N (discι (paramTuple x f))}
    {v : AffineRestriction (inducedAlong (algHomEquivSpec (r : L →ₐ[k] H)) N)
      (discι (paramTuple x f))} {φ ψ} (hφ : IsAffineModel off e φ)
    (hψ : IsAffineModel (inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) off) v ψ)
    {p : HomAlong r (AlgHom.id k _) v.torsor e.torsor}
    (hp : algHomEquivSpec p.toAlgHom ≫ v.point = e.point ≫ toInducedAlong _ N) :
    φ.toAlgHom.comp p.toAlgHom = (puncturedAlong r x P f).toAlgHom.comp ψ.toAlgHom := by
  refine v.point_ext ?_ (AlgHom.ext fun s ↦ ?_)
  · rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc, hp,
      ← Category.assoc, hφ, hψ, ← Category.assoc, puncturedAlong_complementPoint, Category.assoc]
  · simp [HomAlong.map_algebraMap, AffineTorsor.Hom.map_algebraMap]

section Modifications

variable {N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  {N' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of B)).asOver (Spec (.of k)))}

/-- Near the graphs a modification of a torsor under `P` comes from the modification of its torsor
under `M`. -/
def IsLeviModification (i : H →ₐc[k] L) (r : L →ₐc[k] H)
    [IsMonHom (algHomEquivSpec (r : L →ₐ[k] H))]
    (off : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N) : Prop :=
  ∃ (e : AffineRestriction N (discι (paramTuple x f)))
    (v : AffineRestriction (inducedAlong (algHomEquivSpec (r : L →ₐ[k] H)) N)
      (discι (paramTuple x f))) (φ : _) (ψ : _), IsAffineModel off e φ ∧
      IsAffineModel (inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) off) v ψ ∧
        IsInducedModification i (discAlong r x P f) (discToPunctured x P f)
          (discToPunctured x _ f) φ ψ

/-- The lattice of a modification for the matrix `d` contains that of the torsor. -/
def ContainsLattice {Q : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {N : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))} {n : ℕ} (d : Fin n → Fin n → L)
    (off : MapOver (graphsComplementι (paramTuple x f)) (Q.pullback (offToBase x f)) N) : Prop :=
  ∃ (v : AffineRestriction N (discι (paramTuple x f))) (ψ : _), IsAffineModel off v ψ ∧
    (discToPunctured x Q f).rowsImage d ≤ ψ.rowsImage d

variable [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]

/-- **Every modification of the torsor under `M` comes from one of the torsor under `P`.** -/
theorem exists_isLeviModification (hir : ∀ a, i (r a) = a)
    (hsec : ∃ σ : HomAlong i (AlgHom.id k _) (discTorsor x P f)
      (discTorsor x (inducedAlong (algHomEquivSpec (r : L →ₐ[k] H)) P) f),
        σ.toAlgHom.comp (discAlong r x P f).toAlgHom = AlgHom.id k _)
    {V : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
    (off : MapOver (graphsComplementι (paramTuple x f))
      ((inducedAlong (algHomEquivSpec (r : L →ₐ[k] H)) P).pullback (offToBase x f)) V) :
    ∃ (N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (X ⊗ (Spec (.of A)).asOver (Spec (.of k))))
      (o : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N),
      IsLeviModification i r o ∧ Modification.IsPush (AlgHom.id k A) ⟨f, V, off⟩
        ⟨f, _, inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) o⟩ := by
  obtain ⟨v₀⟩ := exists_affineRestriction V (discι (paramTuple x f))
  obtain ⟨ψ₀, hψ₀⟩ := exists_isAffineModel off v₀
  obtain ⟨E', p', φ', hp', hI⟩ :=
    exists_isInducedModification (ψ' := ψ₀) hir hsec (puncturedAlong_comp r x P f)
  obtain ⟨N, o, e, he, hφ⟩ := Modification.exists_of_affineTorsor f E' φ'
  obtain ⟨v⟩ := exists_affineRestriction (inducedAlong (algHomEquivSpec (r : L →ₐ[k] H)) N)
    (discι (paramTuple x f))
  obtain ⟨ψ, hψ⟩ := exists_isAffineModel (inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) o) v
  obtain ⟨p, hp⟩ : ∃ p : HomAlong r (AlgHom.id k _) v.torsor E',
      algHomEquivSpec p.toAlgHom ≫ v.point = (⟨E', e, he⟩ : AffineRestriction N _).point ≫
        toInducedAlong _ N :=
    exists_homAlong_point (alongInduced r N) v ⟨E', e, he⟩
  obtain ⟨a, ha, -⟩ := p.existsUnique_comp_eq p'
  have h2 : φ'.toAlgHom.comp p.toAlgHom = (puncturedAlong r x P f).toAlgHom.comp ψ.toAlgHom :=
    comp_eq_of_isAffineModel r hφ hψ hp
  have h1 : ψ.toAlgHom.comp a.toAlgHom = ψ₀.toAlgHom := by
    refine (puncturedAlong r x P f).toAlgHom_eq_of_comp_eq
      (p := homAlongId (ψ.comp a (χ := IsScalarTower.toAlgHom k _ _) fun _ ↦ rfl))
      (q := homAlongId ψ₀) ?_
    change (puncturedAlong r x P f).toAlgHom.comp (ψ.toAlgHom.comp a.toAlgHom) =
      (puncturedAlong r x P f).toAlgHom.comp ψ₀.toAlgHom
    rw [← AlgHom.comp_assoc, ← h2, AlgHom.comp_assoc, ha, hp']
  refine ⟨N, o, ⟨⟨E', e, he⟩, v, φ', ψ, hφ, hψ, hI.of_hom a h1⟩, ?_⟩
  have hg : (AlgHom.id k A).comp f = f := AlgHom.id_comp f
  refine Modification.isPush_of_hom (M := ⟨f, V, off⟩)
    (M' := ⟨f, _, inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) o⟩) hg hψ₀ hψ
    { toAlgHom := a.toAlgHom
      isEquivariant := a.isEquivariant
      map_algebraMap := fun b ↦ (a.map_algebraMap b).trans (by rw [discHom_id]) } fun b ↦ ?_
  exact (DFunLike.congr_fun h1 b).trans (puncturedChange_id x _ rfl hg _).symm

/-- **Maps of modifications of the torsors under `M` lift to those under `P`.** -/
theorem IsLeviModification.isPush {n : ℕ} {d : Fin n → Fin n → L} (hd : KeepsIntegralPoints i r d)
    (hc : FDComod.IsComatrix (k := k) d)
    {o : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N}
    {o' : MapOver (graphsComplementι (paramTuple x f')) (P.pullback (offToBase x f')) N'}
    (h : IsLeviModification i r o) (h' : IsLeviModification i r o')
    (hb : ContainsLattice d (inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) o'))
    (hp : Modification.IsPush g ⟨f, _, inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) o⟩
      ⟨f', _, inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) o'⟩) :
    Modification.IsPush g ⟨f, N, o⟩ ⟨f', N', o'⟩ := by
  obtain ⟨e, v, φ, ψ, hφ, hψ, hI⟩ := h
  obtain ⟨e', v', φ', ψ', hφ', hψ', hI'⟩ := h'
  obtain ⟨v₁, ψ₁, hψ₁, hle⟩ := hb
  obtain ⟨hg, m, hm⟩ := hp
  have hinj := (isBandIdeal_discKer (paramTuple x f')).injective
  have hle' : (discToPunctured x _ f').rowsImage d ≤ ψ'.rowsImage d := by
    obtain ⟨h₁, m₁, hm₁⟩ := Modification.IsPush.refl (⟨f', _,
      inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) o'⟩ : Modification B x _)
    exact hle.trans (hψ₁.rowsImage_eq hc h₁ m₁ hm₁ hψ').ge
  obtain ⟨b', hb'⟩ := hψ.exists_change hg m hm hψ'
  obtain ⟨a', ha', -⟩ := hI.existsUnique_hom hI'
    (fun t ↦ exists_mapTwisted_eq hinj hd hc hle' t) (φ'.injective_toAlgHom hinj)
    (a := discChange x P hg) (b := discChange x _ hg) (b' := b') (c := puncturedChange x P hg)
    (d := puncturedChange x _ hg) (discChange_comp_discAlong r hg).symm
    (AlgHom.ext fun a ↦ (puncturedChange_comm x P hg a).symm)
    (AlgHom.ext fun a ↦ (puncturedChange_comm x _ hg a).symm) (AlgHom.ext fun a ↦ (hb' a).symm)
  exact Modification.isPush_of_hom hg hφ hφ' a' fun a ↦ DFunLike.congr_fun ha' a

end Modifications

end MainEquivalence
