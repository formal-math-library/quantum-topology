import Canon.Lemmas.ClassicalLanglands.BunG.Charts.RealisationCohomology
import Canon.Lemmas.MainEquivalence.Isogeny.EtaleConnections
import Canon.Lemmas.MainEquivalence.LocalSystems.Proofs.FiniteTypeDictionary
import Canon.Lemmas.MainEquivalence.Separated.Proofs.FamilyGraph

/-!
# Local systems of a finite diagonalisable group

Over an algebraically closed field the local systems on a curve of a finite diagonalisable group are
its torsors on the curve.

## Main results

* `SatakeTheory.MainEquivalence.exists_points_of_dictionary`: points of a stack over the ground field.
* `SatakeTheory.MainEquivalence.exists_localSystems_torsors`: local systems.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands LanglandsStatement
  LanglandsSpectral SatakeTheory.CoarseFunctor
open AlgebraicGeometry.SchemeTorsor (MapOver)
open InfinityCat (AreNaturallyEquivalentOver IsStronglyInitial)

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra StatementNotions.isAffineHom_asOver

variable {k : Type u} [Field k]

/-- **Points over the ground field** of a stack with the points of a prestack in groupoids. -/
theorem exists_points_of_dictionary [CharZero k] {Y : Prestack k} {P : ClassicalPrestack k}
    (η : P.animatedPoints ⟶ Y.obj)
    (hη : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map P.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) Y.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        η.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w η).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    {ι : Type*} {a : ι → P.obj} (ha : ∀ i, P.p.obj (a i) = .of k k)
    (h : ∀ b : P.obj, Nonempty (P.p.obj b ≅ .of k k) → ∃! i, Nonempty (b ⟶ a i)) :
    ∃ s : ι → (point k ⟶ Y), ∀ y : point k ⟶ Y,
      ∃! i, AreNaturallyEquivalentOver Y.proj y.hom.left (s i).hom.left := by
  have := animatedAlgebras.quasicategory k
  have key : ∀ {R : CommAlgCat.{u} k} (_ : R = .of k k) (φ : R ⟶ .of k k), IsIso φ := by
    rintro _ rfl φ
    exact (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k) _ _) : 𝟙 _ = φ) ▸ inferInstance
  let o := discreteVertex (CommAlgCat.of k k)
  have ho : IsStronglyInitial o :=
    Eq.mpr (congrArg IsStronglyInitial (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _)
      (ComposableArrows.ext₀ rfl))) (isStronglyInitial_ofAlgebraFunctor_self
        (isEquivalence_toAnimated k))
  have hv (y : point k ⟶ Y) : Y.proj.app _ (y.hom.left.app _ o) = o :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w y.hom) (op ⦋0⦌)) o
  let q (i : ι) : DiscretePoint Y.proj := ⟨imagePoint η (a i), .of k k,
    (discreteImage η (a i)).over.trans (congrArg discreteVertex (ha i))⟩
  have hs (i : ι) : ∃ s : point k ⟶ Y, s.hom.left.app _ o = (q i).pt := by
    obtain ⟨f, hf, hf'⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Y.property (𝟙 _) ho
      (q i).pt (q i).over
    exact ⟨ObjectProperty.homMk (Over.homMk f hf), hf'⟩
  choose s hs using hs
  refine ⟨s, fun y => ?_⟩
  let p : DiscretePoint Y.proj := ⟨y.hom.left.app _ o, .of k k, hv y⟩
  obtain ⟨B, e, he⟩ := exists_edge_discreteImage η hη p
  obtain ⟨i, ⟨m⟩, hi⟩ := h B ⟨asIso (DiscretePoint.hom (x := discreteImage η B) (y := p) e)⟩
  refine ⟨i, ?_, fun j hj => hi j ?_⟩
  · obtain ⟨e₁, h₁, -⟩ := DiscretePoint.exists_edge_over Y.property (x := discreteImage η B)
      (y := p) e
    obtain ⟨e₂, h₂, -⟩ := DiscretePoint.exists_edge_over Y.property (x := discreteImage η B)
      (y := q i) (imageEdge η m)
    have h₃ : DiscretePoint.hom (x := discreteImage η B) (y := p) e =
        DiscretePoint.hom (x := discreteImage η B) (y := q i) (imageEdge η m) :=
      (cancel_epi (inv (DiscretePoint.hom (x := discreteImage η B) (y := p) e))).1
        (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k) _ _))
    have h₄ := Y.property.areNaturallyEquivalentOver_of_edges e₁ e₂
      (h₁.trans ((congrArg (fun φ => (discreteEdge φ).edge) h₃).trans h₂.symm))
    exact Y.property.areNaturallyEquivalentOver_of_vertex o
      (SSet.yonedaEquiv_symm_zero o ▸ ho.leftAnodyne)
      ((Over.w y.hom).trans (Over.w (s i).hom).symm)
      ((congrArg (fun v => AreNaturallyEquivalentOver Y.obj.hom (SSet.const p.pt)
        (SSet.const v : Δ[0] ⟶ _)) (hs i)).mpr h₄)
  · obtain ⟨-, f, h₀, h₁, -, -⟩ := hj
    let r : DiscretePoint Y.proj := ⟨(s j).hom.left.app _ o, .of k k, hv (s j)⟩
    let γ : Edge (imagePoint η (a j)) r.pt := (Edge.id _).ofEq rfl (hs j).symm
    have : IsIso (DiscretePoint.hom (x := discreteImage η (a j)) (y := r) γ) := key (ha j) _
    obtain ⟨n, -⟩ := _root_.MainEquivalence.exists_hom_of_edges η hη (c := p) (b := r) e γ
      (InfinityCat.MapEdge.component f h₀ h₁ o)
    exact ⟨n⟩

/-- Maps from a bundle over an algebra isomorphic to the ground field to constant bundles. -/
theorem nonempty_hom_iff_torsor {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] {b : BunPoint X G}
    (φ : b.algebra ≅ .of k k) {s : X ⟶ X ⊗ (algSpec (.of k)).obj (op (.of k k))}
    (hs : s ≫ fst X _ = 𝟙 X) (hs' : fst X _ ≫ s = 𝟙 _) (E : SchemeTorsor G X) :
    Nonempty (b ⟶ ⟨.of k k, E.pullback (fst X _)⟩) ↔
      Nonempty (b.torsor.pullback (s ≫ X ◁ (algSpec (.of k)).map φ.hom.op) ⟶ E) := by
  constructor
  · rintro ⟨m⟩
    have h : m.map = φ.hom := (cancel_epi φ.inv).1
      (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k) _ _))
    rw [← h]
    let a := (MapOver.ofPullback E (fst X _)).lift (MapOver.idMap E rfl) s hs
    exact ⟨(((MapOver.ofPullback b.torsor (s ≫ X ◁ (algSpec (.of k)).map m.map.op)).lift
      (a.comp m.torsor) (𝟙 X) (Category.id_comp _)).toIso rfl).inv⟩
  · rintro ⟨g⟩
    exact ⟨⟨φ.hom, ((MapOver.ofPullback E (fst X _)).compOver (MapOver.ofIso (asIso g).symm)
      (Category.comp_id _)).compOver (.ofPullback b.torsor _)
        ((Category.assoc _ _ _).symm.trans (by rw [hs', Category.id_comp]))⟩⟩

variable [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {A : Type u} [AddCommGroup A] [Finite A] {BA : Prestack k}
  {η : classifyingPoints k (AddMonoidAlgebra k A) ⟶ BA.obj}

/-- **The local systems of a finite diagonalisable group over an algebraically closed field** are
its torsors on the curve. -/
theorem exists_localSystems_torsors (hη : IsClassifyingStack k (AddMonoidAlgebra k A) η) {n : ℕ}
    {ξ : Fin n → SchemeTorsor (hopfGroup k (AddMonoidAlgebra k A)) X}
    (hξ : ∀ E : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k A)) X, ∃! i, Nonempty (E.Hom (ξ i))) :
    ∃ s : Fin n → (point k ⟶ localSystems X BA), ∀ y : point k ⟶ localSystems X BA,
      ∃! j, AreNaturallyEquivalentOver (localSystems X BA).proj y.hom.left (s j).hom.left := by
  have : Etale (hopfGroup k (AddMonoidAlgebra k A)).hom :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).2
      (RingHom.etale_algebraMap.2 (AddMonoidAlgebra.etale_of_finite k A))
  have : IsIso (fst X ((algSpec (.of k)).obj (op (.of k k)))) :=
    BunG.IsRealisation.isIso_fst_point
  obtain ⟨f, hf⟩ := exists_isLocalSystemDictionary_of_finiteType (X := X) hη
  have hc (i) := SchemeTorsor.nonempty_connection_of_etale
    ((ξ i).pullback (fst X ((algSpec (.of k)).obj (op (.of k k)))))
  let P := classicalLocalSystems X (AddMonoidAlgebra k A)
  let a (i) : P.obj := ⟨⟨⟨.of k k, (ξ i).pullback (fst X _)⟩, (hc i).some⟩, trivial⟩
  refine exists_points_of_dictionary (P := P) f
    (fun R => isWeakEquivalence_fibre_of_fibreFamily (P := P) f R (hf.2 R)) (a := a) (fun _ => rfl)
    fun b ⟨e⟩ => ?_
  have h₁ (i) : Nonempty (b ⟶ a i) ↔ Nonempty (b.obj.toBunPoint ⟶ (a i).obj.toBunPoint) :=
    ⟨fun ⟨m⟩ => ⟨m.hom.toBunHom⟩, fun ⟨m⟩ => ⟨ObjectProperty.homMk
      ⟨m, SchemeTorsor.commutes_of_etale m.torsor b.obj.connection (hc i).some⟩⟩⟩
  have h₂ := nonempty_hom_iff_torsor (b := b.obj.toBunPoint) e (IsIso.inv_hom_id _)
    (IsIso.hom_inv_id _)
  exact (existsUnique_congr fun i => (h₁ i).trans (h₂ (ξ i))).2 (hξ _)

end SatakeTheory.MainEquivalence

end
