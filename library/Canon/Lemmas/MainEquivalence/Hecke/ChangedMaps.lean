import Canon.Lemmas.MainEquivalence.Exchange.MovedSections
import Canon.MainEquivalence.ChangedBundle

/-!
# Changes of bundles by loops, along maps of bundles

A loop at a moving point of the curve changes a bundle into another one.  Maps of both bundles keep
this, with the points, sections and loops that correspond.

## Main results

* `SatakeTheory.MainEquivalence.PointSection.exists_modification_of_hom`: the modifications.
* `SatakeTheory.MainEquivalence.IsChangedBy.map`: the changes by loops.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral SatakeTheory.OpenWindow
open AlgebraicGeometry.SchemeTorsor (MapOver)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {P P' : BunPoint X (hopfGroup k H)} {x : testScheme P.algebra ⟶ X}

namespace PointSection

variable (σ : PointSection P x) {A B : CommAlgCat.{u} k} {φ : P.algebra →ₐ[k] A} (u : P ⟶ P')
  {f : A ⟶ B} {x' : testScheme P'.algebra ⟶ X} (hx' : x' = testHom u.map ≫ x)
  {ψ : P'.algebra →ₐ[k] B} (hψ : u.map ≫ CommAlgCat.ofHom ψ = CommAlgCat.ofHom φ ≫ f)
  {I : Type u} [Fintype I] [Nonempty I] {y : I → (testScheme P.algebra ⟶ X)} (hy : ∀ i, y i = x)
  {y' : I → (testScheme P'.algebra ⟶ X)} (hy' : ∀ i, y' i = x')

section Restrict

variable (h : ∀ i, paramTuple y' ψ i = testHom f ≫ paramTuple y φ i)

omit [IsAlgClosed k] [Nonempty I] in
include hψ in
/-- The maps of complements of the graphs lie over a map of bundles. -/
theorem graphsComplementMap_offToBase :
    graphsComplementMap (testHom f) (paramTuple y φ) (paramTuple y' ψ) h ≫ offToBase y φ =
      offToBase y' ψ ≫ X ◁ testHom u.map := by
  have hw : testHom (CommAlgCat.ofHom ψ) ≫ testHom u.map =
      testHom f ≫ testHom (CommAlgCat.ofHom φ) := by
    rw [← PuncturedDiscData.testHom_comp, hψ, PuncturedDiscData.testHom_comp]
  rw [offToBase, offToBase, ← Category.assoc, graphsComplementMap_ι, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((whiskerLeft_comp ..).symm.trans
    ((congrArg (X ◁ ·) hw.symm).trans (whiskerLeft_comp ..)))

/-- The restriction off the point of a map of bundles. -/
def restrictOff : MapOver (graphsComplementMap (testHom f) (paramTuple y φ) (paramTuple y' ψ) h)
    (P'.torsor.pullback (offToBase y' ψ)) (P.torsor.pullback (offToBase y φ)) :=
  u.torsor.restrict _ (graphsComplementMap_offToBase u hψ h)

variable (hz : movedPoint x' ψ = testHom f ≫ movedPoint x φ)

omit [IsAlgClosed k] [Nonempty I] in
theorem restrictOff_hom_fst : (restrictOff u hψ h).hom ≫ P.torsor.pullbackFst _ =
    P'.torsor.pullbackFst _ ≫ u.torsor.hom :=
  MapOver.restrict_hom_fst ..

theorem bandSection_restrictOff_fst :
    ((σ.map u hx').bandSection hy' ψ ≫ (restrictOff u hψ h).hom) ≫ P.torsor.pullbackFst _ =
      (functionsTestHom X (discMapOff f hz) ≫ σ.bandSection hy φ) ≫ P.torsor.pullbackFst _ := by
  rw [σ.discMapOff_bandSection_fst hy hz (discMap u.map hx') (discMap (CommAlgCat.ofHom ψ) rfl)
    hψ.symm, ← σ.map_hom u hx', Category.assoc, restrictOff_hom_fst,
    ← Category.assoc, bandSection_fst, Category.assoc, Category.assoc]

theorem bandSection_restrictOff_proj :
    ((σ.map u hx').bandSection hy' ψ ≫ (restrictOff u hψ h).hom) ≫ (P.torsor.pullback _).proj =
      (functionsTestHom X (discMapOff f hz) ≫ σ.bandSection hy φ) ≫ (P.torsor.pullback _).proj := by
  rw [σ.discMapOff_bandSection_proj hy hz (paramTuple_eq_movedPoint hy' ψ) h, Category.assoc,
    (restrictOff u hψ h).isPullback.w, ← Category.assoc, bandSection_proj]

/-- The section of a bundle off the point, along a map of bundles. -/
theorem bandSection_restrictOff : (σ.map u hx').bandSection hy' ψ ≫ (restrictOff u hψ h).hom =
    functionsTestHom X (discMapOff f hz) ≫ σ.bandSection hy φ :=
  (P.torsor.isPullback_pullbackFst _).hom_ext
    (σ.bandSection_restrictOff_fst u hx' hψ hy hy' h hz)
    (σ.bandSection_restrictOff_proj u hx' hψ hy hy' h hz)

end Restrict

section Off

variable {M : Modification A y P.torsor} {M' : Modification B y' P'.torsor}
  (hψ : u.map ≫ CommAlgCat.ofHom M'.map = CommAlgCat.ofHom M.map ≫ f)
  (h : ∀ i, paramTuple y' M'.map i = testHom f ≫ paramTuple y M.map i)
  (hz : movedPoint x' M'.map = testHom f ≫ movedPoint x M.map)
  (m : MapOver (X ◁ testHom f) M'.source M.source)
  (hm : M'.off.hom ≫ m.hom = (restrictOff u hψ h).hom ≫ M.off.hom)

include hm in
theorem bandSection_off_of_hom : ((σ.map u hx').bandSection hy' M'.map ≫ M'.off.hom) ≫ m.hom =
    functionsTestHom X (discMapOff f hz) ≫ σ.bandSection hy M.map ≫ M.off.hom := by
  rw [Category.assoc, hm, ← Category.assoc, σ.bandSection_restrictOff u hx' hψ hy hy' h hz,
    Category.assoc]

variable {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V) (hV' : ⊤ ≤ x'.left ⁻¹ᵁ V)

include hz hm in
/-- **Modifications along maps of both bundles** have the same class. -/
theorem modificationClass_of_hom : (σ.map u hx').modificationClass hy' hV hs hV' M' =
    (torsorGrassmannian (hopfGroup k H)).map f (σ.modificationClass hy hV hs hx M) :=
  σ.seriesClass_ofPart hy hV hs hx M hz (isDiscIn_pointDisc fun _ _ => hV' trivial) m rfl _
    (σ.bandSection_off_of_hom u hx' hy hy' hψ h hz m hm)

end Off

variable {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V) (hV' : ⊤ ≤ x'.left ⁻¹ᵁ V)

/-- A modification gives one of each bundle with a map from the given one. -/
theorem exists_modification_of_hom {M : Modification A y P.torsor} {ψ : P'.algebra →ₐ[k] B}
    (hψ : u.map ≫ CommAlgCat.ofHom ψ = CommAlgCat.ofHom M.map ≫ f)
    {S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme B)}
    (m : MapOver (X ◁ testHom f) S M.source) : ∃ M' : Modification B y' P'.torsor, M'.map = ψ ∧
      M'.source = S ∧ (σ.map u hx').modificationClass hy' hV hs hV' M' =
        (torsorGrassmannian (hopfGroup k H)).map f (σ.modificationClass hy hV hs hx M) := by
  have hz : movedPoint x' ψ = testHom f ≫ movedPoint x M.map := by
    have hw : testHom (CommAlgCat.ofHom ψ) ≫ testHom u.map =
        testHom f ≫ testHom (CommAlgCat.ofHom M.map) := by
      rw [← PuncturedDiscData.testHom_comp, hψ, PuncturedDiscData.testHom_comp]
    rw [movedPoint, hx', ← Category.assoc]
    exact (congrArg (· ≫ x) hw).trans (Category.assoc _ _ _)
  have h (i : I) : paramTuple y' ψ i = testHom f ≫ paramTuple y M.map i :=
    (paramTuple_eq_movedPoint hy' ψ i).trans
      (hz.trans (congrArg (_ ≫ ·) (paramTuple_eq_movedPoint hy M.map i).symm))
  have hι := (graphsComplementMap_ι (testHom f) (paramTuple y M.map) (paramTuple y' ψ) h).symm
  let M' : Modification B y' P'.torsor :=
    ⟨ψ, S, m.lift ((restrictOff u hψ h).compOver M.off rfl) _ hι⟩
  have hm : M'.off.hom ≫ m.hom = (restrictOff u hψ h).hom ≫ M.off.hom := m.lift_hom_fst _ _ hι
  exact ⟨M', rfl, rfl, σ.modificationClass_of_hom (M' := M') u hx' hy hy' hψ h hz m hm hV hs hx hV'⟩

end PointSection

variable [Algebra.FinitePresentation k H] {V : X.left.Opens} {s : Γ(X.left, V)}
  {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s} {Q Q' : BunPoint X (hopfGroup k H)}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {σ : PointSection P x}

/-- **Changes by loops are kept by maps of both bundles.** -/
theorem IsChangedBy.map {ψ : P.algebra ⟶ Q.algebra} {g : LoopGroup k H Q.algebra}
    (h : IsChangedBy hV hs hx σ ψ g) (u : P ⟶ P') (q : Q ⟶ Q')
    {x' : testScheme P'.algebra ⟶ X} (hx' : x' = testHom u.map ≫ x) (hV' : ⊤ ≤ x'.left ⁻¹ᵁ V)
    {ψ' : P'.algebra ⟶ Q'.algebra} (hψ : u.map ≫ ψ' = ψ ≫ q.map) :
    IsChangedBy hV hs hV' (σ.map u hx') ψ' ((loopGroupPresheaf k H).map q.map g) := by
  obtain ⟨M, hM, hS, hg⟩ := h
  have hψ₁ : u.map ≫ CommAlgCat.ofHom ψ'.hom = CommAlgCat.ofHom M.map ≫ q.map := by
    rw [hM]
    exact hψ
  obtain ⟨M', h₁, h₂, h₃⟩ := σ.exists_modification_of_hom u hx' (fun _ => rfl)
    (fun _ : PUnit.{u + 1} => rfl) hV hs hx hV' hψ₁ (hS ▸ q.torsor)
  exact ⟨M', h₁, h₂, h₃.trans ((congrArg _ hg).trans (map_loopTorsorClass k H q.map g))⟩

end SatakeTheory.MainEquivalence

end
