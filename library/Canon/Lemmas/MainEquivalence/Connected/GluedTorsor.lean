/-
Families of torsors on a curve that are glued by a point of the group.
-/
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Torsors
import Canon.Lemmas.FurtherProofs.BasicBundle.Words

/-!
# Families glued by a point of the group

Every point of the group over the overlap of the two charts of a curve glues trivial torsors on the
charts. A change of the parameters that carries one point to another carries the families that they
glue to each other.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_isGluedBy`
* `ClassicalLanglands.BunG.TwoChartTorsor.IsGluedBy.nonempty_hom_of_eq`
-/

noncomputable section

open HopfAlgebra TensorProduct
open HopfAlgebra.AffineTorsor (exists_hom_trivial translateLeft trivialisation)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- **Every point of the group over the overlap glues a family.** -/
theorem exists_isGluedBy (g : Points k H (R ⊗[k] C.A)) :
    ∃ T : TwoChartTorsor H C R, T.IsGluedBy g := by
  obtain ⟨ι₀, h₀⟩ := exists_hom_trivial ((C.res₀ R).restrictScalars k)
    (translateLeft g (trivialisation k H (R ⊗[k] C.A)))
  obtain ⟨ι₁, h₁⟩ := exists_hom_trivial ((C.res₁ R).restrictScalars k)
    (trivialisation k H (R ⊗[k] C.A))
  exact ⟨⟨_, _, _, ι₀, ι₁⟩, trivialisation k H _, trivialisation k H _,
    (congrArg (translateLeft g) h₁).trans h₀.symm⟩

/-- **Maps of glued families**: a change of the parameters that carries one point to another carries
the families that they glue to each other. -/
theorem IsGluedBy.nonempty_hom_of_eq {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}
    {g : Points k H (R ⊗[k] C.A)} {g' : Points k H (R' ⊗[k] C.A)} (h : T.IsGluedBy g)
    (h' : T'.IsGluedBy g') {f : R →ₐ[k] R'}
    (hg : pointsMap k H (Algebra.TensorProduct.map f (AlgHom.id k C.A)) g = g') :
    Nonempty (Hom f T T') := by
  obtain ⟨τ₀, τ₁, h⟩ := h
  obtain ⟨τ₀', τ₁', h'⟩ := h'
  let φ (A : Type u) [CommRing A] [Algebra k A] : R ⊗[k] A →ₐ[k] R' ⊗[k] A :=
    Algebra.TensorProduct.map f (AlgHom.id k A)
  have hφ {A : Type u} [CommRing A] [Algebra k A] (i : A →ₐ[k] C.A) (x : R ⊗[k] A) :
      φ C.A (Algebra.TensorProduct.map (AlgHom.id k R) i x) =
        Algebra.TensorProduct.map (AlgHom.id k R') i (φ A x) := by
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a => simp [φ]
  obtain ⟨F₀, h₀, -⟩ := τ₀.existsUnique_extend (χ := φ C.A₀)
    (fun c ↦ (AlgHom.commutes _ c).symm) τ₀'
  obtain ⟨F₁, h₁, -⟩ := τ₁.existsUnique_extend (χ := φ C.A₁)
    (fun c ↦ (AlgHom.commutes _ c).symm) τ₁'
  obtain ⟨F, hF, -⟩ := (T.ι₁.mapTrivialisation τ₁).existsUnique_extend (χ := φ C.A)
    (fun c ↦ (AlgHom.commutes _ c).symm) (T'.ι₁.mapTrivialisation τ₁')
  have hτ := congrArg AffineTorsor.Hom.toAlgHom <| (congrArg F.mapTrivialisation h.symm).trans <|
    (F.mapTrivialisation_translateLeft g _).trans <|
      (congrArg₂ translateLeft hg (AffineTorsor.Hom.ext hF)).trans h'
  have c₁ := congrArg AffineTorsor.Hom.toAlgHom (τ₁.extend_unique (T'' := T'.P)
    (χ := (φ C.A).comp ((C.res₁ R).restrictScalars k)) (e := F.comp T.ι₁ fun _ ↦ rfl)
    (e' := T'.ι₁.comp F₁ (hφ C.i₁)) (hF.trans (congrArg T'.ι₁.toAlgHom.comp h₁).symm))
  have c₀ := congrArg AffineTorsor.Hom.toAlgHom (τ₀.extend_unique (T'' := T'.P)
    (χ := (φ C.A).comp ((C.res₀ R).restrictScalars k)) (e := F.comp T.ι₀ fun _ ↦ rfl)
    (e' := T'.ι₀.comp F₀ (hφ C.i₀)) (hτ.trans (congrArg T'.ι₀.toAlgHom.comp h₀).symm))
  exact ⟨⟨F₀.toAlgHom, F₁.toAlgHom, F.toAlgHom, F₀.map_algebraMap, F₁.map_algebraMap,
    F.map_algebraMap, F₀.isEquivariant, F₁.isEquivariant, F.isEquivariant, c₀, c₁⟩⟩

end ClassicalLanglands.BunG.TwoChartTorsor
