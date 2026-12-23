import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.Lemmas.DerivedGeometry.AffineMorphism.FieldPoints
import Canon.Lemmas.DerivedGeometry.SmoothPoints.FiniteType
import Canon.Lemmas.LanglandsSpectral.LS.DerivationFlat
import Mathlib.RingTheory.Smooth.Flat

/-!
# Atlases seen from the points over the ground field

Over an algebraically closed field `k` a family of smooth affines over a prestack locally almost of
finite type is an atlas as soon as it reaches the points over `k`. A point over a larger field comes
from a point `s` over an algebra of finite type inside it, which specialises to a point over `k`. So
`s` meets one of the affines, and their fibre product is smooth over `s`: it meets the generic point
of `s` as well.

## Main results

* `DerivedGeometry.Prestack.exists_edge_subalgebra`: points come from subalgebras of finite type.
* `SatakeTheory.MainEquivalence.isSmoothAtlas_of_forall_point`: the atlas.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- **A point over an algebra comes from one over a subalgebra of finite type** when the prestack
preserves filtered colimits of algebras. -/
theorem exists_edge_subalgebra (hY : PreservesFilteredColimitsOfTruncated 0 Y)
    (z : DiscretePoint Y.proj) : ∃ (S : Subalgebra k z.R) (s : Y.points _⦋0⦌)
      (hs : Y.proj.app _ s = discreteVertex (.of k S)) (e : Edge s z.pt), S.FG ∧
        DiscretePoint.hom (x := ⟨s, .of k S, hs⟩) (y := z) e = CommAlgCat.ofHom S.val := by
  obtain ⟨x₀, _, ⟨es⟩⟩ : ∃ x₀ : DiscretePoint Y.proj, Algebra.FiniteType k x₀.R ∧
      Nonempty (Edge x₀.pt z.pt) := by
    obtain ⟨h, x, hh, he⟩ := ReducedPoints.exists_isColimitCocone_subCatCocone z.R
    have hw := (CobordismProgram.isWeakEquivalence_of_sSet
      (hY (ReducedPoints.FGSubalgebra z.R) h x hh)).bijective_mapπ₀.2
    rw [he] at hw
    obtain ⟨j, s, hs, es⟩ := exists_edge_of_surjective_mapπ₀ _ _ hw
      (nerveEquiv.symm (AsSmall.up.obj ⟨⊥, Subalgebra.fg_bot⟩)) z.over
    exact ⟨⟨s, _, hs⟩, ReducedPoints.finiteType_diagram _ _, es⟩
  obtain ⟨f, hf⟩ : ∃ f, DiscretePoint.hom es = CommAlgCat.ofHom f := ⟨_, rfl⟩
  obtain ⟨t, ht, a, -, ha⟩ := x₀.exists_lift Y.property (CommAlgCat.ofHom f.rangeRestrict)
  obtain ⟨e, he, -⟩ := DiscretePoint.exists_factor Y.property (y := ⟨t, _, ht⟩) a es
    (φ := CommAlgCat.ofHom f.range.val) (by rw [ha, hf, ← CommAlgCat.ofHom_comp]; rfl)
  exact ⟨f.range, t, ht, e, f.range.fg_iff_finiteType.2 (.of_surjective f.rangeRestrict
    f.rangeRestrict_surjective), DiscretePoint.hom_eq_of_edge (x := ⟨t, _, ht⟩) he⟩

/-- **Smooth algebras over a subalgebra of an algebraically closed field** have a point in the field
if they are not zero. -/
theorem exists_comp_eq_of_smooth {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
    {S : Subalgebra k K} {A B : CommAlgCat.{u} k} (e : .of k S ≅ A) {f : A ⟶ B}
    (hf : f.hom.toRingHom.Smooth) [Nontrivial B] :
    ∃ v : B ⟶ .of k K, e.hom ≫ f ≫ v = CommAlgCat.ofHom S.val := by
  let ψ : S →ₐ[k] B := (e.hom ≫ f).hom
  let : Algebra S B := ψ.toRingHom.toAlgebra
  have : IsScalarTower k S B := .of_algebraMap_eq' ψ.comp_algebraMap.symm
  have : Algebra.Smooth S B :=
    RingHom.Smooth.respectsIso.2 _ (CommAlgCat.algEquivOfIso e).toRingEquiv hf
  obtain ⟨v⟩ := LanglandsSpectral.exists_algHom_of_flat (S := S) (R := B) K Subtype.val_injective
  exact ⟨CommAlgCat.ofHom (v.restrictScalars k), CommAlgCat.hom_ext (AlgHom.ext v.commutes)⟩

end DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {Y : Prestack k}

/-- **Smooth charts that reach the points over the ground field form an atlas.** -/
theorem isSmoothAtlas_of_forall_point [IsAlgClosed k] (hY : IsLocallyAlmostOfFiniteType Y)
    {ι : Type (u + 1)} {y : ι → Y.points _⦋0⦌} (hy : ∀ i, IsSmoothPoint Y (y i))
    (h : ∀ x : DiscretePoint Y.proj, x.R = .of k k → ∃ i, Nonempty (Edge (y i) x.pt)) :
    IsSmoothAtlas Y y := by
  refine ⟨hy, isJointlySurjective_of_isAlgClosed Y.property fun K _ _ _ z hz => ?_⟩
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  -- a point over an algebra of finite type, and one over the ground field
  obtain ⟨S, s, hs, e, hS, he⟩ := exists_edge_subalgebra (hY.2 0) ⟨z, .of k K, hz⟩
  have : Algebra.FiniteType k S := S.fg_iff_finiteType.1 hS
  obtain ⟨g⟩ := LanglandsSpectral.exists_algHom_of_flat (S := k) (R := S) k Function.injective_id
  obtain ⟨x, hx, a, -⟩ := DiscretePoint.exists_lift Y.property ⟨s, .of k S, hs⟩ (CommAlgCat.ofHom g)
  obtain ⟨i, ⟨b⟩⟩ := h ⟨x, .of k k, hx⟩ rfl
  -- the fibre product with a smooth chart
  obtain ⟨c, η, γ, σ, hγ, -⟩ := exists_factor_of_isSmoothPoint (hy i) b a
  have hsm : (pointMap (animatedAlgebras.piZero k) Y.proj γ).hom.toRingHom.Smooth :=
    nerve_homEquiv_of_edge (C := CommAlgCat.{u} k)
      (P := fun {R S : CommAlgCat.{u} k} (f : R ⟶ S) ↦ f.hom.toRingHom.Smooth)
      (γ.map (Y.proj ≫ animatedAlgebras.piZero k)) hγ.2
  let xs : DiscretePoint Y.proj := ⟨s, .of k S, hs⟩
  let xk : DiscretePoint Y.proj := ⟨x, .of k k, hx⟩
  have : Nontrivial (pointRing (animatedAlgebras.piZero k) Y.proj c) :=
    (pointMap (animatedAlgebras.piZero k) Y.proj σ ≫ xk.ringIso.hom).hom.toRingHom.domain_nontrivial
  obtain ⟨v, hv⟩ := exists_comp_eq_of_smooth xs.ringIso.symm hsm (K := K)
  -- has a point over the field
  obtain ⟨t, ht, d, hd⟩ := exists_edge_discretePoint Y.property c v
  obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj Y.points) γ.toTruncated ≫
      Truncated.HomotopyCategory.homMk d.toTruncated)
  obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff γ d e').2 he'.symm
  obtain ⟨w, -⟩ := DiscretePoint.exists_factor Y.property (x := xs) (y := ⟨t, .of k K, ht⟩)
    (z := ⟨z, .of k K, hz⟩) e' e (φ := 𝟙 _) (by
      rw [Category.comp_id, he, DiscretePoint.hom, ← AffineOpenPoints.pointMap_comp _ Y.proj τ,
        Category.assoc, hd]
      exact hv)
  obtain ⟨r, -⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj Y.points) η.toTruncated ≫
      Truncated.HomotopyCategory.homMk d.toTruncated ≫
        Truncated.HomotopyCategory.homMk w.toTruncated)
  exact ⟨i, ⟨r⟩⟩

end SatakeTheory.MainEquivalence

end
