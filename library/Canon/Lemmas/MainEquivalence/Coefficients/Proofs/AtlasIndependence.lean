import Canon.Lemmas.MainEquivalence.Atlas.GluedValues
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FreeAtlas
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.GluedAtlas
import Canon.Lemmas.MainEquivalence.VacuumFibre.RootedMaps
import Canon.MainEquivalence.MovedFrame

/-!
# Coefficients on glued bundles do not depend on the atlas

Functions on the overlap of two charts of a curve that span the cohomology of the lines of the
positive roots give an atlas of the bundles with a given torus bundle. Linear forms on the
cohomology of the lines of the simple roots give the same coefficient of half-twisted crystals on
all these atlases.

## Main results

* `BunUnipotent.IsFreeExtension.nonempty_coefficient_iso_of_point`: coefficients on square roots.
* `LanglandsStatement.TorusFrame.GluedAtlas.nonempty_coefficient_iso`: **the coefficient does not
  depend on the atlas.**
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry Module ClassicalLanglands LanglandsStatement
  HopfAlgebra SatakeTheory.CoarseFunctor

namespace BunUnipotent.IsFreeExtension

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Z : ClassicalPrestack k} {N : ℕ}

/-- A coefficient over the ground field does not change along affine spaces. -/
theorem nonempty_coefficient_ofId_iso {a c : Z.obj} [Algebra.Smooth k (Z.p.obj a)]
    [Algebra.Smooth k (Z.p.obj c)] (m : a ⟶ c) {x : Fin N → Z.p.obj c}
    (h : IsFreeExtension (Z.p.map m) x) (ψ : Z.p.obj a) :
    Nonempty (Joint.coefficient a (Algebra.ofId k _) ψ ≅
      Joint.coefficient c (Algebra.ofId k _) (Z.p.map m ψ)) :=
  Subsingleton.elim ((Z.p.map m).hom.comp (Algebra.ofId k _)) (Algebra.ofId k _) ▸
    h.nonempty_coefficient_iso m (Algebra.ofId k _) ψ

/-- **Coefficients on square roots** over affine spaces depend only on the points of the prestack,
and do not change along affine spaces. -/
theorem nonempty_coefficient_iso_of_point [IsAlgClosed k] {L : StackLine Z}
    {Q Q' : SquareRootPoint L} {r : ℕ}
    (σ : Z.p.obj Q.point ≅ CommAlgCat.of k (MvPolynomial (Fin r) k)) (χ : Q.point ⟶ Q'.point)
    {x : Fin N → Z.p.obj Q'.point} (h : IsFreeExtension (Z.p.map χ) x)
    [hQ : Algebra.Smooth k ((squareRootGerbe L).p.obj Q)]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj Q')] (ψ : Z.p.obj Q.point) :
    Nonempty (Joint.coefficient (X := squareRootGerbe L) Q (Algebra.ofId k _) ψ ≅
      Joint.coefficient (X := squareRootGerbe L) Q' (Algebra.ofId k _) (Z.p.map χ ψ)) := by
  have := L.invertible Q.point
  obtain ⟨e, he⟩ := exists_span_singleton_of_iso σ (L.module Q.point)
  obtain ⟨τ, -⟩ := h.exists_iso_mvPolynomial_append σ
  obtain ⟨μ, hμ⟩ := MainEquivalence.exists_hom_ofGenerator_of_iso Q σ he (𝟙 _)
  obtain ⟨μ', rfl⟩ := MainEquivalence.exists_hom_ofGenerator_of_iso Q' τ he χ
  have h₀ : (squareRootGerbe L).p.map μ = 𝟙 (Z.p.obj Q.point) :=
    (congrArg Z.p.map hμ).trans (Z.p.map_id _)
  have h₁ : IsFreeExtension ((squareRootGerbe L).p.map μ)
      (Fin.elim0 : Fin 0 → (squareRootGerbe L).p.obj Q) := fun C j y ↦
    ⟨j, ⟨(congrArg (· ≫ j) h₀).trans (Category.id_comp j), fun t ↦ t.elim0⟩, fun g hg ↦
      (Category.id_comp g).symm.trans ((congrArg (· ≫ g) h₀).symm.trans hg.1)⟩
  let R : (squareRootGerbe L).obj := SquareRootPoint.ofGenerator Q.point e he
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj R) := hQ
  obtain ⟨i⟩ := nonempty_coefficient_ofId_iso (a := R) μ h₁ ψ
  obtain ⟨i'⟩ := nonempty_coefficient_ofId_iso (a := R) μ' h ψ
  exact ⟨(i ≪≫ eqToIso (by rw [h₀]; rfl)).symm ≪≫ i'⟩

end BunUnipotent.IsFreeExtension

namespace LanglandsStatement.TorusFrame

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : Pinning k H Λ} {L : StackLine (bunStack X P.ambientGroup)}
  {F : SchemeTorsor P.toBorelTorus.torusGroup X} {w : TorusFrame F} {ι Y : Type u}
  [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {n n' : ℕ} {i : Fin n → ι} {i' : Fin n' → ι}
  {f : Fin n → w.curve.A} {f' : Fin n' → w.curve.A}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **The coefficient does not depend on the atlas.** -/
theorem GluedAtlas.nonempty_coefficient_iso [Finite ι] (hG : IsReductive k H)
    (hD : D.torus = P.torus) {l : ι → Dual k w.curve.A}
    (hl : ∀ j, w.coboundaries (D.P.root j) ≤ LinearMap.ker (l j))
    (hl' : ∀ j, l j ≠ 0 → D.P.root j ∈ P.simpleRoots) (h : w.IsSpanning D i f)
    (h' : w.IsSpanning D i' f') (A : w.GluedAtlas D i f L) (A' : w.GluedAtlas D i' f' L) :
    Nonempty (A.coefficient l ≅ A'.coefficient l) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨N, hN⟩ := exists_coproduct_gluing hG hD h.root_mem h.span_sup_coboundaries
  obtain ⟨N', hN'⟩ := exists_coproduct_gluing hG hD h'.root_mem h'.span_sup_coboundaries
  obtain ⟨d, m', m, y', hy', hd⟩ := hN A.bijective_aeval A.isGluedBy A'.point
  obtain ⟨d', q, q', y, hy, hd'⟩ := hN' A'.bijective_aeval A'.isGluedBy A.point
  obtain ⟨t, ⟨ht, ht'⟩, -⟩ := hd' m m'
  obtain ⟨s, ⟨hs', hs⟩, -⟩ := hd q' q
  have hts : t ≫ s = 𝟙 d' := (hd' q q').unique
    ⟨by rw [reassoc_of% ht, hs], by rw [reassoc_of% ht', hs']⟩
    ⟨Category.comp_id _, Category.comp_id _⟩
  have hst : s ≫ t = 𝟙 d := (hd m' m).unique
    ⟨by rw [reassoc_of% hs', ht'], by rw [reassoc_of% hs, ht]⟩
    ⟨Category.comp_id _, Category.comp_id _⟩
  let τ : d'.borel.algebra ≅ d.borel.algebra := ⟨t.borel.map, s.borel.map,
    congrArg (fun f : d' ⟶ d' ↦ f.borel.map) hts, congrArg (fun f : d ⟶ d ↦ f.borel.map) hst⟩
  have hm := hy.of_iso (.refl _) τ (j' := m.borel.map)
    ((Category.id_comp _).trans (congrArg (fun f : A.point ⟶ d ↦ f.borel.map) ht).symm)
  let σ : A.point.borel.algebra ≅ CommAlgCat.of k (MvPolynomial (Fin n) k) :=
    CommAlgCat.isoMk (AlgEquiv.ofBijective _ A.bijective_aeval).symm
  let σ' : A'.point.borel.algebra ≅ CommAlgCat.of k (MvPolynomial (Fin n') k) :=
    CommAlgCat.isoMk (AlgEquiv.ofBijective _ A'.bijective_aeval).symm
  obtain ⟨ρ, -⟩ := hm.exists_iso_mvPolynomial_append σ
  have := L.invertible d.groupPoint
  obtain ⟨e, he⟩ := exists_span_singleton_of_iso
    (A := (bunStack X P.ambientGroup).p.obj d.groupPoint) ρ (L.module d.groupPoint)
  let z : SquareRootPoint L := .ofGenerator d.groupPoint e he
  have : Algebra.Smooth k A.point.borel.algebra := A.smooth_rootPoint
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj z) := hm.smooth_of_smooth
  obtain ⟨i₀⟩ := BunUnipotent.IsFreeExtension.nonempty_coefficient_iso_of_point
    (Q := A.rootPoint) (Q' := z) σ m.group (m.group_map.symm ▸ hm) (A.character l)
  obtain ⟨i₁⟩ := BunUnipotent.IsFreeExtension.nonempty_coefficient_iso_of_point
    (Q := A'.rootPoint) (Q' := z) σ' m'.group (m'.group_map.symm ▸ hy') (A'.character l)
  have key := (ConcreteCategory.congr_hom m.group_map (A.character l)).trans
    ((map_sum_eq_of_isGluedBy hG hD hl hl' h.root_mem h'.root_mem A.isGluedBy A'.isGluedBy m
      m').trans (ConcreteCategory.congr_hom m'.group_map (A'.character l)).symm)
  exact ⟨Functor.isoWhiskerLeft (SatakeTheory.MainEquivalence.ofHalfTwisted L) (i₀ ≪≫ eqToIso
    (congrArg (Joint.coefficient (X := squareRootGerbe L) z (Algebra.ofId k _)) key) ≪≫ i₁.symm)⟩

end LanglandsStatement.TorusFrame

end
