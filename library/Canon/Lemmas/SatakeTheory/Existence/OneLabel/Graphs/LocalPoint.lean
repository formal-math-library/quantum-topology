import Canon.Lemmas.LanglandsSatake.GraphComposition.Laws
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LatticePoint

/-!
# Points of the Grassmannians by submodules of varying rank

A submodule of a coordinate space over an algebra that is near every prime the kernel of a matrix
with an invertible minor gives a point of the disjoint union of the Grassmannians.  Images and
composites of graphs are formed on the submodules.

## Main definitions and results

* `SatakeTheory.OneLabel.IsLocalPoint`: a map is the point of a submodule near every prime.
* `SatakeTheory.OneLabel.exists_isLocalPoint`: the point exists.
* `SatakeTheory.OneLabel.IsLocalPoint.imageHom`, `SatakeTheory.OneLabel.IsLocalPoint.compHom`: images
  and composites.
* `SatakeTheory.OneLabel.IsLatticePoint.isLocalPoint`: the factors of the points of families.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake Grassmannian

namespace SatakeTheory.OneLabel

variable {k : Type u} [CommRing k] {ι κ ν : Type u} [Fintype ι] [Fintype κ] [Fintype ν]
  {A : Type u} [CommRing A] [Algebra k A]

/-- Points of submodules have images along maps of algebras. -/
theorem isPointOf_comp_algHom {z : Spec (.of A) ⟶ (latticeFactor k ι).left}
    {N : Submodule A (ι → A)} {B C : Type u} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
    [Algebra A B] [Algebra A C] [IsScalarTower k A B] [IsScalarTower k A C] (α : B →ₐ[A] C)
    (h : IsPointOf (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ z) (extendSubmodule B N)) :
    IsPointOf (Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ z) (extendSubmodule C N) := by
  let _ : Algebra B C := α.toRingHom.toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun a => (α.commutes a).symm
  have : IsScalarTower k B C := IsScalarTower.of_algebraMap_eq fun a =>
    ((α.restrictScalars k).commutes a).symm
  have e := h.map C
  rwa [extendSubmodule_extendSubmodule, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq] at e

/-- A map to the Grassmannians is the point of the subspace with given equations near every
prime. -/
def IsLocalPoint (N : Submodule A (ι → A)) (z : Spec (.of A) ⟶ (latticeFactor k ι).left) : Prop :=
  ∀ p : PrimeSpectrum A, ∃ g ∉ p.asIdeal,
    IsPointOf (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) ≫ z)
      (extendSubmodule (Localization.Away g) N)

namespace IsLocalPoint

variable {N : Submodule A (ι → A)} {z z' : Spec (.of A) ⟶ (latticeFactor k ι).left}

/-- A submodule has one point. -/
theorem unique (h : IsLocalPoint N z) (h' : IsLocalPoint N z') : z = z' :=
  specHom_ext_away fun p => by
    obtain ⟨g, hg, hz⟩ := h p
    obtain ⟨g', hg', hz'⟩ := h' p
    obtain ⟨f, hf, ⟨α⟩, ⟨β⟩⟩ := exists_away_mul p hg hg'
    exact ⟨f, hf, (isPointOf_comp_algHom α hz).unique (isPointOf_comp_algHom β hz')⟩

/-- Points have images along maps of algebras. -/
theorem map (h : IsLocalPoint N z) (B : Type u) [CommRing B] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] : IsLocalPoint (extendSubmodule B N)
      (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ z) := fun q => by
  obtain ⟨g, hg, hz⟩ := h (PrimeSpectrum.comap (algebraMap A B) q)
  refine ⟨algebraMap A B g, hg, ?_⟩
  have := isPointOf_comp_algHom (awayMapHom B g) hz
  rwa [extendSubmodule_extendSubmodule, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq]

/-- The point of a submodule lies over the base. -/
theorem comp_hom (h : IsLocalPoint N z) :
    z ≫ (latticeFactor k ι).hom = Spec.map (CommRingCat.ofHom (algebraMap k A)) :=
  specHom_ext_away fun p => by
    obtain ⟨g, hg, hz⟩ := h p
    refine ⟨g, hg, (Category.assoc _ _ _).symm.trans (hz.comp_hom.trans ?_)⟩
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

end IsLocalPoint

/-- The point of a submodule is its point near every prime. -/
theorem isLocalPoint_of_isPointOf {N : Submodule A (ι → A)}
    {z : Spec (.of A) ⟶ (latticeFactor k ι).left} (h : IsPointOf z N) : IsLocalPoint N z :=
  fun p => ⟨1, fun h => p.2.ne_top ((Ideal.eq_top_iff_one _).2 h), h.map (Localization.Away 1)⟩

/-- The value of the point of a submodule over an algebra. -/
theorem IsLocalPoint.comp_eq {N : Submodule A (ι → A)}
    {z : Spec (.of A) ⟶ (latticeFactor k ι).left} (h : IsLocalPoint N z) {B : Type u} [CommRing B]
    [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    {w : Spec (.of B) ⟶ (latticeFactor k ι).left} (hw : IsPointOf w (extendSubmodule B N)) :
    Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ z = w :=
  (h.map B).unique (isLocalPoint_of_isPointOf hw)

/-- **Submodules that are locally those of points have a point.** -/
theorem exists_isLocalPoint {N : Submodule A (ι → A)}
    (h : ∀ p : PrimeSpectrum A, ∃ g ∉ p.asIdeal,
      ∃ z : Spec (.of (Localization.Away g)) ⟶ (latticeFactor k ι).left,
        IsPointOf z (extendSubmodule (Localization.Away g) N)) :
    ∃ z : Spec (.of A) ⟶ (latticeFactor k ι).left, IsLocalPoint N z := by
  let G {B : CommRingCat.{u}} (f : .of A ⟶ B) (φ : Spec B ⟶ (latticeFactor k ι).left) : Prop :=
    ∃ (_ : Algebra k B) (_ : Algebra A B) (_ : IsScalarTower k A B),
      algebraMap A B = f.hom ∧ IsPointOf φ (extendSubmodule B N)
  have hmap {B C : CommRingCat.{u}} (f : .of A ⟶ B) (g : B ⟶ C)
      (φ : Spec B ⟶ (latticeFactor k ι).left) (hφ : G f φ) : G (f ≫ g) (Spec.map g ≫ φ) := by
    obtain ⟨_, _, _, h, hφ⟩ := hφ
    let _ : Algebra B C := g.hom.toAlgebra
    let _ : Algebra A C := (f ≫ g).hom.toAlgebra
    let _ : Algebra k C := ((f ≫ g).hom.comp (algebraMap k A)).toAlgebra
    have : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' (by rw [h]; rfl)
    have : IsScalarTower k B C := IsScalarTower.of_algebraMap_eq' (by
      rw [IsScalarTower.algebraMap_eq k A B, h]; rfl)
    have e := hφ.map C
    rw [extendSubmodule_extendSubmodule] at e
    exact ⟨_, _, ‹_›, rfl, e⟩
  have huniq {B : CommRingCat.{u}} (f : .of A ⟶ B) (φ ψ : Spec B ⟶ (latticeFactor k ι).left)
      (hφ : G f φ) (hψ : G f ψ) : φ = ψ := by
    obtain ⟨i, i', t, h, hφ⟩ := hφ
    obtain ⟨l, l', t', h', hψ⟩ := hψ
    obtain rfl : i' = l' := Algebra.algebra_ext _ _ (RingHom.congr_fun (h.trans h'.symm))
    obtain rfl : i = l := Algebra.algebra_ext _ _ fun r =>
      (@IsScalarTower.algebraMap_apply k A B _ _ _ _ i' i t r).trans
        (@IsScalarTower.algebraMap_apply k A B _ _ _ _ i' l t' r).symm
    exact hφ.unique hψ
  obtain ⟨z, hz⟩ := exists_glued hmap huniq fun p => by
    obtain ⟨g, hg, x, hx⟩ := h p
    exact ⟨g, hg, x, _, _, inferInstance, rfl, hx⟩
  refine ⟨z, fun p => ?_⟩
  obtain ⟨g, hg, x, hx⟩ := h p
  exact ⟨g, hg, (hz _ x ⟨_, _, inferInstance, rfl, hx⟩).symm ▸ hx⟩

section Hom

/-- **The image of a subspace under a graph.** -/
theorem IsLocalPoint.imageHom
    {g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))) ⟶ graphFactor k ι κ}
    {h : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))) ⟶ latticeFactor k ι}
    {N : Submodule A (ι ⊕ κ → A)} {V : Submodule A (ι → A)}
    (hN : IsLocalPoint N (g ≫ graphFactorι k ι κ).left) (hV : IsLocalPoint V h.left) :
    IsLocalPoint (relationImage N V) (prod.lift g h ≫ imageHom k ι κ).left := fun p => by
  obtain ⟨f, hf, hN⟩ := hN p
  obtain ⟨f', hf', hV⟩ := hV p
  obtain ⟨e, he, ⟨α⟩, ⟨β⟩⟩ := exists_away_mul p hf hf'
  refine ⟨e, he, ?_⟩
  rw [extendSubmodule_relationImage e]
  exact isPointOf_lift_imageHom (isPointOf_comp_algHom α hN) (isPointOf_comp_algHom β hV)

/-- **The composite of two graphs.** -/
theorem IsLocalPoint.compHom
    {g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))) ⟶ graphFactor k κ ν}
    {h : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))) ⟶ graphFactor k ι κ}
    {N' : Submodule A (κ ⊕ ν → A)} {N : Submodule A (ι ⊕ κ → A)}
    (hN' : IsLocalPoint N' (g ≫ graphFactorι k κ ν).left)
    (hN : IsLocalPoint N (h ≫ graphFactorι k ι κ).left) : IsLocalPoint (relationComp N' N)
      ((prod.lift g h ≫ compHom k ι κ ν) ≫ graphFactorι k ι ν).left := fun p => by
  obtain ⟨f, hf, hN'⟩ := hN' p
  obtain ⟨f', hf', hN⟩ := hN p
  obtain ⟨e, he, ⟨α⟩, ⟨β⟩⟩ := exists_away_mul p hf hf'
  refine ⟨e, he, ?_⟩
  rw [extendSubmodule_relationComp e]
  exact isPointOf_lift_compHom (isPointOf_comp_algHom α hN') (isPointOf_comp_algHom β hN)

end Hom

/-- **The factors of the points of families of submodules.** -/
theorem IsLatticePoint.isLocalPoint {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {ρ : MatrixRealisation k H} {N : ℕ} {R : Type u} [CommRing R] [Algebra k R]
    {W : ∀ j, Submodule R (ρ.Slots j N → R)}
    (hW : ∀ j, Module.Projective R ((ρ.Slots j N → R) ⧸ W j))
    {x : Spec (.of R) ⟶ (ρ.latticeAmbient N k).left} (hx : IsLatticePoint W x) (j : Fin ρ.count) :
    IsLocalPoint (W j) (x ≫ (latticeProj ρ N j).left) := fun p => by
  obtain ⟨g, hg, y, hy⟩ := exists_isFramedPoint k hW p
  refine ⟨g, hg, ?_⟩
  rw [← Category.assoc, hx _ _ hy]
  obtain ⟨d, M, J, h, hM, rfl⟩ := hy
  refine ⟨d j, ⟨chartPoint (M j) (J j) (h j), point_toBase _ _ _ _⟩, ?_, ?_⟩
  · exact (pointsEquiv_chartPoint (M j) (J j) (h j) _).trans (hM j).symm
  · exact ρ.ambientPoint_factor N M J h j

end SatakeTheory.OneLabel

end
