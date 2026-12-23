import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.WeightTriviality

/-!
# A line bundle with one weight at the points

A line bundle on `pt/𝔾ₘ × D` whose restriction to `pt/𝔾ₘ` over every point of `D` has the weight
`n` is the product of that weight and of its restriction along the section of the trivial torsor.

Original citation: Mumford, Abelian Varieties.
See more: Stacks Project, Tag 0EX7, for schemes.

## Main results

* `LanglandsSpectral.RK1.pullbackClass_point_eq_one`: line bundles are trivial at points.
* `LanglandsSpectral.RK1.sheafClass_eq_weight_mul`: the shape.
* `LanglandsSpectral.RK1.sheafClass_eq_weight_mul_prod`: the shape over a product.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack DerivedGeometry.PerfectStacks
  SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open SatakeTheory.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- **The class of a line bundle at a point is one.** -/
theorem pullbackClass_point_eq_one {Y : Prestack k} {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hM : IsLineBundle Y M) (σ : Prestack.point k ⟶ Y) : pullbackClass σ (sheafClass M) = 1 := by
  rw [pullbackClass_sheafClass, ← sheafClass_structureSheaf, sheafClass_eq_iff]
  exact nonempty_iso_structureSheaf_point _ (hM.pullback σ)

/-- The class of a line bundle is a unit. -/
theorem isUnit_sheafClass {Y : Prestack k} {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hM : IsLineBundle Y M) : IsUnit (sheafClass M) := by
  obtain ⟨g, hg, -⟩ := hM.exists_sheafClass_zpow
  exact hg ▸ g.isUnit

variable [Quasicategory (DGAlgebra k)] [IsAlgClosed k]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {Z : Prestack k}
  {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
  {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌} {g : (SheafClasses Z)ˣ}
  (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
  (hL : IsGeneratingLineBundle Z L) (hg : Units.val g = sheafClass L) (n : ℤ)
  {π : Prestack.point k ⟶ Z} (hπ : IsTrivialTorsorPoint k (AddMonoidAlgebra k ℤ) η π)

include hq hη hL hg hπ in
/-- **One weight at the points gives the shape.** -/
theorem sheafClass_eq_weight_mul {D : Prestack k} (hD : IsPerfectArtinStack D) {κ : Type w}
    {y : κ → (dgPoints D : SSet.{u + 1}) _⦋0⦌} (hy : ∀ i, IsAffineOpenPoint D (y i).1.1)
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) D.proj x) →
      ∃ i, Nonempty (Edge (y i).1.1 x))
    (hft : ∀ i, Algebra.FiniteType k (schemeRing (y i)))
    {Q : (QCoh (Prestack.prod Z D) : SSet.{u + 1}) _⦋0⦌} (hQ : IsLineBundle _ Q)
    (hpt : ∀ σ : Prestack.point k ⟶ D, pullbackClass (Prestack.prod.map (𝟙 Z) σ) (sheafClass Q) =
      pullbackClass (Prestack.prod.fst Z (Prestack.point k)) (Units.val (g ^ n))) :
    sheafClass Q = pullbackClass (Prestack.prod.fst Z D) (Units.val (g ^ n)) *
      pullbackClass (Prestack.prod.snd Z D)
        (pullbackClass (Prestack.prod.lift (toPoint D ≫ π) (𝟙 D)) (sheafClass Q)) := by
  let s := Prestack.prod.lift (toPoint D ≫ π) (𝟙 D)
  let w := (Units.map (pullbackClass (Prestack.prod.fst Z D))) (g ^ n)
  let v := (Units.map ((pullbackClass (Prestack.prod.snd Z D)).comp (pullbackClass s)))
    (isUnit_sheafClass hQ).unit
  obtain ⟨g', hg', hpow⟩ := hL.1.exists_sheafClass_zpow
  obtain rfl : g' = g := Units.ext (hg'.trans hg.symm)
  obtain ⟨M, hM, hMn⟩ := hpow n
  have hπ₁ : pullbackClass π (Units.val (g' ^ n)) = 1 := by
    rw [← hMn]; exact pullbackClass_point_eq_one hM π
  have hw : pullbackClass s (Units.val w) = 1 := by
    change pullbackClass s (pullbackClass _ (Units.val (g' ^ n))) = 1
    rw [pullbackClass_pullbackClass, Prestack.prod.lift_fst, ← pullbackClass_pullbackClass, hπ₁,
      map_one]
  have hv : pullbackClass s (Units.val v) = pullbackClass s (sheafClass Q) := by
    change pullbackClass s (pullbackClass _ (pullbackClass s (sheafClass Q))) = _
    rw [pullbackClass_pullbackClass, Prestack.prod.lift_snd, pullbackClass_pullbackClass,
      Category.id_comp]
  have h := sheafClass_eq_one_of_forall_point hq hη hL hg hD hy hcov hft hπ
    (c := sheafClass Q * Units.val (w * v)⁻¹) ?_ fun σ => ?_
  · exact Units.mul_inv_eq_one.1 h
  · rw [map_mul]
    have h₁ : Units.map (pullbackClass s) (w * v) = (isUnit_sheafClass hQ).unit.map
        (pullbackClass s) := Units.ext (by
      rw [Units.coe_map, Units.val_mul, map_mul, hw, one_mul, hv]
      rfl)
    rw [← Units.coe_map_inv, h₁]
    exact Units.mul_inv (Units.map (pullbackClass s) (isUnit_sheafClass hQ).unit)
  · let ψ := Prestack.prod.map (𝟙 Z) σ
    have h₂ : pullbackClass ψ (Units.val (w * v)) = pullbackClass ψ (sheafClass Q) := by
      rw [Units.val_mul, map_mul, hpt σ]
      change pullbackClass ψ (pullbackClass _ (Units.val (g' ^ n))) *
        pullbackClass ψ (pullbackClass _ (pullbackClass s (sheafClass Q))) = _
      rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, Prestack.prod.map_fst,
        Category.comp_id, Prestack.prod.map_snd, ← pullbackClass_pullbackClass
          (Prestack.prod.snd Z (Prestack.point k)) σ, pullbackClass_pullbackClass σ s,
        pullbackClass_point_eq_one hQ, map_one, mul_one]
    rw [map_mul, ← h₂, ← map_mul, Units.mul_inv, map_one]

include hq hη hL hg hπ in
/-- **The shape over a product.** -/
theorem sheafClass_eq_weight_mul_prod {D A : Prestack k}
    (hDA : IsPerfectArtinStack (Prestack.prod D A)) {κ : Type w}
    {y : κ → (dgPoints (Prestack.prod D A) : SSet.{u + 1}) _⦋0⦌}
    (hy : ∀ i, IsAffineOpenPoint (Prestack.prod D A) (y i).1.1)
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) (Prestack.prod D A).proj x) →
      ∃ i, Nonempty (Edge (y i).1.1 x))
    (hft : ∀ i, Algebra.FiniteType k (schemeRing (y i)))
    {Q : (QCoh (Prestack.prod (Prestack.prod Z D) A) : SSet.{u + 1}) _⦋0⦌}
    (hQ : IsLineBundle _ Q)
    (hpt : ∀ (ρ : Prestack.point k ⟶ D) (σ : Prestack.point k ⟶ A),
      pullbackClass (Prestack.prod.lift (Prestack.prod.map (𝟙 Z) ρ)
          (toPoint (Prestack.prod Z (Prestack.point k)) ≫ σ)) (sheafClass Q) =
        pullbackClass (Prestack.prod.fst Z (Prestack.point k)) (Units.val (g ^ n))) :
    sheafClass Q =
      pullbackClass (Prestack.prod.fst (Prestack.prod Z D) A ≫ Prestack.prod.fst Z D)
          (Units.val (g ^ n)) *
        pullbackClass (Prestack.prod.map (Prestack.prod.snd Z D) (𝟙 A))
          (pullbackClass (Prestack.prod.map (Prestack.prod.lift (toPoint D ≫ π) (𝟙 D)) (𝟙 A))
            (sheafClass Q)) := by
  let α : Prestack.prod Z (Prestack.prod D A) ⟶ Prestack.prod (Prestack.prod Z D) A :=
    Prestack.prod.lift (Prestack.prod.map (𝟙 Z) (Prestack.prod.fst D A))
      (Prestack.prod.snd Z _ ≫ Prestack.prod.snd D A)
  let β : Prestack.prod (Prestack.prod Z D) A ⟶ Prestack.prod Z (Prestack.prod D A) :=
    Prestack.prod.lift (Prestack.prod.fst _ A ≫ Prestack.prod.fst Z D)
      (Prestack.prod.map (Prestack.prod.snd Z D) (𝟙 A))
  have hβα : β ≫ α = 𝟙 _ := by
    refine Prestack.prod.hom_ext (Prestack.prod.hom_ext ?_ ?_) ?_
    · simp only [α, β, Category.assoc, Prestack.prod.lift_fst, Prestack.prod.map_fst,
        Category.id_comp, Category.comp_id]
    · simp only [α, β, Category.assoc, Prestack.prod.lift_fst, Prestack.prod.map_snd,
        Category.id_comp]
      rw [← Category.assoc, Prestack.prod.lift_snd, Prestack.prod.map_fst]
    · simp only [α, β, Category.assoc, Prestack.prod.lift_snd, Category.id_comp]
      rw [← Category.assoc, Prestack.prod.lift_snd, Prestack.prod.map_snd, Category.comp_id]
  obtain ⟨Q', hQ'⟩ := exists_sheafClass_eq (pullbackClass α (sheafClass Q))
  have h := sheafClass_eq_weight_mul hq hη hL hg n hπ hDA hy hcov hft (Q := _)
    (hQ.pullback α) fun σ => ?_
  · have h' := congrArg (pullbackClass β) h
    rw [← pullbackClass_sheafClass, map_mul, pullbackClass_pullbackClass β α, hβα] at h'
    rw [show pullbackClass (𝟙 _) (sheafClass Q) = sheafClass Q by
      rw [pullbackClass_sheafClass, underlyingPullback_id]; rfl] at h'
    refine h'.trans ?_
    simp only [pullbackClass_pullbackClass]
    have e₁ : β ≫ Prestack.prod.fst Z _ = Prestack.prod.fst (Prestack.prod Z D) A ≫
        Prestack.prod.fst Z D := Prestack.prod.lift_fst _ _
    have e₂ : β ≫ Prestack.prod.snd Z _ ≫
        Prestack.prod.lift (toPoint (Prestack.prod D A) ≫ π) (𝟙 _) ≫ α =
        Prestack.prod.map (Prestack.prod.snd Z D) (𝟙 A) ≫
          Prestack.prod.map (Prestack.prod.lift (toPoint D ≫ π) (𝟙 D)) (𝟙 A) := by
      rw [← Category.assoc, Prestack.prod.lift_snd]
      congr 1
      refine Prestack.prod.hom_ext (Prestack.prod.hom_ext ?_ ?_) ?_
      · simp only [α, Category.assoc, Prestack.prod.lift_fst, Prestack.prod.map_fst,
          Category.comp_id]
        rw [← Category.assoc, toPoint_ext (Prestack.prod.fst D A ≫ toPoint D) (toPoint _)]
      · simp only [α, Category.assoc, Prestack.prod.lift_fst, Prestack.prod.lift_snd,
          Prestack.prod.map_snd, Prestack.prod.map_fst, Category.comp_id]
        rw [← Category.assoc, Prestack.prod.lift_snd, Category.id_comp]
      · simp only [α, Category.assoc, Prestack.prod.lift_snd, Prestack.prod.map_snd,
          Category.comp_id]
        rw [← Category.assoc, Prestack.prod.lift_snd, Category.id_comp]
    rw [e₁, e₂]
  · rw [← pullbackClass_sheafClass, pullbackClass_pullbackClass]
    rw [← hpt (σ ≫ Prestack.prod.fst D A) (σ ≫ Prestack.prod.snd D A)]
    congr 1
    congr 1
    refine Prestack.prod.hom_ext ?_ ?_
    · simp only [α, Category.assoc, Prestack.prod.lift_fst, Prestack.prod.map_map, Category.id_comp]
    · simp only [α, Category.assoc, Prestack.prod.lift_snd]
      rw [← Category.assoc, Prestack.prod.map_snd, Category.assoc,
        toPoint_ext (Prestack.prod.snd Z (Prestack.point k)) (toPoint _)]

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
