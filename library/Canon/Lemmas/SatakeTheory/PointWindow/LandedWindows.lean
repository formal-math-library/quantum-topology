import Canon.Lemmas.LanglandsTheory.GrassmannianModels.Model
import Canon.Lemmas.SatakeTheory.PointWindow.FibreWindow
import Canon.Lemmas.SatakeTheory.PointWindow.LoopCover
import Canon.Lemmas.SatakeTheory.PointWindow.RationalLoops
import Canon.Lemmas.Unicity.Density
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# Windows lie in the closed part of their level

The point of a loop of level `N` over an algebra of finite type lies in the closure of the points of
the loops of level `N` over the ground field.  Field points of the fibre of the Grassmannian at a
rational point have models of finite type, so the windows of all its points of level `N` lie there.

## Main results

* `SatakeTheory.OneLabel.range_windowPoint_subset`: algebras of finite type.
* `SatakeTheory.OneLabel.range_classWindow_subset`: points of the fibre.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement HopfAlgebra
open DerivedGeometry
open SatakeTheory.PointFibre (ratPoint pointClass pointClass_hom)
open LaurentSeries (mapCoeffAlgHom coeff_mapCoeffAlgHom)
open scoped TensorProduct

namespace SatakeTheory.OneLabel

section Fields

variable {k : Type u} [Field k]

/-- Points of a prestack go to points over fields at the primes. -/
theorem exists_hom_isField {P : ClassicalPrestack k} (b : P.obj) (p : PrimeSpectrum (P.p.obj b)) :
    ∃ (y : P.obj) (m : b ⟶ y), IsField (P.p.obj y) ∧
      ∀ q, PrimeSpectrum.comap (P.p.map m).hom.toRingHom q = p := by
  let f : P.p.obj b ⟶ CommAlgCat.of k p.asIdeal.ResidueField :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k (P.p.obj b) p.asIdeal.ResidueField)
  have key : ∀ (A : CommAlgCat.{u} k) (g : P.p.obj b ⟶ A)
      (e : CommAlgCat.of k p.asIdeal.ResidueField = A), g = f ≫ eqToHom e →
        IsField A ∧ ∀ q, PrimeSpectrum.comap g.hom.toRingHom q = p := by
    rintro _ _ rfl rfl
    refine ⟨Field.toIsField p.asIdeal.ResidueField, fun q => PrimeSpectrum.ext ?_⟩
    exact (congrArg (Ideal.comap (algebraMap (P.p.obj b) p.asIdeal.ResidueField))
      (Ideal.eq_bot_of_prime (K := p.asIdeal.ResidueField) q.asIdeal)).trans
        (Ideal.ker_algebraMap_residueField _)
  obtain ⟨y, m, hm⟩ := P.exists_lift b f
  refine ⟨y, m, key _ _ (@IsHomLift.codomain_eq _ _ _ _ P.p _ _ _ _ _ m hm).symm ?_⟩
  rw [@IsHomLift.fac' _ _ _ _ P.p _ _ _ _ f m hm]
  simp

/-- Domains over a common subring go to a common algebra. -/
theorem exists_common_algebra {A B C : CommAlgCat.{u} k} [IsDomain B] [IsDomain C] (φ : A ⟶ B)
    (ι : A ⟶ C) (hφ : Function.Injective φ.hom) (hι : Function.Injective ι.hom) :
    ∃ (L : CommAlgCat.{u} k) (α : B ⟶ L) (β : C ⟶ L), φ ≫ α = ι ≫ β ∧
      Nonempty (PrimeSpectrum L) := by
  let := φ.hom.toRingHom.toAlgebra
  let := ι.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun r => (φ.hom.commutes r).symm
  have : IsScalarTower k A C := .of_algebraMap_eq fun r => (ι.hom.commutes r).symm
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain A B C hφ hι
  refine ⟨CommAlgCat.of k (B ⊗[A] C), CommAlgCat.ofHom Algebra.TensorProduct.includeLeft,
    CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C).restrictScalars k),
    CommAlgCat.hom_ext (AlgHom.ext fun r => ?_),
    inferInstanceAs (Nonempty (PrimeSpectrum (B ⊗[A] C)))⟩
  exact (AlgHom.commutes (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C) r).symm

end Fields

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H} {N : ℕ}

section Levels

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] {f : R →ₐ[k] S}
  (hf : Function.Injective f) {g : LoopGroup k H R}

include hf

theorem HasPoleOrder.of_injective (hg : HasPoleOrder ρ N (pointsMap k H (mapCoeffAlgHom f) g)) :
    HasPoleOrder ρ N g := fun j a b i hi => hf (by
  rw [map_zero, ← hg j a b i hi, matrix_map, Matrix.map_apply, coeff_mapCoeffAlgHom])

/-- Levels are seen after injective maps. -/
theorem HasLevel.of_injective (hg : HasLevel ρ N (pointsMap k H (mapCoeffAlgHom f) g)) :
    HasLevel ρ N g :=
  ⟨hg.1.of_injective hf, .of_injective hf (by rw [map_inv]; exact hg.2)⟩

end Levels

/-- Arcs keep levels. -/
theorem HasLevel.mul_toLoopGroup {R : CommAlgCat.{u} k} {g : LoopGroup k H R}
    (hg : HasLevel ρ N g) (a : ArcGroup k H R) :
    HasLevel ρ N (g * ArcGroup.toLoopGroup k H R a) := by
  have h := hg.mul_loops_mul (DiscChange.id R) 1 a
  rw [map_one, one_mul] at h
  exact h

variable [IsAlgClosed k]

/-- **Points of loops over an algebra of finite type** lie in the closed part of the level. -/
theorem range_windowPoint_subset {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    {g : LoopGroup k H R} (hg : HasLevel ρ N g) :
    Set.range (windowPoint hg) ⊆ closure (ρ.levelPoints N Set.univ) := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  have : JacobsonSpace (Spec (.of R)) := inferInstanceAs (JacobsonSpace (PrimeSpectrum R))
  rw [← Set.image_univ, ← closure_closedPoints (X := Spec (.of R))]
  refine (image_closure_subset_closure_image (windowPoint hg).continuous).trans (closure_mono ?_)
  rintro _ ⟨q, hq, rfl⟩
  have : q.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).1 hq
  obtain ⟨ψ, hψ⟩ := Unicity.exists_algHom_ker_eq (k := k) q.asIdeal
  refine ⟨pointsMap k H (mapCoeffAlgHom ψ) g, ⟨hasLevel_iff_isBounded.1 (hg.map ψ), trivial⟩, ?_⟩
  have hq' : PrimeSpectrum.comap ψ.toRingHom (IsLocalRing.closedPoint k) = q := by
    refine PrimeSpectrum.ext (Eq.trans ?_ hψ)
    exact congrArg (Ideal.comap ψ.toRingHom) (IsLocalRing.eq_maximalIdeal Ideal.bot_isMaximal).symm
  rw [MatrixRealisation.loopClosedPoint, ← windowPoint_eq_loopPoint (hg.map ψ),
    ← map_windowPoint hg ψ]
  exact congrArg (windowPoint hg) hq'

variable [Algebra.FinitePresentation k H]

/-- The point of a loop whose class comes from an algebra of finite type. -/
theorem windowPoint_comap_mem {R L B : CommAlgCat.{u} k} [Algebra.FiniteType k B]
    {g : LoopGroup k H R} (hg : HasLevel ρ N g) (θ : R ⟶ L) (β : B ⟶ L) {g' : LoopGroup k H B}
    (h : (torsorGrassmannian (hopfGroup k H)).map θ (loopTorsorClass k H R g) =
      (torsorGrassmannian (hopfGroup k H)).map β (loopTorsorClass k H B g'))
    (q : PrimeSpectrum L) : windowPoint hg (PrimeSpectrum.comap θ.hom.toRingHom q) ∈
      closure (ρ.levelPoints N Set.univ) := by
  rw [map_loopTorsorClass, map_loopTorsorClass] at h
  obtain ⟨a, ha⟩ := loopTorsorClass_eq_iff.1 h
  have hβ : HasLevel ρ N (pointsMap k H (mapCoeffAlgHom β.hom) g') :=
    ha ▸ (hg.map θ.hom).mul_toLoopGroup a
  have hg' : HasLevel ρ N (pointsMap k H (mapCoeffAlgHom β.hom.rangeRestrict) g') :=
    HasLevel.of_injective (f := β.hom.range.val) Subtype.val_injective hβ
  have e : Spec.map (CommRingCat.ofHom θ.hom.toRingHom) ≫ windowPoint hg =
      Spec.map (CommRingCat.ofHom β.hom.range.val.toRingHom) ≫ windowPoint hg' :=
    (map_windowPoint hg θ.hom).trans (((windowPoint_eq_iff (hg.map θ.hom) hβ).2 ⟨a, ha⟩).trans
      (map_windowPoint hg' β.hom.range.val).symm)
  have : Algebra.FiniteType k β.hom.range := .of_surjective β.hom.rangeRestrict
    β.hom.rangeRestrict_surjective
  refine range_windowPoint_subset hg' ⟨PrimeSpectrum.comap β.hom.range.val.toRingHom q, ?_⟩
  exact congrArg (fun f => f q) e.symm

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)

/-- **The window of a point of level `N` lies in the closed part of the level.** -/
theorem range_classWindow_subset (hH : IsReductive k H) (b : (levelFibre ht ρ N).obj) :
    Set.range (classWindow b.property).left ⊆ closure (ρ.levelPoints N Set.univ) := by
  rintro _ ⟨p, rfl⟩
  obtain ⟨g, hg, hc⟩ := b.property
  refine (congrArg (fun f => f p ∈ closure (ρ.levelPoints N Set.univ))
    (classWindow_left b.property hg hc)).mpr ?_
  let F := grassmannianGerbeAt (H := H) x
  let Gr := torsorGrassmannian (hopfGroup k H)
  obtain ⟨y, m, hy, hp⟩ := exists_hom_isField (P := F) b.obj p
  obtain ⟨a, z, φ, χ, ha, hz, hφ⟩ := LanglandsTheory.exists_model_grassmannianFibre hH x y hy
  have : IsDomain (F.p.obj z) := hz.isDomain
  have : IsDomain (F.p.obj a) := Function.Injective.isDomain (F.p.map φ).hom.toRingHom hφ
  obtain ⟨B, ι, _, _, hι, -, -, g', hg'⟩ :=
    exists_loopTorsorClass_eq_map (B := F.p.obj a) (pointClass a.obj.obj ht a.property)
  obtain ⟨L, α, β, hαβ, ⟨q⟩⟩ := exists_common_algebra (F.p.map φ) ι hφ hι
  have hz₁ := pointClass_hom ht a.property z.property φ.hom.hom
  have hz₂ := (pointClass_hom ht b.obj.property z.property (m ≫ χ).hom.hom).trans
    (congrArg (Gr.map (F.p.map (m ≫ χ))) hc.symm)
  have h₁ (c : Gr.obj (F.p.obj a)) : Gr.map α (Gr.map (F.p.map φ) c) = Gr.map β (Gr.map ι c) := by
    rw [← Functor.map_comp_apply, hαβ, Functor.map_comp_apply]
  have h₂ := (Functor.map_comp_apply Gr (F.p.map (m ≫ χ)) α
    (loopTorsorClass k H (F.p.obj b.obj) g)).trans ((congrArg (Gr.map α)
      (hz₂.symm.trans hz₁)).trans ((h₁ _).trans (congrArg (Gr.map β) hg'.symm)))
  rw [F.p.map_comp, Category.assoc] at h₂
  exact hp (PrimeSpectrum.comap (F.p.map χ ≫ α).hom.toRingHom q) ▸
    windowPoint_comap_mem hg (F.p.map m ≫ F.p.map χ ≫ α) β h₂ q

end SatakeTheory.OneLabel

end
