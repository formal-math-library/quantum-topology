/-
The bounded derived category of coherent sheaves on the point `Y₀ × Y₀`.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.PointVariety
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.FourierMukaiPoint
import Canon.Lemmas.StatementNotions.CautisKamnitzer.KernelToModules
import Canon.Lemmas.StatementNotions.EquivariantSheaf.TransformComposition

/-!
# The bounded derived category of the point `Y₀ × Y₀`

Objects of `D(Y₀ × Y₀)` are classified by the dimensions of their cohomology in each degree and
weight, and they are sums of shifted and twisted copies of the structure sheaf.

## Main definitions

* `FurtherTheory.TangleKernel.line`: the structure sheaf in one degree and one weight.

## Main results

* `FurtherTheory.TangleKernel.nonempty_iso_iff_finrank_cohomology`
* `FurtherTheory.TangleKernel.exists_finrank_cohomology_eq`
* `FurtherTheory.TangleKernel.exists_nonempty_iso_biproduct_line`
* `FurtherTheory.TangleKernel.nonempty_transform_line_iso`
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram CautisKamnitzer

noncomputable section

namespace FurtherTheory.TangleKernel

open EquivariantSheaf StatementNotions.CautisKamnitzer

variable {N : ℕ} {s : ℤ} {w : Fin 2 → ℤ}

variable (N s w) in
/-- The point `Y₀ × Y₀`. -/
abbrev linkPoint : GradedRingDiagram (ChartSet 0 × ChartSet 0) :=
  (chartDiagram (Nat.zero_le N) (-2 * s) w).prod (chartDiagram (Nat.zero_le N) (-2 * s) w)

variable (N s w) in
/-- Modules on the point as graded vector spaces. -/
abbrev linkPointEquivalence : (linkPoint N s w).Modules ≌ GradedObject ℤ (ModuleCat.{0} ℂ) :=
  (pointLikeEquivalence (linkPoint N s w)).trans pointEquivalence

/-- The weight pieces are the bigraded cohomology. -/
def cohomologyIso (K : BoundedDerived (linkPoint N s w)) (i j : ℤ) :
    DerivedCategory.weightPiece (linkPointEquivalence N s w) ((toModules _).obj K) i j ≅
      cohomology s w K i j :=
  valueIso (linkPoint N s w) ((DerivedCategory.homologyFunctor _ i).obj ((toModules _).obj K)) rfl

theorem finrank_cohomology (K : BoundedDerived (linkPoint N s w)) (i j : ℤ) :
    Module.finrank ℂ (DerivedCategory.weightPiece (linkPointEquivalence N s w)
      ((toModules _).obj K) i j) = Module.finrank ℂ (cohomology s w K i j) :=
  (cohomologyIso K i j).toLinearEquiv.finrank_eq

/-- Objects of the point have finite bigraded cohomology. -/
theorem finite_weightPiece (K : BoundedDerived (linkPoint N s w)) (i j : ℤ) :
    Module.Finite ℂ (DerivedCategory.weightPiece (linkPointEquivalence N s w)
      ((toModules _).obj K) i j) :=
  (exists_finite_pointLike _ (isBoundedCoherent_toModules K)).1 i j

theorem finite_cohomology (K : BoundedDerived (linkPoint N s w)) (i j : ℤ) :
    Module.Finite ℂ (cohomology s w K i j) :=
  have := finite_weightPiece K i j
  Module.Finite.equiv (cohomologyIso K i j).toLinearEquiv

/-- **Objects of the point are classified by the dimensions** of their bigraded cohomology. -/
theorem nonempty_iso_iff_finrank_cohomology (K K' : BoundedDerived (linkPoint N s w)) :
    Nonempty (K ≅ K') ↔ ∀ i j, Module.finrank ℂ (cohomology s w K i j) =
      Module.finrank ℂ (cohomology s w K' i j) := by
  simp_rw [← finrank_cohomology]
  rw [← DerivedCategory.nonempty_iso_iff_finrank _ (finite_weightPiece K) (finite_weightPiece K')]
  exact ⟨fun ⟨e⟩ => ⟨(toModules _).mapIso e⟩, fun ⟨e⟩ => ⟨(toModules _).preimageIso e⟩⟩

instance {P : Type} [Preorder P] (X : GradedRingDiagram P) [IsSmoothVariety X] :
    (toModules X).Additive :=
  inferInstanceAs (DerivedCategory.Bounded.ι ⋙ (isCoherent X).ι.mapDerivedCategory).Additive

variable (N s w) in
/-- The structure sheaf in the degree `i` and the weight `j`. -/
def line (i j : ℤ) : BoundedDerived (linkPoint N s w) :=
  (twist (-j)).obj ((diagonalKernel s w (Nat.zero_le N))⟦-i⟧)

/-- A twisted sheaf in one degree, as a complex of modules. -/
def twistSingleToModules {P : Type} [Preorder P] (X : GradedRingDiagram P) [IsSmoothVariety X]
    (k n : ℤ) (M : Coh X) :
    (toModules X).obj ((twist k).obj ((single X n).obj M)) ≅
      (DerivedCategory.singleFunctor _ n).obj ((X.twist (-k)).obj ((isCoherent X).ι.obj M)) :=
  (twistToModules k).app _ ≪≫ (X.derivedTwist (-k)).mapIso ((singleToModules X n).app M) ≪≫
    ((X.twist (-k)).mapDerivedCategorySingleFunctor n).app _

/-- The line of the weight `j` in the degree `i`. -/
theorem nonempty_toModules_line_iso (i j : ℤ) : Nonempty ((toModules _).obj (line N s w i j) ≅
    (DerivedCategory.singleFunctor _ i).obj (pointLikeLine (linkPoint N s w) j)) := by
  let Z := linkPoint N s w
  obtain ⟨e⟩ := nonempty_twist_diagonalSheaf_iso_pointLikeLine N (-2 * s) w (-0)
  let e₀ : (toModules Z).obj (diagonalKernel s w (Nat.zero_le N)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (pointLikeLine Z 0) :=
    twistSingleToModules Z 0 0 _ ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso
      (e ≪≫ eqToIso (congrArg (pointLikeLine Z) (by simp)))
  exact ⟨(twistToModules (-j)).app _ ≪≫
    (Z.derivedTwist (- -j)).mapIso (((toModules Z).commShiftIso (-i)).app _ ≪≫
      (shiftFunctor _ (-i)).mapIso e₀ ≪≫
      ((DerivedCategory.singleFunctors Z.Modules).shiftIso (-i) i 0 (by omega)).app _) ≪≫
    ((Z.twist (- -j)).mapDerivedCategorySingleFunctor i).app _ ≪≫
    (DerivedCategory.singleFunctor _ i).mapIso (pointLikeLineTwistIso Z (- -j) ≪≫
      eqToIso (congrArg (pointLikeLine Z) (neg_neg j)))⟩

/-- A complex of modules on the point with finite bigraded cohomology is a sum of lines. -/
theorem nonempty_toModules_biproduct_line_iso (A : DerivedCategory (linkPoint N s w).Modules)
    (S T : Finset ℤ)
    (hfin : ∀ i j, Module.Finite ℂ (DerivedCategory.weightPiece (linkPointEquivalence N s w) A i j))
    (hS : ∀ i ∉ S, IsZero ((DerivedCategory.homologyFunctor _ i).obj A))
    (hT : ∀ i, ∀ j ∉ T,
      Module.finrank ℂ (DerivedCategory.weightPiece (linkPointEquivalence N s w) A i j) = 0) :
    Nonempty ((toModules _).obj (⨁ fun p : (Σ i : S, Σ j : T, Fin (Module.finrank ℂ
      (DerivedCategory.weightPiece (linkPointEquivalence N s w) A i.1 j.1))) =>
        line N s w p.1.1 p.2.1.1) ≅ A) := by
  have := Abelian.hasFiniteBiproducts (C := (linkPoint N s w).Modules)
  obtain ⟨u⟩ := DerivedCategory.nonempty_biproduct_lines_iso _ A S T hfin hS hT
  exact ⟨(toModules _).mapBiproduct _ ≪≫
    biproduct.mapIso (fun p => (nonempty_toModules_line_iso p.1.1 p.2.1.1).some) ≪≫ u⟩

/-- **Every finitely supported family of dimensions occurs.** -/
theorem exists_finrank_cohomology_eq (f : ℤ × ℤ →₀ ℕ) : ∃ K : BoundedDerived (linkPoint N s w),
    ∀ i j, Module.finrank ℂ (cohomology s w K i j) = f (i, j) := by
  classical
  obtain ⟨A, hfin, hdim, hzero⟩ :=
    DerivedCategory.exists_finrank_homology_eq (linkPointEquivalence N s w) f
  obtain ⟨K, u⟩ : ∃ K : BoundedDerived (linkPoint N s w), Nonempty ((toModules _).obj K ≅ A) :=
    ⟨_, nonempty_toModules_biproduct_line_iso A (f.support.image Prod.fst)
      (f.support.image Prod.snd) hfin hzero fun i j hj => (hdim i j).trans <| by
        by_contra h
        exact hj (Finset.mem_image.2 ⟨(i, j), Finsupp.mem_support_iff.2 h, rfl⟩)⟩
  exact ⟨K, fun i j => (finrank_cohomology K i j).symm.trans
    (((DerivedCategory.nonempty_iso_iff_finrank _ (finite_weightPiece K) hfin).1 u i j).trans
      (hdim i j))⟩

/-- **Every object of the point is the sum of its cohomology**, as copies of the structure sheaf in
each degree and weight. -/
theorem exists_nonempty_iso_biproduct_line (K : BoundedDerived (linkPoint N s w)) :
    ∃ T : Finset (ℤ × ℤ), (∀ i j, (i, j) ∉ T → Module.finrank ℂ (cohomology s w K i j) = 0) ∧
      Nonempty (K ≅ ⨁ fun t : (p : {p // p ∈ T}) × Fin (Module.finrank ℂ
        (cohomology s w K p.1.1 p.1.2)) => line N s w t.1.1.1 t.1.1.2) := by
  obtain ⟨hfin, S, T, hS, hT⟩ := exists_finite_pointLike _ (isBoundedCoherent_toModules K)
  obtain ⟨u⟩ := nonempty_toModules_biproduct_line_iso _ S T hfin hS hT
  refine ⟨S ×ˢ T, fun i j h => ?_, ?_⟩
  · by_cases hj : j ∈ T
    · have h0 := hS i fun hi => h (Finset.mem_product.2 ⟨hi, hj⟩)
      have : Subsingleton (cohomology s w K i j) := ModuleCat.subsingleton_of_isZero
        ((IsZero.iff_id_eq_zero _).2 (congrArg (fun φ => φ.hom.app (⟨(⟨Finset.univ,
          Finset.univ_nonempty⟩, ⟨Finset.univ, Finset.univ_nonempty⟩), j⟩ : (linkPoint N s w).Site))
            (h0.eq_of_src (𝟙 _) 0)))
      exact Module.finrank_zero_of_subsingleton
    · exact (finrank_cohomology K i j).symm.trans (hT i j hj)
  let σ : (p : {p // p ∈ S ×ˢ T}) × Fin (Module.finrank ℂ (cohomology s w K p.1.1 p.1.2)) ≃
      (Σ i : S, Σ j : T, Fin (Module.finrank ℂ (DerivedCategory.weightPiece
        (linkPointEquivalence N s w) ((toModules _).obj K) i.1 j.1))) :=
    { toFun := fun p => ⟨⟨p.1.1.1, (Finset.mem_product.1 p.1.2).1⟩,
        ⟨p.1.1.2, (Finset.mem_product.1 p.1.2).2⟩, finCongr (finrank_cohomology K _ _).symm p.2⟩
      invFun := fun p => ⟨⟨(p.1.1, p.2.1.1), Finset.mem_product.2 ⟨p.1.2, p.2.1.2⟩⟩,
        finCongr (finrank_cohomology K _ _) p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨((toModules _).preimageIso u).symm ≪≫ (biproduct.whiskerEquiv σ fun _ => Iso.refl _).symm⟩

section Transform

variable {ι Q J : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] [Preorder Q] [Fintype J]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}
  [IsSmoothProjective X] [IsSmoothVariety Y]

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts in
/-- The transform of a sum of kernels is the sum of the transforms. -/
theorem nonempty_transform_iso_biproduct {K : BoundedDerived (X.prod Y)}
    {L : J → BoundedDerived (X.prod Y)} (e : K ≅ ⨁ L) :
    Nonempty (transform K ≅ ⨁ fun j => transform (L j)) :=
  let R := (Functor.whiskeringRight (BoundedDerived X) _ _).obj (toModules Y)
  let F := toModules (X.prod Y) ⋙ fourierMukai X Y ⋙ (Functor.whiskeringLeft _ _ _).obj (toModules X)
  ⟨Functor.fullyFaithfulCancelRight (toModules Y) (transformToModules K ≪≫ F.mapIso e ≪≫
    F.mapBiproduct L ≪≫ biproduct.mapIso (fun j => (transformToModules (L j)).symm) ≪≫
    (R.mapBiproduct fun j => transform (L j)).symm)⟩

end Transform

/-- **The transform of a line** is a shift and a twist. -/
theorem nonempty_transform_line_iso (i j : ℤ) :
    Nonempty (transform (line N s w i j) ≅
      shiftFunctor (BoundedDerived (chartDiagram (Nat.zero_le N) (-2 * s) w)) (-i) ⋙ twist (-j)) := by
  let := wordOrder 0
  let Z := chartDiagram (Nat.zero_le N) (-2 * s) w
  obtain ⟨e⟩ := nonempty_toModules_line_iso (N := N) (s := s) (w := w) i j
  exact ⟨Functor.fullyFaithfulCancelRight (toModules Z) (transformToModules _ ≪≫
    Functor.isoWhiskerLeft (toModules Z) ((fourierMukai Z Z).mapIso e ≪≫
      fourierMukaiLineIso Z j i ≪≫
      Functor.isoWhiskerRight (eqToIso (congrArg Z.derivedTwist (neg_neg j).symm)) _ ≪≫
      ((Z.twist (- -j)).mapDerivedCategory.commShiftIso (-i)).symm) ≪≫
    Functor.isoWhiskerRight ((toModules Z).commShiftIso (-i)).symm (Z.derivedTwist (- -j)) ≪≫
    Functor.isoWhiskerLeft (shiftFunctor _ (-i)) (twistToModules (-j)).symm)⟩

end FurtherTheory.TangleKernel

end
