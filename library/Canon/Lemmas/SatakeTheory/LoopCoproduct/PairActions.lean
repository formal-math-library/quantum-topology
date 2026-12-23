/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.LiftCup
import Canon.Lemmas.SatakeTheory.LoopCoproduct.OddDegrees
import Canon.Lemmas.SatakeTheory.LoopCoproduct.PairReading
import Canon.Lemmas.SatakeTheory.LoopCoproduct.PairReading.Supports

/-!
# The cohomology of convolutions reads cup products

Read on pairs of graphs, classes on the affine Grassmannian act on the cohomology of a convolution
by the cup product with their inverse images along the multiplication of loops, and on that of the
two factors by those with their inverse images along the two projections.

## Main results

* `SatakeTheory.readsOnWindows_loopReading`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  LanglandsStatement.MatrixRealisation DerivedCategory TopologicalSpace LanglandsSatake.SmoothSpace
  LanglandsSatake.PairingWindows
open scoped CategoryTheory.MonoidalCategory TensorProduct

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback
  zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient smooth_graphAmbient
  smooth_graphLattice smooth_prod smooth_comp_left smooth_prod_fst smooth_prod_snd smooth_graphComp

/-- Classes have inverse images on the preimage of their closed subset. -/
theorem exists_isInverseImage_preimage {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsProper X.hom] [Smooth Y.hom]
    {Z : Set X.left} {hZ : IsClosed Z} {a : ℕ} (hY : smoothSeparated k Y) (hX : smoothSeparated k X)
    (f : Y ⟶ X) [Smooth f.left] (x : closedCohomology X hZ a) :
    ∃ (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)))
      (t : (singleFunctor _ 0).obj (structureModule Y) ⟶ K)
      (y : ShiftedHom ((singleFunctor _ 0).obj (structureModule Y)) K (a : ℤ)),
      IsConstantComplex (Closeds.preimage ⟨Z, hZ⟩ f.left.continuous) t ∧ IsInverseImage f x t y :=
  have ht := (isConstantComplex_toConstantComplex X hZ).inverseImage hY hX f
  (existsUnique_isInverseImage hY hX ht (fun _ hp => hp) x).exists.elim fun y hy =>
    ⟨_, _, y, ht, hy⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ]
  [_root_.Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ} {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  {hγ : ∀ n, IsFundamentalClass (γ n)} [MonoidalCategory (ρ.SatakeCategory P)]
  {Ψ : GraphPairing P ρ}

section Actions

variable {A B : ρ.SatakeCategory P} {n L N b : ℕ}
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (loopFactors ρ N b)))}
  {t : (singleFunctor _ 0).obj (structureModule (loopFactors ρ N b)) ⟶ K}
  (ht : IsConstantComplex (windowPart ρ L N b) t)
  (hM : IsHolonomicDModule (loopModule P ρ A B N b))
  (hZ : ∀ V : (loopFactors ρ N b).left.Opens, Disjoint (V : Set (loopFactors ρ N b).left)
    (windowPart ρ L N b) → IsZeroOn (loopModule P ρ A B N b) V)
  {a : ℕ} {x : LevelClasses ρ a} {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ}
  (hη : IsActionOf ρ γ P x η)
  {z : ShiftedHom ((singleFunctor _ 0).obj (structureModule (loopFactors ρ N b))) K (a : ℤ)}

include ht hM hZ

section Cup

include hη

/-- **Classes act on the cohomology of a convolution** by their inverse images along the
multiplication of loops. -/
theorem isPointCup_loopClasses (hAB : HasSatakeLevel ρ P (A ⊗ B) n) (hn : n ≤ N + b) (hb : L ≤ b)
    (hz : IsInverseImage (graphComp ρ 0 b (N + b) ≫ graphLattice ρ 0 (N + b)) (x (N + b)) t z)
    (v : (ρ.cohomology P γ).obj (A ⊗ B)) :
    IsPointCup t z (loopClasses P ρ γ hγ Ψ A B N b v)
      (loopClasses P ρ γ hγ Ψ A B N b ((η.app (A ⊗ B)).hom v)) := by
  rw [loopClasses_apply, loopClasses_apply]
  exact isPointCup_mult ρ γ hγ hη hAB hn
    (fun p hp => graphComp_mem_grassmannianPart ρ (p := p) hp hb) ht hz hM hZ _ v

/-- **Classes of even degree act on the second factor** by their inverse images along the second
projection. -/
theorem isPointCup_boxClasses_snd (ha : Even a) (hB : HasSatakeLevel ρ P B n) (hn : n ≤ b)
    (hb : L ≤ b) (hz : IsInverseImage (prod.snd ≫ graphLattice ρ 0 b) (x b) t z)
    (l : PointClasses (windowSpace ρ b (N + b)) (windowObj ρ P A b (N + b)))
    (v : (ρ.cohomology P γ).obj B) :
    IsPointCup (R := loopFactorSpace k ρ N b) (M := loopModule P ρ A B N b) t z
      (boxClasses l (latticeReading P ρ γ hγ B b v))
      (boxClasses l (latticeReading P ρ γ hγ B b ((η.app B).hom v))) := by
  obtain ⟨K₁, t₁, y₁, ht₁, hy₁⟩ := exists_isInverseImage_preimage
    (Y := (windowSpace ρ 0 b).toOver) (smoothSeparated_graphAmbient ρ 0 b)
    (smoothSeparated_latticeAmbient ρ b) (graphLattice ρ 0 b) (x b)
  exact isPointCup_boxClasses_right_of_inverseImage (J := windowSpace ρ b (N + b))
    (A := windowSpace ρ 0 b) (p := sndHom _ _) (g := graphLattice ρ 0 b) (Z := grassmannianPart ρ b)
    (hZ := isClosed_grassmannianPart ρ b) (t := t) (y := z)
    (t₁ := t₁) (y₁ := y₁) ha (sndUnitAlong_sndHom _ _)
    (smoothSeparated_graphAmbient ρ b (N + b)) (smoothSeparated_graphAmbient ρ 0 b)
    (smoothSeparated_latticeAmbient ρ b) (W := windowPart ρ L N b)
    (fun p hp => snd_mem_grassmannianPart ρ (p := p) hp hb) ht hz hM hZ ht₁ hy₁ l
    (isPointCup_systemBottom ρ γ hγ hη hB hn ht₁ hy₁ v)

end Cup

/-- Classes act on the classes read on pairs of graphs along the multiplication. -/
theorem actsAlong_loopReading
    (hAB : HasSatakeLevel ρ P (A ⊗ B) n) (hn : n ≤ N + b) (hb : L ≤ b) :
    ActsAlong (γ := γ) P t (graphComp ρ 0 b (N + b) ≫ graphLattice ρ 0 (N + b))
      (loopReading P ρ γ hγ Ψ A B N b) fun η => (η.app (A ⊗ B)).hom := by
  intro a x η hη z hz v
  rw [loopReading_apply, loopReading_apply]
  exact isFamilyCup_readPoint.2 (isPointCup_loopClasses ht hM hZ hη hAB hn hb hz v)

variable [(ρ.cohomology P γ).Monoidal]
  {l : (ρ.cohomology P γ).obj A →
    PointClasses (windowSpace ρ b (N + b)) (windowObj ρ P A b (N + b))}
  (e : ∀ v : (ρ.cohomology P γ).obj A × (ρ.cohomology P γ).obj B,
    loopReading P ρ γ hγ Ψ A B N b
        ((Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom (v.1 ⊗ₜ[k] v.2)) =
      readPoint (loopFactorSpace k ρ N b) (loopModule P ρ A B N b)
        (boxClasses (l v.1) (latticeReading P ρ γ hγ B b v.2)))

include e

set_option maxHeartbeats 1000000 in
/-- Classes act on the first factor along the first projection. -/
theorem actsAlong_fst_loopReading (hb : L ≤ b)
    (hl : ∀ {a : ℕ} {x : LevelClasses ρ a} {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ},
      IsActionOf ρ γ P x η → ∀ {K₁ : DerivedCategory (SheafOfModules.{u}
          (differentialOperatorSheaf (windowSpace ρ b (N + b)).toOver))}
        {t₁ : (singleFunctor _ 0).obj (structureModule (windowSpace ρ b (N + b)).toOver) ⟶ K₁}
        {y₁ : ShiftedHom ((singleFunctor _ 0).obj
          (structureModule (windowSpace ρ b (N + b)).toOver)) K₁ (a : ℤ)},
        IsConstantComplex (Closeds.preimage
          ⟨grassmannianPart ρ (N + b), isClosed_grassmannianPart ρ (N + b)⟩
            (graphLattice ρ b (N + b)).left.continuous) t₁ →
        IsInverseImage (graphLattice ρ b (N + b)) (x (N + b)) t₁ y₁ →
          ∀ u, IsPointCup t₁ y₁ (l u) (l ((η.app A).hom u))) :
    ActsAlong (γ := γ) P t (prod.fst ≫ graphLattice ρ b (N + b))
      (fun v : (ρ.cohomology P γ).obj A × (ρ.cohomology P γ).obj B =>
        loopReading P ρ γ hγ Ψ A B N b
          ((Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom (v.1 ⊗ₜ[k] v.2)))
      fun η v => ((η.app A).hom v.1, v.2) := by
  intro a x η hη z hz v
  obtain ⟨K₁, t₁, y₁, ht₁, hy₁⟩ := exists_isInverseImage_preimage
    (Y := (windowSpace ρ b (N + b)).toOver) (smoothSeparated_graphAmbient ρ b (N + b))
    (smoothSeparated_latticeAmbient ρ (N + b)) (graphLattice ρ b (N + b)) (x (N + b))
  have h := isPointCup_boxClasses_left_of_inverseImage
    (J := windowSpace ρ b (N + b)) (A := windowSpace ρ 0 b) (p := fstHom _ _)
    (g := graphLattice ρ b (N + b)) (Z := grassmannianPart ρ (N + b))
    (hZ := isClosed_grassmannianPart ρ (N + b)) (t := t) (y := z) (t₁ := t₁) (y₁ := y₁)
    (fstUnitAlong_fstHom _ _) (smoothSeparated_graphAmbient ρ b (N + b))
    (smoothSeparated_graphAmbient ρ 0 b) (smoothSeparated_latticeAmbient ρ (N + b))
    (W := windowPart ρ L N b) (fun p hp => fst_mem_grassmannianPart ρ (p := p) hp hb) ht hz hM hZ
    ht₁ hy₁ (hl hη ht₁ hy₁ v.1) (latticeReading P ρ γ hγ B b v.2)
  have h' := (isFamilyCup_readPoint (R := loopFactorSpace k ρ N b)
    (M := loopModule P ρ A B N b)).2 h
  have e₁ := e v
  have e₂ := e ((η.app A).hom v.1, v.2)
  dsimp only at e₂ ⊢
  rw [e₁, e₂]
  exact h'

set_option maxHeartbeats 1000000 in
/-- Classes act on the second factor along the second projection. -/
theorem actsAlong_snd_loopReading [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) (hB : HasSatakeLevel ρ P B n) (hn : n ≤ b) (hb : L ≤ b) :
    ActsAlong (γ := γ) P t (prod.snd ≫ graphLattice ρ 0 b)
      (fun v : (ρ.cohomology P γ).obj A × (ρ.cohomology P γ).obj B =>
        loopReading P ρ γ hγ Ψ A B N b
          ((Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom (v.1 ⊗ₜ[k] v.2)))
      fun η v => (v.1, (η.app B).hom v.2) := by
  intro a x η hη z hz v
  obtain ha | ha := Nat.even_or_odd a
  · have h := (isFamilyCup_readPoint (R := loopFactorSpace k ρ N b)
      (M := loopModule P ρ A B N b)).2 (isPointCup_boxClasses_snd (hγ := hγ) ht hM hZ hη ha hB hn hb
        hz (l v.1) v.2)
    have e₁ := e v
    have e₂ := e (v.1, (η.app B).hom v.2)
    dsimp only at e₂ ⊢
    rw [e₁, e₂]
    exact h
  · have := subsingleton_closedCohomology_part hG P (ρ := ρ) ha b
    rw [Subsingleton.elim (x b) 0] at hz
    have hz₀ := hz.eq_zero
    have h : (η.app B).hom v.2 = 0 := by rw [hη.eq_zero_of_odd hG hγ ha]; rfl
    dsimp only
    rw [h, TensorProduct.tmul_zero, map_zero, map_zero, hz₀]
    exact IsFamilyCup.zero_class fun n => (ht.2 _ (holonomicOn_single hM hZ n) _).exists

end Actions

set_option maxHeartbeats 1000000 in
/-- **The cohomology of a convolution, read on pairs of graphs, reads cup products.** -/
theorem readsOnWindows_loopReading [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) (hdelta : IsDeltaAtBasePoint ρ P (𝟙_ (ρ.SatakeCategory P)))
    [μ : (ρ.cohomology P γ).Monoidal] {lift : ∀ A b c, (ρ.cohomology P γ).obj A →ₗ[k]
      PointClasses (windowSpace ρ b c) (windowObj ρ P A b c)}
    (hK : IsLoopKunneth P ρ γ hγ Ψ μ lift) (A B : ρ.SatakeCategory P) :
    ∃ n, ∀ L N b, n ≤ L → L ≤ N → L ≤ b →
      ReadsOnWindows P L N b (loopReading P ρ γ hγ Ψ A B N b) := by
  obtain ⟨n₁, h₁⟩ := exists_supports_windowPair ρ P A B
  obtain ⟨n₂, h₂⟩ := hK.injective_loopClasses A B
  obtain ⟨n₃, h₃⟩ := hK.loopClasses_μ A B
  obtain ⟨n₄, h₄⟩ := exists_isPointCup_lift hG hdelta hK A
  refine ⟨n₁ + n₂ + n₃ + n₄ + satakeLevel ρ P (A ⊗ B) + satakeLevel ρ P B,
    fun L N b hL hN hb => ?_⟩
  have h := h₁ L N b (by omega) hN hb
  have hM : IsHolonomicDModule (loopModule P ρ A B N b) := h.1
  have hZ : ∀ V : (loopFactors ρ N b).left.Opens, Disjoint (V : Set (loopFactors ρ N b).left)
    (windowPart ρ L N b) → IsZeroOn (loopModule P ρ A B N b) V := h.2
  have e : ∀ v : (ρ.cohomology P γ).obj A × (ρ.cohomology P γ).obj B,
      loopReading P ρ γ hγ Ψ A B N b
          ((Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom (v.1 ⊗ₜ[k] v.2)) =
        readPoint (loopFactorSpace k ρ N b) (loopModule P ρ A B N b)
          (boxClasses (lift A b (N + b) v.1) (latticeReading P ρ γ hγ B b v.2)) := fun v => by
    rw [loopReading_apply, h₃ N b (by omega) (by omega)]
  exact
    { holonomic := hM
      isZeroOn := hZ
      injective := (readPoint (loopFactorSpace k ρ N b)
        (loopModule P ρ A B N b)).injective.comp (h₂ N b (by omega) (by omega))
      mul := fun ht => actsAlong_loopReading ht hM hZ
        (hasSatakeLevel_satakeLevel ρ P (A ⊗ B)) (by omega) hb
      fst := fun ht => actsAlong_fst_loopReading ht hM hZ e hb (h₄ N b (by omega) (by omega))
      snd := fun ht => actsAlong_snd_loopReading ht hM hZ e hG
        (hasSatakeLevel_satakeLevel ρ P B) (by omega) hb }

end SatakeTheory

end
