import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.ValuativeExtension
import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.StepFunctor

/-!
# Chains over valuation rings

Let `V` be a valuation ring over `k` with algebraically closed fraction field `K`.  A chain on a
smooth projective curve over `K` by which one colour acts comes from a chain over `V`, because
the points of the curve and the modifications of bundles extend.

## Main results

* `SatakeTheory.CoarseFunctor.exists_map_eq`: morphisms of a prestack over given ones.
* `SatakeTheory.CoarseFunctor.exists_chain_over_valuationRing`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory.Hecke SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre

namespace SatakeTheory.CoarseFunctor

/-- In a prestack in groupoids every morphism factors those over a composite with its map. -/
theorem exists_map_eq {k : Type u} [CommRing k] (Y : DerivedGeometry.ClassicalPrestack k)
    {a b c : Y.obj} (g : a ⟶ b) (g' : a ⟶ c) (h : Y.p.obj b ⟶ Y.p.obj c)
    (e : Y.p.map g ≫ h = Y.p.map g') : ∃ m : b ⟶ c, Y.p.map m = h := by
  have : Y.p.IsHomLift (Y.p.map g ≫ h) g' := e ▸ IsHomLift.map Y.p g'
  obtain ⟨m, ⟨hm, -⟩, -⟩ := (Y.isStronglyCocartesian g).universal_property' h g'
  exact ⟨m, (IsHomLift.eq_of_isHomLift Y.p h m).symm⟩

variable {k H V K : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [CommRing V] [IsDomain V] [ValuationRing V] [Field K] [IsAlgClosed K]
  [Algebra k V] [Algebra k K] [Algebra V K] [IsScalarTower k V K] [IsFractionRing V K]
  {ι : Type u} [Fintype ι]

variable (V K) in
include hH in
/-- The points of the curve and the modifications over an algebra extend over a valuation ring. -/
theorem exists_extension {R : CommAlgCat.{u} k} (e : R = CommAlgCat.of k K) {n : Type*}
    (l : ι → n) (hl : Function.Injective l) (z : n → (testScheme R ⟶ X))
    (P : HeckePoint X (hopfGroup k H) ι) (hP : P.algebra = R)
    (hz : ∀ i, z (l i) = testHom (eqToHom hP) ≫ P.points i) :
    ∃ (y : n → (testScheme (CommAlgCat.of k V) ⟶ X))
      (S Q : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (CommAlgCat.of k V)))
      (β : S.pullback (graphsComplementι fun i => y (l i)) ≅
        Q.pullback (graphsComplementι fun i => y (l i)))
      (g : (⟨CommAlgCat.of k V, fun i => y (l i), S, Q, β⟩ : HeckePoint X (hopfGroup k H) ι) ⟶ P),
      HeckePoint.Hom.map g ≫ eqToHom (hP.trans e) = fractionHom k V K ∧
      ∀ j, z j = testHom (HeckePoint.Hom.map g ≫ eqToHom hP) ≫ y j := by
  subst e
  obtain ⟨R, x, S, Q, β⟩ := P
  dsimp only at hP
  subst hP
  obtain ⟨y, S', Q', β', g, hg⟩ := exists_modification_over_valuationRing hH (V := V) β
  choose y' hy' using fun j => exists_point_over_valuationRing (V := V) (z j)
  have hj (j : n) : z j = testHom (fractionHom k V K) ≫ Function.extend l y y' j := by
    by_cases h : ∃ i, l i = j
    · obtain ⟨i, rfl⟩ := h
      have h₁ : testHom (𝟙 (CommAlgCat.of k K)) ≫ x i = x i := by simp [testHom]
      rw [hl.extend_apply]
      exact (hz i).trans (h₁.trans ((HeckePoint.Hom.points_eq g i).trans
        (congrArg (fun φ => testHom φ ≫ y i) hg)))
    · rw [Function.extend_apply' _ _ _ h, hy']
  have hy : (fun i => Function.extend l y y' (l i)) = y := funext (hl.extend_apply y y')
  generalize Function.extend l y y' = y'' at hj hy
  subst hy
  exact ⟨y'', S', Q', β', g, (Category.comp_id _).trans hg, fun j => (hj j).trans
    (congrArg (fun φ => testHom φ ≫ y'' j) ((Category.comp_id _).trans hg).symm)⟩

variable (V) in
include hH in
/-- **Chains by which one colour acts extend** from an algebraically closed field to a valuation
ring. -/
theorem exists_chain_over_valuationRing {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size}
    (h : IsStep l) (hl : Function.Injective l) (b : (curveFibre X (hopfGroup k H) ρ).obj)
    (e : b.1.algebra = CommAlgCat.of k K) :
    ∃ (a : (curveFibre X (hopfGroup k H) ρ).obj) (φ : a ⟶ b), ∀ z : a.1.algebra, ∃ v : V,
      (GlobalChain.Hom.map φ.1 ≫ eqToHom e).hom z = algebraMap V K v := by
  obtain ⟨y, S, Q, β, g, hg, hy⟩ := exists_extension V K hH e l hl
    (fun j => b.1.points (labelAt b j)) ((stepFunctor X H h).obj b) rfl fun i => by
      have h₁ : testHom (𝟙 b.1.algebra) ≫ b.1.points (labelAt b (l i)) =
        b.1.points (labelAt b (l i)) := by simp [testHom]
      exact h₁.symm
  obtain ⟨a, e', g', hg', ha⟩ := exists_hom_stepFunctor h y β
  have hc : HeckePoint.Hom.map g' ≫ eqToHom e'.symm ≫ HeckePoint.Hom.map g =
      HeckePoint.Hom.map g :=
    (congrArg (· ≫ _) hg').trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (eqToHom_trans e' e'.symm)).trans (Category.id_comp _)))
  obtain ⟨m, hm⟩ := exists_map_eq (heckeStack X (hopfGroup k H) ι) g' g _ hc
  have hm' : eqToHom e' ≫ HeckePoint.Hom.map m = HeckePoint.Hom.map g :=
    (congrArg₂ (· ≫ ·) hg'.symm hm).trans hc
  have ht (j : Fin ρ.tgt.size) : testHom (HeckePoint.Hom.map m) ≫ a.1.points (labelAt a j) =
      b.1.points (labelAt b j) :=
    (congrArg (testHom (HeckePoint.Hom.map m) ≫ ·) (ha j)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ y j)
        ((PuncturedDiscData.testHom_comp _ _).symm.trans
          (congrArg testHom (hm'.trans (Category.comp_id _).symm)))).trans (hy j).symm))
  let τ : (tupleFunctor X (hopfGroup k H) ρ).obj a ⟶ (tupleFunctor X (hopfGroup k H) ρ).obj b :=
    ⟨HeckePoint.Hom.map m, funext fun j => ht j.down⟩
  obtain ⟨φ, hφ⟩ := exists_map_stepFunctor h m τ rfl
  refine ⟨a, φ, fun z => ⟨(eqToHom e'.symm).hom z, ?_⟩⟩
  have h₁ : GlobalChain.Hom.map φ.1 = eqToHom e'.symm ≫ HeckePoint.Hom.map g :=
    (congrArg HeckePoint.Hom.map hφ).trans hm
  have h₂ : GlobalChain.Hom.map φ.1 ≫ eqToHom e = eqToHom e'.symm ≫ fractionHom k V K :=
    (congrArg (· ≫ eqToHom e) h₁).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hg))
  exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h₂) z

end SatakeTheory.CoarseFunctor

end
