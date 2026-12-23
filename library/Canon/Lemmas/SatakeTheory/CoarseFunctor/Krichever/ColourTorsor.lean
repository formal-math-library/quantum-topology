import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PolarCoordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PolarTorsor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PowerValues

/-!
# Local systems from colours with poles at a point

Let `C` be colours with poles at a point of a curve.  The objects without maps from two cofibres of
coefficients, one for the trivial bundle and one for a faithful bundle of determinant one, have a
local system on the curve over a ring that acts on them: maps from tensor powers of the colours to
such an object are given by their coefficients, and these are spanned by products of the
coefficients of the sections of the local system.

## Main definitions

* `SatakeTheory.CoarseFunctor.PolarColours.IsCofibre`: the cofibres of coefficients.

## Main results

* `SatakeTheory.CoarseFunctor.PolarColours.isChartAt_of_isCofibre`: charts from cofibres.
* `SatakeTheory.CoarseFunctor.PolarColours.exists_torsor`: the local system.
-/

noncomputable section

universe w v u

open AlgebraicGeometry CategoryTheory HopfAlgebra LaurentSeries Limits MonoidalCategory Opposite
open Pretriangulated RightComodule TensorProduct
open scoped IsMulCommutative

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

/-- A set of degrees with finite boundary is the set of degrees of a chart. -/
theorem exists_chartDegrees_eq {J : Set ℤ} {M : ℕ} (hJ : ∀ m, (M : ℤ) ≤ m → m ∈ J)
    (hJ' : ∀ m ∈ J, -(M : ℤ) ≤ m) (d : ℕ) :
    ∃ I : Finset (Fin d × Set.Ico (-M : ℤ) M), ∀ i, chartDegrees I i = J := by
  classical
  refine ⟨Finset.univ.filter fun p => (p.2 : ℤ) ∈ J, fun i => Set.ext fun m =>
    ⟨fun h => h.elim (hJ m) fun h => (Finset.mem_filter.1 h.2).2, fun h => ?_⟩⟩
  obtain hm | hm := le_or_gt (M : ℤ) m
  · exact .inl hm
  · exact .inr ⟨⟨hJ' m h, hm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩

/-- Operators on the sections act on a full subcategory. -/
theorem PolarFunctors.HasOperator.restrict {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D] {P : PolarFunctors k H D}
    {m : ℤ → ℤ → k} {e : ℕ} (h : P.HasOperator m e) (S : ObjectProperty D)
    (hS : ∀ V n N, S N → S ((P.obj V n).obj N)) : (P.restrict S hS).HasOperator m e := fun V n => by
  obtain ⟨s, hs⟩ := h V n
  refine ⟨⟨fun N => ObjectProperty.homMk (s.app N.obj), fun _ _ f =>
    ObjectProperty.hom_ext _ (s.naturality f.hom)⟩, fun i ξ =>
      NatTrans.ext (funext fun N => S.ι.map_injective ?_)⟩
  refine (NatTrans.congr_app (hs i ξ) N.obj).trans ?_
  rw [NatTrans.app_sum, NatTrans.app_sum, S.ι.map_sum]
  rfl

/-- The action of a ring that maps to the centre of a full subcategory on one of its objects. -/
def centreAction {D R : Type*} [Category* D] [Preadditive D] {S : ObjectProperty D} [CommRing R]
    (κ : R →+* CatCenter S.FullSubcategory) (N : S.FullSubcategory) : R →+* End N.obj where
  toFun r := ((κ r).app N).hom
  map_one' := by rw [map_one]; rfl
  map_mul' r s := by rw [map_mul]; rfl
  map_zero' := by rw [map_zero]; rfl
  map_add' r s := by rw [map_add]; rfl

namespace PolarColours

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {D : Type v} [Category.{w} D]
  [HasShift D ℤ] [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [MonoidalCategory D] [Linear k D] (C : PolarColours k H D) {d : ℕ}
  {V : FDComod.{u, u} k H} (b : Module.Basis (Fin d) k V)

/-- **The cofibre of the coefficients** of degrees from `-n` to `n - 1` that are not in `I`. -/
def IsCofibre {n : ℕ} (I : Finset (Fin d × Set.Ico (-n : ℤ) n)) (K : D) : Prop :=
  ∃ (p : C.obj V n ⟶ K) (δ : _), Triangle.mk (biproduct.desc fun i : {i // i ∉ I} =>
    C.coef V n i.1.2 (b.coord i.1.1)) p δ ∈ distTriang D

variable [BraidedCategory D] [MonoidalClosed D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [∀ M : D, (tensorRight M).CommShift ℤ] [∀ M : D, (tensorRight M).IsTriangulated]

variable {C b} in
/-- **Charts from cofibres of coefficients.** -/
theorem isChartAt_of_isCofibre (hb : C.HasSteps b) {n : ℕ}
    {I : Finset (Fin d × Set.Ico (-n : ℤ) n)} {K : D} (hK : C.IsCofibre b I K) {N : D}
    (hN : IsZero ((ihom K).obj N)) {m : ℕ} (hm : n ≤ m) :
    C.functors.IsChartAt b (chartDegrees I) m N := by
  have := isStableUnderShift_isZero_ihom K
  let S : ObjectProperty D := fun N => IsZero ((ihom K).obj N)
  obtain ⟨p, δ, hT⟩ := hK
  let e (i : {i // i ∉ I} ⊕ Empty) :
      {p : Fin d × ℤ // -n ≤ p.2 ∧ p.2 ∉ chartDegrees I p.1} :=
    i.elim (fun i => ⟨(i.1.1, i.1.2), i.1.2.2.1, fun h =>
      h.elim (not_le.2 i.1.2.2.2) fun h => i.2 h.2⟩) Empty.elim
  have he : Function.Bijective e := by
    refine ⟨?_, fun p => ?_⟩
    · rintro (i | i) (j | j) h
      · exact congrArg Sum.inl (Subtype.ext (Prod.ext (congrArg (fun p => p.1.1) h)
          (Subtype.ext (congrArg (fun p => p.1.2) h))))
      all_goals contradiction
    · exact ⟨.inl ⟨(p.1.1, ⟨p.1.2, p.2.1, not_le.1 fun h => p.2.2 (.inl h)⟩),
        fun h => p.2.2 (.inr ⟨_, h⟩)⟩, rfl⟩
  have h : HasCoordinates S (C.chartCoef b (chartDegrees I) n) := by
    refine HasCoordinates.of_bijective he ?_
    have h₀ : HasCoordinates S fun i : Empty => (i.elim : 𝟙_ D ⟶ C.obj V n) ≫ p :=
      hasCoordinates_of_isZero (fun _ h => h) _
    have := HasCoordinates.of_distinguished hT (hasCoordinates_biproduct (S := S)) h₀
    convert this using 2 with i
    obtain i | i := i
    · exact (biproduct.ι_desc (f := fun _ : {i // i ∉ I} => 𝟙_ D)
        (fun i => C.coef V n i.1.2 (b.coord i.1.1)) i).symm
    · exact i.elim
  refine isChartAt_functors (hasCoordinates_chartCoef hb (fun i m hm => ?_) h hm) hN
  exact hm.elim (fun h => by omega) fun h => h.1.1

section Torsor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))]
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
  {H : Type u} [CommRing H] [HopfAlgebra k H] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
  {D : Type v} [Category.{w} D]
  [HasShift D ℤ] [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [MonoidalCategory D] [Linear k D] [BraidedCategory D] [MonoidalClosed D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [∀ M : D, (tensorRight M).CommShift ℤ]
  [∀ M : D, (tensorRight M).IsTriangulated] (C : PolarColours k H D)

include hμ

/-- **The local system of the objects without maps from two cofibres of coefficients.** -/
theorem exists_torsor {M : ℕ} {I₁ : Finset (Fin 1 × Set.Ico (-M : ℤ) M)}
    (hgap : ∀ w : k⸨X⸩, ∃ f ∈ regularExpansions ht {ratPointImage x}ᶜ,
      ∀ m ∉ chartDegrees I₁ 0, f.coeff m = w.coeff m)
    (hdual : ∀ l : k⸨X⸩, (∀ m ∉ chartDegrees I₁ 0, l.coeff m = 0) →
      (∀ b ∈ regularExpansions ht {ratPointImage x}ᶜ,
        ∀ f ∈ regularExpansions ht {ratPointImage x}ᶜ,
          (l * (b * derivative k f)).coeff (-1) = 0) → l = 0)
    (hfun : ∀ f ∈ regularExpansions ht {ratPointImage x}ᶜ, ∃ e : ℕ,
      (∀ i < (-e : ℤ), f.coeff i = 0) ∧ C.HasOperator (fun i j => f.coeff (i - j)) e)
    (hfield : ∀ θ : k⸨X⸩, (∀ b ∈ regularExpansions ht {ratPointImage x}ᶜ,
      θ * derivative k b ∈ regularExpansions ht {ratPointImage x}ᶜ) → ∃ e : ℕ,
        (∀ i < (1 - e : ℤ), θ.coeff i = 0) ∧
          C.HasOperator (fun i j => j * θ.coeff (i - j + 1)) e)
    {d : ℕ} {V : FDComod.{u, u} k H} (b : Module.Basis (Fin d) k V)
    (hdet : (Matrix.of (FDComod.coeff V b)).det = 1)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin d × Fin d => FDComod.coeff V b p.1 p.2) = ⊤)
    (h1 : C.HasSteps (PolarFunctors.unitBasis k H)) (hb : C.HasSteps b) {K₁ K : D}
    (hK₁ : C.IsCofibre (PolarFunctors.unitBasis k H) I₁ K₁) {n : ℕ}
    {I : Finset (Fin d × Set.Ico (-n : ℤ) n)} (hK : C.IsCofibre b I K) (S : ObjectProperty D)
    (hS : ∀ N, S N ↔ IsZero ((ihom K₁).obj N) ∧ IsZero ((ihom K).obj N)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (f : R →ₐ[k] CatCenter S.FullSubcategory)
      (T : Subalgebra (functionsOver R (regularExpansions ht {ratPointImage x}ᶜ)) (R⸨X⸩ ⊗[k] H)),
      Function.Injective f ∧ IsTorsorOrder T ∧
      (∀ θ : k⸨X⸩, (∀ b ∈ regularExpansions ht {ratPointImage x}ᶜ,
        θ * derivative k b ∈ regularExpansions ht {ratPointImage x}ᶜ) → ∀ z ∈ T,
          ((seriesField (mapSeries (Algebra.ofId k R) θ)).restrictScalars k :
            R⸨X⸩ →ₗ[k] R⸨X⸩).rTensor H z ∈ T) ∧
      ∀ m ≥ n, ∀ (l : ℕ) (N : S.FullSubcategory),
        letI := Module.compHom (𝟙_ D ⟶ N.obj) (centreAction (f : R →+* CatCenter _) N)
        Function.Injective (C.powCoeffs b m l N.obj) ∧ (C.powCoeffs b m l N.obj).range =
          (tupleSpan (𝟙_ D ⟶ N.obj)
            fun _ : Fin l => sectionCoeffs (V.coeff b) T m).toAddSubgroup := by
  have hS' (V : FDComod.{u, u} k H) (n : ℕ) (N : D) (hN : S N) : S ((C.functors.obj V n).obj N) :=
    (hS _).2 ⟨isZero_ihom_ihom ((hS _).1 hN).1, isZero_ihom_ihom ((hS _).1 hN).2⟩
  let P := C.functors.restrict S hS'
  have hP₁ (m : ℕ) (hm : M ≤ m) (N : S.FullSubcategory) :
      P.IsChartAt (PolarFunctors.unitBasis k H) (fun _ => chartDegrees I₁ 0) m N := by
    have := isChartAt_of_isCofibre h1 hK₁ ((hS _).1 N.property).1 hm
    have h : chartDegrees I₁ = fun _ => chartDegrees I₁ 0 :=
      funext fun i => by rw [Subsingleton.elim i 0]
    rw [h] at this
    exact this.restrict hS'
  have hP (m : ℕ) (hm : n ≤ m) (N : S.FullSubcategory) : P.IsChartAt b (chartDegrees I) m N :=
    (isChartAt_of_isCofibre hb hK ((hS _).1 N.property).2 hm).restrict hS'
  have hI (i) (m : ℤ) (hm : (n : ℤ) ≤ m) : m ∈ chartDegrees I i := .inl hm
  obtain ⟨R, _, _, f, T, hf, hκ, hnat, -, hT, hθ⟩ := P.exists_torsor ht hμ (J := chartDegrees I₁ 0)
    (fun m hm => .inl hm) (fun m hm => hm.elim (fun h => by omega) fun h => h.1.1) hgap hdual hP₁
    (fun f hf => (hfun f hf).imp fun e h => ⟨h.1, h.2.functors.restrict S hS'⟩)
    (fun θ hθ => (hfield θ hθ).imp fun e h => ⟨h.1, h.2.functors.restrict S hS'⟩) b hdet hgen hI
    (fun i m hm => hm.elim (fun h => by omega) fun h => h.1.1) hP
  refine ⟨R, _, _, f, T, hf, hT, hθ, fun m hm l N => ?_⟩
  obtain ⟨e, he⟩ := C.exists_powerEquiv b m l hS' N
  have hr := PolarFunctors.range_valueCoeffs (f : R →+* CatCenter S.FullSubcategory)
    (S.ι ⋙ preadditiveCoyoneda.obj (op (𝟙_ D))) hI (fun _ : Fin l => hP m hm)
    (fun _ s p hs => hκ m hm s p hs) N
  simp only [hnat m hm] at hr
  have hi := PolarFunctors.injective_valueCoeffs (S.ι ⋙ preadditiveCoyoneda.obj (op (𝟙_ D))) hI
    (fun _ : Fin l => hP m hm) N
  refine ⟨fun g g' h => e.injective (hi ((he g).trans (h.trans (he g').symm))),
    Eq.trans (AddSubgroup.ext fun q => ⟨?_, ?_⟩) hr⟩
  · rintro ⟨g, rfl⟩
    exact ⟨e g, he g⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨g, rfl⟩ := e.surjective y
    exact ⟨g, (he g).symm⟩

end Torsor

end PolarColours

end SatakeTheory.CoarseFunctor

end
