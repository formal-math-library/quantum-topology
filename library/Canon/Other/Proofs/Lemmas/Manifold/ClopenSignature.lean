import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureReduction
import Canon.Other.Proofs.Lemmas.Manifold.Bordism.Signature
import Canon.Other.Proofs.Lemmas.Manifold.OpensOrientation
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ClopenPart
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The signature adds over clopen parts

If an oriented four-manifold, possibly with boundary, falls into two complementary open parts of
signatures `k` and `l`, it has signature `k + l`: fundamental cycles of the parts add up to one of
the whole, and relative cocycles of the whole are pairs of relative cocycles of the parts.

## Main results

* `Canon.HasSignature.add_of_isCompl`.
-/

noncomputable section

open Module Set TopologicalSpace
open scoped Manifold

namespace Canon

/-- The cochain `a` composed with a map. -/
def cochainPullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (j : C(X, Y)) (n : ℕ) :
    (SingularSimplex Y n → ℝ) →ₗ[ℝ] (SingularSimplex X n → ℝ) :=
  LinearMap.funLeft ℝ ℝ (j.comp : SingularSimplex X n → SingularSimplex Y n)

theorem cupEvaluation_pushChain {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (j : C(X, Y)) (c : singularChains X 4) (a b : SingularSimplex Y 2 → ℝ) :
    cupEvaluation (pushChain j 4 c) a b =
      cupEvaluation c (cochainPullback j 2 a) (cochainPullback j 2 b) :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (f := (evalChain (cupTwoTwo a b)).comp (pushChain j 4))
    (g := evalChain (cupTwoTwo (cochainPullback j 2 a) (cochainPullback j 2 b))) fun σ => by
      rw [AddMonoidHom.comp_apply, pushChain_toChain, evalChain_toChain, evalChain_toChain]
      rfl) c

/-- The inclusion of an open set, as a continuous map. -/
def opensMap {X : Type} [TopologicalSpace X] (U : Opens X) : C(U, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
  {o : ManifoldOrientation I W} {U V : Opens W}

/-- A small simplex positive in an open part is one in the whole. -/
theorem IsLocalOrientationSimplex.opens_val {x : U} {n : ℕ} {σ : SingularSimplex U n} {s : ℤ}
    (h : IsLocalOrientationSimplex (o.restrict U) x σ s) :
    IsLocalOrientationSimplex o x.1 ((opensMap U).comp σ) s := by
  obtain ⟨hE, v, hsub, ⟨t, ht, htx⟩, hσ, hs⟩ := h
  have : Nonempty U := ⟨x⟩
  have hchart : extChartAt I x x = extChartAt I x.1 x.1 := by
    simp [extChartAt, U.chartAt_eq]
  have htar : (extChartAt I x).target ⊆ (extChartAt I x.1).target := by
    intro y hy
    simp only [extChartAt, OpenPartialHomeomorph.extend_target, U.chartAt_eq] at hy ⊢
    exact ⟨OpenPartialHomeomorph.subtypeRestr_target_subset _ ⟨x⟩ hy.1, hy.2⟩
  have hsymm : ∀ y ∈ (extChartAt I x).target,
      (extChartAt I x.1).symm y = ((extChartAt I x).symm y : W) := fun y hy ↦ by
    simp only [extChartAt, OpenPartialHomeomorph.extend_target, U.chartAt_eq] at hy
    simp only [extChartAt_coe_symm, U.chartAt_eq, Function.comp_apply]
    exact OpenPartialHomeomorph.subtypeRestr_symm_eqOn _ ⟨x⟩ hy.1
  refine ⟨hE, v, hsub.trans htar, ⟨t, ht, htx.trans hchart⟩, fun t ↦ ?_, ?_⟩
  · rw [ContinuousMap.comp_apply, hσ t, hsymm]
    · rfl
    exact hsub (mem_convexHull_of_exists_fintype (fun k ↦ (t : Fin (n + 1) → ℝ) k) v
      t.2.1 (stdSimplex.sum_eq_one t) (fun k ↦ mem_range_self k) rfl)
  · rwa [← o.orient_restrict U x]

/-- A fundamental cycle of an open part is one of the whole at the points of the part. -/
theorem IsFundamentalCycle.exists_localSimplex_opens {n : ℕ} {c : singularChains U n}
    (hc : IsFundamentalCycle (o.restrict U) c) {x : U} (hx : I.IsInteriorPoint x.1) :
    ∃ (σ : SingularSimplex W n) (s : ℤ) (b : singularChains W (n + 1)),
      IsLocalOrientationSimplex o x.1 σ s ∧
        pushChain (opensMap U) n c - s • σ.toChain - singularBoundary W n b ∈
          chainsWithin {x.1}ᶜ n := by
  obtain ⟨σ, s, b, hσ, hb⟩ := hc.2 x (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 hx)
  refine ⟨_, s, pushChain (opensMap U) (n + 1) b, hσ.opens_val, ?_⟩
  rw [← pushChain_toChain, ← map_zsmul, ← pushChain_singularBoundary, ← map_sub, ← map_sub]
  exact pushChain_mem_chainsWithin _ (A := {x}ᶜ) (B := {x.1}ᶜ)
    (fun y hy e ↦ hy (Subtype.ext e)) hb

theorem pushChain_boundary_mem_opens {c : singularChains U 4}
    (hc : IsFundamentalCycle (o.restrict U) c) :
    singularBoundary W 3 (pushChain (opensMap U) 4 c) ∈
      chainsWithin (I.boundary W) 3 := by
  rw [← pushChain_singularBoundary]
  exact pushChain_mem_chainsWithin _
    (fun y hy ↦ by
      show I.IsBoundaryPoint (y : W)
      rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
        ← ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val]
      exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint y).1 hy) hc.1

/-- Fundamental cycles of complementary open parts add up to one of the whole. -/
theorem IsFundamentalCycle.add_of_isCompl (hUV : IsCompl (U : Set W) V)
    {c : singularChains U 4} {d : singularChains V 4}
    (hc : IsFundamentalCycle (o.restrict U) c) (hd : IsFundamentalCycle (o.restrict V) d) :
    IsFundamentalCycle o (pushChain (opensMap U) 4 c +
      pushChain (opensMap V) 4 d) := by
  constructor
  · show singularBoundary W 3 (pushChain (opensMap U) 4 c + pushChain (opensMap V) 4 d) ∈
      chainsWithin (I.boundary W) 3
    rw [map_add]
    exact add_mem (pushChain_boundary_mem_opens hc) (pushChain_boundary_mem_opens hd)
  · intro x hx
    rcases hUV.codisjoint.eq_top.ge (mem_univ x) with h | h
    · obtain ⟨σ, s, b, hσ, hb⟩ := hc.exists_localSimplex_opens (x := ⟨x, h⟩) hx
      refine ⟨σ, s, b, hσ, ?_⟩
      rw [add_sub_right_comm, add_sub_right_comm]
      exact add_mem hb (pushChain_mem (opensMap V) (B := {x}ᶜ)
        (fun y e ↦ disjoint_left.1 hUV.disjoint h ((show y.1 = x from e) ▸ y.2)) d)
    · obtain ⟨σ, s, b, hσ, hb⟩ := hd.exists_localSimplex_opens (x := ⟨x, h⟩) hx
      refine ⟨σ, s, b, hσ, ?_⟩
      rw [add_comm (pushChain _ 4 c), add_sub_right_comm, add_sub_right_comm]
      exact add_mem hb (pushChain_mem (opensMap U) (B := {x}ᶜ)
        (fun y e ↦ disjoint_left.1 hUV.disjoint ((show y.1 = x from e) ▸ y.2) h) c)

omit [FiniteDimensional ℝ E] [IsManifold I 1 W] in
/-- A relative cocycle restricts to one of an open part. -/
theorem cochainPullback_mem (U : Opens W) {a : SingularSimplex W 2 → ℝ}
    (ha : a ∈ relativeTwoCocycles (I.boundary W)) :
    cochainPullback (opensMap U) 2 a ∈ relativeTwoCocycles (I.boundary U) := by
  refine ⟨fun τ ↦ ha.1 ((opensMap U).comp τ), fun σ hσ ↦ ha.2 _ ?_⟩
  rintro _ ⟨t, rfl⟩
  show I.IsBoundaryPoint (σ t : W)
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    ← ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val]
  exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 (hσ ⟨t, rfl⟩)

/-- Restriction of relative cocycles to an open part. -/
def cocycleRestriction (U : Opens W) :
    relativeTwoCocycles (I.boundary W) →ₗ[ℝ] relativeTwoCocycles (I.boundary U) :=
  ((cochainPullback (opensMap U) 2).comp
    (relativeTwoCocycles (I.boundary W)).subtype).codRestrict _ fun a ↦ cochainPullback_mem U a.2

open scoped Classical in
/-- A cochain of an open part, continued by zero. -/
def cochainExtension (U : Opens W) :
    (SingularSimplex U 2 → ℝ) →ₗ[ℝ] (SingularSimplex W 2 → ℝ) where
  toFun a σ := if h : range σ ⊆ U then a ⟨codRestrict σ U fun t ↦ h ⟨t, rfl⟩,
    σ.continuous.codRestrict _⟩ else 0
  map_add' a b := funext fun σ ↦ by by_cases h : range σ ⊆ U <;> simp [h]
  map_smul' r a := funext fun σ ↦ by by_cases h : range σ ⊆ U <;> simp [h]

theorem cochainExtension_comp (a : SingularSimplex U 2 → ℝ) (σ : SingularSimplex U 2) :
    cochainExtension U a ((opensMap U).comp σ) = a σ := by
  have h : range ((opensMap U).comp σ) ⊆ U := by
    rintro _ ⟨t, rfl⟩
    exact (σ t).2
  classical
  show (if h : range ((opensMap U).comp σ) ⊆ U then _ else 0) = _
  rw [dif_pos h]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I 1 W] in
theorem cochainExtension_mem (hU : IsClosed (U : Set W)) {a : SingularSimplex U 2 → ℝ}
    (ha : a ∈ relativeTwoCocycles (I.boundary U)) :
    cochainExtension U a ∈ relativeTwoCocycles (I.boundary W) := by
  classical
  refine ⟨fun τ ↦ ?_, fun σ hσ ↦ ?_⟩
  · rcases range_subset_or_of_isClopen ⟨hU, U.isOpen⟩ τ with h | h
    · let τ' : SingularSimplex U 3 :=
        ⟨codRestrict τ U fun t ↦ h ⟨t, rfl⟩, τ.continuous.codRestrict _⟩
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (ha.1 τ')
      rw [show τ.face i = (opensMap U).comp (τ'.face i) from rfl,
        cochainExtension_comp]
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      show _ * (if h : range (τ.face i) ⊆ U then _ else 0) = 0
      rw [dif_neg, mul_zero]
      intro h'
      obtain ⟨y, hy⟩ := range_nonempty (τ.face i)
      exact h (range_comp_subset_range _ τ hy) (h' hy)
  · show (if h : range σ ⊆ U then _ else 0) = 0
    split_ifs with h
    · refine ha.2 _ ?_
      rintro _ ⟨t, rfl⟩
      show I.IsBoundaryPoint _
      rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
        ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val]
      exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 (hσ ⟨t, rfl⟩)
    · rfl

/-- Relative cocycles of a closed open part, continued by zero. -/
def cocycleExtension (hU : IsClosed (U : Set W)) :
    relativeTwoCocycles (I.boundary U) →ₗ[ℝ] relativeTwoCocycles (I.boundary W) :=
  ((cochainExtension U).comp (relativeTwoCocycles (I.boundary U)).subtype).codRestrict _
    fun a ↦ cochainExtension_mem hU a.2

omit [FiniteDimensional ℝ E] [IsManifold I 1 W] in
theorem cocycleRestriction_extension (hU : IsClosed (U : Set W))
    (a : relativeTwoCocycles (I.boundary U)) :
    cocycleRestriction U (cocycleExtension hU a) = a :=
  Subtype.ext (funext fun σ ↦ cochainExtension_comp a.1 σ)

omit [FiniteDimensional ℝ E] [IsManifold I 1 W] in
theorem cocycleRestriction_extension_of_disjoint (hU : IsClosed (U : Set W))
    (hUV : Disjoint (U : Set W) V) (a : relativeTwoCocycles (I.boundary U)) :
    cocycleRestriction V (cocycleExtension hU a) = 0 :=
  Subtype.ext (funext fun σ ↦ dif_neg fun h ↦ by
    obtain ⟨t⟩ : Nonempty (stdSimplex ℝ (Fin 3)) := ⟨stdSimplex.vertex 0⟩
    exact disjoint_left.1 hUV (h ⟨t, rfl⟩) (σ t).2)

/-- The signature adds over two complementary open parts. -/
theorem HasSignature.add_of_isCompl (hUV : IsCompl (U : Set W) V) {k l : ℤ}
    (hU : HasSignature (o.restrict U) k) (hV : HasSignature (o.restrict V) l) :
    HasSignature o (k + l) := by
  have hUc : IsClosed (U : Set W) := by
    rw [← isOpen_compl_iff, hUV.compl_eq]
    exact V.isOpen
  have hVc : IsClosed (V : Set W) := by
    rw [← isOpen_compl_iff, hUV.symm.compl_eq]
    exact U.isOpen
  obtain ⟨c, hc, P, hPf, hP, rfl⟩ := hU
  obtain ⟨d, hd, Q, hQf, hQ, rfl⟩ := hV
  have hPQ : Module.Finite ℝ (P × Q) := @Module.Finite.prod ℝ P Q _ _ _ _ _ hPf hQf
  set e := pushChain (opensMap U) 4 c +
    pushChain (opensMap V) 4 d
  have hB : ∀ a b, relativeCupForm (I.boundary W) e a b =
      relativeCupForm (I.boundary U) c (cocycleRestriction U a) (cocycleRestriction U b) +
        relativeCupForm (I.boundary V) d (cocycleRestriction V a) (cocycleRestriction V b) :=
    fun a b ↦ by
      show cupEvaluation e a.1 b.1 = _
      rw [cupEvaluation_add, cupEvaluation_pushChain, cupEvaluation_pushChain]
      rfl
  let f : P × Q →ₗ[ℝ] relativeTwoCocycles (I.boundary W) :=
    ((cocycleExtension hUc).comp P.subtype).coprod ((cocycleExtension hVc).comp Q.subtype)
  have hfU : ∀ x : P × Q, cocycleRestriction U (f x) = x.1.1 := fun x ↦ by
    simp only [f, LinearMap.coprod_apply, LinearMap.comp_apply, map_add,
      cocycleRestriction_extension,
      cocycleRestriction_extension_of_disjoint hVc hUV.disjoint.symm, add_zero]
    rfl
  have hfV : ∀ x : P × Q, cocycleRestriction V (f x) = x.2.1 := fun x ↦ by
    simp only [f, LinearMap.coprod_apply, LinearMap.comp_apply, map_add,
      cocycleRestriction_extension,
      cocycleRestriction_extension_of_disjoint hUc hUV.disjoint, zero_add]
    rfl
  refine ⟨e, hc.add_of_isCompl hUV hd, LinearMap.range f, Module.Finite.range f, fun a ↦ ?_, ?_⟩
  · obtain ⟨v, hv, hvr⟩ := hP (cocycleRestriction U a)
    obtain ⟨w, hw, hwr⟩ := hQ (cocycleRestriction V a)
    refine ⟨f (⟨v, hv⟩, ⟨w, hw⟩), LinearMap.mem_range_self _ _, fun b ↦ ⟨?_, ?_⟩⟩
    · rw [hB, map_sub (cocycleRestriction U), map_sub (cocycleRestriction V), hfU, hfV,
        (hvr _).1, (hwr _).1, add_zero]
    · rw [hB, map_sub (cocycleRestriction U), map_sub (cocycleRestriction V), hfU, hfV,
        (hvr _).2, (hwr _).2, add_zero]
  · have hcomp : ((LinearMap.BilinMap.toQuadraticMap (relativeCupForm (I.boundary W) e)).restrict
          (LinearMap.range f)).comp f.rangeRestrict =
        ((LinearMap.BilinMap.toQuadraticMap (relativeCupForm (I.boundary U) c)).restrict P).prod
          ((LinearMap.BilinMap.toQuadraticMap (relativeCupForm (I.boundary V) d)).restrict Q) :=
      QuadraticMap.ext fun x ↦ by
        rw [QuadraticMap.comp_apply, QuadraticMap.prod_apply]
        show relativeCupForm (I.boundary W) e (f x) (f x) = _
        rw [hB, hfU, hfV]
        rfl
    have : Module.Finite ℝ (LinearMap.range f) := Module.Finite.range f
    have hpos := @QuadraticForm.sigPos_comp_of_surjective (P × Q) (LinearMap.range f) _ _ hPQ
      _ _ this ((LinearMap.BilinMap.toQuadraticMap (relativeCupForm (I.boundary W) e)).restrict
        (LinearMap.range f)) f.rangeRestrict f.surjective_rangeRestrict
    have hneg := @QuadraticForm.sigNeg_comp_of_surjective (P × Q) (LinearMap.range f) _ _ hPQ
      _ _ this ((LinearMap.BilinMap.toQuadraticMap (relativeCupForm (I.boundary W) e)).restrict
        (LinearMap.range f)) f.rangeRestrict f.surjective_rangeRestrict
    rw [hcomp] at hpos hneg
    obtain ⟨hp, hn⟩ := @QuadraticForm.sigPos_prod_and_sigNeg_prod P Q _ _ hPf _ _ hQf
      ((LinearMap.BilinMap.toQuadraticMap (relativeCupForm (I.boundary U) c)).restrict P)
      ((LinearMap.BilinMap.toQuadraticMap (relativeCupForm (I.boundary V) d)).restrict Q)
    simp only [formSignature, ← hpos, ← hneg, hp, hn]
    push_cast
    ring

end Canon

end
