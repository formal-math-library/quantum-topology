import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootedPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Slices
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.BaseChange
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.LocalFrames

/-!
# The level frames of the points of the gerbe

The sections of the bundle of a comatrix on the zeros of the coordinate are a vector bundle on the
gerbe of square roots of a line on the stack of bundles, and so is the root.  The level frames of
the bundles with generators of the roots form functors to sets on the gerbe.  They give bases of
these two vector bundles.

## Main definitions

* `SatakeTheory.MainEquivalence.levelFrames`: level frames with generators of the root.
* `SatakeTheory.MainEquivalence.zerosBundle`, `SatakeTheory.MainEquivalence.rootBundle`: the bundles.
* `SatakeTheory.MainEquivalence.reduceFrames`: the bases of the two bundles given by a level frame.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve finite_quotient_span_of_finite_aeval)
open HopfAlgebra (AffineTorsor)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation SatakeTheory.Transforms

/-- Generators of a vector bundle are a basis if there are as many as its rank. -/
theorem DerivedGeometry.ClassicalPrestack.BundlePoint.bijective_sum_smul {k : Type u} [CommRing k]
    {r : ℕ} (a : BundlePoint k r) {b : Fin r → a.module}
    (h : Submodule.span a.base (Set.range b) = ⊤) :
    Function.Bijective fun s : Fin r → a.base => ∑ i, s i • b i := by
  have := a.finite
  have := a.projective
  let F := Fintype.linearCombination a.base b
  have hF : Function.Surjective F :=
    LinearMap.range_eq_top.1 ((Fintype.range_linearCombination a.base b).trans h)
  refine ⟨Module.injective_of_surjective_of_rankAtStalk_eq F hF fun p => ?_, hF⟩
  have := p.nontrivial
  rw [a.rankAtStalk_eq, Module.rankAtStalk_eq_finrank_of_free]
  simp

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ}

/-- Restriction of sections from a closed subscheme to a smaller one. -/
def CoarseFunctor.EvalModule.factor {R A : Type u} [CommRing R] [Algebra k R] [CommRing A]
    [Algebra k A] (P : AffineTorsor k H (R ⊗[k] A)) (c : Fin n → Fin n → H) {I J : Ideal A}
    (h : I ≤ J) : EvalModule P c I →ₗ[R ⊗[k] A] EvalModule P c J :=
  Submodule.factor (Submodule.smul_mono_left (Ideal.map_mono h))

/-- The images of the sections span after a change of the parameters. -/
theorem CoarseFunctor.EvalModule.span_range_map {R R' A : Type u} [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] [CommRing A] [Algebra k A] {f : R →ₐ[k] R'}
    {P : AffineTorsor k H (R ⊗[k] A)} {P' : AffineTorsor k H (R' ⊗[k] A)}
    (g : AffineTorsor.Hom (Algebra.TensorProduct.map f (AlgHom.id k A)) P P')
    {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) (I : Ideal A) :
    Submodule.span R' (Set.range (map (c := c) (I := I) g)) = ⊤ := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq' f.comp_algebraMap.symm
  obtain ⟨e, he⟩ := exists_baseChangeEquiv (R := R) (R' := R') g hc I
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨w, rfl⟩ := e.surjective y
  induction w with
  | zero => rw [map_zero]; exact zero_mem _
  | add w w' h h' => rw [map_add]; exact add_mem (h trivial) (h' trivial)
  | tmul s x => rw [he]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- The values of the restrictions of sections of the chart. -/
theorem CoarseFunctor.EvalModule.factor_mk {R A : Type u} [CommRing R] [Algebra k R] [CommRing A]
    [Algebra k A] {P : AffineTorsor k H (R ⊗[k] A)} {c : Fin n → Fin n → H} {I J : Ideal A}
    (h : I ≤ J) (v : P.rows c) : factor P c h (mk P c I v) = mk P c J v :=
  rfl

/-- Restriction to a smaller subscheme commutes with maps of torsors. -/
theorem CoarseFunctor.EvalModule.factor_map {R R' A : Type u} [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] [CommRing A] [Algebra k A] {f : R →ₐ[k] R'}
    {P : AffineTorsor k H (R ⊗[k] A)} {P' : AffineTorsor k H (R' ⊗[k] A)}
    (g : AffineTorsor.Hom (Algebra.TensorProduct.map f (AlgHom.id k A)) P P')
    {c : Fin n → Fin n → H} {I J : Ideal A} (h : I ≤ J) (x : EvalModule P c I) :
    factor P' c h (map g x) = map g (factor P c h x) := by
  obtain ⟨v, rfl⟩ := mk_surjective _ _ _ x
  rfl

namespace MainEquivalence

/-- The values of a level frame on the zeros of the coordinate span. -/
theorem IsLevelFrame.span_range_factor {R : Type u} [CommRing R] [Algebra k R] {C : TwoChartCurve k}
    {ℓ N : ℕ} {T : TwoChartTorsor H C R} {c : Fin n → Fin n → H}
    {φ : Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ (N + 1)})} (hφ : IsLevelFrame T φ)
    (h : Ideal.span {C.t ^ (N + 1)} ≤ Ideal.span {C.t ^ 1}) :
    Submodule.span R (Set.range fun j => EvalModule.factor T.P₀ c h (φ j)) = ⊤ := by
  obtain ⟨b, hb⟩ := hφ
  let F : EvalModule T.P₀ c (Ideal.span {C.t ^ (N + 1)}) →ₗ[R]
      EvalModule T.P₀ c (Ideal.span {C.t ^ 1}) := (EvalModule.factor T.P₀ c h).restrictScalars R
  have hF : ⊤ ≤ (Submodule.span R (Set.range fun j => F (φ j))).comap F := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨⟨⟨i, hi⟩, j⟩, rfl⟩
    have h₁ : F (b (⟨i, hi⟩, j)) = ((1 : R) ⊗ₜ[k] C.t ^ i) • F (φ j) := by
      rw [hb]
      exact map_smul (EvalModule.factor T.P₀ c h) _ _
    rw [SetLike.mem_coe, Submodule.mem_comap, h₁]
    rcases i with - | i
    · rw [pow_zero, one_smul]
      exact Submodule.subset_span ⟨j, rfl⟩
    · obtain ⟨w, hw⟩ := EvalModule.mk_surjective _ _ _ (((1 : R) ⊗ₜ[k] C.t ^ i) • F (φ j))
      rw [pow_succ' ((1 : R) ⊗ₜ[k] C.t), mul_smul, ← hw, ← map_smul,
        EvalModule.mk_span_singleton_eq_zero.2 ⟨w, by rw [pow_one]⟩]
      exact zero_mem _
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨v, rfl⟩ := EvalModule.mk_surjective _ _ _ y
  rw [← EvalModule.factor_mk h]
  exact Submodule.mem_comap.1 (hF Submodule.mem_top)

/-- The zeros of a power of the coordinate are finite. -/
private theorem finite_quotient (C : TwoChartCurve k) (N : ℕ) :
    Module.Finite k (C.A₀ ⧸ Ideal.span {C.t ^ N}) :=
  finite_quotient_span_of_finite_aeval C.finite₀
    (pow_ne_zero N fun h => C.transcendental₀ (h ▸ isAlgebraic_zero))

variable [IsAlgClosed k] [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

variable (n) in
/-- The rank of the sections on the zeros of the coordinate. -/
abbrev levelRank : ℕ :=
  n * Module.finrank k (C.toTwoChartCurve.A₀ ⧸ Ideal.span {C.toTwoChartCurve.t})

/-- The sections on the zeros of a power of the coordinate. -/
abbrev levelSections (c : Fin n → Fin n → H)
    (b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (N : ℕ) : Type u :=
  EvalModule (restriction C b).family.P₀ c (Ideal.span {C.toTwoChartCurve.t ^ N})

variable {C} {c : Fin n → Fin n → H} {N : ℕ}

/-- The identity on the sections on the zeros of a power of the coordinate. -/
theorem map_restriction_id {b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (x : levelSections C c b N) :
    EvalModule.map ((restriction C b).hom (restriction C b) (𝟙 b)).hom₀ x = x := by
  obtain ⟨v, rfl⟩ := EvalModule.mk_surjective _ _ _ x
  exact congrArg (fun φ : TwoChartTorsor.Hom (𝟙 b : b ⟶ b).map.hom _ _ =>
    EvalModule.mk _ c _ (φ.hom₀.mapRows v)) (Restriction.hom_id _)

/-- Composites on the sections on the zeros of a power of the coordinate. -/
theorem map_restriction_comp {a b d : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (f : a ⟶ b) (g : b ⟶ d) (x : levelSections C c a N) :
    EvalModule.map ((restriction C a).hom (restriction C d) (f ≫ g)).hom₀ x =
      EvalModule.map ((restriction C b).hom (restriction C d) g).hom₀
        (EvalModule.map ((restriction C a).hom (restriction C b) f).hom₀ x) := by
  obtain ⟨v, rfl⟩ := EvalModule.mk_surjective _ _ _ x
  exact congrArg (fun φ : TwoChartTorsor.Hom (f ≫ g).map.hom _ _ =>
    EvalModule.mk _ c _ (φ.hom₀.mapRows v)) (Restriction.hom_comp _ _ _ f g)

/-- The maps of the sections are semilinear. -/
theorem map_restriction_smul {b d : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (g : b ⟶ d)
    (r : b.algebra) (x : levelSections C c b N) :
    EvalModule.map ((restriction C b).hom (restriction C d) g).hom₀ (r • x) =
      g.map.hom r • EvalModule.map ((restriction C b).hom (restriction C d) g).hom₀ x :=
  map_smulₛₗ _ r x

/-- The sections on the zeros of a power of the coordinate are a vector bundle. -/
theorem finite_projective_levelSections (hc : FDComod.IsComatrix (k := k) c) (N : ℕ)
    {b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} :
    Module.Finite b.algebra (levelSections C c b N) ∧
      Module.Projective b.algebra (levelSections C c b N) := by
  have := finite_quotient C.toTwoChartCurve N
  exact EvalModule.finite_projective _ hc _

variable (C) (hc : FDComod.IsComatrix (k := k) c)
  (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))

/-- A level frame of a bundle with a generator of a square root. -/
@[ext]
structure LevelFrame (c : Fin n → Fin n → H) (N : ℕ) (z : SquareRootPoint L) : Type u where
  /-- The frame. -/
  frame : Fin (levelRank n C) → levelSections C c z.point N
  /-- The generator. -/
  generator : z.root
  isLevelFrame : IsLevelFrame (restriction C z.point).family frame
  span_generator : Submodule.span ((bunStack X _).p.obj z.point) {generator} = ⊤

/-- The level frames of the bundles with generators of the square roots. -/
def levelFrames (N : ℕ) : (squareRootGerbe L).obj ⥤ Type u where
  obj (z : SquareRootPoint L) := LevelFrame C L c N z
  map {z w : SquareRootPoint L} (g : SquareRootPoint.Hom z w) := TypeCat.ofHom fun x =>
    ({ frame := fun j => EvalModule.map
        ((restriction C z.point).hom (restriction C w.point) g.point).hom₀ (x.frame j)
       generator := g.root x.generator
       isLevelFrame := x.isLevelFrame.map hc _
       span_generator := span_root_eq_top g x.span_generator } : LevelFrame C L c N w)
  map_id _ := congrArg TypeCat.ofHom (funext fun _ =>
    LevelFrame.ext (funext fun _ => map_restriction_id _) rfl)
  map_comp _ _ := congrArg TypeCat.ofHom (funext fun _ =>
    LevelFrame.ext (funext fun _ => map_restriction_comp _ _ _) rfl)

/-- The sections of the bundles on the zeros of the coordinate. -/
def zerosBundle : (squareRootGerbe L).toBasedCategory ⥤ᵇ
    (vectorBundles k (levelRank n C)).toBasedCategory where
  obj (z : SquareRootPoint L) :=
    ({ base := (bunStack X _).p.obj z.point
       module := ModuleCat.of z.point.algebra (levelSections C c z.point 1)
       finite := (finite_projective_levelSections hc 1).1
       projective := (finite_projective_levelSections hc 1).2
       rankAtStalk_eq := fun q => by
        have := finite_quotient C.toTwoChartCurve 1
        refine (EvalModule.rankAtStalk_eq (restriction C z.point).family.P₀ hc _ q).trans ?_
        rw [pow_one] } : BundlePoint k (levelRank n C))
  map {z w : SquareRootPoint L} (g : SquareRootPoint.Hom z w) :=
    ({ base := (bunStack X _).p.map g.point
       map := (EvalModule.map
        ((restriction C z.point).hom (restriction C w.point) g.point).hom₀).toAddMonoidHom
       map_smul := map_restriction_smul g.point
       span_range_map := EvalModule.span_range_map
        ((restriction C z.point).hom (restriction C w.point) g.point).hom₀ hc
          (Ideal.span {C.toTwoChartCurve.t ^ 1}) } : BundlePoint.Hom _ _)
  map_id _ := BundlePoint.Hom.ext rfl (AddMonoidHom.ext map_restriction_id)
  map_comp f g := BundlePoint.Hom.ext rfl (AddMonoidHom.ext (map_restriction_comp _ _))
  w := rfl

/-- The square roots. -/
def rootBundle : (squareRootGerbe L).toBasedCategory ⥤ᵇ (vectorBundles k 1).toBasedCategory where
  obj (z : SquareRootPoint L) :=
    ({ base := (bunStack X _).p.obj z.point
       module := z.root
       finite := inferInstance
       projective := inferInstance
       rankAtStalk_eq := fun q => (Module.rankAtStalk_eq q).trans
        (Module.Invertible.finrank_eq_one _ _) } : BundlePoint k 1)
  map {z w : SquareRootPoint L} (g : SquareRootPoint.Hom z w) :=
    ({ base := (bunStack X _).p.map g.point
       map := g.root
       map_smul := g.root_smul
       span_range_map := g.span_range_root } : BundlePoint.Hom _ _)
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- Level frames give bases of the two bundles: their values on the zeros of the coordinate, and the
generators. -/
def reduceFrames (N : ℕ) :
    levelFrames C hc L (N + 1) ⟶ framePairs (zerosBundle C hc L) (rootBundle L) where
  app (z : SquareRootPoint L) := TypeCat.ofHom fun (x : LevelFrame C L c (N + 1) z) =>
    (⟨fun j => EvalModule.factor _ c (Ideal.span_singleton_le_span_singleton.2
        (pow_dvd_pow _ (Nat.le_add_left 1 N))) (x.frame j),
        ((zerosBundle C hc L).obj z).bijective_sum_smul (x.isLevelFrame.span_range_factor _)⟩,
      ⟨fun _ => x.generator, ((rootBundle L).obj z).bijective_sum_smul
        ((congrArg _ (Set.range_const (ι := Fin 1))).trans x.span_generator)⟩)
  naturality {z w} (g : SquareRootPoint.Hom z w) := by
    refine congrArg TypeCat.ofHom (funext fun (x : LevelFrame C L c (N + 1) z) =>
      Prod.ext (Subtype.ext (funext fun j => ?_)) (Subtype.ext rfl))
    exact EvalModule.factor_map _ _ _

end MainEquivalence

end SatakeTheory

end
