import Canon.Lemmas.LanglandsTheory.DetRatio.LineValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.EulerTrace
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.BoxRows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.InfinitesimalDet
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.Shift

/-!
# The weight of the determinant line

An infinitesimal automorphism `x` of a torsor over the ground field acts on the determinant line by
the trace on `H⁰` of the adjoint bundle minus the trace on `H¹`.

* `SatakeTheory.CoarseFunctor.Bundles.map_eq_smul_of_isShift`: maps of bundles that differ by
  `1 + ε x` differ on the determinant line by `1 + ε (tr H⁰ - tr H¹)`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.DetCohomology BeilinsonDrinfeldGrassmannian
open ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra LanglandsStatement LanglandsSpectral
  LanglandsTheory
open ClassicalLanglands.Picard (TwoChartCover)
open _root_.DetCohomology (Res Approx Square transition)
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.CoarseFunctor.Bundles

/-- The inverse of a semilinear isomorphism over an isomorphism of rings is a change of base. -/
theorem isBaseChangeMap_symm {R S M N : Type u} [CommRing R] [CommRing S] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module S N] {θ : R →+* S} (hθ : Function.Bijective θ)
    (e : N ≃+ M) (he : ∀ (r : R) y, e (θ r • y) = r • e y) :
    θ.IsBaseChangeMap e.symm.toAddMonoidHom where
  map_smul r x := e.injective <| (e.apply_symm_apply _).trans <| by
    rw [he]
    exact congrArg _ (e.apply_symm_apply x).symm
  existsUnique P _ _ v hv := by
    refine ⟨{ v.comp e.toAddMonoidHom with map_smul' := fun s y ↦ ?_ }, fun x ↦
      congrArg v (e.apply_symm_apply x), fun w hw ↦ LinearMap.ext fun y ↦ ?_⟩
    · obtain ⟨r, rfl⟩ := hθ.2 s
      exact (congrArg v (he r y)).trans (hv r _)
    · exact (congrArg w (e.symm_apply_apply y)).symm.trans (hw (e y))

/-- A semilinear map from an invertible module to a ring isomorphic to the base is injective if its
image generates. -/
theorem injective_of_span_eq_top {R S M : Type u} [CommRing R] [CommRing S] [AddCommGroup M]
    [Module R M] [Module.Invertible R M] {θ : R →+* S} (hθ : Function.Bijective θ) (f : M →+ S)
    (hf : ∀ r x, f (r • x) = θ r * f x) (h : Ideal.span (Set.range f) = ⊤) :
    Function.Injective f := by
  let ρ := RingEquiv.ofBijective θ hθ
  let g : M →ₗ[R] R :=
    { toFun y := ρ.symm (f y)
      map_add' x y := by simp
      map_smul' t y := by
        rw [hf, map_mul]
        exact congrArg (· * _) (ρ.symm_apply_apply t) }
  have hg : Function.Surjective g := by
    have key : ∀ s ∈ Ideal.span (Set.range f), ρ.symm s ∈ LinearMap.range g := by
      intro s hs
      induction hs using Submodule.span_induction with
      | mem s hs =>
        obtain ⟨x, rfl⟩ := hs
        exact ⟨x, rfl⟩
      | zero => simp
      | add s t _ _ hs ht => simpa using add_mem hs ht
      | smul t s _ hs => simpa using Submodule.smul_mem _ (ρ.symm t) hs
    intro t
    simpa using key (ρ t) (h ▸ trivial)
  exact fun x y hxy ↦ (Module.Invertible.bijective_of_surjective hg).1 (congrArg ρ.symm hxy)

/-- The values at a resolution of generators of a determinant line generate. -/
theorem span_range_detLineEquiv {R M₀ M₁ M : Type u} [CommRing R] [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁] {d : M₀ →ₗ[R] M₁} (r : Res d) [AddCommGroup M]
    (f : M →+ _root_.DetCohomology.detLine d) (h : Submodule.span R (Set.range f) = ⊤) :
    Ideal.span (Set.range ((_root_.DetCohomology.detLineEquiv r).toAddMonoidHom.comp f)) = ⊤ := by
  have h := congrArg (Submodule.map (_root_.DetCohomology.detLineEquiv r).toLinearMap) h
  rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range, ← Set.range_comp] at h
  exact h

/-- Constants act on rows through the parameters. -/
theorem algebraMap_tmul_smul {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ}
    {c : Fin n → Fin n → H} {R B : Type u} [CommRing R] [Algebra k R] [CommRing B] [Algebra k B]
    (P : AffineTorsor k H (R ⊗[k] B)) (t : k) (v : P.rows c) :
    (algebraMap k R t ⊗ₜ[k] (1 : B)) • v = t • v :=
  algebraMap_smul (R ⊗[k] B) t v

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {n : ℕ}
  (e : Module.Basis (Fin n) k (adjointComodule k H))
  {a b : BunPoint X (hopfGroup k H)} (A : Presentation.Restriction C a)
  (B : Presentation.Restriction C b)

/-- The first chart of a cover as an affine open. -/
abbrev open₀ (C : TwoChartCover X.hom) : X.left.affineOpens := ⟨C.U₀, C.isAffineOpen₀⟩

/-- The second chart of a cover as an affine open. -/
abbrev open₁ (C : TwoChartCover X.hom) : X.left.affineOpens := ⟨C.U₁, C.isAffineOpen₁⟩

/-- The sections on the two boxes as pairs of rows. -/
def pairRows : Γ(pointBundle a, box X.hom (testScheme a.algebra) C.U₀ ⊤) ×
      Γ(pointBundle a, box X.hom (testScheme a.algebra) C.U₁ ⊤) ≃+
    A.family.P₀.rows (adjointCoeff e) × A.family.P₁.rows (adjointCoeff e) :=
  (AddEquiv.ofBijective _ (bijective_rows₀ e A)).prodCongr
    (AddEquiv.ofBijective _ (bijective_rows₁ e A))

/-- The sections on the box of the overlap as rows, up to sign. -/
def overlapRows : Γ(pointBundle a, box X.hom (testScheme a.algebra) (C.U₀ ⊓ C.U₁) ⊤) ≃+
    A.family.P.rows (adjointCoeff e) :=
  (AddEquiv.ofBijective _ (bijective_rows e A)).trans (AddEquiv.neg _)

/-- The differentials correspond. -/
theorem overlapRows_pairDiff (s : Γ(pointBundle a, box X.hom (testScheme a.algebra) C.U₀ ⊤) ×
      Γ(pointBundle a, box X.hom (testScheme a.algebra) C.U₁ ⊤)) :
    overlapRows e A (pairDiff (pointBundle a) ⊤ C.U₀ C.U₁ s) =
      A.family.cech (adjointCoeff e) 0 (pairRows e A s) := by
  have h : rows e A (pairDiff (pointBundle a) ⊤ C.U₀ C.U₁ s) =
      A.family.ι₁.mapRows (rows₁ e A s.2) - A.family.ι₀.mapRows (rows₀ e A s.1) := by
    rw [← rows_resBox₀, ← rows_resBox₁, ← map_sub]
    rfl
  refine (congrArg (-·) h).trans ((neg_sub _ _).trans ?_)
  simp only [TwoChartTorsor.cech, LinearMap.coe_mk, AddHom.coe_mk, zpow_zero, Units.val_one,
    one_smul]
  rfl

/-- The ground field in the functions on the spectrum of an algebra. -/
abbrev groundHom (R : CommAlgCat.{u} k) : k →+* Γ((testScheme R).left, ⊤) :=
  (openParam R (wholeOpen R)).comp (algebraMap k R)

/-- Scaling of pairs of rows. -/
theorem pairRows_smul (t : k) (s : Γ(pointBundle a, box X.hom (testScheme a.algebra) C.U₀ ⊤) ×
      Γ(pointBundle a, box X.hom (testScheme a.algebra) C.U₁ ⊤)) :
    pairRows e A (groundHom a.algebra t • s) = t • pairRows e A s :=
  Prod.ext ((rows₀_smul e A _ s.1).trans (algebraMap_tmul_smul A.family.P₀ t _))
    ((rows₁_smul e A _ s.2).trans (algebraMap_tmul_smul A.family.P₁ t _))

/-- Scaling of rows over the overlap. -/
theorem overlapRows_smul (t : k)
    (s : Γ(pointBundle a, box X.hom (testScheme a.algebra) (C.U₀ ⊓ C.U₁) ⊤)) :
    overlapRows e A (groundHom a.algebra t • s) = t • overlapRows e A s :=
  (congrArg (-·) ((rows_smul e A _ s).trans (algebraMap_tmul_smul A.family.P t _))).trans
    (smul_neg t _).symm

/-- Pairs of rows over the ground field as sections are a change of base. -/
theorem isBaseChangeMap_pairRows_symm (ha : Function.Bijective (groundHom a.algebra)) :
    (groundHom a.algebra).IsBaseChangeMap (pairRows e A).symm.toAddMonoidHom :=
  isBaseChangeMap_symm ha (pairRows e A) (pairRows_smul e A)

/-- Rows over the ground field as sections over the overlap are a change of base. -/
theorem isBaseChangeMap_overlapRows_symm (ha : Function.Bijective (groundHom a.algebra)) :
    (groundHom a.algebra).IsBaseChangeMap (overlapRows e A).symm.toAddMonoidHom :=
  isBaseChangeMap_symm ha (overlapRows e A) (overlapRows_smul e A)

/-- The map of pairs of sections along a map of points. -/
abbrev pairMap (φ : a ⟶ b) : Γ(pointBundle a, box X.hom (testScheme a.algebra) C.U₀ ⊤) ×
      Γ(pointBundle a, box X.hom (testScheme a.algebra) C.U₁ ⊤) →+
    Γ(pointBundle b, box X.hom (testScheme b.algebra) C.U₀ ⊤) ×
      Γ(pointBundle b, box X.hom (testScheme b.algebra) C.U₁ ⊤) :=
  (boxMap φ C.U₀).prodMap (boxMap φ C.U₁)

/-- The rows of pulled back pairs. -/
theorem pairRows_pairMap (φ : a ⟶ b)
    (s : Γ(pointBundle a, box X.hom (testScheme a.algebra) C.U₀ ⊤) ×
      Γ(pointBundle a, box X.hom (testScheme a.algebra) C.U₁ ⊤)) :
    pairRows e B (pairMap φ s) = (A.hom B φ).mapPair (pairRows e A s) :=
  Prod.ext (rows₀_boxMap e A B φ s.1) (rows₁_boxMap e A B φ s.2)

/-- The rows of pulled back sections over the overlap. -/
theorem overlapRows_boxMap (φ : a ⟶ b)
    (s : Γ(pointBundle a, box X.hom (testScheme a.algebra) (C.U₀ ⊓ C.U₁) ⊤)) :
    overlapRows e B (boxMap φ (C.U₀ ⊓ C.U₁) s) =
      (A.hom B φ).homOverlap.mapRows (overlapRows e A s) :=
  (congrArg (-·) (rows_boxMap e A B φ s)).trans (map_neg _ _).symm

/-- The functions on the spectrum along a map of points. -/
abbrev pointRingHom (φ : a ⟶ b) :
    Γ((testScheme a.algebra).left, ⊤) →+* Γ((testScheme b.algebra).left, ⊤) :=
  ((testHom φ.map).left.appLE ⊤ ⊤ le_top).hom

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- **Sections on boxes change base along maps of points.** -/
theorem isBaseChangeMap_boxMap (φ : a ⟶ b) (U : X.left.affineOpens) :
    (pointRingHom φ).IsBaseChangeMap (boxMap φ U.1) := by
  refine CommRingCat.isBaseChangeMap_comp_of_isPushout
    (isPushout_box (testHom φ.map) U.2 (wholeOpen a.algebra).2 (wholeOpen b.algebra).2
      le_top).flip ?_
  have hh := isBaseChangeMap_comparisonHom φ.torsor (adjointComodule k H)
    (boxOpen U (wholeOpen a.algebra)).2 (boxOpen U (wholeOpen b.algebra)).2
    (box_le_preimage_whisker (testHom φ.map) U.1 le_top)
  have h : (X ◁ testHom φ.map).left.appLE (box X.hom (testScheme a.algebra) U.1 ⊤)
        (box X.hom (testScheme b.algebra) U.1 ⊤)
        (box_le_preimage_whisker (testHom φ.map) U.1 le_top) =
      (totalMap X.hom (testHom φ.map)).appLE (box X.hom (testScheme a.algebra) U.1 ⊤)
        (box X.hom (testScheme b.algebra) U.1 ⊤)
        (box_le_preimage_totalMap (testHom φ.map) U.1 le_top) := by
    simp only [Bun.whiskerLeft_left_eq_totalMap]
  rw [h] at hh
  exact hh

include e A B in
/-- The differentials commute with the maps of points. -/
theorem pairDiff_pairMap (φ : a ⟶ b)
    (s : Γ(pointBundle a, box X.hom (testScheme a.algebra) C.U₀ ⊤) ×
      Γ(pointBundle a, box X.hom (testScheme a.algebra) C.U₁ ⊤)) :
    pairDiff (pointBundle b) ⊤ C.U₀ C.U₁ (pairMap φ s) =
      boxMap φ (C.U₀ ⊓ C.U₁) (pairDiff (pointBundle a) ⊤ C.U₀ C.U₁ s) := by
  exact (overlapRows e B).injective ((overlapRows_pairDiff e B _).trans
    ((congrArg (B.family.cech (adjointCoeff e) 0) (pairRows_pairMap e A B φ s)).trans
      (((A.hom B φ).cech_mapPair _).trans ((congrArg (A.hom B φ).homOverlap.mapRows
        (overlapRows_pairDiff e A s)).symm.trans (overlapRows_boxMap e A B φ _).symm))))

/-- Scaling of pairs of sections by the parameters. -/
theorem pairRows_openParam_smul (r : b.algebra)
    (s : Γ(pointBundle b, box X.hom (testScheme b.algebra) C.U₀ ⊤) ×
      Γ(pointBundle b, box X.hom (testScheme b.algebra) C.U₁ ⊤)) :
    pairRows e B (openParam b.algebra (wholeOpen b.algebra) r • s) =
      B.family.baseSMul (adjointCoeff e) r (pairRows e B s) :=
  Prod.ext (rows₀_smul e B r s.1) (rows₁_smul e B r s.2)

/-- Scaling of sections over the overlap by the parameters. -/
theorem overlapRows_openParam_smul (r : b.algebra)
    (s : Γ(pointBundle b, box X.hom (testScheme b.algebra) (C.U₀ ⊓ C.U₁) ⊤)) :
    overlapRows e B (openParam b.algebra (wholeOpen b.algebra) r • s) =
      (r ⊗ₜ[k] (1 : C.toTwoChartCurve.A)) • overlapRows e B s :=
  (congrArg (-·) (rows_smul e B r s)).trans (smul_neg _ _).symm

omit [IsAlgClosed k] in
/-- The functions on the spectrum of an algebra. -/
theorem bijective_openParam (R : CommAlgCat.{u} k) :
    Function.Bijective (openParam R (wholeOpen R)) := by
  have h : openParam R (wholeOpen R) = (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom := by
    refine RingHom.ext fun r ↦ ?_
    exact ConcreteCategory.congr_hom ((testScheme R).left.presheaf.map_id (op ⊤))
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)
  rw [h]
  exact ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The values at a resolution are semilinear. -/
theorem eval_smul_apply {L : StackLine (bunStack X (hopfGroup k H))} {U₀ U₁ : X.left.affineOpens}
    (D : DetEval L U₀ U₁) (a : BunPoint X (hopfGroup k H))
    (r : _root_.DetCohomology.Res (pairDiff (pointBundle a) (wholeOpen a.algebra).1 U₀.1 U₁.1))
    (t : a.algebra) (y : L.module a) : (D.eval a (wholeOpen a.algebra) (t • y)).1 r =
      openParam a.algebra (wholeOpen a.algebra) t * (D.eval a (wholeOpen a.algebra) y).1 r :=
  congrArg (fun ω ↦ ω.1 r) (D.eval_smul a (wholeOpen a.algebra) t y)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The values of a line at a resolution determine its elements. -/
theorem injective_eval {L : StackLine (bunStack X (hopfGroup k H))} {U₀ U₁ : X.left.affineOpens}
    (D : DetEval L U₀ U₁) (a : BunPoint X (hopfGroup k H))
    (r : _root_.DetCohomology.Res (pairDiff (pointBundle a) (wholeOpen a.algebra).1 U₀.1 U₁.1)) :
    Function.Injective fun y : L.module a ↦ (D.eval a (wholeOpen a.algebra) y).1 r := by
  have : Module.Invertible a.algebra (L.module a) := L.invertible a
  refine injective_of_span_eq_top (R := a.algebra) (bijective_openParam a.algebra)
    ((_root_.DetCohomology.detLineEquiv r).toAddMonoidHom.comp (D.eval a (wholeOpen a.algebra)))
    (eval_smul_apply D a r) ?_
  exact span_range_detLineEquiv r (D.eval a (wholeOpen a.algebra))
    (D.span_range_eval a (wholeOpen a.algebra))

open FamilyDerivation

variable {A B}

/-- The rows moved by an infinitesimal automorphism. -/
theorem mapPair_shift {φ ψ : a ⟶ b} {ε : b.algebra} {x : Atiyah A.family}
    (h : IsShift (ε • ofSource (A.hom B φ) x) (A.hom B ψ)) (v : A.family.P₀.rows (adjointCoeff e) ×
      A.family.P₁.rows (adjointCoeff e)) : (A.hom B ψ).mapPair v = (A.hom B φ).mapPair v +
        B.family.baseSMul (adjointCoeff e) ε ((A.hom B φ).mapPair (x.mapPair v)) := by
  refine Prod.ext (Subtype.ext (funext fun j ↦ ?_)) (Subtype.ext (funext fun j ↦ ?_))
  · exact (h.map₀_eq _).trans (congrArg (_ + ·) (Algebra.smul_def _ _).symm)
  · exact (h.map₁_eq _).trans (congrArg (_ + ·) (Algebra.smul_def _ _).symm)

/-- The rows over the overlap moved by an infinitesimal automorphism. -/
theorem mapRows_shift {φ ψ : a ⟶ b} {ε : b.algebra} {x : Atiyah A.family}
    (h : IsShift (ε • ofSource (A.hom B φ) x) (A.hom B ψ)) (v : A.family.P.rows (adjointCoeff e)) :
    (A.hom B ψ).homOverlap.mapRows v = (A.hom B φ).homOverlap.mapRows v +
      (ε ⊗ₜ[k] (1 : C.toTwoChartCurve.A)) • (A.hom B φ).homOverlap.mapRows (x.mapRows v) :=
  Subtype.ext (funext fun _ ↦ (h.map_eq _).trans (congrArg (_ + ·) (Algebra.smul_def _ _).symm))

/-- The differentials correspond. -/
theorem pairDiff_pairRows_symm (A : Presentation.Restriction C a) (v : A.family.P₀.rows
      (adjointCoeff e) × A.family.P₁.rows (adjointCoeff e)) :
    pairDiff (pointBundle a) ⊤ C.U₀ C.U₁ ((pairRows e A).symm v) =
      (overlapRows e A).symm (A.family.cech (adjointCoeff e) 0 v) :=
  (overlapRows e A).injective ((overlapRows_pairDiff e A _).trans
    ((congrArg _ ((pairRows e A).apply_symm_apply v)).trans
      ((overlapRows e A).apply_symm_apply _).symm))

/-- The sections moved by an infinitesimal automorphism. -/
theorem pairMap_shift {φ ψ : a ⟶ b} {ε : b.algebra} {x : Atiyah A.family}
    (h : IsShift (ε • ofSource (A.hom B φ) x) (A.hom B ψ)) (v : A.family.P₀.rows (adjointCoeff e) ×
      A.family.P₁.rows (adjointCoeff e)) : pairMap ψ ((pairRows e A).symm v) =
    pairMap φ ((pairRows e A).symm v) + openParam b.algebra (wholeOpen b.algebra) ε •
      pairMap φ ((pairRows e A).symm (x.mapPair v)) := by
  have key (χ : a ⟶ b) (w) :
      pairRows e B (pairMap χ ((pairRows e A).symm w)) = (A.hom B χ).mapPair w :=
    (pairRows_pairMap e A B χ _).trans (congrArg _ ((pairRows e A).apply_symm_apply w))
  exact (pairRows e B).injective ((key ψ v).trans ((mapPair_shift e h v).trans
    ((map_add (pairRows e B) _ _).trans (congrArg₂ (· + ·) (key φ v)
      ((pairRows_openParam_smul e B ε _).trans (congrArg _ (key φ _))))).symm))

/-- The sections over the overlap moved by an infinitesimal automorphism. -/
theorem boxMap_shift {φ ψ : a ⟶ b} {ε : b.algebra} {x : Atiyah A.family}
    (h : IsShift (ε • ofSource (A.hom B φ) x) (A.hom B ψ)) (v : A.family.P.rows (adjointCoeff e)) :
    boxMap ψ (C.U₀ ⊓ C.U₁) ((overlapRows e A).symm v) =
      boxMap φ (C.U₀ ⊓ C.U₁) ((overlapRows e A).symm v) +
        openParam b.algebra (wholeOpen b.algebra) ε •
          boxMap φ (C.U₀ ⊓ C.U₁) ((overlapRows e A).symm (x.mapRows v)) := by
  have key (χ : a ⟶ b) (w) : overlapRows e B (boxMap χ (C.U₀ ⊓ C.U₁) ((overlapRows e A).symm w)) =
      (A.hom B χ).homOverlap.mapRows w :=
    (overlapRows_boxMap e A B χ _).trans (congrArg _ ((overlapRows e A).apply_symm_apply w))
  exact (overlapRows e B).injective ((key ψ v).trans ((mapRows_shift e h v).trans
    ((map_add (overlapRows e B) _ _).trans (congrArg₂ (· + ·) (key φ v)
      ((overlapRows_openParam_smul e B ε _).trans (congrArg _ (key φ _))))).symm))

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Algebra.FinitePresentation k H] in
/-- The parameters as functions on the spectra are natural. -/
theorem pointRingHom_openParam (φ : a ⟶ b) (r : a.algebra) :
    pointRingHom φ (openParam a.algebra (wholeOpen a.algebra) r) =
      openParam b.algebra (wholeOpen b.algebra) (φ.map.hom r) := by
  have key {R S : CommRingCat.{u}} (f : R ⟶ S) :
      ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE (le_refl ⊤)).op) ≫
          (Spec.map f).appLE ⊤ ⊤ le_top =
        f ≫ (Scheme.ΓSpecIso S).inv ≫ (Spec S).presheaf.map (homOfLE (le_refl ⊤)).op := by
    rw [← Category.assoc f, Scheme.ΓSpecIso_inv_naturality, Category.assoc, Category.assoc,
      Scheme.Hom.map_appLE, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact congrArg (_ ≫ ·) (Scheme.Hom.appLE_map _ _ _).symm
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (key (CommRingCat.ofHom φ.map.hom.toRingHom))) r

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Pairs of sections change base along maps of points. -/
theorem isBaseChangeMap_pairMap (φ : a ⟶ b) :
    (pointRingHom φ).IsBaseChangeMap (pairMap (C := C) φ) :=
  (isBaseChangeMap_boxMap φ (open₀ C)).prodMap (isBaseChangeMap_boxMap φ (open₁ C))

omit [IsAlgClosed k] [Algebra.FinitePresentation k H] in
/-- The overlap of the charts is affine. -/
theorem isAffineOpen_overlap (C : TwoChartCover X.hom) : IsAffineOpen (C.U₀ ⊓ C.U₁) := by
  have : IsSeparated (terminal.from X.left) := by
    rw [Subsingleton.elim (terminal.from X.left) (X.hom ≫ terminal.from _)]
    infer_instance
  exact C.isAffineOpen₀.inf C.isAffineOpen₁

/-- The overlap of the charts as an affine open. -/
abbrev openOverlap (C : TwoChartCover X.hom) : X.left.affineOpens :=
  ⟨C.U₀ ⊓ C.U₁, isAffineOpen_overlap C⟩

omit [IsAlgClosed k] in
/-- The sections of the adjoint bundle over the overlap are projective over the parameters. -/
theorem projective_overlap (a : BunPoint X (hopfGroup k H)) :
    Module.Projective Γ((testScheme a.algebra).left, ⊤)
      Γ(pointBundle a, box X.hom (testScheme a.algebra) (C.U₀ ⊓ C.U₁) ⊤) :=
  projective_box_sections (Bun.isVectorBundle_associatedBundle (bunFamily a) (adjointComodule k H))
    (openOverlap C).2 (wholeOpen a.algebra).2

/-- The values of a line moved by an infinitesimal automorphism. -/
theorem exists_eval_shift {L : StackLine (bunStack X (hopfGroup k H))}
    (D : DetEval L (open₀ C) (open₁ C)) (ha : Function.Bijective (algebraMap k a.algebra))
    [FiniteDimensional k (A.family.sections (adjointCoeff e) 0)]
    [FiniteDimensional k (A.family.P.rows (adjointCoeff e) ⧸
      LinearMap.range (A.family.cech (adjointCoeff e) 0))] {φ ψ : a ⟶ b} {ε : b.algebra}
    {x : Atiyah A.family} (h : IsShift (ε • ofSource (A.hom B φ) x) (A.hom B ψ)) (hε : ε * ε = 0)
    (l : L.module a) : ∃ r, (D.eval b (wholeOpen b.algebra) (L.map ψ l)).1 r =
      (1 + openParam b.algebra (wholeOpen b.algebra) ε *
        pointRingHom φ (groundHom a.algebra (x.eulerTrace (adjointCoeff e) 0))) *
      (D.eval b (wholeOpen b.algebra) (L.map φ l)).1 r := by
  have := projective_overlap (C := C) a
  have hg := (bijective_openParam a.algebra).comp ha
  have hφ : ψ.map = φ.map := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun t ↦ (h.apply_eq t).trans ?_)
    obtain ⟨t, rfl⟩ := ha.2 t
    have ht : x.base (algebraMap k a.algebra t) = 0 := by
      have h1 : x.base 1 = 0 := by simpa using x.leibniz 1 1
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
    have hx : (ε • ofSource (A.hom B φ) x).base (algebraMap k a.algebra t) = 0 :=
      (congrArg (ε * φ.map.hom ·) ht).trans (by rw [map_zero, mul_zero])
    rw [hx, add_zero]
  have hθ : pointRingHom ψ = pointRingHom φ := by simp only [pointRingHom, hφ]
  have hV (χ : a ⟶ b) := isBaseChangeMap_boxMap χ (openOverlap C)
  have hD (χ : a ⟶ b) (r) := D.eval_map χ (wholeOpen _) (wholeOpen _) le_top
    (isBaseChangeMap_pairMap χ) (hV χ) (pairDiff_pairMap e A B χ) r l
  exact exists_value_infinitesimal (isBaseChangeMap_pairRows_symm e A hg)
    (isBaseChangeMap_overlapRows_symm e A hg) (pairDiff_pairRows_symm e A)
    (isBaseChangeMap_pairMap ψ) (hV ψ) (pairDiff_pairMap e A B ψ) (isBaseChangeMap_pairMap φ) (hV φ)
    (pairDiff_pairMap e A B φ) hθ (by rw [← map_mul, hε, map_zero])
    ⟨x.mapPair, x.mapRows, x.cech_mapPair 0⟩ (pairMap_shift e h) (boxMap_shift e h)
    (x.onSections (adjointCoeff e) 0) (fun _ ↦ rfl) (x.onH1 (adjointCoeff e) 0) (fun _ ↦ rfl)
    _ _ _ (hD ψ) (hD φ)

/-- **The weight of the determinant line**: an infinitesimal automorphism `x` of a bundle over the
ground field acts on it by the difference of the traces of `x` on the cohomology of the adjoint
bundle. -/
theorem map_eq_smul_of_isShift {L : StackLine (bunStack X (hopfGroup k H))} (hL : IsDetLine L)
    (ha : Function.Bijective (algebraMap k a.algebra))
    [FiniteDimensional k (A.family.sections (adjointCoeff e) 0)]
    [FiniteDimensional k (A.family.P.rows (adjointCoeff e) ⧸
      LinearMap.range (A.family.cech (adjointCoeff e) 0))] {φ ψ : a ⟶ b} {ε : b.algebra}
    {x : Atiyah A.family} (h : IsShift (ε • ofSource (A.hom B φ) x) (A.hom B ψ)) (hε : ε * ε = 0)
    (l : L.module a) : L.map ψ l =
      (1 + ε * algebraMap k b.algebra (x.eulerTrace (adjointCoeff e) 0)) • L.map φ l := by
  obtain ⟨D⟩ := exists_detEval (U₀ := open₀ C) (U₁ := open₁ C) hL C.sup_eq_top
  obtain ⟨r, hr⟩ := exists_eval_shift e D ha h hε l
  have ht : pointRingHom φ (groundHom a.algebra (x.eulerTrace (adjointCoeff e) 0)) =
      openParam b.algebra (wholeOpen b.algebra) (algebraMap k b.algebra _) :=
    (pointRingHom_openParam φ _).trans (congrArg _ (φ.map.hom.commutes _))
  have hs : 1 + openParam b.algebra (wholeOpen b.algebra) ε *
      pointRingHom φ (groundHom a.algebra (x.eulerTrace (adjointCoeff e) 0)) =
      openParam b.algebra (wholeOpen b.algebra)
        (1 + ε * algebraMap k b.algebra (x.eulerTrace (adjointCoeff e) 0)) := by
    rw [ht, map_add, map_one, map_mul]
  exact injective_eval D b r
    (hr.trans ((congrArg (· * _) hs).trans (eval_smul_apply D b r _ _).symm))

end SatakeTheory.CoarseFunctor.Bundles
