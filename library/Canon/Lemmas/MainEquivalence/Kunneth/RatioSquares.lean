import Canon.Lemmas.LanglandsTheory.RunMul.RunComposite
import Canon.Lemmas.MainEquivalence.InducedRoots.CarriedRatios
import Canon.Lemmas.MainEquivalence.Kunneth.DetRatios
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.RatioUnits

/-!
# Ratios of lines at products with bundles: squares

A line and relative determinants that extend along products with bundles give a second
identification of the ratios of a line with relative determinants.  It differs from a given one by a
unit at each run of steps, and these units are natural for squares of maps of chains and
multiplicative in runs.

## Main results

* `MainEquivalence.crossExtension_square`: squares of maps extend to products.
* `MainEquivalence.existsUnique_ratioMap_eq_smul`: the unit.
* `MainEquivalence.ratioMap_eq_smul_of_square`: it is natural.
* `MainEquivalence.eq_mul_of_split`: it is multiplicative.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral SatakeTheory.Tori SatakeTheory SatakeTheory.HeckeAssembly

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}
  {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R)}

/-- Maps of modules are sums of composites through an invertible module. -/
theorem span_comp_eq_top (R M N P : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [Module.Finite R M]
    [Module.Projective R M] [Module.Invertible R N] :
    Submodule.span R (Set.range fun z : (M →ₗ[R] N) × (N →ₗ[R] P) => z.2 ∘ₗ z.1) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun w => ?_
  obtain ⟨s, rfl⟩ := (dualTensorHom_bijective (R := R) (M := M) (N := P)).2 w
  obtain ⟨t, ht⟩ := (Module.Invertible.linearEquiv R N).surjective 1
  induction s with
  | zero => simp
  | add s s' hs hs' => exact (map_add (dualTensorHom R M P) s s').symm ▸ add_mem hs hs'
  | tmul l p =>
    rw [← one_smul R (dualTensorHom R M P _), ← ht]
    clear ht
    induction t with
    | zero => simp
    | add t t' h h' => rw [map_add, add_smul]; exact add_mem h h'
    | tmul m n =>
      refine Submodule.subset_span ⟨(l.smulRight n, m.smulRight p), LinearMap.ext fun x => ?_⟩
      change m (l x • n) • p = m n • l x • p
      rw [map_smul, smul_eq_mul, mul_comm, mul_smul]

section Squares

variable {A A' : GlobalChain.{u, w} X (hopfGroup k H₁)}
  {B B' : ColourChain.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra} {a' : R ⟶ A'.algebra}
  {b : R ⟶ B.chain.algebra} {b' : R ⟶ B'.chain.algebra}
  (T : CurveBundles 𝓔 A a) (T' : CurveBundles 𝓔 A' a') (S : ChainBundles 𝓔 B.chain b)
  (S' : ChainBundles 𝓔 B'.chain b') {f : CrossChain A B} {f' : CrossChain A' B'} {g : A ⟶ A'}
  {l : B ⟶ B'}

omit [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] in
theorem crossExtension_congr {f f' : CrossChain A B} (e : f = f') (hf : a ≫ f.map = b)
    (hf' : a ≫ f'.map = b) : crossExtension T S f hf = crossExtension T S f' hf' := by
  subst e
  rfl

omit [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] in
/-- Squares of maps from the curve to discs extend. -/
theorem crossExtension_square (e : f.postcomp l = f'.precomp g) (hf : a ≫ f.map = b)
    (hf' : a' ≫ f'.map = b') (hg : a ≫ GlobalChain.Hom.map g = a')
    (hl : b ≫ ChainPoint.Hom.map (ColourChain.Hom.chain l) = b') :
    (crossExtension T S f hf).postcomp (colourBundlesMap S S' l hl) =
      (crossExtension T' S' f' hf').precomp (T.map T' g hg) := by
  have h : a ≫ (f.postcomp l).map = b' := by
    rw [← hl, ← hf, Category.assoc]
    rfl
  have h' : a ≫ (f'.precomp g).map = b' := by
    rw [← hf', ← hg, Category.assoc]
    rfl
  exact (crossExtension_postcomp T S S' f l hf hl h).symm.trans
    ((crossExtension_congr T S' e h h').trans (crossExtension_precomp T' T S' f' g hf' hg h'))

variable {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))} (d : DetExtension.{u, w} 𝓔)
  (i : LineExtension.{u, w} 𝓔 L₁ L₂) {χ : RatioFamily.{u, w} L₂} (hχ : IsDetRatio χ)

include hχ in
/-- The identification for the first line is compatible with squares. -/
theorem DetExtension.isRunPushed_ratioMap_square_iff (e : f.postcomp l = f'.precomp g)
    (hf : a ≫ f.map = b) (hf' : a' ≫ f'.map = b') (hg : a ≫ GlobalChain.Hom.map g = a')
    (hl : b ≫ ChainPoint.Hom.map (ColourChain.Hom.chain l) = b') {D : RootSet B.chain.operation}
    {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain l)) D D')
    {x : f.LineRatio L₁ D.before D.after rfl rfl} {y : f'.LineRatio L₁ D'.before D'.after rfl rfl}
    {m : (f.cut D.before rfl).1 ≤ (f'.cut D'.before rfl).1.lift (GlobalChain.Hom.operation g)}
    {m' : (f.cut D.after rfl).1 ≤ (f'.cut D'.after rfl).1.lift (GlobalChain.Hom.operation g)}
    (hxy : L₁.Carries (GlobalChain.cutMap g m) (GlobalChain.cutMap g m') x y)
    (z : B'.chain.RunDet D') :
    ChainPoint.IsRunPushed (ColourChain.Hom.chain l) hD
        (d.ratioMap i T S f hf D (χ (crossExtension T S f hf) D) x) z ↔
      z = d.ratioMap i T' S' f' hf' D' (χ (crossExtension T' S' f' hf') D') y := by
  have h₁ := d.isRunPushed_colourDet_iff S S' l hl hD
    (ω := d.ratioMap i T S f hf D (χ (crossExtension T S f hf) D) x) (ω' := z)
  have h₂ := (d.colourDet S D).apply_symm_apply
    (χ (crossExtension T S f hf) D (i.ratio T S f hf D.before D.after rfl rfl x))
  rw [ratioMap_apply, h₂] at h₁
  exact h₁.symm.trans ((isRunPushed_ratio_iff hχ (crossExtension_square T T' S S' e hf hf' hg hl) hD
    (h₀ := m) (h₁ := m') (i.carries_cutLine T T' (g := g) (hg := hg) rfl hxy) _).trans
      (d.colourDet S' D').eq_symm_apply.symm)

end Squares

section Units

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H₁)] (hH : HopfAlgebra.IsReductive k H₁)
  {L : StackLine (bunStack X (hopfGroup k H₁))}
  {A A' : GlobalChain.{u, w} X (hopfGroup k H₁)} {B B' : ColourChain.{u, w} X (hopfGroup k H₁)}
  {f : CrossChain A B} {f' : CrossChain A' B'} {g : A ⟶ A'} {l : B ⟶ B'}
  {D : RootSet B.chain.operation} {D' : RootSet B'.chain.operation}
  (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain l)) D D')
  {r r' : f.RatioMap L D} {q q' : f'.RatioMap L D'}
  {m : (f.cut D.before rfl).1 ≤ (f'.cut D'.before rfl).1.lift (GlobalChain.Hom.operation g)}
  {m' : (f.cut D.after rfl).1 ≤ (f'.cut D'.after rfl).1.lift (GlobalChain.Hom.operation g)}

include hH in
/-- The unit between two identifications of the ratios of a line is natural. -/
theorem eq_smul_of_square
    (hr : ∀ (x : f.LineRatio L D.before D.after rfl rfl)
      (y : f'.LineRatio L D'.before D'.after rfl rfl),
        L.Carries (GlobalChain.cutMap g m) (GlobalChain.cutMap g m') x y → ∀ z,
          ChainPoint.IsRunPushed (ColourChain.Hom.chain l) hD (r x) z ↔ z = q y)
    (hr' : ∀ (x : f.LineRatio L D.before D.after rfl rfl)
      (y : f'.LineRatio L D'.before D'.after rfl rfl),
        L.Carries (GlobalChain.cutMap g m) (GlobalChain.cutMap g m') x y → ∀ z,
          ChainPoint.IsRunPushed (ColourChain.Hom.chain l) hD (r' x) z ↔ z = q' y)
    {u : (B.chain.algebra)ˣ} (hu : ∀ x, r' x = u • r x)
    (y : f'.LineRatio L D'.before D'.after rfl rfl) : q' y =
      (ChainPoint.Hom.map (ColourChain.Hom.chain l)).hom (u : B.chain.algebra) • q y := by
  obtain ⟨p, -, hp⟩ := LanglandsTheory.exists_runPushMap hH (ColourChain.Hom.chain l) hD
  obtain ⟨t, ht, hc⟩ := exists_carriedRatio L f f' g m m'
  have key : q' = (ChainPoint.Hom.map (ColourChain.Hom.chain l)).hom (u : B.chain.algebra) • q := by
    refine LinearMap.ext_on ht ?_
    rintro _ ⟨x, rfl⟩
    have e₁ := (hp _ _).1 ((hr x _ (hc x) _).2 rfl)
    have e₂ := (hp _ _).1 ((hr' x _ (hc x) _).2 rfl)
    rw [e₂, hu, LinearMap.smul_apply, e₁]
    exact p.map_smulₛₗ _ _
  exact DFunLike.congr_fun key y

include hH in
/-- The unit between two identifications of the ratios of a line is multiplicative in runs. -/
theorem eq_mul_of_split (f : CrossChain A B) {D₁ D₂ D₃ : RootSet B.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) {r₁ r₁' : f.RatioMap L D₁} {r₂ r₂' : f.RatioMap L D₂}
    {r₃ r₃' : f.RatioMap L D₃} (hr : f.IsSplitRatio h r₁ r₂ r₃) (hr' : f.IsSplitRatio h r₁' r₂' r₃')
    (hs : Submodule.span B.chain.algebra (Set.range r₃) = ⊤) {u₁ u₂ u₃ : (B.chain.algebra)ˣ}
    (h₁ : ∀ x, r₁' x = u₁ • r₁ x) (h₂ : ∀ x, r₂' x = u₂ • r₂ x) (h₃ : ∀ x, r₃' x = u₃ • r₃ x) :
    u₃ = u₁ * u₂ := by
  obtain ⟨c, hc⟩ := LanglandsTheory.RunMul.exists_runCompositeMap hH B.chain h
  have := invertible_runDet_chainPoint hH B.chain D₃
  have hL (n : ChainNode B.chain.operation) (hn : n.punctured = ∅) :
      Module.Invertible A.algebra (f.cutLine L n hn) := L.invertible (f.cutPoint n hn)
  have := hL D₁.before rfl
  have := hL D₂.before rfl
  have := hL D₃.before rfl
  have := hL h.middle rfl
  have := hL D₃.after rfl
  have key : (u₃ : B.chain.algebra) • r₃ = (u₁ * u₂ : B.chain.algebra) • r₃ := by
    refine LinearMap.ext_on (span_comp_eq_top A.algebra (f.cutLine L D₃.before rfl)
      (f.cutLine L h.middle rfl) (f.cutLine L D₃.after rfl)) ?_
    rintro _ ⟨⟨x₀, y₀⟩, rfl⟩
    obtain ⟨x, hx, -⟩ := existsUnique_transfer (φ := lineRatioMap L f f (𝟙 A) _)
      (L.span_range_map (f.restrictCutMap h.before_le_left D₁.labels_nonempty rfl rfl))
      (lineRatioMap L f f (𝟙 A) _) x₀
    obtain ⟨y, hy, -⟩ := existsUnique_transfer (φ := lineRatioMap L f f (𝟙 A) _)
      (L.span_range_map (f.restrictCutMap h.middle_le_right D₂.labels_nonempty rfl rfl))
      (lineRatioMap L f f (𝟙 A) _) y₀
    have e := (hc _ _ _).1 (hr x₀ y₀ x y hx hy)
    have e' := (hc _ _ _).1 (hr' x₀ y₀ x y hx hy)
    rw [h₁, h₂, h₃, Units.smul_def, Units.smul_def, Units.smul_def, TensorProduct.smul_tmul_smul,
      map_smul, ← e] at e'
    exact e'
  exact Units.ext ((Module.Invertible.toModuleEnd_bijective B.chain.algebra _).1
    (LinearMap.ext_on hs (by rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun key x)))

end Units

section Point

variable (d : DetExtension.{u, w} 𝓔) {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))} (i : LineExtension.{u, w} 𝓔 L₁ L₂)

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H₁)] (hH : HopfAlgebra.IsReductive k H₁)
  {χ₁ : RatioFamily.{u, w} L₁} (h₁ : IsDetRatio χ₁) {χ : RatioFamily.{u, w} L₂} (hχ : IsDetRatio χ)

include hH h₁ hχ in
/-- The unit between an identification for the first line and that at a product is natural. -/
theorem ratioMap_eq_smul_of_square {A A' : GlobalChain.{u, w} X (hopfGroup k H₁)}
    {B B' : ColourChain.{u, w} X (hopfGroup k H₁)} {f : CrossChain A B} {f' : CrossChain A' B'}
    {g : A ⟶ A'} {l : B ⟶ B'} (h : f.postcomp l = f'.precomp g) {a : R ⟶ A.algebra}
    {a' : R ⟶ A'.algebra} {b : R ⟶ B.chain.algebra} {b' : R ⟶ B'.chain.algebra}
    (T : CurveBundles 𝓔 A a) (T' : CurveBundles 𝓔 A' a') (S : ChainBundles 𝓔 B.chain b)
    (S' : ChainBundles 𝓔 B'.chain b') (hf : a ≫ f.map = b) (hf' : a' ≫ f'.map = b')
    (hg : a ≫ GlobalChain.Hom.map g = a') {D : RootSet B.chain.operation}
    {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain l)) D D')
    {u : (B.chain.algebra)ˣ}
    (hu : ∀ x, d.ratioMap i T S f hf D (χ (crossExtension T S f hf) D) x = u • χ₁ f D x)
    (y : f'.LineRatio L₁ D'.before D'.after rfl rfl) :
    d.ratioMap i T' S' f' hf' D' (χ (crossExtension T' S' f' hf') D') y =
      (ChainPoint.Hom.map (ColourChain.Hom.chain l)).hom (u : B.chain.algebra) • χ₁ f' D' y := by
  have hl : b ≫ ChainPoint.Hom.map (ColourChain.Hom.chain l) = b' := by
    rw [← hf, ← hf', ← hg, Category.assoc, Category.assoc]
    exact congrArg (a ≫ ·) (congrArg CrossChain.map h)
  exact eq_smul_of_square hH hD
    (m := cut_le_of_square h hD.before_le_lift D'.labels_nonempty rfl rfl)
    (m' := cut_le_of_square h hD.after_le_lift D'.labels_nonempty rfl rfl)
    (fun x y hxy z => isRunPushed_ratio_iff h₁ h hD hxy z)
    (fun x y hxy z => d.isRunPushed_ratioMap_square_iff T T' S S' i hχ h hf hf' hg hl hD hxy z) hu y

include hH in
/-- Two identifications of the ratios of a line at a run differ by a unit. -/
theorem existsUnique_eq_smul {A : GlobalChain.{u, w} X (hopfGroup k H₁)}
    {B : ColourChain.{u, w} X (hopfGroup k H₁)} (f : CrossChain A B) (D : RootSet B.chain.operation)
    {r r' : f.RatioMap L₁ D} (h : Submodule.span B.chain.algebra (Set.range r) = ⊤)
    (h' : Submodule.span B.chain.algebra (Set.range r') = ⊤) :
    ∃! u : (B.chain.algebra)ˣ, ∀ x, r' x = u • r x := by
  have := invertible_runDet_chainPoint hH B.chain D
  have : Module.Invertible A.algebra (f.LineRatio L₁ D.before D.after rfl rfl) :=
    have : Module.Invertible A.algebra (f.cutLine L₁ D.before rfl) :=
      L₁.invertible (f.cutPoint D.before rfl)
    have : Module.Invertible A.algebra (f.cutLine L₁ D.after rfl) :=
      L₁.invertible (f.cutPoint D.after rfl)
    invertible_linearMap
  exact CoarseFunctor.existsUnique_unit_smul_eq h h'

include hH h₁ hχ in
/-- An identification for the first line and that at a product differ by a unit. -/
theorem existsUnique_ratioMap_eq_smul {A : GlobalChain.{u, w} X (hopfGroup k H₁)}
    {B : ColourChain.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra} {b : R ⟶ B.chain.algebra}
    (T : CurveBundles 𝓔 A a) (S : ChainBundles 𝓔 B.chain b) (f : CrossChain A B)
    (hf : a ≫ f.map = b) (D : RootSet B.chain.operation) : ∃! u : (B.chain.algebra)ˣ, ∀ x,
      d.ratioMap i T S f hf D (χ (crossExtension T S f hf) D) x = u • χ₁ f D x := by
  have h := existsUnique_eq_smul hH f D (h₁.span_range f D)
    (d.span_range_ratioMap i T S f hf (hχ.span_range (crossExtension T S f hf) D))
  with_reducible exact h

include hH h₁ hχ in
/-- The unit does not depend on the choice of the bundles. -/
theorem ratioMap_eq_smul_of_bundles {A : GlobalChain.{u, w} X (hopfGroup k H₁)}
    {B : ColourChain.{u, w} X (hopfGroup k H₁)} {f : CrossChain A B} {a a' : R ⟶ A.algebra}
    {b b' : R ⟶ B.chain.algebra} (T : CurveBundles 𝓔 A a) (T' : CurveBundles 𝓔 A a')
    (S : ChainBundles 𝓔 B.chain b) (S' : ChainBundles 𝓔 B.chain b') (h : a = a')
    (hf : a ≫ f.map = b) (hf' : a' ≫ f.map = b') {D : RootSet B.chain.operation}
    {u : (B.chain.algebra)ˣ}
    (hu : ∀ x, d.ratioMap i T S f hf D (χ (crossExtension T S f hf) D) x = u • χ₁ f D x)
    (x : f.LineRatio L₁ D.before D.after rfl rfl) :
    d.ratioMap i T' S' f hf' D (χ (crossExtension T' S' f hf') D) x = u • χ₁ f D x := by
  have h := ratioMap_eq_smul_of_square d i hH h₁ hχ (g := 𝟙 A) (l := 𝟙 B)
    (f.postcomp_id.trans f.precomp_id.symm) T T' S S' hf hf' ((Category.comp_id a).trans h)
    (RootSet.isComap_id_iff.2 rfl) hu x
  exact h

end Point

end MainEquivalence
