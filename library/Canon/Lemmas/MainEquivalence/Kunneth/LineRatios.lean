import Canon.Lemmas.MainEquivalence.Isogeny.LineRatios
import Canon.Lemmas.MainEquivalence.Kunneth.BundleExtensions

/-!
# Ratios of a line for bundles of a second group

Let a line on the stack of bundles of a group have the same values at bundles as a second line at
the bundles of a second group that belong to them.  Then the quotients of its values at two bundles
of a chain are those of the second line, compatibly with maps of chains and with runs.

## Main definitions

* `MainEquivalence.LineExtension.ratio`: the quotients of the first line as those of the second.

## Main results

* `MainEquivalence.LineExtension.apply_precomp`,
  `MainEquivalence.LineExtension.isRunPushed_postcomp_iff`,
  `MainEquivalence.LineExtension.isRunComposite_split`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral SatakeTheory.Tori

namespace MainEquivalence.LineExtension

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {R : CommAlgCat.{u} k}
  {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R)}
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : LineExtension.{u, w} 𝓔 L₁ L₂)

/-- Maps of lines at cuts that are carried to each other have images that are. -/
theorem carries_cutLine {A A' : GlobalChain.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra}
    {a' : R ⟶ A'.algebra} (T' : CurveBundles 𝓔 A' a') (T : CurveBundles 𝓔 A a)
    {g : GlobalChain.Hom A' A} {hg : a' ≫ g.map = a} {g' : GlobalChain.Hom T'.chain T.chain}
    (e : T'.map T g hg = g') {D D' : GlobalCut A'.operation} {c c' : GlobalCut A.operation}
    {h : D.1 ≤ c.1.lift g.operation} {h' : D'.1 ≤ c'.1.lift g.operation}
    {l : D.1 ≤ c.1.lift g'.operation} {l' : D'.1 ≤ c'.1.lift g'.operation}
    {x : bunLine L₁ (A'.cutBundle D.1 D.2) →ₗ[A'.algebra] bunLine L₁ (A'.cutBundle D'.1 D'.2)}
    {y : bunLine L₁ (A.cutBundle c.1 c.2) →ₗ[A.algebra] bunLine L₁ (A.cutBundle c'.1 c'.2)}
    (hxy : L₁.Carries (GlobalChain.cutMap g h) (GlobalChain.cutMap g h') x y) :
    L₂.Carries (GlobalChain.cutMap g' l) (GlobalChain.cutMap g' l')
      (LinearEquiv.arrowCongr (i.cutLine T' D) (i.cutLine T' D') x)
      (LinearEquiv.arrowCongr (i.cutLine T c) (i.cutLine T c') y) := by
  subst e
  intro z
  obtain ⟨z, rfl⟩ := (i.cutLine T' D).surjective z
  refine (congrArg (LinearEquiv.arrowCongr (i.cutLine T c) (i.cutLine T c') y)
    (i.map_cutLine T' T g hg h z)).trans ?_
  refine (LinearEquiv.arrowCongr_apply (i.cutLine T c) (i.cutLine T c') y _).trans ?_
  refine (congrArg (fun z => i.cutLine T c' (y z))
    ((i.cutLine T c).symm_apply_apply (L₁.map (GlobalChain.cutMap g h) z))).trans ?_
  refine (congrArg (i.cutLine T c') (hxy z)).trans ((i.map_cutLine T' T g hg h' (x z)).symm.trans
    (congrArg (L₂.map (GlobalChain.cutMap (T'.map T g hg) l')) ?_))
  exact ((LinearEquiv.arrowCongr_apply (i.cutLine T' D) (i.cutLine T' D') x _).trans
    (congrArg (fun z => i.cutLine T' D' (x z)) ((i.cutLine T' D).symm_apply_apply z))).symm

variable [IsAlgClosed k] [Algebra.FiniteType k H₂] {A A' : GlobalChain.{u, w} X (hopfGroup k H₁)}
  {B B' : ColourChain.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra} {a' : R ⟶ A'.algebra}
  {b : R ⟶ B.chain.algebra} {b' : R ⟶ B'.chain.algebra} (T : CurveBundles 𝓔 A a)
  (T' : CurveBundles 𝓔 A' a') (S : ChainBundles 𝓔 B.chain b) (S' : ChainBundles 𝓔 B'.chain b')
  (f : CrossChain A B)

/-- The quotients of the values of the first line at two bundles, as those of the second. -/
def ratio (hf : a ≫ f.map = b) (n n' : ChainNode B.chain.operation) (hn : n.punctured = ∅)
    (hn' : n'.punctured = ∅) :
    f.LineRatio L₁ n n' hn hn' ≃ₗ[A.algebra] (crossExtension T S f hf).LineRatio L₂ n n' hn hn' :=
  LinearEquiv.arrowCongr (i.cutLine T (f.cut n hn)) (i.cutLine T (f.cut n' hn'))

variable {χ : RatioFamily.{u, w} L₂}

theorem apply_precomp (g : A' ⟶ A) (hf : a ≫ f.map = b) (hg : a' ≫ GlobalChain.Hom.map g = a)
    (h : a' ≫ (f.precomp g).map = b) {D : RootSet B.chain.operation}
    {x : (f.precomp g).LineRatio L₁ D.before D.after rfl rfl}
    {y : f.LineRatio L₁ D.before D.after rfl rfl}
    (hxy : L₁.Carries (f.precompCutMap g D.before rfl) (f.precompCutMap g D.after rfl) x y) :
    χ (crossExtension T' S (f.precomp g) h) D
        (i.ratio T' S (f.precomp g) h D.before D.after rfl rfl x) =
      χ (crossExtension T S f hf) D (i.ratio T S f hf D.before D.after rfl rfl y) := by
  have l := (f.operation.lift_precomp (GlobalChain.Hom.operation g) (B.node D.before)).le
  have l' := (f.operation.lift_precomp (GlobalChain.Hom.operation g) (B.node D.after)).le
  refine apply_eq_of_precomp (crossExtension_precomp T T' S f g hf hg h) (h := l) (h' := l') ?_
  exact i.carries_cutLine T' T (g := g) (hg := hg) rfl (h := l) (h' := l') hxy

theorem isRunPushed_postcomp_iff (l : B ⟶ B') (hf : a ≫ f.map = b)
    (hl : b ≫ ChainPoint.Hom.map (ColourChain.Hom.chain l) = b')
    (h : a ≫ (f.postcomp l).map = b') {D : RootSet B.chain.operation}
    {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain l)) D D')
    {x : f.LineRatio L₁ D.before D.after rfl rfl}
    {y : (f.postcomp l).LineRatio L₁ D'.before D'.after rfl rfl}
    (hxy : L₁.Carries (f.postcompCutMap l hD.before_le_lift D'.labels_nonempty rfl rfl)
      (f.postcompCutMap l hD.after_le_lift D'.labels_nonempty rfl rfl) x y)
    (z : S'.chain.RunDet D') :
    ChainPoint.IsRunPushed (S.map S' (ColourChain.Hom.chain l) hl) hD
        (χ (crossExtension T S f hf) D (i.ratio T S f hf D.before D.after rfl rfl x)) z ↔
      z = χ (crossExtension T S' (f.postcomp l) h) D'
        (i.ratio T S' (f.postcomp l) h D'.before D'.after rfl rfl y) := by
  have m := cut_le_postcomp f l hD.before_le_lift D'.labels_nonempty rfl rfl
  have m' := cut_le_postcomp f l hD.after_le_lift D'.labels_nonempty rfl rfl
  have e : T.map T (GlobalChain.Hom.id A) (Category.comp_id a) = GlobalChain.Hom.id T.chain :=
    T.map_id (Category.comp_id a)
  refine isRunPushed_iff_of_postcomp (crossExtension_postcomp T S S' f l hf hl h) hD e (h := m)
    (h' := m') ?_ z
  exact i.carries_cutLine T T (g := 𝟙 A) (hg := Category.comp_id a) rfl (h := m) (h' := m') hxy

theorem isRunComposite_split (hf : a ≫ f.map = b) {D₁ D₂ D₃ : RootSet B.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) {x₀ : f.LineRatio L₁ D₃.before h.middle rfl rfl}
    {y₀ : f.LineRatio L₁ h.middle D₃.after rfl rfl} {x : f.LineRatio L₁ D₁.before D₁.after rfl rfl}
    {y : f.LineRatio L₁ D₂.before D₂.after rfl rfl}
    (hx : L₁.Carries (f.restrictCutMap h.before_le_left D₁.labels_nonempty rfl rfl)
      (f.restrictCutMap h.middle_le_left D₁.labels_nonempty rfl rfl) x₀ x)
    (hy : L₁.Carries (f.restrictCutMap h.middle_le_right D₂.labels_nonempty rfl rfl)
      (f.restrictCutMap h.after_le_right D₂.labels_nonempty rfl rfl) y₀ y) :
    S.chain.IsRunComposite h
      (χ (crossExtension T S f hf) D₁ (i.ratio T S f hf D₁.before D₁.after rfl rfl x))
      (χ (crossExtension T S f hf) D₂ (i.ratio T S f hf D₂.before D₂.after rfl rfl y))
      (χ (crossExtension T S f hf) D₃
        (i.ratio T S f hf D₃.before D₃.after rfl rfl (y₀ ∘ₗ x₀))) := by
  have e : T.map T (GlobalChain.Hom.id A) (Category.comp_id a) = GlobalChain.Hom.id T.chain :=
    T.map_id (Category.comp_id a)
  have h₁ := χ.split (crossExtension T S f hf) h (i.ratio T S f hf D₃.before h.middle rfl rfl x₀)
    (i.ratio T S f hf h.middle D₃.after rfl rfl y₀)
    (i.ratio T S f hf D₁.before D₁.after rfl rfl x)
    (i.ratio T S f hf D₂.before D₂.after rfl rfl y)
    (i.carries_cutLine T T (g := 𝟙 A) (hg := Category.comp_id a) e
      (h := cut_le_of_le f h.before_le_left D₁.labels_nonempty rfl rfl)
      (h' := cut_le_of_le f h.middle_le_left D₁.labels_nonempty rfl rfl) hx)
    (i.carries_cutLine T T (g := 𝟙 A) (hg := Category.comp_id a) e
      (h := cut_le_of_le f h.middle_le_right D₂.labels_nonempty rfl rfl)
      (h' := cut_le_of_le f h.after_le_right D₂.labels_nonempty rfl rfl) hy)
  have h₂ : i.ratio T S f hf D₃.before D₃.after rfl rfl (y₀ ∘ₗ x₀) =
      i.ratio T S f hf h.middle D₃.after rfl rfl y₀ ∘ₗ
        i.ratio T S f hf D₃.before h.middle rfl rfl x₀ :=
    LinearEquiv.arrowCongr_comp (i.cutLine T (f.cut D₃.before rfl))
      (i.cutLine T (f.cut h.middle rfl)) (i.cutLine T (f.cut D₃.after rfl)) x₀ y₀
  rw [h₂]
  exact h₁

end MainEquivalence.LineExtension
