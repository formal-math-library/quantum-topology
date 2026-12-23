import Canon.Lemmas.MainEquivalence.Isogeny.CrossChains
import Canon.Lemmas.MainEquivalence.Isogeny.CutBundles
import Canon.LanglandsStatement.DetRatio

/-!
# Ratios of a line along a map of groups

Let a line on the stack of bundles of a group be the inverse image of one for a second group, along
a homomorphism.  Then the quotients of its values at two bundles of a chain are those of the second
line at the induced bundles, compatibly with maps of chains and with runs.

## Main definitions

* `MainEquivalence.lineRatio`: the quotients of the first line as those of the second.

## Main results

* `MainEquivalence.apply_precomp`, `MainEquivalence.isRunPushed_postcomp_iff`,
  `MainEquivalence.isRunComposite_split`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral SatakeTheory.Tori

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ)))

/-- Maps of lines at cuts that are carried to each other have images that are. -/
theorem carries_cutLine {A A' : GlobalChain.{u, w} X (hopfGroup k H₁)}
    (T' : InducedGlobalBundles φ A') (T : InducedGlobalBundles φ A) {g : GlobalChain.Hom A' A}
    {g' : GlobalChain.Hom T'.chain T.chain} (hg : T'.map T g = g') {D D' : GlobalCut A'.operation}
    {c c' : GlobalCut A.operation} {h : D.1 ≤ c.1.lift g.operation}
    {h' : D'.1 ≤ c'.1.lift g.operation} {l : D.1 ≤ c.1.lift g'.operation}
    {l' : D'.1 ≤ c'.1.lift g'.operation}
    {a : bunLine L₁ (A'.cutBundle D.1 D.2) →ₗ[A'.algebra] bunLine L₁ (A'.cutBundle D'.1 D'.2)}
    {b : bunLine L₁ (A.cutBundle c.1 c.2) →ₗ[A.algebra] bunLine L₁ (A.cutBundle c'.1 c'.2)}
    (hab : L₁.Carries (GlobalChain.cutMap g h) (GlobalChain.cutMap g h') a b) :
    L₂.Carries (GlobalChain.cutMap g' l) (GlobalChain.cutMap g' l')
      (LinearEquiv.arrowCongr (T'.cutLine i D) (T'.cutLine i D') a)
      (LinearEquiv.arrowCongr (T.cutLine i c) (T.cutLine i c') b) := by
  subst hg
  intro x
  obtain ⟨y, rfl⟩ := (T'.cutLine i D).surjective x
  refine (congrArg (LinearEquiv.arrowCongr (T.cutLine i c) (T.cutLine i c') b)
    (T'.map_cutLine T i g h y)).trans ?_
  refine (LinearEquiv.arrowCongr_apply (T.cutLine i c) (T.cutLine i c') b _).trans ?_
  refine (congrArg (fun z => T.cutLine i c' (b z))
    ((T.cutLine i c).symm_apply_apply (L₁.map (GlobalChain.cutMap g h) y))).trans ?_
  refine (congrArg (T.cutLine i c') (hab y)).trans ((T'.map_cutLine T i g h' (a y)).symm.trans
    (congrArg (L₂.map (GlobalChain.cutMap (T'.map T g) l')) ?_))
  exact ((LinearEquiv.arrowCongr_apply (T'.cutLine i D) (T'.cutLine i D') a _).trans
    (congrArg (fun z => T'.cutLine i D' (a z)) ((T'.cutLine i D).symm_apply_apply y))).symm

/-- The quotients of the values of the first line at two bundles, as those of the second. -/
def lineRatio {A : GlobalChain.{u, w} X (hopfGroup k H₁)}
    {B : ColourChain.{u, w} X (hopfGroup k H₁)} (T : InducedGlobalBundles φ A)
    (S : InducedBundles φ B.chain) (f : CrossChain A B)
    (n n' : ChainNode B.chain.operation) (hn : n.punctured = ∅) (hn' : n'.punctured = ∅) :
    f.LineRatio L₁ n n' hn hn' ≃ₗ[A.algebra] (crossMap T S f).LineRatio L₂ n n' hn hn' :=
  LinearEquiv.arrowCongr (T.cutLine i (f.cut n hn)) (T.cutLine i (f.cut n' hn'))

section Equal

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, w} L}
  {A A' : GlobalChain.{u, w} X (hopfGroup k H)} {B B' : ColourChain.{u, w} X (hopfGroup k H)}

/-- The values at a map that is a composite with a map of chains on the curve. -/
theorem apply_eq_of_precomp {f₀ : CrossChain A' B} {f : CrossChain A B} {g : A' ⟶ A}
    (e : f₀ = f.precomp g) {D : RootSet B.chain.operation}
    {h : (f₀.cut D.before rfl).1 ≤ (f.cut D.before rfl).1.lift (GlobalChain.Hom.operation g)}
    {h' : (f₀.cut D.after rfl).1 ≤ (f.cut D.after rfl).1.lift (GlobalChain.Hom.operation g)}
    {a : f₀.LineRatio L D.before D.after rfl rfl} {b : f.LineRatio L D.before D.after rfl rfl}
    (hab : L.Carries (GlobalChain.cutMap g h) (GlobalChain.cutMap g h') a b) :
    χ f₀ D a = χ f D b := by
  subst e
  exact χ.precomp f g D a b hab

/-- The values at a map that is a composite with a map of chains on discs. -/
theorem isRunPushed_iff_of_postcomp {f₀ : CrossChain A B'} {f : CrossChain A B} {l : B ⟶ B'}
    (e : f₀ = f.postcomp l) {D : RootSet B.chain.operation} {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain l)) D D')
    {g : A ⟶ A} (hg : g = 𝟙 A)
    {h : (f.cut D.before rfl).1 ≤ (f₀.cut D'.before rfl).1.lift (GlobalChain.Hom.operation g)}
    {h' : (f.cut D.after rfl).1 ≤ (f₀.cut D'.after rfl).1.lift (GlobalChain.Hom.operation g)}
    {a : f.LineRatio L D.before D.after rfl rfl} {b : f₀.LineRatio L D'.before D'.after rfl rfl}
    (hab : L.Carries (GlobalChain.cutMap g h) (GlobalChain.cutMap g h') a b)
    (z : B'.chain.RunDet D') :
    ChainPoint.IsRunPushed (ColourChain.Hom.chain l) hD (χ f D a) z ↔ z = χ f₀ D' b := by
  subst e hg
  exact χ.postcomp f l hD a b hab z

end Equal

section Cuts

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A : GlobalChain.{u, w} X G}
  {B B' : ColourChain.{u, w} X G} (f : CrossChain A B)

/-- Cuts under nodes on discs that restrict to each other. -/
theorem cut_le_of_le {n n' : ChainNode B.chain.operation} (h : n ≤ n') (hs : n'.support.Nonempty)
    (hn : n.punctured = ∅) (hn' : n'.punctured = ∅) :
    (f.cut n hn).1 ≤ (f.cut n' hn').1.lift (GlobalChain.Hom.operation (𝟙 A)) :=
  (f.operation.lift_mono (B.node_mono h) (B.node_support_nonempty hs)).trans
    (GlobalNode.lift_id _).ge

/-- Cuts under nodes on discs of a part. -/
theorem cut_le_postcomp (l : B ⟶ B') {n : ChainNode B.chain.operation}
    {n' : ChainNode B'.chain.operation}
    (h : n ≤ n'.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain l)))
    (hs : n'.support.Nonempty) (hn : n.punctured = ∅) (hn' : n'.punctured = ∅) :
    (f.cut n hn).1 ≤ ((f.postcomp l).cut n' hn').1.lift (GlobalChain.Hom.operation (𝟙 A)) :=
  ((f.operation.lift_mono (B.node_mono h) (B.node_support_nonempty (hs.image _))).trans
    ((f.operation.lift_postcomp (ColourChain.Hom.operation l) (B'.node n')).trans
      (congrArg f.operation.lift (ColourChain.node_lift l n').symm)).ge).trans
    (GlobalNode.lift_id _).ge

end Cuts

variable {χ : RatioFamily.{u, w} L₂} {A A' : GlobalChain.{u, w} X (hopfGroup k H₁)}
  {B B' : ColourChain.{u, w} X (hopfGroup k H₁)} (T : InducedGlobalBundles φ A)
  (T' : InducedGlobalBundles φ A') (S : InducedBundles φ B.chain) (S' : InducedBundles φ B'.chain)
  (f : CrossChain A B)

theorem apply_precomp (g : A' ⟶ A) {D : RootSet B.chain.operation}
    {a : (f.precomp g).LineRatio L₁ D.before D.after rfl rfl}
    {b : f.LineRatio L₁ D.before D.after rfl rfl}
    (hab : L₁.Carries (f.precompCutMap g D.before rfl) (f.precompCutMap g D.after rfl) a b) :
    χ (crossMap T' S (f.precomp g)) D (lineRatio i T' S (f.precomp g) D.before D.after rfl rfl a) =
      χ (crossMap T S f) D (lineRatio i T S f D.before D.after rfl rfl b) := by
  have h := (f.operation.lift_precomp (GlobalChain.Hom.operation g) (B.node D.before)).le
  have h' := (f.operation.lift_precomp (GlobalChain.Hom.operation g) (B.node D.after)).le
  refine apply_eq_of_precomp (crossMap_precomp T T' S f g) (h := h) (h' := h') ?_
  exact carries_cutLine i T' T (g := g) rfl (h := h) (h' := h') hab

theorem isRunPushed_postcomp_iff (l : B ⟶ B') {D : RootSet B.chain.operation}
    {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain l)) D D')
    {a : f.LineRatio L₁ D.before D.after rfl rfl}
    {b : (f.postcomp l).LineRatio L₁ D'.before D'.after rfl rfl}
    (hab : L₁.Carries (f.postcompCutMap l hD.before_le_lift D'.labels_nonempty rfl rfl)
      (f.postcompCutMap l hD.after_le_lift D'.labels_nonempty rfl rfl) a b)
    (z : S'.chain.RunDet D') :
    ChainPoint.IsRunPushed (S.map S' (ColourChain.Hom.chain l)) hD
        (χ (crossMap T S f) D (lineRatio i T S f D.before D.after rfl rfl a)) z ↔
      z = χ (crossMap T S' (f.postcomp l)) D'
        (lineRatio i T S' (f.postcomp l) D'.before D'.after rfl rfl b) := by
  have h := cut_le_postcomp f l hD.before_le_lift D'.labels_nonempty rfl rfl
  have h' := cut_le_postcomp f l hD.after_le_lift D'.labels_nonempty rfl rfl
  refine isRunPushed_iff_of_postcomp (crossMap_postcomp T S S' f l) hD T.map_id (h := h) (h' := h')
    ?_ z
  exact carries_cutLine i T T (g := 𝟙 A) rfl (h := h) (h' := h') hab

theorem isRunComposite_split {D₁ D₂ D₃ : RootSet B.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) {a₀ : f.LineRatio L₁ D₃.before h.middle rfl rfl}
    {b₀ : f.LineRatio L₁ h.middle D₃.after rfl rfl} {a : f.LineRatio L₁ D₁.before D₁.after rfl rfl}
    {b : f.LineRatio L₁ D₂.before D₂.after rfl rfl}
    (ha : L₁.Carries (f.restrictCutMap h.before_le_left D₁.labels_nonempty rfl rfl)
      (f.restrictCutMap h.middle_le_left D₁.labels_nonempty rfl rfl) a₀ a)
    (hb : L₁.Carries (f.restrictCutMap h.middle_le_right D₂.labels_nonempty rfl rfl)
      (f.restrictCutMap h.after_le_right D₂.labels_nonempty rfl rfl) b₀ b) :
    S.chain.IsRunComposite h
      (χ (crossMap T S f) D₁ (lineRatio i T S f D₁.before D₁.after rfl rfl a))
      (χ (crossMap T S f) D₂ (lineRatio i T S f D₂.before D₂.after rfl rfl b))
      (χ (crossMap T S f) D₃ (lineRatio i T S f D₃.before D₃.after rfl rfl (b₀ ∘ₗ a₀))) := by
  have h₁ := χ.split (crossMap T S f) h (lineRatio i T S f D₃.before h.middle rfl rfl a₀)
    (lineRatio i T S f h.middle D₃.after rfl rfl b₀)
    (lineRatio i T S f D₁.before D₁.after rfl rfl a)
    (lineRatio i T S f D₂.before D₂.after rfl rfl b)
    (carries_cutLine i T T (g := 𝟙 A) T.map_id
      (h := cut_le_of_le f h.before_le_left D₁.labels_nonempty rfl rfl)
      (h' := cut_le_of_le f h.middle_le_left D₁.labels_nonempty rfl rfl) ha)
    (carries_cutLine i T T (g := 𝟙 A) T.map_id
      (h := cut_le_of_le f h.middle_le_right D₂.labels_nonempty rfl rfl)
      (h' := cut_le_of_le f h.after_le_right D₂.labels_nonempty rfl rfl) hb)
  have h₂ := LinearEquiv.arrowCongr_comp (T.cutLine i (f.cut D₃.before rfl))
    (T.cutLine i (f.cut h.middle rfl)) (T.cutLine i (f.cut D₃.after rfl)) a₀ b₀
  have h₃ : lineRatio i T S f D₃.before D₃.after rfl rfl (b₀ ∘ₗ a₀) =
      lineRatio i T S f h.middle D₃.after rfl rfl b₀ ∘ₗ
        lineRatio i T S f D₃.before h.middle rfl rfl a₀ := h₂
  rw [h₃]
  exact h₁

end MainEquivalence
