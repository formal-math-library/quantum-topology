import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.KeptColours
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.KeptModule
import Canon.Lemmas.LanglandsTheory.RunMul.RunCompositeAssociative
import Canon.Lemmas.LanglandsTheory.RunMul.RunSwap
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushComposite
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine
import Canon.Lemmas.SatakeTheory.DisjointAction.EquivalentPrestacks
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.BackLift

/-!
# Backward lifts of chains along maps of operations

An object over the target of a map of operations has a backward lift when it is the end of a map
over it through which all maps over it factor uniquely.  If all transported objects satisfy a
condition and the objects that satisfy it have backward lifts, then transport is an equivalence onto
the sub-prestack of these objects.  Chains have backward lifts along a part with the nodes of the
whole, and at points that are disjoint for the clusters of the whole along a part with its labels
and steps.

## Main definitions and results

* `SatakeTheory.DisjointAction.HasBackLift`
* `SatakeTheory.DisjointAction.isEquivalence_restrictedTransport`
* `SatakeTheory.DisjointAction.hasBackLift_module`
* `SatakeTheory.DisjointAction.hasBackLift_of_keepsSteps`
-/

universe u v

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  LanglandsStatement.FactorisationOperation LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq restrictPointsLift)

noncomputable section

namespace SatakeTheory.DisjointAction

section Transport

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B] {C : Type (u + 1)}
  [Category.{u} C]

/-- The object is the end of a map over a map of operations through which all such maps factor
uniquely. -/
def HasBackLift (p : C ⥤ B × CommAlgCat.{u} k) {ρ σ : B} (f : ρ ⟶ σ) (b : C) : Prop :=
  ∃ (a : C) (m : a ⟶ b), IsMapOver p f m ∧ ∀ (a' : C) (g : a' ⟶ b), IsMapOver p f g →
    ∃! χ : a' ⟶ a, IsMapOver p (𝟙 ρ) χ ∧ χ ≫ m = g

variable {p : C ⥤ B × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {ρ σ : B} (f : ρ ⟶ σ) {Q : ObjectProperty (operationFibre p hlift hfac σ).obj}
  {hQ : ∀ {x y : (operationFibre p hlift hfac σ).obj}, (x ⟶ y) → Q x → Q y}
  (hT : ∀ a, Q ((operationTransport p hlift hfac f).obj a))

/-- **Transport along a map of operations with backward lifts of the objects of a sub-prestack** is
an equivalence onto it over each algebra. -/
theorem isEquivalence_restrictedTransport (R : CommAlgCat.{u} k)
    (hback : ∀ b : (operationFibre p hlift hfac σ).obj, Q b → HasBackLift p f b.1) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
      (restrictPointsLift (hP := hQ) (operationTransport p hlift hfac f) hT) R)).IsEquivalence := by
  let T := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
    (operationTransport p hlift hfac f) R)
  let t := fun a : (operationFibre p hlift hfac ρ).p.Fiber R => transportHom p hlift f a.1
  have ht : ∀ a, IsMapOver p f (t a) := fun a => isMapOver_transportHom hlift f a.1
  have spec : ∀ {a b} (φ : a ⟶ b), t a ≫ (T.map φ).1.1 = φ.1.1 ≫ t b := fun φ =>
    (existsUnique_transportMap p hlift hfac f φ.1).choose_spec.1.2
  -- maps over the map of operations into an image come from the source
  have factor : ∀ (b : (operationFibre p hlift hfac ρ).p.Fiber R) (a' : C)
      (g : a' ⟶ (transportObj p hlift f b.1).1), IsMapOver p f g →
        ∃! φ : a' ⟶ b.1.1, IsMapOver p (𝟙 ρ) φ ∧ φ ≫ t b = g := fun b a' g hg => by
    obtain ⟨b₀, m, -, hu⟩ := hback (transportObj p hlift f b.1) (hT b.1)
    obtain ⟨χ, ⟨hχ, hχ'⟩, -⟩ := hu _ (t b) (ht b)
    obtain ⟨n, hn, hn₁, hn₂⟩ := hχ.exists_inverse hfac
    obtain ⟨ξ, ⟨hξ, hξ'⟩, huξ⟩ := hu a' g hg
    refine ⟨ξ ≫ n, ⟨(hξ.comp hn).congr (Category.comp_id _), ?_⟩, fun φ ⟨hφ, hφ'⟩ => ?_⟩
    · rw [← hχ', Category.assoc, ← Category.assoc n, hn₂, Category.id_comp, hξ']
    · rw [← huξ (φ ≫ χ) ⟨(hφ.comp hχ).congr (Category.comp_id _),
        (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) hχ').trans hφ')⟩,
        Category.assoc, hn₁, Category.comp_id]
  have : T.Faithful := ⟨fun {a b φ ψ} e => by
    refine Subtype.ext (Subtype.ext ((factor b a.1.1 (φ.1.1 ≫ t b)
      (((isMapOver_of_fiber hlift hfac φ).comp (ht b)).congr (Category.id_comp f))).unique
        ⟨isMapOver_of_fiber hlift hfac φ, rfl⟩ ⟨isMapOver_of_fiber hlift hfac ψ, ?_⟩))
    rw [← spec φ, ← spec ψ, e]⟩
  have : T.Full := ⟨fun {a b} g => by
    obtain ⟨m, ⟨hm, hm'⟩, -⟩ := factor b a.1.1 (t a ≫ g.1.1)
      (((ht a).comp (isMapOver_of_fiber hlift hfac g)).congr (Category.comp_id f))
    obtain ⟨φ, rfl⟩ := exists_fiberHom hlift hfac hm
    exact ⟨φ, Subtype.ext (Subtype.ext ((IsMapOver.existsUnique_factor hfac (g := 𝟙 σ) (ht a)
      (((isMapOver_of_fiber hlift hfac φ).comp (ht b)).congr
        ((Category.id_comp f).trans (Category.comp_id f).symm))).unique
      ⟨isMapOver_of_fiber hlift hfac _, spec φ⟩ ⟨isMapOver_of_fiber hlift hfac g, hm'.symm⟩))⟩⟩
  refine isEquivalence_restrictPointsLift _ hT R fun y hy => ?_
  obtain ⟨a, m, hm, -⟩ := hback y.1 hy
  obtain ⟨ha, hb, h, e⟩ := hm
  let A : (operationFibre p hlift hfac ρ).p.Fiber R := ⟨⟨a, ha⟩, h.trans y.2⟩
  obtain ⟨ξ, ⟨hξ, -⟩, -⟩ := IsMapOver.existsUnique_factor hfac (g := 𝟙 σ) (ht A)
    (l := m) (by rw [Category.comp_id]; exact ⟨ha, hb, h, e⟩)
  obtain ⟨n, hn, hn₁, hn₂⟩ := hξ.exists_inverse hfac
  obtain ⟨φ, hφ⟩ := exists_fiberHom hlift hfac (a := T.obj A) (b := y) hξ
  obtain ⟨ψ, hψ⟩ := exists_fiberHom hlift hfac (a := y) (b := T.obj A) hn
  refine ⟨A, ⟨⟨φ, ψ, Subtype.ext (Subtype.ext ?_), Subtype.ext (Subtype.ext ?_)⟩⟩⟩
  · exact (congrArg₂ (· ≫ ·) hφ hψ).trans hn₁
  · exact (congrArg₂ (· ≫ ·) hψ hφ).trans hn₂

/-- A map over a map of operations, from its conjugate. -/
theorem eq_of_eqToHom_conj {C : Type*} [Category* C] {x y z w : C} {o : x ⟶ y} {o' : z ⟶ w}
    {e : x = z} {e' : y = w} (h : eqToHom e.symm ≫ o ≫ eqToHom e' = o') :
    o = eqToHom e ≫ o' ≫ eqToHom e'.symm := by
  subst e e'
  simpa using h

end Transport

/-- A part in which nothing acts has the nodes of the whole when it has its labels. -/
theorem isNodeBijective_of_act_eq_none {ρ ρ' : ModuleOperation.{u}} (o : ρ ⟶ ρ')
    (h : ∀ a, ρ.hom.act a = none) (h' : ∀ a, ρ'.hom.act a = none)
    (hl : Function.Bijective (ModuleOperation.labelMap o)) : IsNodeBijective o := by
  have he : ∀ {σ : ModuleOperation.{u}} (_ : ∀ a, σ.hom.act a = none) (n : GlobalNode σ),
      n.inputs = ∅ := fun {σ} hσ n => Set.eq_empty_of_forall_notMem fun a ha => by
    have := (n.inputs_subset ha).1
    rw [hσ a] at this
    exact Bool.false_ne_true this
  refine ⟨⟨fun n m e => GlobalNode.ext ((he h' n).trans (he h' m).symm)
    (hl.1.image_injective (congrArg GlobalNode.punctured e)), fun n => ?_⟩,
    fun {n m} hnm => ⟨(Set.image_subset_image_iff hl.1).1 hnm.1, fun x hx => ?_⟩, hl⟩
  · exact ⟨⟨∅, ModuleOperation.labelMap o ⁻¹' n.punctured, Set.empty_subset _,
      fun _ _ _ h => h.elim⟩,
      GlobalNode.ext ((he h _).trans (he h n).symm) (Set.image_preimage_eq _ hl.2)⟩
  · exact absurd (by rw [he h' n, he h' m]) hx

section Chains

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- **Backward lifts of chains on the curve** along a part with the nodes of the whole. -/
theorem hasBackLift_module {ρ σ : ModuleOperation.{u + 1}} {o : ρ ⟶ σ} (ho : IsNodeBijective o)
    (y : HeckeChain χ hχ) (hy : ((HeckeChain.toBase χ hχ).obj y).1 = σ.toOperationObj) :
    HasBackLift (HeckeChain.toBase χ hχ) (ModuleOperation.toOperation.map o) y := by
  obtain ⟨A, rfl, rfl⟩ := exists_left_of_module χ hχ y σ hy
  obtain ⟨x, m, hm⟩ := exists_isStronglyCartesian_left χ hχ A ho
  exact ⟨x, m, backLift_of_isStronglyCartesian hm⟩

/-- A morphism of chains over colours that fixes the algebra lies over its map of operations. -/
theorem isMapOver_point {A B : RootedColourChain.{u, u + 1} k H X} (φ : A ⟶ B)
    (hR : A.point.chain.algebra = B.point.chain.algebra)
    (h : ((RootedChainPoint.toBase k H X).map φ.point).2 = eqToHom hR) :
    IsMapOver (RootedChainPoint.toBase k H X) (ColourOperation.toFactorisation.map φ.operation)
      φ.point :=
  ⟨A.operation_eq, B.operation_eq, hR, Prod.ext (eq_of_eqToHom_conj φ.operation_eq) h⟩

/-- **Backward lifts of chains over a colour** are those of the chains with roots on discs. -/
theorem hasBackLift_colour {τ σ : ColourOperation.{u + 1}} {f : τ ⟶ σ}
    {b : RootedChainPoint.{u, u + 1} k H X}
    (hb : b.chain.operation = ColourOperation.toFactorisation.obj σ)
    (h : HasBackLift (RootedChainPoint.toBase k H X) (ColourOperation.toFactorisation.map f) b) :
    HasBackLift (HeckeChain.toBase χ hχ) ((KeptOperation.toWhole algebraEmbedding).map f)
      (Collage.right (.inl ⟨σ, b, hb⟩)) := by
  obtain ⟨a, m, ⟨ha, _, hR, e⟩, hu⟩ := h
  let M : (⟨τ, a, ha⟩ : RootedColourChain.{u, u + 1} k H X) ⟶ ⟨σ, b, hb⟩ :=
    ⟨f, m, eqToHom_conj _ _ ha hb (congrArg Prod.fst e)⟩
  refine ⟨_, Collage.inclRight.map ((partColour k H X).map M), ⟨rfl, rfl, hR, Prod.ext
    ((Category.comp_id _).symm.trans (Category.id_comp _).symm) (congrArg Prod.snd e :)⟩, ?_⟩
  rintro (A | ⟨τ', P, hP⟩ | s) g ⟨ha', _, hR', e'⟩
  · exact ((isEmpty_colour_to_module τ A.chain.operation).false (eqToHom ha'.symm)).elim
  · obtain rfl : τ' = τ := colourOperation_eq_of_whole ha'
    have key : ∀ {A B : RootedColourChain.{u, u + 1} k H X}
        (x : (Collage.right (Sum.inl A) : HeckeChain χ hχ) ⟶ Collage.right (Sum.inl B)),
        ∃ m : A ⟶ B, Collage.inclRight.map ((partColour k H X).map m) = x := by
      intro A B x
      change (Sum.inl A : PartChain k H X) ⟶ Sum.inl B at x
      cases x with
      | inl _ _ m => exact ⟨m, rfl⟩
    obtain ⟨g', rfl⟩ := key g
    have hop : g'.operation = f := (congrArg Prod.fst e').trans
      ((Category.id_comp _).trans (Category.comp_id _))
    obtain ⟨ξ, ⟨⟨_, _, hξR, hξ⟩, hξm⟩, huξ⟩ := hu P g'.point
      ((isMapOver_point g' hR' (congrArg Prod.snd e' :)).congr (congrArg _ hop))
    let Ξ : (⟨τ', P, hP⟩ : RootedColourChain.{u, u + 1} k H X) ⟶ ⟨τ', a, ha⟩ :=
      ⟨𝟙 τ', ξ, eqToHom_conj _ _ hP ha ((congrArg Prod.fst hξ).trans (by
        rw [ColourOperation.toFactorisation.map_id]
        rfl))⟩
    refine ⟨Collage.inclRight.map ((partColour k H X).map Ξ), ⟨⟨rfl, rfl, hξR, Prod.ext
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm) (congrArg Prod.snd hξ :)⟩, ?_⟩,
      ?_⟩
    · exact congrArg (fun h => Collage.inclRight.map ((partColour k H X).map h))
        (RootedColourChain.Hom.ext' (f := Ξ ≫ M) (g := g') ((Category.id_comp f).trans hop.symm)
          hξm)
    · rintro ζ ⟨⟨_, _, _, hζ⟩, hζm⟩
      obtain ⟨ζ, rfl⟩ := key ζ
      have hζo : ζ.operation = 𝟙 τ' := (congrArg Prod.fst hζ).trans
        ((Category.id_comp _).trans (Category.comp_id _))
      have hm : ζ ≫ M = g' := congrArg ULift.down hζm
      exact congrArg (fun h => Collage.inclRight.map ((partColour k H X).map h))
        (RootedColourChain.Hom.ext' (f := ζ) (g := Ξ) hζo (huξ ζ.point
          ⟨(isMapOver_point ζ hξR (congrArg Prod.snd hζ :)).congr ((congrArg _ hζo).trans
            (ColourOperation.toFactorisation.map_id τ')), congrArg RootedColourChain.Hom.point hm⟩))
  · exact ((isEmpty_colour_to_scalar τ s.1).false (eqToHom ha'.symm)).elim

/-- A chain over an operation with a colour as output is one on discs with roots. -/
theorem exists_right_of_colour (y : HeckeChain χ hχ) (σ : ColourOperation.{u + 1})
    (h : ((HeckeChain.toBase χ hχ).obj y).1 = σ.whole) :
    ∃ (b : RootedChainPoint.{u, u + 1} k H X)
      (hb : b.chain.operation = ColourOperation.toFactorisation.obj σ),
      y = Collage.right (.inl ⟨σ, b, hb⟩) := by
  obtain A | ⟨τ, b, hb⟩ | s := y
  · exact ((isEmpty_colour_to_module σ A.chain.operation).false (eqToHom h.symm)).elim
  · obtain rfl : τ = σ := colourOperation_eq_of_whole h
    exact ⟨b, hb, rfl⟩
  · exact ((isEmpty_colour_to_scalar σ s.1).false (eqToHom h.symm)).elim

/-- The labels of a chain are those of its operation. -/
theorem exists_label_eq {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (B : ColourChain.{u, u + 1} X G) (l : Label B.chain.operation) :
    ∃ i, B.label i = l ∧ ∀ {ρ : FactorisationOperation.{u + 1}}
      (g : ρ ⟶ ColourOperation.toFactorisation.obj B.operation),
      labelMap (g ≫ eqToHom B.operation_eq.symm) l = labelMap g i := by
  obtain ⟨τ, c, e⟩ := B
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := c
  dsimp only at e
  subst e
  exact ⟨l, rfl, fun g => congrArg (labelMap · l) (Category.comp_id g)⟩

end Chains

section Reductive

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- **Backward lifts at a colour** along a part with the labels and steps of the whole, at points
that are disjoint for the clusters of the whole. -/
theorem hasBackLift_of_keepsSteps (hH : HopfAlgebra.IsReductive k H) {τ σ : ColourOperation.{u + 1}}
    {f : τ ⟶ σ} (hf : KeepsSteps (ColourOperation.toFactorisation.map f))
    {b : RootedChainPoint.{u, u + 1} k H X}
    (hb : b.chain.operation = ColourOperation.toFactorisation.obj σ)
    (hd : ∀ i j, ¬ (colour (ColourOperation.toFactorisation.obj τ)).cluster
        (labelMap (ColourOperation.toFactorisation.map f) i)
        (labelMap (ColourOperation.toFactorisation.map f) j) →
      LiesOffGraphs (fun _ : PUnit.{1} => (b.chain.points
          (ColourChain.label ⟨σ, b.chain, hb⟩ i)).left) (𝟙 _)
        (b.chain.points (ColourChain.label ⟨σ, b.chain, hb⟩ j)).left) :
    HasBackLift (HeckeChain.toBase χ hχ) ((KeptOperation.toWhole algebraEmbedding).map f)
      (Collage.right (.inl ⟨σ, b, hb⟩)) := by
  refine hasBackLift_colour χ hχ hb
    (hf.exists_backLift (invertible_runDet_chainPoint hH)
      (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
      (fun P {_ _ _} h => RunMul.exists_bijective_runCompositeMap hH P h)
      (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
        isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h')
      (fun P {_ _ _ _ _ _} h₁₂ h h₂₃ h' {_ _ _ _ _ _} =>
        RunMul.isRunComposite_assoc hH P h₁₂ h h₂₃ h')
      (fun P {_ _ _} h h' {_ _ _} => RunMul.isRunComposite_swap P hH h h') b hb fun i j h => ?_)
  obtain ⟨i, rfl, hi⟩ := exists_label_eq ⟨σ, b.chain, hb⟩ i
  obtain ⟨j, rfl, hj⟩ := exists_label_eq ⟨σ, b.chain, hb⟩ j
  exact hd i j (by rwa [hi, hj] at h)

end Reductive

end SatakeTheory.DisjointAction

end
