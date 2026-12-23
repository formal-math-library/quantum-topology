import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepStarts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ActedDiscs

/-!
# The discs of a family of chains

Chains on the curve restrict to discs over every map from their operation to an operation of
colours, and maps of chains give maps of the discs, as soon as the operations match.

## Main results

* `SatakeTheory.MainEquivalence.exists_discMaps`: the discs of a family of chains.
* `SatakeTheory.MainEquivalence.exists_discHom`: maps of chains give maps of discs.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry ClassicalLanglands SSet
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.Tori
  SatakeTheory.ModuleFibre LanglandsStatement.HeckeActionOperad SatakeTheory.CoarseFunctor
open SatakeTheory.LocalHecke (localFibre)

namespace SatakeTheory.MainEquivalence

section General

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B] {C : Type (u + 1)}
  [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {D : Type*} [Category* D] {F G K : D ⥤ C} {ρ σ τ : B} {f : ρ ⟶ σ} {g : σ ⟶ τ}

include hfac in
/-- **Natural maps over a composite factor** through natural maps over its first map. -/
theorem exists_natural_factor (hG : G ⋙ p ⋙ CategoryTheory.Prod.fst _ _ = (Functor.const D).obj σ)
    (hK : K ⋙ p ⋙ CategoryTheory.Prod.fst _ _ = (Functor.const D).obj τ) {m : F ⟶ G}
    (hm : ∀ d, IsMapOver p f (m.app d)) {l : F ⟶ K} (hl : ∀ d, IsMapOver p (f ≫ g) (l.app d)) :
    ∃ n : G ⟶ K, (∀ d, IsMapOver p g (n.app d)) ∧ m ≫ n = l := by
  choose χ hχ _ using fun d => (hm d).existsUnique_factor hfac (hl d)
  refine ⟨⟨χ, fun d d' φ => ?_⟩, fun d => (hχ d).1, NatTrans.ext (funext fun d => (hχ d).2)⟩
  have hc : m.app d ≫ G.map φ ≫ χ d' = m.app d ≫ χ d ≫ K.map φ := by
    rw [← m.naturality_assoc, (hχ d').2, l.naturality, reassoc_of% (hχ d).2]
  refine hom_eq_of_comp_eq hfac (m.app d) (Prod.ext ?_ ?_) hc
  · obtain ⟨_, _, _, e₁⟩ := (hχ d').1
    obtain ⟨_, _, _, e₂⟩ := (hχ d).1
    have h₁ := CategoryTheory.Functor.congr_hom hG φ
    have h₂ := CategoryTheory.Functor.congr_hom hK φ
    dsimp at h₁ h₂
    rw [p.map_comp, p.map_comp, prod_comp_fst, prod_comp_fst, congrArg Prod.fst e₁,
      congrArg Prod.fst e₂, h₁, h₂]
    simp
  · obtain ⟨_, _, e, he⟩ := hm d
    have h := congrArg (fun w => (p.map w).2) hc
    simp only [p.map_comp, prod_comp_snd, congrArg Prod.snd he] at h
    rw [p.map_comp, p.map_comp]
    simpa using (cancel_epi (eqToHom e)).1 h

end General

section Discs

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- Chains with roots over an operation of colours, as chains over colours. -/
@[reducible] def overColour (κ : ColourOperation.{u + 1}) :
    (localFibre hL (ColourOperation.toFactorisation.obj κ)).obj ⥤
      RootedColourChain.{u, u + 1} k H X where
  obj a := ⟨κ, a.1, a.2⟩
  map φ := colourHom φ
  map_id _ := RootedColourChain.Hom.ext' rfl rfl
  map_comp _ _ := RootedColourChain.Hom.ext' (Category.id_comp _).symm rfl

variable {hL} {D : Type*} [Category* D]

/-- Maps that restrict chains on the curve to discs. -/
abbrev DiscMaps (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
    (A : D ⥤ RootedGlobalChain.{u, u + 1} L) (B : D ⥤ RootedColourChain.{u, u + 1} k H X) :=
  A ⋙ Collage.inclLeft (P := partMaps χ hχ) ⟶ B ⋙ colourChainInclusion χ hχ

/-- The chains of a family over an operation. -/
abbrev chainFamily {ρ : ModuleOperation.{u + 1}} {Z : ClassicalPrestack k}
    (W : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory) :
    Z.obj ⥤ RootedGlobalChain.{u, u + 1} L :=
  W.toFunctor ⋙ Functor.Fiber.fiberInclusion

variable (hL) in
include hG in
/-- **A family of chains restricts to discs** along every map to an operation of colours. -/
theorem exists_discMaps {ρ : ModuleOperation.{u + 1}} {Z : ClassicalPrestack k}
    (W : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory)
    {κ : ColourOperation.{u + 1}} (t : ModuleOperation.toOperation.obj ρ ⟶ κ.whole) :
    ∃ (K : Z.toBasedCategory ⥤ᵇ
        (localFibre hL (ColourOperation.toFactorisation.obj κ)).toBasedCategory)
      (w : DiscMaps χ hχ (chainFamily W) (K.toFunctor ⋙ overColour hL κ)),
      ∀ z, IsMapOver (HeckeChain.toBase χ hχ) t (w.app z) := by
  obtain ⟨K, hK⟩ := Hecke.exists_colourLift (hR := exists_isHomLift_of_leftFibrations hL)
    (hR' := existsUnique_factor_of_leftFibrations hL) (τ := κ)
    ((W.comp (chainInclusion hG ρ)).comp (operationTransport (HeckeChain.toBase χ hχ)
      (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG) t))
  obtain ⟨m, hm, hn⟩ := ((NatOver.transport (W.comp (chainInclusion hG ρ)) t).comp hK.symm).congr
    (Category.comp_id _)
  exact ⟨K, ⟨m, fun _ _ φ => hn φ⟩, hm⟩

/-- Maps of chains on the curve over a map of operations, among all chains. -/
theorem isMapOver_inclLeft {ρ σ : ModuleOperation.{u + 1}} {o : ρ ⟶ σ}
    {a b : RootedGlobalChain.{u, u + 1} L} {m : a ⟶ b} (h : IsMapOver (rootedCurveBase L) o m) :
    IsMapOver (HeckeChain.toBase χ hχ) (ModuleOperation.toOperation.map o)
      ((Collage.inclLeft (P := partMaps χ hχ)).map m) := by
  obtain ⟨ha, hb, hab, e⟩ := h
  refine ⟨congrArg ModuleOperation.toOperation.obj ha, congrArg ModuleOperation.toOperation.obj hb,
    hab, Prod.ext ((congrArg ModuleOperation.toOperation.map (congrArg Prod.fst e)).trans ?_)
      (congrArg Prod.snd e)⟩
  exact (ModuleOperation.toOperation.map_comp _ _).trans (congrArg₂ (· ≫ ·) (eqToHom_map _ ha)
    ((ModuleOperation.toOperation.map_comp _ _).trans (congrArg (_ ≫ ·) (eqToHom_map _ hb.symm))))

/-- Maps of chains over colours over a map of operations, as maps of chains with roots. -/
theorem isMapOver_point {κ κ' : ColourOperation.{u + 1}} {g : κ ⟶ κ'}
    {a b : RootedColourChain.{u, u + 1} k H X} {m : a ⟶ b}
    (h : IsMapOver (HeckeChain.toBase χ hχ) ((KeptOperation.toWhole algebraEmbedding).map g)
      ((colourChainInclusion χ hχ).map m)) :
    IsMapOver (RootedChainPoint.toBase k H X) (ColourOperation.toFactorisation.map g) m.point := by
  obtain ⟨ha, hb, hab, e⟩ := h
  obtain rfl : a.operation = κ := colourOperation_eq_of_whole ha
  obtain rfl : b.operation = κ' := colourOperation_eq_of_whole hb
  have hg : m.operation = g := (congrArg Prod.fst e).trans
    ((Category.id_comp _).trans (Category.comp_id _))
  exact ⟨a.operation_eq, b.operation_eq, hab, Prod.ext (eq_eqToHom_conj a.operation_eq
    b.operation_eq (m.operation_eq.trans (congrArg ColourOperation.toFactorisation.map hg)))
      (congrArg Prod.snd e :)⟩

include hG in
/-- **Maps of chains on the curve give maps of their discs.** -/
theorem exists_discHom {ρ ρ' : ModuleOperation.{u + 1}} {κ κ' : ColourOperation.{u + 1}}
    {A A' : D ⥤ RootedGlobalChain.{u, u + 1} L} {B B' : D ⥤ RootedColourChain.{u, u + 1} k H X}
    (hB : B ⋙ RootedColourChain.toOperation k H X = (Functor.const D).obj κ)
    (hB' : B' ⋙ RootedColourChain.toOperation k H X = (Functor.const D).obj κ')
    {w : DiscMaps χ hχ A B} {t : ModuleOperation.toOperation.obj ρ ⟶ κ.whole}
    (hw : ∀ d, IsMapOver (HeckeChain.toBase χ hχ) t (w.app d)) {w' : DiscMaps χ hχ A' B'}
    {t' : ModuleOperation.toOperation.obj ρ' ⟶ κ'.whole}
    (hw' : ∀ d, IsMapOver (HeckeChain.toBase χ hχ) t' (w'.app d)) {m : A ⟶ A'} {o : ρ ⟶ ρ'}
    (hm : ∀ d, IsMapOver (rootedCurveBase L) o (m.app d)) (g : κ ⟶ κ')
    (e : t ≫ (KeptOperation.toWhole algebraEmbedding).map g =
      ModuleOperation.toOperation.map o ≫ t') :
    ∃ n : B ⟶ B', (∀ d, IsMapOver (RootedChainPoint.toBase k H X)
        (ColourOperation.toFactorisation.map g) (n.app d).point) ∧
      w ≫ Functor.whiskerRight n (colourChainInclusion χ hχ) =
        Functor.whiskerRight m Collage.inclLeft ≫ w' := by
  obtain ⟨n, hn, hn'⟩ := exists_natural_factor (p := HeckeChain.toBase χ hχ)
    (existsUnique_factor_of_leftFibrations hG) (g := (KeptOperation.toWhole algebraEmbedding).map g)
    (congrArg (· ⋙ KeptOperation.toWhole algebraEmbedding) hB)
    (congrArg (· ⋙ KeptOperation.toWhole algebraEmbedding) hB') hw
    (l := Functor.whiskerRight m Collage.inclLeft ≫ w')
    fun d => ((isMapOver_inclLeft (hm d)).comp (hw' d)).congr e.symm
  obtain ⟨n, rfl⟩ :=
    ((Functor.whiskeringRight D _ _).obj (colourChainInclusion χ hχ)).map_surjective n
  exact ⟨n, fun d => isMapOver_point (hn d), hn'⟩

end Discs

end SatakeTheory.MainEquivalence
