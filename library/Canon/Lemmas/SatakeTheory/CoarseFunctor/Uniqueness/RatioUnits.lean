import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine
import Canon.Lemmas.LanglandsSpectral.HK.Segal.RatioMaps
import Canon.Lemmas.SatakeTheory.HeckeAssembly.RatioSquares

/-!
# The unit between two identifications of the ratios of a line

Two families that identify the ratios of the values of a line with the relative determinants of
the runs differ at each run by a unit of the algebra, which is natural in the chains.

## Main results

* `SatakeTheory.CoarseFunctor.existsUnique_ratio_eq_smul`: the unit at a run.
* `SatakeTheory.CoarseFunctor.ratio_eq_smul_of_square`: it is natural.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral

namespace SatakeTheory.CoarseFunctor

section Modules

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S} {M N : Type u} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module S N] [Module.Invertible R M] [Module.Invertible S N]

/-- Two semilinear maps of invertible modules with spanning images differ by a unit. -/
theorem existsUnique_unit_smul_eq {φ φ' : M →ₛₗ[σ] N} (h : Submodule.span S (Set.range φ) = ⊤)
    (h' : Submodule.span S (Set.range φ') = ⊤) : ∃! u : Sˣ, ∀ x, φ' x = u • φ x := by
  obtain ⟨f, hf, -⟩ := existsUnique_transfer h φ' LinearMap.id
  obtain ⟨g, hg, -⟩ := existsUnique_transfer h' φ LinearMap.id
  obtain ⟨a, ha⟩ := (Module.Invertible.toModuleEnd_bijective S N).2 f
  obtain ⟨b, hb⟩ := (Module.Invertible.toModuleEnd_bijective S N).2 g
  have ha' : ∀ x, φ' x = a • φ x := fun x => (hf x).symm.trans (DFunLike.congr_fun ha (φ x)).symm
  have hb' : ∀ x, φ x = b • φ' x := fun x => (hg x).symm.trans (DFunLike.congr_fun hb (φ' x)).symm
  have key : ∀ c d : S, (∀ x, c • φ x = d • φ x) → c = d := fun c d e =>
    (Module.Invertible.toModuleEnd_bijective S N).1 (LinearMap.ext_on h fun _ ⟨x, hx⟩ => hx ▸ e x)
  have hba : b * a = 1 := key _ _ fun x => by rw [mul_smul, ← ha', ← hb', one_smul]
  refine ⟨⟨a, b, (mul_comm a b).trans hba, hba⟩, ha', fun u hu => Units.ext (key _ _ fun x => ?_)⟩
  exact (hu x).symm.trans (ha' x)

end Modules

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ χ' : RatioFamily.{u, w} L} (hχ : IsDetRatio χ)
  (hχ' : IsDetRatio χ') {A A' : GlobalChain.{u, w} X (hopfGroup k H)}
  {B B' : ColourChain.{u, w} X (hopfGroup k H)}

include hH hχ hχ' in
/-- Two identifications of the ratios of a line differ by a unit at each run. -/
theorem existsUnique_ratio_eq_smul (f : CrossChain A B) (D : RootSet B.chain.operation) :
    ∃! u : (B.chain.algebra)ˣ,
      ∀ a : f.LineRatio L D.before D.after rfl rfl, χ' f D a = u • χ f D a := by
  have := invertible_runDet_chainPoint hH B.chain D
  have : Module.Invertible A.algebra (f.LineRatio L D.before D.after rfl rfl) :=
    have : Module.Invertible A.algebra (f.cutLine L D.before rfl) :=
      L.invertible (f.cutPoint D.before rfl)
    have : Module.Invertible A.algebra (f.cutLine L D.after rfl) :=
      L.invertible (f.cutPoint D.after rfl)
    invertible_linearMap
  exact existsUnique_unit_smul_eq (hχ.span_range f D) (hχ'.span_range f D)

include hH hχ hχ' in
/-- These units are natural in both chains. -/
theorem ratio_eq_smul_of_square {f : CrossChain A B} {f' : CrossChain A' B'} {a : A ⟶ A'}
    {h : B ⟶ B'} (e : f.postcomp h = f'.precomp a) {D : RootSet B.chain.operation}
    {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
    {u : (B.chain.algebra)ˣ}
    (hu : ∀ z : f.LineRatio L D.before D.after rfl rfl, χ' f D z = u • χ f D z)
    (z : f'.LineRatio L D'.before D'.after rfl rfl) :
    χ' f' D' z =
      (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom (u : B.chain.algebra) • χ f' D' z := by
  obtain ⟨p, -, hp⟩ := LanglandsTheory.exists_runPushMap hH (ColourChain.Hom.chain h) hD
  have hle {n : ChainNode B.chain.operation} {n' : ChainNode B'.chain.operation}
      (hn : n ≤ n'.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h)))
      (hs : n'.support.Nonempty) : f.operation.lift (B.node n) ≤
        (f'.operation.lift (B'.node n')).lift (GlobalChain.Hom.operation a) :=
    ((f.operation.lift_mono (B.node_mono hn) (B.node_support_nonempty (hs.image _))).trans
      ((f.operation.lift_postcomp (ColourChain.Hom.operation h) (B'.node n')).trans
        (congrArg f.operation.lift (ColourChain.node_lift h n').symm)).ge).trans
      ((congrArg (fun g => CrossMap.lift g (B'.node n')) (congrArg CrossChain.operation e)).trans
        (f'.operation.lift_precomp (GlobalChain.Hom.operation a) (B'.node n'))).le
  have h₀ : (f.cut D.before rfl).1 ≤ (f'.cut D'.before rfl).1.lift (GlobalChain.Hom.operation a) :=
    hle hD.before_le_lift D'.labels_nonempty
  have h₁ : (f.cut D.after rfl).1 ≤ (f'.cut D'.after rfl).1.lift (GlobalChain.Hom.operation a) :=
    hle hD.after_le_lift D'.labels_nonempty
  have : Module.Invertible A.algebra (f.cutLine L D.before rfl) :=
    L.invertible (f.cutPoint D.before rfl)
  have : Module.Invertible A'.algebra (f'.cutLine L D'.before rfl) :=
    L.invertible (f'.cutPoint D'.before rfl)
  let l₀ := HeckeAssembly.lineRatioMap L f f' a (n := D.before) (hn := rfl) (n' := D'.before)
    (hn' := rfl) h₀
  let l₁ := HeckeAssembly.lineRatioMap L f f' a (n := D.after) (hn := rfl) (n' := D'.after)
    (hn' := rfl) h₁
  have s₀ : Submodule.span A'.algebra (Set.range l₀) = ⊤ :=
    L.span_range_map (GlobalChain.cutMap a h₀)
  have s₁ : Submodule.span A'.algebra (Set.range l₁) = ⊤ :=
    L.span_range_map (GlobalChain.cutMap a h₁)
  let t := transfer s₀ l₁
  have ht : Submodule.span A'.algebra (Set.range t) = ⊤ := span_range_transfer s₀ s₁
  have hc (w : f.LineRatio L D.before D.after rfl rfl) :
      L.Carries (GlobalChain.cutMap a h₀) (GlobalChain.cutMap a h₁) w (t w) :=
    fun x => transfer_apply s₀ l₁ w x
  have key : χ' f' D' = (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom (u : B.chain.algebra) •
      χ f' D' := by
    refine LinearMap.ext_on ht ?_
    rintro _ ⟨w, rfl⟩
    have e₁ := (hp _ _).1 ((HeckeAssembly.isRunPushed_ratio_iff hχ e hD (hc w) _).2 rfl)
    have e₂ := (hp _ _).1 ((HeckeAssembly.isRunPushed_ratio_iff hχ' e hD (hc w) _).2 rfl)
    rw [e₂, hu, LinearMap.smul_apply, e₁]
    exact p.map_smulₛₗ _ _
  exact DFunLike.congr_fun key z

end SatakeTheory.CoarseFunctor
