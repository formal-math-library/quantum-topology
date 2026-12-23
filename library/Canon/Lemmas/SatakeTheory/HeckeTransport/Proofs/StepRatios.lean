import Canon.Lemmas.LanglandsSpectral.HK.Segal.RatioMaps
import Canon.Lemmas.SatakeTheory.HeckeAssembly.RatioSquares
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.StepRuns
import Canon.Lemmas.SatakeTheory.HeckeTransport.RunDeterminant

/-!
# Ratios of a determinant line as relative determinants of modifications

The ratio of a map of the values of a determinant line at two bundles of a chain on the curve, in
the relative determinant of their modification on the disc.  It is natural in squares of maps of
chains on the curve and on discs.

## Main definitions

* `SatakeTheory.HeckeTransport.IsStepRatio`

## Main results

* `SatakeTheory.HeckeTransport.detMap_stepRun`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands
open LanglandsStatement LanglandsStatement.CrossRuns SatakeTheory.HeckeKernel
open LanglandsStatement.FactorisationOperation (Label labelMap)

namespace SatakeTheory.HeckeTransport

set_option backward.isDefEq.lazyProjDelta false

section Semilinear

variable {R S P Q N : Type*} [CommRing R] [CommRing S] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q] [AddCommGroup N] [Module S N]

/-- A semilinear map whose image spans is surjective along a surjective map of rings. -/
theorem surjective_of_span_range {σ : R →+* S} (hσ : Function.Surjective σ) (φ : P →ₛₗ[σ] N)
    (hφ : Submodule.span S (Set.range φ) = ⊤) : Function.Surjective φ := by
  have : RingHomSurjective σ := ⟨hσ⟩
  refine LinearMap.range_eq_top.1 ?_
  rw [← Submodule.span_eq (LinearMap.range φ)]
  exact hφ

/-- A semilinear map factors through a bijective one along the same map of rings. -/
theorem exists_linearMap_of_semilinear {σ : R →+* S} (G : Q →ₛₗ[σ] N) (hG : Function.Bijective G)
    (K : P →ₛₗ[σ] N) : ∃ θ : P →ₗ[R] Q, ∀ p, G (θ p) = K p := by
  choose t ht using hG.2
  exact ⟨{ toFun := fun p => t (K p)
           map_add' := fun p q => hG.1 (by rw [ht, map_add, map_add, ht, ht])
           map_smul' := fun r p => hG.1 (by
             rw [ht, RingHom.id_apply, map_smulₛₗ, map_smulₛₗ, ht]) }, fun p => ht _⟩

end Semilinear

section Values

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A : GlobalChain.{u, u + 1} X (hopfGroup k H)} {B : ColourChain.{u, u + 1} X (hopfGroup k H)}
  {L : StackLine (bunStack X (hopfGroup k H))}

variable (L A) in
/-- The value of a line at a bundle of a chain on the curve. -/
def cutValue (d : GlobalCut A.operation) : ModuleCat.{u} A.algebra :=
  L.module (A.cutBundle d.1 d.2)

/-- The maps between the values of a line at the cuts under a run, as ratios. -/
def toRatio {d c : GlobalCut A.operation} {f : CrossChain A B} {n m : ChainNode B.chain.operation}
    {hn : n.punctured = ∅} {hm : m.punctured = ∅} (hb : f.cut n hn = d) (ha : f.cut m hm = c)
    (v : cutValue A L d →ₗ[A.algebra] cutValue A L c) : f.LineRatio L n m hn hm := by
  subst hb ha
  exact v

end Values

section Ratio

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type} [Fintype ι]
  {A A' : GlobalChain.{u, u + 1} X (hopfGroup k H)}
  {B B' : ColourChain.{u, u + 1} X (hopfGroup k H)}
  {d c : GlobalCut A.operation} {N : GlobalNode A.operation}
  {l : ULift.{u} ι → Fin A.operation.tgt.size} {hd : d.1 ≤ N} {hc : c.1 ≤ N}
  {hl : N.punctured ⊆ Set.range l} (hH : HopfAlgebra.IsReductive k H)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {D : RootSet B.chain.operation}
  {j : ι → Label (ColourOperation.toFactorisation.obj B.operation)} {f : CrossChain A B}
  {hj : Set.range (fun i => B.label (j i)) = D.labels}

variable (χ hd hc hl f hj) in
/-- A map of the values of a line at two cuts has a given relative determinant on the disc. -/
structure IsStepRatio (hb : f.cut D.before rfl = d) (ha : f.cut D.after rfl = c)
    (v : cutValue A L d →ₗ[A.algebra] cutValue A L c)
    (t : (HeckePoint.toLocal (chainPoint hd hc hl)).relativeDet) : Prop where
  exists_run : ∃ m, IsStepRun hd hc hl f hj m ∧
    LocalHeckePoint.detMap hH m t = pointDet hH B.chain D hj (χ f D (toRatio hb ha v))

variable {D' : RootSet B'.chain.operation} {f' : CrossChain A' B'} {g : A ⟶ A'} {h : B ⟶ B'}
  {d₁ c₁ : GlobalCut A'.operation} {N₁ : GlobalNode A'.operation}
  {l₁ : ULift.{u} ι → Fin A'.operation.tgt.size}
  {j' : ι → Label (ColourOperation.toFactorisation.obj B'.operation)}
  {hd₁ : d₁.1 ≤ N₁} {hc₁ : c₁.1 ≤ N₁} {hl₁ : N₁.punctured ⊆ Set.range l₁}
  {hj' : Set.range (fun i => B'.label (j' i)) = D'.labels}

/-- **The relative determinants of ratios are natural** in squares of maps of chains. -/
theorem detMap_stepRun (hχ : IsDetRatio χ) {hb : f.cut D.before rfl = d}
    {ha : f.cut D.after rfl = c} {v : cutValue A L d →ₗ[A.algebra] cutValue A L c}
    {t : (HeckePoint.toLocal (chainPoint hd hc hl)).relativeDet}
    {m : LocalHeckePoint.Hom (HeckePoint.toLocal (chainPoint hd hc hl))
      (B.chain.runPoint D (fun i => B.label (j i)) hj)}
    {m' : LocalHeckePoint.Hom (HeckePoint.toLocal (chainPoint hd₁ hc₁ hl₁))
      (B'.chain.runPoint D' (fun i => B'.label (j' i)) hj')}
    (hm : IsStepRun hd hc hl f hj m) (hm' : IsStepRun hd₁ hc₁ hl₁ f' hj' m')
    (H : LocalHeckePoint.detMap hH m t = pointDet hH B.chain D hj (χ f D (toRatio hb ha v)))
    (e : f.postcomp h = f'.precomp g)
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
    (ej : ∀ i, B.label (j i) =
      labelMap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) (B'.label (j' i)))
    (ed : d.1 ≤ d₁.1.lift (GlobalChain.Hom.operation g))
    (ec : c.1 ≤ c₁.1.lift (GlobalChain.Hom.operation g))
    (eN : N ≤ N₁.lift (GlobalChain.Hom.operation g))
    (el : ∀ i, l i = ModuleOperation.labelMap (GlobalChain.Hom.operation g) (l₁ i))
    {hb' : f'.cut D'.before rfl = d₁} {ha' : f'.cut D'.after rfl = c₁}
    {v' : cutValue A' L d₁ →ₗ[A'.algebra] cutValue A' L c₁}
    (hv : L.Carries (GlobalChain.cutMap g ed) (GlobalChain.cutMap g ec) v v') :
    LocalHeckePoint.detMap hH m' (LocalHeckePoint.detMap hH
        (HeckePoint.toLocalMap (chainPointMap g hd hc hl hd₁ hc₁ hl₁ ed ec eN el)) t) =
      pointDet hH B'.chain D' hj' (χ f' D' (toRatio hb' ha' v')) := by
  subst hb ha hb' ha'
  have h₁ := hm.comp_eq hm' e hD ej ed ec eN el le_rfl le_rfl
  have h₂ := detMap_pointDet hH hj (ColourChain.Hom.chain h) hj' hD ej
    ((HeckeAssembly.isRunPushed_ratio_iff hχ e hD hv _).2 rfl)
  exact (LocalHeckePoint.detMap_comp hH _ m' t).symm.trans
    ((congrArg (fun n => LocalHeckePoint.detMap hH n t) h₁).trans
      ((LocalHeckePoint.detMap_comp hH m _ t).trans
        ((congrArg (LocalHeckePoint.detMap hH _) H).trans h₂)))

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
theorem IsStepRun.eq {m m' : LocalHeckePoint.Hom (HeckePoint.toLocal (chainPoint hd hc hl))
      (B.chain.runPoint D (fun i => B.label (j i)) hj)}
    (h : IsStepRun hd hc hl f hj m) (h' : IsStepRun hd hc hl f hj m')
    (h₀ : d.1 ≤ f.operation.lift (B.node D.before)) : m = m' :=
  hom_ext_source (h.map.trans h'.map.symm) (localFst_ext (h.map.trans h'.map.symm)
    (chainFst hd hc hl) ((h.source h₀).trans (h'.source h₀).symm))

theorem bijective_detMap {P Q : LocalHeckePoint X (hopfGroup k H) ι} (m : LocalHeckePoint.Hom P Q)
    [IsIso m.map] : Function.Bijective (LocalHeckePoint.detMap hH m) := by
  have := LocalHeckePoint.invertible_relativeDet hH P
  have := LocalHeckePoint.invertible_relativeDet hH Q
  exact LanglandsSpectral.bijective_of_span_range (ConcreteCategory.bijective_of_isIso m.map) _
    (LocalHeckePoint.span_range_detMap hH m)

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- Ratios as maps between equal values. -/
theorem toRatio_add_smul (hb : f.cut D.before rfl = d) (ha : f.cut D.after rfl = c) (r : A.algebra)
    (v w : cutValue A L d →ₗ[A.algebra] cutValue A L c) :
    toRatio hb ha (r • v + w) = r • toRatio hb ha v + toRatio hb ha w := by
  subst hb ha
  rfl

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
theorem toRatio_surjective (hb : f.cut D.before rfl = d) (ha : f.cut D.after rfl = c) :
    Function.Surjective (toRatio (L := L) hb ha) := by
  subst hb ha
  exact fun v => ⟨v, rfl⟩

variable (hd hc hl) in
/-- The relative determinant of two bundles of a chain on the curve. -/
def stepDet : ModuleCat.{u} A.algebra :=
  (HeckePoint.toLocal (chainPoint hd hc hl)).relativeDet

/-- **Ratios have unique relative determinants.** -/
theorem exists_stepRatio [IsIso f.map] (hu : IsUnder f.operation D j d c N l) :
    ∃ θ : (cutValue A L d →ₗ[A.algebra] cutValue A L c) →ₗ[A.algebra] stepDet hd hc hl,
      Submodule.span A.algebra (Set.range θ) = ⊤ ∧ ∀ v t, IsStepRatio hd hc hl hH χ f hj
        (Subtype.ext hu.before) (Subtype.ext hu.after) v t ↔ t = θ v := by
  obtain ⟨m, hm⟩ := exists_isStepRun (hd := hd) (hc := hc) (hl := hl) f hj hu
  have hi : IsIso f.map := inferInstance
  have : IsIso m.map := by
    rw [hm.map]
    exact hi
  let R := (B.chain.runPoint D (fun i => B.label (j i)) hj).relativeDet
  let G : stepDet hd hc hl →ₛₗ[f.map.hom.toRingHom] R :=
    { toFun := LocalHeckePoint.detMap hH m
      map_add' := map_add _
      map_smul' := fun r x => ((LocalHeckePoint.detMap hH m).map_smulₛₗ r x).trans
        (congrArg (fun g => (g.hom r) • LocalHeckePoint.detMap hH m x) hm.map) }
  have hG : Function.Bijective G := bijective_detMap hH m
  let K₀ (v : cutValue A L d →ₗ[A.algebra] cutValue A L c) : R :=
    pointDet hH B.chain D hj (χ f D (toRatio (Subtype.ext hu.before) (Subtype.ext hu.after) v))
  have hK (r : A.algebra) (v w) : K₀ (r • v + w) = f.map.hom.toRingHom r • K₀ v + K₀ w := by
    have h₁ := congrArg (fun v => pointDet hH B.chain D hj (χ f D v))
      (toRatio_add_smul (Subtype.ext hu.before) (Subtype.ext hu.after) r v w)
    refine h₁.trans ?_
    dsimp only
    rw [map_add, map_add, map_smulₛₗ]
    exact congrArg (· + _) ((pointDet hH B.chain D hj).map_smulₛₗ _ _)
  have hK₀ : K₀ 0 = 0 := by
    have := hK 1 0 0
    rwa [smul_zero, add_zero, map_one, one_smul, left_eq_add] at this
  let K : (cutValue A L d →ₗ[A.algebra] cutValue A L c) →ₛₗ[f.map.hom.toRingHom] R :=
    { toFun := K₀
      map_add' := fun v w => by
        have := hK 1 v w
        rwa [one_smul, map_one, one_smul] at this
      map_smul' := fun r v => by
        have := hK r v 0
        rwa [add_zero, hK₀, add_zero] at this }
  have hs : Function.Surjective K := by
    have h₁ : Function.Surjective (pointDet hH B.chain D hj) :=
      surjective_of_span_range Function.surjective_id _ (span_range_pointDet hH B.chain D hj)
    have h₂ : Function.Surjective (χ f D) :=
      surjective_of_span_range (ConcreteCategory.bijective_of_isIso f.map).2 _ (χ.span_range f D)
    exact h₁.comp (h₂.comp (toRatio_surjective _ _))
  obtain ⟨θ, hθ⟩ := exists_linearMap_of_semilinear G hG K
  refine ⟨θ, Submodule.eq_top_iff'.2 fun t => Submodule.subset_span ?_, fun v t => ⟨?_, ?_⟩⟩
  · obtain ⟨v, hv⟩ := hs (G t)
    exact ⟨v, hG.1 ((hθ v).trans hv)⟩
  · rintro ⟨⟨m', hm', h⟩⟩
    obtain rfl := hm'.eq hm hu.before.ge
    exact hG.1 (h.trans (hθ v).symm)
  · rintro rfl
    exact ⟨⟨m, hm, hθ v⟩⟩

theorem detMap_eq_of_stepRun (hχ : IsDetRatio χ) [hi : IsIso f'.map] {hb : f.cut D.before rfl = d}
    {ha : f.cut D.after rfl = c} {v : cutValue A L d →ₗ[A.algebra] cutValue A L c}
    {t : (HeckePoint.toLocal (chainPoint hd hc hl)).relativeDet}
    {m : LocalHeckePoint.Hom (HeckePoint.toLocal (chainPoint hd hc hl))
      (B.chain.runPoint D (fun i => B.label (j i)) hj)}
    {m' : LocalHeckePoint.Hom (HeckePoint.toLocal (chainPoint hd₁ hc₁ hl₁))
      (B'.chain.runPoint D' (fun i => B'.label (j' i)) hj')}
    (hm : IsStepRun hd hc hl f hj m) (hm' : IsStepRun hd₁ hc₁ hl₁ f' hj' m')
    (H : LocalHeckePoint.detMap hH m t = pointDet hH B.chain D hj (χ f D (toRatio hb ha v)))
    {hb' : f'.cut D'.before rfl = d₁}
    {ha' : f'.cut D'.after rfl = c₁} {v' : cutValue A' L d₁ →ₗ[A'.algebra] cutValue A' L c₁}
    {t' : (HeckePoint.toLocal (chainPoint hd₁ hc₁ hl₁)).relativeDet}
    (H' : LocalHeckePoint.detMap hH m' t' =
      pointDet hH B'.chain D' hj' (χ f' D' (toRatio hb' ha' v'))) (e : f.postcomp h = f'.precomp g)
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
    (ej : ∀ i, B.label (j i) =
      labelMap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) (B'.label (j' i)))
    (ed : d.1 ≤ d₁.1.lift (GlobalChain.Hom.operation g))
    (ec : c.1 ≤ c₁.1.lift (GlobalChain.Hom.operation g))
    (eN : N ≤ N₁.lift (GlobalChain.Hom.operation g))
    (el : ∀ i, l i = ModuleOperation.labelMap (GlobalChain.Hom.operation g) (l₁ i))
    (hv : L.Carries (GlobalChain.cutMap g ed) (GlobalChain.cutMap g ec) v v') :
    LocalHeckePoint.detMap hH
      (HeckePoint.toLocalMap (chainPointMap g hd hc hl hd₁ hc₁ hl₁ ed ec eN el)) t = t' := by
  have : IsIso m'.map := by
    rw [hm'.map]
    exact hi
  exact (bijective_detMap hH m').1
    ((detMap_stepRun (hb' := hb') (ha' := ha') hH hχ hm hm' H e hD ej ed ec eN el hv).trans
      H'.symm)

/-- **The relative determinants of ratios are natural** in squares of maps of chains. -/
theorem IsStepRatio.detMap_eq (hχ : IsDetRatio χ) [hi : IsIso f'.map] {hb : f.cut D.before rfl = d}
    {ha : f.cut D.after rfl = c} {v : cutValue A L d →ₗ[A.algebra] cutValue A L c}
    {t : (HeckePoint.toLocal (chainPoint hd hc hl)).relativeDet}
    (H : IsStepRatio hd hc hl hH χ f hj hb ha v t) {hb' : f'.cut D'.before rfl = d₁}
    {ha' : f'.cut D'.after rfl = c₁} {v' : cutValue A' L d₁ →ₗ[A'.algebra] cutValue A' L c₁}
    {t' : (HeckePoint.toLocal (chainPoint hd₁ hc₁ hl₁)).relativeDet}
    (H' : IsStepRatio hd₁ hc₁ hl₁ hH χ f' hj' hb' ha' v' t') (e : f.postcomp h = f'.precomp g)
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
    (ej : ∀ i, B.label (j i) =
      labelMap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) (B'.label (j' i)))
    (ed : d.1 ≤ d₁.1.lift (GlobalChain.Hom.operation g))
    (ec : c.1 ≤ c₁.1.lift (GlobalChain.Hom.operation g))
    (eN : N ≤ N₁.lift (GlobalChain.Hom.operation g))
    (el : ∀ i, l i = ModuleOperation.labelMap (GlobalChain.Hom.operation g) (l₁ i))
    (hv : L.Carries (GlobalChain.cutMap g ed) (GlobalChain.cutMap g ec) v v') :
    LocalHeckePoint.detMap hH
      (HeckePoint.toLocalMap (chainPointMap g hd hc hl hd₁ hc₁ hl₁ ed ec eN el)) t = t' := by
  obtain ⟨m, hm, h₁⟩ := H.exists_run
  obtain ⟨m', hm', h₂⟩ := H'.exists_run
  exact detMap_eq_of_stepRun hH hχ hm hm' h₁ h₂ e hD ej ed ec eN el hv

end Ratio

end SatakeTheory.HeckeTransport

end
