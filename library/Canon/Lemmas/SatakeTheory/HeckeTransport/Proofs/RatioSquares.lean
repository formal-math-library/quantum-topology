import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.RatioIso

/-!
# The ratio isomorphism in squares of chains

An isomorphism on the Hecke stack multiplies with the ratio of a determinant line at a chain on the
curve exactly when it does at an isomorphic one.

## Main definitions

* `SatakeTheory.HeckeTransport.IsRatioAt`

## Main results

* `SatakeTheory.HeckeTransport.isRatioAt_iff`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
open LanglandsTheory.Hecke DerivedGeometry
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence
open LanglandsStatement.FactorisationOperation (Label labelMap)
open scoped TensorProduct

namespace SatakeTheory.HeckeTransport

section Values

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (L : StackLine (bunStack X (hopfGroup k H))) {A A' : GlobalChain.{u, u + 1} X (hopfGroup k H)}
  (g : A ⟶ A') {d : GlobalCut A.operation} {d₁ : GlobalCut A'.operation}
  (ed : d.1 ≤ d₁.1.lift (GlobalChain.Hom.operation g))

/-- The map of the values of a line at cuts of chains. -/
def cutValueMap : cutValue A L d →ₛₗ[(GlobalChain.Hom.map g).hom.toRingHom] cutValue A' L d₁ where
  toFun := L.map (GlobalChain.cutMap g ed)
  map_add' := map_add _
  map_smul' r x := L.map_smul (GlobalChain.cutMap g ed) r x

theorem bijective_cutValueMap [IsIso (GlobalChain.Hom.map g)] :
    Function.Bijective (cutValueMap L g ed) := by
  have : Module.Invertible A.algebra (cutValue A L d) := L.invertible (A.cutBundle d.1 d.2)
  have : Module.Invertible A'.algebra (cutValue A' L d₁) := L.invertible (A'.cutBundle d₁.1 d₁.2)
  exact LanglandsSpectral.bijective_of_span_range
    (ConcreteCategory.bijective_of_isIso (GlobalChain.Hom.map g)) _
    (L.span_range_map (GlobalChain.cutMap g ed))

variable {c : GlobalCut A.operation} {c₁ : GlobalCut A'.operation}
  (ec : c.1 ≤ c₁.1.lift (GlobalChain.Hom.operation g))

/-- Maps of values along a map of chains. -/
theorem exists_carried (v : cutValue A L d →ₗ[A.algebra] cutValue A L c) :
    ∃ v' : cutValue A' L d₁ →ₗ[A'.algebra] cutValue A' L c₁,
      L.Carries (GlobalChain.cutMap g ed) (GlobalChain.cutMap g ec) v v' := by
  have : Module.Invertible A.algebra (cutValue A L d) := L.invertible (A.cutBundle d.1 d.2)
  have : Module.Invertible A'.algebra (cutValue A' L d₁) := L.invertible (A'.cutBundle d₁.1 d₁.2)
  obtain ⟨v', hv, -⟩ := existsUnique_transfer (φ := cutValueMap L g ed)
    (L.span_range_map (GlobalChain.cutMap g ed)) (cutValueMap L g ec) v
  exact ⟨v', hv⟩

/-- They come from the first chain when the map is over an isomorphism. -/
theorem exists_carries [IsIso (GlobalChain.Hom.map g)]
    (v' : cutValue A' L d₁ →ₗ[A'.algebra] cutValue A' L c₁) :
    ∃ v : cutValue A L d →ₗ[A.algebra] cutValue A L c,
      L.Carries (GlobalChain.cutMap g ed) (GlobalChain.cutMap g ec) v v' := by
  obtain ⟨v, hv⟩ := exists_linearMap_of_semilinear (cutValueMap L g ec)
    (bijective_cutValueMap L g ec) (v'.comp (cutValueMap L g ed))
  exact ⟨v, fun x => (hv x).symm⟩

end Values

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {n : ℕ}
  {A A' : GlobalChain.{u, u + 1} X (hopfGroup k H)}
  {B B' : ColourChain.{u, u + 1} X (hopfGroup k H)} {d c : GlobalCut A.operation}
  {N : GlobalNode A.operation} {l : ULift.{u} (Fin (n + 1)) → Fin A.operation.tgt.size}
  {hd : d.1 ≤ N} {hc : c.1 ≤ N} {hl : N.punctured ⊆ Set.range l} {D : RootSet B.chain.operation}
  {j : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj B.operation)} {f : CrossChain A B}
  {hj : Set.range (fun i => B.label (j i)) = D.labels}

set_option backward.isDefEq.lazyProjDelta false in
variable (hd hc hl) in
/-- An isomorphism on the Hecke stack as a product of values of a line at a cut with elements of the
relative determinant. -/
def stepProduct (φ : HeckeLineIso hH L n) (x : cutValue A L d) (t : stepDet hd hc hl) :
    cutValue A L c :=
  φ.app (chainPoint hd hc hl)
    ((show L.module ((heckeSource X (hopfGroup k H) _).obj (chainPoint hd hc hl)) from x) ⊗ₜ
      (show (localHeckeLine hH X (Fin (n + 1))).module
        (heckeRestriction.obj (chainPoint hd hc hl)) from t))

variable (χ hd hc hl f hj) in
/-- At one chain on the curve, an isomorphism multiplies with the ratio on a disc. -/
structure IsRatioAt (φ : HeckeLineIso hH L n) (hu : IsUnder f.operation D j d c N l) : Prop where
  stepProduct_eq (v : cutValue A L d →ₗ[A.algebra] cutValue A L c) (t : stepDet hd hc hl)
    (h : IsStepRatio hd hc hl hH χ f hj (Subtype.ext hu.before) (Subtype.ext hu.after) v t)
    (x : cutValue A L d) : stepProduct hH hd hc hl φ x t = v x

variable {d₁ c₁ : GlobalCut A'.operation} {N₁ : GlobalNode A'.operation}
  {l₁ : ULift.{u} (Fin (n + 1)) → Fin A'.operation.tgt.size} {hd₁ : d₁.1 ≤ N₁} {hc₁ : c₁.1 ≤ N₁}
  {hl₁ : N₁.punctured ⊆ Set.range l₁}

set_option backward.isDefEq.lazyProjDelta false in
/-- It commutes with the maps of values along a map of chains. -/
theorem stepProduct_cutValueMap (φ : HeckeLineIso hH L n) (g : A ⟶ A')
    (ed : d.1 ≤ d₁.1.lift (GlobalChain.Hom.operation g))
    (ec : c.1 ≤ c₁.1.lift (GlobalChain.Hom.operation g))
    (eN : N ≤ N₁.lift (GlobalChain.Hom.operation g))
    (el : ∀ i, l i = ModuleOperation.labelMap (GlobalChain.Hom.operation g) (l₁ i))
    (x : cutValue A L d) (t : stepDet hd hc hl) {t' : stepDet hd₁ hc₁ hl₁}
    (ht : LocalHeckePoint.detMap hH
      (HeckePoint.toLocalMap (chainPointMap g hd hc hl hd₁ hc₁ hl₁ ed ec eN el)) t = t') :
    stepProduct hH hd₁ hc₁ hl₁ φ (cutValueMap L g ed x) t' =
      cutValueMap L g ec (stepProduct hH hd hc hl φ x t) := by
  subst ht
  exact φ.naturality (chainPointMap g hd hc hl hd₁ hc₁ hl₁ ed ec eN el)
    ((show L.module ((heckeSource X (hopfGroup k H) _).obj (chainPoint hd hc hl)) from x) ⊗ₜ
      (show (localHeckeLine hH X (Fin (n + 1))).module
        (heckeRestriction.obj (chainPoint hd hc hl)) from t))

/-- A product with the ratio at a chain is one at an isomorphic chain. -/
theorem stepProduct_eq_iff (φ : HeckeLineIso hH L n) (g : A ⟶ A') [IsIso (GlobalChain.Hom.map g)]
    (ed : d.1 ≤ d₁.1.lift (GlobalChain.Hom.operation g))
    (ec : c.1 ≤ c₁.1.lift (GlobalChain.Hom.operation g))
    (eN : N ≤ N₁.lift (GlobalChain.Hom.operation g))
    (el : ∀ i, l i = ModuleOperation.labelMap (GlobalChain.Hom.operation g) (l₁ i))
    {t : stepDet hd hc hl} {t' : stepDet hd₁ hc₁ hl₁} (ht : LocalHeckePoint.detMap hH
      (HeckePoint.toLocalMap (chainPointMap g hd hc hl hd₁ hc₁ hl₁ ed ec eN el)) t = t')
    {v : cutValue A L d →ₗ[A.algebra] cutValue A L c}
    {v' : cutValue A' L d₁ →ₗ[A'.algebra] cutValue A' L c₁}
    (hv : L.Carries (GlobalChain.cutMap g ed) (GlobalChain.cutMap g ec) v v') :
    (∀ x, stepProduct hH hd hc hl φ x t = v x) ↔
      ∀ x, stepProduct hH hd₁ hc₁ hl₁ φ x t' = v' x := by
  have key (x) := stepProduct_cutValueMap hH φ g ed ec eN el x t ht
  refine ⟨fun H x' => ?_, fun H x => (bijective_cutValueMap L g ec).1
    ((key x).symm.trans ((H _).trans (hv x)))⟩
  obtain ⟨x, rfl⟩ := (bijective_cutValueMap L g ed).2 x'
  exact (key x).trans ((congrArg (cutValueMap L g ec) (H x)).trans (hv x).symm)

variable {D' : RootSet B'.chain.operation}
  {j' : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj B'.operation)}
  {f' : CrossChain A' B'} {hj' : Set.range (fun i => B'.label (j' i)) = D'.labels}

/-- The part of the curve off a run restricts to that off the run in a part. -/
theorem offPoints_le_lift {ρ ρ' : FactorisationOperation.{u + 1}} {p : ρ ⟶ ρ'} {E : RootSet ρ}
    {E' : RootSet ρ'} (h : RootSet.IsComap p E E') :
    E.after.offPoints E.labels ≤ (E'.after.offPoints E'.labels).lift p := by
  have hl := LanglandsSpectral.labels_eq_image h
  refine ⟨hl.ge, fun j hj _ => hl.le hj, fun a ha j hj hn => ?_⟩
  obtain ⟨_, h', -⟩ := h.after_le_lift.2.2 a ha j hj hn
  exact h'.elim

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- Nodes on the curve under a square of chains. -/
theorem lift_node_le {g : A ⟶ A'} {h : B ⟶ B'} (e : f.postcomp h = f'.precomp g)
    {m : ChainNode B.chain.operation} {m' : ChainNode B'.chain.operation}
    (hm : m ≤ m'.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h)))
    (hs : m'.support.Nonempty) : f.operation.lift (B.node m) ≤
      (f'.operation.lift (B'.node m')).lift (GlobalChain.Hom.operation g) :=
  ((f.operation.lift_mono (B.node_mono hm) (B.node_support_nonempty (hs.image _))).trans
    ((f.operation.lift_postcomp (ColourChain.Hom.operation h) (B'.node m')).trans
      (congrArg f.operation.lift (ColourChain.node_lift h m').symm)).ge).trans
    ((congrArg (fun o => CrossMap.lift o (B'.node m')) (congrArg CrossChain.operation e)).trans
      (f'.operation.lift_precomp (GlobalChain.Hom.operation g) (B'.node m'))).le

/-- **An isomorphism multiplies with the ratio at a chain** when it does at an isomorphic one. -/
theorem isRatioAt_iff (hχ : IsDetRatio χ) {φ : HeckeLineIso hH L n} [IsIso f.map] [IsIso f'.map]
    {g : A ⟶ A'} [IsIso (GlobalChain.Hom.map g)] {h : B ⟶ B'}
    (hu : IsUnder f.operation D j d c N l) (hu' : IsUnder f'.operation D' j' d₁ c₁ N₁ l₁)
    (e : f.postcomp h = f'.precomp g)
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
    (ej : ∀ i, labelMap (ColourOperation.toFactorisation.map (ColourChain.Hom.operation h)) (j' i) =
      j i) :
    IsRatioAt hH χ hd hc hl f hj φ hu ↔ IsRatioAt hH χ hd₁ hc₁ hl₁ f' hj' φ hu' := by
  have ed : d.1 ≤ d₁.1.lift (GlobalChain.Hom.operation g) := by
    rw [← hu.before, ← hu'.before]
    exact lift_node_le e hD.before_le_lift D'.labels_nonempty
  have ec : c.1 ≤ c₁.1.lift (GlobalChain.Hom.operation g) := by
    rw [← hu.after, ← hu'.after]
    exact lift_node_le e hD.after_le_lift D'.labels_nonempty
  have eN : N ≤ N₁.lift (GlobalChain.Hom.operation g) := hu.le_off.trans
    ((lift_node_le e (offPoints_le_lift hD) D'.labels_nonempty).trans
      (GlobalNode.lift_monotone _ hu'.off_le))
  have el (i) : l i = ModuleOperation.labelMap (GlobalChain.Hom.operation g) (l₁ i) := by
    refine (hu.label i.down).symm.trans (Eq.trans ?_ (congrArg _ (hu'.label i.down)))
    rw [← ej, ← f.operation.labelMap_postcomp, ← f'.operation.labelMap_precomp]
    exact congrArg (fun o => CrossMap.labelMap o (j' i.down)) (congrArg CrossChain.operation e)
  have ej' (i) : B.label (j i) =
      labelMap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) (B'.label (j' i)) :=
    (congrArg B.label (ej i).symm).trans (ColourChain.label_map h (j' i))
  refine ⟨fun H => ⟨fun v' t' hr => ?_⟩, fun H => ⟨fun v t hr => ?_⟩⟩
  · obtain ⟨v, hv⟩ := exists_carries L g ed ec v'
    obtain ⟨θ, -, hθ⟩ := exists_stepRatio hH (χ := χ) (hd := hd) (hc := hc) (hl := hl) (hj := hj) hu
    have h₁ := (hθ v (θ v)).2 rfl
    exact (stepProduct_eq_iff hH φ g ed ec eN el
      (h₁.detMap_eq hH hχ hr e hD ej' ed ec eN el hv) hv).1 (H.stepProduct_eq v _ h₁)
  · obtain ⟨v', hv⟩ := exists_carried L g ed ec v
    obtain ⟨θ, -, hθ⟩ := exists_stepRatio hH (χ := χ) (hd := hd₁) (hc := hc₁) (hl := hl₁)
      (hj := hj') hu'
    have h₁ := (hθ v' (θ v')).2 rfl
    exact (stepProduct_eq_iff hH φ g ed ec eN el
      (hr.detMap_eq hH hχ h₁ e hD ej' ed ec eN el hv) hv).2 (H.stepProduct_eq v' _ h₁)

section Chains

variable {φ : HeckeLineIso hH L n} {ρ : ModuleOperation.{u + 1}}
  {l : ULift.{u} (Fin (n + 1)) → Fin ρ.tgt.size} {τ : ColourOperation.{u + 1}} {o : CrossMap ρ τ}
  {j₀ : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj τ)}

set_option backward.isDefEq.lazyProjDelta false in
/-- Multiplication with the ratio on all chains over an operation. -/
theorem isRatioIso_iff (h : IsStep l) : IsRatioIso hH χ φ h o j₀ ↔
    ∀ (a : (curveFibre X (hopfGroup k H) ρ).obj) (B : ColourChain.{u, u + 1} X (hopfGroup k H))
      (_ : B.operation = τ) (f : CrossChain a.1 B) (_ : IsIso f.map) (_ : HEq f.operation o)
      (D : RootSet B.chain.operation)
      (j : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj B.operation)) (_ : HEq j j₀)
      (hj : Set.range (fun i => B.label (j i)) = D.labels)
      (hu : IsUnder f.operation D j (cutAt a (GlobalCut.start ρ)) (cutAt a (finish ρ))
        (nodeAt a (HeckeKernel.offNode l)) fun i => labelAt a (l i)),
      IsRatioAt hH χ (cutAt_le_nodeAt a (start_le_offNode l))
        (cutAt_le_nodeAt a h.finish_le_offNode) (nodeAt_punctured_subset a subset_rfl) f hj φ hu :=
  ⟨fun H a B hB f hf ho D j hj₀ hj hu => ⟨H a B hB f hf ho D j hj₀ hj hu⟩,
    fun H a B hB f hf ho D j hj₀ hj hu => (H a B hB f hf ho D j hj₀ hj hu).1⟩

end Chains

end SatakeTheory.HeckeTransport

end
