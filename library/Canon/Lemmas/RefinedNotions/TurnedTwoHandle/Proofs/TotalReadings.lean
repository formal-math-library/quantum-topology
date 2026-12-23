/-
The hat complex of all generators of a diagram, read in those of pairs of handlebodies.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.TotalComplex
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.DiagramPairs

/-!
# The complex of all generators and the pairs of handlebodies

The structures whose generators have the label of one pair of handlebodies make up a part of the
hat complex of all generators of a diagram.  This part is the complex of the pair.

## Main definition

* `RefinedNotions.totalPart`: the part of the chains in the generators with the label of a pair.

## Main results

* `RefinedNotions.mem_pairTuples_iff`: the generators with the label of a pair.
* `RefinedNotions.inclusion_comp_totalPart`, `RefinedNotions.inclusion_comp_totalPart_eq_zero`: the
  complexes of the single structures.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis Bruschlinsky
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open FloerAnalysis.Isotopy (IsDiagramFamily isDiagramFamily_lower isDiagramFamily_upper withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions

variable {X : BasedThreeManifold} {s t : X.SpinClass} {F : BasedSurface} {E : PointedDiagram}
  {e : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k} {P : BodyPair F}

/-- **A structure with a generator that has the label** of a pair has this pair. -/
theorem isDiagramPair_of_hasLabel {D : AnalyticDiagram X.orientation}
    {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hd : F.IsReadOn D.basepoint d)
    (hl : P.lower.IsReadBy d D.lower) (hu : P.upper.IsReadBy d D.upper) {κ : H1 F}
    (hκ : P.label = chernLabel P.lower P.upper κ) {x : D.Generator} (hx : x ∈ D.spinGenerators t)
    (h : HasLabel (pullback (d.toHomeomorph : C(D.Surface, F)) κ) D.lower D.upper D.basepoint
      x.1) : IsDiagramPair t D d P := by
  have hg : 0 < D.genus := by
    obtain ⟨a, ha, -⟩ := hl
    have := ha.pos
    omega
  obtain ⟨P', h'⟩ := exists_isDiagramPair (s := t) hg hd ⟨x, hx⟩
  obtain ⟨κ', hκ', hx'⟩ := h'.exists_label
  have e₁ := hl.unique h'.lower
  have e₂ := hu.unique h'.upper
  obtain rfl : P = P' := BodyPair.ext e₁ e₂ (by
    rw [hκ, hκ', ← e₁, ← e₂]
    exact chernLabel_eq_of_hasLabel hl hu h (hx' x hx))
  exact h'

variable {n : FloerVertex X .hat s} {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}

section Labels

variable {a b : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hab : CurveFamily.Crosses a b} (hk : E.k = 1)
  (hw : IsDiagramMarking (withCircles ha hb hab) n.diagram (e.trans d.symm))
  {x : n.diagram.Generator} {y : (withCircles ha hb hab).Generator}
  (hy : Carries (e.trans d.symm) y.1 x.1)
include hk hw hy

/-- Labels of generators are read on another surface. -/
theorem hasLabel_iff (κ : H1 F) :
    HasLabel (pullback (d.toHomeomorph : C(n.diagram.Surface, F)) κ) n.diagram.lower n.diagram.upper
        n.diagram.basepoint x.1 ↔
      HasLabel (pullback (e.toHomeomorph : C(E.Surface, F)) κ) a b (E.w m) y.1 := by
  set D := AnalyticBridge.pointed n.diagram hw.genus_pos
  set ψ := e.trans d.symm
  have hb' : ψ (E.w m) = D.w (0 : Fin 1) := hw.basepoint m
  have e₁ : pullback (ψ.toHomeomorph : C(E.Surface, D.Surface))
      (pullback (d.toHomeomorph : C(D.Surface, F)) κ) =
        pullback (e.toHomeomorph : C(E.Surface, F)) κ := by
    rw [← pullback_comp]
    exact congrArg (pullback · κ) (ContinuousMap.ext fun x => d.apply_symm_apply _)
  have e₂ : pullback (ψ.symm.toHomeomorph : C(D.Surface, E.Surface))
      (pullback (e.toHomeomorph : C(E.Surface, F)) κ) =
        pullback (d.toHomeomorph : C(D.Surface, F)) κ := by
    rw [← pullback_comp]
    exact congrArg (pullback · κ) (ContinuousMap.ext fun x => e.apply_symm_apply _)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact HasLabel.of_carried (D := D) (Φ := ψ.symm) (m := (0 : Fin 1))
      (MOV.isOrientationPreservingOn_symm hw.orientation) rfl hk
      (ψ.toEquiv.symm_apply_eq.2 hb'.symm) (isDiagramFamily_lower D) (isDiagramFamily_upper D)
      D.crosses ha hb (range_range_symm_comp ψ.toEquiv hw.lower)
      (range_range_symm_comp ψ.toEquiv hw.upper) x.2 (Carries.symm (h := ψ.toHomeomorph) hy)
      (e₂.symm ▸ h)
  · exact HasLabel.of_carried (E := D) (Φ := ψ) (m' := (0 : Fin 1)) hw.orientation hk rfl hb' ha hb
      hab (isDiagramFamily_lower D) (isDiagramFamily_upper D) hw.lower hw.upper y.2 hy (e₁.symm ▸ h)

/-- **The generators with the label of a pair** are those of the structures with this pair. -/
theorem mem_pairTuples_iff (h : IsDiagramPair s n.diagram d P)
    (hx : x ∈ n.diagram.spinGenerators t) :
    y.1 ∈ pairTuples e m P a b ↔ IsDiagramPair t n.diagram d P :=
  ⟨fun ⟨_, hκ, h'⟩ => isDiagramPair_of_hasLabel h.isReadOn h.lower h.upper hκ hx
      ((hasLabel_iff hk hw hy _).2 h'), fun h' =>
    let ⟨κ, hκ, hx'⟩ := h'.exists_label
    ⟨κ, hκ, (hasLabel_iff hk hw hy _).1 (hx' x hx)⟩⟩

end Labels

variable {w : PairVertex e m .hat P}

/-- A diagram is read in a vertex of its pair with its circles and its path. -/
theorem isReadVertex_of_marking (hk : E.k = 1) (h : IsDiagramPair s n.diagram d P)
    (hw : IsDiagramMarking (withCircles w.isLower w.isUpper w.crosses) n.diagram (e.trans d.symm))
    (hJ : ∃ k : w.surface.Carrier ≃ₜ n.diagram.Surface,
      (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k.symm) ∧
        (∀ p, k (w.surface.map p) = e.trans d.symm p) ∧ IntertwinesPaths k w.path.2.1 n.path) :
    IsReadVertex n (e.trans d.symm) w where
  marking := hw
  path := hJ
  mem x y hy := by
    have hx := (hw.exists_generatorEquiv.choose_spec x.1 _).2 rfl
    rw [(Carries.symm (h := (e.trans d.symm).toHomeomorph) hy).unique
      (Carries.symm (h := (e.trans d.symm).toHomeomorph) hx)]
    exact (mem_pairTuples_iff hk hw hx h x.2).2 h

section Part

variable (hk : E.k = 1) (h : IsDiagramPair s n.diagram d P)
  (hw : IsReadVertex n (e.trans d.symm) w)

/-- The generators of a diagram with the label of a pair. -/
def labelled (y : {y : (withCircles w.isLower w.isUpper w.crosses).Generator |
    y.1 ∈ pairTuples e m P w.lower w.upper}) : ↥(univ : Set n.diagram.Generator) :=
  ⟨hw.marking.exists_generatorEquiv.choose.symm y.1, trivial⟩

/-- They are read on the surface of the pair. -/
theorem carries_labelled (y) : Carries (e.trans d.symm) y.1.1 (labelled hw y).1.1 :=
  (hw.marking.exists_generatorEquiv.choose_spec _ _).2 (Equiv.apply_symm_apply _ _).symm

/-- Different tuples are different generators. -/
theorem injective_labelled : Injective (labelled hw) := fun _ _ h =>
  Subtype.ext ((Equiv.injective _) (congrArg Subtype.val h))

include hk h in
/-- The generators with the label of a pair are those of the structures with this pair. -/
theorem mem_range_labelled_iff {x : ↥(univ : Set n.diagram.Generator)}
    (hx : x.1 ∈ n.diagram.spinGenerators t) :
    x ∈ range (labelled hw) ↔ IsDiagramPair t n.diagram d P := by
  refine ⟨?_, fun h' => ?_⟩
  · rintro ⟨y, rfl⟩
    exact (mem_pairTuples_iff hk hw.marking (carries_labelled hw y) h hx).1 y.2
  · have hy := (hw.marking.exists_generatorEquiv.choose_spec x.1 _).2 rfl
    exact ⟨⟨_, (mem_pairTuples_iff hk hw.marking hy h hx).2 h'⟩,
      Subtype.ext (Equiv.symm_apply_apply _ _)⟩

/-- The numbers of discs are those between tuples of the pair. -/
theorem levelCount_labelled (y y') (i : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
        n.diagram.basepoint n.path (labelled hw y).1.1 (labelled hw y').1.1 i =
      markedCount (D := withCircles w.isLower w.isUpper w.crosses) m _ w.surface w.path.2.1 y y'
        i := by
  obtain ⟨π, ρ, hπ, hρ⟩ := hw.marking.exists_equiv_circles
  obtain ⟨k, hk, hmap, hJ⟩ := hw.path
  have hψ : ⇑(e.trans d.symm) = k ∘ w.surface.map := funext fun p => (hmap p).symm
  have hc : ∀ y, Carries k (markedGenerator (withCircles w.isLower w.isUpper w.crosses) w.surface
      y.1).1 (labelled hw y).1.1 := fun y => by
    obtain ⟨p, σ, hp, hx⟩ := carries_labelled hw y
    exact ⟨w.surface.map ∘ p, σ, (SymFamily.symmetricMap_mk w.surface.map p).symm.trans
      (congrArg _ hp), (congrArg (fun φ => SymmetricProductSpace.mk (φ ∘ p ∘ σ)) hψ).symm.trans hx⟩
  have hr : ∀ c : Circle → E.Surface, range (e.trans d.symm ∘ c) = k '' range (w.surface.map ∘ c) :=
    fun c => by rw [hψ, comp_assoc, range_comp]
  rw [← hw.marking.basepoint m, ← hmap]
  exact levelCount_of_carries hw.marking.points_eq hk.1 hk.2 hJ (τ := π) (ρ := ρ)
    (fun i => (hπ i).trans (hr _)) (fun i => (hρ i).trans (hr _))
    (hc y) (hc y') _ i

include hk h in
/-- The complex of the pair is a part of that of all generators. -/
theorem isEquivariantChainMap_labelled :
    IsEquivariantChainMap w.complex.variableMap w.complex.differential (totalComplex n).variableMap
        (totalComplex n).differential (chainsOn (ZMod 2) Flavour.hat.levels (labelled hw)) ∧
      IsEquivariantChainMap (totalComplex n).variableMap (totalComplex n).differential
        w.complex.variableMap w.complex.differential
        (partOn (ZMod 2) Flavour.hat.levels (injective_labelled hw)) := by
  refine isEquivariantChainMap_of_part (L := Flavour.hat.levels)
    (c := markedCount (D := withCircles w.isLower w.isUpper w.crosses) m _ w.surface w.path.2.1)
    (c' := fun x y : ↥(univ : Set n.diagram.Generator) => levelCount SymmetricProductSpace.mk
      (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1.1 y.1.1)
    (injective_labelled hw) (levelCount_labelled hw) fun y z hz i => ?_
  obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators n.diagram (labelled hw y).1
  obtain ⟨t', ht', -⟩ := SpinClass.existsUnique_mem_spinGenerators n.diagram z.1
  have hne : t ≠ t' := by
    rintro rfl
    exact hz ((mem_range_labelled_iff hk h hw ht').2
      ((mem_range_labelled_iff hk h hw ht).1 (mem_range_self y)))
  exact ⟨levelCount_eq_zero ht ht' hne i, levelCount_eq_zero ht' ht hne.symm i⟩

/-- **The part of the chains** in the generators with the label of a pair. -/
def totalPart : totalComplex n ⟶ w.complex :=
  VariableComplex.homMk (C := totalComplex n) (C' := w.complex) _
    (isEquivariantChainMap_labelled hk h hw).2

include hk hw in
/-- The other structures with this pair are read in the same vertex. -/
theorem isReadVertex_withClass (ht : n.diagram.IsAdmissibleFor .hat t)
    (h' : IsDiagramPair t n.diagram d P) : IsReadVertex (withClass n ht) (e.trans d.symm) w :=
  isReadVertex_of_marking (n := withClass n ht) hk h' hw.marking hw.path

/-- Equal maps have one morphism. -/
theorem homMk_congr {C C' : VariableComplex.{0, 0} (ZMod 2)}
    {φ φ' : C.carrier →ₗ[ZMod 2] C'.carrier} (e : φ = φ') (h h') :
    VariableComplex.homMk φ h = VariableComplex.homMk φ' h' := by
  subst e
  rfl

/-- **The complex of a structure with this pair** in the part with the label. -/
theorem inclusion_comp_totalPart (ht : n.diagram.IsAdmissibleFor .hat t)
    (h' : IsDiagramPair t n.diagram d P) :
    inclusion (withClass n ht) ≫ (totalPart hk h hw : totalComplex n ⟶ w.complex) =
      (isReadVertex_withClass hk hw ht h').hom hk := by
  have hw' := isReadVertex_withClass hk hw ht h'
  refine (VariableComplex.homMk_comp (C := vertexComplex (withClass n ht)) (C' := totalComplex n)
    (C'' := w.complex) _ _).trans (homMk_congr (C := vertexComplex (withClass n ht))
      (C' := w.complex) ?_ _ _)
  exact partOn_comp_chainsOn_of_forall (injective_labelled hw) (κ := hw'.member) fun x =>
    Subtype.ext (Subtype.ext ((carries_labelled hw _).unique (hw'.carries_iff.2 rfl)))

/-- **Structures with this pair** are parts of the part with the label. -/
theorem exists_totalPart_comp (ht : n.diagram.IsAdmissibleFor .hat t)
    (h' : IsDiagramPair t n.diagram d P) :
    ∃ r, totalPart hk h hw ≫ r = projection (withClass n ht) := by
  refine ⟨VariableComplex.homMk (C := w.complex) (C' := totalComplex n) _
    (isEquivariantChainMap_labelled hk h hw).1 ≫ projection (withClass n ht), ?_⟩
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ projection (withClass n ht))
    (VariableComplex.homMk_comp (C := totalComplex n) (C' := w.complex) (C'' := totalComplex n) _
      _)).trans ((VariableComplex.homMk_comp (C := totalComplex n) (C' := totalComplex n)
        (C'' := vertexComplex (withClass n ht)) _ _).trans (homMk_congr (C := totalComplex n)
          (C' := vertexComplex (withClass n ht)) ?_ _ _)))
  refine partOn_comp_chainsOn_comp_partOn _ (injective_member (withClass n ht)) ?_
  rintro _ ⟨x, rfl⟩
  exact (mem_range_labelled_iff hk h hw x.2).2 h'

/-- **Structures with other pairs** have no generators with the label. -/
theorem inclusion_comp_totalPart_eq_zero (ht : n.diagram.IsAdmissibleFor .hat t)
    (h' : ¬ IsDiagramPair t n.diagram d P) :
    inclusion (withClass n ht) ≫ (totalPart hk h hw : totalComplex n ⟶ w.complex) = 0 := by
  refine (VariableComplex.homMk_comp (C := vertexComplex (withClass n ht)) (C' := totalComplex n)
    (C'' := w.complex) _ _).trans (homMk_congr (C := vertexComplex (withClass n ht))
      (C' := w.complex) ?_ _ .zero)
  exact partOn_comp_chainsOn_eq_zero _ fun x y e =>
    h' ((mem_range_labelled_iff hk h hw x.2).1 ⟨y, e.symm⟩)

end Part

end RefinedNotions

end
