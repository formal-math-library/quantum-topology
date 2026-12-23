import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.Tangle.Higher.LittleDisks.DiskFunctors
import Canon.Lemmas.Tangle.Higher.LittleDisks.DiskMonoid
import Canon.Lemmas.Tangle.Higher.LittleDisks.HeadDiagram
import Canon.Lemmas.Tangle.Higher.LittleDisks.Proofs.PlacementColours
import Canon.Lemmas.Tangle.Higher.LittleDisks.Proofs.ReducedValue
import Canon.Lemmas.Tangle.Higher.Proofs.IteratedMonoidFunctors

/-!
# The loops of an iterated monoid are a monoid over the little disks

An `E_m`-monoidal `(∞, k)`-category is an `m`-fold iterated monoid, which is its own delooping.  The
little `m`-disks operad acts on the `m`-fold loops of the delooping, and this action makes them a
monoid over the operad: the loops at `p` inputs are the `p`-fold product of the loops at one input.

## Main results

* `HigherTangle.isDiskMonoid_diskLoops`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (toUnit)
open TangleGeneral TangleGeneral.DimensionZero
open scoped CategoryTheory.Prod

noncomputable section

namespace HigherTangle

variable {m k : ℕ}

section Target

variable (C : NUpleSimplicialSpace.{0} (m + k)) (x : C.Obj)

/-- A pointed delooping with its last entries fixed, as a diagram on the product of the arrow with
the first entries. -/
abbrev pointedHead (Q : (Fin k → SimplexCategory)ᵒᵖ) :
    Fin 2 × (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  (currySecond (joinArrow m k ⋙ pointedDiagram C x)).obj Q

/-- The end of a pointed delooping with its last entries fixed. -/
def headIso (Q : (Fin k → SimplexCategory)ᵒᵖ) :
    headDiagram C Q.unop ≅ Prod.sectR (1 : Fin 2) _ ⋙ pointedHead C x Q :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Eq.trans (Category.id_comp _).symm (Category.id_comp _).symm)

variable {C}

/-- With fixed last entries the levels stay Kan complexes. -/
theorem kanComplex_pointedHead (hC : ∀ K, SSet.KanComplex (C.obj K))
    (Q : (Fin k → SimplexCategory)ᵒᵖ) (a : Fin 2 × (Fin m → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((pointedHead C x Q).obj a) := by
  obtain ⟨i, P⟩ := a
  fin_cases i
  · exact kanComplex_tensorUnit
  · exact hC _

end Target

section Source

/-- There is one configuration of points without colours. -/
theorem isWeakEquivalence_toUnit_rainbow_zero (K : (Fin m → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((rainbow (Fin 0) m).toDiagram.obj K)) := by
  have h {q : ℕ} (σ : Coloured (Fin 0) K.unop q) : σ = Coloured.empty (Fin 0) K.unop q :=
    Coloured.ext (Finset.eq_empty_of_forall_notMem fun b _ => (b.1 (stdSimplex.vertex 0)).elim0)
  have : IsIso (toUnit ((rainbow (Fin 0) m).toDiagram.obj K)) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun L => (isIso_iff_bijective _).2
      ⟨fun σ τ _ => Subtype.ext ((h σ.1).trans (h τ.1).symm), fun _ =>
        ⟨⟨Coloured.empty (Fin 0) K.unop L.unop.len, fun a ha => by simp [Coloured.empty] at ha⟩,
          rfl⟩⟩
  exact isWeakEquivalence_of_isIso _

variable (o : (DiskOperators m)ᵒᵖ)

/-- The placements without disks are contractible. -/
theorem isWeakEquivalence_toUnit_pointedPlacements_zero (P : (Fin m → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit (((pointedPlacements m).obj o).obj ((0 : Fin 2), P))) :=
  (isWeakEquivalence_toUnit_iff (isWeakEquivalence_placementPoints_app
    (op ((DiskOperators.noInput m).obj o.unop)) P)).2 (isWeakEquivalence_toUnit_rainbow_zero P)

/-- The end of the placements of little disks with their unit. -/
def placementsIso :
    Prod.sectR (1 : Fin 2) _ ⋙ (pointedPlacements m).obj o ≅ (placements m).obj o :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Eq.trans (Category.id_comp _) (Category.id_comp _).symm)

end Source

section Products

/-- Families of maps related by weak equivalences between Kan complexes are products together. -/
theorem isWeakEquivalence_piLift_iff {ι : Type} [Finite ι] {A A' B B' : SSet.{0}}
    [SSet.KanComplex B] [SSet.KanComplex B'] {f : ι → (A ⟶ B)} {g : ι → (A' ⟶ B')} {a : A ⟶ A'}
    {b : B ⟶ B'} (ha : IsWeakEquivalence a) (hb : IsWeakEquivalence b)
    (w : ∀ i, f i ≫ b = a ≫ g i) :
    IsWeakEquivalence (Limits.Pi.lift f) ↔ IsWeakEquivalence (Limits.Pi.lift g) := by
  have h := isWeakEquivalence_pi_map fun _ : ι => hb
  have e : Limits.Pi.lift f ≫ Limits.Pi.map (fun _ => b) = a ≫ Limits.Pi.lift g :=
    Limits.Pi.hom_ext _ _ fun i => by simp [w]
  exact ⟨fun hf => ha.of_comp_left (e ▸ hf.comp h), fun hg => h.of_comp_right (e ▸ ha.comp hg)⟩

/-- Coherent maps out of points of finitely many colours into a Segal space with contractible first
level are one map for each colour. -/
theorem isWeakEquivalence_piLift_recolour {d : ℕ} {Z : NUpleSimplicialSpace.{0} d}
    (hS : IsNUpleSegal Z) (hK : ∀ K, SSet.KanComplex (Z.obj K))
    (h : IsWeakEquivalence (toUnit (Z.obj (op (zeroIndex d))))) (X : Type) [TopologicalSpace X]
    [Finite X] [DiscreteTopology X] :
    IsWeakEquivalence
      (Limits.Pi.lift fun a : X => coherentNat.precomp (recolour d (.const (Fin 1) a)) Z) := by
  obtain ⟨x, -⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk PUnit.unit)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
  have hA := isWeakEquivalence_toUnit_coherentNat_of_zero hK h
    (A := DimensionZero.pointDiagram d) fun _ => isWeakEquivalence_of_isIso (𝟙 (𝟙_ SSet.{0}))
  have := kanComplex_coherentNat (coloured (Fin 1) d) hK
  have := Local.kanComplex_pointedMapSpace (emptyColoured (Fin 1) d) hK x
  exact (isWeakEquivalence_piLift_iff (Local.isWeakEquivalence_forget (emptyColoured X d) hK hA x)
    (Local.isWeakEquivalence_forget (emptyColoured (Fin 1) d) hK hA x)
    fun a => pointedMapSpace.map_forget _ _ _ Z x).1
      (isWeakEquivalence_piLift_restrictColours Z x hS hK)

end Products

section Colours

variable {p : ℕ} {L L' : SimplexCategoryᵒᵖ}

/-- The centres of `p` little disks, coloured by the numbers of the disks. -/
def diskColours (p : ℕ) (L : SimplexCategoryᵒᵖ) :
    Prod.sectR (1 : Fin 2) _ ⋙ (pointedPlacements m).obj (op ((DiskOperators.degrees m p).obj L)) ⟶
      coloured (Fin p) m :=
  (placementsIso (op ((DiskOperators.degrees m p).obj L))).hom ≫
    placementColours (op ((DiskOperators.degrees m p).obj L))

/-- The colours do not depend on the simplicial degree. -/
theorem degrees_diskColours (φ : L ⟶ L') :
    Functor.whiskerLeft (Prod.sectR (1 : Fin 2) _)
        ((pointedPlacements m).map ((DiskOperators.degrees m p).map φ).op) ≫ diskColours p L =
      diskColours p L' := by
  refine NatTrans.ext (funext fun K => NatTrans.ext (funext fun R =>
    ConcreteCategory.hom_ext _ _ fun z => ?_))
  exact congrArg (fun w : DiskPlacement m R.unop.len p K.unop => w.centres.toColoured.restrict)
    z.2.operate_id

/-- Keeping one disk is keeping its colour. -/
theorem keep_diskColours (i : Fin p) :
    Functor.whiskerLeft (Prod.sectR (1 : Fin 2) _)
        ((pointedPlacements m).map ((DiskOperators.keep m i).app L).op) ≫ diskColours p L =
      diskColours 1 L ≫ recolour m (.const (Fin 1) i) := by
  exact congrArg ((placementsIso (op ((DiskOperators.degrees m 1).obj L))).hom ≫ ·)
    (map_placementColours ((DiskOperators.keep m i).app L) (.const (Fin 1) i) fun _ _ =>
      DiskOperator.keep_part_eq_some_iff)

/-- Coherent maps out of the points of `p` colours into a Segal space are those out of the
placements of `p` little disks. -/
theorem isWeakEquivalence_precomp_diskColours {Z : NUpleSimplicialSpace.{0} m}
    (hS : IsNUpleSegal Z) (hK : ∀ K, SSet.KanComplex (Z.obj K)) (p : ℕ) (L : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (coherentNat.precomp (diskColours p L) Z) :=
  ((Local.isLocal_of_isIso (placementsIso (op ((DiskOperators.degrees m p).obj L))).hom).comp
    (isLocal_placementColours (op ((DiskOperators.degrees m p).obj L)))
      ).isWeakEquivalence_coherentNat_precomp hS hK

end Colours

/-- The loops change by coherent maps when the operator changes. -/
theorem diskLoops_map {C : NUpleSimplicialSpace.{0} (m + k)} (x : C.Obj) {a b : DiskOperators m}
    (f : a ⟶ b) (Q : (Fin k → SimplexCategory)ᵒᵖ) :
    (diskLoops m k (pointedDiagram C x)).map (f ×ₘ 𝟙 Q) =
      coherentNat.precomp ((pointedPlacements m).map f.op) (pointedHead C x Q) := by
  refine (congrArg (coherentNat.precomp _ _ ≫ coherentNat.postcomp _ ·)
    ((currySecond (joinArrow m k ⋙ pointedDiagram C x)).map_id Q)).trans ?_
  rw [coherentNat.postcomp_id]
  exact Category.comp_id _

section Monoid

variable (C : EnMonoidalCategory.{0} m k) (x : C.carrier.Obj) (Q : (Fin k → SimplexCategory)ᵒᵖ)

/-- The levels of an iterated monoid are Kan complexes. -/
theorem kanComplex_pointedHead_enMonoidal (a : Fin 2 × (Fin m → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((pointedHead C.carrier x Q).obj a) :=
  kanComplex_pointedHead x
    (FurtherNotions.Deloopings.isIteratedMonoid_iff_isKMonoidal.1 C.isIteratedMonoid).1 Q a

/-- An iterated monoid is Segal in its monoidal directions. -/
theorem isNUpleSegal_pointedHead :
    IsNUpleSegal (Prod.sectR (1 : Fin 2) _ ⋙ pointedHead C.carrier x Q) :=
  (isNUpleSegal_headDiagram C.isIteratedMonoid.2.2 Q.unop).of_iso (headIso C.carrier x Q)

/-- The levels of an iterated monoid with an index `0` are contractible. -/
theorem isWeakEquivalence_toUnit_pointedHead (P : Fin m → SimplexCategory) (i : Fin m)
    (hi : P i = ⦋0⦌) : IsWeakEquivalence
      (toUnit ((Prod.sectR (1 : Fin 2) _ ⋙ pointedHead C.carrier x Q).obj (op P))) :=
  C.isIteratedMonoid.2.1 i _ ((joinIndex_obj_castAdd P Q.unop i).trans hi)

/-- Pointed maps from placements of little disks to an iterated monoid are all coherent maps. -/
theorem isWeakEquivalence_reindex_pointedPlacements (hm : 1 ≤ m) (o : (DiskOperators m)ᵒᵖ) :
    IsWeakEquivalence (coherentNat.reindex (Prod.sectR (1 : Fin 2) _)
      ((pointedPlacements m).obj o) (pointedHead C.carrier x Q)) :=
  isWeakEquivalence_coherentNat_reindex_one (kanComplex_pointedHead_enMonoidal C x Q)
    (fun _ => isWeakEquivalence_of_isIso (𝟙 (𝟙_ SSet.{0})))
    (isWeakEquivalence_toUnit_coherentNat_of_zero
      (fun _ => kanComplex_pointedHead_enMonoidal C x Q _)
      (isWeakEquivalence_toUnit_pointedHead C x Q (zeroIndex m) ⟨0, hm⟩ rfl)
      (isWeakEquivalence_toUnit_pointedPlacements_zero o))

end Monoid

/-- **The loops of an iterated monoid are a monoid over the little disks.**  Let `m ≥ 1` and let `C`
be an `E_m`-monoidal `(∞, k)`-category, that is, an `m`-fold iterated monoid in `(∞, k)`-categories.
Then the action of the little `m`-disks operad on its `m`-fold loops is a monoid over the operad. -/
theorem isDiskMonoid_diskLoops (hm : 1 ≤ m) (C : EnMonoidalCategory.{0} m k) (x : C.carrier.Obj) :
    IsDiskMonoid (diskLoops m k (pointedDiagram C.carrier x)) := by
  have kG := kanComplex_pointedHead_enMonoidal C x
  have hS := isNUpleSegal_pointedHead C x
  have kZ (Q : (Fin k → SimplexCategory)ᵒᵖ) (P) :
      SSet.KanComplex ((Prod.sectR (1 : Fin 2) _ ⋙ pointedHead C.carrier x Q).obj P) := kG Q _
  have hR (Q : (Fin k → SimplexCategory)ᵒᵖ) :=
    isWeakEquivalence_reindex_pointedPlacements C x Q hm
  constructor
  · intro p L L' φ Q
    have h := isWeakEquivalence_precomp_diskColours (hS Q) (kZ Q) p L
    have h' := isWeakEquivalence_precomp_diskColours (hS Q) (kZ Q) p L'
    rw [← degrees_diskColours φ, coherentNat.precomp_comp] at h'
    have key : IsWeakEquivalence (coherentNat.precomp ((pointedPlacements m).map
        ((DiskOperators.degrees m p).map φ).op) (pointedHead C.carrier x Q)) := by
      refine (hR Q _).of_comp_right ?_
      rw [coherentNat.precomp_reindex]
      exact (hR Q _).comp (h.of_comp_left h')
    rw [diskLoops_map]
    exact key
  · intro p L Q
    have := kanComplex_coherentNat (coloured (Fin 1) m) (kZ Q)
    have := kanComplex_coherentNat (Prod.sectR (1 : Fin 2) _ ⋙
      (pointedPlacements m).obj (op ((DiskOperators.degrees m 1).obj L))) (kZ Q)
    have := kanComplex_coherentNat
      ((pointedPlacements m).obj (op ((DiskOperators.degrees m 1).obj L))) (kG Q)
    simp only [diskLoops_map]
    refine (isWeakEquivalence_piLift_iff (hR Q _) (hR Q _)
      fun i => coherentNat.precomp_reindex _ _ _).2 ?_
    refine (isWeakEquivalence_piLift_iff (isWeakEquivalence_precomp_diskColours (hS Q) (kZ Q) p L)
      (isWeakEquivalence_precomp_diskColours (hS Q) (kZ Q) 1 L) fun i => ?_).1
        (isWeakEquivalence_piLift_recolour (hS Q) (kZ Q)
          (isWeakEquivalence_toUnit_pointedHead C x Q (zeroIndex m) ⟨0, hm⟩ rfl) (Fin p))
    rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, keep_diskColours]

end HigherTangle
