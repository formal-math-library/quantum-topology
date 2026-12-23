import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.LanglandsSpectral.HK.CommutingSquares
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.DisjointTransport
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.EquivalentPoints

/-!
# Over the disjoint locus a colour is its restriction to two clusters

Two Hecke colours are convolved to one with all their labels in one cluster.  Over the locus where
the points of the two are disjoint, its chains are those of the colour whose clusters are the two
sets of labels.  So the functor of the restriction from the one colour to the other is an
equivalence on the sheaves over this locus.

## Main results

* `SatakeTheory.DisjointAction.isEquivalence_disjointMap`
-/

universe u w

open CategoryTheory AlgebraicGeometry SSet Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
  LanglandsStatement.FactorisationOperation

noncomputable section

namespace SatakeTheory.DisjointAction

section Operations

/-- The restriction to the disjoint locus keeps the positions. -/
theorem positionsMap_disjointMap (n m : ℕ) (c : Fin (disjointObject.{w} n m).positions) :
    positionsMap (disjointMap.{w} n m) c = some c := by
  induction c using Fin.addCases with
  | left a =>
    exact (Fin.addCases_left _).trans ((if_neg Bool.false_ne_true).trans
      (congrArg (fun b : Fin 1 => some (Fin.castAdd _ b)) (Subsingleton.elim (α := Fin 1) 0 a)))
  | right i =>
    induction i using Fin.lastCases with
    | last => exact ModuleOperation.positionsMap_modulePosition (disjointMap.{w} n m)
    | cast s => exact Fin.elim0 s

/-- Labels of one colour of a pair lie in one cluster of the disjoint colour. -/
theorem cluster_unionLabel (n m : ℕ) (a : Fin 2)
    (i i' : ((pairObject.{w} n m).points.colour a).Label) :
    (disjointColour.{w} n m).cluster (unionLabel n m a i) (unionLabel n m a i') := by
  change decide ((unionLabel.{w} n m a i).val < n + 1) =
    decide ((unionLabel.{w} n m a i').val < n + 1)
  match a with
  | 0 => exact (decide_eq_true i.2).trans (decide_eq_true i'.2).symm
  | 1 =>
    exact (decide_eq_false (Nat.le_add_right (n + 1) i.val).not_gt).trans
      (decide_eq_false (Nat.le_add_right (n + 1) i'.val).not_gt).symm

/-- A map of operations with one input each that keeps the labels keeps the steps. -/
theorem keepsSteps_of_subsingleton {ρ ρ' : FactorisationOperation.{w}} (f : ρ ⟶ ρ')
    (hρ : Subsingleton (Fin ρ.src.index.card)) (hρ' : Subsingleton (Fin ρ'.tgt.index.card))
    (hl : Function.Bijective (labelMap f)) : KeepsSteps f where
  bijective := hl
  subset_inputsBelow := fun a ha => by
    have h := ha.2
    rw [fac_hom (f := f)] at h
    obtain ⟨b, hb, h⟩ := FactorisationOperad.exists_of_comp_eq_some h
    obtain ⟨x, hx, -⟩ := FactorisationOperad.exists_of_comp_eq_some h
    exact ⟨ha.1, b, trivial, hb, hx.trans (congrArg some (Subsingleton.elim _ _))⟩
  eq_of_index _ _ _ _ := Subsingleton.elim _ _

/-- The map to the restriction of a colour from the part after it keeps the labels. -/
theorem labelMap_push {n m : ℕ} {a : Fin 1}
    (f : (⟨heckeObject (n + m + 1), disjointObject n m, disjointMap n m, a⟩ :
      ColourOperation.{w}) ⟶ ⟨disjointObject n m, disjointObject n m, 𝟙 _, a⟩)
    (hpost : f.post = 𝟙 _) (i) : labelMap (ColourOperation.toFactorisation.map f) i = i := by
  obtain ⟨pre, post, fac, hr⟩ := f
  dsimp only at hpost
  subst hpost
  exact Fin.ext rfl

/-- The map to the restriction of a colour from the part before it keeps the labels. -/
theorem labelMap_part {n m : ℕ} {a b : Fin 1}
    (f : (⟨heckeObject (n + m + 1), disjointObject n m, disjointMap n m, a⟩ :
      ColourOperation.{w}) ⟶ ⟨heckeObject (n + m + 1), heckeObject (n + m + 1), 𝟙 _, b⟩)
    (hpost : f.post = disjointMap n m) (i) :
    labelMap (ColourOperation.toFactorisation.map f) i = i := by
  obtain ⟨pre, post, fac, hr⟩ := f
  dsimp only at hpost
  subst hpost
  exact Fin.ext rfl

end Operations

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

section Chains

variable [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

/-- The labels of a chain are in one cluster when those of its operation are. -/
theorem cluster_label_iff {G : Over (Spec (CommRingCat.of k))} [GrpObj G] (B : ColourChain X G)
    (i j : Label (ColourOperation.toFactorisation.obj B.operation)) :
    (colour B.chain.operation).cluster (B.label i) (B.label j) ↔
      (colour (ColourOperation.toFactorisation.obj B.operation)).cluster i j := by
  obtain ⟨τ, c, e⟩ := B
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := c
  dsimp only at e
  subst e
  exact Iff.rfl

/-- **Over the two clusters** the points of the two colours are disjoint. -/
theorem areColoursDisjoint_exteriorMap {n m : ℕ} {c : HeckeChain χ hχ}
    (h : disjointObject.{u + 1} n m = ((HeckeChain.toBase χ hχ).obj c).1.tgt) :
    AreColoursDisjoint c (exteriorMap.{u + 1} n m ≫ eqToHom h) := by
  have key : ∀ {Y : HeckeActionOperad.{u + 1}} (e : disjointObject n m = Y),
      (∀ a, (exteriorMap n m ≫ eqToHom e).act a = none) ∧
        ∀ {r a b}, a ≠ b → ∀ ha hb i j, ¬ (Y.points.colour r).cluster
          ((exteriorMap n m ≫ eqToHom e).points.label a r ha i)
          ((exteriorMap n m ≫ eqToHom e).points.label b r hb j) := by
    rintro _ rfl
    rw [eqToHom_refl, Category.comp_id]
    exact ⟨fun _ => rfl, fun hab _ _ _ _ h => hab (eq_of_cluster_unionLabel n m h)⟩
  obtain ⟨h₁, h₂⟩ := key h
  rintro a b hab x hx y hy
  rcases c with A | B | s
  · obtain ⟨l, -, hl, -⟩ := hx
    exact nomatch (h₁ a).symm.trans hl
  · obtain ⟨ha, i, rfl⟩ := hx
    obtain ⟨hb, j, rfl⟩ := hy
    exact B.point.chain.disjoint _ _ fun h => h₂ hab ha hb i j
      ((cluster_label_iff B.colourChain _ _).1 h)
  · exact hx.elim

end Chains

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  (hH : HopfAlgebra.IsReductive k H) (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

include hH in
/-- Backward lifts of chains over the colour to its restriction. -/
theorem hasBackLift_push {n m : ℕ} {c : Fin (disjointObject.{u + 1} n m).positions}
    (f : (⟨heckeObject (n + m + 1), disjointObject n m, disjointMap n m, c⟩ : HeckeOperation.{u}) ⟶
      ⟨disjointObject n m, disjointObject n m, 𝟙 _, c⟩) (hpost : f.post = 𝟙 _)
    (y : HeckeChain χ hχ) (hy : ((HeckeChain.toBase χ hχ).obj y).1 =
      ⟨disjointObject n m, disjointObject n m, 𝟙 _, c⟩) :
    HasBackLift (HeckeChain.toBase χ hχ) f y := by
  change Fin (1 + (0 + 1)) at c
  induction c using Fin.addCases with
  | left a =>
    let σ : ColourOperation.{u + 1} := ⟨disjointObject n m, disjointObject n m, 𝟙 _, a⟩
    let φ : (⟨heckeObject (n + m + 1), disjointObject n m, disjointMap n m, a⟩ :
      ColourOperation.{u + 1}) ⟶ σ := f
    have hl := labelMap_push φ hpost
    obtain ⟨b, hb, rfl⟩ := exists_right_of_colour χ hχ y σ hy
    refine hasBackLift_of_keepsSteps χ hχ hH (f := φ) (keepsSteps_of_subsingleton _
      (inferInstanceAs (Subsingleton (Fin 1))) (inferInstanceAs (Subsingleton (Fin 1)))
      (by rw [funext hl]; exact Function.bijective_id)) hb
      fun i j h => b.chain.disjoint _ _ fun h' => h ?_
    rw [hl, hl]
    exact (cluster_label_iff ⟨_, b.chain, hb⟩ i j).1 h'
  | right i =>
    induction i using Fin.lastCases with
    | last =>
      let o : (⟨_, _, disjointMap n m⟩ : ModuleOperation.{u + 1}) ⟶ ⟨_, _, 𝟙 _⟩ := f
      exact hasBackLift_module χ hχ (isNodeBijective_of_act_eq_none o (fun _ => rfl) (fun _ => rfl)
        ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩) y hy
    | cast s => exact Fin.elim0 s

include hH in
/-- **Backward lifts of chains over the disjoint locus** from the restriction of the colour. -/
theorem hasBackLift_part {n m : ℕ} {c : Fin (disjointObject.{u + 1} n m).positions}
    {v : Fin (heckeObject.{u + 1} (n + m + 1)).positions}
    (f : (⟨heckeObject (n + m + 1), disjointObject n m, disjointMap n m, c⟩ : HeckeOperation.{u}) ⟶
      ⟨heckeObject (n + m + 1), heckeObject (n + m + 1), 𝟙 _, v⟩) (hpost : f.post = disjointMap n m)
    (y : HeckeChain χ hχ) (hy : ((HeckeChain.toBase χ hχ).obj y).1 =
      ⟨heckeObject (n + m + 1), heckeObject (n + m + 1), 𝟙 _, v⟩)
    (hd : AreColoursDisjoint y (convolveMap n m ≫ eqToHom (congrArg Operation.tgt hy.symm))) :
    HasBackLift (HeckeChain.toBase χ hχ) f y := by
  obtain rfl : v = c := Option.some_injective _ ((positionsMap_disjointMap n m v).symm.trans
    ((congrArg (positionsMap · v) hpost.symm).trans f.map_root))
  change Fin (1 + (0 + 1)) at v
  induction v using Fin.addCases with
  | left a =>
    let σ : ColourOperation.{u + 1} := ⟨heckeObject (n + m + 1), heckeObject (n + m + 1), 𝟙 _, a⟩
    let φ : (⟨heckeObject (n + m + 1), disjointObject n m, disjointMap n m, a⟩ :
      ColourOperation.{u + 1}) ⟶ σ := f
    have hl := labelMap_part φ hpost
    obtain ⟨B, hb, rfl⟩ := exists_right_of_colour χ hχ y σ hy
    refine hasBackLift_of_keepsSteps χ hχ hH (f := φ) (keepsSteps_of_subsingleton _
      (inferInstanceAs (Subsingleton (Fin 1))) (inferInstanceAs (Subsingleton (Fin 1)))
      (by rw [funext hl]; exact Function.bijective_id)) hb fun i j h => ?_
    rw [hl, hl] at h
    obtain ⟨a₁, i, rfl⟩ := exists_unionLabel_eq n m i
    obtain ⟨a₂, j, rfl⟩ := exists_unionLabel_eq n m j
    have hd := (congrArg (AreColoursDisjoint (χ := χ) (hχ := hχ) (Collage.right (.inl ⟨_, B, hb⟩)))
      (Category.comp_id (convolveMap n m))).mp hd
    refine hd a₁ a₂ (fun h' => h ?_) _
      ⟨congrArg some (Subsingleton.elim (α := Fin 1) 0 a), i, rfl⟩ _
      ⟨congrArg some (Subsingleton.elim (α := Fin 1) 0 a), j, rfl⟩
    subst h'
    exact cluster_unionLabel n m a₁ i j
  | right i =>
    induction i using Fin.lastCases with
    | last =>
      let o : (⟨_, _, disjointMap n m⟩ : ModuleOperation.{u + 1}) ⟶ ⟨_, _, 𝟙 _⟩ := f
      exact hasBackLift_module χ hχ (isNodeBijective_of_act_eq_none o (fun _ => rfl) (fun _ => rfl)
        ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩) y hy
    | cast s => exact Fin.elim0 s

include hH in
/-- **Over the disjoint locus a colour is its restriction to the two clusters**: the functor of
this restriction is an equivalence. -/
theorem isEquivalence_disjointMap {n m : ℕ} {g : pairObject.{u + 1} n m ⟶ disjointObject n m}
    (hg : convolveMap n m ≫ disjointMap n m = g)
    (hA : IsCoCartesianFibration (disjointFamily.proj χ hχ (pairObject n m)))
    {x y : (nerve (Under (pairObject.{u + 1} n m))) _⦋0⦌} {s : Edge x y}
    (hs : s.edge = ComposableArrows.mk₁ (Under.homMk (disjointMap n m) hg :
      Under.mk (convolveMap n m) ⟶ Under.mk g))
    {D : (fibre (disjointFamily.proj χ hχ (pairObject n m)) x : SSet.{u + 1}) ⟶ fibre _ y}
    (hD : IsAssociatedFunctor (disjointFamily.proj χ hχ (pairObject n m)) s D) :
    IsEquivalence D := by
  obtain rfl : exteriorMap n m = g :=
    (Category.comp_id _).symm.trans ((convolveMap_comp_disjointMap n m).symm.trans hg)
  obtain ⟨-, hG⟩ := leftFibrations_chains (X := X) hH
  replace hG := hG L χ hχ
  have hW : SSet.leftFibrations (lift (globalAutomorphicPoints.toOperation χ hχ)
      (globalAutomorphicPoints.toAlgebras χ hχ)) :=
    (CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _) :
      lift (globalAutomorphicPoints.toOperation χ hχ) (globalAutomorphicPoints.toAlgebras χ hχ) =
        (globalAutomorphicPoints χ hχ).hom) ▸ MorphismProperty.of_isPullback
          (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _).flip hG
  let σ := ComposableArrows.mk₁ (Under.homMk (disjointMap n m) hg :
    Under.mk (convolveMap.{u + 1} n m) ⟶ Under.mk (exteriorMap n m))
  let π := Under.forget (pairObject.{u + 1} n m) ⋙ HeckeActionOperad.toFinPtd.{u + 1}
  obtain ⟨e, he⟩ : ∃ e : Fin (π.obj (σ.obj 1)).card ≃ Fin (π.obj (σ.obj 0)).card,
      ∀ c, positionMap π (σ.map (homOfLE (Fin.zero_le 1))) (e c) = some c :=
    ⟨Equiv.refl (Fin _), positionsMap_disjointMap n m⟩
  let f : ∀ c, startPart (π := π) (σ := σ) c ⟶ inputPart (π := π) (σ := σ) (e c) := fun c =>
    ⟨le_rfl, le_rfl, Fin.zero_le _, he c⟩
  have hx : ∀ c (v : HeckeChain χ hχ) (hv : ((HeckeChain.toBase χ hχ).obj v).1 =
      (operationImage _ _).obj
        ((SubOperation.toOperation σ).obj (startPart (π := π) (σ := σ) c))),
      IsOverDisjointLocus v ((SubOperation.toOperation σ).obj (startPart (π := π) (σ := σ) c)) :=
    fun _ _ hv => ⟨hv, areColoursDisjoint_exteriorMap _⟩
  choose t ht using fun c => exists_disjointTransport hG hW (f c) (hx c) fun v hv =>
    hasBackLift_part hH χ hχ _ rfl v hv.1 hv.2
  choose T hT using fun c => exists_disjointTransport hG hW (pushHom (π := π) (σ := σ) c) (hx c)
    fun v hv => hasBackLift_push hH χ hχ _ rfl v hv.1
  exact isEquivalence_of_isAssociatedFunctor (leftFibrations_disjointLocus hG) hA e f t ht T hT hs
    hD

end SatakeTheory.DisjointAction

end
