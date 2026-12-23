import Canon.Lemmas.InfinityCat.MarkedDescent.SliceTransport
import Canon.Lemmas.InfinityCat.RestrictsPullback
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.SchemeLocality.Proofs.IdempotentCone
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.SchemeLocality.SplitPoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.SchemeLocality.UnionLocality

/-!
# Locality of the points split into one more open

Let the levels of a family of cones over a connected shape receive the algebra by maps with
retractions with nilpotent kernels on `H₀`, and let `W` take finite products of animated algebras
to products.  A point at a level that is split into the opens below `m + 1` is cut by an idempotent
of the algebra into one in the last open and one split into those below `m`.  So the points split
into the opens below `m + 1` are local along the family when those two sets are.

## Main results

* `DerivedGeometry.exists_levelRingHom`: `H₀` of the algebra at a point over a level.
* `DerivedGeometry.isLocalAlong_partitionSet_succ`: the step.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.LeftLocalization CommDGAlgCat
open SSet (leftFibrations Edge)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

/-- A pair of arrows out of an object with given properties, as a family. -/
theorem exists_pair_of_exists {C : Type*} [Category C] {S : C} (Q₀ Q₁ : ∀ T, (S ⟶ T) → Prop)
    (h₀ : ∃ T b, Q₀ T b) (h₁ : ∃ T b, Q₁ T b) :
    ∃ (T : Fin 2 → C) (b : ∀ i, S ⟶ T i), Q₀ _ (b 0) ∧ Q₁ _ (b 1) := by
  obtain ⟨T₀, b₀, h₀⟩ := h₀
  obtain ⟨T₁, b₁, h₁⟩ := h₁
  let p : Fin 2 → Σ T, S ⟶ T := ![⟨T₀, b₀⟩, ⟨T₁, b₁⟩]
  exact ⟨fun i => (p i).1, fun i => (p i).2, h₀, h₁⟩

variable {k : Type u} [CommRing k] [Algebra ℚ k] {J : Type} [SmallCategory J]
  {S₀ : StrictSemifree k} {C : Under S₀ ⥤ (WithInitial J ⥤ CommDGAlgCat.{u} k)}
  {η : underInclusion S₀ ⟶ C.flip.obj WithInitial.star}
  (hconn : ∀ l (c : Under S₀), ∀ i < 0, ((C.flip.obj l).obj c).obj.deg i = ⊥)
  (hpush : ∀ l {c c' : Under S₀} (f : c ⟶ c'), IsFlatMap f.right.hom →
    IsPushout (zeroRingMap ((levelUnit η l).app c)) (zeroRingMap f.right.hom)
      (zeroRingMap ((C.flip.obj l).map f)) (zeroRingMap ((levelUnit η l).app c')))
  (hflat : ∀ l {c c' : Under S₀} (f : c ⟶ c'),
    IsFlatMap f.right.hom → IsFlatMap ((C.flip.obj l).map f))
  (hl : HasNilpotentRetractions C η)

include hconn hpush hl in
/-- **`H₀` of the algebra at a point over a level**: a homeomorphism on spectra that carries what
an extension splits off to what the pushforward along its image at the level does. -/
theorem exists_levelRingHom {W : Over (animatedAlgebras k : SSet.{u + 1})} (S : Under S₀)
    (l : WithInitial J) (x : W.left _⦋0⦌)
    (hx : W.hom.app (op ⦋0⦌) x = resolvedPoint ((C.flip.obj l).obj S)) :
    ∃ A : S.right.obj.homologyZero →+* pointRing (animatedAlgebras.piZero k) W.hom x,
      IsHomeomorph (PrimeSpectrum.comap A) ∧
      ∀ {T : Under S₀} (b : S ⟶ T), IsFlatMap b.right.hom →
        ∀ {e : S.right.obj.homologyZero}, IsIdempotentElem e →
          SplitsOff (C := S.right.obj.homologyZero) (C' := T.right.obj.homologyZero)
            (homologyZeroMap b.right.hom) e →
          ∀ {y : W.left _⦋0⦌} (d : Edge x y),
            W.hom.app _ d.edge = (resolutionEdge ((C.flip.obj l).map b)).edge →
              SplitsOff (pointMap (animatedAlgebras.piZero k) W.hom d).hom.toRingHom (A e) := by
  obtain ⟨a, ha⟩ := exists_pointRingEquiv (hconn l S) hx
  let u₀ : S.right.obj.homologyZero →+* ((C.flip.obj l).obj S).homologyZero :=
    homologyZeroMap ((levelUnit η l).app S)
  obtain ⟨π, hπ, hk⟩ := hl S l
  refine ⟨a.toRingHom.comp u₀, ?_, fun {T} b hb {e} he hs {y} d hd =>
    ha ((C.flip.obj l).map b) (hconn l T) d hd
      (splitsOff_level C η hpush l b hb he hs)⟩
  rw [PrimeSpectrum.comap_comp]
  exact (isHomeomorph_comap_of_retraction u₀ π hπ hk).comp
    (PrimeSpectrum.homeomorphOfRingEquiv a).symm.isHomeomorph

omit [Algebra ℚ k] in
/-- The cone point of the shape of a product is strongly initial. -/
theorem leftAnodyne_const_coneVertex :
    SSet.leftAnodyne (SSet.const (coneVertex.{u} 2) :
      (Δ[0] : SSet.{u + 1}) ⟶ nerve (ProductShape.{u} 2)ᵒᵖ) := by
  rw [← SSet.yonedaEquiv_symm_zero (coneVertex.{u} 2)]
  exact IsStronglyInitial.leftAnodyne fun n τ hτ => nerve_boundary_extension_of_isInitial
    (WithTerminal.starTerminal.op : IsInitial (op (WithTerminal.star : ProductShape.{u} 2)))
    n τ hτ

omit [Algebra ℚ k] in
/-- The vertices of the discrete category of the factors go to the factors. -/
theorem exists_incl_app_eq_factorVertex
    (j : (nerve (Discrete (ULift.{u + 1} (Fin 2)))ᵒᵖ : SSet.{u + 1}) _⦋0⦌) :
    ∃ i : Fin 2, (nerveMap (WithTerminal.incl
      (C := Discrete (ULift.{u + 1} (Fin 2)))).op).app (op ⦋0⦌) j = factorVertex ⟨i⟩ :=
  ⟨(nerveEquiv j).unop.as.down, ComposableArrows.ext₀ rfl⟩

/-- The edge of a diagram on the cone of two algebras at a level, over its leg. -/
theorem app_coneLeg_edge {W : Over (animatedAlgebras k : SSet.{u + 1})} {S : Under S₀}
    (T : Fin 2 → Under S₀) (b : ∀ i, S ⟶ T i) (l : WithInitial J)
    (β : nerve (ProductShape.{u} 2)ᵒᵖ ⟶ W.left)
    (hβ : β ≫ W.hom = lift (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj l) :
      (nerve (AsSmall.{u + 1} (WithInitial J))) _⦋0⦌)) (nerveMap (productCone T b)) ≫ coneFamily C)
    (i : Fin 2) :
    W.hom.app _ ((DerivedGeometry.coneLeg ⟨i⟩).map β).edge =
      (resolutionEdge ((C.flip.obj l).map (b i))).edge := by
  rw [lift_const_comp_coneFamily] at hβ
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hβ _) _).trans ?_
  exact (congrArg ((valueDiagram (C.flip.obj l)).app (op ⦋1⦌)) (productCone_leg T b i)).trans
    (valueDiagram_edge (C.flip.obj l) (b i))

/-- The value of a diagram on the cone of two algebras at its cone point. -/
theorem app_coneVertex {W : Over (animatedAlgebras k : SSet.{u + 1})} {S : Under S₀}
    (T : Fin 2 → Under S₀) (b : ∀ i, S ⟶ T i) (l : WithInitial J)
    (β : nerve (ProductShape.{u} 2)ᵒᵖ ⟶ W.left)
    (hβ : β ≫ W.hom = lift (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj l) :
      (nerve (AsSmall.{u + 1} (WithInitial J))) _⦋0⦌))
        (nerveMap (productCone T b)) ≫ coneFamily C) :
    W.hom.app (op ⦋0⦌) (β.app _ (coneVertex 2)) = resolvedPoint ((C.flip.obj l).obj S) := by
  rw [lift_const_comp_coneFamily] at hβ
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hβ _) _).trans ?_
  refine (congrArg ((valueDiagram (C.flip.obj l)).app (op ⦋0⦌))
    (productCone_coneVertex T b)).trans ?_
  exact congrArg (fun v => (toAnimated k).app _ ((CoherentNerve.ofNerve _).app _ v))
    (ComposableArrows.ext₀ rfl)

variable {W : Over (animatedAlgebras k : SSet.{u + 1})} {n : ℕ} {P : Fin n → Set (W.left _⦋0⦌)}
  {hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) W.hom (P i)}

omit [Algebra ℚ k] in
/-- The split points are detected along homeomorphisms on spectra. -/
theorem isDetectedBySpectra_partitionSet (hW : leftFibrations W.hom) (m : ℕ) :
    IsDetectedBySpectra W (partitionSet hP m) :=
  fun _ _ e he => mem_partitionSet_iff_of_isHomeomorph hW e he

omit [Algebra ℚ k] in
/-- A part of a part of a left fibration is local when it is as a part of the left fibration. -/
theorem isLocalAlong_fullSubcomplex_fullSubcomplex (hW : leftFibrations W.hom)
    {U V : Set (W.left _⦋0⦌)} (hU : ∀ x y, Edge x y → x ∈ U → y ∈ U)
    (hV : ∀ x y, Edge x y → x ∈ V → y ∈ V) (hVU : V ⊆ U)
    {K K' : Over (animatedAlgebras k : SSet.{u + 1})} (g : K ⟶ K') [Mono g.left]
    (h : SSet.IsLocalAlong g (Over.mk ((InfinityCat.fullSubcomplex W.left V).ι ≫ W.hom))) :
    SSet.IsLocalAlong g (Over.mk ((InfinityCat.fullSubcomplex
      (InfinityCat.fullSubcomplex W.left U : SSet.{u + 1}) {a | a.1 ∈ V}).ι ≫
        (InfinityCat.fullSubcomplex W.left U).ι ≫ W.hom)) := by
  let ιU : (InfinityCat.fullSubcomplex W.left U : SSet.{u + 1}) ⟶ W.left :=
    (InfinityCat.fullSubcomplex W.left U).ι
  have hle : InfinityCat.fullSubcomplex W.left V ≤ InfinityCat.fullSubcomplex W.left U :=
    fun _ _ h v => hVU (h v)
  obtain ⟨f, hf, hfw⟩ := exists_iso_fullSubcomplex_fullSubcomplex hle
  have hMV : leftFibrations ((InfinityCat.fullSubcomplex W.left V).ι ≫ W.hom) :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (InfinityCat.leftFibrations_fullSubcomplex_ι _ hV) hW
  have hM : leftFibrations ((InfinityCat.fullSubcomplex
      (InfinityCat.fullSubcomplex W.left U : SSet.{u + 1}) {a | a.1 ∈ V}).ι ≫ ιU ≫ W.hom) :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (InfinityCat.leftFibrations_fullSubcomplex_ι _ fun x y d hx => hV _ _ (d.map ιU) hx)
      (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
        (InfinityCat.leftFibrations_fullSubcomplex_ι _ hU) hW)
  let φ : Over.mk ((InfinityCat.fullSubcomplex
      (InfinityCat.fullSubcomplex W.left U : SSet.{u + 1}) {a | a.1 ∈ V}).ι ≫ ιU ≫ W.hom) ⟶
      Over.mk ((InfinityCat.fullSubcomplex W.left V).ι ≫ W.hom) := Over.homMk f (by
    exact (congrArg (f ≫ ·) ((congrArg (· ≫ W.hom) (SSet.Subcomplex.homOfLE_ι hle)).symm.trans
      (Category.assoc _ _ _))).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ ιU ≫ W.hom) hfw)))
  exact SSet.isLocalAlong_of_restricts hM (Restricts.of_trivialFibration (j := g) φ
    (fun _ _ q _ => HasLiftingProperty.of_right_iso f q)
    (fun _ _ q _ => HasLiftingProperty.of_right_iso f q)
    ((SSet.isLocalAlong_iff_restricts _ hMV).1 h))

omit [Algebra ℚ k] in
/-- The inclusion of the factors in the shape of a product is injective on simplices. -/
theorem mono_nerveMap_factors :
    Mono (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin 2)))).op) := by
  have : (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin 2)))).op.Faithful :=
    ⟨fun {_ _} _ _ _ => Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩
  exact SSet.mono_nerveMap_of_injective _ fun a b h =>
    Opposite.unop_injective (WithTerminal.of.inj (congrArg Opposite.unop h))

include hconn hpush hl in
/-- A cone of an idempotent on split points has a split cone point. -/
theorem coneVertex_mem_partitionSet (hW : leftFibrations W.hom) {m : ℕ} {S : Under S₀}
    (T : Fin 2 → Under S₀) (b : ∀ i, S ⟶ T i) (hb : ∀ i, IsFlatMap (b i).right.hom)
    {e : S.right.obj.homologyZero} (he : IsIdempotentElem e)
    (h₀ : SplitsOff (C := S.right.obj.homologyZero) (C' := (T 0).right.obj.homologyZero)
      (homologyZeroMap (b 0).right.hom) e)
    (h₁ : SplitsOff (C := S.right.obj.homologyZero) (C' := (T 1).right.obj.homologyZero)
      (homologyZeroMap (b 1).right.hom) (1 - e))
    (l : WithInitial J) (β : nerve (ProductShape.{u} 2)ᵒᵖ ⟶ W.left)
    (hβ : β ≫ W.hom = lift (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj l) :
      (nerve (AsSmall.{u + 1} (WithInitial J))) _⦋0⦌)) (nerveMap (productCone T b)) ≫ coneFamily C)
    (hf₀ : β.app (op ⦋0⦌) (factorVertex ⟨0⟩) ∈ partitionSet hP m)
    (hf₁ : β.app (op ⦋0⦌) (factorVertex ⟨1⟩) ∈ partitionSet hP m) :
    β.app (op ⦋0⦌) (coneVertex 2) ∈ partitionSet hP m := by
  obtain ⟨B, -, hB⟩ := exists_levelRingHom hconn hpush hl S l _ (app_coneVertex T b l β hβ)
  have hB₁ := hB (b 1) (hb 1) he.one_sub h₁ ((DerivedGeometry.coneLeg ⟨1⟩).map β)
    (app_coneLeg_edge T b l β hβ 1)
  have hB₀ := hB (b 0) (hb 0) he h₀ ((DerivedGeometry.coneLeg ⟨0⟩).map β)
    (app_coneLeg_edge T b l β hβ 0)
  rw [map_sub, map_one] at hB₁
  exact mem_partitionSet_of_splitsOff hW _ _ (he.map B) hB₀ hB₁ hf₀ hf₁

include hconn hpush hflat hl in
/-- The split points are local along the cone of an idempotent, as they glue along it. -/
theorem restricts_partitionSet_productCone (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hW : leftFibrations W.hom) (hWp : PreservesFiniteProductsOfPoints W) (m : ℕ) {S : Under S₀}
    (T : Fin 2 → Under S₀) (b : ∀ i, S ⟶ T i) (hb : ∀ i, IsFlatMap (b i).right.hom)
    {e : S.right.obj.homologyZero} (he : IsIdempotentElem e)
    (h₀ : SplitsOff (C := S.right.obj.homologyZero) (C' := (T 0).right.obj.homologyZero)
      (homologyZeroMap (b 0).right.hom) e)
    (h₁ : SplitsOff (C := S.right.obj.homologyZero) (C' := (T 1).right.obj.homologyZero)
      (homologyZeroMap (b 1).right.hom) (1 - e))
    (o : (nerve (AsSmall.{u + 1} (WithInitial J))) _⦋0⦌) :
    Restricts (Over.homMk (nerveMap (WithTerminal.incl
        (C := Discrete (ULift.{u + 1} (Fin 2)))).op) rfl :
      Over.mk (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin 2)))).op ≫
        lift (SSet.const o) (nerveMap (productCone T b)) ≫ coneFamily C) ⟶
      Over.mk (lift (SSet.const o) (nerveMap (productCone T b)) ≫ coneFamily C))
      (Over.mk ((InfinityCat.fullSubcomplex W.left (partitionSet hP m)).ι ≫ W.hom)) := by
  refine SSet.restricts_fullSubcomplex (W := W) _ (partitionSet hP m)
    (restricts_productCone C η hconn hpush hflat hT hW hWp T b hb he h₀ h₁ o) fun d hd v => ?_
  obtain ⟨⟨o⟩, rfl⟩ := ComposableArrows.mk₀_surjective o
  have hfac : ∀ i : Fin 2, d.left.app (op ⦋0⦌) (factorVertex ⟨i⟩) ∈ partitionSet hP m := fun i => by
    have := hd (nerveEquiv.symm (op (Discrete.mk ⟨i⟩)))
    exact (show (nerveMap (WithTerminal.incl
      (C := Discrete (ULift.{u + 1} (Fin 2)))).op).app (op ⦋0⦌)
        (nerveEquiv.symm (op (Discrete.mk ⟨i⟩))) = factorVertex ⟨i⟩ from
      ComposableArrows.ext₀ rfl) ▸ this
  rcases eq_coneVertex_or_factorVertex v with rfl | ⟨⟨i⟩, rfl⟩
  · exact coneVertex_mem_partitionSet hconn hpush hl hW T b hb he h₀ h₁ o d.left (Over.w d)
      (hfac 0) (hfac 1)
  · exact hfac i

/-- An idempotent and its complement are split off by a pair of flat extensions. -/
theorem exists_idempotentPair (S : Under S₀) {e : S.right.obj.homologyZero}
    (he : IsIdempotentElem e) :
    ∃ (T : Fin 2 → Under S₀) (b : ∀ i, S ⟶ T i), (∀ i, IsFlatMap (b i).right.hom) ∧
      SplitsOff (C := S.right.obj.homologyZero) (C' := (T 0).right.obj.homologyZero)
        (homologyZeroMap (b 0).right.hom) e ∧
      SplitsOff (C := S.right.obj.homologyZero) (C' := (T 1).right.obj.homologyZero)
        (homologyZeroMap (b 1).right.hom) (1 - e) := by
  let Q : S.right.obj.homologyZero → ∀ T : Under S₀, (S ⟶ T) → Prop := fun r T b =>
    IsFlatMap b.right.hom ∧ SplitsOff (C := S.right.obj.homologyZero)
      (C' := T.right.obj.homologyZero) (homologyZeroMap b.right.hom) r
  obtain ⟨T, b, h₀, h₁⟩ := exists_pair_of_exists (Q e) (Q (1 - e))
    (exists_idempotentExtension S he) (exists_idempotentExtension S he.one_sub)
  exact ⟨T, b, Fin.forall_fin_two.2 ⟨h₀.1, h₁.1⟩, h₀.2, h₁.2⟩

include hconn hpush hflat hl in
/-- A point split into the opens below `m + 1` becomes one in the last open or one split into those
below `m` on the cone of an idempotent. -/
theorem exists_descentCone_partitionSet (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hW : leftFibrations W.hom) (hWp : PreservesFiniteProductsOfPoints W) {m : ℕ} (hm : m < n)
    (S : Under S₀) (l : WithInitial J) (x : W.left _⦋0⦌)
    (hx : W.hom.app (op ⦋0⦌) x = resolvedPoint ((C.flip.obj l).obj S))
    (hxm : x ∈ partitionSet hP (m + 1)) :
    ∃ (K K' : Over (semifreeIndex S₀)) (g : K ⟶ K') (_ : Mono g.left) (a : K'.left _⦋0⦌),
      SSet.leftAnodyne (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ K'.left) ∧
        K'.hom.app _ a = ComposableArrows.mk₀ (AsSmall.up.obj S) ∧
        (∀ l', Restricts (Over.homMk g.left rfl :
          Over.mk (g.left ≫ lift (SSet.const l') K'.hom ≫ coneFamily C) ⟶
            Over.mk (lift (SSet.const l') K'.hom ≫ coneFamily C))
          (Over.mk ((InfinityCat.fullSubcomplex W.left (partitionSet hP (m + 1))).ι ≫ W.hom))) ∧
        ∀ β : K'.left ⟶ W.left, β ≫ W.hom = lift
            (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj l) :
              (nerve (AsSmall.{u + 1} (WithInitial J))) _⦋0⦌)) K'.hom ≫ coneFamily C →
          β.app _ a = x → ∀ j, (g.left ≫ β).app _ j ∈ partitionSet hP m ∪ P ⟨m, hm⟩ := by
  obtain ⟨A, hA, hAs⟩ := exists_levelRingHom hconn hpush hl S l x hx
  obtain ⟨e, he, heP, heT⟩ := exists_idempotent_of_mem_partitionSet_succ hW hm hxm A hA
  obtain ⟨T, b, hb, hs₀, hs₁⟩ := exists_idempotentPair S he
  refine ⟨Over.mk (nerveMap (WithTerminal.incl
      (C := Discrete (ULift.{u + 1} (Fin 2)))).op ≫ nerveMap (productCone T b)),
    Over.mk (nerveMap (productCone T b)),
    Over.homMk (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin 2)))).op) rfl,
    mono_nerveMap_factors, coneVertex 2,
    leftAnodyne_const_coneVertex, productCone_coneVertex T b,
    restricts_partitionSet_productCone hconn hpush hflat hl hT hW hWp (m + 1) T b
      hb he hs₀ hs₁,
    fun β hβ hβx j => ?_⟩
  obtain ⟨i, hi⟩ := exists_incl_app_eq_factorVertex j
  refine Set.mem_of_eq_of_mem (congrArg (β.app (op ⦋0⦌)) hi) ?_
  let leg : ∀ i : Fin 2, Edge x (β.app (op ⦋0⦌) (factorVertex ⟨i⟩)) := fun i =>
    Edge.mk ((DerivedGeometry.coneLeg ⟨i⟩).map β).edge
      (((DerivedGeometry.coneLeg ⟨i⟩).map β).src_eq.trans hβx)
      ((DerivedGeometry.coneLeg ⟨i⟩).map β).tgt_eq
  match i with
  | 0 => exact Or.inr (heP _ (leg 0) (hAs (b 0) (hb 0) he hs₀ (leg 0)
      (app_coneLeg_edge T b l β hβ 0)))
  | 1 =>
    have h := hAs (b 1) (hb 1) he.one_sub hs₁ (leg 1) (app_coneLeg_edge T b l β hβ 1)
    rw [map_sub, map_one] at h
    exact Or.inl (heT _ (leg 1) h)

include hconn hpush hflat hl in
/-- **One more open.** -/
theorem isLocalAlong_partitionSet_succ (hT : InfinityCat.IsEquivalence (toAnimated k))
    [CategoryTheory.IsPreconnected J] (c : J) (hW : leftFibrations W.hom)
    (hWp : PreservesFiniteProductsOfPoints W) {m : ℕ} (hm : m < n)
    (h₁ : ∀ S, SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶
          Over.mk (resolvedDiagram (C.obj S)))
      (Over.mk ((InfinityCat.fullSubcomplex W.left (partitionSet hP m)).ι ≫ W.hom)))
    (h₂ : ∀ S, SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶
          Over.mk (resolvedDiagram (C.obj S)))
      (Over.mk ((InfinityCat.fullSubcomplex W.left (P ⟨m, hm⟩)).ι ≫ W.hom)))
    (S : Under S₀) :
    SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶
          Over.mk (resolvedDiagram (C.obj S)))
      (Over.mk ((InfinityCat.fullSubcomplex W.left (partitionSet hP (m + 1))).ι ≫ W.hom)) := by
  have := mono_nerveMap_shapeIncl.{u} J
  have hT₁ : ∀ x y, Edge x y → x ∈ partitionSet hP m → y ∈ partitionSet hP m := fun x y d =>
    partitionSet_forward hW x y d
  have hT₂ : ∀ x y, Edge x y → x ∈ P ⟨m, hm⟩ → y ∈ P ⟨m, hm⟩ := fun x y d =>
    (hP _).mem_of_edge d
  have hU : ∀ x y, Edge x y → x ∈ partitionSet hP (m + 1) → y ∈ partitionSet hP (m + 1) :=
    fun x y d => partitionSet_forward hW x y d
  have hV : ∀ x y, Edge x y → x ∈ partitionSet hP m ∪ P ⟨m, hm⟩ →
      y ∈ partitionSet hP m ∪ P ⟨m, hm⟩ := fun x y d hx => hx.imp (hT₁ x y d) (hT₂ x y d)
  have hd₂ : IsDetectedBySpectra W (P ⟨m, hm⟩) := fun _ _ e he =>
    mem_iff_of_isHomeomorph hW (hP _) e he
  let ιU : (InfinityCat.fullSubcomplex W.left (partitionSet hP (m + 1)) : SSet.{u + 1}) ⟶ W.left :=
    (InfinityCat.fullSubcomplex W.left (partitionSet hP (m + 1))).ι
  let W' : Over (animatedAlgebras k : SSet.{u + 1}) := Over.mk (ιU ≫ W.hom)
  let Tr : Set (W'.left _⦋0⦌) := {a | a.1 ∈ partitionSet hP m ∪ P ⟨m, hm⟩}
  have hd : IsDetectedBySpectra W' Tr := fun x y e he =>
    or_congr (isDetectedBySpectra_partitionSet hW m _ _ (e.map ιU) he) (hd₂ _ _ (e.map ιU) he)
  refine isLocalAlong_member_of_locally_mem C c (W := W')
    (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (InfinityCat.leftFibrations_fullSubcomplex_ι _ hU) hW) Tr (fun x y d hx =>
      hV _ _ (d.map ιU) hx)
    (fun T => ?_) (fun T y hy => forall_mem_of_mem hl hconn hd y c hy) (fun T l _ x hx => ?_) S
  · exact isLocalAlong_fullSubcomplex_fullSubcomplex hW hU hV
      (Set.union_subset (partitionSet_mono (Nat.le_succ m))
        (subset_partitionSet (i := ⟨m, hm⟩) (Nat.lt_succ_self m))) _
      (isLocalAlong_union hl hconn c hW _ _ hT₁ hT₂ (isDetectedBySpectra_partitionSet hW m) hd₂
        (h₁ T) (h₂ T))
  · have hx' : W.hom.app (op ⦋0⦌) x.1 = resolvedPoint ((C.flip.obj l).obj T) :=
      (hx.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (coneFamily_at C T) _) _)).trans
        (resolvedDiagram_app (C.obj T) l)
    obtain ⟨K, K', g, hg, a, ha, ha', hr, hmem⟩ := exists_descentCone_partitionSet hconn hpush
      hflat hl hT hW hWp hm T l x.1 hx' ((vertex_mem_fullSubcomplex_iff _).1 x.2)
    exact ⟨K, K', g, hg, a, ha, ha', hr, fun β hβ hβx j =>
      hmem (β ≫ ιU) ((Category.assoc _ _ _).trans hβ) (congrArg Subtype.val hβx) j⟩

end SatakeTheory.RankOne.DerivedGeometry

end
