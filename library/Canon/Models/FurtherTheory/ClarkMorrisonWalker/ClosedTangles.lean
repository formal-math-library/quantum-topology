/-
Disoriented tangles without boundary points are disoriented smoothings.
-/
import Canon.Lemmas.ClarkMorrisonWalker.SmoothingRenaming
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.TangleCobordisms

/-!
# Tangles without boundary points

The disoriented cobordism category of tangles with boundary points is, when there are none of these,
the category of disoriented smoothings, before and after the local relations are imposed.

## Main definitions and results

* `FurtherTheory.closedFunctor`, `FurtherTheory.isEquivalence_closedFunctor`.
* `FurtherTheory.TangleCob.closed`, `FurtherTheory.TangleCob.isEquivalence_closed`.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory ClarkMorrisonWalker ClarkMorrisonWalker.DisorientedSurface Sum Function

variable {I O : Type} [IsEmpty I] [IsEmpty O]

/-- A tangle without boundary points, as a closed smoothing. -/
def DisorientedTangle.closed (T : DisorientedTangle I O) : DisorientedSmoothing where
  Circle := T.Circle
  Source := T.Source
  Sink := T.Sink
  interval := (Equiv.sumEmpty _ I).symm.trans (T.interval.trans (Equiv.sumEmpty _ O))

variable {S T U : DisorientedTangle I O}

variable (S T) in
/-- Without boundary points there are no strips. -/
def closedPiece (Z : Type) : TanglePiece S T Z ≃ BoundaryPiece S.closed T.closed Z :=
  (Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr (Equiv.sumEmpty (Z × Bool) (I ⊕ O)))

theorem intervalStep_closed {Z : Type} (σ : S.Mark ⊕ T.Mark → Z) (p q : TanglePiece S T Z) :
    IntervalStep (S := S.closed) (T := T.closed) σ (closedPiece S T Z p) (closedPiece S T Z q) ↔
      TangleStep σ p q := by
  have hS : ∀ y, sidePiece (S := S.closed) (T := T.closed) σ (inl (inr (Equiv.sumEmpty _ O y).1))
      (Equiv.sumEmpty _ O y).2 = closedPiece S T Z (inr (inr (S.endOn (σ ∘ inl) y))) := by
    rintro (y | o)
    exacts [rfl, isEmptyElim o]
  have hT : ∀ y, sidePiece (S := S.closed) (T := T.closed) σ (inr (inr (Equiv.sumEmpty _ O y).1))
      (Equiv.sumEmpty _ O y).2 = closedPiece S T Z (inr (inr (T.endOn (σ ∘ inr) y))) := by
    rintro (y | o)
    exacts [rfl, isEmptyElim o]
  constructor
  · rintro (⟨x, hp, hq⟩ | ⟨x, hp, hq⟩)
    · exact .inl ⟨inl x, (closedPiece S T Z).injective hp,
        (closedPiece S T Z).injective (hq.trans (hS _))⟩
    · exact .inr ⟨inl x, (closedPiece S T Z).injective hp,
        (closedPiece S T Z).injective (hq.trans (hT _))⟩
  · rintro (⟨x | i, rfl, rfl⟩ | ⟨x | i, rfl, rfl⟩)
    exacts [.inl ⟨x, rfl, (hS _).symm⟩, isEmptyElim i, .inr ⟨x, rfl, (hT _).symm⟩, isEmptyElim i]

theorem natCard_closed {Z R : Type} (σ : S.Mark ⊕ T.Mark → Z) (ρ : TanglePiece S T Z → R) (r : R) :
    Nat.card (BoundaryCurveOf (S := S.closed) (T := T.closed) σ (ρ ∘ (closedPiece S T Z).symm) r) =
      Nat.card (TangleCurve σ ρ r) :=
  Nat.card_congr (Quot.congr ((closedPiece S T Z).subtypeEquiv fun p => by simp)
    fun p q => (intervalStep_closed σ p.1 q.1).symm).symm

/-- A surface between tangles without boundary points, as a disoriented surface. -/
def TangleSurface.closed (Y : TangleSurface S T) : DisorientedSurface S.closed T.closed where
  Seam := Y.Seam
  Region := Y.Region
  seamOf := Y.seamOf
  regionOf := Y.regionOf ∘ (closedPiece S T Y.Seam).symm
  regionOf_step p q h := Y.regionOf_step _ _ ((intervalStep_closed Y.seamOf _ _).1 (by
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]))
  euler := Y.euler
  dots := Y.dots
  seam_ends := Y.seam_ends
  exists_genus r := by
    rw [natCard_closed]
    exact Y.exists_genus r

/-- A disoriented surface between smoothings without boundary points, as one between tangles. -/
def ofClosed (Y : DisorientedSurface S.closed T.closed) : TangleSurface S T where
  Seam := Y.Seam
  Region := Y.Region
  seamOf := Y.seamOf
  regionOf := Y.regionOf ∘ closedPiece S T Y.Seam
  regionOf_step p q h := Y.regionOf_step _ _ ((intervalStep_closed Y.seamOf _ _).2 h)
  euler := Y.euler
  dots := Y.dots
  seam_ends := Y.seam_ends
  exists_genus r := by
    obtain ⟨g, hg⟩ := Y.exists_genus r
    refine ⟨g, hg.trans (congrArg (fun n : ℕ => 2 - 2 * (g : ℤ) - n) ?_)⟩
    refine Eq.trans ?_
      (natCard_closed (S := S) (T := T) Y.seamOf (Y.regionOf ∘ closedPiece S T _) r)
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

theorem isHomeomorphic_closed_iff (Y Y' : TangleSurface S T) :
    Y.closed.IsHomeomorphic Y'.closed ↔ Y.IsHomeomorphic Y' := by
  have h : ∀ (eZ : Y.Seam ≃ Y'.Seam) p, (closedPiece S T Y'.Seam).symm
      (Sum.map id (Sum.map id (Prod.map eZ id)) (closedPiece S T Y.Seam p)) =
        Sum.map id (Sum.map id (Sum.map (Prod.map eZ id) id)) p := by
    rintro eZ (c | c | ⟨z, b⟩ | p)
    exacts [rfl, rfl, rfl, isEmptyElim p]
  constructor
  · rintro ⟨eZ, eR, hz, hp, he, hd⟩
    refine ⟨eZ, eR, hz, fun p => ?_, he, hd⟩
    exact (congrArg (fun p => eR (Y.regionOf p))
      ((closedPiece S T _).symm_apply_apply p)).symm.trans
        ((hp (closedPiece S T _ p)).trans (congrArg Y'.regionOf (h eZ p)))
  · rintro ⟨eZ, eR, hz, hp, he, hd⟩
    refine ⟨eZ, eR, hz, fun p => ?_, he, hd⟩
    obtain ⟨p, rfl⟩ := (closedPiece S T _).surjective p
    exact (congrArg (fun p => eR (Y.regionOf p)) ((closedPiece S T _).symm_apply_apply p)).trans
      ((hp p).trans (congrArg Y'.regionOf (h eZ p).symm))

theorem closed_ofClosed (Y : DisorientedSurface S.closed T.closed) :
    (ofClosed Y).closed.IsHomeomorphic Y :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun p => by
    refine (congrArg Y.regionOf ((closedPiece S T _).apply_symm_apply p)).trans ?_
    rcases p with c | c | ⟨z, b⟩ <;> rfl, fun _ => rfl, fun _ => rfl⟩

theorem isHomeomorphic_closed_product (S : DisorientedTangle I O) :
    (TangleSurface.product S).closed.IsHomeomorphic (product S.closed) := by
  refine ⟨Equiv.refl _, (Equiv.refl _).sumCongr (Equiv.sumEmpty _ _), ?_, ?_, ?_, fun _ => rfl⟩
  · rintro (_ | _) <;> rfl
  · rintro (c | c | ⟨s | t, b⟩) <;> rfl
  · rintro (c | (x | i))
    exacts [rfl, rfl, isEmptyElim i]

theorem isHomeomorphic_closed_comp (f : TangleSurface S T) (g : TangleSurface T U) :
    (f.comp g).closed.IsHomeomorphic (f.closed.comp g.closed) := by
  have h : ∀ a b, f.RegionJoined g a b ↔ f.closed.RegionJoined g.closed a b := by
    intro a b
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨⟨m, i⟩ | p, ha, hb⟩
      exacts [⟨m, i, ha, hb⟩, isEmptyElim p]
    · rintro ⟨m, i, ha, hb⟩
      exact ⟨inl (m, i), ha, hb⟩
  let eR : Quot (f.RegionJoined g) ≃ Quot (f.closed.RegionJoined g.closed) := Quot.congrRight h
  refine ⟨Equiv.refl _, eR, ?_, ?_, fun C => ?_, fun C => ?_⟩
  · rintro (m | m) <;> rfl
  · rintro (c | c | ⟨⟨z | z⟩, b⟩) <;> rfl
  · refine congrArg₂ (· - ·)
      (fiberSum_read eR (Sum.elim f.euler g.euler) (Quot.mk _) (Quot.mk _) (fun _ => rfl) C) ?_
    exact (fiberSum_equiv (Equiv.sumEmpty (T.Source × Bool) I) eR (fun _ => (1 : ℤ))
      (f.closed.middleRegion g.closed) (f.middleRegion g)
      (by rintro (x | i); exacts [rfl, isEmptyElim i]) C).symm
  · exact fiberSum_read eR (Sum.elim f.dots g.dots) (Quot.mk _) (Quot.mk _) (fun _ => rfl) C

/-- The cobordism of smoothings of a cobordism of tangles without boundary points. -/
def TangleCobordism.closed (f : TangleCobordism S T) : DisorientedCobordism S.closed T.closed :=
  Quotient.lift (fun Y => DisorientedCobordism.mk Y.closed)
    (fun Y Y' h => Quotient.sound ((isHomeomorphic_closed_iff Y Y').2 h)) f

theorem TangleCobordism.bijective_closed :
    Bijective (closed : TangleCobordism S T → DisorientedCobordism S.closed T.closed) := by
  constructor
  · intro f g
    refine Quotient.inductionOn₂ f g fun Y Y' h => ?_
    exact sound ((isHomeomorphic_closed_iff Y Y').1 (Quotient.exact h))
  · intro f
    induction f using Quotient.ind with
    | _ Y => exact ⟨mk (ofClosed Y), Quotient.sound (closed_ofClosed Y)⟩

variable (I O) in
/-- Every smoothing is a tangle without boundary points. -/
theorem DisorientedTangle.surjective_closed :
    Surjective (closed : DisorientedTangle I O → DisorientedSmoothing) := fun T =>
  ⟨⟨T.Circle, T.Source, T.Sink,
    (Equiv.sumEmpty _ I).trans (T.interval.trans (Equiv.sumEmpty _ O).symm)⟩, rfl⟩

variable (I O) in
/-- Cobordisms of tangles without boundary points are disoriented cobordisms. -/
def closedFunctor : DisorientedTangle I O ⥤ DisorientedSmoothing where
  obj := DisorientedTangle.closed
  map := TangleCobordism.closed
  map_id S := Quotient.sound (isHomeomorphic_closed_product S)
  map_comp f g := Quotient.inductionOn₂ f g fun Y Z =>
    Quotient.sound (isHomeomorphic_closed_comp Y Z)

instance isEquivalence_closedFunctor : (closedFunctor I O).IsEquivalence where
  faithful := ⟨fun h => TangleCobordism.bijective_closed.1 h⟩
  full := ⟨fun f => TangleCobordism.bijective_closed.2 f⟩
  essSurj := ⟨fun T => by
    obtain ⟨S, rfl⟩ := DisorientedTangle.surjective_closed I O T
    exact ⟨S, ⟨Iso.refl _⟩⟩⟩

/-! ### The local relations -/

/-- The isomorphism of a renaming of smoothings, before the relations are imposed. -/
def renamingIso {A B : DisorientedSmoothing} (σ : SmoothingIso A B) : A ≅ B where
  hom := DisorientedCobordism.mk ((product A).carry (.refl A) σ)
  inv := DisorientedCobordism.mk ((product A).carry σ (.refl A))
  hom_inv_id := Quotient.sound ((carry_comp_carry _ _ _ _ _).trans
    (((isHomeomorphic_product_comp _).carry _ _).trans (carry_refl _)))
  inv_hom_id := Quotient.sound ((carry_comp_carry _ _ _ _ _).trans
    (((isHomeomorphic_product_comp _).carry _ _).trans (product_carry_self σ)))

/-- Curves beside a tangle without boundary points are curves beside a smoothing. -/
def besideRenaming (T : DisorientedTangle I O) (M : DisorientedSmoothing) :
    SmoothingIso (T.closed.disjointUnion M) (T.beside M).closed where
  circle := Equiv.refl _
  source := Equiv.refl _
  sink := Equiv.refl _
  interval_source := by
    have h : ∀ y : T.Sink × Bool ⊕ O, Equiv.sumEmpty _ O ((besideSide _ _ _).symm (inl y)) =
        (Equiv.sumProdDistrib T.Sink M.Sink Bool).symm (inl (Equiv.sumEmpty _ O y)) := by
      rintro (y | o)
      exacts [rfl, isEmptyElim o]
    rintro (s | s) b
    exacts [h _, rfl]

/-- A picture beside a product of tangles without boundary points is one beside a product. -/
theorem closed_insert (T : DisorientedTangle I O) {M : DisorientedSmoothing}
    (P : DisorientedSurface M DisorientedSmoothing.empty) :
    TangleCobordism.closed (.mk ((TangleSurface.product T).insert P)) =
      ((renamingIso (besideRenaming T M)).inv ≫ DisorientedCobordism.mk (P.insertPicture T.closed) :
        (T.beside M).closed ⟶ T.closed) := by
  refine Quotient.sound (IsHomeomorphic.trans ?_ (IsHomeomorphic.symm (((IsHomeomorphic.rfl' _).comp
    (carry_refl _).symm).trans ((carry_comp_carry _ _ _ _ _).trans
      ((isHomeomorphic_product_comp _).carry _ _)))))
  refine ⟨Equiv.refl _, ((Equiv.refl _).sumCongr (Equiv.sumEmpty _ I)).sumCongr (Equiv.refl _),
    ?_, ?_, ?_, ?_⟩
  · rintro (((s | s) | (t | t)) | (s | t)) <;> rfl
  · rintro ((c | c) | c | ⟨(s | t) | z, b⟩) <;> rfl
  · rintro ((c | (x | i)) | r)
    exacts [rfl, rfl, isEmptyElim i, rfl]
  · rintro ((c | (x | i)) | r)
    exacts [rfl, rfl, isEmptyElim i, rfl]

section linear

variable {R : Type} [CommRing R]

/-- Combinations of cobordisms of tangles without boundary points are combinations of disoriented
cobordisms. -/
def closedMap : (Free.of R S ⟶ Free.of R T) →ₗ[R] (Free.of R S.closed ⟶ Free.of R T.closed) :=
  Finsupp.lmapDomain R R TangleCobordism.closed

theorem closedMap_single (f : TangleCobordism S T) (c : R) :
    closedMap (Finsupp.single f c : Free.of R S ⟶ Free.of R T) = Finsupp.single f.closed c :=
  Finsupp.mapDomain_single

theorem bijective_closedMap :
    Bijective (closedMap : (Free.of R S ⟶ Free.of R T) → (Free.of R S.closed ⟶ _)) :=
  ⟨Finsupp.mapDomain_injective TangleCobordism.bijective_closed.1,
    Finsupp.mapDomain_surjective TangleCobordism.bijective_closed.2⟩

theorem closedMap_id : closedMap (𝟙 (Free.of R S)) = 𝟙 (Free.of R S.closed) :=
  Finsupp.mapDomain_single.trans (congrArg (fun f => Finsupp.single f (1 : R))
    ((closedFunctor I O).map_id S))

theorem closedMap_comp (f : Free.of R S ⟶ Free.of R T) (g : Free.of R T ⟶ Free.of R U) :
    closedMap (f ≫ g) = closedMap f ≫ closedMap g := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => rw [Preadditive.add_comp, map_add, map_add, hf, hf', Preadditive.add_comp]
  | single a c =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g g' hg hg' => rw [Preadditive.comp_add, map_add, map_add, hg, hg', Preadditive.comp_add]
    | single b d =>
      refine (congrArg closedMap (Free.single_comp_single R _ a b c d)).trans ?_
      refine Finsupp.mapDomain_single.trans (Eq.symm ?_)
      refine (congrArg₂ (· ≫ ·) Finsupp.mapDomain_single Finsupp.mapDomain_single).trans ?_
      exact (Free.single_comp_single R _ _ _ c d).trans
        (congrArg (fun f => Finsupp.single f _) ((closedFunctor I O).map_comp a b).symm)

/-- The isomorphism of a renaming of smoothings, among combinations of cobordisms. -/
def renamingFree {A B : DisorientedSmoothing} (σ : SmoothingIso A B) : Free.of R A ≅ Free.of R B :=
  (Free.embedding R DisorientedSmoothing).mapIso (renamingIso σ)

/-- An inserted combination of pictures is one inserted beside a smoothing. -/
theorem closedMap_insertRelation (T : DisorientedTangle I O) (r : LocalCombination R) :
    closedMap (insertRelation T r) =
      (renamingFree (besideRenaming T r.1)).inv ≫ glueRelation T.closed r := by
  obtain ⟨M, q⟩ := r
  induction q using Finsupp.induction_linear with
  | zero =>
    have h₁ : insertRelation T ⟨M, (0 : _ →₀ R)⟩ = 0 := Finsupp.mapDomain_zero
    have h₂ : glueRelation T.closed ⟨M, (0 : _ →₀ R)⟩ = 0 := Finsupp.mapDomain_zero
    rw [h₁, h₂, map_zero, Limits.comp_zero]
  | add q q' hq hq' =>
    have h₁ : insertRelation T ⟨M, q + q'⟩ = insertRelation T ⟨M, q⟩ + insertRelation T ⟨M, q'⟩ :=
      Finsupp.mapDomain_add
    have h₂ : glueRelation T.closed ⟨M, q + q'⟩ =
        glueRelation T.closed ⟨M, q⟩ + glueRelation T.closed ⟨M, q'⟩ := Finsupp.mapDomain_add
    rw [h₁, h₂, map_add, hq, hq', Preadditive.comp_add]
  | single P e =>
    refine (congrArg closedMap Finsupp.mapDomain_single).trans ((closedMap_single _ e).trans ?_)
    refine Eq.symm ((congrArg ((renamingFree (besideRenaming T M)).inv ≫ ·)
      Finsupp.mapDomain_single).trans ((Free.single_comp_single R _ _ _ 1 e).trans ?_))
    rw [one_mul]
    exact congrArg (fun f => Finsupp.single f e) (closed_insert T P).symm

/-- **Without boundary points the same combinations vanish.** -/
theorem closedMap_mem_relationSpan_iff {rels : Set (LocalCombination R)}
    (z : Free.of R S ⟶ Free.of R T) :
    closedMap z ∈ relationSpan rels _ _ ↔ z ∈ tangleSpan rels _ _ := by
  constructor
  · suffices h : ∀ w ∈ relationSpan rels (Free.of R S.closed) (Free.of R T.closed),
        ∃ z ∈ tangleSpan rels (Free.of R S) (Free.of R T), closedMap z = w by
      intro hz
      obtain ⟨z', hz', h⟩ := h _ hz
      exact bijective_closedMap.1 h ▸ hz'
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨r, hr, T', f, g, rfl⟩ := hw
      obtain ⟨A, rfl⟩ := DisorientedTangle.surjective_closed I O T'
      obtain ⟨f', hf⟩ := bijective_closedMap.2 (f ≫ (renamingFree (besideRenaming A r.1)).hom)
      obtain ⟨g', hg⟩ := bijective_closedMap.2 g
      refine ⟨f' ≫ insertRelation A r ≫ g', Submodule.subset_span ⟨r, hr, A, f', g', rfl⟩, ?_⟩
      rw [closedMap_comp, closedMap_comp, hf, hg, closedMap_insertRelation]
      simp
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', ha, rfl⟩ := ha
      obtain ⟨b', hb, rfl⟩ := hb
      exact ⟨a' + b', add_mem ha hb, map_add _ _ _⟩
    | smul c a _ ha =>
      obtain ⟨a', ha, rfl⟩ := ha
      exact ⟨c • a', Submodule.smul_mem _ c ha, map_smul _ _ _⟩
  · intro hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r, hr, A, f, g, rfl⟩ := hz
      rw [closedMap_comp, closedMap_comp, closedMap_insertRelation]
      exact Submodule.subset_span ⟨r, hr, A.closed,
        closedMap f ≫ (renamingFree (besideRenaming A r.1)).inv, closedMap g, by simp⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

theorem relationRel_closedMap_iff (ω : Rˣ) (f g : Free.of R S ⟶ Free.of R T) :
    relationRel ω (closedMap f) (closedMap g) ↔ tangleRel I O ω f g := by
  show closedMap f - closedMap g ∈ _ ↔ _
  rw [← map_sub]
  exact closedMap_mem_relationSpan_iff _

variable (I O R) in
/-- Combinations of cobordisms of tangles without boundary points, as combinations of disoriented
cobordisms. -/
def closedFree : Free R (DisorientedTangle I O) ⥤ Free R DisorientedSmoothing where
  obj T := Free.of R (DisorientedTangle.closed T)
  map := closedMap
  map_id _ := closedMap_id
  map_comp := closedMap_comp

variable (I O) (ω : Rˣ)

/-- Without boundary points the morphisms between tangles are those between smoothings. -/
def TangleCob.closed : TangleCob I O ω ⥤ DisCob R ω :=
  CategoryTheory.Quotient.lift _ (closedFree I O R ⋙ DisCob.classFunctor R ω) fun _ _ f g h =>
    CategoryTheory.Quotient.sound _ ((relationRel_closedMap_iff ω f g).2 h)

/-- **Without boundary points the category is that of disoriented smoothings.** -/
theorem TangleCob.isEquivalence_closed : (TangleCob.closed I O ω).IsEquivalence where
  faithful := ⟨by
    rintro ⟨S⟩ ⟨T⟩ ⟨f⟩ ⟨g⟩ h
    exact CategoryTheory.Quotient.sound _ ((relationRel_closedMap_iff ω f g).1
      ((CategoryTheory.Quotient.functor_map_eq_iff (relationRel ω) _ _).1 h))⟩
  full := ⟨by
    rintro ⟨S⟩ ⟨T⟩ ⟨f⟩
    obtain ⟨g, rfl⟩ := bijective_closedMap.2 f
    exact ⟨(classFunctor I O ω).map g, rfl⟩⟩
  essSurj := ⟨fun ⟨X⟩ => by
    obtain ⟨S, rfl⟩ := DisorientedTangle.surjective_closed I O X
    exact ⟨(classFunctor I O ω).obj S, ⟨Iso.refl _⟩⟩⟩

end linear

end FurtherTheory

end
