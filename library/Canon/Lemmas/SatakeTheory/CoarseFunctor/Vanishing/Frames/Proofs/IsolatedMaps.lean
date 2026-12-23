import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.IsolatedPoint
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.ClopenCrystals
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.DiagonalMorphisms

/-!
# An isolated point is open and closed

Restriction of sheaves to a locus that is cut out together with its complement is full.  Among the
finite subsets in which a point `x` is isolated, the subset `{x}` is such a locus.  So maps of
sheaves extend from it, on the framed prestacks.

## Main results

* `SatakeTheory.full_restrictTo`: open and closed loci.
* `SatakeTheory.CoarseFunctor.FramedFamily.full_pointToIsolated`: the isolated point.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Pretriangulated Opposite Simplicial SSet
open InfinityCat DerivedGeometry LanglandsSpectral FurtherNotions
open DerivedGeometry.Prestack (algebraPoints sheafPullback subprestackMap isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (CutOut deRhamSet)
open SatakeTheory.Tori (AcyclicOver restrictTo)

noncomputable section

namespace SatakeTheory

/-- An exact functor that kills a direct summand is full on morphisms out of an object if it is on
morphisms out of the other summand. -/
theorem exists_map_eq_of_split {C D : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* D]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] {R : C ⥤ D} (hR : IsExactFunctor R) {T : Triangle C}
    (hT : T ∈ distTriang C) (h₀ : Subsingleton (T.obj₃ ⟶ T.obj₁))
    (h₁ : Subsingleton (T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁)) (hz : IsZero (R.obj T.obj₃)) {G : C}
    (hb : Function.Surjective fun c : T.obj₁ ⟶ G => R.map c) (g : R.obj T.obj₂ ⟶ R.obj G) :
    ∃ f, R.map f = g := by
  obtain ⟨r, hr : T.mor₁ ≫ r = 𝟙 _⟩ := (bijective_mor₁_comp hT h₀ h₁).2 (𝟙 _)
  obtain ⟨c, hc : R.map c = _⟩ := hb (R.map T.mor₁ ≫ g)
  obtain ⟨δ, h⟩ := hR T hT
  have hi : IsIso (R.map T.mor₁) := (Triangle.isZero₃_iff_isIso₁ _ h).1 hz
  refine ⟨r ≫ c, ?_⟩
  rw [← cancel_epi (R.map T.mor₁), ← hc, ← R.map_comp, ← Category.assoc, hr, Category.id_comp]

variable {k : Type u} [Field k]

section

variable {W : ClassicalPrestack k} {S O : Set W.obj}

/-- **Restriction of sheaves to an open and closed locus is full.** -/
theorem full_restrictTo [CharZero k] {U : Prestack k} (hS : CutOut W S O) (hO : CutOut W O S)
    (t : U ⟶ W.deRham) : (restrictTo t hS).Full where
  map_surjective {M G} g := by
    have hC := isStableCategory_qcoh U
    have := hC.quasicategory
    let := hoPreadditive hC
    let := suspensionHasShift hC
    have := hasZeroObject_hoFunctor hC.exists_zero
    have := fun m => additive_shiftFunctor_hoFunctor hC m
    let := cofiberPretriangulated hC (suspensionShiftIso hC)
    obtain ⟨T, hT, rfl, h₁, h₃, -, -⟩ :=
      hS.exists_triangle t (suspensionShiftIso hC) (fun _ => Iff.rfl) M
    exact exists_map_eq_of_split (C := SheafHomotopy U) (isExactFunctor_sheafHomotopyMap
        (subprestackMap _ (Prestack.subprestack.preimage_closed hS.deRhamSet_closed t))) hT
      (AcyclicOver.subsingleton_hom_of_cutOut hO h₃ h₁)
      (AcyclicOver.subsingleton_hom_of_cutOut hO
        (Tori.AcyclicOver.negShift hS.deRhamSet_closed h₃) h₁)
      (AcyclicOver.isZero_restrictTo hS h₃) (AcyclicOver.bijective_map hS h₁ G).2 g

open scoped Classical in
/-- Let maps to points over algebras that are not zero keep and reflect a set of points.  Then the
set and its complement are cut out, up to points over zero algebras. -/
theorem cutOut_of_nontrivial
    (hS : ∀ {a b : W.obj}, (a ⟶ b) → Nontrivial (W.p.obj b) → (a ∈ S ↔ b ∈ S)) :
    CutOut W {a | Nontrivial (W.p.obj a) → a ∈ S} {a | Nontrivial (W.p.obj a) → a ∉ S} := by
  intro a _
  refine ⟨if a ∈ S then ∅ else {1}, fun b φ _ => ?_⟩
  by_cases hb : Nontrivial (W.p.obj b)
  · rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← hS φ hb]
    split_ifs with haS <;> simp [haS, hb]
  · have := not_nontrivial_iff_subsingleton.1 hb
    exact ⟨iff_of_true (fun h => (hb h).elim) fun _ _ => Subsingleton.elim _ _,
      iff_of_true (fun h => (hb h).elim) (Subsingleton.elim _ _)⟩

end

namespace CoarseFunctor

/-- The points of the image of a map of functors. -/
theorem range_functorDeRham_map {F G : CommAlgCat.{u} k ⥤ Type u} (α : F ⟶ G) :
    Set.range ((Prestack.Hom.points ((functorDeRham k).map α)).app (op ⦋0⦌)) =
      deRhamSet (ClassicalPrestack.ofFunctor G) {a | ∃ y, α.app a.1 y = a.2} := by
  refine Set.eq_of_subset_of_subset ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨(nerveEquiv z.1.1).2, rfl⟩
  · rintro ⟨⟨w, A⟩, h⟩ hz
    obtain ⟨⟨R, a⟩, rfl⟩ := nerveEquiv.symm.surjective w
    obtain ⟨y, rfl⟩ : ∃ y, α.app R y = a := hz
    exact ⟨⟨(nerveEquiv.symm ⟨R, y⟩, A), h⟩, rfl⟩

/-- Over the zero ring a scheme has one point. -/
theorem subsingleton_algebraPoints (X : Over (Spec (CommRingCat.of k))) {R : CommAlgCat.{u} k}
    (hR : Subsingleton R) : Subsingleton ((algebraPoints X).obj R) :=
  have : IsEmpty ((algSpec (CommRingCat.of k)).rightOp.obj R).unop.left :=
    inferInstanceAs (IsEmpty (PrimeSpectrum R))
  ⟨fun _ _ => Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)⟩

namespace FramedFamily

variable {X : Over (Spec (CommRingCat.of k))} (x : (algebraPoints X).sections)

/-- The subset `{x}`, among the subsets in which `x` is isolated. -/
def onlyPoint : Set (ClassicalPrestack.ofFunctor (isolated x).obj.index).obj :=
  {a | ∃ y, (pointToIsolated x).hom.index.app a.1 y = a.2}

theorem mem_onlyPoint_iff {a : (ClassicalPrestack.ofFunctor (isolated x).obj.index).obj} :
    a ∈ onlyPoint x ↔ ∀ q ∈ a.2.1.1, q = x.1 a.1 := by
  refine ⟨?_, fun h => ⟨PUnit.unit, Subtype.ext (Subtype.ext (Set.Subset.antisymm ?_ h))⟩⟩
  · rintro ⟨y, hy⟩ q hq
    rw [← hy] at hq
    exact hq
  · rintro _ rfl
    exact a.2.2.1

/-- Over algebras that are not zero, a subset is `{x}` if its image is. -/
theorem mem_onlyPoint_iff_of_hom
    {a b : (ClassicalPrestack.ofFunctor (isolated x).obj.index).obj} (φ : a ⟶ b)
    (hb : Nontrivial b.1) : a ∈ onlyPoint x ↔ b ∈ onlyPoint x := by
  rw [mem_onlyPoint_iff, mem_onlyPoint_iff]
  obtain ⟨R', s'⟩ := b
  obtain ⟨(f : a.1 ⟶ R'), rfl : (isolated x).obj.index.map f a.2 = s'⟩ := φ
  refine ⟨?_, fun h q hq => (a.2.2.2 q hq).resolve_right fun h' => ?_⟩
  · rintro h _ ⟨q, hq, rfl⟩
    rw [h q hq]
    exact x.2 f
  · exact h' R' f hb (h _ ⟨q, hq, rfl⟩)

/-- Over the zero ring `{x}` is the only subset. -/
theorem onlyPoint_eq : onlyPoint x = {a | Nontrivial a.1 → a ∈ onlyPoint x} := by
  refine Set.Subset.antisymm (fun a ha _ => ha) fun a ha => ?_
  by_cases h : Nontrivial a.1
  · exact ha h
  · have := subsingleton_algebraPoints X (not_nontrivial_iff_subsingleton.1 h)
    exact (mem_onlyPoint_iff x).2 fun _ _ => Subsingleton.elim _ _

variable [CharZero k] {W E : Prestack k} (e : E ⟶ W) (he : leftFibrations (Prestack.Hom.points e))

/-- **Maps of sheaves extend from the point** to the subsets in which it is isolated. -/
theorem full_pointToIsolated :
    (sheafPullback ((framedSpreads x e he).map (pointToIsolated x))).Full := by
  let N := ClassicalPrestack.ofFunctor (isolated x).obj.index
  let f := (pointToIsolated x).hom
  have h₁ : CutOut N (onlyPoint x) {a | Nontrivial (N.p.obj a) → a ∉ onlyPoint x} :=
    (congrArg (CutOut N · _) (onlyPoint_eq x)).mpr
      (cutOut_of_nontrivial (mem_onlyPoint_iff_of_hom x))
  have h₂ : CutOut N {a | Nontrivial (N.p.obj a) → a ∉ onlyPoint x} (onlyPoint x) := by
    have h := cutOut_of_nontrivial (W := N) (S := (onlyPoint x)ᶜ)
      fun φ hb => not_congr (mem_onlyPoint_iff_of_hom x φ hb)
    simp only [Set.mem_compl_iff, not_not] at h
    exact (congrArg (CutOut N _) (onlyPoint_eq x)).mpr h
  let a : (functorDeRham k).obj (point x).obj.index ⟶ N.deRham := (functorDeRham k).map f.index
  have ha : IsDiscreteLeftFibration (Prestack.Hom.points a) :=
    (Prestack.isDiscreteLeftFibration_functorDeRham _).of_comp
      ((Prestack.Hom.points_proj a).symm ▸ Prestack.isDiscreteLeftFibration_functorDeRham _)
  obtain ⟨i, hi⟩ := exists_iso_subprestack ha
    (b := (functorDeRham k).map { app _ := ↾fun _ => PUnit.unit })
    (((functorDeRham k).map_comp _ _).symm.trans ((functorDeRham k).map_id _))
    (Prestack.subprestack.preimage_closed h₁.deRhamSet_closed (𝟙 N.deRham))
    (range_functorDeRham_map f.index)
  let p (A : FramedFamily x) :
      (framedSpreads x e he).obj A ⟶ (functorDeRham k).obj A.obj.index :=
    (forgetFrame _ (pointValue x W) e he).app A ≫ spreadOver.toBase X W (familyMap X A.obj.subset)
  obtain ⟨F, hF, h⟩ := Tori.exists_sheafPullback_eq_of_isPullback h₁ i hi (f := p (point x))
    (b := (framedSpreads x e he).map (pointToIsolated x)) (p := p (isolated x))
    ((isPullback_forgetFrame (pointValue x W) e he (pointToIsolated x)).paste_vert
      (spreadOver.isPullback_shrink_toBase W f.index (SubsetFamily.toKind_subset _) f.subset_le))
  exact h ▸ @Functor.Full.comp _ _ _ _ _ _ _ F (full_restrictTo h₁ h₂ _) inferInstance

end FramedFamily

end CoarseFunctor

end SatakeTheory

end
