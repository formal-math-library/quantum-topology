import Canon.Lemmas.DerivedGeometry.MappingPrestack.TriplesEnd
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Affine

/-!
# Composition with pairs, checked on slices of a base

Let `z : Z ⟶ K` and `h : K ⟶ L` be maps, `m : M ⟶ K` and `p : W ⟶ Z` left fibrations and `c₀` a
map over `Z` from the pairs of a point of `M` and a point of `Z` to `W`.  It sends maps `T ⟶ M`
over `K` to maps `T ×_K Z ⟶ W` over `Z`.  Suppose that every vertex of `L` is the image of an
initial vertex of a left fibration `S` over `L` for whose base change `T = S ×_L K` this is a weak
equivalence.  Then it is one for `T = K`.  For `K` and `L` both equal to the base of `z` this is
the pointwise criterion.

The reason is that maps from `S ×_L K` to `M` are maps from `S` to the pushforward of `M` along
`h`, which is a left fibration, and likewise for `W`.

## Main results

* `SatakeTheory.CoarseFunctor.isWeakEquivalence_pairsPush_of_slices`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction InfinityCat InfinityCat.mappingFibration

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {K L Z W M : SSet.{u}} {z : Z ⟶ K} {p : W ⟶ Z} {m : M ⟶ K}

/-- **Deformations over the base do not matter.**  Let `i : T' ⟶ T` over `K` have a retraction and
a deformation over constant paths of `K`.  Then composition with a map out of pairs is a weak
equivalence on maps out of `T` as soon as it is one on maps out of `T'`, and conversely. -/
theorem isWeakEquivalence_pairsPush_iff_of_deformation (c₀ : pullback m z ⟶ W)
    (hc₀ : c₀ ≫ p = pullback.snd m z) {T T' : Over K} (i : T' ⟶ T) (r : T ⟶ T')
    (hr : i.left ≫ r.left = 𝟙 _) (H : T.left ⊗ Δ[1] ⟶ T.left) (h₀ : SSet.ι₀ ≫ H = 𝟙 _)
    (h₁ : SSet.ι₁ ≫ H = r.left ≫ i.left) (hH : H ≫ T.hom = fst _ _ ≫ T.hom) :
    HigherCat.IsWeakEquivalence (pairsPush c₀ hc₀ T) ↔
      HigherCat.IsWeakEquivalence (pairsPush c₀ hc₀ T') := by
  have w₁ : HigherCat.IsWeakEquivalence (mapOver.precomp i.left (Over.w i) m) :=
    isWeakEquivalence_precomp_of_deformation m i.left (Over.w i) r.left (Over.w r) hr H h₀ h₁ hH
  have w₂ : HigherCat.IsWeakEquivalence
      (mapOver.precomp (pairsMap i.left (Over.w i) z) (pullback.lift_snd _ _ _) p) := by
    refine isWeakEquivalence_precomp_of_deformation p _ _ (pairsMap r.left (Over.w r) z)
      (pullback.lift_snd _ _ _) ?_ (cylinderPair T.hom z Δ[1] ≫ pairsMap H hH z) ?_ ?_ ?_
    · rw [pairsMap_comp]
      refine pullback.hom_ext ?_ ?_
      · rw [pairsMap, pullback.lift_fst, hr, Category.comp_id, Category.id_comp]
      · rw [pairsMap, pullback.lift_snd, Category.id_comp]
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, pairsMap, pullback.lift_fst, cylinderPair,
          pullback.lift_fst_assoc, Category.id_comp]
        refine Eq.trans ?_ ((congrArg (pullback.fst T.hom z ≫ ·) h₀).trans (Category.comp_id _))
        simp only [← Category.assoc]
        refine congrArg (· ≫ H) ?_
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
      · rw [Category.assoc, Category.assoc, pairsMap, pullback.lift_snd, cylinderPair,
          pullback.lift_snd, SSet.ι₀_fst_assoc, Category.id_comp]
    · rw [pairsMap_comp]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, pairsMap, pullback.lift_fst, cylinderPair,
          pullback.lift_fst_assoc, pairsMap, pullback.lift_fst, ← h₁, ← Category.assoc,
          ← Category.assoc]
        refine congrArg (· ≫ H) ?_
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
      · rw [Category.assoc, Category.assoc, pairsMap, pullback.lift_snd, cylinderPair,
          pullback.lift_snd, SSet.ι₁_fst_assoc, pairsMap, pullback.lift_snd]
    · rw [Category.assoc, pairsMap, pullback.lift_snd, cylinderPair, pullback.lift_snd]
  have key := pairsPush_naturality c₀ hc₀ i
  constructor
  · intro h
    exact w₁.of_comp_left (key ▸ h.comp w₂)
  · intro h
    exact w₂.of_comp_right (key ▸ w₁.comp h)

/-- The triples of a cylinder are natural in the ends. -/
theorem cylinderTriple_endMap {T : SSet.{u}} (q : T ⟶ L) (j : Z ⟶ K) (h : K ⟶ L) (A : SSet.{u}) :
    cylinderTriple q (j ≫ h) A ≫ endMap (fst T A ≫ q) j rfl =
      (endMap q j rfl ▷ A) ≫ cylinderTriple q h A := by
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, endMap_point, cylinderTriple_point, Category.assoc, cylinderTriple_point]
    apply CartesianMonoidalCategory.hom_ext <;> simp [endMap_point]
  · rw [Category.assoc, endMap_arrow, cylinderTriple_arrow, Category.assoc, cylinderTriple_arrow,
      whiskerRight_fst_assoc, endMap_arrow]
  · rw [Category.assoc, endMap_end, ← Category.assoc, cylinderTriple_end, Category.assoc,
      Category.assoc, cylinderTriple_end, whiskerRight_fst_assoc, endMap_end]

/-- A point of the pushforward of `m`, an arrow out of its image in `L` and a point of `Z` over the
end of the arrow give a pair: the value of the point of the pushforward at the arrow and the image
of the point of `Z`, and the point of `Z`. -/
def valuePair (h : K ⟶ L) (z : Z ⟶ K) (m : M ⟶ K) :
    arrowTriples (endsPushforward h m).hom (z ≫ h) ⟶ pullback m z :=
  pullback.lift (endMap (endsPushforward h m).hom z rfl ≫
      endsPushforward.adjunctMap (𝟙 (endsPushforward h m))) (tripleEnd _ _)
    (by rw [Category.assoc, endsPushforward.adjunctMap_comp, endMap_end])

/-- The triples with an end in `Z`, as pairs of a triple with an end in `K` and a point of `Z`. -/
abbrev endPairs (h : K ⟶ L) (z : Z ⟶ K) (T : Over L) :
    arrowTriples T.hom (z ≫ h) ⟶ pullback (tripleEnd T.hom h) z :=
  pullback.lift (endMap T.hom z rfl) (tripleEnd _ _) (endMap_end _ _ _)

/-- **Composition with pairs on the triples of `T`** is composition with a map out of triples, on
maps from `T` to the pushforward. -/
theorem triplesPush_valuePair (h : K ⟶ L) (c₀ : pullback m z ⟶ W)
    (hc₀ : c₀ ≫ p = pullback.snd m z) (T : Over L) :
    triplesPush (valuePair h z m ≫ c₀)
        (by rw [Category.assoc, hc₀]; exact pullback.lift_snd _ _ _) T =
      endsPushforward.curriedMap h m T ≫ pairsPush c₀ hc₀ (Over.mk (tripleEnd T.hom h)) ≫
        mapOver.precomp (endPairs h z T) (pullback.lift_snd _ _ _) p := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun f ↦ Subtype.ext ?_
  refine (triplesPush_app_val _ _ T f).trans ?_
  let a := endsPushforward.adjunctMap (endsPushforward.cylinderHom f)
  have ha : a = arrowTriplesMap f.1 f.2 h ≫ endsPushforward.adjunctMap (𝟙 (endsPushforward h m)) :=
    (congrArg endsPushforward.adjunctMap (Category.comp_id _)).symm.trans
      (endsPushforward.adjunctMap_naturality (endsPushforward.cylinderHom f) _)
  have hb : (cylinderTriple T.hom h _ ≫ a) ≫ m = fst _ _ ≫ tripleEnd T.hom h :=
    ((endsPushforward.curriedMap h m T).app n f).2
  change _ = (endPairs h z T ▷ _) ≫ cylinderPair (tripleEnd T.hom h) z _ ≫
    pairsMap (cylinderTriple T.hom h _ ≫ a) hb z ≫ c₀
  simp only [← Category.assoc]
  refine congrArg (· ≫ c₀) (pullback.hom_ext ?_ ?_)
  · simp only [Category.assoc, valuePair, pullback.lift_fst, pairsMap]
    rw [← Category.assoc (arrowTriplesMap f.1 f.2 (z ≫ h)), arrowTriplesMap_endMap, Category.assoc,
      ← ha, ← Category.assoc, cylinderTriple_endMap, cylinderPair, pullback.lift_fst_assoc]
    simp only [← Category.assoc]
    refine congrArg (· ≫ a) (congrArg (· ≫ cylinderTriple T.hom h _) ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
    simp only [whiskerRight_fst, Category.assoc, lift_fst, whiskerRight_fst_assoc]
    exact congrArg (fst _ _ ≫ ·) (pullback.lift_fst _ _ _).symm
  · simp only [Category.assoc, valuePair, pullback.lift_snd, pairsMap, cylinderPair,
      arrowTriplesMap_end, cylinderTriple_end, whiskerRight_fst_assoc]

/-- The triples with an end in `Z` are the pairs of a triple with an end in `K` and a point of `Z`
over it. -/
instance (h : K ⟶ L) (z : Z ⟶ K) (T : Over L) : IsIso (endPairs h z T) := by
  let g : pullback (tripleEnd T.hom h) z ⟶ arrowTriples T.hom (z ≫ h) :=
    triplesLift _ _ (pullback.fst _ _ ≫ triplePoint _ _) (pullback.fst _ _ ≫ tripleArrow _ _)
      (pullback.snd _ _)
      ((Category.assoc _ _ _).trans ((congrArg (pullback.fst _ _ ≫ ·) (triplePoint_comp _ _)).trans
        (Category.assoc _ _ _).symm))
      (by rw [Category.assoc, tripleArrow_comp, pullback.condition_assoc])
  have hg : g ≫ endMap T.hom z rfl = pullback.fst _ _ := by
    refine triples_ext ?_ ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (endMap_point _ _ _)).trans
        (triplesLift_point _ _ _ _ _ _ _))
    · rw [Category.assoc, endMap_arrow]
      exact triplesLift_arrow _ _ _ _ _ _ _
    · rw [Category.assoc, endMap_end, ← Category.assoc, pullback.condition]
      exact congrArg (· ≫ z) (triplesLift_end _ _ _ _ _ _ _)
  refine ⟨g, triples_ext ?_ ?_ ?_, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, triplesLift_point, pullback.lift_fst_assoc, endMap_point, Category.id_comp]
  · rw [Category.assoc, triplesLift_arrow, pullback.lift_fst_assoc, endMap_arrow, Category.id_comp]
  · rw [Category.assoc, triplesLift_end, pullback.lift_snd, Category.id_comp]
  · rw [Category.assoc, pullback.lift_fst, hg, Category.id_comp]
  · rw [Category.assoc, pullback.lift_snd, triplesLift_end, Category.id_comp]

/-- Composition with pairs on the triples of `T` is a weak equivalence as soon as composition of
maps from `T` to the pushforward is, and conversely. -/
theorem isWeakEquivalence_pairsPush_tripleEnd_iff (h : K ⟶ L) (c₀ : pullback m z ⟶ W)
    (hc₀ : c₀ ≫ p = pullback.snd m z) (T : Over L) :
    HigherCat.IsWeakEquivalence (pairsPush c₀ hc₀ (Over.mk (tripleEnd T.hom h))) ↔
      HigherCat.IsWeakEquivalence (triplesPush (valuePair h z m ≫ c₀)
        (by rw [Category.assoc, hc₀]; exact pullback.lift_snd _ _ _) T) := by
  have w : HigherCat.IsWeakEquivalence
      (mapOver.precomp (endPairs h z T) (pullback.lift_snd _ _ _) p) :=
    isWeakEquivalence_precomp_of_deformation p _ _ (inv (endPairs h z T))
      (by rw [IsIso.inv_comp_eq]; exact (pullback.lift_snd _ _ _).symm) (IsIso.hom_inv_id _)
      (fst _ _) (SSet.ι₀_fst _) ((SSet.ι₁_fst _).trans (IsIso.inv_hom_id _).symm) rfl
  have w' := HigherCat.isWeakEquivalence_of_isIso (endsPushforward.curriedMap h m T)
  rw [triplesPush_valuePair h c₀ hc₀]
  exact ⟨fun hw ↦ w'.comp (hw.comp w), fun hw ↦ w.of_comp_right (w'.of_comp_left hw)⟩

/-- Composition with pairs on the base change of a left fibration is a weak equivalence as soon
as it is one on its triples, and conversely. -/
theorem isWeakEquivalence_pairsPush_baseChange_iff (h : K ⟶ L) (c₀ : pullback m z ⟶ W)
    (hc₀ : c₀ ≫ p = pullback.snd m z) (T : Over L) (hT : SSet.leftFibrations T.hom) :
    HigherCat.IsWeakEquivalence (pairsPush c₀ hc₀ (Over.mk (tripleEnd T.hom h))) ↔
      HigherCat.IsWeakEquivalence (pairsPush c₀ hc₀ (Over.mk (pullback.snd T.hom h))) := by
  obtain ⟨r, H, hr, hr', h₀, h₁, hH⟩ := exists_deformation_over_ends T.hom h hT
  exact isWeakEquivalence_pairsPush_iff_of_deformation c₀ hc₀
    (T := Over.mk (tripleEnd T.hom h)) (T' := Over.mk (pullback.snd T.hom h))
    (Over.homMk (constTriple T.hom h) (constTriple_end _ _)) (Over.homMk r hr) hr' H h₀ h₁ hH

/-- Composition with pairs on isomorphic objects over `K`. -/
theorem isWeakEquivalence_pairsPush_iff_of_iso (c₀ : pullback m z ⟶ W)
    (hc₀ : c₀ ≫ p = pullback.snd m z) {T T' : Over K} (i : T' ≅ T) :
    HigherCat.IsWeakEquivalence (pairsPush c₀ hc₀ T) ↔
      HigherCat.IsWeakEquivalence (pairsPush c₀ hc₀ T') :=
  isWeakEquivalence_pairsPush_iff_of_deformation c₀ hc₀ i.hom i.inv
    (congrArg CommaMorphism.left i.hom_inv_id) (fst _ _) (SSet.ι₀_fst _)
    ((SSet.ι₁_fst _).trans (congrArg CommaMorphism.left i.inv_hom_id).symm) rfl

/-- **Composition with pairs, checked on slices.**  If every vertex of `L` lies under an initial
vertex of a left fibration `S` over `L` such that composition with pairs is a weak equivalence on
the base change of `S` to `K`, then it is one on `K`, that is on sections. -/
theorem isWeakEquivalence_pairsPush_of_slices [SSet.Quasicategory L] (hm : SSet.leftFibrations m)
    (hp : SSet.leftFibrations p) (h : K ⟶ L) (c₀ : pullback m z ⟶ W)
    (hc₀ : c₀ ≫ p = pullback.snd m z)
    (H : ∀ l : L _⦋0⦌, ∃ (S K₁ : SSet.{u}) (r : S ⟶ L) (s : Δ[0] ⟶ S) (k : K₁ ⟶ S) (j : K₁ ⟶ K),
      SSet.leftFibrations r ∧ SSet.leftAnodyne s ∧ s ≫ r = SSet.const l ∧ IsPullback k j r h ∧
      HigherCat.IsWeakEquivalence (pairsPush c₀ hc₀ (Over.mk j))) :
    HigherCat.IsWeakEquivalence (pairsPush c₀ hc₀ (Over.mk (𝟙 K))) := by
  have hL : SSet.leftFibrations (𝟙 L) := fun _ _ _ _ ↦ inferInstance
  have e : Over.mk (𝟙 K) ≅ Over.mk (pullback.snd (𝟙 L) h) :=
    (Over.isoMk (asIso (pullback.snd (𝟙 L) h)) (Category.comp_id _)).symm
  rw [← isWeakEquivalence_pairsPush_iff_of_iso c₀ hc₀ e]
  refine (isWeakEquivalence_pairsPush_baseChange_iff h c₀ hc₀ (Over.mk (𝟙 L)) hL).1 ?_
  rw [isWeakEquivalence_pairsPush_tripleEnd_iff]
  refine isWeakEquivalence_triplesPush (endsPushforward.leftFibrations_hom hm) hp _ _ (fun l ↦ ?_) _
  obtain ⟨S, K₁, r, s, k, j, hr, hs, hsl, sq, hw⟩ := H l
  have hw' := (isWeakEquivalence_pairsPush_tripleEnd_iff h c₀ hc₀ (Over.mk r)).1
    ((isWeakEquivalence_pairsPush_baseChange_iff h c₀ hc₀ (Over.mk r) hr).2
      ((isWeakEquivalence_pairsPush_iff_of_iso c₀ hc₀ (Over.isoMk sq.isoPullback.symm
        sq.isoPullback_inv_snd : Over.mk (pullback.snd r h) ≅ Over.mk j)).1 hw))
  have : Mono s := SplitMono.mono
    ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have w₁ := (endsPushforward.leftFibrations_hom (z := h) hm).isWeakEquivalence_precomp s hs hsl
  have w₂ := (endsPushforward.leftFibrations_hom (z := z ≫ h) hp).isWeakEquivalence_precomp s hs hsl
  have hφ := (HigherCat.isWeakEquivalence_of_isIso _).of_comp_right hw'
  exact HigherCat.IsWeakEquivalence.comp (w₁.of_comp_left (hφ.comp w₂))
    (HigherCat.isWeakEquivalence_of_isIso _)

end SatakeTheory.CoarseFunctor
