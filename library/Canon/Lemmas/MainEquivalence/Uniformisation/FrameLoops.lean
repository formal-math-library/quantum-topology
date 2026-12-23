import Canon.Lemmas.MainEquivalence.Torsors.FormExpansions
import Canon.MainEquivalence.FramePoint
import Canon.MainEquivalence.PointValues

/-!
# Loops between rational frames and frames on discs

A rational frame of a bundle on a curve is, on the punctured disc at a point, a given frame on the
disc, moved by exactly one loop. A rational point of the group that moves the rational frame and an
arc that moves the frame on the disc change the loop by their expansions. The linear form of a
covector in another frame on the disc is conjugate to the form in the first one.

## Main definitions and results

* `ClassicalLanglands.RationalFrame.act`, `SatakeTheory.MainEquivalence.DiscFrame.act`: translates.
* `SatakeTheory.MainEquivalence.existsUnique_isLoop`: **the loop between two frames.**
* `SatakeTheory.MainEquivalence.IsLoop.act`, `SatakeTheory.MainEquivalence.isLoop_act_iff`: the loops of
  the translates.
* `SatakeTheory.MainEquivalence.loopForm_act`: **the form of a covector in another frame.**
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  Opposite
open DerivedGeometry.ClassicalPrestack (Covector)
open LanglandsStatement (hopfGroup)
open scoped LaurentSeries

namespace ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The map of the disc to the curve. -/
theorem discMapOver_fst (ht : IsUniformizerAt x t) : discMapOver ht k ≫ fst _ _ = discMap ht := by
  refine (lift_fst _ _).trans (Over.OverMorphism.ext ?_)
  have h : PowerSeries.map (algebraMap k k) = RingHom.id _ := by
    ext; simp
  exact (congrArg (fun f => Spec.map (CommRingCat.ofHom f) ≫ (discMap ht).left) h).trans
    ((congrArg (· ≫ _) (Spec.map_id _)).trans (Category.id_comp _))

/-- The punctured disc at a point lies over the generic point. -/
theorem exists_toGeneric (ht : IsUniformizerAt x t) :
    ∃ q : puncturedDiscOver k k ⟶ genericOver X ⊗ (algSpec (.of k)).obj (op (.of k k)),
      q ≫ genericMap X ▷ _ = puncturedDiscInclusion k k ≫ discMapOver ht k ∧
        q ≫ fst _ _ ≫ genericToSpec X = algHomEquivSpec (FunctionField.expansion ht) := by
  have := CurveBridge.isIntegral X.hom
  have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
  let p : puncturedDiscOver k k ⟶ genericOver X :=
    Over.homMk (Spec.map (CommRingCat.ofHom (FunctionField.expansion ht).toRingHom))
      ((congrArg (_ ≫ ·) (fromSpecStalk_hom X _)).trans
        (Over.w (algHomEquivSpec (FunctionField.expansion ht))))
  have hp : p ≫ genericMap X = puncturedDiscInclusion k k ≫ discMap ht := by
    refine Over.OverMorphism.ext ?_
    have hgen : genericPoint X.left ⤳ ratPointImage x := genericPoint_specializes _
    refine (congrArg (_ ≫ ·) (Scheme.SpecMap_stalkSpecializes_fromSpecStalk hgen).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ _) ((Spec.map_comp _ _).symm.trans
      (Eq.trans (congrArg Spec.map ?_) (Spec.map_comp _ _)))
    exact CommRingCat.hom_ext (RingHom.ext ht.laurentExpansion_algebraMap)
  refine ⟨lift p (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentSeries k)))) ?_),
    hom_ext_fst ?_, ?_⟩
  · exact (congrArg (_ ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)
  · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, hp]
    exact (congrArg (_ ≫ ·) (discMapOver_fst ht)).symm.trans (Category.assoc _ _ _).symm
  · rw [lift_fst_assoc]
    exact Over.OverMorphism.ext (Category.comp_id _)

instance : Mono (genericMap X ▷ (algSpec (.of k)).obj (op (.of k k))) where
  right_cancellation f g h := by
    have := CurveBridge.isIntegral X.hom
    have : Mono (genericMap X).left := inferInstanceAs (Mono (X.left.fromSpecStalk _))
    have : Mono (genericMap X) := Over.mono_of_mono_left _
    refine hom_ext_fst ((cancel_mono (genericMap X)).1 ?_)
    rw [Category.assoc, Category.assoc, ← whiskerRight_fst, reassoc_of% h]

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {E : BunPoint X (hopfGroup k H)}

/-- The translate of a rational frame by a rational point of the group. -/
def RationalFrame.act (s : RationalFrame X E) (a : Points k H (FunctionField X)) :
    RationalFrame X E where
  hom := lift s.hom (fst _ _ ≫ genericToSpec X ≫ algHomEquivSpec a.val.ofConv) ≫ E.torsor.act
  hom_proj := by rw [Category.assoc, E.torsor.act_proj, lift_fst_assoc, s.hom_proj]

/-- The form of a covector depends on the bundle and its section on the disc. -/
theorem Glueing.loopForm_congr {ht : IsUniformizerAt x t} [Algebra.FiniteType k H]
    {A : CommAlgCat.{u} k} {P : SchemeTorsor (hopfGroup k H) ((pointCover ht).off.obj (op A))}
    {p p' : (pointCover ht).meet.obj (op A) ⟶ P.tot}
    {hp : p ≫ P.proj = (pointCover ht).toOff.app (op A)}
    {hp' : p' ≫ P.proj = (pointCover ht).toOff.app (op A)}
    {N : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op A))}
    {o : SchemeTorsor.MapOver ((pointCover ht).offMap.app (op A)) P N}
    {d : (pointCover ht).disc.obj (op A) ⟶ N.tot}
    {hd : d ≫ N.proj = (pointCover ht).discMap.app (op A)}
    {hc : p ≫ o.hom = (pointCover ht).toDisc.app (op A) ≫ d}
    {hc' : p' ≫ o.hom = (pointCover ht).toDisc.app (op A) ≫ d}
    (φ : Covector (X := bunStack X (hopfGroup k H)) ⟨A, N⟩) (v : tangentSpace k H A⸨X⸩) :
    (⟨N, o, d, hd, hc⟩ : Glueing ⟨A, P, p, hp⟩).loopForm φ v =
      (⟨N, o, d, hd, hc'⟩ : Glueing ⟨A, P, p', hp'⟩).loopForm φ v := by
  obtain rfl : p = p' := o.isPullback.hom_ext (hc.trans hc'.symm) (hp.trans hp'.symm)
  rfl

end ClassicalLanglands

namespace SatakeTheory.MainEquivalence

open ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}

/-- An arc of the group as a map of the disc. -/
abbrev arcSection {A : Type u} [CommRing A] [Algebra k A] (c : ArcGroup k H A) :
    discOver k A ⟶ hopfGroup k H :=
  algHomEquivSpec c.val.ofConv

/-- The translate of a frame on the disc by an arc. -/
def DiscFrame.act {E : BunPoint X (hopfGroup k H)} (r : DiscFrame ht E)
    (c : ArcGroup k H E.algebra) : DiscFrame ht E where
  hom := lift r.hom (arcSection c) ≫ E.torsor.act
  hom_proj := by rw [Category.assoc, E.torsor.act_proj, lift_fst_assoc, r.hom_proj]

/-- Two frames on the disc differ by an arc. -/
theorem DiscFrame.exists_act_eq {E : BunPoint X (hopfGroup k H)} (r r' : DiscFrame ht E) :
    ∃ c, r.act c = r' := by
  obtain ⟨g, hg⟩ := E.torsor.exists_lift_comp_act_eq (r.hom_proj.trans r'.hom_proj.symm)
  have hc : arcSection (Points.ofAlgHom k H (algHomEquivSpec.symm g)) = g :=
    algHomEquivSpec.apply_symm_apply g
  refine ⟨Points.ofAlgHom k H (algHomEquivSpec.symm g), ?_⟩
  obtain ⟨r', hr'⟩ := r'
  obtain rfl := (congrArg (fun z => lift r.hom z ≫ E.torsor.act) hc).trans hg
  rfl

variable [IsSmoothProjectiveCurve X.hom]
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  {s : RationalFrame X ⟨.of k k, T⟩} {r : DiscFrame ht ⟨.of k k, T⟩} {g : LoopGroup k H k}

/-- **The loop of the translate of a frame on the disc.** -/
theorem isLoop_act_iff {c : ArcGroup k H k} :
    IsLoop s (r.act c) g ↔ IsLoop s r (ArcGroup.toLoopGroup k H k c * g) := by
  have h : lift (puncturedDiscInclusion k k ≫ (r.act c).hom) (loopSection k H (.of k k) g) ≫ T.act =
      lift (puncturedDiscInclusion k k ≫ r.hom)
        (loopSection k H (.of k k) (ArcGroup.toLoopGroup k H k c * g)) ≫ T.act := by
    rw [loopSection_mul, T.action.act_mul]
    refine congrArg (fun z => lift z (loopSection k H (.of k k) g) ≫ T.act) ?_
    refine Eq.trans ?_ (congrArg (fun z => lift (puncturedDiscInclusion k k ≫ r.hom) z ≫ T.act)
      (loopSection_toLoopGroup k H (.of k k) c)).symm
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T.act) (comp_lift _ _ (arcSection c)))
  exact exists_congr fun q => and_congr_right fun _ => ⟨fun e => e.trans h, fun e => e.trans h.symm⟩

variable [IsAlgClosed k]

/-- **The loop of the translate of a rational frame.** -/
theorem IsLoop.act (h : IsLoop s r g) (a : Points k H (FunctionField X)) :
    IsLoop (s.act a) r (g * pointsMap k H (FunctionField.expansion ht) a) := by
  obtain ⟨q, hq, hs⟩ := h
  obtain ⟨q', hq', he⟩ := exists_toGeneric ht
  obtain rfl : q' = q := (cancel_mono _).1 (hq'.trans hq.symm)
  refine ⟨q', hq, ?_⟩
  have h1 : q' ≫ fst _ _ ≫ genericToSpec X ≫ algHomEquivSpec a.val.ofConv =
      loopSection k H (.of k k) (pointsMap k H (FunctionField.expansion ht) a) := by
    rw [reassoc_of% he]
    exact (algHomEquivSpec_comp _ _).symm
  rw [loopSection_mul, T.action.act_mul, ← hs, ← h1]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T.act) (comp_lift _ _ _))

/-- **On the punctured disc two frames differ by exactly one loop.** -/
theorem existsUnique_isLoop (s : RationalFrame X ⟨.of k k, T⟩) (r : DiscFrame ht ⟨.of k k, T⟩) :
    ∃! g, IsLoop s r g := by
  obtain ⟨q, hq, -⟩ := exists_toGeneric ht
  obtain ⟨g, hg⟩ := T.exists_lift_comp_act_eq (r := puncturedDiscInclusion k k ≫ r.hom)
    (s := q ≫ s.hom) (by
      rw [Category.assoc, Category.assoc, r.hom_proj, s.hom_proj, hq]
      rfl)
  have hc : loopSection k H (.of k k) (Points.ofAlgHom k H (algHomEquivSpec.symm g)) = g :=
    algHomEquivSpec.apply_symm_apply g
  refine ⟨Points.ofAlgHom k H (algHomEquivSpec.symm g), ⟨q, hq, by rw [hc, hg]⟩, ?_⟩
  rintro g' ⟨q', hq', hg'⟩
  obtain rfl : q' = q := (cancel_mono _).1 (hq'.trans hq.symm)
  have h := T.eq_of_lift_comp_act_eq (hg'.symm.trans hg.symm)
  exact Points.toAlgHom_injective (algHomEquivSpec.injective (h.trans hc.symm))

/-- **The form of a covector in another frame on the disc.** -/
theorem loopForm_act [Algebra.FiniteType k H] {E : BunPoint X (hopfGroup k H)}
    (r : DiscFrame ht E) (c : ArcGroup k H E.algebra)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) E)
    (v : tangentSpace k H E.algebra⸨X⸩) : loopForm (r.act c) ξ v =
      loopForm r ξ (tangentAdjoint (ArcGroup.toLoopGroup k H E.algebra c) v) := by
  refine Eq.trans ?_ (Glueing.loopForm_moveArc
    (E := Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj) ξ c v)
  exact Glueing.loopForm_congr ξ v

end SatakeTheory.MainEquivalence

end
