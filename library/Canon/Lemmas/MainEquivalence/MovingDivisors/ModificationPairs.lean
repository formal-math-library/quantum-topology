import Canon.Lemmas.MainEquivalence.MovingDivisors.BaseExtension
import Canon.Lemmas.MainEquivalence.MovingDivisors.PartModifications
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.OffPoints

/-!
# Modifications as pairs of bundles that agree on a part

Let a part of the product of a curve with an affine scheme `S` be the complement of the graphs of
some points.  The modifications at these points are pairs of bundles with an isomorphism of their
restrictions to the part, and so are the maps of modifications.

## Main results

* `SatakeTheory.MainEquivalence.exists_heckeMapOfPart_eq`: maps of modifications.
* `SatakeTheory.MainEquivalence.exists_hom_heckePointOfPart`: modifications.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.MainEquivalence

/-- Two squares that follow each other, after an isomorphism. -/
theorem comp_square_of_comp {C : Type*} [Category* C] {a a₁ a₂ a₃ b b₁ b₂ d : C} {r : a ⟶ a₁}
    {m' : a₁ ⟶ a₂} {s : a₂ ⟶ b₂} {q : b₂ ⟶ d} {q' : a₂ ⟶ a₃} {t : a₃ ⟶ d} {s₀ : a ⟶ b}
    {r' : b ⟶ b₁} {m : b₁ ⟶ b₂} {s₁ : a₁ ⟶ b₁} (h₁ : s ≫ q = q' ≫ t)
    (h₂ : r ≫ s₁ = s₀ ≫ r') (h : ((r ≫ m') ≫ q') ≫ t = s₀ ≫ (r' ≫ m) ≫ q) :
    r ≫ (m' ≫ s) ≫ q = r ≫ (s₁ ≫ m) ≫ q := by
  simpa [h₁, reassoc_of% h₂] using h

/-- Maps of modifications of pairs. -/
theorem comp_modification {C : Type*} [Category* C] {a a₁ a₂ a₃ b b₁ b₂ d : C} {r : a ⟶ a₁}
    {q : a₁ ⟶ a₂} {q' : a₂ ⟶ a₃} {o : a ⟶ a₃} {t : a₃ ⟶ d} {r' : b ⟶ b₁} {s : b₁ ⟶ b₂}
    {s' : b₂ ⟶ d} {o' : b ⟶ d} {n : a₂ ⟶ b₂} {l : a ⟶ b} (ho : r ≫ q ≫ q' = o)
    (ho' : r' ≫ s ≫ s' = o') (ht : q' ≫ t = n ≫ s') (h : r ≫ q ≫ n = l ≫ r' ≫ s) :
    o ≫ t = l ≫ o' := by
  subst ho ho'
  simpa [ht] using congrArg (· ≫ s') h

section Off

variable {k : CommRingCat.{u}} {S : CommAlgCat.{u} k} {U X G : Over (Spec k)} [GrpObj G]
  [IsSeparated X.hom] {p : U ⟶ (algSpec k).obj (op S)} {v : U ⟶ X} {I : Type u} [Fintype I]
  {x : I → ((algSpec k).obj (op S) ⟶ X)} (c : graphsComplement x ⟶ U)
  (hc : c ≫ lift v p = graphsComplementι x)

/-- The part over an algebra is the complement of the points. -/
theorem isIso_offToPart [IsIso c] {A : CommAlgCat.{u} k} (f : S ⟶ A) :
    IsIso (offToPart c hc f) := by
  have h₀ : lift v p = inv c ≫ graphsComplementι x := (IsIso.eq_inv_comp c).2 hc
  have : Mono (lift v p) := h₀ ▸ mono_comp _ _
  have hf : familyPullbackToCurve v f ≫ X ◁ (algSpec k).map f.op =
      Limits.pullback.fst p _ ≫ lift v p := by
    ext1
    · simp [familyPullbackToCurve]
    · simp [familyPullbackToCurve, Limits.pullback.condition]
  obtain ⟨l, hl⟩ := SatakeTheory.CoarseFunctor.exists_lift_graphsComplement
    (x := fun i => (algSpec k).map f.op ≫ x i) (familyPullbackToCurve v f) fun q => by
      rw [← preimage_graphsComplementOpens]
      have h : (X ◁ (algSpec k).map f.op).left ((familyPullbackToCurve v f).left q) =
          (graphsComplementι x).left ((inv c).left ((Limits.pullback.fst p _).left q)) :=
        congrArg (fun f => f.left q) (hf.trans (congrArg (_ ≫ ·) h₀))
      show (X ◁ (algSpec k).map f.op).left ((familyPullbackToCurve v f).left q) ∈
        graphsComplementOpens x
      rw [h]
      exact ((inv c).left ((Limits.pullback.fst p _).left q)).2
  have h₁ : Mono (familyPullbackToCurve (p := p) v f) := ⟨fun a b e => by
    refine familyPullback_hom_ext ((cancel_mono (lift v p)).1 ?_) ?_
    · rw [Category.assoc, Category.assoc, ← hf, reassoc_of% e]
    · simpa [familyPullbackToCurve] using congrArg (· ≫ snd _ _) e⟩
  refine ⟨l, graphsComplement.hom_ext ?_, (cancel_mono (familyPullbackToCurve v f)).1 ?_⟩
  · rw [Category.assoc, hl, offToPart_toCurve, Category.id_comp]
  · rw [Category.assoc, offToPart_toCurve, hl, Category.id_comp]

variable {P Q P' Q' : BunPoint X G} {f : S ⟶ P.algebra} {g : S ⟶ Q.algebra}
  (m : PartialBundle.restriction (p := p) v Q g ⟶ PartialBundle.restriction v P f)
  {f' : S ⟶ P'.algebra} {g' : S ⟶ Q'.algebra}
  (m' : PartialBundle.restriction (p := p) v Q' g' ⟶ PartialBundle.restriction v P' f')
  (a : P ⟶ P') (ha : f ≫ a.map = f') (b : Q ⟶ Q') (hb : g ≫ b.map = g')

variable (P f) in
/-- The restriction of a bundle off the points maps to that on the part. -/
def offToRestriction : MapOver (offToPart c hc f) (P.torsor.pullback (graphsComplementι _))
    (PartialBundle.restriction (p := p) v P f).torsor :=
  (MapOver.idMap P.torsor rfl).restrict (offToPart c hc f)
    ((offToPart_toCurve c hc _).trans (Category.comp_id _).symm)

/-- The map of bundles off the points is a composite. -/
theorem offMapOfPart_hom_eq : (offMapOfPart c hc m).hom =
    ((offToRestriction c hc P f).hom ≫ m.torsor.hom) ≫
      Q.torsor.pullbackFst (familyPullbackToCurve v g) := by
  unfold offMapOfPart
  apply eq_of_heq
  apply heq_comp rfl rfl rfl ?_ .rfl
  apply heq_comp <;> rfl

/-- The part of a map of bundles off the points. -/
theorem restrict_offToPart_comp (h' : ∀ i, (algSpec k).map f'.op ≫ x i =
      (algSpec k).map a.map.op ≫ (algSpec k).map f.op ≫ x i) :
    (offToRestriction c hc P' f').hom ≫
        (PartialBundle.restrictionMap (p := p) v a ha).torsor.hom =
      (a.torsor.restrict (graphsComplementMap _ _ _ h') (graphsComplementMap_ι _ _ _ _)).hom ≫
        (offToRestriction c hc P f).hom := by
  have e := offToPart_naturality c hc a.map ha h'
  have h := MapOver.restrict_compOver (MapOver.idMap P'.torsor rfl) a.torsor (Category.id_comp _)
    (offToPart c hc f') (familyPullbackMap p a.map ha) _ rfl
    ((offToPart_toCurve c hc _).trans (Category.comp_id _).symm)
    (familyPullbackMap_toCurve v a.map ha)
    (by rw [e, Category.assoc, offToPart_toCurve, graphsComplementMap_ι])
  have h₁ := MapOver.restrict_compOver a.torsor (MapOver.idMap P.torsor rfl) (Category.comp_id _)
    (graphsComplementMap _ _ _ h') (offToPart c hc f) _ e.symm (graphsComplementMap_ι _ _ _ _)
    ((offToPart_toCurve c hc _).trans (Category.comp_id _).symm)
    (by rw [e, Category.assoc, offToPart_toCurve, graphsComplementMap_ι])
  have h₂ : (MapOver.idMap P'.torsor rfl).compOver a.torsor (Category.id_comp _) =
      a.torsor.compOver (MapOver.idMap P.torsor rfl) (Category.comp_id _) :=
    MapOver.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
  exact comp_eq_comp_of_heq (h.symm.trans ((congrArg (fun z => (MapOver.restrict z _ _).hom)
    h₂).trans h₁)) rfl rfl rfl rfl .rfl .rfl .rfl .rfl

omit [IsSeparated X.hom] in
/-- Maps of bundles on a part over the same map of algebras. -/
theorem partialBundle_hom_proj {A B : PartialBundle p G} {m n : A ⟶ B}
    (h : PartialBundle.Hom.map m = PartialBundle.Hom.map n) :
    (PartialBundle.Hom.torsor m).hom ≫ A.torsor.proj =
      (PartialBundle.Hom.torsor n).hom ≫ A.torsor.proj := by
  rw [(PartialBundle.Hom.torsor m).isPullback.w, (PartialBundle.Hom.torsor n).isPullback.w]
  simp only [h]

/-- The map off the points determines the one on the part. -/
theorem restrictionMap_comp_eq [IsIso c] (h₀ : b.map ≫ m'.map = m.map ≫ a.map)
    (h' : ∀ i, (algSpec k).map f'.op ≫ x i =
      (algSpec k).map a.map.op ≫ (algSpec k).map f.op ≫ x i)
    (h : (offMapOfPart c hc m').hom ≫ b.torsor.hom =
      (a.torsor.restrict (graphsComplementMap _ _ _ h') (graphsComplementMap_ι _ _ _ _)).hom ≫
        (offMapOfPart c hc m).hom) :
    PartialBundle.restrictionMap (p := p) v b hb ≫ m' =
      m ≫ PartialBundle.restrictionMap (p := p) v a ha := by
  have := isIso_offToPart c hc f'
  have : IsIso (offToRestriction c hc P' f').hom :=
    (offToRestriction c hc P' f').isPullback.isIso_fst_of_isIso
  rw [offMapOfPart_hom_eq, offMapOfPart_hom_eq] at h
  refine PartialBundle.Hom.ext h₀ ((Q.torsor.isPullback_pullbackFst _).hom_ext
    ((cancel_epi (offToRestriction c hc P' f').hom).1 ?_) ?_)
  · rw [PartialBundle.comp_torsor_hom, PartialBundle.comp_torsor_hom]
    refine eq_of_heq (HEq.trans ?_ ((heq_of_eq (comp_square_of_comp (m' := m'.torsor.hom)
      (m := m.torsor.hom) (PartialBundle.restrictionMap_hom_fst (p := p) v b hb)
      (comp_eq_comp_of_heq (restrict_offToPart_comp c hc a ha h')
        rfl rfl rfl rfl .rfl .rfl .rfl .rfl)
      (eq_of_heq (HEq.trans ?_ ((heq_of_eq h).trans ?_))))).trans ?_))
    all_goals (repeat' with_reducible apply heq_comp) <;> rfl
  · exact partialBundle_hom_proj h₀

/-- The map to the modified bundle is an isomorphism. -/
theorem isIso_toModified [IsIso m] : IsIso (toModified c hc m) := by
  have := (bunStack X G).isStronglyCocartesian (toModified c hc m)
  have : IsIso ((bunStack X G).p.map (toModified c hc m)) :=
    inferInstanceAs (IsIso ((PartialBundle.toAlgebra p G).map m))
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (bunStack X G).p
    ((bunStack X G).p.map (toModified c hc m)) (toModified c hc m)

/-- The map to the modified bundle of a pair is inverse to that to the second bundle. -/
theorem toModified_comp_app
    (y : (fiberProduct (restrictBundles p G v) (restrictBundles p G v)).obj) :
    toModified c hc (P := y.fst.fst) (Q := y.snd.fst) (f := y.fst.snd.2 ≫ y.fst.iso.inv)
      (g := y.snd.snd.2 ≫ y.snd.iso.inv) y.iso.inv ≫
        (partModificationsModified G c hc).toNatTrans.app y = 𝟙 _ := by
  have := isIso_toModified c hc (P := y.fst.fst) (Q := y.snd.fst)
    (f := y.fst.snd.2 ≫ y.fst.iso.inv) (g := y.snd.snd.2 ≫ y.snd.iso.inv) y.iso.inv
  exact IsIso.hom_inv_id _

omit [IsSeparated X.hom] in
include ha in
/-- Maps of the second bundles of pairs lie over the base. -/
theorem comp_map_of_square [IsIso m'] (h : b.map ≫ m'.map = m.map ≫ a.map) : g ≫ b.map = g' := by
  have : IsIso m'.map := inferInstanceAs (IsIso ((PartialBundle.toAlgebra p G).map m'))
  have h₁ : g ≫ m.map = f := m.base_map
  have h₂ : g' ≫ m'.map = f' := m'.base_map
  refine (cancel_mono m'.map).1 ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) h).trans ?_))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.map) h₁).trans (ha.trans h₂.symm))

/-- **Maps of the modifications come from maps of pairs.** -/
theorem exists_heckeMapOfPart_eq [IsIso c]
    (μ : heckePointOfPart c hc m ⟶ heckePointOfPart c hc m') (h₁ : (heckeSource X G I).map μ = a)
    (h₂ : b ≫ toModified c hc m' = toModified c hc m ≫ (heckeModified X G I).map μ) :
    ∃ h : PartialBundle.restrictionMap (p := p) v b hb ≫ m' =
      m ≫ PartialBundle.restrictionMap (p := p) v a ha,
      heckeMapOfPart c hc m m' a ha b hb h = μ := by
  subst h₁
  have h₀ : b.map ≫ m'.map = m.map ≫ HeckePoint.Hom.map μ := congrArg BunPoint.Hom.map h₂
  have ht : Q'.torsor.pullbackFst (X ◁ (algSpec k).map m'.map.op) ≫ b.torsor.hom =
      (HeckePoint.Hom.target μ).hom ≫ Q.torsor.pullbackFst (X ◁ (algSpec k).map m.map.op) :=
    congrArg (fun z => (BunPoint.Hom.torsor z).hom) h₂
  have h := restrictionMap_comp_eq c hc m m' _ ha b hb h₀ (HeckePoint.Hom.points_eq μ) (by
    refine comp_eq_comp_of_heq (comp_modification (heckePointOfPart_modification c hc m')
      (heckePointOfPart_modification c hc m)
      (comp_eq_comp_of_heq ht rfl rfl rfl rfl .rfl .rfl .rfl .rfl) (eq_of_heq (HEq.trans ?_
        ((heq_of_eq (HeckePoint.Hom.modification_comm μ)).trans ?_))))
      rfl rfl rfl rfl .rfl .rfl .rfl .rfl
    all_goals (repeat' with_reducible apply heq_comp) <;> rfl)
  refine ⟨h, heckePointOfPart_hom_ext c hc m rfl rfl ?_⟩
  exact (heckeMapOfPart_target c hc m m' _ ha b hb h).trans ht

/-- **Modifications at the points come from pairs.** -/
theorem exists_hom_heckePointOfPart [IsIso c] {R : CommAlgCat.{u} k} (f : S ⟶ R)
    {P Q : SchemeTorsor G (X ⊗ (algSpec k).obj (op R))}
    (η : P.pullback (graphsComplementι fun i => (algSpec k).map f.op ≫ x i) ≅
      Q.pullback (graphsComplementι _)) :
    ∃ (m : PartialBundle.restriction (p := p) v (⟨R, Q⟩ : BunPoint X G) f ⟶
        PartialBundle.restriction (p := p) v (⟨R, P⟩ : BunPoint X G) f)
      (μ : (⟨R, _, P, Q, η⟩ : HeckePoint X G I) ⟶ heckePointOfPart c hc m), m.map = 𝟙 R ∧
        (heckeSource X G I).map μ = 𝟙 (⟨R, P⟩ : BunPoint X G) ∧
        (heckeModified X G I).map μ = toModified c hc m := by
  have := isIso_offToPart c hc f
  have hl : inv (offToPart c hc f) ≫ graphsComplementι _ = familyPullbackToCurve v f ≫ 𝟙 _ :=
    (IsIso.inv_comp_eq _).2 (by rw [Category.comp_id, offToPart_toCurve])
  let n : MapOver (familyPullbackToCurve v f) (P.pullback (familyPullbackToCurve v f)) Q :=
    (((MapOver.idMap P rfl).restrict (inv (offToPart c hc f)) hl).comp (.ofIso η)).compOver
      (.ofPullback Q _) (by rw [Category.comp_id, hl, Category.comp_id])
  let m : PartialBundle.restriction (p := p) v (⟨R, Q⟩ : BunPoint X G) f ⟶
      PartialBundle.restriction (p := p) v (⟨R, P⟩ : BunPoint X G) f :=
    ⟨𝟙 R, Category.comp_id _, (MapOver.ofPullback Q (familyPullbackToCurve v f)).lift n
      (familyPullbackMap p (𝟙 R) (Category.comp_id _)) (by
        rw [familyPullbackMap_id, Category.id_comp])⟩
  have hi (i : I) : (algSpec k).map f.op ≫ x i =
      (algSpec k).map (𝟙 R : R ⟶ R).op ≫ (algSpec k).map f.op ≫ x i := by simp
  have h₁ : X ◁ (algSpec k).map (𝟙 R : R ⟶ R).op = 𝟙 _ := by
    rw [op_id, CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id]
  have e := MapOver.restrict_compOver (MapOver.idMap P rfl) (MapOver.idMap P rfl)
    ((Category.id_comp _).trans h₁.symm) (offToPart c hc f) (inv (offToPart c hc f))
    (graphsComplementMap _ _ _ hi) (graphsComplement.hom_ext (by
      rw [IsIso.hom_inv_id, Category.id_comp, graphsComplementMap_ι, h₁, Category.comp_id]))
    ((offToPart_toCurve c hc _).trans (Category.comp_id _).symm) hl
    (graphsComplementMap_ι _ _ _ hi)
  have h₂ : (MapOver.idMap P rfl).compOver (MapOver.idMap P rfl)
      ((Category.id_comp _).trans h₁.symm) = MapOver.idMap P h₁ := MapOver.ext (Category.comp_id _)
  rw [h₂] at e
  have h₃ := MapOver.lift_hom_fst (MapOver.ofPullback Q (familyPullbackToCurve v f)) n
    (familyPullbackMap p (𝟙 R) (Category.comp_id _)) (by
      rw [familyPullbackMap_id, Category.id_comp])
  refine ⟨m, ⟨𝟙 R, hi, .idMap P h₁, .ofPullback Q _, (heckePointOfPart_modification c hc m).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans ?_))⟩, rfl, rfl, rfl⟩
  exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm).trans
    (congrArg (· ≫ η.hom.hom ≫ Q.pullbackFst (graphsComplementι _)) e.symm)

end Off

end SatakeTheory.MainEquivalence

end
