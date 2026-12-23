import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyCover
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyKan
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.VerticalArrows
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitTransitivity
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial

/-!
# Extending sections relative to faces along vertical arrows

Sections which send a class `W` of arrows to equivalences are given on the image of a full
subcategory and on finitely many further full subcategories. When `W` is vertical data for the
subcategory and for its trace on each intersection of the further ones, such a section extends to
the whole category.

The proof is an induction on the lattice of subcomplexes of the nerve: restriction of families to
a subcomplex is a fibration, a trivial one from the intersections by vertical data, and trivial
fibrations glue, compose and cancel.

## Main results

* `Canon.NerveSection.IsVerticalData.isTrivialRestriction`
* `Canon.NerveSection.exists_extension_of_isVerticalData`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon.NerveSection

variable {I D D₀ : Type} [SmallCategory I] [SmallCategory D] [SmallCategory D₀] {G : D ⥤ I}
  {F : I ⥤ SSet.{u}} {W : MorphismProperty D}

/-- Sending `W` to equivalences is invariant along invertible families. -/
theorem isInvariant_invertsArrows (hF : ∀ i, SSet.Quasicategory (F.obj i)) {X X' : SSet.{0}}
    (χ : X ⟶ nerve D) (φ : X' ⟶ X) (P' : NerveSection (φ ≫ χ ≫ nerveMap G) F → Prop) :
    IsInvariant (χ ≫ nerveMap G) F (InvertsArrows W χ) φ P' := by
  intro t ht _ r r' hr e he
  let ω : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  have hω : ∀ i, (Δ[1] : SSet.{0}).δ i ω = SSet.stdSimplex.obj₀Equiv.symm (![1, 0] i) := fun i ↦
    SSet.stdSimplex.objEquiv.injective (by ext j; fin_cases i <;> fin_cases j <;> rfl)
  have hσ : ∀ {Y : SSet.{0}} (y : Y _⦋0⦌),
      Y.σ 0 y = Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y := fun {Y} y ↦
    congrArg (fun g ↦ (ConcreteCategory.hom (Y.map (Quiver.Hom.op g))) y)
      (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
  have hiff := isEquivalenceEdge_atParam_iff (t := t) (e := e) (b := ω) hF
    fun x ↦ ht (X.σ 0 x, ω) ⟨x, hσ x⟩
  have key : ∀ a : Fin 2, InvertsPair t e ((Δ[1] : SSet.{0}).σ 0
      (SSet.stdSimplex.obj₀Equiv.symm a)) ↔
        InvertsPair t e ((Δ[1] : SSet.{0}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 0)) := fun a ↦ by
    fin_cases a
    · rfl
    · exact hω 1 ▸ hω 0 ▸ hiff.symm
  obtain ⟨r, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective r
  obtain ⟨r', rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective r'
  exact InvertsPair.congr rfl (hσ _)
    ((key r').2 ((key r).1 (InvertsPair.congr rfl (hσ _).symm (hr e he))))

variable (G F W) in
/-- The families over a subcomplex of the nerve which send `W` to equivalences. -/
abbrev invertingFamilies (S : (nerve D).Subcomplex) : SSet.{u} :=
  familySpace (S.ι ≫ nerveMap G) F (InvertsArrows W S.ι)

/-- Restriction of families sending `W` to equivalences to a smaller subcomplex. -/
def invertingRestriction {S T : (nerve D).Subcomplex} (h : S ≤ T) :
    invertingFamilies G F W T ⟶ invertingFamilies G F W S :=
  familyMap (SSet.Subcomplex.homOfLE h) fun _ hs e he ↦
    hs ((SSet.Subcomplex.homOfLE h).app _ e) he

variable (G F W) in
/-- Restriction of families sending `W` to equivalences from `T` to `S` is a trivial fibration. -/
def IsTrivialRestriction (S T : (nerve D).Subcomplex) : Prop :=
  ∃ h : S ≤ T, (MorphismProperty.monomorphisms SSet.{u}).rlp
    (invertingRestriction (G := G) (F := F) (W := W) h)

/-- Restriction to the same subcomplex is trivial. -/
theorem isTrivialRestriction_refl (S : (nerve D).Subcomplex) :
    IsTrivialRestriction G F W S S := by
  refine ⟨le_rfl, fun _ _ i _ ↦ ⟨fun {f v} sq ↦ CommSq.HasLift.mk' ⟨v, ?_, ?_⟩⟩⟩
  · exact sq.w.symm
  · rfl

namespace IsTrivialRestriction

variable {S T U : (nerve D).Subcomplex}

/-- Trivial restrictions compose. -/
theorem trans (h₁ : IsTrivialRestriction G F W S T) (h₂ : IsTrivialRestriction G F W T U) :
    IsTrivialRestriction G F W S U := by
  obtain ⟨h, hp⟩ := h₁
  obtain ⟨h', hq⟩ := h₂
  exact ⟨h.trans h', MorphismProperty.comp_mem _ _ _ hq hp⟩

/-- A restriction through which a trivial restriction factors, followed by a trivial one, is
trivial. -/
theorem cancel (hF : ∀ i, SSet.Quasicategory (F.obj i)) (h₁ : IsTrivialRestriction G F W S T)
    (h₂ : IsTrivialRestriction G F W S U) (h : T ≤ U) : IsTrivialRestriction G F W T U := by
  obtain ⟨hST, hp⟩ := h₁
  obtain ⟨hSU, hq⟩ := h₂
  refine ⟨h, ?_⟩
  have : SSet.KanComplex (invertingFamilies G F W T) :=
    kanComplex_familySpace hF fun t ht ↦
      isInvariant_invertsArrows hF T.ι (⊥ : (T : SSet).Subcomplex).ι (fun _ ↦ True) t ht
        fun _ ↦ trivial
  have : Fibration (invertingRestriction (G := G) (F := F) (W := W) h) :=
    fibration_familyMap hF _ (isInvariant_invertsArrows hF U.ι _ _)
  have e : invertingRestriction h ≫ invertingRestriction hST =
      invertingRestriction (G := G) (F := F) (W := W) hSU := rfl
  have hw : IsWeakEquivalence (invertingRestriction (G := G) (F := F) (W := W) h ≫
      invertingRestriction hST) := by
    rw [e]
    exact IsWeakEquivalence.of_rlp hq
  have hp' := IsWeakEquivalence.of_rlp hp
  have hw' := (IsWeakEquivalence.comp_iff_left hp').1 hw
  exact IsWeakEquivalence.rlp_of_fibration hw'

/-- A restriction to an intersection which is trivial makes the restriction from the union
trivial. -/
theorem union (h : IsTrivialRestriction G F W (S ⊓ T) T) :
    IsTrivialRestriction G F W S (S ⊔ T) := by
  obtain ⟨hle, hp⟩ := h
  refine ⟨le_sup_left, fun K L i hi ↦ ⟨fun {u v} sq ↦ ?_⟩⟩
  have := hp i hi
  have sq' : CommSq (u ≫ invertingRestriction (le_sup_right : T ≤ S ⊔ T)) i
      (invertingRestriction hle) (v ≫ invertingRestriction (inf_le_left : S ⊓ T ≤ S)) :=
    ⟨by
      rw [Category.assoc, ← sq.w_assoc]
      rfl⟩
  let g := sq'.lift
  let φ₁ := SSet.Subcomplex.homOfLE (le_sup_left : S ≤ S ⊔ T)
  let φ₂ := SSet.Subcomplex.homOfLE (le_sup_right : T ≤ S ⊔ T)
  have hc : ∀ {m} (y : ((S ⊔ T : (nerve D).Subcomplex) : SSet).obj m),
      (∃ x, φ₁.app m x = y) ∨ ∃ x, φ₂.app m x = y := fun y ↦
    y.2.imp (fun h ↦ ⟨⟨y.1, h⟩, rfl⟩) fun h ↦ ⟨⟨y.1, h⟩, rfl⟩
  have huniq : ∀ {k} {t t' : (invertingFamilies G F W (S ⊔ T)).obj k},
      (invertingRestriction le_sup_left).app k t = (invertingRestriction le_sup_left).app k t' →
      (invertingRestriction le_sup_right).app k t = (invertingRestriction le_sup_right).app k t' →
        t = t' := fun h₁ h₂ ↦ Subtype.ext (NerveSection.ext (funext fun m ↦ funext fun ⟨y, b⟩ ↦ by
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hc y
    · exact congrArg (fun s : NerveSection _ F ↦ s.app ((x, b) : ((S : SSet) ⊗ _).obj m))
        (congrArg Subtype.val h₁)
    · exact congrArg (fun s : NerveSection _ F ↦ s.app ((x, b) : ((T : SSet) ⊗ _).obj m))
        (congrArg Subtype.val h₂)))
  have hex : ∀ k (l : L.obj k), ∃ t : (invertingFamilies G F W (S ⊔ T)).obj k,
      (invertingRestriction le_sup_left).app k t = v.app k l ∧
        (invertingRestriction le_sup_right).app k t = g.app k l := fun k l ↦ by
    have hw := congrArg Subtype.val
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq'.fac_right k) l)
    obtain ⟨t, ht₁, ht₂⟩ := exists_restrictBase_pair (q := (S ⊔ T).ι ≫ nerveMap G) φ₁ φ₂ hc
      (v.app k l).1 (g.app k l).1 fun {m} x x' e b ↦ by
        obtain ⟨x, hx⟩ := x
        obtain ⟨x', hx'⟩ := x'
        obtain rfl : x = x' := congrArg Subtype.val e
        exact heq_of_eq (congrArg (fun s : NerveSection _ F ↦ s.app
          (((⟨x, hx, hx'⟩ : ((S ⊓ T : (nerve D).Subcomplex) : SSet).obj m), b) :
            (((S ⊓ T : (nerve D).Subcomplex) : SSet) ⊗ _).obj m)) hw).symm
    refine ⟨⟨t, IsFamily.of_pair φ₁ φ₂ hc (P₁ := InvertsArrows W S.ι) (P₂ := InvertsArrows W T.ι)
      (fun s h₁ h₂ e he ↦ e.2.elim (fun h ↦ h₁ ⟨e.1, h⟩ he) fun h ↦ h₂ ⟨e.1, h⟩ he)
      ?_ ?_⟩, Subtype.ext ht₁, Subtype.ext ht₂⟩
    · exact ht₁.symm ▸ (v.app k l).2
    · exact ht₂.symm ▸ (g.app k l).2
  choose τ hτ₁ hτ₂ using hex
  refine CommSq.HasLift.mk' ⟨{
    app := fun k ↦ ↾fun l ↦ τ k l
    naturality := fun k k' a ↦ ConcreteCategory.hom_ext _ _ fun l ↦ huniq
      ((hτ₁ k' _).trans <| (NatTrans.naturality_apply v a l).trans <|
        (congrArg ((invertingFamilies G F W S).map a) (hτ₁ k l)).symm.trans
          (NatTrans.naturality_apply _ a _).symm)
      ((hτ₂ k' _).trans <| (NatTrans.naturality_apply g a l).trans <|
        (congrArg ((invertingFamilies G F W T).map a) (hτ₂ k l)).symm.trans
          (NatTrans.naturality_apply _ a _).symm) }, ?_, ?_⟩
  · refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ huniq ?_ ?_
    · exact (hτ₁ k _).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w k) x).symm
    · exact (hτ₂ k _).trans (ConcreteCategory.congr_hom (NatTrans.congr_app sq'.fac_left k) x)
  · exact SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun l ↦ hτ₁ k l

end IsTrivialRestriction

/-- If the restrictions from the intersections of finitely many subcomplexes to their traces on
`J` are trivial, so is the restriction to `J` from its union with them all. -/
theorem isTrivialRestriction_sup (hF : ∀ i, SSet.Quasicategory (F.obj i)) {κ : Type}
    (s : Finset κ) :
    ∀ (J : (nerve D).Subcomplex) (T : κ → (nerve D).Subcomplex),
      (∀ a ⊆ s, a.Nonempty → IsTrivialRestriction G F W (J ⊓ a.inf T) (a.inf T)) →
        IsTrivialRestriction G F W J (J ⊔ s.sup T) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro J T _; simpa using isTrivialRestriction_refl J
  | @insert b s _ ih =>
    intro J T hT
    have hJ := ih J T fun a ha ↦ hT a (ha.trans (Finset.subset_insert _ _))
    have hb : IsTrivialRestriction G F W (J ⊓ T b) (T b) := by
      simpa using hT {b} (by simp) (Finset.singleton_nonempty b)
    have hmem : ∀ (s : Finset κ) (T : κ → (nerve D).Subcomplex) {m} (x : (nerve D).obj m),
        x ∈ (s.sup T).obj m ↔ ∃ a ∈ s, x ∈ (T a).obj m := fun s T {m} x ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s _ ih' =>
        rw [Finset.sup_insert]
        exact ⟨fun h ↦ h.elim (fun h ↦ ⟨a, by simp, h⟩) fun h ↦ by
          obtain ⟨c, hc, h⟩ := ih'.1 h
          exact ⟨c, Finset.mem_insert_of_mem hc, h⟩, fun ⟨c, hc, h⟩ ↦ by
          rcases Finset.mem_insert.1 hc with rfl | hc
          · exact Or.inl h
          · exact Or.inr (ih'.2 ⟨c, hc, h⟩)⟩
    have hX : (J ⊓ T b) ⊔ s.sup (fun a ↦ T a ⊓ T b) = (J ⊔ s.sup T) ⊓ T b := by
      ext m x
      refine ⟨fun h ↦ h.elim (fun h ↦ ⟨Or.inl h.1, h.2⟩) fun h ↦ ?_, fun ⟨h, h'⟩ ↦
        h.elim (fun h ↦ Or.inl ⟨h, h'⟩) fun h ↦ Or.inr ?_⟩
      · obtain ⟨a, ha, h₁, h₂⟩ := (hmem _ _ x).1 h
        exact ⟨Or.inr ((hmem _ _ x).2 ⟨a, ha, h₁⟩), h₂⟩
      · obtain ⟨a, ha, h₁⟩ := (hmem _ _ x).1 h
        exact (hmem _ _ x).2 ⟨a, ha, h₁, h'⟩
    have h₁ : IsTrivialRestriction G F W (J ⊓ T b) ((J ⊔ s.sup T) ⊓ T b) := by
      rw [← hX]
      refine ih _ _ fun a ha hne ↦ ?_
      have e : a.inf (fun c ↦ T c ⊓ T b) = (insert b a).inf T := by
        rw [Finset.inf_insert, inf_comm (T b)]
        exact Finset.inf_inf.trans (congrArg (a.inf T ⊓ ·) (Finset.inf_const hne (T b)))
      have e' : J ⊓ T b ⊓ (insert b a).inf T = J ⊓ (insert b a).inf T := by
        rw [inf_assoc, inf_eq_right.2 (Finset.inf_le (Finset.mem_insert_self b a))]
      rw [e, e']
      exact hT _ (Finset.insert_subset_insert _ ha) (Finset.insert_nonempty _ _)
    have h₂ := hJ.trans (IsTrivialRestriction.union (h₁.cancel hF hb inf_le_right))
    rw [Finset.sup_insert, sup_comm (T b), ← sup_assoc]
    exact h₂

/-- A chain is in the nerve of a full subcategory when all its objects are in it. -/
theorem mem_range_nerveMap_ι (R : ObjectProperty D) {m} (x : (nerve D).obj m) :
    x ∈ (SSet.Subcomplex.range (nerveMap R.ι)).obj m ↔
      ∀ i, R ((x : ComposableArrows D m.unop.len).obj i) :=
  ⟨fun ⟨z, hz⟩ i ↦ hz ▸ ((z : ComposableArrows R.FullSubcategory m.unop.len).obj i).property,
    fun h ↦ exists_chain_eq R.ι x fun i ↦ ⟨⟨_, h i⟩, rfl⟩⟩

/-- A faithful functor injective on objects is a monomorphism on nerves. -/
theorem mono_nerveMap {E : Type} [SmallCategory E] (ι : E ⥤ D) [ι.Faithful]
    (hι : Function.Injective ι.obj) : Mono (nerveMap ι) := by
  rw [NatTrans.mono_iff_mono_app]
  refine fun m ↦ (mono_iff_injective _).2 fun x y h ↦ ?_
  have := (mono_iff_injective ((SSet.uliftFunctor.{0, 0}.map (nerveMap ι)).app m)).1
    ((NatTrans.mono_iff_mono_app _).1 (mono_uliftFunctor_map_nerveMap.{0} ι hι) m)
  exact congrArg ULift.down (this (a₁ := ⟨x⟩) (a₂ := ⟨y⟩) (congrArg ULift.up h))

/-- For vertical data in a category mapping injectively to `D`, restriction of families from its
nerve to that of the subcategory is trivial. -/
theorem IsVerticalData.isTrivialRestriction (hF : ∀ i, SSet.Quasicategory (F.obj i))
    {E E₀ : Type} [SmallCategory E] [SmallCategory E₀] {j' : E₀ ⥤ E} [j'.Full] [j'.Faithful]
    (hj' : Function.Injective j'.obj) (ι : E ⥤ D) [ι.Faithful] (hι : Function.Injective ι.obj)
    (hV : IsVerticalData j' (W.inverseImage ι)) :
    IsTrivialRestriction G F W (SSet.Subcomplex.range (nerveMap j' ≫ nerveMap ι))
      (SSet.Subcomplex.range (nerveMap ι)) := by
  have := mono_nerveMap ι hι
  have := mono_nerveMap j' hj'
  let T := SSet.Subcomplex.range (nerveMap ι)
  let S := SSet.Subcomplex.range (nerveMap j' ≫ nerveMap ι)
  have hle : S ≤ T := by
    rintro m _ ⟨z, rfl⟩
    exact ⟨(nerveMap j').app m z, rfl⟩
  let eT : nerve E ⟶ (T : SSet) := SSet.Subcomplex.lift (nerveMap ι) le_rfl
  let eS : nerve E₀ ⟶ (S : SSet) := SSet.Subcomplex.lift (nerveMap j' ≫ nerveMap ι) le_rfl
  have hiso : ∀ {A : SSet.{0}} (φ : A ⟶ nerve D) [Mono φ],
      IsIso (SSet.Subcomplex.lift φ le_rfl : A ⟶ (SSet.Subcomplex.range φ : SSet)) :=
    fun {A} φ _ ↦ by
      have : ∀ m, IsIso ((SSet.Subcomplex.lift φ le_rfl :
          A ⟶ (SSet.Subcomplex.range φ : SSet)).app m) := fun m ↦
        (isIso_iff_bijective _).2 ⟨fun z z' h ↦
          (mono_iff_injective (φ.app m)).1 inferInstance (congrArg Subtype.val h),
          fun ⟨x, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩⟩
      exact NatIso.isIso_of_isIso_app _
  have : IsIso eT := hiso _
  have : IsIso eS := hiso _
  let P := InvertsArrows (G := ι ⋙ G) (F := F) (W.inverseImage ι) (𝟙 (nerve E))
  let P₀ := InvertsArrows (G := ι ⋙ G) (F := F) (W.inverseImage ι) (nerveMap j')
  have hP : ∀ s : NerveSection (nerveMap (ι ⋙ G)) F, P s → P₀ (s.pullback (nerveMap j')) :=
    fun _ hs e he ↦ hs ((nerveMap j').app _ e) he
  have hT : ∀ s, InvertsArrows (G := G) W T.ι s → P (s.pullback eT) :=
    fun _ hs e he ↦ hs (eT.app _ e) he
  have hS : ∀ s, InvertsArrows (G := G) W S.ι s → P₀ (s.pullback eS) :=
    fun _ hs e he ↦ hs (eS.app _ e) he
  have hiT : IsIso (familyMap eT hT) :=
    isIso_familyMap (F := F) eT (q := T.ι ≫ nerveMap G) hT fun _ hs e he ↦ by
      obtain ⟨e, rfl⟩ := ((isIso_iff_bijective (eT.app _)).1 inferInstance).2 e
      exact hs e he
  have hiS : IsIso (familyMap eS hS) :=
    isIso_familyMap (F := F) eS (q := S.ι ≫ nerveMap G) hS fun _ hs e he ↦ by
      obtain ⟨e, rfl⟩ := ((isIso_iff_bijective (eS.app _)).1 inferInstance).2 e
      exact hs e he
  have hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (familyMap (F := F) (p := nerveMap (ι ⋙ G)) (nerveMap j') hP) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {f v} sq ↦ ?_⟩
    obtain ⟨g, hg, hg'⟩ := hV.exists_lift_familyMap hF hj' hP f v sq.w
    exact CommSq.HasLift.mk' ⟨g, hg, hg'⟩
  exact ⟨hle, ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (Arrow.isoMk (f := Arrow.mk (invertingRestriction hle))
      (g := Arrow.mk (familyMap (p := nerveMap (ι ⋙ G)) (nerveMap j') hP))
      (@asIso _ _ _ _ (familyMap eT hT) hiT) (@asIso _ _ _ _ (familyMap eS hS) hiS) rfl)).2 hrlp⟩

variable {j : D₀ ⥤ D}

/-- The trace of the image of a full subcategory on another one. -/
theorem range_inf_range [j.Full] [j.Faithful] (P : ObjectProperty D) :
    SSet.Subcomplex.range (nerveMap j) ⊓ SSet.Subcomplex.range (nerveMap P.ι) =
      SSet.Subcomplex.range
        (nerveMap (P.lift ((P.inverseImage j).ι ⋙ j) fun x ↦ x.property) ≫ nerveMap P.ι) := by
  ext m x
  refine ⟨fun ⟨⟨y, hy⟩, hx⟩ ↦ ?_, ?_⟩
  · obtain ⟨z, hz⟩ := exists_chain_eq (P.inverseImage j).ι y fun i ↦
      ⟨⟨(y : ComposableArrows D₀ m.unop.len).obj i,
        (mem_range_nerveMap_ι P ((nerveMap j).app m y)).1 (hy.symm ▸ hx) i⟩, rfl⟩
    exact ⟨z, (congrArg (· ⋙ j) hz).trans hy⟩
  · rintro ⟨z, rfl⟩
    exact ⟨⟨(nerveMap (P.inverseImage j).ι).app m z, rfl⟩, _, rfl⟩

/-- A section sending `W` to equivalences given on the image of a full subcategory and on finitely
many further full subcategories extends, when `W` is vertical data for the subcategory and for its
trace on each of their intersections. -/
theorem exists_extension_of_isVerticalData (hF : ∀ i, SSet.Quasicategory (F.obj i)) [j.Full]
    [j.Faithful] (hj : Function.Injective j.obj) (hV : IsVerticalData j W) {κ : Type} [Finite κ]
    (R : κ → ObjectProperty D)
    (hR : ∀ a : Finset κ, a.Nonempty → ∀ P : ObjectProperty D, (∀ d, P d ↔ ∀ c ∈ a, R c d) →
      IsVerticalData (P.lift ((P.inverseImage j).ι ⋙ j) fun x ↦ x.property) (W.inverseImage P.ι))
    (s : NerveSection ((SSet.Subcomplex.range (nerveMap j) ⊔
      ⨆ a, SSet.Subcomplex.range (nerveMap (R a).ι)).ι ≫ nerveMap G) F)
    (hs : InvertsArrows W _ s) :
    ∃ t : NerveSection (nerveMap G) F, InvertsArrows W (𝟙 (nerve D)) t ∧
      t.pullback (SSet.Subcomplex.range (nerveMap j) ⊔
        ⨆ a, SSet.Subcomplex.range (nerveMap (R a).ι)).ι = s := by
  classical
  have := Fintype.ofFinite κ
  let T := fun a ↦ SSet.Subcomplex.range (nerveMap (R a).ι)
  let J := SSet.Subcomplex.range (nerveMap j)
  have hinf : ∀ a : Finset κ,
      a.inf T = SSet.Subcomplex.range (nerveMap (ObjectProperty.ι fun d ↦ ∀ c ∈ a, R c d)) :=
    fun a ↦ by
      ext m x
      rw [mem_range_nerveMap_ι]
      induction a using Finset.induction_on with
      | empty => simp
      | @insert c a _ ih =>
        rw [Finset.inf_insert]
        exact ⟨fun h i d hd ↦ (Finset.mem_insert.1 hd).elim
          (fun e ↦ e ▸ (mem_range_nerveMap_ι _ x).1 h.1 i) fun hd ↦ ih.1 h.2 i d hd,
          fun h ↦ ⟨(mem_range_nerveMap_ι _ x).2 fun i ↦ h i c (Finset.mem_insert_self _ _),
            ih.2 fun i d hd ↦ h i d (Finset.mem_insert_of_mem hd)⟩⟩
  have htop : IsTrivialRestriction G F W J ⊤ := by
    have h := IsVerticalData.isTrivialRestriction (G := G) (F := F) (W := W) hF hj (𝟭 D)
      (fun _ _ h ↦ h) hV
    have e : SSet.Subcomplex.range (nerveMap (𝟭 D)) = ⊤ :=
      top_le_iff.1 fun m x _ ↦ ⟨x, rfl⟩
    rwa [e] at h
  have hU := isTrivialRestriction_sup hF Finset.univ J T fun a _ ha ↦ by
    rw [hinf, range_inf_range]
    let P : ObjectProperty D := fun d ↦ ∀ c ∈ a, R c d
    have hP : ∀ x : (P.inverseImage j).FullSubcategory, P (((P.inverseImage j).ι ⋙ j).obj x) :=
      fun x ↦ x.property
    have : (P.lift ((P.inverseImage j).ι ⋙ j) hP).Full :=
      Functor.Full.of_comp_faithful_iso (P.liftCompιIso _ hP)
    have : (P.lift ((P.inverseImage j).ι ⋙ j) hP).Faithful :=
      Functor.Faithful.of_comp_iso (P.liftCompιIso _ hP)
    exact IsVerticalData.isTrivialRestriction (G := G) hF
      (j' := P.lift ((P.inverseImage j).ι ⋙ j) hP)
      (fun x y h ↦ ObjectProperty.FullSubcategory.ext (hj (congrArg (·.obj) h))) P.ι
      (fun x y h ↦ ObjectProperty.FullSubcategory.ext h) (hR a ha P fun _ ↦ Iff.rfl)
  have e : J ⊔ Finset.univ.sup T = J ⊔ ⨆ a, T a := by simp [Finset.sup_eq_iSup]
  rw [e] at hU
  obtain ⟨hle, hp⟩ := hU.cancel hF htop le_top
  let U := J ⊔ ⨆ a, T a
  let s₀ : (invertingFamilies G F W U).obj (op ⦋0⦌) :=
    ⟨s.pullback (fst (U : SSet) _), fun _ ↦ hs, fun e ⟨a, ha⟩ ↦ by
      obtain ⟨x, b⟩ := e
      obtain rfl : x = _ := ha
      exact isEquivalenceEdge_app_degenerate s a⟩
  have := hp (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (inferInstanceAs (Mono _))
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (invertingRestriction hle) (SSet.yonedaEquiv.symm s₀) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  let w := SSet.yonedaEquiv sq.lift
  have hw : (invertingRestriction hle).app _ w = s₀ :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv sq.fac_right).trans (Equiv.apply_symm_apply _ _))
  let b : (SSet.stdSimplex.{0}.obj ⦋0⦌) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let e : nerve D ⟶ ((⊤ : (nerve D).Subcomplex) : SSet) :=
    SSet.Subcomplex.lift (𝟙 _) (by simp)
  refine ⟨(NerveSection.atParam (p := (⊤ : (nerve D).Subcomplex).ι ≫ nerveMap G) w.1 b).pullback e,
    fun a ha ↦ w.2.1 b (e.app _ a) ha, NerveSection.ext (funext fun k ↦ funext fun x ↦ ?_)⟩
  exact congrArg (fun v : NerveSection (fst (U : SSet) _ ≫ U.ι ≫ nerveMap G) F ↦
    v.app ((x, (SSet.const b).app k x) : ((U : SSet) ⊗ SSet.stdSimplex.{0}.obj ⦋0⦌).obj k))
      (congrArg Subtype.val hw)

end Canon.NerveSection
