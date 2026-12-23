import Canon.AlgebraicTopology.SimplicialSet.Smooth
import Canon.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.Cylinder
import Canon.Lemmas.HigherCat.HomotopyClass
import Canon.Lemmas.HigherCat.RowPresentationInvariance
import Canon.Lemmas.SimplicialPresheaf.Cotensor
import Canon.Lemmas.SSet.KanHomotopy

/-!
# Mapping spaces into injectively fibrant diagrams

The weak equivalences `SSet.weakEquivalences` are the weak homotopy equivalences, and restriction
along a map of diagrams that is a weak homotopy equivalence at every object is a weak equivalence
of the mapping spaces into an injectively fibrant diagram: the map factors through its mapping
cylinder, and restriction along a monomorphism of this kind lifts against the monomorphisms.

## Main results

* `CategoryTheory.SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence`.
* `CategoryTheory.SimplicialPresheaf.isWeakEquivalence_mappingSpacePrecomp_of_app`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat

noncomputable section

universe u

attribute [local instance 10000] FunctorToTypes.monoidalClosed

namespace CategoryTheory.SimplicialPresheaf

/-- The weak equivalences `SSet.weakEquivalences`, stated with single homotopies into Kan
complexes, are the weak homotopy equivalences. -/
theorem weakEquivalences_iff_isWeakEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.weakEquivalences f ↔ IsWeakEquivalence f := by
  constructor
  · intro hf W _
    obtain ⟨hs, hi⟩ := hf W inferInstance
    refine ⟨fun c c' h => ?_, fun c => ?_⟩
    · obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
      obtain ⟨g', rfl⟩ := HomotopyClass.mk_surjective c'
      rw [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk] at h
      exact HomotopyClass.mk_eq_of_homotopy (hi g g' (nonempty_homotopy_of_mk_eq h)).some
    · obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
      obtain ⟨k, ⟨H⟩⟩ := hs g
      exact ⟨HomotopyClass.mk k,
        (HomotopyClass.precomp_mk f k).trans (HomotopyClass.mk_eq_of_homotopy H)⟩
  · intro hf W hW
    obtain ⟨hi, hs⟩ := hf W
    refine ⟨fun g => ?_, fun k k' ⟨H⟩ => ?_⟩
    · obtain ⟨c, hc⟩ := hs (HomotopyClass.mk g)
      obtain ⟨k, rfl⟩ := HomotopyClass.mk_surjective c
      rw [HomotopyClass.precomp_mk] at hc
      exact ⟨k, nonempty_homotopy_of_mk_eq hc⟩
    · refine nonempty_homotopy_of_mk_eq (hi ?_)
      rw [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk]
      exact HomotopyClass.mk_eq_of_homotopy H

/-- Maps into an internal hom of simplicial sets are maps out of the product. -/
def homObjEquiv (A B K : SSet.{u}) : (K ⟶ A.functorHom B) ≃ (A ⊗ K ⟶ B) :=
  (Functor.functorHomEquiv A B K).trans (Functor.homObjEquiv A B K)

/-- Restriction along a map into the source of an internal hom. -/
theorem homObjEquiv_whiskerRight {A A' B K : SSet.{u}} (f : A ⟶ A') (m : K ⟶ A'.functorHom B) :
    homObjEquiv A B K (m ≫ eHomWhiskerRight SSet.{u} f B) = f ▷ K ≫ homObjEquiv A' B K m := by
  ext l ⟨a, k⟩
  rfl

/-- Composition with a map out of the target of an internal hom. -/
theorem homObjEquiv_whiskerLeft {A B B' K : SSet.{u}} (g : B ⟶ B') (m : K ⟶ A.functorHom B) :
    homObjEquiv A B' K (m ≫ eHomWhiskerLeft SSet.{u} A g) = homObjEquiv A B K m ≫ g := by
  ext l ⟨a, k⟩
  rfl

/-- Composition with a map into the source of a map into an internal hom. -/
theorem homObjEquiv_comp {A B K L : SSet.{u}} (i : K ⟶ L) (m : L ⟶ A.functorHom B) :
    homObjEquiv A B K (i ≫ m) = A ◁ i ≫ homObjEquiv A B L m := by
  ext l ⟨a, k⟩
  rfl

variable {J : Type u} [SmallCategory J] {X X' Y Y' : J ⥤ SSet.{u}} {K L : SSet.{u}}

/-- Maps into the mapping space of diagrams are natural families of maps `X j ⊗ K ⟶ Y j`. -/
def homEquiv : (K ⟶ mappingSpace X Y) ≃ (X ⋙ tensorRight K ⟶ Y) where
  toFun m :=
    { app := fun j ↦
        homObjEquiv _ _ K (m ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} X Y j)
      naturality := fun i j g ↦ by
        change X.map g ▷ K ≫ _ = _
        rw [← homObjEquiv_whiskerRight, ← homObjEquiv_whiskerLeft, Category.assoc, Category.assoc,
          Enriched.FunctorCategory.enrichedHom_condition] }
  invFun φ := end_.lift (fun j ↦ (homObjEquiv _ _ K).symm (φ.app j)) fun i j g ↦ by
    apply (homObjEquiv (X.obj i) (Y.obj j) K).injective
    change homObjEquiv _ _ K (_ ≫ eHomWhiskerLeft SSet.{u} (X.obj i) (Y.map g)) =
      homObjEquiv _ _ K (_ ≫ eHomWhiskerRight SSet.{u} (X.map g) (Y.obj j))
    rw [homObjEquiv_whiskerLeft, homObjEquiv_whiskerRight]
    erw [(homObjEquiv _ _ K).apply_symm_apply, (homObjEquiv _ _ K).apply_symm_apply]
    exact (φ.naturality g).symm
  left_inv m := end_.hom_ext fun j ↦
    (end_.lift_π _ _ j).trans ((homObjEquiv _ _ K).symm_apply_apply _)
  right_inv φ := by
    ext j : 2
    exact (congrArg (homObjEquiv _ _ K) (end_.lift_π _ _ j)).trans
      ((homObjEquiv _ _ K).apply_symm_apply _)

/-- The correspondence is natural in the simplicial set. -/
theorem homEquiv_comp (i : K ⟶ L) (m : L ⟶ mappingSpace X Y) :
    homEquiv (i ≫ m) =
      Functor.whiskerLeft X ((tensoringRight SSet.{u}).map i) ≫ homEquiv m := by
  ext j : 2
  change homObjEquiv _ _ K ((i ≫ m) ≫ _) = X.obj j ◁ i ≫ homObjEquiv _ _ L _
  rw [Category.assoc, homObjEquiv_comp]

/-- Precomposition of mapping spaces is precomposition of natural families. -/
theorem homEquiv_precomp (f : X ⟶ X') (m : K ⟶ mappingSpace X' Y) :
    homEquiv (m ≫ mappingSpacePrecomp f Y) =
      Functor.whiskerRight f (tensorRight K) ≫ homEquiv m := by
  ext j : 2
  change homObjEquiv _ _ K ((m ≫ _) ≫ _) = f.app j ▷ K ≫ homObjEquiv _ _ K _
  rw [Category.assoc, SSet.MappingSpace.mappingSpacePrecomp_π, ← homObjEquiv_whiskerRight,
    Category.assoc]

variable {Z : J ⥤ SSet.{u}} {B : SSet.{u}}

/-- An injectively fibrant diagram receives extensions along acyclic monomorphisms. -/
theorem exists_extension (hZ : injectiveFibrations J (terminal.from Z)) {A B : J ⥤ SSet.{u}}
    (i : A ⟶ B) [Mono i] (hi : ∀ j, IsWeakEquivalence (i.app j)) (g : A ⟶ Z) :
    ∃ h : B ⟶ Z, i ≫ h = g := by
  have := hZ i ⟨fun j ↦ (inferInstance : Mono (i.app j)),
    fun j ↦ (weakEquivalences_iff_isWeakEquivalence _).2 (hi j)⟩
  have sq : CommSq g i (terminal.from Z) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- The source of the pushout-product of a map of diagrams and a map of simplicial sets. -/
abbrev boxObj (f : X ⟶ X') (i : B ⟶ L) : J ⥤ SSet.{u} :=
  pushout (Functor.whiskerLeft X ((tensoringRight SSet.{u}).map i))
    (Functor.whiskerRight f (tensorRight B))

/-- The pushout-product of a map of diagrams and a map of simplicial sets. -/
def box (f : X ⟶ X') (i : B ⟶ L) : boxObj f i ⟶ X' ⋙ tensorRight L :=
  pushout.desc (Functor.whiskerRight f (tensorRight L))
    (Functor.whiskerLeft X' ((tensoringRight SSet.{u}).map i))
    (by ext j : 2; exact (whisker_exchange (f.app j) i).symm)

/-- If a map to a diagram extends along the pushout-product, restriction lifts against the second
factor. -/
theorem hasLiftingProperty_of_box (f : X ⟶ X') (i : B ⟶ L)
    (h : ∀ u : boxObj f i ⟶ Z, ∃ v, box f i ≫ v = u) :
    HasLiftingProperty i (mappingSpacePrecomp f Z) := by
  refine ⟨fun {u v} w ↦ ?_⟩
  obtain ⟨l, hl⟩ := h (pushout.desc (homEquiv v) (homEquiv u)
    (by rw [← homEquiv_comp, ← w.w, homEquiv_precomp]))
  refine CommSq.HasLift.mk' ⟨homEquiv.symm l, homEquiv.injective ?_, homEquiv.injective ?_⟩
  · rw [homEquiv_comp, Equiv.apply_symm_apply]
    have := pushout.inr _ _ ≫= hl
    rwa [box, pushout.inr_desc_assoc, pushout.inr_desc] at this
  · rw [homEquiv_precomp, Equiv.apply_symm_apply]
    have := pushout.inl _ _ ≫= hl
    rwa [box, pushout.inl_desc_assoc, pushout.inl_desc] at this

/-- The pushout-product of monomorphisms is a monomorphism. -/
theorem mono_box (f : X ⟶ X') [Mono f] (i : B ⟶ L) [Mono i] : Mono (box f i) := by
  have hf : ∀ j, Mono (f.app j) := fun j ↦ inferInstance
  have : ∀ j, Mono ((box f i).app j) := fun j ↦ by
    have : ∀ l, Mono (((box f i).app j).app l) := fun l ↦ by
      let a := Functor.whiskerLeft X ((tensoringRight SSet.{u}).map i)
      let b := Functor.whiskerRight f (tensorRight B)
      have hp := ((IsPushout.of_hasPushout a b).map ((evaluation J SSet.{u}).obj j)).map
        ((evaluation SimplexCategoryᵒᵖ (Type u)).obj l)
      have hi : Function.Injective (i.app l) := (mono_iff_injective _).1 inferInstance
      have hfl : Function.Injective ((f.app j).app l) := (mono_iff_injective _).1 inferInstance
      have : Mono ((Functor.whiskerRight f (tensorRight L)).app j |>.app l) := by
        refine (mono_iff_injective _).2 ?_
        rintro ⟨x, t⟩ ⟨x', t'⟩ h
        change ((f.app j).app l x, t) = ((f.app j).app l x', t') at h
        exact Prod.ext (hfl (congrArg _root_.Prod.fst h)) (congrArg _root_.Prod.snd h :)
      refine Types.mono_of_isPushout_of_isPullback hp
        (r' := ((Functor.whiskerRight f (tensorRight L)).app j).app l)
        (b' := ((Functor.whiskerLeft X' ((tensoringRight SSet.{u}).map i)).app j).app l) ?_ ?_ ?_ ?_
      · refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
        · ext ⟨x, t⟩; rfl
        · rintro ⟨x, t⟩ ⟨x', t'⟩ ⟨h, h'⟩
          have h₁ := congrArg _root_.Prod.fst h
          have h₂ := congrArg _root_.Prod.snd h'
          exact Prod.ext h₁ h₂
        · rintro ⟨x, t⟩ ⟨x', t'⟩ h
          change ((f.app j).app l x, t) = (x', i.app l t') at h
          have h₁ := congrArg _root_.Prod.fst h
          have h₂ := congrArg _root_.Prod.snd h
          exact ⟨(x, t'), Prod.ext rfl h₂.symm, Prod.ext h₁ rfl⟩
      · change (((pushout.inl a b) ≫ box f i).app j).app l = _
        rw [box, pushout.inl_desc]
      · change (((pushout.inr a b) ≫ box f i).app j).app l = _
        rw [box, pushout.inr_desc]
      · rintro ⟨x, t⟩ ⟨x', t'⟩ _ _ h
        change (x, i.app l t) = (x', i.app l t') at h
        have h₁ := congrArg _root_.Prod.fst h
        have h₂ := hi (congrArg _root_.Prod.snd h)
        exact Prod.ext h₁ h₂
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- The pushout-product of a monomorphism which is a levelwise weak equivalence with any map is a
levelwise weak equivalence. -/
theorem isWeakEquivalence_box_app {f : X ⟶ X'} [Mono f]
    (hf : ∀ j, IsWeakEquivalence (f.app j)) (i : B ⟶ L) (j : J) :
    IsWeakEquivalence ((box f i).app j) := by
  let a := Functor.whiskerLeft X ((tensoringRight SSet.{u}).map i)
  let b := Functor.whiskerRight f (tensorRight B)
  have : Mono (b.app j) := ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _
    ((cancel_mono (f.app j)).1 (by simpa [b] using w =≫ CartesianMonoidalCategory.fst _ _))
    (by simpa [b] using w =≫ CartesianMonoidalCategory.snd _ _)⟩
  have : Mono (((evaluation J SSet.{u}).obj j).map b) := inferInstanceAs (Mono (b.app j))
  have h₁ := isWeakEquivalence_inr_of_isPushout
    ((IsPushout.of_hasPushout a b).map ((evaluation J SSet.{u}).obj j)).flip
    ((hf j).tensor_right B)
  refine IsWeakEquivalence.of_comp_left h₁ ?_
  change IsWeakEquivalence ((pushout.inl a b ≫ box f i).app j)
  rw [box, pushout.inl_desc]
  exact (hf j).tensor_right L

/-- Restriction along an acyclic monomorphism into an injectively fibrant diagram is a trivial
fibration. -/
theorem rlp_precomp (f : X ⟶ X') [Mono f] (hf : ∀ j, IsWeakEquivalence (f.app j))
    (hZ : injectiveFibrations J (terminal.from Z)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (mappingSpacePrecomp f Z) := fun _ _ i hi ↦ by
  have : Mono i := hi
  have := mono_box f i
  exact hasLiftingProperty_of_box f i fun u ↦
    exists_extension hZ _ (isWeakEquivalence_box_app hf i) u

/-- Restriction along a levelwise weak equivalence is a weak equivalence of mapping spaces into
an injectively fibrant diagram. -/
theorem isWeakEquivalence_mappingSpacePrecomp_of_app {f : X ⟶ X'}
    (hf : ∀ j, IsWeakEquivalence (f.app j))
    (hZ : injectiveFibrations J (terminal.from Z)) :
    IsWeakEquivalence (mappingSpacePrecomp f Z) := by
  -- the two ends of the cylinder
  let e : Fin 2 → (X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{u})) := fun v ↦
    { app := fun j ↦ CartesianMonoidalCategory.lift (𝟙 _)
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v))
      naturality := fun _ _ a ↦ CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp) }
  have he₁ : ∀ j, (e 1).app j = SSet.ι₁ := fun j ↦
    CartesianMonoidalCategory.hom_ext _ _ (by simp [e]) (by simp [e])
  let c : X ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ X :=
    { app := fun j ↦ CartesianMonoidalCategory.fst _ _
      naturality := fun _ _ a ↦ by simp }
  have hec : ∀ v, e v ≫ c = 𝟙 X := fun v ↦ by ext j : 2; simp [e, c]
  have : ∀ v, Mono (e v) := fun v ↦ mono_of_mono_fac (hec v)
  -- the mapping cylinder
  let inl := pushout.inl (e 1) f
  let inr := pushout.inr (e 1) f
  let r : pushout (e 1) f ⟶ X' := pushout.desc (c ≫ f) (𝟙 X')
    (by rw [← Category.assoc, hec, Category.id_comp, Category.comp_id])
  have hr : inr ≫ r = 𝟙 _ := pushout.inr_desc _ _ _
  have : Mono inr := mono_of_mono_fac hr
  have hinr : ∀ j, IsWeakEquivalence (inr.app j) := fun j ↦
    have : Mono (((evaluation J SSet.{u}).obj j).map (e 1)) :=
      inferInstanceAs (Mono ((e 1).app j))
    isWeakEquivalence_inr_of_isPushout
      ((IsPushout.of_hasPushout (e 1) f).map ((evaluation J SSet.{u}).obj j))
      (show IsWeakEquivalence ((e 1).app j) from he₁ j ▸ isWeakEquivalence_ι₁ _)
  have hr' : ∀ j, IsWeakEquivalence (r.app j) := fun j ↦
    IsWeakEquivalence.of_comp_left (hinr j)
      (by rw [← NatTrans.comp_app, hr]; exact isWeakEquivalence_id _)
  have hir : (e 0 ≫ inl) ≫ r = f := by
    rw [Category.assoc, pushout.inl_desc, ← Category.assoc, hec, Category.id_comp]
  have : Mono (e 0 ≫ inl) := by
    have : ∀ j, Mono ((e 0 ≫ inl).app j) := fun j ↦ by
      have : ∀ l, Mono (((e 0 ≫ inl).app j).app l) := fun l ↦
          (mono_iff_injective _).2 fun x y h ↦ by
        classical
        have hp := (((IsPushout.of_hasPushout (e 1) f).map ((evaluation J SSet.{u}).obj j)).map
          ((evaluation SimplexCategoryᵒᵖ (Type u)).obj l))
        -- separate the far end of the cylinder from the rest
        let s : ((X ⋙ tensorRight (Δ[1] : SSet.{u})).obj j).obj l ⟶ Option ((X.obj j).obj l) :=
          ↾fun p ↦ if ∀ k, SSet.stdSimplex.asOrderHom p.2 k = 0 then some p.1 else none
        let t : (X'.obj j).obj l ⟶ Option ((X.obj j).obj l) := ↾fun _ ↦ none
        have hst : ((e 1).app j).app l ≫ s = (f.app j).app l ≫ t := by
          refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
          refine (if_neg fun h' ↦ ?_).trans rfl
          exact Fin.succ_ne_zero (0 : Fin 1) (h' 0)
        have hd := hp.inl_desc s t hst
        have := congrArg (hp.desc s t hst) h
        have hs : ∀ z, s (((e 0).app j).app l z) = some z := fun z ↦ if_pos fun _ ↦ rfl
        refine Option.some_injective _ ((hs x).symm.trans (Eq.trans ?_ (hs y)))
        exact (ConcreteCategory.congr_hom hd _).symm.trans
          (this.trans (ConcreteCategory.congr_hom hd _))
      exact NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  have hi : ∀ j, IsWeakEquivalence ((e 0 ≫ inl).app j) := fun j ↦
    (hr' j).of_comp_right (by rw [← NatTrans.comp_app, hir]; exact hf j)
  have hpr : IsWeakEquivalence (mappingSpacePrecomp r Z) :=
    IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_of_rlp_monomorphisms (rlp_precomp inr hinr hZ))
      (by rw [← SSet.KanHomotopy.mappingSpacePrecomp_comp, hr,
        SSet.KanHomotopy.mappingSpacePrecomp_id]; exact isWeakEquivalence_id _)
  rw [← hir, SSet.KanHomotopy.mappingSpacePrecomp_comp]
  exact hpr.comp (isWeakEquivalence_of_rlp_monomorphisms (rlp_precomp _ hi hZ))

end CategoryTheory.SimplicialPresheaf
