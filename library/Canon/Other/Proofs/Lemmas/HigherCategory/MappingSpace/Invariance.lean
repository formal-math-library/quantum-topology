import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Homotopy invariance of mapping spaces into injectively fibrant diagrams

Restriction along a levelwise weak equivalence of diagrams is a weak equivalence of mapping spaces
into an injectively fibrant diagram: for a monomorphism it is a trivial fibration, and any map
factors through its mapping cylinder. Maps in one component of a mapping space are levelwise
homotopic, so a map between injectively fibrant diagrams along which both mapping spaces are
invariant is a levelwise weak equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

attribute [local instance 10000] FunctorToTypes.monoidalClosed

namespace Canon

/-- The ends of a cylinder are weak equivalences. -/
theorem isWeakEquivalence_ι (X : SSet.{u}) :
    IsWeakEquivalence (SSet.ι₀ : X ⟶ X ⊗ Δ[1]) ∧ IsWeakEquivalence (SSet.ι₁ : X ⟶ X ⊗ Δ[1]) := by
  let x₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))
  have H₀ : SSet.ι₀ ≫ simplexContraction 1 =
      SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ x₀ := by
    apply SSet.hom_ext; intro l; ext x; apply SSet.stdSimplex.objEquiv.injective; ext k; rfl
  have H₁ : SSet.ι₁ ≫ simplexContraction 1 = 𝟙 Δ[1] := by
    apply SSet.hom_ext; intro l; ext x; apply SSet.stdSimplex.objEquiv.injective; ext k; rfl
  have hx : IsWeakEquivalence x₀ := .of_isHomotopic
    (g := SSet.stdSimplex.isTerminalObj₀.from _)
    (.of_eq (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    (.of_homotopy (simplexContraction 1) H₀ H₁)
  let e : X ≅ X ⊗ (Δ[0] : SSet.{u}) :=
    { hom := CartesianMonoidalCategory.lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X)
      inv := CartesianMonoidalCategory.fst _ _
      hom_inv_id := CartesianMonoidalCategory.lift_fst _ _
      inv_hom_id := CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) }
  have e₀ : SSet.ι₀ = e.hom ≫ X ◁ x₀ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [e]) (by simp [e, x₀])
  have h₀ : IsWeakEquivalence (SSet.ι₀ : X ⟶ X ⊗ Δ[1]) := by
    rw [e₀]
    have : IsIso e.hom := e.isIso_hom
    exact (IsWeakEquivalence.of_isIso e.hom).comp (hx.whiskerLeft X)
  have hfst : IsWeakEquivalence (CartesianMonoidalCategory.fst X (Δ[1] : SSet.{u})) :=
    (IsWeakEquivalence.comp_iff_right h₀).1 (by rw [SSet.ι₀_fst]; exact IsWeakEquivalence.id X)
  exact ⟨h₀, (IsWeakEquivalence.comp_iff_left hfst).1 (by
    rw [SSet.ι₁_fst]; exact IsWeakEquivalence.id X)⟩

namespace mapSpace

variable {J : Type} [SmallCategory J] {X X' Y Z : J ⥤ SSet.{u}} {B L : SSet.{u}}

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
        have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        exact Prod.ext (hfl h₁) h₂
      refine Types.mono_of_isPushout_of_isPullback hp
        (r' := ((Functor.whiskerRight f (tensorRight L)).app j).app l)
        (b' := ((Functor.whiskerLeft X' ((tensoringRight SSet.{u}).map i)).app j).app l) ?_ ?_ ?_ ?_
      · refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
        · ext ⟨x, t⟩; rfl
        · rintro ⟨x, t⟩ ⟨x', t'⟩ ⟨h, h'⟩
          have h₁ := congrArg Prod.fst h
          have h₂ := congrArg Prod.snd h'
          exact Prod.ext h₁ h₂
        · rintro ⟨x, t⟩ ⟨x', t'⟩ h
          change ((f.app j).app l x, t) = (x', i.app l t') at h
          have h₁ := congrArg Prod.fst h
          have h₂ := congrArg Prod.snd h
          exact ⟨(x, t'), Prod.ext rfl h₂.symm, Prod.ext h₁ rfl⟩
      · change (((pushout.inl a b) ≫ box f i).app j).app l = _
        rw [box, pushout.inl_desc]
      · change (((pushout.inr a b) ≫ box f i).app j).app l = _
        rw [box, pushout.inr_desc]
      · rintro ⟨x, t⟩ ⟨x', t'⟩ _ _ h
        change (x, i.app l t) = (x', i.app l t') at h
        have h₁ := congrArg Prod.fst h
        have h₂ := hi (congrArg Prod.snd h)
        exact Prod.ext h₁ h₂
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- The pushout-product of a monomorphism which is a levelwise weak equivalence with any map is a
levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_box {f : X ⟶ X'} [Mono f] (hf : IsLevelwiseWeakEquivalence f)
    (i : B ⟶ L) : IsLevelwiseWeakEquivalence (box f i) := fun j ↦ by
  let a := Functor.whiskerLeft X ((tensoringRight SSet.{u}).map i)
  let b := Functor.whiskerRight f (tensorRight B)
  have : Mono (b.app j) := ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _
    ((cancel_mono (f.app j)).1 (by simpa [b] using w =≫ CartesianMonoidalCategory.fst _ _))
    (by simpa [b] using w =≫ CartesianMonoidalCategory.snd _ _)⟩
  have : Mono (((evaluation J SSet.{u}).obj j).map b) := inferInstanceAs (Mono (b.app j))
  have h₁ := IsWeakEquivalence.of_isPushout
    ((IsPushout.of_hasPushout a b).map ((evaluation J SSet.{u}).obj j))
    ((hf j).whiskerRight B)
  refine (IsWeakEquivalence.comp_iff_right h₁).1 ?_
  change IsWeakEquivalence ((pushout.inl a b ≫ box f i).app j)
  rw [box, pushout.inl_desc]
  exact (hf j).whiskerRight L

/-- Restriction along a monomorphism which is a levelwise weak equivalence is a trivial fibration
of mapping spaces into an injectively fibrant diagram. -/
theorem rlp_precomp_of_isLevelwiseWeakEquivalence (f : X ⟶ X') [Mono f]
    (hf : IsLevelwiseWeakEquivalence f) (hZ : IsInjectivelyFibrant Z) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (precomp f Z) := fun _ _ i hi ↦
  have : Mono i := hi
  hasLiftingProperty_of_box f i fun u ↦
    hZ _ (mono_box f i) (isLevelwiseWeakEquivalence_box hf i) u

/-- Restriction along a levelwise weak equivalence is a weak equivalence of mapping spaces into
an injectively fibrant diagram. -/
theorem isWeakEquivalence_precomp_of_levelwise {f : X ⟶ X'} (hf : IsLevelwiseWeakEquivalence f)
    (hZ : IsInjectivelyFibrant Z) : IsWeakEquivalence (precomp f Z) := by
  -- the two ends of the cylinder
  let e : Fin 2 → (X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{u})) := fun v ↦
    { app := fun j ↦ CartesianMonoidalCategory.lift (𝟙 _)
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v))
      naturality := fun _ _ a ↦ CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp) }
  have he₀ : ∀ j, (e 0).app j = SSet.ι₀ := fun j ↦
    CartesianMonoidalCategory.hom_ext _ _ (by simp [e]) (by simp [e])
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
  have hinr : IsLevelwiseWeakEquivalence inr := fun j ↦
    have : Mono (((evaluation J SSet.{u}).obj j).map (e 1)) :=
      inferInstanceAs (Mono ((e 1).app j))
    IsWeakEquivalence.of_isPushout
      ((IsPushout.of_hasPushout (e 1) f).map ((evaluation J SSet.{u}).obj j)).flip
      (show IsWeakEquivalence ((e 1).app j) from he₁ j ▸ (isWeakEquivalence_ι _).2)
  have hr' : IsLevelwiseWeakEquivalence r := fun j ↦
    (IsWeakEquivalence.comp_iff_right (hinr j)).1
      (by rw [← NatTrans.comp_app, hr]; exact IsWeakEquivalence.id _)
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
  have hi : IsLevelwiseWeakEquivalence (e 0 ≫ inl) := fun j ↦
    (IsWeakEquivalence.comp_iff_left (hr' j)).1 (by rw [← NatTrans.comp_app, hir]; exact hf j)
  have hpr : IsWeakEquivalence (precomp r Z) :=
    (IsWeakEquivalence.comp_iff_left
      (.of_rlp (rlp_precomp_of_isLevelwiseWeakEquivalence inr hinr hZ))).1
      (by rw [← precomp_comp, hr, precomp_id]; exact IsWeakEquivalence.id _)
  rw [← hir, precomp_comp]
  exact hpr.comp (.of_rlp (rlp_precomp_of_isLevelwiseWeakEquivalence _ hi hZ))

/-- Maps in one component of the mapping space into an injectively fibrant diagram are joined by a
homotopy of maps of diagrams. -/
theorem exists_homotopy_of_π₀_eq (hZ : IsInjectivelyFibrant Z) {u v : X ⟶ Z}
    (h : SSet.π₀.mk (ofHom u) = SSet.π₀.mk (ofHom v)) :
    ∃ H : X ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ Z,
      (∀ j, SSet.ι₀ ≫ H.app j = u.app j) ∧ ∀ j, SSet.ι₁ ≫ H.app j = v.app j := by
  have := kanComplex (X := X) hZ
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq h
  have key : ∀ (w : X ⟶ Z) (i : Fin 2) (j : J),
      SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm E.edge = SSet.yonedaEquiv.symm (ofHom w) →
      X.obj j ◁ SSet.stdSimplex.δ i ≫ (homEquiv (SSet.yonedaEquiv.symm E.edge)).app j =
        CartesianMonoidalCategory.fst (X.obj j) (Δ[0] : SSet.{u}) ≫ w.app j := fun w i j hs ↦
    Eq.trans (congrArg (fun φ ↦ (homEquiv φ).app j) hs) (SSet.hom_ext fun l ↦ by ext p; rfl)
  have hsplit : ∀ j, IsSplitEpi (CartesianMonoidalCategory.fst (X.obj j) (Δ[0] : SSet.{u})) :=
    fun j ↦ ⟨⟨⟨CartesianMonoidalCategory.lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _),
      CartesianMonoidalCategory.lift_fst _ _⟩⟩⟩
  refine ⟨homEquiv (SSet.yonedaEquiv.symm E.edge), fun j ↦ ?_, fun j ↦ ?_⟩ <;>
    have := hsplit j <;>
    refine (cancel_epi (CartesianMonoidalCategory.fst (X.obj j) (Δ[0] : SSet.{u}))).1 ?_
  · rw [← Category.assoc, (fst_comp_ι _).1]
    exact key u 1 j (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, E.src_eq])
  · rw [← Category.assoc, (fst_comp_ι _).2]
    exact key v 0 j (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, E.tgt_eq])

/-- Maps in one component of the mapping space into an injectively fibrant diagram are levelwise
homotopic. -/
theorem isHomotopic_app_of_π₀_eq (hZ : IsInjectivelyFibrant Z) {u v : X ⟶ Z}
    (h : SSet.π₀.mk (ofHom u) = SSet.π₀.mk (ofHom v)) (j : J) :
    IsHomotopic (u.app j) (v.app j) := by
  obtain ⟨H, h₀, h₁⟩ := exists_homotopy_of_π₀_eq hZ h
  exact .of_homotopy (H.app j) (h₀ j) (h₁ j)

/-- Restriction of a map, as a point of the mapping space, is composition. -/
theorem precomp_ofHom (f : X ⟶ Y) (u : Y ⟶ Z) :
    (precomp f Z).app _ (ofHom u) = ofHom (f ≫ u) := by
  refine NatTrans.ext (funext fun j ↦ ?_)
  exact CartesianMonoidalCategory.whiskerRight_fst_assoc (f.app j) _ (u.app j)

/-- A map is determined by its point of the mapping space. -/
theorem ofHom_injective {u v : X ⟶ Y} (h : ofHom u = ofHom v) : u = v := by
  refine NatTrans.ext (funext fun k ↦ ?_)
  have : IsSplitEpi (CartesianMonoidalCategory.fst (X.obj k) (Δ[0] : SSet.{u})) :=
    ⟨⟨⟨CartesianMonoidalCategory.lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _),
      CartesianMonoidalCategory.lift_fst _ _⟩⟩⟩
  exact (cancel_epi (CartesianMonoidalCategory.fst (X.obj k) (Δ[0] : SSet.{u}))).1
    (congrArg (fun φ ↦ φ.app k) h)

/-- Every point of a mapping space is a map. -/
theorem ofHom_surjective (x : (mapSpace X Y) _⦋0⦌) : ∃ f : X ⟶ Y, ofHom f = x := by
  refine ⟨
    { app := fun j ↦
        CartesianMonoidalCategory.lift (𝟙 (X.obj j))
          (SSet.stdSimplex.isTerminalObj₀.from (X.obj j)) ≫ x.app j
      naturality := fun i j a ↦ ?_ }, ?_⟩
  · rw [Category.assoc, ← x.naturality a, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ x.app j) ?_
    exact CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans (Eq.trans (by simp) (Category.assoc _ _ _).symm))
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · refine NatTrans.ext (funext fun j ↦ ?_)
    change CartesianMonoidalCategory.fst _ _ ≫ _ ≫ x.app j = x.app j
    rw [← Category.assoc]
    refine Eq.trans (congrArg (· ≫ x.app j) ?_) (Category.id_comp (x.app j))
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A map along which the mapping spaces into its source and target are invariant has an inverse
up to homotopy. -/
theorem exists_inverse_of_precomp (f : X ⟶ Y) (hX : IsInjectivelyFibrant X)
    (hfX : IsWeakEquivalence (precomp f X)) (hfY : IsWeakEquivalence (precomp f Y)) :
    ∃ g : Y ⟶ X, SSet.π₀.mk (ofHom (f ≫ g)) = SSet.π₀.mk (ofHom (𝟙 X)) ∧
      SSet.π₀.mk (ofHom (g ≫ f)) = SSet.π₀.mk (ofHom (𝟙 Y)) := by
  have := kanComplex (X := X) hX
  have := kanComplex (X := Y) hX
  obtain ⟨c, hc⟩ := hfX.bijective_mapπ₀.2 (SSet.π₀.mk (ofHom (𝟙 X)))
  obtain ⟨φ, rfl⟩ := c.mk_surjective
  obtain ⟨g, rfl⟩ := ofHom_surjective φ
  rw [SSet.mapπ₀_mk, precomp_ofHom] at hc
  refine ⟨g, hc, hfY.bijective_mapπ₀.1 ?_⟩
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, precomp_ofHom, precomp_ofHom, Category.comp_id]
  have := congrArg (SSet.mapπ₀ (postcomp X f)) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
  refine Eq.trans ?_ (this.trans ?_)
  · exact congrArg SSet.π₀.mk (NatTrans.ext (funext fun j ↦ (Category.assoc _ _ _).symm))
  · exact congrArg SSet.π₀.mk (NatTrans.ext (funext fun j ↦
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.id_comp (f.app j)))))

/-- A map of injectively fibrant diagrams along which the mapping spaces into both are invariant
is a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_of_precomp (f : X ⟶ Y) (hX : IsInjectivelyFibrant X)
    (hY : IsInjectivelyFibrant Y) (hfX : IsWeakEquivalence (precomp f X))
    (hfY : IsWeakEquivalence (precomp f Y)) : IsLevelwiseWeakEquivalence f := by
  obtain ⟨g, hfg, hgf⟩ := exists_inverse_of_precomp f hX hfX hfY
  exact fun j ↦ IsWeakEquivalence.of_isHomotopic (g := g.app j)
    (isHomotopic_app_of_π₀_eq hX hfg j) (isHomotopic_app_of_π₀_eq hY hgf j)

end mapSpace

end Canon
