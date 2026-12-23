import Canon.Lemmas.FurtherTheory.StolzTeichner.FibreMaps
import Canon.Lemmas.Supergeometry.Line.SpinPieces

/-!
# Maps of the components of the spin double cover
-/

open TopologicalSpace Set Filter Topology FurtherTheory

noncomputable section

namespace Supermanifold

attribute [local instance] Fock.sumNeg

variable {S S' S'' : Supermanifold.{0}}

namespace LineFamily

variable {Y'' : LineFamily S''} {Y' : LineFamily S'} {Y : LineFamily S} {A'' : Set Y''.total.space}
  {A' : Set Y'.total.space} {A : Set Y.total.space} {f : Hom S' S} {g : Hom S'' S'}
  {φ φ' : Germ A' A} {ψ : Germ A'' A'}

theorem spinMap_neg (hφ : IsIsometricGerm f Y' Y φ) (t : S'.space) (x : Y'.SpinComponents A' t) :
    spinMap hφ t (-x) = -spinMap hφ t x := by
  obtain ⟨a, ha, rfl⟩ := exists_fibreComponent_eq x
  exact congrArg ConnectedComponents.mk (Subtype.ext (Spin.map_neg hφ a))

theorem spinMap_congr (hφ : IsIsometricGerm f Y' Y φ) (hφ' : IsIsometricGerm f Y' Y φ')
    (e : φ = φ') (t : S'.space) (x : Y'.SpinComponents A' t) :
    spinMap hφ t x = spinMap hφ' t x := by
  subst e
  rfl

theorem Spin.map_congr (hφ : IsIsometricGerm f Y' Y φ) (hφ' : IsIsometricGerm f Y' Y φ')
    (e : φ = φ') (a : Y'.Spin A') : map hφ a = map hφ' a := by
  subst e
  rfl

theorem spinMap_spinMap (hφ : IsIsometricGerm f Y' Y φ) (hψ : IsIsometricGerm g Y'' Y' ψ)
    (t : S''.space) (x : Y''.SpinComponents A'' t) :
    spinMap hφ (g t) (spinMap hψ t x) = spinMap (hφ.comp hψ) t x := by
  obtain ⟨a, ha, rfl⟩ := exists_fibreComponent_eq x
  exact congrArg ConnectedComponents.mk (Subtype.ext (Spin.map_map hφ hψ a))

theorem spinMap_id {φ : Germ A A} (h : IsIsometricGerm (.id S) Y Y φ) (e : φ = .id A) (s : S.space)
    (x : Y.SpinComponents A s) : spinMap h s x = x := by
  subst e
  obtain ⟨a, ha, rfl⟩ := exists_fibreComponent_eq x
  exact congrArg ConnectedComponents.mk (Subtype.ext (Spin.map_id h a))

theorem spinMap_flip (h : IsIsometricGerm (parityHom S) Y Y (.flip A)) (s : S.space)
    (x : Y.SpinComponents A s) : spinMap h s x = -x := by
  obtain ⟨a, ha, rfl⟩ := exists_fibreComponent_eq x
  exact congrArg ConnectedComponents.mk (Subtype.ext (Spin.map_flip h a))

theorem bijective_spinMap (hφ : IsIsometricGerm f Y' Y φ) (h : φ.IsFibrewise Y'.proj Y.proj f)
    (c : IsFibrewiseConnected fun y : A' => Y'.proj y) (k : IsProperMap fun y : A' => Y'.proj y)
    (t : S'.space) : Function.Bijective (spinMap hφ t) := by
  refine bijective_mapFibre (Spin.isFibrewiseConnected c) (Spin.isProperMap_proj k) _ _ t
    (fun x hx => ?_) fun a b ha hb e => ?_
  · obtain ⟨y, hy, e⟩ := (h t).surjOn (a := x.point) hx
    obtain ⟨a, rfl, rfl⟩ := Spin.exists_map_eq hφ e.symm
    exact ⟨a, hy, rfl⟩
  · refine (Spin.point_eq_iff.1 ((h t).injOn ha hb (congrArg Spin.point e))).resolve_right ?_
    rintro rfl
    exact Spin.neg_ne_self _ ((Spin.map_neg hφ b).symm.trans e)

/-- The components of the spin double cover of a disjoint union. -/
theorem bijective_sumElim_spinMap {Y₁ Y₂ : LineFamily S} {A₁ : Set Y₁.total.space}
    {A₂ : Set Y₂.total.space} {φ₁ : Germ A₁ A} {φ₂ : Germ A₂ A}
    (h₁ : IsIsometricGerm (.id S) Y₁ Y φ₁) (h₂ : IsIsometricGerm (.id S) Y₂ Y φ₂)
    (h : Function.Bijective (Sum.elim φ₁.toFun φ₂.toFun))
    (c₁ : IsFibrewiseConnected fun y : A₁ => Y₁.proj y) (k₁ : IsProperMap fun y : A₁ => Y₁.proj y)
    (c₂ : IsFibrewiseConnected fun y : A₂ => Y₂.proj y) (k₂ : IsProperMap fun y : A₂ => Y₂.proj y)
    (s : S.space) : Function.Bijective (Sum.elim (spinMap h₁ s) (spinMap h₂ s)) := by
  refine bijective_sumElim_mapFibre (f := Hom.id S) (Spin.isFibrewiseConnected c₁)
    (Spin.isProperMap_proj k₁) (Spin.isFibrewiseConnected c₂) (Spin.isProperMap_proj k₂)
    (Spin.continuous_map h₁) (Spin.continuous_map h₂) _ _ s (fun x hx => ?_) ?_
  · obtain ⟨y | y, e⟩ := h.2 x.point
    · obtain ⟨a, rfl, rfl⟩ := Spin.exists_map_eq h₁ e.symm
      exact .inl ⟨a, (h₁.proj_toFun _).symm.trans hx, rfl⟩
    · obtain ⟨a, rfl, rfl⟩ := Spin.exists_map_eq h₂ e.symm
      exact .inr ⟨a, (h₂.proj_toFun _).symm.trans hx, rfl⟩
  · refine (Spin.injective_map h₁ fun a b e => ?_).sumElim (Spin.injective_map h₂ fun a b e => ?_)
      fun a b e => ?_
    · exact Sum.inl_injective (h.1 (a₁ := .inl a) (a₂ := .inl b) e)
    · exact Sum.inr_injective (h.1 (a₁ := .inr a) (a₂ := .inr b) e)
    · exact Sum.inl_ne_inr (h.1 (a₁ := .inl a.point) (a₂ := .inr b.point) (congrArg Spin.point e))

end LineFamily

open LineFamily

variable {Y₀'' Y₁'' : LineObject S''} {Y₀' Y₁' : LineObject S'} {Y₀ Y₁ Y₂ : LineObject S}
  {f : Hom S' S} {g : Hom S'' S'}

theorem LineObject.points_sign (Y : LineObject S) {s : S.space} {a : Y.Spin (range Y.incl)}
    (ha : Y.proj a.point = s) :
    (Y.points s).sign (fibreComponent a ha : Y.SpinComponents (range Y.incl) s) =
      (Y.direction a.point : ℤ) :=
  rfl

theorem LineObject.Map.points_sign {Y' : LineObject S'} {Y : LineObject S}
    (φ : LineObject.Map f Y' Y) (t : S'.space) (p : Y'.SpinComponents (range Y'.incl) t) :
    (Y.points (f t)).sign (spinMap φ.isIsometric t p) = (Y'.points t).sign p := by
  obtain ⟨a, ha, rfl⟩ := exists_fibreComponent_eq p
  exact congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) (φ.direction_toFun a.point)

namespace LineBordism

/-- The map of the components of the spin double covers that belongs to a map of bordisms. -/
def Map.pieces {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁} (φ : Map f B' B) (t : S'.space) :
    Fock.Bordism.Map (B'.pieces t) (B.pieces (f t)) where
  onSource := spinMap φ.onSource.isIsometric t
  onTarget := spinMap φ.onTarget.isIsometric t
  onPiece := spinMap φ.isIsometric t
  source_neg := spinMap_neg _ t
  target_neg := spinMap_neg _ t
  piece_neg := spinMap_neg _ t
  piece_source p := (spinMap_spinMap B.isIsometric_incoming φ.onSource.isIsometric t p).trans
    ((spinMap_congr _ _ φ.incoming_comp t p).trans
      (spinMap_spinMap φ.isIsometric B'.isIsometric_incoming t p).symm)
  piece_target p := (spinMap_spinMap B.isIsometric_outgoing φ.onTarget.isIsometric t p).trans
    ((spinMap_congr _ _ φ.outgoing_comp t p).trans
      (spinMap_spinMap φ.isIsometric B'.isIsometric_outgoing t p).symm)
  sign_source := φ.onSource.points_sign t
  sign_target := φ.onTarget.points_sign t

theorem Map.IsFibrewise.pieces {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁} {φ : Map f B' B}
    (h : φ.IsFibrewise) (t : S'.space) : (φ.pieces t).IsIso where
  source := bijective_spinMap _ h.1 Y₀'.isFibrewiseConnected_core Y₀'.isProperMap_proj_core t
  target := bijective_spinMap _ h.2.1 Y₁'.isFibrewiseConnected_core Y₁'.isProperMap_proj_core t
  piece := bijective_spinMap _ h.2.2 B'.isFibrewiseConnected B'.isProperMap_core t

theorem Map.IsUnion.pieces {Z₀ Z₁ W₀ W₁ : LineObject S} {B : LineBordism Y₀ Y₁}
    {B' : LineBordism Z₀ Z₁} {B'' : LineBordism W₀ W₁} {φ : Map (.id S) B B''}
    {φ' : Map (.id S) B' B''} (h : φ.IsUnion φ') (s : S.space) :
    (φ.pieces s).IsUnion (φ'.pieces s) where
  source := bijective_sumElim_spinMap _ _ h.1 Y₀.isFibrewiseConnected_core Y₀.isProperMap_proj_core
    Z₀.isFibrewiseConnected_core Z₀.isProperMap_proj_core s
  target := bijective_sumElim_spinMap _ _ h.2.1 Y₁.isFibrewiseConnected_core
    Y₁.isProperMap_proj_core Z₁.isFibrewiseConnected_core Z₁.isProperMap_proj_core s
  piece := bijective_sumElim_spinMap _ _ h.2.2 B.isFibrewiseConnected B.isProperMap_core
    B'.isFibrewiseConnected B'.isProperMap_core s

section Gluing

variable {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂}
  {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core}

theorem IsGluing.injective (h : IsGluing g₁ g₂) : Function.Injective g₂.toFun := fun x y e =>
  Sum.inr_injective (h.2.2.1 (a₁ := .inr x) (a₂ := .inr y) e)

theorem IsGluing.map_target (h : IsGluing g₁ g₂) (b : Y₁.Spin (range Y₁.incl)) :
    Spin.map h.1.1 (Spin.map B₁.isIsometric_outgoing b) =
      Spin.map h.1.2 (Spin.map B₂.isIsometric_incoming b) :=
  (Spin.map_map h.1.1 B₁.isIsometric_outgoing b).trans ((Spin.map_congr _ _ h.2.1.2.2 b).trans
    (Spin.map_map h.1.2 B₂.isIsometric_incoming b).symm)

/-- The two parts of a glued bordism meet only in the core of the object in the middle. -/
theorem IsGluing.exists_target_eq (h : IsGluing g₁ g₂) {a : B₁.family.Spin B₁.core}
    {c : B₂.family.Spin B₂.core} (e : Spin.map h.1.1 a = Spin.map h.1.2 c) :
    ∃ b, Spin.map B₁.isIsometric_outgoing b = a ∧ Spin.map B₂.isIsometric_incoming b = c := by
  have e' : g₁.toFun a.point = g₂.toFun c.point := congrArg Spin.point e
  have ha : a.point ∈ range B₁.outgoing.toFun := by
    by_contra hn
    exact Sum.inl_ne_inr (h.2.2.1 (a₁ := .inl ⟨_, hn⟩) (a₂ := .inr c.point) e')
  obtain ⟨y, hy⟩ := ha
  obtain ⟨b, -, hb⟩ := Spin.exists_map_eq B₁.isIsometric_outgoing hy.symm
  refine ⟨b, hb, Spin.injective_map h.1.2 h.injective ?_⟩
  rw [← h.map_target, hb, e]

theorem IsGluing.eq_or_exists_target_eq (h : IsGluing g₁ g₂) {a a' : B₁.family.Spin B₁.core}
    (e : Spin.map h.1.1 a = Spin.map h.1.1 a') : a = a' ∨ ∃ b b',
      Spin.map B₁.isIsometric_outgoing b = a ∧ Spin.map B₁.isIsometric_outgoing b' = a' ∧
        Spin.map B₂.isIsometric_incoming b = Spin.map B₂.isIsometric_incoming b' := by
  have key {a a' : B₁.family.Spin B₁.core} (e : Spin.map h.1.1 a = Spin.map h.1.1 a') {y}
      (hy : B₁.outgoing.toFun y = a.point) : ∃ b b', Spin.map B₁.isIsometric_outgoing b = a ∧
        Spin.map B₁.isIsometric_outgoing b' = a' ∧
          Spin.map B₂.isIsometric_incoming b = Spin.map B₂.isIsometric_incoming b' := by
    obtain ⟨b, -, rfl⟩ := Spin.exists_map_eq B₁.isIsometric_outgoing hy.symm
    obtain ⟨b', hb', hb⟩ := h.exists_target_eq (e.symm.trans (h.map_target b))
    exact ⟨b, b', rfl, hb', hb.symm⟩
  by_cases ha : a.point ∈ range B₁.outgoing.toFun
  · exact .inr (key e ha.choose_spec)
  by_cases ha' : a'.point ∈ range B₁.outgoing.toFun
  · obtain ⟨b, b', hb, hb', hbb⟩ := key e.symm ha'.choose_spec
    exact .inr ⟨b', b, hb', hb, hbb.symm⟩
  have e' : a.point = a'.point := congrArg Subtype.val (Sum.inl_injective
    (h.2.2.1 (a₁ := .inl ⟨_, ha⟩) (a₂ := .inl ⟨_, ha'⟩) (congrArg Spin.point e)))
  refine .inl ((Spin.point_eq_iff.1 e').resolve_right ?_)
  rintro rfl
  exact Spin.neg_ne_self _ ((Spin.map_neg h.1.1 a').symm.trans e)

theorem IsGluing.exists_map_eq (h : IsGluing g₁ g₂) (a : B.family.Spin B.core) :
    (∃ c, Spin.map h.1.2 c = a) ∨ ∃ c, Spin.map h.1.1 c = a := by
  obtain ⟨x | x, hx⟩ := h.2.2.2 a.point
  · obtain ⟨c, -, hc⟩ := Spin.exists_map_eq h.1.1 hx.symm
    exact .inr ⟨c, hc⟩
  · obtain ⟨c, -, hc⟩ := Spin.exists_map_eq h.1.2 hx.symm
    exact .inl ⟨c, hc⟩

theorem IsGluing.pieces (h : IsGluing g₁ g₂) (s : S.space) : Fock.Bordism.IsGluing (B₂.pieces s)
    (B₁.pieces s) (B.pieces s) (spinMap h.1.2 s) (spinMap h.1.1 s) where
  left_neg := spinMap_neg _ s
  right_neg := spinMap_neg _ s
  left_target p := (spinMap_spinMap h.1.2 B₂.isIsometric_outgoing s p).trans
    (spinMap_congr _ _ h.2.1.2.1 s p)
  right_source p := (spinMap_spinMap h.1.1 B₁.isIsometric_incoming s p).trans
    (spinMap_congr _ _ h.2.1.1 s p)
  left_source p := by
    obtain ⟨b, hb, rfl⟩ := exists_fibreComponent_eq (p : Y₁.SpinComponents (range Y₁.incl) s)
    exact congrArg ConnectedComponents.mk (Subtype.ext (h.map_target b).symm)
  surjective x := by
    obtain ⟨a, ha, rfl⟩ := exists_fibreComponent_eq (x : B.family.SpinComponents B.core s)
    rcases h.exists_map_eq a with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨.inl (fibreComponent c ((h.1.2.proj_toFun c.point).symm.trans ha)), rfl⟩
    · exact ⟨.inr (fibreComponent c ((h.1.1.proj_toFun c.point).symm.trans ha)), rfl⟩
  exists_eq g g' hg := by
    have key (b : Y₁.Spin (range Y₁.incl)) (h₁ h₂) :
        g (fibreComponent (Spin.map B₂.isIsometric_incoming b) h₂ : B₂.family.SpinComponents _ s) =
          g' (fibreComponent (Spin.map B₁.isIsometric_outgoing b) h₁ :
            B₁.family.SpinComponents _ s) :=
      hg (fibreComponent b ((B₂.isIsometric_incoming.proj_toFun b.point).symm.trans h₂) :
        Y₁.SpinComponents _ s)
    refine (exists_mapFibre_eq (p := B.family.spinProj B.core) (f := Hom.id S)
      (Spin.isFibrewiseConnected B₂.isFibrewiseConnected)
      (Spin.isProperMap_proj B₂.isProperMap_core)
      (Spin.isFibrewiseConnected B₁.isFibrewiseConnected)
      (Spin.isProperMap_proj B₁.isProperMap_core)
      (Spin.continuous_map h.1.2) (Spin.continuous_map h.1.1) (fun a => h.1.2.proj_toFun a.point)
      (fun a => h.1.1.proj_toFun a.point) s (fun x hx => ?_) g g' (fun a b ha hb e => ?_)
      (fun a b ha hb e => ?_) fun a b ha hb e => ?_).imp
        fun u hu => ⟨fun c => (hu.1 c).symm, fun c => (hu.2 c).symm⟩
    · rcases h.exists_map_eq x with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact .inl ⟨c, (h.1.2.proj_toFun c.point).symm.trans hx, rfl⟩
      · exact .inr ⟨c, (h.1.1.proj_toFun c.point).symm.trans hx, rfl⟩
    · obtain rfl := Spin.injective_map h.1.2 h.injective e
      rfl
    · rcases h.eq_or_exists_target_eq e with rfl | ⟨b₁, b₂, rfl, rfl, hb'⟩
      · rfl
      · have h₁ : Y₁.proj b₁.point = s := (B₁.isIsometric_outgoing.proj_toFun _).symm.trans ha
        have h₂ : Y₁.proj b₂.point = s := (B₁.isIsometric_outgoing.proj_toFun _).symm.trans hb
        refine (key b₁ ha ((B₂.isIsometric_incoming.proj_toFun _).trans h₁)).symm.trans
          (Eq.trans ?_ (key b₂ hb ((B₂.isIsometric_incoming.proj_toFun _).trans h₂)))
        simp only [hb']
    · obtain ⟨b', rfl, rfl⟩ := h.exists_target_eq e.symm
      exact key b' hb ha

/-- Two points of the source at the same place with the same direction of the time are equal. -/
theorem eq_of_map_incoming_eq (B : LineBordism Y₀ Y₁) {s : S.space}
    {p q : (Y₀.points s).Point} (h : (B.pieces s).source p = (B.pieces s).source q)
    (h' : (Y₀.points s).sign p = (Y₀.points s).sign q) : p = q := by
  have hB := (B.pieces s).isEnds
  refine (hB.eq_or (.inl p) (.inl q) h).elim (fun e => Sum.inl_injective e) fun e => ?_
  have e : -(Y₀.points s).sign q = - -(Y₀.points s).sign p := e
  rw [h'] at e
  exact (hB.ne_zero (.inl q) (self_eq_neg.1 e)).elim

/-- Maps of two bordisms that are compatible with gluing agree on the object in the middle. -/
theorem IsGluing.onSource_eq {Y₂' : LineObject S'} {B₁' : LineBordism Y₀' Y₁'}
    {B₂' : LineBordism Y₁' Y₂'} {B' : LineBordism Y₀' Y₂'} {g₁' : Germ B₁'.core B'.core}
    {g₂' : Germ B₂'.core B'.core} (h : IsGluing g₁ g₂) (h' : IsGluing g₁' g₂') {φ₁ : Map f B₁' B₁}
    {φ₂ : Map f B₂' B₂} {φ : Map f B' B} (e₁ : φ.onFamily.comp g₁' = g₁.comp φ₁.onFamily)
    (e₂ : φ.onFamily.comp g₂' = g₂.comp φ₂.onFamily) (t : S'.space)
    (q : Y₁'.SpinComponents (range Y₁'.incl) t) :
    (φ₂.pieces t).onSource q = (φ₁.pieces t).onTarget q := by
  refine B₂.eq_of_map_incoming_eq ?_
    (((φ₂.pieces t).sign_source q).trans ((φ₁.pieces t).sign_target q).symm)
  obtain ⟨b, hb, rfl⟩ := exists_fibreComponent_eq q
  refine congrArg ConnectedComponents.mk (Subtype.ext (Spin.injective_map h.1.2 h.injective ?_))
  have e : (g₂.comp B₂.incoming).comp φ₂.onSource.germ =
      (g₂.comp B₂.incoming).comp φ₁.onTarget.germ := by
    rw [Germ.comp_assoc, φ₂.incoming_comp, ← Germ.comp_assoc, ← e₂, Germ.comp_assoc, ← h'.2.1.2.2,
      ← Germ.comp_assoc, e₁, Germ.comp_assoc, ← φ₁.outgoing_comp, ← Germ.comp_assoc, h.2.1.2.2]
  have hi := h.1.2.comp B₂.isIsometric_incoming
  exact (Spin.map_map h.1.2 B₂.isIsometric_incoming _).trans
    ((Spin.map_map hi φ₂.onSource.isIsometric b).trans ((Spin.map_congr _ _ e b).trans
      ((Spin.map_map hi φ₁.onTarget.isIsometric b).symm.trans
        (Spin.map_map h.1.2 B₂.isIsometric_incoming _).symm)))

end Gluing

end LineBordism

end Supermanifold

end
