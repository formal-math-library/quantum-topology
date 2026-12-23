import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.Sanity
import Canon.Lemmas.FurtherProofs.ReflectionComparison.KilledClass
import Canon.Lemmas.StableHomotopy.StemCharacter
import Canon.Lemmas.StableHomotopy.ThomHomotopyEquivalence
import Canon.Models.FurtherProofs.AndersonRestriction

/-!
# Our reading of the comparison with stable theories fails in Lean in dimension one for `SO(1)`

For the symmetry type `SO(1)` the inclusion `Σ⁰ MTH_0 → MTH` of the sphere takes the class of the
Hopf map to the identity of `π_1 MTH`, and a theory is a character of `π_1` of the sphere.  So the
comparison (8.22) of Freed–Hopkins, which is the restriction along this inclusion, is not bijective
for `n = 1` and `H_1 = SO(1)`.

## Main results

* `FurtherProofs.ReflectionComparison.not_exists_bijective_comparisonClass_special`: no map that
  is the comparison is bijective.
* `FurtherProofs.ReflectionComparison.not_classification_special`: our reading of the
  classification (8.40) of the theories with symmetry type `SO(1)` by stable classes fails in Lean.
-/

open StiefelThom Matrix CategoryTheory SymmetryType SymmetryType.ReflectionComparisonSanity
  SymmetryType.ReflectionPositiveSanity

namespace FurtherProofs.ReflectionComparison

/-- The first homotopy group of the sphere spectrum has no homomorphisms to `ℂ` if there is an
Anderson dual. -/
theorem eq_one_of_isAndersonDual {m : ℤ} {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual m)
    (a : SequentialSpectrum.sphereSpectrum.{0}.homotopyGroup 1 →* Multiplicative ℂ) : a = 1 := by
  obtain ⟨H, -, θ, -, -, hH, hR, -⟩ := hJ
  obtain ⟨e⟩ := SequentialSpectrum.nonempty_mulEquiv_homotopyGroup_neg_character H θ hR 1
  have := hH.2 (-((1 : ℕ) : ℤ)) (by norm_num)
  exact e.symm.injective (Subsingleton.elim _ _)

/-- For a trivial group and a contractible space the Thom spectrum of frames of no vectors is the
sphere spectrum. -/
theorem nonempty_iso_sphere {Γ P : Type} [Group Γ] [Subsingleton Γ] [TopologicalSpace P]
    [ContractibleSpace P] [MulAction Γ P] (ρ : Γ →* orthogonalGroup (Fin 0) ℝ) :
    Nonempty (SequentialSpectrum.toHomotopyCategory.obj (spectrum ρ P true 0) ≅
      SequentialSpectrum.toHomotopyCategory.obj SequentialSpectrum.sphereSpectrum.{0}) := by
  have hv : ∀ (γ : Γ) (p : P), γ • p = p := fun γ p => by rw [Subsingleton.elim γ 1, one_smul]
  have : MulAction.IsPretransitive Γ Unit := ⟨fun _ _ => ⟨1, Subsingleton.elim _ _⟩⟩
  obtain ⟨p₀, ⟨H⟩⟩ := id_nullhomotopic P
  have h := weakEquivalences_spectrumMap_of_homotopyInverse (n := 0) ρ
    (P := P) (P' := Unit) (f := fun _ => ()) (g := fun _ => p₀)
    (fun _ _ => rfl) continuous_const (fun γ _ => (hv γ p₀).symm) continuous_const
    (h := fun z => H (z.2, z.1)) (fun t γ p => by rw [hv, hv]) (H.continuous.comp continuous_swap)
    (fun p => H.apply_zero p) (fun p => H.apply_one p) (h' := fun _ => ()) (fun _ _ _ => rfl)
    continuous_const (fun _ => rfl) (fun _ => rfl) true
  exact ⟨Localization.Construction.wIso _ h ≪≫
    (thomFundamentalLoops ρ () true).iso SequentialSpectrum.sphereFundamentalLoops⟩

/-- The group `π_1 (Σ⁰ MTH_0)` has no homomorphisms to `ℂ` if there is an Anderson dual. -/
theorem eq_one_lowerSpectrum_special {m : ℤ} {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual m)
    (a : ((Stabilization.special (0 + 1)).lowerSpectrum 0).homotopyGroup 1 →* Multiplicative ℂ) :
    a = 1 := by
  have := subsingleton_lowerGroup_special
  obtain ⟨i⟩ := nonempty_iso_sphere (P := MilnorJoin ((Stabilization.special (0 + 1)).lowerGroup 0))
    ((Stabilization.special (0 + 1)).lowerRep 0).toMonoidHom
  let e := SequentialSpectrum.homotopyGroupMulEquivOfIso i 1
  have h := eq_one_of_isAndersonDual hJ (a.comp e.symm.toMonoidHom)
  refine MonoidHom.ext fun x => ?_
  have h1 := DFunLike.congr_fun h (e x)
  exact (congrArg a (e.symm_apply_apply x)).symm.trans h1

section Localization

/-- A functor on the localization extends the given functor. -/
private theorem lift_map_Q {C K : Type*} [Category C] [Category K] {W : MorphismProperty C}
    {G : C ⥤ K} (h : W.IsInvertedBy G) {X Y : C} (f : X ⟶ Y) :
    (Localization.Construction.lift G h).map (W.Q.map f) = G.map f := by
  first
    | exact eq_of_heq (Functor.hcongr_hom (Localization.Construction.fac G h) f)
    | exact (Category.id_comp _).trans rfl

/-- A transformation that is natural for the maps before localization is natural. -/
private theorem naturality_localization {C K : Type*} [Category C] [Category K]
    {W : MorphismProperty C} (F₁ F₂ : W.Localization ⥤ K)
    (t : ∀ X : C, F₁.obj (W.Q.obj X) ⟶ F₂.obj (W.Q.obj X))
    (ht : ∀ (X Y : C) (f : X ⟶ Y),
      F₁.map (W.Q.map f) ≫ t Y = t X ≫ F₂.map (W.Q.map f))
    {X Y : C} (x : W.Q.obj X ⟶ W.Q.obj Y) : F₁.map x ≫ t Y = t X ≫ F₂.map x := by
  let τ : W.Q ⋙ F₁ ⟶ W.Q ⋙ F₂ := { app := t, naturality := fun X Y f => ht X Y f }
  have e : ∀ Z : C, (Localization.Construction.natTransExtension τ).app (W.Q.obj Z) = t Z :=
    fun Z => Localization.Construction.NatTransExtension.app_eq τ Z
  have h := (Localization.Construction.natTransExtension τ).naturality x
  exact (congrArg (fun z => F₁.map x ≫ z) (e Y)).symm.trans
    (h.trans (congrArg (fun z => z ≫ F₂.map x) (e X)))

/-- Precomposition with a map is bijective if it is after a fully faithful functor. -/
private theorem bijective_comp_of_functor {H : Type*} [Category H] (T : H ⥤ H) [T.Full]
    [T.Faithful] {X M K X' M' : H} (φ : X ⟶ M) (ψ : X' ⟶ M') (s : T.obj X ⟶ X')
    (r : T.obj M ⟶ M') (hs : IsIso s) (hr : IsIso r) (h : T.map φ ≫ r = s ≫ ψ)
    (hψ : Function.Bijective fun u : M' ⟶ T.obj K => ψ ≫ u) :
    Function.Bijective fun u : M ⟶ K => φ ≫ u := by
  have k : ∀ u : M ⟶ K, s ≫ ψ ≫ inv r ≫ T.map u = T.map (φ ≫ u) := fun u => by
    rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id_assoc, ← T.map_comp]
  refine ⟨fun u v huv => T.map_injective ?_, fun y => ?_⟩
  · have h₁ := (k u).trans ((congrArg (fun z => T.map z) huv).trans (k v).symm)
    exact (cancel_epi (inv r)).1 (hψ.1 ((cancel_epi s).1 h₁))
  · obtain ⟨w, hw⟩ := hψ.2 (inv s ≫ T.map y)
    obtain ⟨u, hu⟩ := T.map_surjective (r ≫ w)
    refine ⟨u, T.map_injective ((k u).symm.trans ?_)⟩
    rw [hu, IsIso.inv_hom_id_assoc]
    exact (congrArg (fun z => s ≫ z) hw).trans (IsIso.hom_inv_id_assoc s _)

variable {A C : Type 1} [Category.{0} A] [Category.{0} C] {F : A ⥤ C}

private theorem span_hom_ext {D E : PositivitySpan F} (f g : PositivitySpan.Hom D E)
    (h₁ : f.bulk = g.bulk) (h₂ : f.boundary = g.boundary) (h₃ : f.positive = g.positive) :
    f = g := by
  obtain ⟨b, c, p, _, _⟩ := f
  obtain ⟨b', c', p', _, _⟩ := g
  obtain rfl : b = b' := h₁
  obtain rfl : c = c' := h₂
  obtain rfl : p = p' := h₃
  rfl

variable (F) in
/-- The positive part of a span. -/
private abbrev spanPositive : PositivitySpan F ⥤ A where
  obj D := D.positive
  map f := f.positive
  map_id _ := rfl
  map_comp _ _ := rfl

variable (F) in
/-- The span with the boundary in place of the bulk. -/
private abbrev spanCone : PositivitySpan F ⥤ PositivitySpan F where
  obj D :=
    { bulk := D.boundary
      boundary := D.boundary
      positive := D.positive
      incl := 𝟙 D.boundary
      proj := D.proj }
  map f :=
    { bulk := f.boundary
      boundary := f.boundary
      positive := f.positive
      incl_comm := (Category.id_comp _).trans (Category.comp_id _).symm
      proj_comm := f.proj_comm }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (F) in
/-- The span of identities on an object. -/
private abbrev spanConstant : A ⥤ PositivitySpan F where
  obj P :=
    { bulk := F.obj P
      boundary := F.obj P
      positive := P
      incl := 𝟙 (F.obj P)
      proj := 𝟙 (F.obj P) }
  map p :=
    { bulk := F.map p
      boundary := F.map p
      positive := p
      incl_comm := (Category.id_comp _).trans (Category.comp_id _).symm
      proj_comm := (Category.id_comp _).trans (Category.comp_id _).symm }
  map_id P := span_hom_ext _ _ (F.map_id P) (F.map_id P) rfl
  map_comp p q := span_hom_ext _ _ (F.map_comp p q) (F.map_comp p q) rfl

private def spanCollapse (D : PositivitySpan F) : (spanCone F).obj D ⟶ D where
  bulk := D.incl
  boundary := 𝟙 D.boundary
  positive := 𝟙 D.positive
  incl_comm := rfl
  proj_comm := (congrArg (fun z => D.proj ≫ z) (F.map_id D.positive)).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)

private def spanUnit (D : PositivitySpan F) :
    (spanCone F).obj D ⟶ (spanConstant F).obj D.positive where
  bulk := D.proj
  boundary := D.proj
  positive := 𝟙 D.positive
  incl_comm := (Category.id_comp _).trans (Category.comp_id _).symm
  proj_comm := congrArg (fun z => D.proj ≫ z) (F.map_id D.positive)

private theorem spanCollapse_naturality {X Y : PositivitySpan F} (f : X ⟶ Y) :
    (spanCone F).map f ≫ spanCollapse Y = spanCollapse X ≫ f :=
  span_hom_ext _ _ f.incl_comm.symm ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

private theorem spanUnit_naturality {X Y : PositivitySpan F} (f : X ⟶ Y) :
    (spanCone F).map f ≫ spanUnit Y = spanUnit X ≫ (spanConstant F).map f.positive :=
  span_hom_ext _ _ f.proj_comm.symm f.proj_comm.symm
    ((Category.comp_id _).trans (Category.id_comp _).symm)

variable {B : MorphismProperty C} {W : MorphismProperty A} {S : MorphismProperty (PositivitySpan F)}

/-- A class of maps of spans is determined by its positive part, which is arbitrary, if the leg to
the bulk is a weak equivalence. -/
private theorem bijective_positive_map
    (hS : ∀ (X Y : PositivitySpan F) (f : X ⟶ Y),
      S f ↔ B f.bulk ∧ B f.boundary ∧ W f.positive)
    (hB : ∀ X : C, B (𝟙 X)) (hW : ∀ X : A, W (𝟙 X))
    (hF : ∀ (P P' : A) (p : P ⟶ P'), W p → B (F.map p))
    (hp : S.IsInvertedBy (spanPositive F ⋙ W.Q)) {D E : PositivitySpan F}
    (hD : B D.incl) (hE' : B E.proj) :
    Function.Bijective fun x : S.Q.obj D ⟶ S.Q.obj E =>
      ((Localization.Construction.lift (spanPositive F ⋙ W.Q) hp).map x :
        W.Q.obj D.positive ⟶ W.Q.obj E.positive) := by
  have hT : W.IsInvertedBy (spanConstant F ⋙ S.Q) := fun _ _ p h =>
    S.Q_inverts ((spanConstant F).map p) ((hS _ _ _).2 ⟨hF _ _ p h, hF _ _ p h, h⟩)
  have hG : S.IsInvertedBy (spanCone F ⋙ S.Q) := fun _ _ f h =>
    S.Q_inverts ((spanCone F).map f)
      ((hS _ _ _).2 ⟨((hS _ _ f).1 h).2.1, ((hS _ _ f).1 h).2.1, ((hS _ _ f).1 h).2.2⟩)
  let p := Localization.Construction.lift (spanPositive F ⋙ W.Q) hp
  let t := Localization.Construction.lift (spanConstant F ⋙ S.Q) hT
  let g := Localization.Construction.lift (spanCone F ⋙ S.Q) hG
  let pm (X Y : PositivitySpan F) (x : S.Q.obj X ⟶ S.Q.obj Y) :
    W.Q.obj X.positive ⟶ W.Q.obj Y.positive := p.map x
  let tm (P P' : A) (z : W.Q.obj P ⟶ W.Q.obj P') :
    S.Q.obj ((spanConstant F).obj P) ⟶ S.Q.obj ((spanConstant F).obj P') := t.map z
  have iD : IsIso (S.Q.map (spanCollapse D)) :=
    S.Q_inverts _ ((hS _ _ (spanCollapse D)).2 ⟨hD, hB _, hW _⟩)
  have iE : IsIso (S.Q.map (spanUnit E)) :=
    S.Q_inverts _ ((hS _ _ (spanUnit E)).2 ⟨hE', hE', hW _⟩)
  have n₁ : ∀ x : S.Q.obj D ⟶ S.Q.obj E,
      g.map x ≫ S.Q.map (spanCollapse E) = S.Q.map (spanCollapse D) ≫ x := fun x =>
    naturality_localization g (𝟭 _) (fun X => S.Q.map (spanCollapse X)) (fun X Y f =>
      (congrArg (fun z => z ≫ S.Q.map (spanCollapse Y)) (lift_map_Q hG f)).trans
        ((S.Q.map_comp ((spanCone F).map f) (spanCollapse Y)).symm.trans
          ((congrArg (fun z => S.Q.map z) (spanCollapse_naturality f)).trans
            (S.Q.map_comp (spanCollapse X) f)))) x
  have n₂ : ∀ x : S.Q.obj D ⟶ S.Q.obj E,
      g.map x ≫ S.Q.map (spanUnit E) =
        S.Q.map (spanUnit D) ≫ tm D.positive E.positive (pm D E x) := fun x =>
    naturality_localization g (p ⋙ t) (fun X => S.Q.map (spanUnit X)) (fun X Y f =>
      (congrArg (fun z => z ≫ S.Q.map (spanUnit Y)) (lift_map_Q hG f)).trans
        ((S.Q.map_comp ((spanCone F).map f) (spanUnit Y)).symm.trans
          ((congrArg (fun z => S.Q.map z) (spanUnit_naturality f)).trans
            ((S.Q.map_comp (spanUnit X) ((spanConstant F).map f.positive)).trans
              (congrArg (fun z => S.Q.map (spanUnit X) ≫ z)
                ((congrArg (fun z => t.map z) (lift_map_Q hp f)).trans
                  (lift_map_Q hT f.positive)).symm))))) x
  have pt : ∀ (P P' : A) (q : W.Q.obj P ⟶ W.Q.obj P'), pm _ _ (tm P P' q) = q := fun P P' q =>
    (Category.comp_id _).symm.trans ((naturality_localization (t ⋙ p) (𝟭 _)
      (fun P => 𝟙 (W.Q.obj P)) (fun X Y f => (Category.comp_id _).trans
        (((congrArg (fun z => p.map z) (lift_map_Q hT f)).trans
          (lift_map_Q hp ((spanConstant F).map f))).trans (Category.id_comp _).symm)) q).trans
            (Category.id_comp _))
  have pre : ∀ (X Y Z : PositivitySpan F) (f : X ⟶ Y) (y : S.Q.obj Y ⟶ S.Q.obj Z),
      pm X Z (S.Q.map f ≫ y) = W.Q.map f.positive ≫ pm Y Z y := fun X Y Z f y =>
    (p.map_comp (S.Q.map f) y).trans (congrArg (fun z => z ≫ pm Y Z y) (lift_map_Q hp f))
  have post : ∀ (X Y Z : PositivitySpan F) (y : S.Q.obj X ⟶ S.Q.obj Y) (f : Y ⟶ Z),
      pm X Z (y ≫ S.Q.map f) = pm X Y y ≫ W.Q.map f.positive := fun X Y Z y f =>
    (p.map_comp y (S.Q.map f)).trans (congrArg (fun z => pm X Y y ≫ z) (lift_map_Q hp f))
  have i₁ : ∀ (P P' : A) (z : W.Q.obj P ⟶ W.Q.obj P'), W.Q.map (𝟙 P) ≫ z = z := fun P P' z => by
    rw [W.Q.map_id, Category.id_comp]
  have i₂ : ∀ (P P' : A) (z : W.Q.obj P ⟶ W.Q.obj P'), z ≫ W.Q.map (𝟙 P') = z := fun P P' z => by
    rw [W.Q.map_id, Category.comp_id]
  have key : ∀ x : S.Q.obj D ⟶ S.Q.obj E,
      ∃ y : S.Q.obj ((spanCone F).obj D) ⟶ S.Q.obj ((spanCone F).obj E),
        y ≫ S.Q.map (spanCollapse E) = S.Q.map (spanCollapse D) ≫ x ∧
        y ≫ S.Q.map (spanUnit E) =
          S.Q.map (spanUnit D) ≫ tm D.positive E.positive (pm D E x) :=
    fun x => ⟨g.map x, n₁ x, n₂ x⟩
  refine ⟨fun x y hxy => ?_, fun q => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := key x
    obtain ⟨b, hb, hb'⟩ := key y
    have hxy' : pm D E x = pm D E y := hxy
    have hab : a = b := (cancel_mono (S.Q.map (spanUnit E))).1
      (ha'.trans ((congrArg (fun z => S.Q.map (spanUnit D) ≫ tm D.positive E.positive z)
        hxy').trans hb'.symm))
    exact (cancel_epi (S.Q.map (spanCollapse D))).1
      (ha.symm.trans ((congrArg (fun z => z ≫ S.Q.map (spanCollapse E)) hab).trans hb))
  · obtain ⟨r, hr⟩ : ∃ r : S.Q.obj ((spanConstant F).obj D.positive) ⟶
        S.Q.obj ((spanCone F).obj E),
        r ≫ S.Q.map (spanUnit E) = tm D.positive E.positive q :=
      ⟨tm D.positive E.positive q ≫ inv (S.Q.map (spanUnit E)),
        (Category.assoc _ _ _).trans ((congrArg (fun z => tm D.positive E.positive q ≫ z)
          (IsIso.inv_hom_id _)).trans (Category.comp_id _))⟩
    obtain ⟨x, hx⟩ : ∃ x : S.Q.obj D ⟶ S.Q.obj E, S.Q.map (spanCollapse D) ≫ x =
        S.Q.map (spanUnit D) ≫ r ≫ S.Q.map (spanCollapse E) :=
      ⟨inv (S.Q.map (spanCollapse D)) ≫ S.Q.map (spanUnit D) ≫ r ≫ S.Q.map (spanCollapse E),
        IsIso.hom_inv_id_assoc _ _⟩
    have h₁ : pm _ _ r = q := (i₂ D.positive E.positive
        (pm ((spanConstant F).obj D.positive) ((spanCone F).obj E) r)).symm.trans
      ((post _ _ _ r (spanUnit E)).symm.trans
        ((congrArg (pm ((spanConstant F).obj D.positive) ((spanConstant F).obj E.positive))
          hr).trans (pt D.positive E.positive q)))
    have h₂ : pm _ _ (r ≫ S.Q.map (spanCollapse E)) = q :=
      (post _ _ _ r (spanCollapse E)).trans
        ((i₂ D.positive E.positive
          (pm ((spanConstant F).obj D.positive) ((spanCone F).obj E) r)).trans h₁)
    have h₃ : pm _ _ (S.Q.map (spanUnit D) ≫ r ≫ S.Q.map (spanCollapse E)) = q :=
      (pre _ _ _ (spanUnit D) (r ≫ S.Q.map (spanCollapse E))).trans
        ((i₁ D.positive E.positive _).trans h₂)
    have h₄ : pm D E x = q := (i₁ D.positive E.positive (pm D E x)).symm.trans
      ((pre _ _ _ (spanCollapse D) x).symm.trans
        ((congrArg (fun z => pm _ _ z) hx).trans h₃))
    exact ⟨x, h₄⟩

/-- If restriction along a map of spans is bijective, then so is restriction along its positive
part. -/
private theorem bijective_comp_positive {D D' E : PositivitySpan F} (f : D ⟶ D') {V : Type*}
    (k : V ≃ (S.Q.obj D' ⟶ S.Q.obj E)) (c : V → (S.Q.obj D ⟶ S.Q.obj E))
    (hc : ∀ v, S.Q.map f ≫ k v = c v) (hbij : Function.Bijective c)
    (hS : ∀ (X Y : PositivitySpan F) (f : X ⟶ Y),
      S f ↔ B f.bulk ∧ B f.boundary ∧ W f.positive)
    (hB : ∀ X : C, B (𝟙 X)) (hW : ∀ X : A, W (𝟙 X))
    (hF : ∀ (P P' : A) (p : P ⟶ P'), W p → B (F.map p))
    (hD : B D.incl) (hD' : B D'.incl) (hE' : B E.proj) :
    Function.Bijective fun u : W.Q.obj D'.positive ⟶ W.Q.obj E.positive =>
      W.Q.map f.positive ≫ u := by
  have hp : S.IsInvertedBy (spanPositive F ⋙ W.Q) := fun _ _ f h =>
    W.Q_inverts f.positive ((hS _ _ f).1 h).2.2
  have b := bijective_positive_map hS hB hW hF hp hD hE'
  have b' := bijective_positive_map hS hB hW hF hp hD' hE'
  let p := Localization.Construction.lift (spanPositive F ⋙ W.Q) hp
  let pm (X Y : PositivitySpan F) (x : S.Q.obj X ⟶ S.Q.obj Y) :
    W.Q.obj X.positive ⟶ W.Q.obj Y.positive := p.map x
  have e₁ : ∀ v, pm D E (S.Q.map f ≫ k v) = W.Q.map f.positive ≫ pm D' E (k v) := fun v =>
    (p.map_comp (S.Q.map f) (k v)).trans
      (congrArg (fun z => z ≫ pm D' E (k v)) (lift_map_Q hp f))
  have e : ∀ v, W.Q.map f.positive ≫ pm D' E (k v) = pm D E (c v) := fun v =>
    (e₁ v).symm.trans (congrArg (pm D E) (hc v))
  have h := b.comp hbij
  have hb : Function.Bijective fun v => pm D E (c v) := h
  refine (Function.Bijective.of_comp_iff _ (b'.comp k.bijective)).1 ?_
  refine ⟨fun u v huv => hb.1 ((e u).symm.trans (Eq.trans huv (e v))), fun y => ?_⟩
  obtain ⟨v, hv⟩ := hb.2 y
  exact ⟨v, (e v).trans hv⟩

end Localization

open SymmetryType.Stabilization SymmetryType.Stabilization.ReflectionLift in
private theorem weakEquivalences_shift_special :
    SequentialSpectrum.weakEquivalences (Stabilization.special (0 + 1)).madsenTillmannShift :=
  (SequentialSpectrum.weakEquivalences_loopMap_iff
    (Stabilization.special (0 + 1)).madsenTillmannShift).1
      (borelWeakEquivalences_stableTwistToShift (T := Stabilization.special (0 + 1)))

open SymmetryType.Stabilization SymmetryType.Stabilization.ReflectionLift in
private theorem suspensionMap_comp_shift_special :
    SequentialSpectrum.suspensionMap ((Stabilization.special (0 + 1)).lowerToStable 0) ≫
        (Stabilization.special (0 + 1)).madsenTillmannShift =
      lowerShift (Stabilization.special (0 + 1)) 0 ≫
        SequentialSpectrum.shiftOneMap ((Stabilization.special (0 + 1)).lowerToStable 0) := by
  first
    | exact (suspensionMap_lowerToStable_comp_shift 0).symm
    | exact suspensionMap_lowerToStable_comp_shift 0

/-- **The comparison with stable theories is not bijective** for the symmetry type `SO(1)`. -/
theorem not_exists_bijective_comparisonClass_special
    (L : (Stabilization.special (0 + 1)).ReflectionLift) {J : SequentialSpectrum.{0}}
    (hJ : J.IsAndersonDual 0) :
    ¬ ∃ c : (SequentialSpectrum.weakEquivalences.Q.obj
          (Stabilization.special (0 + 1)).madsenTillmann ⟶
        SequentialSpectrum.weakEquivalences.Q.obj (SequentialSpectrum.suspension^[0 + 1 + 1] J)) →
        L.SpanTheoryClasses J,
      (∀ u x, c u = x ↔ L.comparisonMap u = x) ∧ Function.Bijective c := by
  rintro ⟨c, hc, hbij⟩
  obtain ⟨t, ht, ht'⟩ := exists_ne_one_lowerToStable_eq_one
  have hK : (SequentialSpectrum.suspension^[0 + 1 + 1] J).IsAndersonDual 2 := by
    have := hJ.iterate_suspension (0 + 1 + 1)
    simpa using this
  refine not_bijective_comp hK (SequentialSpectrum.toHomotopyCategory.map
    ((Stabilization.special (0 + 1)).lowerToStable 0)) (eq_one_lowerSpectrum_special hJ) ht ?_ ?_
  · exact ht'
  · have h := bijective_comp_positive (F := GSpectrum.signLoopFunctor)
      (B := GSpectrum.borelWeakEquivalences ℤˣ) (W := SequentialSpectrum.weakEquivalences.{0})
      L.stageToStableSpan
      (L.stableClassesEquiv (SequentialSpectrum.suspension^[0 + 1 + 1] J)).symm c
      (fun u => (hc u _).1 rfl) hbij (fun _ _ _ => Iff.rfl)
      (fun X => by
        first
          | exact MorphismProperty.id_mem _ X
          | exact SequentialSpectrum.weakEquivalences.id_mem X.toSequentialSpectrum)
      (fun X => MorphismProperty.id_mem _ X)
      (fun _ _ p hp => (SequentialSpectrum.weakEquivalences_loopMap_iff p).2 hp)
      (borelWeakEquivalences_span_incl_special L) L.borelWeakEquivalences_stableSpan_incl
      (by
        first
          | exact MorphismProperty.id_mem _ _
          | exact SequentialSpectrum.weakEquivalences.id_mem _)
    have e : SequentialSpectrum.hoSuspension.{0}.map (SequentialSpectrum.toHomotopyCategory.map
        ((Stabilization.special (0 + 1)).lowerToStable 0)) =
        SequentialSpectrum.toHomotopyCategory.map (SequentialSpectrum.suspensionMap
          ((Stabilization.special (0 + 1)).lowerToStable 0)) := by
      first
        | rfl
        | exact (Category.id_comp _).trans rfl
    exact bijective_comp_of_functor SequentialSpectrum.hoSuspension.{0} _
      (SequentialSpectrum.toHomotopyCategory.map (SequentialSpectrum.shiftOneMap
        ((Stabilization.special (0 + 1)).lowerToStable 0)))
      (SequentialSpectrum.toHomotopyCategory.map (lowerShift (Stabilization.special (0 + 1)) 0))
      (SequentialSpectrum.toHomotopyCategory.map
        (Stabilization.special (0 + 1)).madsenTillmannShift)
      (SequentialSpectrum.weakEquivalences.Q_inverts _ (weakEquivalences_suspensionToShift _))
      (SequentialSpectrum.weakEquivalences.Q_inverts _ weakEquivalences_shift_special)
      ((congrArg (fun z => z ≫ SequentialSpectrum.toHomotopyCategory.map
        (Stabilization.special (0 + 1)).madsenTillmannShift) e).trans
          ((SequentialSpectrum.toHomotopyCategory.map_comp _ _).symm.trans
            ((congrArg (fun z => SequentialSpectrum.toHomotopyCategory.map z)
              suspensionMap_comp_shift_special).trans
                (SequentialSpectrum.toHomotopyCategory.map_comp _ _)))) h

/-- **Our reading of the classification by stable classes fails in Lean in dimension one** for the symmetry type `SO(1)`:
the conclusion of Freed–Hopkins (8.40), as we formalise it, fails there, so in dimension `n = 1` our formalisation needs a hypothesis
on `ρ_1`, as that it is onto `O(1)`. -/
theorem not_classification_special :
    ¬ ((∃ J : SequentialSpectrum.{0}, J.IsAndersonDual 0) ∧
      ∀ T : (SymmetryType.special (0 + 1)).Stabilization, Nonempty T.ReflectionLift ∧
        ∀ (L : T.ReflectionLift) (J : SequentialSpectrum.{0}), J.IsAndersonDual 0 →
          ∃ c : (SequentialSpectrum.weakEquivalences.Q.obj T.madsenTillmann ⟶
              SequentialSpectrum.weakEquivalences.Q.obj
                (SequentialSpectrum.suspension^[0 + 1 + 1] J)) →
              L.SpanTheoryClasses J,
            (∀ u x, c u = x ↔ L.comparisonMap u = x) ∧ Function.Bijective c) := by
  rintro ⟨⟨J, hJ⟩, h⟩
  obtain ⟨⟨L⟩, h⟩ := h (Stabilization.special (0 + 1))
  exact not_exists_bijective_comparisonClass_special L hJ (h L J hJ)

end FurtherProofs.ReflectionComparison

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
