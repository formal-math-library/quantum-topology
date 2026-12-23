import Canon.Lemmas.MainEquivalence.LineImages.TowerCoordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences

/-!
# Maps to families of affine spaces

A map of points with elements that are natural in the points is a map to a family of affine spaces.
It is an equivalence if every point with elements comes from exactly one point.

## Main definitions and results

* `SatakeTheory.MainEquivalence.affineTowerLift`: the map.
* `SatakeTheory.MainEquivalence.isPointEquivalence_affineTowerLift`: when it is an equivalence.
* `SatakeTheory.MainEquivalence.isPointEquivalence_affineTowerMap`: families over equivalent points.
* `SatakeTheory.MainEquivalence.affineTowerLift_comp_map`,
  `SatakeTheory.MainEquivalence.comp_affineTowerLift`: composites with the map.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry.ClassicalPrestack
open DerivedGeometry (ClassicalPrestack)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {V W X Y Z : ClassicalPrestack k}
  {Φ : CommAlgCat.{u} k ⥤ Type u}

/-- The element of a point under a map of points. -/
theorem timesFunctorMap_obj_snd (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (a : (timesFunctor X Φ).obj) :
    ((timesFunctorMap Φ f).obj a).2 = Φ.map (eqToHom (f.w_obj a.1).symm) a.2 := by
  change (Functor.isoWhiskerRight (eqToIso f.w) Φ).inv.app a.1 a.2 = _
  simp

/-- Equivalences of points, with the same elements. -/
theorem isPointEquivalence_timesFunctorMap {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (hf : IsPointEquivalence f) (Φ) : IsPointEquivalence (timesFunctorMap Φ f) where
  bijective_map a b := by
    refine ⟨fun g h e => Subtype.ext ((hf.1 _ _).1 (congrArg Subtype.val e)), fun g => ?_⟩
    obtain ⟨h, hh⟩ := (hf.1 _ _).2 g.1
    let θ := (Functor.isoWhiskerRight (eqToIso f.w) Φ).symm
    have h₁ : θ.hom.app b.1 ((X.p ⋙ Φ).map h a.2) = θ.hom.app b.1 b.2 :=
      (NatTrans.naturality_apply θ.hom h a.2).trans
        ((congrArg (fun m => (Y.p ⋙ Φ).map m (θ.hom.app a.1 a.2)) hh).trans g.2)
    exact ⟨⟨h, (ConcreteCategory.bijective_of_isIso (θ.hom.app b.1)).1 h₁⟩, Subtype.ext hh⟩
  reachesPoints := by
    rintro ⟨y, t⟩
    obtain ⟨x, φ, hφ⟩ := hf.2 y
    have h₁ : Y.p.obj (f.obj x) = Y.p.obj y := @IsHomLift.domain_eq _ _ _ _ Y.p _ _ _ _ _ φ hφ
    have h₂ : Y.p.map φ = eqToHom h₁ :=
      (@IsHomLift.fac' _ _ _ _ Y.p _ _ _ _ _ φ hφ).trans (by simp)
    refine ⟨⟨x, Φ.map (eqToHom (h₁.symm.trans (f.w_obj x))) t⟩, ⟨φ, ?_⟩, ?_⟩
    · refine (congrArg _ (timesFunctorMap_obj_snd f _)).trans ?_
      change Φ.map (Y.p.map φ) _ = t
      rw [h₂]
      simp [← Functor.map_comp_apply]
    · exact IsHomLift.of_fac' _ _ _ h₁ rfl (@IsHomLift.fac' _ _ _ _ Y.p _ _ _ _ _ φ hφ)

/-- Equivalences of points, with the same families of elements. -/
theorem isPointEquivalence_affineTowerMap {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (hf : IsPointEquivalence f) : ∀ d, IsPointEquivalence (affineTowerMap f d)
  | 0 => hf
  | d + 1 => isPointEquivalence_timesFunctorMap (isPointEquivalence_affineTowerMap hf d) _

/-- A natural element as a map to the points with an element. -/
def timesFunctorSection (s : (W.p ⋙ Φ).sections) :
    W.toBasedCategory ⥤ᵇ (timesFunctor W Φ).toBasedCategory where
  obj w := ⟨w, s.1 w⟩
  map f := ⟨f, s.2 f⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- A map of points with natural elements as a map to a family of affine spaces. -/
def affineTowerLift (T : W.toBasedCategory ⥤ᵇ X.toBasedCategory) :
    ∀ {d} (_ : Fin d → (W.p ⋙ forget (CommAlgCat.{u} k)).sections),
      W.toBasedCategory ⥤ᵇ (affineTower X d).toBasedCategory
  | 0, _ => T
  | _ + 1, c => (timesFunctorSection (c (Fin.last _))).comp
      (timesFunctorMap _ (affineTowerLift T fun i => c i.castSucc))

variable {T : W.toBasedCategory ⥤ᵇ X.toBasedCategory} {d : ℕ}
  {c : Fin d → (W.p ⋙ forget (CommAlgCat.{u} k)).sections}

variable (T c) in
/-- The map of points below. -/
theorem affineTowerLift_comp_proj : (affineTowerLift T c).comp (affineTowerProj X d) = T := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih fun i => c i.castSucc

/-- The elements of the image of a point. -/
theorem affineTowerCoord_affineTowerLift (w : W.obj) (i : Fin d) :
    affineTowerCoord X d ((affineTowerLift T c).obj w) i =
      (eqToHom ((affineTowerLift T c).w_obj w).symm).hom ((c i).1 w) := by
  induction d with
  | zero => exact i.elim0
  | succ d ih =>
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [affineTowerCoord, Fin.snoc_last]
      exact timesFunctorMap_obj_snd (affineTowerLift T fun i => c i.castSucc)
        ((timesFunctorSection (c (Fin.last d))).obj w)
    · simp only [affineTowerCoord, Fin.snoc_castSucc]
      exact ih i

/-- **Points with given elements**: a map of points with natural elements is an equivalence to a
family of affine spaces if every point with elements comes from exactly one point. -/
theorem isPointEquivalence_affineTowerLift
    (h₁ : ∀ a b, Function.Injective (T.map : (a ⟶ b) → _))
    (h₂ : ∀ {a b} (g : T.obj a ⟶ T.obj b) (φ : W.p.obj a ⟶ W.p.obj b), X.p.IsHomLift φ g →
      (∀ i, φ.hom ((c i).1 a) = (c i).1 b) → ∃ f : a ⟶ b, T.map f = g)
    (h₃ : ∀ (x : X.obj) (s : Fin d → X.p.obj x), ∃ (w : W.obj) (e : W.p.obj w = X.p.obj x)
      (f : T.obj w ⟶ x), X.p.IsHomLift (𝟙 (X.p.obj x)) f ∧
        ∀ i, (eqToHom e).hom ((c i).1 w) = s i) : IsPointEquivalence (affineTowerLift T c) := by
  have hF := affineTowerLift_comp_proj T c
  have h₀ (w : W.obj) : W.p.obj w = (affineTower X d).p.obj ((affineTowerLift T c).obj w) :=
    ((affineTowerLift T c).w_obj w).symm
  have hc (w i) : affineTowerCoord X d ((affineTowerLift T c).obj w) i =
    (eqToHom (h₀ w)).hom ((c i).1 w) := affineTowerCoord_affineTowerLift w i
  generalize affineTowerLift T c = F at *
  subst hF
  refine ⟨fun a b => ⟨fun f g e => h₁ _ _ (congrArg (affineTowerProj X d).map e), fun ψ => ?_⟩,
    fun z => ?_⟩
  · let φ : W.p.obj a ⟶ W.p.obj b :=
      eqToHom (h₀ a) ≫ (affineTower X d).p.map ψ ≫ eqToHom (h₀ b).symm
    have hφ : (affineTower X d).p.IsHomLift φ ψ :=
      IsHomLift.of_fac' _ _ _ (h₀ a).symm (h₀ b).symm (by simp [φ])
    obtain ⟨f, hf⟩ := h₂ ((affineTowerProj X d).map ψ) φ
      (BasedFunctor.preserves_isHomLift (affineTowerProj X d) φ ψ) fun i => by
        have h := map_affineTowerCoord ψ i
        rw [hc, hc] at h
        refine (congrArg (eqToHom (h₀ b).symm).hom h).trans ?_
        exact congrArg (fun m : W.p.obj b ⟶ _ => m.hom ((c i).1 b)) (eqToHom_trans (h₀ b) _)
    exact ⟨f, injective_affineTowerProj_map _ _ hf⟩
  · have e₀ : X.p.obj ((affineTowerProj X d).obj z) = (affineTower X d).p.obj z :=
      (affineTowerProj X d).w_obj z
    obtain ⟨w, e, (f : (affineTowerProj X d).obj (F.obj w) ⟶ (affineTowerProj X d).obj z), hf,
      hs⟩ := h₃ ((affineTowerProj X d).obj z) fun i =>
        (eqToHom e₀.symm).hom (affineTowerCoord X d z i)
    have e₁ := (h₀ w).symm.trans (e.trans e₀)
    have hp : X.p.map f = eqToHom (((affineTowerProj X d).w_obj (F.obj w)).trans
        (e₁.trans e₀.symm)) :=
      (@IsHomLift.fac' _ _ _ _ X.p _ _ _ _ _ f hf).trans (by simp)
    have hf' : X.p.IsHomLift (eqToHom e₁) f :=
      IsHomLift.of_fac' _ _ _ ((affineTowerProj X d).w_obj _) e₀ (hp.trans (by simp))
    obtain ⟨g, -, hg⟩ := exists_affineTower_hom (y := F.obj w) (y' := z) (eqToHom e₁) f hf'
      fun i => by
        have h := congrArg (eqToHom e₀).hom (hs i)
        have h' {A B C D : CommAlgCat.{u} k} (p : A = B) (q : B = C) (r : A = D) (t : D = C)
            (a : A) : (eqToHom q).hom ((eqToHom p).hom a) =
              (eqToHom t).hom ((eqToHom r).hom a) := by
          subst p q r
          rfl
        rw [hc, h' _ _ e e₀, h, h' _ _ rfl rfl]
        rfl
    exact ⟨w, g, IsHomLift.of_fac' _ _ _ e₁ rfl (hg.trans (by simp))⟩

section Composites

/-- Maps to points with an element agree if they do so on objects and after projection. -/
theorem timesFunctor_ext {F G : W.toBasedCategory ⥤ᵇ (timesFunctor X Φ).toBasedCategory}
    (h : F.comp (timesFunctorProj X Φ) = G.comp (timesFunctorProj X Φ))
    (hobj : ∀ w, F.obj w = G.obj w) : F = G := by
  have := elements_functor_ext (F := F.toFunctor) (G := G.toFunctor) (congrArg (·.toFunctor) h) hobj
  cases F
  cases G
  cases this
  rfl

/-- Values of a functor along equalities. -/
theorem map_eqToHom_map {A B C : CommAlgCat.{u} k} (p : A = B) (q : B = C) (r : A = C)
    (x : Φ.obj A) : Φ.map (eqToHom q) (Φ.map (eqToHom p) x) = Φ.map (eqToHom r) x := by
  subst p q
  simp

/-- Composites of maps of points, with the same elements. -/
theorem timesFunctorMap_comp (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (g : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    timesFunctorMap Φ (f.comp g) = (timesFunctorMap Φ f).comp (timesFunctorMap Φ g) := by
  refine timesFunctor_ext rfl fun y => congrArg (Sigma.mk (g.obj (f.obj y.1))) ?_
  exact (timesFunctorMap_obj_snd (f.comp g) y).trans ((map_eqToHom_map (f.w_obj y.1).symm
    (g.w_obj _).symm _ y.2).symm.trans
      ((timesFunctorMap_obj_snd g ((timesFunctorMap Φ f).obj y)).trans
        (congrArg (Φ.map (eqToHom _)) (timesFunctorMap_obj_snd f y))).symm)

/-- Composites of maps of points, with the same families of elements. -/
theorem affineTowerMap_comp (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (g : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    ∀ d, affineTowerMap (f.comp g) d = (affineTowerMap f d).comp (affineTowerMap g d)
  | 0 => rfl
  | d + 1 => (congrArg (timesFunctorMap _) (affineTowerMap_comp f g d)).trans
      (timesFunctorMap_comp _ _)

/-- Natural elements and composites. -/
theorem affineTowerLift_comp_map {d : ℕ} (T : W.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (c : Fin d → (W.p ⋙ forget (CommAlgCat.{u} k)).sections) :
    (affineTowerLift T c).comp (affineTowerMap f d) = affineTowerLift (T.comp f) c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    exact congrArg (timesFunctorSection (c (Fin.last d))).comp
      ((timesFunctorMap_comp _ _).symm.trans (congrArg (timesFunctorMap _) (ih _)))

/-- The inverse image of a natural element. -/
def pullSection (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory) (s : (W.p ⋙ Φ).sections) :
    (V.p ⋙ Φ).sections :=
  ⟨fun v => Φ.map (eqToHom (F.w_obj v)) (s.1 (F.obj v)), fun {v v'} f => by
    have h : Φ.map (W.p.map (F.map f)) (s.1 (F.obj v)) = s.1 (F.obj v') := s.2 (F.map f)
    have h' : W.p.map (F.map f) = eqToHom (F.w_obj v) ≫ V.p.map f ≫ eqToHom (F.w_obj v').symm :=
      Functor.congr_hom F.w f
    change Φ.map (V.p.map f) (Φ.map (eqToHom (F.w_obj v)) (s.1 (F.obj v))) =
      Φ.map (eqToHom (F.w_obj v')) (s.1 (F.obj v'))
    rw [← h, h', ← Functor.map_comp_apply, ← Functor.map_comp_apply]
    simp⟩

/-- Natural elements after a map of points. -/
theorem comp_timesFunctorSection (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (s : (W.p ⋙ Φ).sections) :
    F.comp (timesFunctorSection s) =
      (timesFunctorSection (pullSection F s)).comp (timesFunctorMap Φ F) := by
  refine timesFunctor_ext rfl fun v => congrArg (Sigma.mk (F.obj v)) (Eq.trans ?_
    (timesFunctorMap_obj_snd F ((timesFunctorSection (pullSection F s)).obj v)).symm)
  exact (Functor.map_id_apply Φ _ (s.1 (F.obj v))).symm.trans
    (map_eqToHom_map (F.w_obj v) (F.w_obj v).symm rfl (s.1 (F.obj v))).symm

/-- Natural elements after a map of points. -/
theorem comp_affineTowerLift {d : ℕ} (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (T : W.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (c : Fin d → (W.p ⋙ forget (CommAlgCat.{u} k)).sections) :
    F.comp (affineTowerLift T c) = affineTowerLift (F.comp T) fun i => pullSection F (c i) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h := ih fun i => c i.castSucc
    let G := affineTowerLift T fun i => c i.castSucc
    exact (congrArg (fun E => BasedFunctor.comp E (timesFunctorMap _ G))
      (comp_timesFunctorSection F (c (Fin.last d)))).trans
        (congrArg (timesFunctorSection (pullSection F (c (Fin.last d)))).comp
          ((timesFunctorMap_comp F G).symm.trans (congrArg (timesFunctorMap _) h)))

end Composites

end SatakeTheory.MainEquivalence

end
