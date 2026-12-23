import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.Frames
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.ElementPoints

/-!
# Frames with lifts to an affine scheme

Let `G` be a morphism from a functor of points `P` to a prestack in groupoids with a retraction `V`,
and let `x` be a point of `P` over an algebra `A`.  The frames for `G` at the points of the
prestack, together with lifts of their retractions to maps out of `A`, have as elements the points
of `Spec A`. When the pairs of maps out of `A` with one image of `x` are the maps out of `B` and the
automorphisms of the images of the points over `x` are the maps out of `C`, the frames with lifts at
these images are the maps out of the pushout of `B` and `C` over `A`.

## Main definitions and results

* `SatakeTheory.framedLifts`: the frames with lifts;
* `SatakeTheory.chartSection`, `SatakeTheory.isEquivalence_chartSection`: their elements;
* `SatakeTheory.framedElement`, `SatakeTheory.bijective_framedElement`: those at the images of points.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory

variable {k : Type u} [CommRing k] {S : ClassicalPrestack k} {P : CommAlgCat.{u} k ⥤ Type u}
  (G : (ofFunctor P).toBasedCategory ⥤ᵇ S.toBasedCategory)
  (V : S.toBasedCategory ⥤ᵇ (ofFunctor P).toBasedCategory) {A : CommAlgCat.{u} k} (x : P.obj A)

/-- The maps of algebras that take a point to a given one. -/
def pointLifts : (ofFunctor P).obj ⥤ Type u where
  obj y := {s : A ⟶ y.1 // P.map s x = y.2}
  map g := ↾fun s => ⟨s.1 ≫ g.1, (Functor.map_comp_apply P _ _ _).trans
    ((congrArg (P.map g.1) s.2).trans g.2)⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (Category.comp_id s.1)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s => Subtype.ext
    (Category.assoc s.1 f.1 g.1).symm

/-- The frames at the points together with lifts of their retractions. -/
def liftedFrames : S.obj ⥤ Type u where
  obj b := (pointLifts x).obj (V.obj b) × Frame G V b
  map m := ↾fun f => ((pointLifts x).map (V.map m) f.1, (frames G V).map m f.2)
  map_id b := ConcreteCategory.hom_ext _ _ fun f => by
    refine Prod.ext ?_ (Functor.map_id_apply (frames G V) _ _)
    exact (Functor.map_id_apply (V.toFunctor ⋙ pointLifts x) _ _)
  map_comp m n := ConcreteCategory.hom_ext _ _ fun f => by
    refine Prod.ext ?_ (Functor.map_comp_apply (frames G V) _ _ _)
    exact (Functor.map_comp_apply (V.toFunctor ⋙ pointLifts x) _ _ _)

/-- The frames with lifts in a larger universe. -/
@[reducible] def framedLifts : S.obj ⥤ Type (u + 1) := liftedFrames G V x ⋙ uliftFunctor.{u + 1}

/-- The points over a given one. -/
@[reducible] def pointChart : (coyoneda.obj (op A)).Elements ⥤ (ofFunctor P).obj :=
  CategoryOfElements.map (coyonedaEquiv.symm x)

variable {G V} (hV : G.toFunctor ⋙ V.toFunctor = CategoryTheory.Functor.id (ofFunctor P).obj)

/-- The lifts of a point as lifts of the retraction of its image. -/
def retractedLift (y : (ofFunctor P).obj) (l : (pointLifts x).obj y) :
    (pointLifts x).obj (V.obj (G.obj y)) :=
  (pointLifts x).map (eqToHom (retraction_obj hV y).symm) l

theorem map_retractedLift {y y' : (ofFunctor P).obj} (m : y ⟶ y') (l : (pointLifts x).obj y) :
    (pointLifts x).map (V.map (G.map m)) (retractedLift x hV y l) =
      retractedLift x hV y' ((pointLifts x).map m l) := by
  rw [retraction_map hV]
  refine (Functor.map_comp_apply (pointLifts x) _ _ _).symm.trans ?_
  rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact Functor.map_comp_apply (pointLifts x) _ _ _

theorem map_retraction_retractedLift (y : (ofFunctor P).obj) (l : (pointLifts x).obj y) :
    (pointLifts x).map (eqToHom (retraction_obj hV y)) (retractedLift x hV y l) = l := by
  refine (Functor.map_comp_apply (pointLifts x) _ _ _).symm.trans ?_
  rw [eqToHom_trans, eqToHom_refl]
  exact Functor.map_id_apply (pointLifts x) _ _

theorem bijective_retractedLift (y : (ofFunctor P).obj) :
    Function.Bijective (retractedLift x hV y) :=
  (isIso_iff_bijective _).1 inferInstance

/-- The lift at a point over the given one. -/
@[reducible] def chartLift (z : (coyoneda.obj (op A)).Elements) :
    (pointLifts x).obj (V.obj (G.obj ((pointChart x).obj z))) :=
  retractedLift x hV ((pointChart x).obj z) ⟨z.2, rfl⟩

theorem map_chartLift {z w : (coyoneda.obj (op A)).Elements} (g : z ⟶ w) :
    (pointLifts x).map (V.map (G.map ((pointChart x).map g))) (chartLift x hV z) =
      chartLift x hV w :=
  (map_retractedLift x hV _ _).trans (congrArg _ (Subtype.ext g.2))

/-- The points of the chart with the frames of identities. -/
def chartSection : (coyoneda.obj (op A)).Elements ⥤ (framedLifts G V x).Elements where
  obj z := ⟨G.obj ((pointChart x).obj z), ⟨(chartLift x hV z,
    (autFramesEquiv hV ((pointChart x).obj z)).symm ⟨𝟙 _, S.p.map_id _⟩)⟩⟩
  map g := CategoryOfElements.homMk _ _ (G.map ((pointChart x).map g)) (ULift.ext _ _ (Prod.ext
    (map_chartLift x hV g) ((frameSection hV).map ((pointChart x).map g)).2))
  map_id z := CategoryOfElements.ext _ _ _ ((pointChart x ⋙ G.toFunctor).map_id z)
  map_comp f g := CategoryOfElements.ext _ _ _ ((pointChart x ⋙ G.toFunctor).map_comp f g)

theorem chartSection_base : (chartSection x hV ⋙ CategoryOfElements.π _) ⋙ S.p =
    CategoryOfElements.π (coyoneda.obj (op A)) :=
  congrArg (pointChart x ⋙ ·) G.w

/-- A morphism of images that keeps the frames of identities comes from the points. -/
theorem map_retraction_of_frames {y y' : (ofFunctor P).obj} (m : G.obj y ⟶ G.obj y')
    (h : (frames G V).map m ((autFramesEquiv hV y).symm ⟨𝟙 _, S.p.map_id _⟩) =
      (autFramesEquiv hV y').symm ⟨𝟙 _, S.p.map_id _⟩) :
    G.map (eqToHom (retraction_obj hV y).symm ≫ V.map m ≫ eqToHom (retraction_obj hV y')) = m := by
  have hf := frames_fac G V m ((autFramesEquiv hV y).symm ⟨𝟙 _, S.p.map_id _⟩)
  rw [h] at hf
  change G.map (V.map m) ≫ G.map _ ≫ 𝟙 _ = (G.map _ ≫ 𝟙 _) ≫ m at hf
  rw [Category.comp_id, Category.comp_id] at hf
  rw [G.map_comp, G.map_comp, hf, ← Category.assoc, ← G.map_comp, eqToHom_trans, eqToHom_refl,
    G.map_id, Category.id_comp]

/-- The frames are isomorphisms over the retractions. -/
theorem map_frame {b : S.obj} (φ : Frame G V b) :
    V.map φ.1 = eqToHom (retraction_obj hV (V.obj b)) := by
  refine CategoryOfElements.ext _ _ _ ?_
  have h := Functor.congr_hom V.w φ.1
  rw [φ.2] at h
  refine h.trans ?_
  rw [eqToHom_trans, eqToHom_trans]
  exact (eqToHom_map (CategoryOfElements.π P) (retraction_obj hV (V.obj b))).symm

instance isEquivalence_chartSection : (chartSection x hV).IsEquivalence where
  faithful := ⟨fun {z w} g g' h => by
    have h₁ := map_point (chartSection x hV) (chartSection_base x hV) g
    have h₂ := map_point (chartSection x hV) (chartSection_base x hV) g'
    rw [h] at h₁
    exact CategoryOfElements.ext _ _ _ ((cancel_mono _).1 ((cancel_epi _).1 (h₁.symm.trans h₂)))⟩
  full := ⟨fun {z w} f => by
    let g := eqToHom (retraction_obj hV ((pointChart x).obj z)).symm ≫ V.map f.1 ≫
      eqToHom (retraction_obj hV ((pointChart x).obj w))
    have hg : G.map g = f.1 := map_retraction_of_frames hV f.1
      (congrArg (fun t => t.down.2) f.2)
    have hl : z.2 ≫ g.1 = w.2 := by
      have h : (pointLifts x).map (V.map f.1) (chartLift x hV z) = chartLift x hV w :=
        congrArg (fun t => t.down.1) f.2
      have h' := (congrArg ((pointLifts x).map (eqToHom (retraction_obj hV _))) h).trans
        (map_retraction_retractedLift x hV _ _)
      refine congrArg Subtype.val (Eq.trans ?_ h' : (pointLifts x).map g ⟨z.2, rfl⟩ = ⟨w.2, rfl⟩)
      exact (Functor.map_comp_apply (pointLifts x) _ _ _).trans
        (Functor.map_comp_apply (pointLifts x) _ _ _)
    exact ⟨CategoryOfElements.homMk _ _ g.1 hl, CategoryOfElements.ext _ _ _ hg⟩⟩
  essSurj := ⟨fun e => by
    let b := e.1
    let l : {s : A ⟶ (V.obj b).1 // P.map s x = (V.obj b).2} := e.2.down.1
    let φ : Frame G V b := e.2.down.2
    let z : (coyoneda.obj (op A)).Elements := ⟨(V.obj b).1, l.1⟩
    have e₀ : (pointChart x).obj z = V.obj b := congrArg (Sigma.mk (V.obj b).1) l.2
    have := isIso_frame G V φ
    let m : G.obj ((pointChart x).obj z) ≅ b := G.toFunctor.mapIso (eqToIso e₀) ≪≫ asIso φ.1
    have hm : V.map m.hom = eqToHom ((retraction_obj hV _).trans e₀) := by
      have h : V.map (G.map (eqToHom e₀)) = eqToHom (by rw [e₀]) := by
        rw [eqToHom_map G.toFunctor, eqToHom_map V.toFunctor]
      exact (V.map_comp _ _).trans ((congrArg₂ (· ≫ ·) h (map_frame hV φ)).trans
        (eqToHom_trans _ _))
    refine ⟨z, ⟨CategoryOfElements.isoMk _ _ m (ULift.ext _ _ (Prod.ext ?_ ?_))⟩⟩
    · change (pointLifts x).map (V.map m.hom) (chartLift x hV z) = l
      rw [hm, ← eqToHom_trans (retraction_obj hV _) e₀]
      refine (Functor.map_comp_apply (pointLifts x) _ _ _).trans ((congrArg _
        (map_retraction_retractedLift x hV _ _)).trans (Subtype.ext ?_))
      have h : (eqToHom e₀).1 = 𝟙 (V.obj b).1 := eqToHom_map (CategoryOfElements.π P) e₀
      exact (congrArg (l.1 ≫ ·) h).trans (Category.comp_id _)
    · refine frames_map_eq G V m.hom _ φ ?_
      rw [hm, ← eqToHom_trans (retraction_obj hV _) e₀, G.map_comp]
      change (_ ≫ _) ≫ φ.1 = (G.map _ ≫ 𝟙 _) ≫ G.map (eqToHom e₀) ≫ φ.1
      rw [Category.comp_id, Category.assoc]⟩

section Families

variable {B C E : CommAlgCat.{u} k} {i : A ⟶ B} {j : A ⟶ C} {b : B ⟶ E} {c : C ⟶ E} {t : A ⟶ B}
  (sq : IsPushout i j b c)
  (ht : ∀ {R : CommAlgCat.{u} k} (β : B ⟶ R), P.map (t ≫ β) x = P.map (i ≫ β) x)
  (α : ∀ z : (coyoneda.obj (op A)).Elements, {γ : C ⟶ z.1 // j ≫ γ = z.2} →
    {g : G.obj ((pointChart x).obj z) ⟶ G.obj ((pointChart x).obj z) // S.p.map g = 𝟙 _})

/-- The elements at the points of the chart from maps out of a pushout. -/
def framedElement (z : (coyoneda.obj (op A)).Elements) (ε : {ε : E ⟶ z.1 // (i ≫ b) ≫ ε = z.2}) :
    (framedLifts G V x).obj (G.obj ((pointChart x).obj z)) :=
  ⟨(retractedLift x hV _ ⟨t ≫ b ≫ ε.1, (ht _).trans (congrArg (fun s => P.map s x)
      ((Category.assoc _ _ _).symm.trans ε.2))⟩,
    (autFramesEquiv hV _).symm (α z ⟨c ≫ ε.1, (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ε.1) sq.w.symm).trans ε.2)⟩))⟩

theorem bijective_framedElement
    (ht' : ∀ {R : CommAlgCat.{u} k} (f g : A ⟶ R), P.map f x = P.map g x →
      ∃! β : B ⟶ R, i ≫ β = g ∧ t ≫ β = f) (hα : ∀ z, Function.Bijective (α z))
    (z : (coyoneda.obj (op A)).Elements) : Function.Bijective (framedElement x hV sq ht α z) := by
  refine ⟨fun ε ε' h => ?_, fun f => ?_⟩
  · have h₁ := congrArg Subtype.val ((bijective_retractedLift x hV _).1
      (congrArg (fun t => t.down.1) h))
    have h₂ := congrArg Subtype.val ((hα z).1 ((autFramesEquiv hV _).symm.injective
      (congrArg (fun t => t.down.2) h)))
    refine Subtype.ext (sq.hom_ext ((ht' (t ≫ b ≫ ε.1) z.2 ?_).unique ⟨?_, rfl⟩ ⟨?_, h₁.symm⟩) h₂)
    · exact (ht _).trans (congrArg (fun s => P.map s x) ((Category.assoc _ _ _).symm.trans ε.2))
    · exact (Category.assoc _ _ _).symm.trans ε.2
    · exact (Category.assoc _ _ _).symm.trans ε'.2
  · obtain ⟨l, hl⟩ := (bijective_retractedLift x hV _).2 f.down.1
    obtain ⟨γ, hγ⟩ := (hα z).2 (autFramesEquiv hV _ f.down.2)
    obtain ⟨β, ⟨h₁, h₂⟩, -⟩ := ht' l.1 z.2 l.2
    let ε := sq.desc β γ.1 (h₁.trans γ.2.symm)
    have hb : b ≫ ε = β := sq.inl_desc _ _ _
    have hc : c ≫ ε = γ.1 := sq.inr_desc _ _ _
    refine ⟨⟨ε, (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) hb).trans h₁)⟩,
      ULift.ext _ _ (Prod.ext ?_ ?_)⟩
    · refine Eq.trans (congrArg (retractedLift x hV _) (Subtype.ext ?_)) hl
      exact (congrArg (t ≫ ·) hb).trans h₂
    · refine (autFramesEquiv hV _).symm_apply_eq.2 (Eq.trans ?_ hγ)
      exact congrArg (α z) (Subtype.ext hc)

theorem map_framedElement
    (hα' : ∀ {z w : (coyoneda.obj (op A)).Elements} (g : z ⟶ w) γ δ, γ.1 ≫ g.1 = δ.1 →
      G.map ((pointChart x).map g) ≫ (α w δ).1 = (α z γ).1 ≫ G.map ((pointChart x).map g))
    {z w : (coyoneda.obj (op A)).Elements} (g : z ⟶ w) (ε ε') (h : ε.1 ≫ g.1 = ε'.1) :
    (framedLifts G V x).map (G.map ((pointChart x).map g)) (framedElement x hV sq ht α z ε) =
      framedElement x hV sq ht α w ε' := by
  refine ULift.ext _ _ (Prod.ext ?_ ?_)
  · refine (map_retractedLift x hV _ _).trans (congrArg _ (Subtype.ext ?_))
    exact (Category.assoc t _ _).trans (congrArg (t ≫ ·) ((Category.assoc b _ _).trans
      (congrArg (b ≫ ·) h)))
  · let m := (pointChart x).map g
    let γ : {γ : C ⟶ z.1 // j ≫ γ = z.2} := ⟨c ≫ ε.1, (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ε.1) sq.w.symm).trans ε.2)⟩
    let δ : {γ : C ⟶ w.1 // j ≫ γ = w.2} := ⟨c ≫ ε'.1, (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ε'.1) sq.w.symm).trans ε'.2)⟩
    have h₁ := autFramesEquiv_fac hV m ((autFramesEquiv hV _).symm (α z γ))
    have h₂ := hα' g γ δ ((Category.assoc c _ _).trans (congrArg (c ≫ ·) h))
    rw [Equiv.apply_symm_apply] at h₁
    refine (Equiv.eq_symm_apply _).2 (Subtype.ext ?_)
    obtain ⟨a, -, ha⟩ := S.existsUnique_factor (G.map m) ((α z γ).1 ≫ G.map m) (𝟙 _) (by
      rw [S.p.map_comp, (α z γ).2, Category.comp_id, Category.id_comp])
    exact (ha _ ⟨(autFramesEquiv hV _ ((frames G V).map (G.map m) _)).2, h₁⟩).trans
      (ha _ ⟨(α w δ).2, h₂⟩).symm

end Families

end SatakeTheory

end
