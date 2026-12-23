import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoiceShape

/-!
# Faces of the shapes of choices

The shapes over a face of a simplex form the full subcategory of the objects supported on it:
boxes whose parameters, and bottom objects whose vertex, lie in the face.
-/

open CategoryTheory Opposite Simplicial

universe u v v' u'

noncomputable section

namespace Canon

namespace FunctorCollage

variable {C C' : Type u} [Category.{v} C] [Category.{v} C'] {B B' : Type u'} [Category.{v} B]
  [Category.{v} B'] {q : C ⥤ B} {q' : C' ⥤ B'}

theorem map_left_right (f : C ⥤ C') (g : B ⥤ B') (h : f ⋙ q' = q ⋙ g) {c : C} {b : B}
    (φ : q.obj c ⟶ b) :
    (map q' f g h).map (X := .left c) (Y := .right b) φ =
      (eqToHom (Functor.congr_obj h c) ≫ g.map φ : q'.obj (f.obj c) ⟶ g.obj b) :=
  rfl

theorem full_map (f : C ⥤ C') (g : B ⥤ B') (h : f ⋙ q' = q ⋙ g) [f.Full] [g.Full] :
    (map q' f g h).Full := by
  refine ⟨fun {X Y} φ ↦ ?_⟩
  match X, Y, φ with
  | .left c, .left c', φ => exact ⟨f.preimage φ, f.map_preimage φ⟩
  | .left c, .right b, φ =>
    exact ⟨g.preimage (eqToHom (Functor.congr_obj h c).symm ≫ φ),
      (map_left_right f g h _).trans ((congrArg (eqToHom _ ≫ ·) (g.map_preimage _)).trans
        ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)))⟩
  | .right _, .left _, φ => exact φ.elim
  | .right b, .right b', φ => exact ⟨g.preimage φ, g.map_preimage φ⟩

theorem faithful_map (f : C ⥤ C') (g : B ⥤ B') (h : f ⋙ q' = q ⋙ g) [f.Faithful] [g.Faithful] :
    (map q' f g h).Faithful := by
  refine ⟨fun {X Y φ ψ} e ↦ ?_⟩
  match X, Y, φ, ψ, e with
  | .left c, .left c', φ, ψ, e => exact f.map_injective e
  | .left c, .right b, φ, ψ, e =>
    exact g.map_injective ((cancel_epi (eqToHom (Functor.congr_obj h c))).1 e)
  | .right _, .left _, φ, _, _ => exact φ.elim
  | .right b, .right b', φ, ψ, e => exact g.map_injective e

theorem injective_map_obj (f : C ⥤ C') (g : B ⥤ B') (h : f ⋙ q' = q ⋙ g)
    (hf : Function.Injective f.obj) (hg : Function.Injective g.obj) :
    Function.Injective (map q' f g h).obj := by
  rintro (c | b) (c' | b') e
  exacts [congrArg FunctorCollage.left (hf (FunctorCollage.left.inj e)),
    (nomatch (show FunctorCollage.left (f.obj c) = FunctorCollage.right (g.obj b') from e)),
    (nomatch (show FunctorCollage.right (g.obj b) = FunctorCollage.left (f.obj c') from e)),
    congrArg FunctorCollage.right (hg (FunctorCollage.right.inj e))]

end FunctorCollage

namespace Bordism

variable {n : ℕ} {m : SegalGamma} {k : MultiSimplex n} {a a' : SimplexCategory}
  {I : IntervalGrid (fun i ↦ (k i).len) a.len} {I' : IntervalGrid (fun i ↦ (k i).len) a'.len}

/-- A grid restricted to a face has the grid restricted along the map of simplices. -/
abbrev IsFaceGrid (δ : a' ⟶ a) (I : IntervalGrid (fun i ↦ (k i).len) a.len)
    (I' : IntervalGrid (fun i ↦ (k i).len) a'.len) : Prop :=
  I' = I.reindex (fun i ↦ ((𝟙 k : k ⟶ k) i).toOrderHom) δ

variable {δ : a' ⟶ a} (h : IsFaceGrid δ I I')

theorem FamilyBoxes.full_transport_face [Mono δ] :
    (FamilyBoxes.transport (𝟙 k) δ h).Full := by
  refine ⟨fun {X Y} f ↦ ⟨⟨f.base, f.index, ?_, ?_, f.nests⟩, FamilyBoxes.hom_ext rfl rfl⟩⟩
  · exact (cancel_mono δ).1 ((Category.assoc _ _ _).trans f.base_comp)
  · have := f.index_comp
    exact (congrArg (f.index ≫ ·) (Category.comp_id _)).symm.trans
      (this.trans (Category.comp_id _))

theorem FamilyBoxes.faithful_transport (δ : a' ⟶ a) (h : IsFaceGrid δ I I') :
    (FamilyBoxes.transport (𝟙 k) δ h).Faithful :=
  ⟨fun e ↦ FamilyBoxes.hom_ext (congrArg (fun f ↦ f.base) e) (congrArg (fun f ↦ f.index) e)⟩

theorem FamilyBoxes.injective_transport_face [Mono δ] :
    Function.Injective (FamilyBoxes.transport (𝟙 k) δ h).obj := by
  rintro ⟨p, t, v, o, l, r, h₁, h₂, h₃, h₄⟩ ⟨p', t', v', o', l', r', _, _, _, _⟩ e
  simp only [FamilyBoxes.transport, FamilyBoxes.mk.injEq] at e
  obtain ⟨rfl, e₁, rfl, e₂, rfl, rfl⟩ := e
  obtain rfl := (cancel_mono δ).1 (eq_of_heq e₁)
  obtain rfl : o = o' :=
    (Category.comp_id o).symm.trans ((eq_of_heq e₂).trans (Category.comp_id o'))
  rfl

instance faceBottom_faithful :
    ((Over.map (𝟙 k)).op.prod δ.toOrderHom.monotone.functor).Faithful :=
  ⟨fun e ↦ Prod.ext (by
    have := (Prod.ext_iff.1 e).1
    exact Quiver.Hom.unop_inj (Over.OverMorphism.ext (congrArg (fun f ↦ f.unop.left) this)))
    (Subsingleton.elim _ _)⟩

theorem faceBottom_full [Mono δ] :
    ((Over.map (𝟙 k)).op.prod δ.toOrderHom.monotone.functor).Full := by
  refine ⟨fun {X Y} f ↦
    ⟨((Over.homMk f.1.unop.left ?_ : Y.1.unop ⟶ X.1.unop).op, homOfLE ?_), ?_⟩⟩
  · have := Over.w f.1.unop
    exact (congrArg (f.1.unop.left ≫ ·) (Category.comp_id _)).symm.trans
      (this.trans (Category.comp_id _))
  · exact (δ.toOrderHom.monotone.strictMono_of_injective
      (SimplexCategory.mono_iff_injective.1 ‹Mono δ›)).le_iff_le.1 (leOfHom f.2)
  · exact Prod.ext (Quiver.Hom.unop_inj (Over.OverMorphism.ext rfl)) (Subsingleton.elim _ _)

theorem injective_faceBottom [Mono δ] :
    Function.Injective ((Over.map (𝟙 k)).op.prod δ.toOrderHom.monotone.functor).obj := by
  rintro ⟨X, i⟩ ⟨Y, j⟩ e
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  refine Prod.ext ?_ (SimplexCategory.mono_iff_injective.1 ‹Mono δ› e₂)
  rw [Over.mapId_eq] at e₁
  exact e₁

/-- The vertices of the simplex over which an object of the collage lies. -/
def faceSupport (z : FunctorCollage (FamilyBoxes.toOver k I)) : Set (Fin (a.len + 1)) :=
  FunctorCollage.rec (fun c ↦ Set.range c.toParam.toOrderHom) (fun e ↦ {e.2}) z

/-- The collage over a face in the collage. -/
abbrev collageFace :
    FunctorCollage (FamilyBoxes.toOver k I') ⥤ FunctorCollage (FamilyBoxes.toOver k I) :=
  FunctorCollage.map (FamilyBoxes.toOver k I) (FamilyBoxes.transport (𝟙 k) δ h)
    ((Over.map (𝟙 k)).op.prod δ.toOrderHom.monotone.functor)
    (FamilyBoxes.transport_toOver (𝟙 k) δ h)

theorem full_collageFace [Mono δ] : (collageFace h).Full :=
  have := FamilyBoxes.full_transport_face h
  have := faceBottom_full (k := k) (δ := δ)
  FunctorCollage.full_map _ _ _

theorem faithful_collageFace : (collageFace h).Faithful :=
  have := FamilyBoxes.faithful_transport δ h
  FunctorCollage.faithful_map _ _ _

theorem injective_collageFace [Mono δ] : Function.Injective (collageFace h).obj :=
  FunctorCollage.injective_map_obj _ _ _ (FamilyBoxes.injective_transport_face h)
    injective_faceBottom

theorem mem_range_collageFace_iff [Mono δ] (z : FunctorCollage (FamilyBoxes.toOver k I)) :
    z ∈ Set.range (collageFace h).obj ↔ faceSupport z ⊆ Set.range δ.toOrderHom := by
  constructor
  · rintro ⟨c | e, rfl⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨c.toParam.toOrderHom t, rfl⟩
    · rintro _ rfl
      exact ⟨e.2, rfl⟩
  rcases z with c | ⟨X, i⟩
  · intro hz
    choose p hp using fun t ↦ hz ⟨t, rfl⟩
    have hinj := SimplexCategory.mono_iff_injective.1 ‹Mono δ›
    let t' : c.base ⟶ a' := SimplexCategory.Hom.mk ⟨p, fun x y hxy ↦
      (δ.toOrderHom.monotone.strictMono_of_injective hinj).le_iff_le.1
        ((hp x).trans_le ((c.toParam.toOrderHom.monotone hxy).trans (hp y).ge))⟩
    have ht : t' ≫ δ = c.toParam := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hp))
    refine ⟨FunctorCollage.left ⟨c.base, t', c.index, c.over, c.left, c.right, c.left_lt_right,
      fun i e s ↦ ?_, fun i e s ↦ ?_, c.ordered⟩, ?_⟩
    · have := c.left_mem i e s
      rw [← ht, TopologicalSimplex.map_comp, ContinuousMap.comp_apply] at this
      rw [FamilyBoxes.lo_of_eq_reindex h, FamilyBoxes.hi_of_eq_reindex h]
      exact this
    · have := c.right_mem i e s
      rw [← ht, TopologicalSimplex.map_comp, ContinuousMap.comp_apply] at this
      rw [FamilyBoxes.lo_of_eq_reindex h, FamilyBoxes.hi_of_eq_reindex h]
      exact this
    · obtain ⟨b, t, v, o, l, r, _, _, _, _⟩ := c
      refine congrArg FunctorCollage.left ?_
      simp only [FamilyBoxes.transport, FamilyBoxes.mk.injEq]
      exact ⟨trivial, heq_of_eq ht, trivial, heq_of_eq (Category.comp_id _), HEq.rfl, HEq.rfl⟩
  · intro hz
    obtain ⟨j, rfl⟩ := hz (rfl : i = (X, i).2)
    exact ⟨.right (X, j), congrArg FunctorCollage.right (Prod.ext (by rw [Over.mapId_eq]; rfl) rfl)⟩

/-- The maps out of `⟨m⟩` along its identity form the identity functor. -/
theorem shapeMap_face_eq :
    shapeMap (𝟙 m) (𝟙 k) δ h = (collageFace h).prod (𝟭 (Under m)) := by
  rw [shapeMap, Under.mapId_eq]

theorem full_shapeMap_face [Mono δ] : (shapeMap (𝟙 m) (𝟙 k) δ h).Full := by
  have := full_collageFace h
  rw [shapeMap_face_eq]
  exact ⟨fun f ↦ ⟨((collageFace h).preimage f.1, f.2),
    Prod.ext ((collageFace h).map_preimage _) rfl⟩⟩

theorem faithful_shapeMap_face : (shapeMap (𝟙 m) (𝟙 k) δ h).Faithful := by
  have := faithful_collageFace h
  rw [shapeMap_face_eq]
  exact ⟨fun e ↦ Prod.ext ((collageFace h).map_injective (Prod.ext_iff.1 e).1)
    (Prod.ext_iff.1 e).2⟩

theorem injective_shapeMap_face [Mono δ] :
    Function.Injective (shapeMap (𝟙 m) (𝟙 k) δ h).obj := by
  rw [shapeMap_face_eq]
  exact fun x y e ↦
    Prod.ext (injective_collageFace h (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2

theorem mem_range_shapeMap_face_iff [Mono δ] (z : ChoiceShape m k I) :
    z ∈ Set.range (shapeMap (𝟙 m) (𝟙 k) δ h).obj ↔ faceSupport z.1 ⊆ Set.range δ.toOrderHom := by
  rw [shapeMap_face_eq, ← mem_range_collageFace_iff h]
  exact ⟨fun ⟨x, e⟩ ↦ ⟨x.1, congrArg Prod.fst e⟩, fun ⟨x, e⟩ ↦ ⟨(x, z.2), Prod.ext e rfl⟩⟩

end Bordism

end Canon
