import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageSpan
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageHom

/-!
# Comparison of complete spans

Two complete spans at a colour are equivalent by a morphism of collages that carries pure cells to
pure cells: multilinear functors extend along pure cells and transformations are determined there.

## Main definitions

* `Canon.CollageSpan.Comparison`: equivalences of the collages of spans respecting pure cells;
* `Canon.CollageSpan.nonempty_comparison`: complete spans have one.

See more: Deligne, *Catégories tannakiennes*, Proposition 5.13; Douglas, Schommer-Pries, Snyder,
*Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon

universe w

variable {k : Type w} [Field k] {m : ℕ} {P : Type} [Preorder P] {B : Fin m → Collage k P}
  {S : Fin m → Bool}

namespace CollageSpan

/-- An equivalence of the collages of two spans which carries pure cells to pure cells. -/
structure Comparison (X Y : CollageSpan B S) where
  /-- The morphism of collages. -/
  hom : CollageHom X.collage Y.collage
  /-- It is an equivalence on every category of cells. -/
  isEquivalence : ∀ i j h, (hom.app i j h).IsEquivalence
  /-- It carries pure cells to pure cells. -/
  ψ : ∀ {i j : P} (h : i ≤ j) (x : TupleCell B S i j h),
    (hom.app i j h).obj ((X.pure i j h).obj x) ≅ (Y.pure i j h).obj x
  /-- The comparison of pure cells is natural. -/
  ψ_naturality : ∀ {i j : P} (h : i ≤ j) {x y : TupleCell B S i j h} (f : x ⟶ y),
    (hom.app i j h).map ((X.pure i j h).map f) ≫ (ψ h y).hom =
      (ψ h x).hom ≫ (Y.pure i j h).map f
  /-- It commutes with composition. -/
  ψ_comp : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (x : TupleCell B S i j h)
    (y : TupleCell B S j l h'),
    (hom.μ h h' _ _).hom ≫ (hom.app i l (h.trans h')).map (X.μ h h' x y).hom ≫
        (ψ (h.trans h') (TupleCell.mul h h' x y)).hom =
      Y.collage.mulHom h h' (ψ h x).hom (ψ h' y).hom ≫ (Y.μ h h' x y).hom
  /-- It respects units. -/
  ψ_unit : ∀ i, (hom.ε i).hom ≫ (hom.app i i le_rfl).map (X.ε i).hom ≫
    (ψ le_rfl (TupleCell.unit B S i)).hom = (Y.ε i).hom

variable {X Y : CollageSpan B S}
  {F : ∀ (i j : P) (h : i ≤ j), X.collage.Cell i j h ⥤ Y.collage.Cell i j h}

section Laws

variable (hF : ∀ i j h, IsRightExactLinear k (F i j h))
  (ψ : ∀ (i j : P) (h : i ≤ j), X.pure i j h ⋙ F i j h ≅ Y.pure i j h)
include hF

/-- The comparison of composites extends from pure cells. -/
theorem exists_comparison_μ {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    ∃ η : F i j h ⋙ Y.collage.comp h h' ⋙ (Functor.whiskeringLeft _ _ _).obj (F j l h') ≅
        X.collage.comp h h' ⋙ (Functor.whiskeringRight _ _ _).obj (F i l (h.trans h')),
      ∀ x y, (η.hom.app ((X.pure i j h).obj x)).app ((X.pure j l h').obj y) ≫
          (F i l (h.trans h')).map (X.μ h h' x y).hom ≫
            (ψ i l (h.trans h')).hom.app (TupleCell.mul h h' x y) =
        Y.collage.mulHom h h' ((ψ i j h).hom.app x) ((ψ j l h').hom.app y) ≫
          (Y.μ h h' x y).hom := by
  let T := F i j h ⋙ Y.collage.comp h h' ⋙ (Functor.whiskeringLeft _ _ _).obj (F j l h')
  let T' := X.collage.comp h h' ⋙ (Functor.whiskeringRight _ _ _).obj (F i l (h.trans h'))
  let R : ∀ x y, (T'.obj ((X.pure i j h).obj x)).obj ((X.pure j l h').obj y) ≅
      (Y.pure i l (h.trans h')).obj (TupleCell.mul h h' x y) := fun x y ↦
    (F i l (h.trans h')).mapIso (X.μ h h' x y) ≪≫
      (ψ i l (h.trans h')).app (TupleCell.mul h h' x y)
  let θ : ∀ x y, (T.obj ((X.pure i j h).obj x)).obj ((X.pure j l h').obj y) ≅
      (T'.obj ((X.pure i j h).obj x)).obj ((X.pure j l h').obj y) := fun x y ↦
    Y.collage.mulIso h h' ((ψ i j h).app x) ((ψ j l h').app y) ≪≫ Y.μ h h' x y ≪≫ (R x y).symm
  have hθ : ∀ x y, (θ x y).hom ≫ (R x y).hom =
      Y.collage.mulHom h h' ((ψ i j h).hom.app x) ((ψ j l h').hom.app y) ≫
        (Y.μ h h' x y).hom := fun x y ↦ by
    simp [θ, Collage.mulIso_hom]
  have n : ∀ {x x'} (f : x ⟶ x') {y y'} (g : y ⟶ y'),
      Y.collage.mulHom h h' ((F i j h).map ((X.pure i j h).map f))
          ((F j l h').map ((X.pure j l h').map g)) ≫ (θ x' y').hom =
        (θ x y).hom ≫ (F i l (h.trans h')).map
          (X.collage.mulHom h h' ((X.pure i j h).map f) ((X.pure j l h').map g)) :=
    fun {x x'} f {y y'} g ↦ by
      refine (cancel_mono (R x' y').hom).1 ?_
      have e₁ := (ψ i j h).hom.naturality f
      have e₂ := (ψ j l h').hom.naturality g
      have e₃ := (ψ i l (h.trans h')).hom.naturality (TupleCell.mulHom h h' f g)
      simp only [Functor.comp_map] at e₁ e₂ e₃
      calc _ = Y.collage.mulHom h h' ((ψ i j h).hom.app x) ((ψ j l h').hom.app y) ≫
            (Y.μ h h' x y).hom ≫
              (Y.pure i l (h.trans h')).map (TupleCell.mulHom h h' f g) := by
            erw [Category.assoc, hθ x' y', Collage.mulHom_comp_assoc, e₁, e₂]
            rw [← Collage.mulHom_comp, Category.assoc, Y.μ_naturality]
        _ = _ := by
            rw [← reassoc_of% hθ x y]
            simp only [R, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
            rw [← Functor.map_comp_assoc, X.μ_naturality, Functor.map_comp_assoc, e₃]
  obtain ⟨η, hη⟩ := exists_restrictBoth_natIso (X.isTransformationBase i j h)
    (X.isTransformationBase j l h') (T := T) (T' := T')
    (fun Z ↦ (hF j l h').comp (Y.collage.rightExactLinear_left h h' _))
    (fun Z ↦ (hF i j h).comp (Y.collage.rightExactLinear_right h h' _))
    (fun Z ↦ (X.collage.rightExactLinear_left h h' Z).comp (hF i l _))
    (fun Z ↦ (X.collage.rightExactLinear_right h h' Z).comp (hF i l _))
    (NatIso.ofComponents (fun x ↦ NatIso.ofComponents (θ x) fun {y y'} g ↦ by
        simpa [T, T', Collage.mulHom, Collage.mulLeft, Collage.mulRight] using n (𝟙 x) g)
      fun {x x'} f ↦ NatTrans.ext (funext fun y ↦ by
        simpa [T, T', Collage.mulHom, Collage.mulLeft, Collage.mulRight] using n f (𝟙 y)))
  refine ⟨η, fun x y ↦ ?_⟩
  rw [hη]
  exact hθ x y

variable {μ : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (a : X.collage.Cell i j h)
    (b : X.collage.Cell j l h'), Y.collage.mul h h' ((F i j h).obj a) ((F j l h').obj b) ≅
      (F i l (h.trans h')).obj (X.collage.mul h h' a b)}
  (μ_naturality : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) {a a' : X.collage.Cell i j h}
    (f : a ⟶ a') {b b' : X.collage.Cell j l h'} (g : b ⟶ b'),
    Y.collage.mulHom h h' ((F i j h).map f) ((F j l h').map g) ≫ (μ h h' a' b').hom =
      (μ h h' a b).hom ≫ (F i l (h.trans h')).map (X.collage.mulHom h h' f g))
  (μ_pure : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (x : TupleCell B S i j h)
    (y : TupleCell B S j l h'),
    (μ h h' _ _).hom ≫ (F i l (h.trans h')).map (X.μ h h' x y).hom ≫
        (ψ i l (h.trans h')).hom.app (TupleCell.mul h h' x y) =
      Y.collage.mulHom h h' ((ψ i j h).hom.app x) ((ψ j l h').hom.app y) ≫ (Y.μ h h' x y).hom)
include μ_naturality μ_pure

/-- A comparison of composites which is that of pure cells is associative. -/
theorem comparison_μ_assoc {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (a : X.collage.Cell i j h) (b : X.collage.Cell j l h') (c : X.collage.Cell l p h'') :
    Y.collage.mulRight (h.trans h') h'' (μ h h' a b).hom ((F l p h'').obj c) ≫
        (μ (h.trans h') h'' (X.collage.mul h h' a b) c).hom ≫
          (F i p ((h.trans h').trans h'')).map (X.collage.assoc h h' h'' a b c).hom =
      (Y.collage.assoc h h' h'' ((F i j h).obj a) ((F j l h').obj b) ((F l p h'').obj c)).hom ≫
        Y.collage.mulLeft h (h'.trans h'') ((F i j h).obj a) (μ h' h'' b c).hom ≫
          (μ h (h'.trans h'') a (X.collage.mul h' h'' b c)).hom := by
  rw [← Collage.mulHom_id_right, ← Collage.mulHom_id_left]
  refine (X.isSpanningBase l p h'').hom_ext
    ((hF l p h'').comp (Y.collage.rightExactLinear_left (h.trans h') h'' _)) fun z r ↦ ?_
  refine (X.isSpanningBase j l h').hom_ext
    (((hF j l h').comp (Y.collage.rightExactLinear_left h h' _)).comp
      (Y.collage.rightExactLinear_right (h.trans h') h'' _)) fun y q ↦ ?_
  refine (X.isSpanningBase i j h).hom_ext
    (((hF i j h).comp (Y.collage.rightExactLinear_right h h' _)).comp
      (Y.collage.rightExactLinear_right (h.trans h') h'' _)) fun x p' ↦ ?_
  have key : ∀ {O : Y.collage.Cell i p ((h.trans h').trans h'')}
      (t : Y.collage.mul (h.trans h') h''
        (Y.collage.mul h h' ((F i j h).obj a) ((F j l h').obj b)) ((F l p h'').obj c) ⟶ O),
      Y.collage.mulRight (h.trans h') h''
          (Y.collage.mulRight h h' ((F i j h).map p') ((F j l h').obj ((X.pure j l h').obj y))) _ ≫
        Y.collage.mulRight (h.trans h') h''
            (Y.collage.mulLeft h h' ((F i j h).obj a) ((F j l h').map q)) _ ≫
          Y.collage.mulLeft (h.trans h') h'' _ ((F l p h'').map r) ≫ t =
      Y.collage.mulHom (h.trans h') h''
        (Y.collage.mulHom h h' ((F i j h).map p') ((F j l h').map q)) ((F l p h'').map r) ≫ t :=
    fun t ↦ by simp [Collage.mulHom, Collage.mulRight_comp]
  refine (key _).trans (Eq.trans ?_ (key _).symm)
  have na : ∀ {a a' b b' c c'} (f : a ⟶ a') (g : b ⟶ b') (e : c ⟶ c'),
      X.collage.mulHom (h.trans h') h'' (X.collage.mulHom h h' f g) e ≫
          (X.collage.assoc h h' h'' a' b' c').hom =
        (X.collage.assoc h h' h'' a b c).hom ≫
          X.collage.mulHom h (h'.trans h'') f (X.collage.mulHom h' h'' g e) :=
    fun f g e ↦ X.collage.assoc_naturality h h' h'' f g e
  conv_lhs => rw [Collage.mulHom_comp_assoc, μ_naturality, Category.comp_id,
    ← Category.id_comp ((F l p h'').map r), ← Collage.mulHom_comp_assoc,
    reassoc_of% (μ_naturality (h.trans h') h'' (X.collage.mulHom h h' p' q) r),
    ← Functor.map_comp, na, Functor.map_comp]
  conv_rhs => rw [Collage.assoc_naturality_assoc, Collage.mulHom_comp_assoc, μ_naturality,
    Category.comp_id, ← Category.id_comp ((F i j h).map p'), ← Collage.mulHom_comp_assoc,
    μ_naturality]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  let Q : (F i p (h.trans (h'.trans h''))).obj (X.collage.mul h (h'.trans h'')
      ((X.pure i j h).obj x) (X.collage.mul h' h'' ((X.pure j l h').obj y)
        ((X.pure l p h'').obj z))) ≅
      (Y.pure i p _).obj (TupleCell.mul h (h'.trans h'') x (TupleCell.mul h' h'' y z)) :=
    (F i p _).mapIso (X.collage.mulIso h (h'.trans h'') (Iso.refl _) (X.μ h' h'' y z) ≪≫
      X.μ h (h'.trans h'') x (TupleCell.mul h' h'' y z)) ≪≫ (ψ i p _).app _
  refine (cancel_mono Q.hom).1 ?_
  simp only [Q, Category.assoc, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Collage.mulIso_hom, Iso.refl_hom]
  have eX := X.μ_assoc h h' h'' x y z
  have eY := Y.μ_assoc h h' h'' x y z
  have e₃ := (ψ i p ((h.trans h').trans h'')).hom.naturality (TupleCell.assoc h h' h'' x y z).hom
  simp only [Functor.comp_map] at e₃
  rw [← Functor.map_comp_assoc, ← eX, Functor.map_comp_assoc, ← reassoc_of% μ_naturality,
    Collage.mulHom_comp_assoc, Functor.map_comp_assoc, e₃, reassoc_of% μ_pure,
    CategoryTheory.Functor.map_id, Category.id_comp, Collage.mulHom_comp_assoc]
  conv_rhs => rw [Functor.map_comp_assoc, ← reassoc_of% μ_naturality,
    CategoryTheory.Functor.map_id, Collage.mulHom_comp_assoc, μ_pure,
    Collage.mulHom_comp_assoc]
  simp only [Category.assoc, Category.id_comp, Category.comp_id]
  rw [μ_pure h h' x y, μ_pure h' h'' y z,
    ← Category.comp_id ((ψ l p h'').hom.app z), ← Category.comp_id ((ψ i j h).hom.app x),
    ← Collage.mulHom_comp, ← Collage.mulHom_comp]
  simp only [Category.assoc]
  rw [eY, ← Collage.assoc_naturality_assoc]
  simp only [Category.comp_id]

variable {ε : ∀ i, Y.collage.unit i ≅ (F i i le_rfl).obj (X.collage.unit i)}
  (ε_pure : ∀ i, (ε i).hom ≫ (F i i le_rfl).map (X.ε i).hom ≫
    (ψ i i le_rfl).hom.app (TupleCell.unit B S i) = (Y.ε i).hom)
include ε_pure

/-- A comparison of composites which is that of pure cells is unital on the left. -/
theorem comparison_μ_lu {i j : P} (h : i ≤ j) (a : X.collage.Cell i j h) :
    Y.collage.mulRight le_rfl h (ε i).hom ((F i j h).obj a) ≫
        (μ le_rfl h (X.collage.unit i) a).hom ≫ (F i j h).map (X.collage.lu h a).hom =
      (Y.collage.lu h ((F i j h).obj a)).hom := by
  rw [← Collage.mulHom_id_right]
  refine (X.isSpanningBase i j h).hom_ext
    ((hF i j h).comp (Y.collage.rightExactLinear_left le_rfl h _)) fun x r ↦ ?_
  change Y.collage.mulLeft le_rfl h _ ((F i j h).map r) ≫ _ =
    Y.collage.mulLeft le_rfl h _ ((F i j h).map r) ≫ _
  rw [Collage.lu_naturality, ← Collage.mulHom_id_left, Collage.mulHom_comp_assoc,
    Category.id_comp, Category.comp_id, ← Category.id_comp ((F i j h).map r),
    ← Category.comp_id (ε i).hom, ← Collage.mulHom_comp_assoc,
    ← (F i i le_rfl).map_id, reassoc_of% μ_naturality, ← Functor.map_comp,
    Collage.mulHom_id_left, Collage.lu_naturality, Functor.map_comp]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  refine (cancel_mono ((ψ i j h).hom.app x)).1 ?_
  simp only [Category.assoc]
  have eX := X.μ_lu h x
  have eY := Y.μ_lu h x
  have e₃ := (ψ i j h).hom.naturality (TupleCell.lu h x).hom
  simp only [Functor.comp_map] at e₃
  rw [← eX, Functor.map_comp_assoc, ← reassoc_of% μ_naturality, Collage.mulHom_comp_assoc,
    Functor.map_comp_assoc, e₃, reassoc_of% μ_pure, Collage.mulHom_comp_assoc,
    CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, Category.assoc, ε_pure,
    ← Collage.lu_naturality, ← Collage.mulHom_id_left, ← eY, Collage.mulHom_comp_assoc,
    Category.id_comp, Category.comp_id]

/-- A comparison of composites which is that of pure cells is unital on the right. -/
theorem comparison_μ_ru {i j : P} (h : i ≤ j) (a : X.collage.Cell i j h) :
    Y.collage.mulLeft h le_rfl ((F i j h).obj a) (ε j).hom ≫
        (μ h le_rfl a (X.collage.unit j)).hom ≫ (F i j h).map (X.collage.ru h a).hom =
      (Y.collage.ru h ((F i j h).obj a)).hom := by
  rw [← Collage.mulHom_id_left]
  refine (X.isSpanningBase i j h).hom_ext
    ((hF i j h).comp (Y.collage.rightExactLinear_right h le_rfl _)) fun x r ↦ ?_
  change Y.collage.mulRight h le_rfl ((F i j h).map r) _ ≫ _ =
    Y.collage.mulRight h le_rfl ((F i j h).map r) _ ≫ _
  rw [Collage.ru_naturality, ← Collage.mulHom_id_right, Collage.mulHom_comp_assoc,
    Category.id_comp, Category.comp_id, ← Category.id_comp ((F i j h).map r),
    ← Category.comp_id (ε j).hom, ← Collage.mulHom_comp_assoc,
    ← (F j j le_rfl).map_id, reassoc_of% μ_naturality, ← Functor.map_comp,
    Collage.mulHom_id_right, Collage.ru_naturality, Functor.map_comp]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  refine (cancel_mono ((ψ i j h).hom.app x)).1 ?_
  simp only [Category.assoc]
  have eX := X.μ_ru h x
  have eY := Y.μ_ru h x
  have e₃ := (ψ i j h).hom.naturality (TupleCell.ru h x).hom
  simp only [Functor.comp_map] at e₃
  rw [← eX, Functor.map_comp_assoc, ← reassoc_of% μ_naturality, Collage.mulHom_comp_assoc,
    Functor.map_comp_assoc, e₃, reassoc_of% μ_pure, Collage.mulHom_comp_assoc,
    CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, Category.assoc, ε_pure,
    ← Collage.ru_naturality, ← Collage.mulHom_id_right, ← eY, Collage.mulHom_comp_assoc,
    Category.id_comp, Category.comp_id]

end Laws

/-- Complete spans have a comparison. -/
theorem nonempty_comparison (hX : X.IsComplete) (hY : Y.IsComplete) :
    Nonempty (Comparison X Y) := by
  choose F hF ψ using fun i j h ↦ hX.isMultilinearBase i j h _ _ (hY.isMultilinear i j h)
  choose G hG φ using fun i j h ↦ hY.isMultilinearBase i j h _ _ (hX.isMultilinear i j h)
  let ψ' := fun i j h ↦ (ψ i j h).some
  have hE : ∀ i j h, (F i j h).IsEquivalence := fun i j h ↦ by
    obtain ⟨e, -⟩ := (X.isTransformationBase i j h).exists_natIso
      ((hF i j h).comp (hG i j h)) (G' := 𝟭 _) ⟨inferInstance, inferInstance, inferInstance⟩
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (ψ' i j h) (G i j h) ≪≫
        (φ i j h).some ≪≫ (Functor.rightUnitor _).symm)
    obtain ⟨e', -⟩ := (Y.isTransformationBase i j h).exists_natIso
      ((hG i j h).comp (hF i j h)) (G' := 𝟭 _) ⟨inferInstance, inferInstance, inferInstance⟩
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (φ i j h).some (F i j h) ≪≫
        ψ' i j h ≪≫ (Functor.rightUnitor _).symm)
    exact (CategoryTheory.Equivalence.mk (F i j h) (G i j h) e.symm e').isEquivalence_functor
  choose η hη using fun {i j l : P} (h : i ≤ j) (h' : j ≤ l) ↦ exists_comparison_μ hF ψ' h h'
  let μ := fun {i j l : P} (h : i ≤ j) (h' : j ≤ l) a b ↦ ((η h h').app a).app b
  have hn : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) {a a' : X.collage.Cell i j h}
      (f : a ⟶ a') {b b' : X.collage.Cell j l h'} (g : b ⟶ b'),
      Y.collage.mulHom h h' ((F i j h).map f) ((F j l h').map g) ≫ (μ h h' a' b').hom =
        (μ h h' a b).hom ≫ (F i l (h.trans h')).map (X.collage.mulHom h h' f g) :=
    fun {i j l} h h' {a a'} f {b b'} g ↦ by
      have e := (Functor.uncurry.map (η h h').hom).naturality ((f, g) : (a, b) ⟶ (a', b'))
      simpa [μ, Collage.mulHom] using e
  let ε := fun i ↦ Y.ε i ≪≫ ((ψ' i i le_rfl).app (TupleCell.unit B S i)).symm ≪≫
    (F i i le_rfl).mapIso (X.ε i).symm
  have hε : ∀ i, (ε i).hom ≫ (F i i le_rfl).map (X.ε i).hom ≫
      (ψ' i i le_rfl).hom.app (TupleCell.unit B S i) = (Y.ε i).hom := fun i ↦ by
    simp [ε]
  exact ⟨{
    hom :=
      { app := F
        rightExactLinear := hF
        isEquivalence := fun i ↦ hE i i le_rfl
        μ := μ
        ε := ε
        μ_naturality_left := fun {i j l} h h' {a a'} f b ↦ by
          simpa [Collage.mulHom, Collage.mulLeft, Collage.mulRight] using hn h h' f (𝟙 b)
        μ_naturality_right := fun {i j l} h h' a {b b'} g ↦ by
          simpa [Collage.mulHom, Collage.mulLeft, Collage.mulRight] using hn h h' (𝟙 a) g
        μ_assoc := comparison_μ_assoc hF ψ' hn fun h h' ↦ hη h h'
        μ_lu := comparison_μ_lu hF ψ' hn (fun h h' ↦ hη h h') hε
        μ_ru := comparison_μ_ru hF ψ' hn (fun h h' ↦ hη h h') hε }
    isEquivalence := hE
    ψ := fun h x ↦ (ψ' _ _ h).app x
    ψ_naturality := fun h _ _ f ↦ (ψ' _ _ h).hom.naturality f
    ψ_comp := fun h h' ↦ hη h h'
    ψ_unit := hε }⟩

end CollageSpan

end Canon

end
