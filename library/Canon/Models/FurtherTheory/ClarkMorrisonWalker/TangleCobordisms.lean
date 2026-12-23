/-
The cobordism category of disoriented tangles with given boundary points.
-/
import Canon.ClarkMorrisonWalker.Category
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.TangleGluing

/-!
# Cobordisms of disoriented tangles

Disoriented tangles with given boundary points and surfaces between them up to homeomorphism form a
category, and linear combinations of surfaces are taken modulo the local relations of
`ClarkMorrisonWalker.localRelations`, put into balls inside the surfaces.

## Main definitions

* `FurtherTheory.TangleCobordism`: the morphisms, with their category.
* `FurtherTheory.TangleCob`: the linear category modulo the local relations.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory ClarkMorrisonWalker Sum Function

variable {I O : Type}

section insertPicture

variable {S T : DisorientedTangle I O} {M : DisorientedSmoothing}

/-- The sides of marks of two kinds, and boundary points. -/
def besideSide (A B C : Type) : (A ⊕ B) × Bool ⊕ C ≃ (A × Bool ⊕ C) ⊕ B × Bool where
  toFun := Sum.elim (fun x => x.1.elim (fun a => inl (inl (a, x.2))) fun b => inr (b, x.2))
    fun c => inl (inr c)
  invFun := Sum.elim (Sum.map (Prod.map inl id) id) fun x => inl (inr x.1, x.2)
  left_inv := by rintro (⟨_ | _, _⟩ | _) <;> rfl
  right_inv := by rintro ((_ | _) | _) <;> rfl

/-- A tangle beside closed curves. -/
def DisorientedTangle.beside (T : DisorientedTangle I O) (M : DisorientedSmoothing) :
    DisorientedTangle I O where
  Circle := T.Circle ⊕ M.Circle
  Source := T.Source ⊕ M.Source
  Sink := T.Sink ⊕ M.Sink
  interval := (besideSide T.Source M.Source I).trans
    ((T.interval.sumCongr M.interval).trans (besideSide T.Sink M.Sink O).symm)

variable (S T M) in
/-- The marks at the ends of a surface beside a picture. -/
def insertMark : (S.beside M).Mark ⊕ T.Mark ≃
    (S.Mark ⊕ T.Mark) ⊕ EndMark M DisorientedSmoothing.empty where
  toFun
    | inl (inl (inl s)) => inl (inl (inl s))
    | inl (inl (inr s)) => inr (inl (inl s))
    | inl (inr (inl t)) => inl (inl (inr t))
    | inl (inr (inr t)) => inr (inl (inr t))
    | inr m => inl (inr m)
  invFun
    | inl (inl (inl s)) => inl (inl (inl s))
    | inl (inl (inr t)) => inl (inr (inl t))
    | inl (inr m) => inr m
    | inr (inl (inl s)) => inl (inl (inr s))
    | inr (inl (inr t)) => inl (inr (inr t))
    | inr (inr m) => m.elim PEmpty.elim PEmpty.elim
  left_inv := by rintro (((_ | _) | (_ | _)) | _) <;> rfl
  right_inv := by
    rintro (((_ | _) | _) | ((_ | _) | (m | m)))
    exacts [rfl, rfl, rfl, rfl, rfl, m.elim, m.elim]

variable (S T M) in
/-- The pieces of boundary of a surface beside a picture. -/
def insertPiece (Z Z' : Type) : TanglePiece (S.beside M) T (Z ⊕ Z') ≃
    TanglePiece S T Z ⊕ BoundaryPiece M DisorientedSmoothing.empty Z' where
  toFun
    | inl (inl c) => inl (inl c)
    | inl (inr c) => inr (inl c)
    | inr (inl c) => inl (inr (inl c))
    | inr (inr (inl (inl z, b))) => inl (inr (inr (inl (z, b))))
    | inr (inr (inl (inr z, b))) => inr (inr (inr (z, b)))
    | inr (inr (inr p)) => inl (inr (inr (inr p)))
  invFun
    | inl (inl c) => inl (inl c)
    | inl (inr (inl c)) => inr (inl c)
    | inl (inr (inr (inl (z, b)))) => inr (inr (inl (inl z, b)))
    | inl (inr (inr (inr p))) => inr (inr (inr p))
    | inr (inl c) => inl (inr c)
    | inr (inr (inl c)) => c.elim
    | inr (inr (inr (z, b))) => inr (inr (inl (inr z, b)))
  left_inv := by rintro ((c | c) | c | ⟨z | z, b⟩ | p) <;> rfl
  right_inv := by
    rintro ((c | c | ⟨z, b⟩ | p) | (c | c | ⟨z, b⟩))
    exacts [rfl, rfl, rfl, rfl, rfl, c.elim, rfl]

/-- The intervals at the ends of a surface beside a picture are those of both. -/
theorem tangleStep_insert {Z Z' : Type} (σ : S.Mark ⊕ T.Mark → Z)
    (τ : EndMark M DisorientedSmoothing.empty → Z') (p q : TanglePiece (S.beside M) T (Z ⊕ Z')) :
    TangleStep (Sum.map σ τ ∘ insertMark S T M) p q ↔
      LiftRel (TangleStep σ) (IntervalStep τ) (insertPiece S T M Z Z' p)
        (insertPiece S T M Z Z' q) := by
  have h₁ : ∀ w, insertPiece S T M Z Z' (inr (inr ((S.beside M).startOn
      ((Sum.map σ τ ∘ insertMark S T M) ∘ inl) ((besideSide _ _ _).symm w)))) =
        Sum.map (fun x => inr (inr (S.startOn (σ ∘ inl) x)))
          (fun x => sidePiece τ (inl (inl x.1)) x.2) w := by rintro ((_ | _) | _) <;> rfl
  have h₂ : ∀ w, insertPiece S T M Z Z' (inr (inr ((S.beside M).endOn
      ((Sum.map σ τ ∘ insertMark S T M) ∘ inl) ((besideSide _ _ _).symm w)))) =
        Sum.map (fun x => inr (inr (S.endOn (σ ∘ inl) x)))
          (fun x => sidePiece τ (inl (inr x.1)) x.2) w := by rintro ((_ | _) | _) <;> rfl
  have h₃ : ∀ x, insertPiece S T M Z Z' (inr (inr (T.startOn
      ((Sum.map σ τ ∘ insertMark S T M) ∘ inr) x))) = inl (inr (inr (T.startOn (σ ∘ inr) x))) := by
    rintro (_ | _) <;> rfl
  have h₄ : ∀ x, insertPiece S T M Z Z' (inr (inr (T.endOn
      ((Sum.map σ τ ∘ insertMark S T M) ∘ inr) x))) = inl (inr (inr (T.endOn (σ ∘ inr) x))) := by
    rintro (_ | _) <;> rfl
  have hi : ∀ w, (S.beside M).interval ((besideSide _ _ _).symm w) =
      (besideSide _ _ _).symm (Sum.map S.interval M.interval w) := fun w =>
    congrArg (fun w => (besideSide _ _ _).symm (Sum.map S.interval M.interval w))
      ((besideSide _ _ _).apply_symm_apply w)
  constructor
  · rintro (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · obtain ⟨w, rfl⟩ := (besideSide _ _ _).symm.surjective x
      rw [hi, h₁, h₂]
      rcases w with x | x
      exacts [.inl (.inl ⟨x, rfl, rfl⟩), .inr (.inl ⟨x, rfl, rfl⟩)]
    · rw [h₃, h₄]
      exact .inl (.inr ⟨x, rfl, rfl⟩)
  · generalize hp' : insertPiece S T M Z Z' p = p'
    generalize hq' : insertPiece S T M Z Z' q = q'
    obtain rfl := (Equiv.eq_symm_apply _).2 hp'
    obtain rfl := (Equiv.eq_symm_apply _).2 hq'
    rintro (⟨⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩⟩ | ⟨⟨x, rfl, rfl⟩ | ⟨x, -, -⟩⟩)
    · exact .inl ⟨(besideSide _ _ _).symm (inl x), (Equiv.symm_apply_eq _).2 (h₁ (inl x)).symm,
        (Equiv.symm_apply_eq _).2 (by rw [hi, h₂]; rfl)⟩
    · exact .inr ⟨x, (Equiv.symm_apply_eq _).2 (h₃ x).symm, (Equiv.symm_apply_eq _).2 (h₄ _).symm⟩
    · exact .inl ⟨(besideSide _ _ _).symm (inr x), (Equiv.symm_apply_eq _).2 (h₁ (inr x)).symm,
        (Equiv.symm_apply_eq _).2 (by rw [hi, h₂]; rfl)⟩
    · exact x.1.elim

/-- Connected components of the points of one kind, read along an injection. -/
theorem natCard_quot_of_injective {α β γ δ : Type} {r : α → α → Prop} {s : β → β → Prop}
    {i : α → β} (hi : Injective i) (hr : ∀ a b, s (i a) (i b) ↔ r a b) {f : α → γ} {g : β → δ}
    {c : γ} {d : δ} (h : ∀ x, g x = d ↔ ∃ a, f a = c ∧ i a = x) :
    Nat.card (Quot fun x y : {x // g x = d} => s x.1 y.1) =
      Nat.card (Quot fun a b : {a // f a = c} => r a.1 b.1) := by
  let e : {a // f a = c} ≃ {x // g x = d} :=
    Equiv.ofBijective (fun a => ⟨i a.1, (h _).2 ⟨a.1, a.2, rfl⟩⟩)
      ⟨fun a b hab => Subtype.ext (hi (congrArg Subtype.val hab)), fun x => by
        obtain ⟨a, ha, hx⟩ := (h x.1).1 x.2
        exact ⟨⟨a, ha⟩, Subtype.ext hx⟩⟩
  exact (Nat.card_congr (Quot.congr e fun a b => (hr a.1 b.1).symm)).symm

variable (X : TangleSurface S T) (P : DisorientedSurface M DisorientedSmoothing.empty)

/-- The seam at a mark of a surface beside a picture. -/
def insertSeamOf : (S.beside M).Mark ⊕ T.Mark → X.Seam ⊕ P.Seam :=
  Sum.map X.seamOf P.seamOf ∘ insertMark S T M

/-- The region at a piece of boundary of a surface beside a picture. -/
def insertRegionOf : TanglePiece (S.beside M) T (X.Seam ⊕ P.Seam) →
    X.Region ⊕ P.Region :=
  Sum.map X.regionOf P.regionOf ∘ insertPiece S T M X.Seam P.Seam

theorem insertRegionOf_step (p q : TanglePiece (S.beside M) T (X.Seam ⊕ P.Seam))
    (h : TangleStep (insertSeamOf X P) p q) : insertRegionOf X P p = insertRegionOf X P q := by
  replace h := (tangleStep_insert X.seamOf P.seamOf p q).1 h
  show Sum.map _ _ (insertPiece S T M X.Seam P.Seam p) = Sum.map _ _ (insertPiece _ _ _ _ _ q)
  revert h
  generalize insertPiece S T M X.Seam P.Seam p = p'
  generalize insertPiece S T M X.Seam P.Seam q = q'
  rintro (⟨h⟩ | ⟨h⟩)
  exacts [congrArg inl (X.regionOf_step _ _ h), congrArg inr (P.regionOf_step _ _ h)]

theorem insertSeamOf_ends (z : X.Seam ⊕ P.Seam) : (∀ m, insertSeamOf X P m ≠ z) ∨ ∃ a b,
    isEntry a = true ∧ isEntry b = false ∧ ∀ m, insertSeamOf X P m = z ↔ m = a ∨ m = b := by
  have he : ∀ m, isEntry ((insertMark S T M).symm m) = Sum.elim isEntry EndMark.isEntry m := by
    rintro (((_ | _) | (_ | _)) | ((_ | _) | (m | m)))
    exacts [rfl, rfl, rfl, rfl, rfl, rfl, m.elim, m.elim]
  rcases z with z | z
  · rcases X.seam_ends z with h | ⟨a, b, ha, hb, h⟩
    · refine .inl fun m => ?_
      obtain ⟨m | m, rfl⟩ := (insertMark S T M).symm.surjective m <;> simp [insertSeamOf, h]
    · refine .inr ⟨(insertMark S T M).symm (inl a), (insertMark S T M).symm (inl b),
        (he _).trans ha, (he _).trans hb, fun m => ?_⟩
      obtain ⟨m | m, rfl⟩ := (insertMark S T M).symm.surjective m <;> simp [insertSeamOf, h]
  · rcases P.seam_ends z with h | ⟨a, b, ha, hb, h⟩
    · refine .inl fun m => ?_
      obtain ⟨m | m, rfl⟩ := (insertMark S T M).symm.surjective m <;> simp [insertSeamOf, h]
    · refine .inr ⟨(insertMark S T M).symm (inr a), (insertMark S T M).symm (inr b),
        (he _).trans ha, (he _).trans hb, fun m => ?_⟩
      obtain ⟨m | m, rfl⟩ := (insertMark S T M).symm.surjective m <;> simp [insertSeamOf, h]

theorem exists_genus_insert (r : X.Region ⊕ P.Region) : ∃ g : ℕ, Sum.elim X.euler P.euler r =
    2 - 2 * (g : ℤ) - Nat.card (TangleCurve (insertSeamOf X P) (insertRegionOf X P) r) := by
  have hs : ∀ p q, TangleStep (insertSeamOf X P) ((insertPiece S T M _ _).symm p)
      ((insertPiece S T M _ _).symm q) ↔ _ := fun p q => tangleStep_insert X.seamOf P.seamOf _ _
  rcases r with r | r
  · obtain ⟨g, hg⟩ := X.exists_genus r
    refine ⟨g, hg.trans (congrArg (fun n : ℕ => 2 - 2 * (g : ℤ) - n) ?_)⟩
    refine (natCard_quot_of_injective (i := fun p => (insertPiece S T M _ _).symm (inl p))
      ((Equiv.injective _).comp inl_injective) (fun p q => by simp [hs]) fun p => ?_).symm
    obtain ⟨p | p, rfl⟩ := (insertPiece S T M X.Seam P.Seam).symm.surjective p <;>
      simp [insertRegionOf]
  · obtain ⟨g, hg⟩ := P.exists_genus r
    refine ⟨g, hg.trans (congrArg (fun n : ℕ => 2 - 2 * (g : ℤ) - n) ?_)⟩
    refine (natCard_quot_of_injective (i := fun p => (insertPiece S T M _ _).symm (inr p))
      ((Equiv.injective _).comp inr_injective) (fun p q => by simp [hs]) fun p => ?_).symm
    obtain ⟨p | p, rfl⟩ := (insertPiece S T M X.Seam P.Seam).symm.surjective p <;>
      simp [insertRegionOf]

/-- A surface between tangles beside a picture in a ball. -/
def TangleSurface.insert : TangleSurface (S.beside M) T where
  Seam := X.Seam ⊕ P.Seam
  Region := X.Region ⊕ P.Region
  seamOf := insertSeamOf X P
  regionOf := insertRegionOf X P
  regionOf_step := insertRegionOf_step X P
  euler := Sum.elim X.euler P.euler
  dots := Sum.elim X.dots P.dots
  seam_ends := insertSeamOf_ends X P
  exists_genus := exists_genus_insert X P

end insertPicture

section category

variable {S T : DisorientedTangle I O}

/-- Homeomorphism relative to the boundary, as an equivalence of surfaces between tangles. -/
instance tangleSetoid (S T : DisorientedTangle I O) : Setoid (TangleSurface S T) :=
  ⟨TangleSurface.IsHomeomorphic, TangleSurface.IsHomeomorphic.rfl', fun h => h.symm,
    fun h h' => h.trans h'⟩

/-- A **cobordism of tangles**: a dotted disoriented surface with vertical strips over the boundary
points, up to homeomorphism relative to the boundary. -/
def TangleCobordism (S T : DisorientedTangle I O) : Type 1 :=
  Quotient (tangleSetoid S T)

/-- The cobordism of a surface. -/
def TangleCobordism.mk (Y : TangleSurface S T) : TangleCobordism S T :=
  Quotient.mk _ Y

theorem TangleCobordism.sound {Y Y' : TangleSurface S T} (h : Y.IsHomeomorphic Y') :
    mk Y = mk Y' :=
  Quotient.sound h

variable [Finite I] [Finite O]

/-- The composite: the second surface glued on top of the first. -/
def TangleCobordism.comp {U : DisorientedTangle I O} (f : TangleCobordism S T)
    (g : TangleCobordism T U) : TangleCobordism S U :=
  Quotient.liftOn₂ f g (fun Y Z => mk (Y.comp Z)) fun _ _ _ _ hf hg =>
    sound (TangleSurface.IsHomeomorphic.comp hf hg)

/-- Tangles with given boundary points and their cobordisms form a category. -/
instance tangleCategory : Category.{1} (DisorientedTangle I O) where
  Hom := TangleCobordism
  id S := .mk (TangleSurface.product S)
  comp := .comp
  id_comp f := Quotient.inductionOn f fun Y => TangleCobordism.sound Y.isHomeomorphic_product_comp
  comp_id f := Quotient.inductionOn f fun Y => TangleCobordism.sound Y.isHomeomorphic_comp_product
  assoc f g h := Quotient.inductionOn₃ f g h fun X Y Z =>
    TangleCobordism.sound (X.isHomeomorphic_comp_assoc Y Z)

end category

section linear

variable {R : Type} [CommRing R] [Finite I] [Finite O]

/-- A combination of pictures in a ball, set beside the product on the rest of a tangle. -/
def insertRelation (T : DisorientedTangle I O) (r : LocalCombination R) :
    Free.of R (T.beside r.1) ⟶ Free.of R T :=
  r.2.mapDomain fun P => TangleCobordism.mk ((TangleSurface.product T).insert P)

variable (rels : Set (LocalCombination R))

/-- What vanishes modulo the relations: the span of the relations put anywhere into cobordisms. -/
def tangleSpan (X Y : Free R (DisorientedTangle I O)) : Submodule R (X ⟶ Y) :=
  Submodule.span R {z | ∃ r ∈ rels, ∃ (T : DisorientedTangle I O) (f : X ⟶ Free.of R (T.beside r.1))
    (g : Free.of R T ⟶ Y), z = f ≫ insertRelation T r ≫ g}

variable {rels} {X Y Z : Free R (DisorientedTangle I O)}

theorem comp_mem_tangleSpan (f : X ⟶ Y) {z : Y ⟶ Z} (hz : z ∈ tangleSpan rels Y Z) :
    f ≫ z ∈ tangleSpan rels X Z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, hr, T, a, b, rfl⟩ := hz
    exact Submodule.subset_span ⟨r, hr, T, f ≫ a, b, by simp⟩
  | zero => simp
  | add a b _ _ ha hb => rw [Preadditive.comp_add]; exact add_mem ha hb
  | smul c a _ ha => rw [Linear.comp_smul]; exact Submodule.smul_mem _ c ha

theorem mem_tangleSpan_comp {z : X ⟶ Y} (hz : z ∈ tangleSpan rels X Y) (g : Y ⟶ Z) :
    z ≫ g ∈ tangleSpan rels X Z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, hr, T, a, b, rfl⟩ := hz
    exact Submodule.subset_span ⟨r, hr, T, a, b ≫ g, by simp⟩
  | zero => simp
  | add a b _ _ ha hb => rw [Preadditive.add_comp]; exact add_mem ha hb
  | smul c a _ ha => rw [Linear.smul_comp]; exact Submodule.smul_mem _ c ha

variable (I O) in
/-- Two combinations of cobordisms of tangles are equal modulo the local relations. -/
def tangleRel (ω : Rˣ) : HomRel (Free R (DisorientedTangle I O)) := fun X Y f g =>
  f - g ∈ tangleSpan (localRelations R ω) X Y

variable (ω : Rˣ)

instance : Congruence (tangleRel I O ω) where
  equivalence :=
    { refl := fun f => by simp [tangleRel]
      symm := fun h => by simpa [tangleRel] using neg_mem h
      trans := fun h h' => by simpa [tangleRel] using add_mem h h' }
  comp_left f g g' h := by
    show f ≫ g - f ≫ g' ∈ _
    rw [← Preadditive.comp_sub]; exact comp_mem_tangleSpan f h
  comp_right g h := by
    show _ ≫ g - _ ≫ g ∈ _
    rw [← Preadditive.sub_comp]; exact mem_tangleSpan_comp h g

theorem tangleRel_add ⦃X Y : Free R (DisorientedTangle I O)⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y)
    (h : tangleRel I O ω f₁ f₂) (h' : tangleRel I O ω g₁ g₂) :
    tangleRel I O ω (f₁ + g₁) (f₂ + g₂) := by
  simpa [tangleRel, add_sub_add_comm] using add_mem h h'

variable (I O) in
/-- The **disoriented cobordism category with boundary points**: tangles whose intervals start at
the points of `I` and end at those of `O`, and combinations of cobordisms modulo the local
relations. -/
def TangleCob (ω : Rˣ) : Type 1 := CategoryTheory.Quotient (tangleRel I O ω)

namespace TangleCob

variable {ω}

instance : Category (TangleCob I O ω) := CategoryTheory.Quotient.category _

instance : Preadditive (TangleCob I O ω) := CategoryTheory.Quotient.preadditive _ (tangleRel_add _)

variable (I O ω) in
/-- The class of formal combinations. -/
def classFunctor : Free R (DisorientedTangle I O) ⥤ TangleCob I O ω :=
  CategoryTheory.Quotient.functor _

instance : (classFunctor I O ω).Additive :=
  CategoryTheory.Quotient.functor_additive _ (tangleRel_add _)

instance : Linear R (TangleCob I O ω) :=
  letI : Preadditive (CategoryTheory.Quotient (tangleRel I O ω)) :=
    CategoryTheory.Quotient.preadditive _ (tangleRel_add ω)
  haveI := CategoryTheory.Quotient.functor_additive (tangleRel I O ω) (tangleRel_add ω)
  CategoryTheory.Quotient.linear R (tangleRel I O ω) fun a _ _ f₁ f₂ h => by
    simpa [tangleRel, smul_sub] using Submodule.smul_mem _ a h

/-- A tangle as an object. -/
def of (T : DisorientedTangle I O) : TangleCob I O ω :=
  (classFunctor I O ω).obj (Free.of R T)

variable {S T U : DisorientedTangle I O}

/-- The class of a surface. -/
def ofSurface (Y : TangleSurface S T) : (of S : TangleCob I O ω) ⟶ of T :=
  (classFunctor I O ω).map
    (Finsupp.single (TangleCobordism.mk Y) 1 : Free.of R S ⟶ Free.of R T)

theorem ofSurface_congr {Y Y' : TangleSurface S T} (h : Y.IsHomeomorphic Y') :
    (ofSurface Y : (of S : TangleCob I O ω) ⟶ of T) = ofSurface Y' :=
  congrArg (fun f => (classFunctor I O ω).map (Finsupp.single f 1 : Free.of R S ⟶ Free.of R T))
    (TangleCobordism.sound h)

/-- Classes compose as surfaces are glued. -/
theorem ofSurface_comp (Y : TangleSurface S T) (Z : TangleSurface T U) :
    (ofSurface Y : (of S : TangleCob I O ω) ⟶ of T) ≫ ofSurface Z = ofSurface (Y.comp Z) := by
  refine ((classFunctor I O ω).map_comp _ _).symm.trans (congrArg _ ?_)
  refine (Free.single_comp_single R (DisorientedTangle I O) _ _ 1 1).trans ?_
  rw [one_mul]
  rfl

/-- A local relation holds beside every tangle. -/
theorem map_insertRelation {r : LocalCombination R} (hr : r ∈ localRelations R ω)
    (T : DisorientedTangle I O) : (classFunctor I O ω).map (insertRelation T r) = 0 := by
  refine Eq.trans (CategoryTheory.Quotient.sound (tangleRel I O ω) (f₂ := 0) ?_)
    ((classFunctor I O ω).map_zero _ _)
  show insertRelation T r - 0 ∈ _
  rw [sub_zero]
  exact Submodule.subset_span ⟨r, hr, T, 𝟙 _, 𝟙 _, by simp⟩

end TangleCob

end linear

end FurtherTheory

end
