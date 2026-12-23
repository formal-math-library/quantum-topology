/-
The category of strict systems of fields is equivalent to that of functors of fields.
-/
import Canon.Lemmas.StatementNotions.PLFields.FieldFunctors.Proofs.Equivalence
import Canon.Lemmas.StatementNotions.PLFields.FieldFunctors.Strict
import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-!
# The equivalence of systems of fields with functors of fields

The systems of fields whose functors `𝒞_k : ℳ_k → Set` satisfy the laws of the source are the same
as functors with boundary, union, gluing and product maps that satisfy these laws: the two
categories are equivalent.

A map of systems of fields consists of maps between the fields that commute with the pull-backs
along homeomorphisms, boundaries, summands, gluings and products.  So systems
that only differ in pull-backs along other maps are isomorphic.  A map of functors of fields
consists of natural transformations that commute with the maps for boundaries, disjoint unions,
gluings and products.

The systems with string loci in which a field on a boundary restricts to a part only together with
the rest are of this kind (`PLBlob.SystemOfFields.IsStrict.exists_toFieldMaps_eq`).

## Main results

* `PLBlob.SystemOfFields.isEquivalence_toFunctors`, `PLBlob.SystemOfFields.strictEquivalence`: the
  systems of fields whose functors satisfy the laws are the functors that satisfy the laws.
-/

open CategoryTheory

noncomputable section

namespace PLBlob

variable {n : ℕ}

/-- A **map of systems of fields**: maps between their fields that commute with the pull-backs along
homeomorphisms, boundaries, summands of disjoint unions, gluings and products. -/
@[ext] structure SystemOfFields.Hom (S T : SystemOfFields n) where
  /-- The maps between the fields. -/
  toFun {k : ℕ} (X : Manifold k) : S.Field X → T.Field X
  restricts {k l : ℕ} {Z : Manifold l} {X : Manifold k} {f : Z → X} {x : S.Field X} {z : S.Field Z}
    (hf : IsFieldMap f) (h : S.Restricts f x z) : T.Restricts f (toFun X x) (toFun Z z)

instance : Category (SystemOfFields n) where
  Hom := SystemOfFields.Hom
  id _ := ⟨fun _ => id, fun _ h => h⟩
  comp φ ψ := ⟨fun X => ψ.toFun X ∘ φ.toFun X, fun hf h => ψ.restricts hf (φ.restricts hf h)⟩

/-- A **map of functors of fields**: natural transformations that commute with the maps for
boundaries, disjoint unions, gluings and products. -/
@[ext] structure FieldMaps.Hom (F G : FieldMaps) where
  /-- The natural transformations. -/
  app (k : ℕ) : F.fields k ⟶ G.fields k
  bd {k : ℕ} {X : Manifold (k + 1)} (x : F.Field X) :
    (app k).app X.boundary (F.bd x) = G.bd ((app (k + 1)).app X x)
  sum {k : ℕ} {X Y Z : Manifold k} {i : X → Z} {j : Y → Z} (h : Manifold.IsSum i j)
    (z : F.Field Z) : ((app k).app X (F.sum h z).1, (app k).app Y (F.sum h z).2) =
      G.sum h ((app k).app Z z)
  glue {k : ℕ} {X W : Manifold (k + 1)} {x : F.Field X} {w : F.Field W} (g : Gluing X W)
    (h : w ∈ F.glue g x) : (app (k + 1)).app W w ∈ G.glue g ((app (k + 1)).app X x)
  product {k l : ℕ} {Y : Manifold k} {E : Manifold l} {π : E → Y} {y : F.Field Y} {x : F.Field E}
    (hπ : IsProduct π) (h : x ∈ F.product hπ y) :
      (app l).app E x ∈ G.product hπ ((app k).app Y y)

instance : Category FieldMaps where
  Hom := FieldMaps.Hom
  id F := {
    app k := 𝟙 _
    bd _ := rfl
    sum _ _ := rfl
    glue _ h := h
    product _ h := h }
  comp {F G H} φ ψ := {
    app k := φ.app k ≫ ψ.app k
    bd x := by
      change (ψ.app _).app _ ((φ.app _).app _ _) = _
      rw [φ.bd, ψ.bd]
      rfl
    sum h z := by
      change ((ψ.app _).app _ ((φ.app _).app _ _), (ψ.app _).app _ ((φ.app _).app _ _)) =
        H.sum h ((ψ.app _).app _ ((φ.app _).app _ _))
      rw [← ψ.sum, ← φ.sum]
    glue g h := ψ.glue g (φ.glue g h)
    product hπ h := ψ.product hπ (φ.product hπ h) }

/-- The functors `𝒞_k` and maps between them that satisfy the laws of the source. -/
def FieldFunctors.strict (n : ℕ) : ObjectProperty FieldMaps := fun G =>
  ∃ F : FieldFunctors n, F.toFieldMaps = G

namespace SystemOfFields

/-- The product fields of the functors of a system are its pull-backs along products. -/
theorem mem_toFunctors_product_iff (S : SystemOfFields n) {k l : ℕ} {Y : Manifold k}
    {E : Manifold l} {π : E → Y} (hπ : IsProduct π) {y : S.Field Y} {x : S.Field E} :
    x ∈ S.fieldMaps.product hπ y ↔ S.Restricts π y x := by
  constructor
  · rintro ⟨h, rfl⟩
    exact Exists.choose_spec (p := fun x => S.Restricts π y x) h
  · exact fun h => ⟨⟨x, h⟩, S.restricts_unique
      (Exists.choose_spec (p := fun x => S.Restricts π y x) ⟨x, h⟩) h⟩

/-- The functors `𝒞_k` of a system of fields and the maps between them, as a functor. -/
def toFunctors (n : ℕ) : SystemOfFields n ⥤ FieldMaps where
  obj := fieldMaps
  map {S T} φ := show FieldMaps.Hom S.fieldMaps T.fieldMaps from {
    app k := {
      app X := ↾φ.toFun X
      naturality X Y e := by
        ext x
        exact (T.restricts_homeo_iff.1 (φ.restricts (.homeo e) (S.restricts_map e x))).symm }
    bd x := (T.restricts_incl_iff.1 (φ.restricts (.incl _) (S.restricts_bd x))).symm
    sum h z := Prod.ext
      (T.restricts_unique (φ.restricts (.summand h) (S.restricts_left h z)) (T.restricts_left h _))
      (T.restricts_unique (φ.restricts (.summand (PLTopology.IsSum.symm h)) (S.restricts_right h z))
        (T.restricts_right h _))
    glue g h := (T.mem_glue_fieldMaps_iff g).2
      (φ.restricts (.glue g) ((S.mem_glue_fieldMaps_iff g).1 h))
    product hπ h := (T.mem_toFunctors_product_iff hπ).2
      (φ.restricts (.product hπ) ((S.mem_toFunctors_product_iff hπ).1 h)) }

/-- Maps between the functors of two systems of fields commute with the pull-backs. -/
theorem restricts_app {S T : SystemOfFields n} (τ : FieldMaps.Hom S.fieldMaps T.fieldMaps)
    {k l : ℕ} {Z : Manifold l} {X : Manifold k} {f : Z → X} {x : S.Field X} {z : S.Field Z}
    (hf : IsFieldMap f) (h : S.Restricts f x z) :
    T.Restricts f ((τ.app k).app X x) ((τ.app l).app Z z) := by
  cases hf with
  | homeo e =>
    obtain rfl := S.restricts_homeo_iff.1 h
    exact T.restricts_homeo_iff.2 (ConcreteCategory.congr_hom ((τ.app _).naturality e) z).symm
  | incl =>
    obtain rfl := S.restricts_incl_iff.1 h
    exact T.restricts_incl_iff.2 (τ.bd x).symm
  | summand hs =>
    obtain rfl := S.restricts_unique (S.restricts_left hs x) h
    have hx : (τ.app k).app _ (S.sumEquiv hs x).1 = (T.sumEquiv hs ((τ.app k).app _ x)).1 :=
      congrArg Prod.fst (τ.sum hs x)
    exact hx ▸ T.restricts_left hs _
  | glue g =>
    exact (T.mem_glue_fieldMaps_iff g).1 (τ.glue g ((S.mem_glue_fieldMaps_iff g).2 h))
  | product hπ =>
    exact (T.mem_toFunctors_product_iff hπ).1
      (τ.product hπ ((S.mem_toFunctors_product_iff hπ).2 h))

/-- Maps of systems of fields are determined by the maps between their functors. -/
instance faithful_toFunctors : (toFunctors n).Faithful :=
  ⟨fun {S T φ ψ} h => SystemOfFields.Hom.ext (by
    funext k X x
    exact congrArg (fun τ : FieldMaps.Hom S.fieldMaps T.fieldMaps => (τ.app k).app X x) h)⟩

/-- All maps between the functors of systems of fields are maps of systems. -/
instance full_toFunctors : (toFunctors n).Full :=
  ⟨fun {S T} (τ : FieldMaps.Hom S.fieldMaps T.fieldMaps) =>
    ⟨⟨fun X x => (τ.app _).app X x, restricts_app τ⟩, rfl⟩⟩

/-- The systems of fields whose functors satisfy the laws of the source.  Systems with string loci
in which a field on a boundary restricts to a part only together with the rest are of this kind
(`PLBlob.SystemOfFields.IsStrict.exists_toFieldMaps_eq`). -/
def strict (n : ℕ) : ObjectProperty (SystemOfFields n) := fun S =>
  FieldFunctors.strict n S.fieldMaps

/-- The functors of the systems whose functors satisfy the laws of the source. -/
def toStrictFunctors (n : ℕ) :
    (strict n).FullSubcategory ⥤ (FieldFunctors.strict n).FullSubcategory :=
  (FieldFunctors.strict n).lift ((strict n).ι ⋙ toFunctors n) fun S => S.property

/-- **Systems of fields are functors `𝒞_k : ℳ_k → Set`** with boundary, union, gluing and product
maps (`PLBlob.FieldFunctors`): the category of the systems of fields whose functors satisfy the laws
of the source is equivalent to that of all functors that satisfy them. -/
theorem isEquivalence_toFunctors (n : ℕ) : (toStrictFunctors n).IsEquivalence where
  faithful := ⟨fun {S T φ ψ} h => by
    have h := congrArg (FieldFunctors.strict n).ι.map h
    refine ((strict n).ι ⋙ toFunctors n).map_injective ?_
    exact h⟩
  full := ⟨fun {S T} τ => by
    obtain ⟨φ, hφ⟩ : ∃ φ : S ⟶ T, ((strict n).ι ⋙ toFunctors n).map φ =
        (FieldFunctors.strict n).ι.map τ := Functor.map_surjective _ _
    refine ⟨φ, (FieldFunctors.strict n).ι.map_injective ?_⟩
    exact hφ⟩
  essSurj := ⟨by
    rintro ⟨G, hG⟩
    obtain ⟨S, rfl⟩ : ∃ S : SystemOfFields n, S.fieldMaps = G := by
      obtain ⟨F, rfl⟩ := hG
      first
        | exact F.exists_fieldMaps_eq
        | exact F.exists_fieldMaps_eq.imp fun _ h => h.1
        | exact F.exists_fieldMaps_eq.imp fun _ h => h.2
        | exact F.exists_fieldMaps_eq.imp fun _ h => h.2.2
    exact ⟨⟨S, hG⟩, ⟨Iso.refl _⟩⟩⟩

/-- **Strict systems of fields are strict functors of fields**: the systems whose functors satisfy
the laws of the source correspond to the functors `𝒞_k` that satisfy these laws. -/
def strictEquivalence (n : ℕ) :
    (strict n).FullSubcategory ≌ (FieldFunctors.strict n).FullSubcategory :=
  have := isEquivalence_toFunctors n
  (toStrictFunctors n).asEquivalence

end SystemOfFields

end PLBlob

end
