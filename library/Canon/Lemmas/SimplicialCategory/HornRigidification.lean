import Canon.Lemmas.SimplicialCategory.FreeRigidification
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# The rigidification of the inner horn `Λ[2, 1]`

The simplicial category `[2]` with discrete mapping spaces (a point from `i` to `j` when `i ≤ j`,
nothing otherwise) receives the inner horn `Λ[2, 1]` in its coherent nerve, and this map is
initial among the maps from the horn to coherent nerves: a map `Λ[2, 1] ⟶ N(E)` is a pair of
composable edges, that is, two simplicial functors out of the thickening of `[1]` that agree at
the middle object, and such a pair glues to exactly one simplicial functor out of the discrete
`[2]`.

The file imports Mathlib and the level categories of `FreeRigidification` only, so that test
files of the notions of rigidification can use it.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Opposite

namespace SSet.HornRigid

open FreeRigid

/-! ### The discrete simplicial category `[2]` -/

/-- The objects `0`, `1`, `2` of the simplicial category `[2]` with discrete mapping spaces. -/
structure Ob : Type u where
  /-- The underlying element of `[2]`. -/
  as : Fin 3

/-- The mapping space of the discrete simplicial category `[2]`: a point when `i ≤ j`, empty
otherwise. -/
def hom (i j : Ob.{u}) : SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (PLift (i.as ≤ j.as)))

/-- A mapping space of the discrete simplicial category `[2]` has at most one simplex in each
degree. -/
instance (i j : Ob.{u}) (n : SimplexCategoryᵒᵖ) : Subsingleton ((hom i j).obj n) :=
  inferInstanceAs (Subsingleton (ULift.{u} (PLift (i.as ≤ j.as))))

/-- The discrete simplicial category `[2]`: identities and composition are the only possible
maps. -/
instance : EnrichedCategory SSet.{u} Ob.{u} where
  Hom i j := hom i j
  id i := { app := fun _ => ↾fun _ => ⟨⟨le_rfl⟩⟩ }
  comp i j k := { app := fun _ => ↾fun p => ⟨⟨p.1.down.down.trans p.2.down.down⟩⟩ }
  id_comp i j := by
    ext n f
    exact Subsingleton.elim (α := (hom i j).obj n) _ _
  comp_id i j := by
    ext n f
    exact Subsingleton.elim (α := (hom i j).obj n) _ _
  assoc i j k l := by
    ext n f
    exact Subsingleton.elim (α := (hom i l).obj n) _ _

/-- The simplicial category `[2]` with discrete mapping spaces. -/
abbrev Carrier : Type u := ForgetEnrichment SSet.{u} Ob.{u}

/-- An element of `[2]` as an object of the discrete simplicial category. -/
abbrev Carrier.of (i : Fin 3) : Carrier.{u} := ForgetEnrichment.of SSet.{u} (Ob.mk i)

/-- The element of `[2]` under an object. -/
def Carrier.idx (a : Carrier.{u}) : Fin 3 := (ForgetEnrichment.to SSet.{u} a).as

/-- A simplex of a mapping space of the discrete simplicial category, from an inequality. -/
def homMk (k : SimplexCategoryᵒᵖ) {i j : Fin 3} (h : i ≤ j) :
    Lev.of k (Carrier.of.{u} i) ⟶ Lev.of k (Carrier.of.{u} j) :=
  (⟨⟨h⟩⟩ : ULift.{u} (PLift (i ≤ j)))

/-- Between two objects of the discrete simplicial category `[2]` there is at most one
`k`-simplex of the mapping space. -/
theorem hom_subsingleton (k : SimplexCategoryᵒᵖ) (a b : Carrier.{u}) :
    Subsingleton (Lev.of k a ⟶ Lev.of k b) :=
  inferInstanceAs (Subsingleton (ULift.{u} (PLift (a.idx ≤ b.idx))))

/-- The simplicial functor from the thickening of `[2]` that collapses every mapping space. -/
def collapse : EnrichedFunctor SSet.{u} (Thick.{u} 2) Carrier.{u} where
  obj i := Carrier.of i.as.down
  map i j :=
    { app k := ↾fun p =>
        (⟨⟨ULift.down_le.2 (SimplicialThickening.Path.le (J := ULift.{u} (Fin 3))
            ((show ComposableArrows (i ⟶ j) k.unop.len from p).obj 0))⟩⟩ :
          ULift.{u} (PLift (i.as.down ≤ j.as.down)))
      naturality k k' ψ := by
        ext p
        exact Subsingleton.elim (α := ULift.{u} (PLift (i.as.down ≤ j.as.down))) _ _ }
  map_id i := by
    ext k p
    exact Subsingleton.elim (α := ULift.{u} (PLift (i.as.down ≤ i.as.down))) _ _
  map_comp i j l := by
    ext k p
    exact Subsingleton.elim (α := ULift.{u} (PLift (i.as.down ≤ l.as.down))) _ _
/-! ### Simplicial functors out of the thickening of `[1]` -/

/-- Between two elements of `[1]` there is at most one path. -/
theorem path_subsingleton (a b : ULift.{u} (Fin 2)) :
    Subsingleton (SimplicialThickening.Path a b) := by
  have key : ∀ (p : SimplicialThickening.Path a b) (c : ULift.{u} (Fin 2)),
      c ∈ p.I ↔ c = a ∨ c = b := by
    intro p c
    refine ⟨fun hc => ?_, ?_⟩
    · have h1 : a.down ≤ c.down := ULift.down_le.2 (p.left_le c hc)
      have h2 : c.down ≤ b.down := ULift.down_le.2 (p.le_right c hc)
      rcases Nat.lt_or_ge (c.down : ℕ) (b.down : ℕ) with h | h
      · left; apply ULift.ext; ext; omega
      · right; apply ULift.ext; ext; omega
    · rintro (rfl | rfl)
      exacts [p.left, p.right]
  exact ⟨fun p q => SimplicialThickening.Path.ext (Set.ext fun c => by rw [key p, key q])⟩

/-- A mapping space of the thickening of `[1]` has at most one simplex in each degree. -/
theorem thickOne_hom_subsingleton (k : SimplexCategoryᵒᵖ) (a b : Thick.{u} 1) :
    Subsingleton (Lev.of k a ⟶ Lev.of k b) :=
  have := path_subsingleton a.as b.as
  ⟨fun _ _ => CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := a ⟶ b) _ _)
    fun _ _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _)⟩

/-- The path from `0` to `1` in `[1]`. -/
def edgePath : SimplicialThickening.Path (ULift.up.{u} (0 : Fin 2)) (ULift.up (1 : Fin 2)) where
  I := Set.univ
  left := trivial
  right := trivial
  left_le c _ := ULift.down_le.1 (Fin.zero_le c.down)
  le_right c _ := ULift.down_le.1 (Fin.le_last c.down)

/-- The `k`-simplex of the mapping space from `0` to `1` of the thickening of `[1]`. -/
def edge (k : SimplexCategoryᵒᵖ) :
    Lev.of k (⟨⟨0⟩⟩ : Thick.{u} 1) ⟶ Lev.of k (⟨⟨1⟩⟩ : Thick.{u} 1) :=
  (Functor.const (Fin (k.unop.len + 1))).obj edgePath.{u}
/-! ### Gluing two simplicial functors out of the thickening of `[1]` -/

section Glue

variable {E : Type u} [EnrichedCategory SSet.{u} E]
  (F G : EnrichedFunctor SSet.{u} (Thick.{u} 1) E)

/-- The objects of the glued simplicial functor. -/
def glueObj : Fin 3 → E
  | 0 => F.obj ⟨⟨0⟩⟩
  | 1 => F.obj ⟨⟨1⟩⟩
  | 2 => G.obj ⟨⟨1⟩⟩

variable (h : G.obj ⟨⟨0⟩⟩ = F.obj ⟨⟨1⟩⟩)

/-- The first generating morphism of the glued functor, in degree `k`. -/
def glueFst (k : SimplexCategoryᵒᵖ) :
    Lev.of k (glueObj F G 0) ⟶ Lev.of k (glueObj F G 1) :=
  levMap F k (edge k)

/-- The second generating morphism of the glued functor, in degree `k`. -/
def glueSnd (k : SimplexCategoryᵒᵖ) :
    Lev.of k (glueObj F G 1) ⟶ Lev.of k (glueObj F G 2) :=
  eqToHom (congrArg (Lev.of (E := E) k) h.symm) ≫ levMap G k (edge k)

/-- The action of the glued functor on the simplices of the mapping spaces. -/
def glueHom (k : SimplexCategoryᵒᵖ) :
    (i j : Fin 3) → i ≤ j → (Lev.of k (glueObj F G i) ⟶ Lev.of k (glueObj F G j))
  | 0, 0, _ => 𝟙 _
  | 0, 1, _ => glueFst F G k
  | 0, 2, _ => glueFst F G k ≫ glueSnd F G h k
  | 1, 1, _ => 𝟙 _
  | 1, 2, _ => glueSnd F G h k
  | 2, 2, _ => 𝟙 _
  | 1, 0, hij => absurd hij (by decide)
  | 2, 0, hij => absurd hij (by decide)
  | 2, 1, hij => absurd hij (by decide)

/-- The glued functor sends identities to identities. -/
theorem glueHom_id (k : SimplexCategoryᵒᵖ) (i : Fin 3) :
    glueHom F G h k i i le_rfl = 𝟙 _ := by
  fin_cases i <;> rfl

/-- The glued functor is compatible with composition. -/
theorem glueHom_comp (k : SimplexCategoryᵒᵖ) (i j l : Fin 3) (hij : i ≤ j) (hjl : j ≤ l) :
    glueHom F G h k i j hij ≫ glueHom F G h k j l hjl = glueHom F G h k i l (hij.trans hjl) := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first
    | exact absurd hij (by decide)
    | exact absurd hjl (by decide)
    | exact Category.id_comp _
    | exact Category.comp_id _
    | rfl
/-- The simplicial operators carry the simplex of the mapping space from `0` to `1` of the
thickening of `[1]` to the simplex of the same name. -/
theorem push_edge {k k' : SimplexCategoryᵒᵖ} (ψ : k ⟶ k') :
    (Lev.push ψ).map (edge.{u} k) = edge k' :=
  (thickOne_hom_subsingleton k' _ _).elim _ _

/-- The simplicial operators carry a transport to the corresponding transport. -/
theorem push_eqToHom {k k' : SimplexCategoryᵒᵖ} (ψ : k ⟶ k') {a b : E} (hab : a = b) :
    (Lev.push ψ).map (eqToHom (congrArg (Lev.of (E := E) k) hab)) =
      eqToHom (congrArg (Lev.of (E := E) k') hab) := by
  subst hab
  exact (Lev.push ψ).map_id _

/-- The first generating morphisms are compatible with the simplicial operators. -/
theorem push_glueFst {k k' : SimplexCategoryᵒᵖ} (ψ : k ⟶ k') :
    (Lev.push ψ).map (glueFst F G k) = glueFst F G k' :=
  (levMap_push F ψ (edge k)).symm.trans (congrArg (fun e => levMap F k' e) (push_edge ψ))

/-- The second generating morphisms are compatible with the simplicial operators. -/
theorem push_glueSnd {k k' : SimplexCategoryᵒᵖ} (ψ : k ⟶ k') :
    (Lev.push ψ).map (glueSnd F G h k) = glueSnd F G h k' := by
  show (Lev.push ψ).map (eqToHom (congrArg (Lev.of (E := E) k) h.symm) ≫ levMap G k (edge k)) =
    eqToHom (congrArg (Lev.of (E := E) k') h.symm) ≫ levMap G k' (edge k')
  rw [Functor.map_comp, push_eqToHom ψ h.symm, ← levMap_push, push_edge]
  rfl

/-- The action of the glued functor is compatible with the simplicial operators. -/
theorem push_glueHom {k k' : SimplexCategoryᵒᵖ} (ψ : k ⟶ k') (i j : Fin 3) (hij : i ≤ j) :
    (Lev.push ψ).map (glueHom F G h k i j hij) = glueHom F G h k' i j hij := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | exact (Lev.push ψ).map_id _
    | exact push_glueFst F G ψ
    | exact push_glueSnd F G h ψ
    | exact ((Lev.push ψ).map_comp _ _).trans
        (congrArg₂ (· ≫ ·) (push_glueFst F G ψ) (push_glueSnd F G h ψ))

/-- The simplicial functor out of the discrete simplicial category `[2]` glued from two
simplicial functors out of the thickening of `[1]` that agree at the middle object. -/
def glue : EnrichedFunctor SSet.{u} Carrier.{u} E where
  obj a := glueObj F G a.idx
  map a b :=
    { app k := ↾fun f => glueHom F G h k a.idx b.idx
        (show ULift.{u} (PLift (a.idx ≤ b.idx)) from f).down.down
      naturality k k' ψ := by
        ext f
        exact (push_glueHom F G h ψ a.idx b.idx _).symm }
  map_id a := by
    ext k x
    exact glueHom_id F G h k a.idx
  map_comp a b c := by
    ext k f
    exact (glueHom_comp F G h k a.idx b.idx c.idx _ _).symm
/-- The simplicial functor from the thickening of `[1]` onto the first edge of `[2]`. -/
def fst : EnrichedFunctor SSet.{u} (Thick.{u} 1) Carrier.{u} :=
  (thickMap (SimplexCategory.δ 2)).comp SSet.{u} collapse

/-- The simplicial functor from the thickening of `[1]` onto the second edge of `[2]`. -/
def snd : EnrichedFunctor SSet.{u} (Thick.{u} 1) Carrier.{u} :=
  (thickMap (SimplexCategory.δ 0)).comp SSet.{u} collapse

/-- Conjugating by transports along equalities of an object with itself changes nothing. -/
theorem conj_eqToHom_self {C : Type*} [Category C] {a b : C} (ha : a = a) (hb : b = b)
    (f : a ⟶ b) : eqToHom ha ≫ f ≫ eqToHom hb = f := by
  simp

/-- On objects, the glued functor restricts along the first edge to the first functor. -/
theorem fst_comp_glue_obj (i : Thick.{u} 1) :
    (fst.comp SSet.{u} (glue F G h)).obj i = F.obj i := by
  obtain ⟨⟨a⟩⟩ := i
  fin_cases a <;> rfl

/-- The glued functor restricts along the first edge to the first functor. -/
theorem fst_comp_glue : fst.comp SSet.{u} (glue F G h) = F := by
  refine EnrichedFunctor.ext SSet.{u} (fst_comp_glue_obj F G h) fun i j => ?_
  ext k p
  refine (eqToHom_app_lev (fst_comp_glue_obj F G h i) (fst_comp_glue_obj F G h j) _ k _).trans ?_
  obtain ⟨⟨a⟩⟩ := i
  obtain ⟨⟨b⟩⟩ := j
  fin_cases a <;> fin_cases b
  · obtain rfl : p = 𝟙 (Lev.of k (⟨⟨0⟩⟩ : Thick.{u} 1)) :=
      (thickOne_hom_subsingleton k _ _).elim _ _
    exact (conj_eqToHom_self _ _ _).trans (levMap_id F k _).symm
  · obtain rfl : p = edge k := (thickOne_hom_subsingleton k _ _).elim _ _
    exact conj_eqToHom_self _ _ _
  · exact absurd (ULift.down_le.2 (SimplicialThickening.Path.le (J := ULift.{u} (Fin 2))
      ((show ComposableArrows ((⟨⟨1⟩⟩ : Thick.{u} 1) ⟶ ⟨⟨0⟩⟩) k.unop.len from p).obj 0)))
      (by decide)
  · obtain rfl : p = 𝟙 (Lev.of k (⟨⟨1⟩⟩ : Thick.{u} 1)) :=
      (thickOne_hom_subsingleton k _ _).elim _ _
    exact (conj_eqToHom_self _ _ _).trans (levMap_id F k _).symm

/-- The conjugate of an identity by transports is an identity. -/
theorem conj_eqToHom_id {C : Type*} [Category C] {a b : C} (ha : a = b) (hb : b = a) :
    eqToHom ha ≫ 𝟙 b ≫ eqToHom hb = 𝟙 a := by
  subst ha
  simp

/-- A transport followed by the inverse transport cancels. -/
theorem conj_eqToHom_cancel {C : Type*} [Category C] {a b c : C} (ha : a = b) (hb : b = a)
    (hc : c = c) (f : a ⟶ c) : eqToHom ha ≫ (eqToHom hb ≫ f) ≫ eqToHom hc = f := by
  subst ha
  simp

/-- On objects, the glued functor restricts along the second edge to the second functor. -/
theorem snd_comp_glue_obj (i : Thick.{u} 1) :
    (snd.comp SSet.{u} (glue F G h)).obj i = G.obj i := by
  obtain ⟨⟨a⟩⟩ := i
  fin_cases a
  exacts [h.symm, rfl]

/-- The glued functor restricts along the second edge to the second functor. -/
theorem snd_comp_glue : snd.comp SSet.{u} (glue F G h) = G := by
  refine EnrichedFunctor.ext SSet.{u} (snd_comp_glue_obj F G h) fun i j => ?_
  ext k p
  refine (eqToHom_app_lev (snd_comp_glue_obj F G h i) (snd_comp_glue_obj F G h j) _ k _).trans ?_
  obtain ⟨⟨a⟩⟩ := i
  obtain ⟨⟨b⟩⟩ := j
  fin_cases a <;> fin_cases b
  · obtain rfl : p = 𝟙 (Lev.of k (⟨⟨0⟩⟩ : Thick.{u} 1)) :=
      (thickOne_hom_subsingleton k _ _).elim _ _
    exact (conj_eqToHom_id _ _).trans (levMap_id G k _).symm
  · obtain rfl : p = edge k := (thickOne_hom_subsingleton k _ _).elim _ _
    exact conj_eqToHom_cancel _ _ _ _
  · exact absurd (ULift.down_le.2 (SimplicialThickening.Path.le (J := ULift.{u} (Fin 2))
      ((show ComposableArrows ((⟨⟨1⟩⟩ : Thick.{u} 1) ⟶ ⟨⟨0⟩⟩) k.unop.len from p).obj 0)))
      (by decide)
  · obtain rfl : p = 𝟙 (Lev.of k (⟨⟨1⟩⟩ : Thick.{u} 1)) :=
      (thickOne_hom_subsingleton k _ _).elim _ _
    exact (conj_eqToHom_self _ _ _).trans (levMap_id G k _).symm

/-- A transport along a composite equality is the composite of the transports. -/
theorem conj_eqToHom_assoc {C : Type*} [Category C] {a b c d e : C} (hab : a = b) (hbc : b = c)
    (hde : d = e) (hac : a = c) (x : c ⟶ d) :
    eqToHom hac ≫ x ≫ eqToHom hde = eqToHom hab ≫ (eqToHom hbc ≫ x) ≫ eqToHom hde := by
  subst hab hbc
  simp

section Unique

variable (H : EnrichedFunctor SSet.{u} Carrier.{u} E) (h₁ : fst.comp SSet.{u} H = F)
  (h₂ : snd.comp SSet.{u} H = G)

include h₁ h₂ in
/-- A simplicial functor that restricts to the two given ones has the objects of the glued
functor. -/
theorem glue_unique_obj (i : Fin 3) : H.obj (Carrier.of i) = glueObj F G i := by
  fin_cases i
  · exact congrArg (fun K : EnrichedFunctor SSet.{u} (Thick.{u} 1) E => K.obj ⟨⟨0⟩⟩) h₁
  · exact congrArg (fun K : EnrichedFunctor SSet.{u} (Thick.{u} 1) E => K.obj ⟨⟨1⟩⟩) h₁
  · exact congrArg (fun K : EnrichedFunctor SSet.{u} (Thick.{u} 1) E => K.obj ⟨⟨1⟩⟩) h₂

/-- A simplicial functor that restricts to the two given ones acts on the first edge as the
glued functor does, up to transport. -/
theorem levMap_homMk_fst (k : SimplexCategoryᵒᵖ) :
    levMap H k (homMk k (show (0 : Fin 3) ≤ 1 by decide)) =
      eqToHom (congrArg (Lev.of (E := E) k) (glue_unique_obj F G H h₁ h₂ 0)) ≫
        glueHom F G h k 0 1 (by decide) ≫
        eqToHom (congrArg (Lev.of (E := E) k) (glue_unique_obj F G H h₁ h₂ 1).symm) := by
  have e1 : levMap fst.{u} k (edge k) = homMk k (show (0 : Fin 3) ≤ 1 by decide) :=
    (hom_subsingleton k _ _).elim _ _
  exact (congrArg (levMap H k (a := Carrier.of 0) (b := Carrier.of 1)) e1.symm).trans
    (levMap_congr h₁ k (edge k))

/-- A simplicial functor that restricts to the two given ones acts on the second edge as the
glued functor does, up to transport. -/
theorem levMap_homMk_snd (k : SimplexCategoryᵒᵖ) :
    levMap H k (homMk k (show (1 : Fin 3) ≤ 2 by decide)) =
      eqToHom (congrArg (Lev.of (E := E) k) (glue_unique_obj F G H h₁ h₂ 1)) ≫
        glueHom F G h k 1 2 (by decide) ≫
        eqToHom (congrArg (Lev.of (E := E) k) (glue_unique_obj F G H h₁ h₂ 2).symm) := by
  have e1 : levMap snd.{u} k (edge k) = homMk k (show (1 : Fin 3) ≤ 2 by decide) :=
    (hom_subsingleton k _ _).elim _ _
  exact ((congrArg (levMap H k (a := Carrier.of 1) (b := Carrier.of 2)) e1.symm).trans
    (levMap_congr h₂ k (edge k))).trans
    (conj_eqToHom_assoc (congrArg (Lev.of (E := E) k) (glue_unique_obj F G H h₁ h₂ 1))
      (congrArg (Lev.of (E := E) k) h.symm) _ _ _)

/-- A simplicial functor that restricts to the two given ones acts on every simplex of the
mapping spaces as the glued functor does, up to transport. -/
theorem levMap_homMk (k : SimplexCategoryᵒᵖ) (i j : Fin 3) (hij : i ≤ j) :
    levMap H k (homMk k hij) =
      eqToHom (congrArg (Lev.of (E := E) k) (glue_unique_obj F G H h₁ h₂ i)) ≫
        glueHom F G h k i j hij ≫
        eqToHom (congrArg (Lev.of (E := E) k) (glue_unique_obj F G H h₁ h₂ j).symm) := by
  have hid : ∀ l : Fin 3, levMap H k (homMk k (le_refl l)) =
      eqToHom (congrArg (Lev.of (E := E) k) (glue_unique_obj F G H h₁ h₂ l)) ≫
        𝟙 (Lev.of k (glueObj F G l)) ≫
        eqToHom (congrArg (Lev.of (E := E) k) (glue_unique_obj F G H h₁ h₂ l).symm) := fun l => by
    rw [show homMk.{u} k (le_refl l) = 𝟙 (Lev.of k (Carrier.of l)) from
      (hom_subsingleton k _ _).elim _ _, levMap_id, conj_eqToHom_id]
  fin_cases i <;> fin_cases j
  · exact hid 0
  · exact levMap_homMk_fst F G h H h₁ h₂ k
  · rw [show homMk.{u} k hij = homMk k (show (0 : Fin 3) ≤ 1 by decide) ≫
        homMk k (show (1 : Fin 3) ≤ 2 by decide) from (hom_subsingleton k _ _).elim _ _]
    refine (levMap_comp H k _ _).trans ?_
    rw [levMap_homMk_fst F G h H h₁ h₂ k, levMap_homMk_snd F G h H h₁ h₂ k]
    exact eqToHom_conj_comp _ _ _ _ _ _
  · exact absurd hij (by decide)
  · exact hid 1
  · exact levMap_homMk_snd F G h H h₁ h₂ k
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact hid 2

include h₁ h₂ in
/-- The glued simplicial functor is the only one that restricts to the two given ones. -/
theorem glue_unique : H = glue F G h := by
  refine EnrichedFunctor.ext SSet.{u} (fun a => glue_unique_obj F G H h₁ h₂ a.idx) fun a b => ?_
  ext k f
  refine (eqToHom_app_lev (glue_unique_obj F G H h₁ h₂ a.idx)
    (glue_unique_obj F G H h₁ h₂ b.idx) _ k _).trans ?_
  refine (congrArg (fun t => eqToHom (congrArg (Lev.of (E := E) k)
      (glue_unique_obj F G H h₁ h₂ a.idx).symm) ≫ t ≫
    eqToHom (congrArg (Lev.of (E := E) k) (glue_unique_obj F G H h₁ h₂ b.idx)))
    (levMap_homMk F G h H h₁ h₂ k a.idx b.idx
      (show ULift.{u} (PLift (a.idx ≤ b.idx)) from f).down.down)).trans ?_
  exact eqToHom_conj_conj _ _ _

end Unique

end Glue

/-! ### The inner horn -/

section Nerve

variable {C E : Type u} [Category.{u} C] [SimplicialCategory C] [Category.{u} E]
  [SimplicialCategory E]

/-- The map of coherent nerves induced by a simplicial functor. -/
def nerveMap (H : EnrichedFunctor SSet.{u} C E) : SimplicialNerve C ⟶ SimplicialNerve E where
  app n := ↾fun K => EnrichedFunctor.comp SSet.{u} K H
  naturality n n' ψ := by
    ext K
    rfl

end Nerve

/-- The unit: the inner horn `Λ[2, 1]` in the coherent nerve of the discrete simplicial category
`[2]`, the restriction of the `2`-simplex that collapses the thickening of `[2]`. -/
def unit : (Λ[2, 1] : SSet.{u}) ⟶ SimplicialNerve Carrier.{u} :=
  Λ[2, 1].ι ≫ yonedaEquiv.symm collapse

/-- The unit sends the first edge of the horn to the first edge of `[2]`. -/
theorem ι₀₁_unit : horn₂₁.ι₀₁ ≫ unit.{u} =
    yonedaEquiv.symm (show (SimplicialNerve Carrier.{u}) _⦋1⦌ from fst) := by
  rw [unit, horn.ι_ι_assoc]
  exact stdSimplex.δ_comp_yonedaEquiv_symm (X := SimplicialNerve Carrier.{u})
    (show (SimplicialNerve Carrier.{u}) _⦋2⦌ from collapse) 2

/-- The unit sends the second edge of the horn to the second edge of `[2]`. -/
theorem ι₁₂_unit : horn₂₁.ι₁₂ ≫ unit.{u} =
    yonedaEquiv.symm (show (SimplicialNerve Carrier.{u}) _⦋1⦌ from snd) := by
  rw [unit, horn.ι_ι_assoc]
  exact stdSimplex.δ_comp_yonedaEquiv_symm (X := SimplicialNerve Carrier.{u})
    (show (SimplicialNerve Carrier.{u}) _⦋2⦌ from collapse) 0

/-- The two edges of the horn meet: the source of the second is the target of the first. -/
theorem δ_ι₁₂ :
    stdSimplex.δ (1 : Fin 2) ≫ horn₂₁.ι₁₂.{u} = stdSimplex.δ (0 : Fin 2) ≫ horn₂₁.ι₀₁ := by
  rw [← cancel_mono (horn.{u} 2 1).ι, Category.assoc, Category.assoc, horn.ι_ι, horn.ι_ι]
  exact (stdSimplex.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide)).symm

section Desc

variable {E : Type u} [Category.{u} E] [SimplicialCategory E]
  (φ : (Λ[2, 1] : SSet.{u}) ⟶ SimplicialNerve E)

/-- The images of the two edges of the horn in a coherent nerve agree at the middle object. -/
theorem mid_eq : (show EnrichedFunctor SSet.{u} (Thick.{u} 1) E from
      yonedaEquiv (horn₂₁.ι₁₂ ≫ φ)).obj ⟨⟨0⟩⟩ =
    (show EnrichedFunctor SSet.{u} (Thick.{u} 1) E from
      yonedaEquiv (horn₂₁.ι₀₁ ≫ φ)).obj ⟨⟨1⟩⟩ := by
  have h1 : yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ horn₂₁.ι₁₂ ≫ φ) =
      (SimplicialNerve E).δ 1 (yonedaEquiv (horn₂₁.ι₁₂ ≫ φ)) :=
    stdSimplex.yonedaEquiv_δ_comp _ _
  have h2 : yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ horn₂₁.ι₀₁ ≫ φ) =
      (SimplicialNerve E).δ 0 (yonedaEquiv (horn₂₁.ι₀₁ ≫ φ)) :=
    stdSimplex.yonedaEquiv_δ_comp _ _
  have h3 : stdSimplex.δ (1 : Fin 2) ≫ horn₂₁.ι₁₂ ≫ φ =
      stdSimplex.δ (0 : Fin 2) ≫ horn₂₁.ι₀₁ ≫ φ := by
    rw [← Category.assoc, δ_ι₁₂, Category.assoc]
  exact congrArg (fun K : EnrichedFunctor SSet.{u} (Thick.{u} 0) E => K.obj ⟨⟨0⟩⟩)
    ((h1.symm.trans (congrArg yonedaEquiv h3)).trans h2)

/-- The simplicial functor out of the discrete simplicial category `[2]` induced by a map from
the inner horn to a coherent nerve. -/
def desc : EnrichedFunctor SSet.{u} Carrier.{u} E :=
  glue (yonedaEquiv (horn₂₁.ι₀₁ ≫ φ)) (yonedaEquiv (horn₂₁.ι₁₂ ≫ φ)) (mid_eq φ)

/-- The unit followed by the map of coherent nerves of the induced functor is the given map:
the two agree on both edges of the horn. -/
theorem unit_nerveMap_desc : unit ≫ nerveMap (desc φ) = φ := by
  refine horn.hom_ext' fun j hj => ?_
  fin_cases j
  · show horn₂₁.ι₁₂ ≫ unit ≫ nerveMap (desc φ) = horn₂₁.ι₁₂ ≫ φ
    rw [← Category.assoc, ι₁₂_unit]
    exact ((SSet.yonedaEquiv_symm_comp (show (SimplicialNerve Carrier.{u}) _⦋1⦌ from snd)
      (nerveMap (desc φ))).trans
      (congrArg (fun K : (SimplicialNerve E) _⦋1⦌ => yonedaEquiv.symm K)
        (snd_comp_glue _ _ (mid_eq φ)))).trans (yonedaEquiv.symm_apply_apply _)
  · exact absurd rfl hj
  · show horn₂₁.ι₀₁ ≫ unit ≫ nerveMap (desc φ) = horn₂₁.ι₀₁ ≫ φ
    rw [← Category.assoc, ι₀₁_unit]
    exact ((SSet.yonedaEquiv_symm_comp (show (SimplicialNerve Carrier.{u}) _⦋1⦌ from fst)
      (nerveMap (desc φ))).trans
      (congrArg (fun K : (SimplicialNerve E) _⦋1⦌ => yonedaEquiv.symm K)
        (fst_comp_glue _ _ (mid_eq φ)))).trans (yonedaEquiv.symm_apply_apply _)

/-- The induced simplicial functor restricts, along the image of a simplex of the horn, to the
image of that simplex in the coherent nerve. -/
theorem unit_comp_desc (n : SimplexCategoryᵒᵖ) (σ : (Λ[2, 1] : SSet.{u}).obj n) :
    EnrichedFunctor.comp SSet.{u} (unit.app n σ) (desc φ) = φ.app n σ :=
  congrArg (fun f : (Λ[2, 1] : SSet.{u}) ⟶ SimplicialNerve E => f.app n σ) (unit_nerveMap_desc φ)

/-- The induced simplicial functor is the only one with these restrictions. -/
theorem desc_unique (H : EnrichedFunctor SSet.{u} Carrier.{u} E)
    (hH : ∀ (n : SimplexCategoryᵒᵖ) (σ : (Λ[2, 1] : SSet.{u}).obj n),
      EnrichedFunctor.comp SSet.{u} (unit.app n σ) H = φ.app n σ) : H = desc φ := by
  have e : unit ≫ nerveMap H = φ := by
    ext n σ
    exact hH n σ
  have h₁ : yonedaEquiv (horn₂₁.ι₀₁ ≫ φ) =
      (show (SimplicialNerve E) _⦋1⦌ from EnrichedFunctor.comp SSet.{u} fst H) := by
    rw [← e, ← Category.assoc, ι₀₁_unit, yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have h₂ : yonedaEquiv (horn₂₁.ι₁₂ ≫ φ) =
      (show (SimplicialNerve E) _⦋1⦌ from EnrichedFunctor.comp SSet.{u} snd H) := by
    rw [← e, ← Category.assoc, ι₁₂_unit, yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  exact glue_unique _ _ (mid_eq φ) H h₁.symm h₂.symm

end Desc

end SSet.HornRigid
