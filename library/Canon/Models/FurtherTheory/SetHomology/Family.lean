import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Models.FurtherTheory.SetHomology.Edges

/-!
# Symmetric monoidal functors with values in sets, by their members

A map over pointed finite sets to the nerve of the finite families of types is a family of types at
every vertex, one for each element of the finite set below, with an action of the edges.

## Main definitions and results

* `FurtherTheory.SetHomology.Family`: such data.
* `FurtherTheory.SetHomology.Family.Presents`: the families at the vertices of a map.
-/

open CategoryTheory SSet Simplicial Opposite
open InfinityCat

noncomputable section

namespace FurtherTheory.SetHomology

variable {X : SSet.{1}}

/-- The number of members over a vertex. -/
abbrev size (p : X ⟶ NFin.{1}) (x : X _⦋0⦌) : ℕ :=
  (nerveEquiv (C := FinPtd.{1}) (p.app _ x)).card

/-- The map of pointed sets under an edge. -/
abbrev idx (p : X ⟶ NFin.{1}) {x y : X _⦋0⦌} (u : Edge x y) :
    Fin (size p x) → Option (Fin (size p y)) :=
  nerve.homEquiv (C := FinPtd.{1}) (u.map p)

variable {p : X ⟶ NFin.{1}}

theorem idx_id (x : X _⦋0⦌) : idx p (Edge.id x) = some :=
  (congrArg (nerve.homEquiv (C := FinPtd.{1})) (Edge.map_id x p)).trans (nerve.homEquiv_id _)

theorem idx_comp {x y z : X _⦋0⦌} {u : Edge x y} {v : Edge y z} {w : Edge x z}
    (s : Edge.CompStruct u v w) (i : Fin (size p x)) : idx p w i = (idx p u i).bind (idx p v) :=
  (congrFun (nerve.homEquiv_comp (C := FinPtd.{1}) (s.map p)) i).symm

theorem keepsIndex_eqToHom {A B : TypeProd} (h : A = B) : KeepsIndex (eqToHom h) := by
  subst h
  exact fun i => ⟨i, rfl, rfl⟩

theorem map_comp_eqToHom {a b : (nerve TypeProd) _⦋0⦌} {A B : TypeProd} (e : Edge a b) (f : A ⟶ B)
    (ha : A = nerveEquiv a) (hb : B = nerveEquiv b) (h : e.edge = ComposableArrows.mk₁ f) :
    f ≫ eqToHom hb = eqToHom ha ≫ nerve.homEquiv e := by
  subst ha hb
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact mk₁_injective (h.symm.trans (mk₁_homEquiv e).symm)

theorem conj_eq_iff {C : Type*} [Category* C] {A L T a l t : C} (P : A ≅ a) (Q : L ≅ l) (S : T ≅ t)
    (η : A ⟶ L) (ψ : L ⟶ T) {φ : a ⟶ t} {φ' : A ⟶ T} (h : P.hom ≫ φ = φ' ≫ S.hom) :
    (P.inv ≫ η ≫ Q.hom) ≫ Q.inv ≫ ψ ≫ S.hom = φ ↔ η ≫ ψ = φ' := by
  rw [← cancel_epi P.hom, h, ← cancel_mono S.hom]
  simp

variable (p) in
/-- A type for every member over every vertex, with an action of the edges on the products over the
fibres. -/
structure Family where
  /-- The types. -/
  mem (x : X _⦋0⦌) (i : Fin (size p x)) : Type
  /-- The action of an edge. -/
  act {x y : X _⦋0⦌} (u : Edge x y) (j : Fin (size p y)) (z : ∀ i, idx p u i = some j → mem x i) :
    mem y j
  /-- Degenerate edges act as the identity. -/
  act_id (x : X _⦋0⦌) (j : Fin (size p x)) (z : ∀ i, idx p (Edge.id x) i = some j → mem x i) :
    act (Edge.id x) j z = z j (congrFun (idx_id x) j)
  /-- Commutative triangles act by composition. -/
  act_comp {x y w : X _⦋0⦌} {u : Edge x y} {v : Edge y w} {uv : Edge x w}
    (s : Edge.CompStruct u v uv) (k : Fin (size p w)) (z : ∀ i, idx p uv i = some k → mem x i) :
    act uv k z = act v k fun j hj => act u j fun i hi => z i (by rw [idx_comp s, hi]; exact hj)

namespace Family

variable (F G : Family p)

/-- The family of types at a vertex. -/
def obj (x : X _⦋0⦌) : TypeProd := ⟨size p x, F.mem x⟩

/-- The morphism at an edge. -/
def map {x y : X _⦋0⦌} (u : Edge x y) : F.obj x ⟶ F.obj y := ⟨idx p u, F.act u⟩

theorem map_id (x : X _⦋0⦌) : F.map (Edge.id x) = 𝟙 (F.obj x) :=
  TypeProd.hom_ext (idx_id x) fun j z => F.act_id x j z

theorem map_comp {x y z : X _⦋0⦌} {u : Edge x y} {v : Edge y z} {w : Edge x z}
    (s : Edge.CompStruct u v w) : F.map u ≫ F.map v = F.map w :=
  (TypeProd.hom_ext (funext fun i => idx_comp s i) fun k z => F.act_comp s k z).symm

/-- The map to the nerve. -/
def toMap : X ⟶ nerve TypeProd :=
  nerveLift F.obj F.map F.map_id F.map_comp

/-- A morphism between the families at two vertices over the identity of the index sets. -/
def vertical {x : X _⦋0⦌} (φ : ∀ i, F.mem x i → G.mem x i) : F.obj x ⟶ G.obj x :=
  ⟨some, fun j z => φ j (z j rfl)⟩

/-- A natural family of maps. -/
@[ext] structure Hom where
  /-- The maps. -/
  app (x : X _⦋0⦌) (i : Fin (size p x)) : F.mem x i → G.mem x i
  /-- The maps are natural. -/
  naturality {x y : X _⦋0⦌} (u : Edge x y) (j : Fin (size p y))
    (z : ∀ i, idx p u i = some j → F.mem x i) :
    app y j (F.act u j z) = G.act u j fun i hi => app x i (z i hi)

/-- The families at the vertices of a map. -/
structure Presents (a : X ⟶ nerve TypeProd) where
  /-- The comparison at a vertex. -/
  iso (x : X _⦋0⦌) : F.obj x ≅ value a x
  /-- The comparison keeps the indices. -/
  index (x : X _⦋0⦌) : KeepsIndex (iso x).hom
  /-- The comparison is natural. -/
  naturality {x y : X _⦋0⦌} (u : Edge x y) : F.map u ≫ (iso y).hom = (iso x).hom ≫ along a u

theorem obj_eq (x : X _⦋0⦌) : F.obj x = value F.toMap x :=
  (nerveEquiv.apply_symm_apply _).symm.trans
    (congrArg nerveEquiv (nerveLift_app_zero F.obj F.map F.map_id F.map_comp x)).symm

/-- A family is that of its map. -/
def presentsToMap : F.Presents F.toMap where
  iso x := eqToIso (F.obj_eq x)
  index x := keepsIndex_eqToHom (F.obj_eq x)
  naturality u := map_comp_eqToHom _ _ (F.obj_eq _) (F.obj_eq _)
    (nerveLift_app_edge F.obj F.map F.map_id F.map_comp u)

end Family

theorem idx_comp_proj (a : X ⟶ nerve TypeProd) {x y : X _⦋0⦌} (u : Edge x y) :
    idx (a ≫ TypeProd.proj) u = (along a u).index := by
  refine mk₁_injective (D := FinPtd.{1}) ((mk₁_homEquiv (E := FinPtd.{1}) _).trans ?_)
  refine Eq.trans ?_ (nerveMap_app_mk₁ TypeProd.index (along a u))
  exact congrArg (TypeProd.proj.app _) (mk₁_homEquiv (u.map a)).symm

/-- The families at the vertices of a map. -/
def Family.ofMap (a : X ⟶ nerve TypeProd) : Family (a ≫ TypeProd.proj) where
  mem x i := (value a x).mem i
  act u j z := (along a u).map j fun i hi => z i (by rw [idx_comp_proj]; exact hi)
  act_id x j z := TypeProd.map_eq_of_eq
    ((congrArg nerve.homEquiv (Edge.map_id x a)).trans (nerve.homEquiv_id _)) j _
  act_comp s k z := TypeProd.map_eq_of_eq (nerve.homEquiv_comp (s.map a)).symm k _

/-- The families of a map present it. -/
def Family.presentsOfMap (a : X ⟶ nerve TypeProd) : (Family.ofMap a).Presents a where
  iso x := Iso.refl (value a x)
  index _ i := ⟨i, rfl, rfl⟩
  naturality u := (Category.comp_id _).trans (Eq.trans (TypeProd.hom_ext (idx_comp_proj a u)
    fun _ _ => rfl) (Category.id_comp _).symm)

theorem KeepsIndex.comp {A B C : TypeProd} {f : A ⟶ B} {g : B ⟶ C} (hf : KeepsIndex f)
    (hg : KeepsIndex g) : KeepsIndex (f ≫ g) := fun i => by
  obtain ⟨j, hj, hji⟩ := hf i
  obtain ⟨k, hk, hkj⟩ := hg j
  exact ⟨k, by rw [TypeProd.comp_index, hj]; exact hk, hkj.trans hji⟩

theorem KeepsIndex.inv {A B : TypeProd} {e : A ≅ B} (h : KeepsIndex e.hom) : KeepsIndex e.inv :=
  fun j => by
    have hj : (e.inv ≫ e.hom).index j = some j := by rw [e.inv_hom_id]; rfl
    rw [TypeProd.comp_index] at hj
    obtain ⟨i, hi, hij⟩ := Option.bind_eq_some_iff.1 hj
    obtain ⟨j', hj', hji⟩ := h i
    exact ⟨i, hi, by rw [← hji, Option.some.inj (hj'.symm.trans hij)]⟩

namespace Family

variable {F G : Family p} {a b : X ⟶ nerve TypeProd}

theorem exists_eq_vertical {x : X _⦋0⦌} {f : F.obj x ⟶ G.obj x} (hf : KeepsIndex f) :
    ∃ φ, f = F.vertical G φ := by
  obtain ⟨α, m⟩ := f
  obtain rfl : α = some := funext fun i => by
    obtain ⟨j, hj, hji⟩ := hf i
    exact hj.trans (congrArg some (Fin.ext hji))
  exact ⟨fun i z => m i fun i' hi' => (Option.some.inj hi').symm ▸ z,
    TypeProd.hom_ext rfl fun j z => congrArg (m j) (funext₂ fun i hi => by cases hi; rfl)⟩

/-- Transformations are natural families of maps. -/
theorem exists_hom (P : F.Presents a) (Q : G.Presents b) {θ : ∀ x, value a x ⟶ value b x}
    (hθ : IsTransformation a b θ) :
    ∃ φ : F.Hom G, ∀ x, (P.iso x).hom ≫ θ x = F.vertical G (φ.app x) ≫ (Q.iso x).hom := by
  have hk : ∀ x, KeepsIndex ((P.iso x).hom ≫ θ x ≫ (Q.iso x).inv) := fun x =>
    .comp (P.index x) (.comp (hθ.index x) (.inv (Q.index x)))
  choose φ hφ using fun x => exists_eq_vertical (hk x)
  refine ⟨⟨φ, fun {x y} u j z => ?_⟩, fun x => by rw [← hφ]; simp⟩
  have h : F.map u ≫ F.vertical G (φ y) = F.vertical G (φ x) ≫ G.map u := by
    rw [← hφ, ← hφ, ← cancel_mono (Q.iso y).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Q.naturality,
      Iso.inv_hom_id_assoc]
    rw [← hθ.naturality, reassoc_of% P.naturality u]
  exact TypeProd.map_eq_of_eq h j fun i hi => z i ((Option.bind_fun_some _).symm.trans hi)

/-- Natural families of maps are transformations. -/
theorem isTransformation (P : F.Presents a) (Q : G.Presents b) (φ : F.Hom G) :
    IsTransformation a b fun x => (P.iso x).inv ≫ F.vertical G (φ.app x) ≫ (Q.iso x).hom where
  naturality {x y} u := by
    have h : F.map u ≫ F.vertical G (φ.app y) = F.vertical G (φ.app x) ≫ G.map u :=
      TypeProd.hom_ext (funext fun i => Option.bind_fun_some _) fun j z => φ.naturality u j _
    rw [← cancel_epi (P.iso x).hom, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      ← Q.naturality, ← reassoc_of% h, ← reassoc_of% P.naturality u, Iso.hom_inv_id_assoc]
  index x := .comp (.inv (P.index x)) (KeepsIndex.comp (fun i => ⟨i, rfl, rfl⟩) (Q.index x))

/-- The action of a composite is bijective when those of the factors are. -/
theorem bijective_comp_map {A B C : TypeProd} {f : A ⟶ B} {g : B ⟶ C}
    (hf : ∀ j, Function.Bijective (f.map j)) (hg : ∀ k, Function.Bijective (g.map k))
    (k : Fin C.card) : Function.Bijective ((f ≫ g).map k) := by
  refine ⟨fun z z' h => funext₂ fun i hi => ?_, fun w => ?_⟩
  · obtain ⟨j, hj, hjk⟩ := Option.bind_eq_some_iff.1 hi
    have h₁ := congrFun₂ ((hg k).1 h) j hjk
    exact congrFun₂ ((hf j).1 h₁) i hj
  · obtain ⟨y, rfl⟩ := (hg k).2 w
    choose z hz using fun j hj => (hf j).2 (y j hj)
    have key : ∀ i (hi : (f ≫ g).index i = some k), ∃ j, f.index i = some j ∧ g.index j = some k :=
      fun i hi => Option.bind_eq_some_iff.1 hi
    choose J hJ hJk using key
    refine ⟨fun i hi => z (J i hi) (hJk i hi) i (hJ i hi),
      congrArg (g.map k) (funext₂ fun j hj => ?_)⟩
    refine Eq.trans (congrArg (f.map j) (funext₂ fun i hi => ?_)) (hz j hj)
    have : ∀ j' (h' : f.index i = some j') (h'' : g.index j' = some k), j' = j →
        z j' h'' i h' = z j hj i hi := by
      rintro _ _ _ rfl
      rfl
    exact this _ _ _ (Option.some.inj ((hJ i _).symm.trans hi))

variable (F) in
/-- The action of coCartesian edges is bijective. -/
def IsStrong : Prop :=
  ∀ {x y : X _⦋0⦌} (u : Edge x y), IsCoCartesianEdge p u.edge → ∀ j, Function.Bijective (F.act u j)

/-- A map is symmetric monoidal when its families are strong. -/
theorem isStrong_iff (P : F.Presents a) (ha : a ≫ TypeProd.proj = p) :
    F.IsStrong ↔ IsSymMonFunctor p TypeProd.proj a := by
  have key : ∀ {x y : X _⦋0⦌} (u : Edge x y), (∀ j, Function.Bijective (F.act u j)) ↔
      IsCoCartesianEdge TypeProd.proj (a.app _ u.edge) := fun {x y} u => by
    rw [show a.app _ u.edge = ComposableArrows.mk₁ (along a u) from (mk₁_homEquiv (u.map a)).symm]
    refine Iff.trans ?_ (TypeProd.isCoCartesianEdge_mk₁_iff (along a u)).symm
    have h := P.naturality u
    constructor
    · intro hu
      rw [← Iso.inv_comp_eq] at h
      rw [← h]
      exact bijective_comp_map (TypeProd.bijective_map_of_isIso _)
        (bijective_comp_map hu (TypeProd.bijective_map_of_isIso _))
    · intro hu
      rw [← Iso.eq_comp_inv] at h
      change ∀ j, Function.Bijective ((F.map u).map j)
      rw [h]
      exact bijective_comp_map (bijective_comp_map (TypeProd.bijective_map_of_isIso _) hu)
        (TypeProd.bijective_map_of_isIso _)
  exact ⟨fun h => ⟨ha, fun e he => (key (Edge.mk e rfl rfl)).1 (h _ he)⟩,
    fun h x y u hu => (key u).2 (h.2 _ hu)⟩

/-- Elements over the targets of coCartesian edges that share out the members of their source come
from elements over the source. -/
theorem IsStrong.exists_act_eq {A : Family p} (hA : A.IsStrong) {x : X _⦋0⦌} {I : Type*}
    {c : I → X _⦋0⦌} (π : ∀ i, Edge x (c i)) (hπ : ∀ i, IsCoCartesianEdge p (π i).edge)
    (hex : ∀ w, ∃ i y, idx p (π i) w = some y)
    (huniq : ∀ w i i' y y', idx p (π i) w = some y → idx p (π i') w = some y' → i = i')
    (z : ∀ i y, A.mem (c i) y) :
    ∃ a : ∀ w, A.mem x w, ∀ i y, A.act (π i) y (fun w _ => a w) = z i y := by
  choose J y hy using hex
  choose s hs using fun i y => (hA (π i) (hπ i) y).2 (z i y)
  refine ⟨fun w => s (J w) (y w) w (hy w), fun i k => Eq.trans ?_ (hs i k)⟩
  refine congrArg (A.act (π i) k) (funext₂ fun w hw => ?_)
  have key : ∀ i' (h : i' = i) y' (hy' : idx p (π i') w = some y'), s i' y' w hy' = s i k w hw := by
    rintro _ rfl y' hy'
    obtain rfl := Option.some.inj (hy'.symm.trans hw)
    rfl
  exact key _ (huniq w _ _ _ _ (hy w) hw) _ _

variable (F G) in
theorem vertical_injective {x : X _⦋0⦌} {φ φ' : ∀ i, F.mem x i → G.mem x i}
    (h : F.vertical G φ = F.vertical G φ') : φ = φ' :=
  funext₂ fun i z => TypeProd.map_eq_of_eq h i fun _ hi => (Option.some.inj hi).symm ▸ z

variable (F) in
theorem toMap_comp_proj : F.toMap ≫ TypeProd.proj = p := by
  have : NFin.{1}.IsStrictSegal := inferInstanceAs (nerve FinPtd.{1}).IsStrictSegal
  refine hom_ext_of_app_one fun e => ?_
  let u : Edge _ _ := Edge.mk e rfl rfl
  refine (congrArg (TypeProd.proj.app _)
    (nerveLift_app_edge F.obj F.map F.map_id F.map_comp u)).trans
      ((nerveMap_app_mk₁ TypeProd.index (F.map u)).trans ?_)
  exact mk₁_homEquiv (E := FinPtd.{1}) (u.map p)

theorem exists_presents (ha : a ≫ TypeProd.proj = p) : ∃ F : Family p, Nonempty (F.Presents a) := by
  subst ha
  exact ⟨ofMap a, ⟨presentsOfMap a⟩⟩

variable {Y : SSet.{1}} {p' : Y ⟶ NFin.{1}} (j : X ⟶ Y)

theorem act_congr {x y : X _⦋0⦌} {u v : Edge x y} (h : u = v) (k : Fin (size p y))
    (z : ∀ i, idx p u i = some k → F.mem x i) :
    F.act u k z = F.act v k fun i hi => z i (h ▸ hi) := by
  subst h
  rfl

/-- The restriction of a family. -/
def restrict (T : Family p') : Family (j ≫ p') where
  mem x := T.mem (j.app _ x)
  act u := T.act (u.map j)
  act_id x k z := (act_congr (Edge.map_id x j) k z).trans (T.act_id _ k _)
  act_comp s := T.act_comp (s.map j)

/-- The restriction of a family is the family of the restricted map. -/
def Presents.restrict {T : Family p'} {t : Y ⟶ nerve TypeProd} (P : T.Presents t) :
    (T.restrict j).Presents (j ≫ t) where
  iso x := P.iso (j.app _ x)
  index x := P.index (j.app _ x)
  naturality u := P.naturality (u.map j)

end Family

variable {Y : SSet.{1}} {p' : Y ⟶ NFin.{1}} {j : X ⟶ Y}

/-- Composites of natural families of maps are composites of transformations. -/
theorem Family.comp_eq_iff {A : Family (j ≫ p')} {L T : Family p'} {a : X ⟶ nerve TypeProd}
    {l t : Y ⟶ nerve TypeProd} (P : A.Presents a) (Q : L.Presents l) (S : T.Presents t)
    (η : A.Hom (L.restrict j)) (ψ : L.Hom T) (φ : A.Hom (T.restrict j)) {x : X _⦋0⦌}
    {φ' : value a x ⟶ value (j ≫ t) x} (h : (P.iso x).hom ≫ φ' =
      A.vertical (T.restrict j) (φ.app x) ≫ (S.iso (j.app _ x)).hom) :
    ((P.iso x).inv ≫ A.vertical (L.restrict j) (η.app x) ≫ (Q.iso (j.app _ x)).hom) ≫
      (Q.iso (j.app _ x)).inv ≫ L.vertical T (ψ.app (j.app _ x)) ≫ (S.iso (j.app _ x)).hom = φ' ↔
        ∀ i z, ψ.app (j.app _ x) i (η.app x i z) = φ.app x i z :=
  (conj_eq_iff (P.iso x) (Q.iso (j.app _ x)) (S.iso (j.app _ x)) _ _ h).trans
    ⟨fun h i z => congrFun₂ (Family.vertical_injective A (T.restrict j)
        (φ := fun i z => ψ.app (j.app _ x) i (η.app x i z)) h) i z,
      fun h => congrArg (A.vertical (T.restrict j)) (funext₂ h)⟩

variable {R : (FunTensor p' TypeProd.proj : SSet.{1}) ⟶
    (FunTensor (j ≫ p') TypeProd.proj : SSet.{1})}

/-- **Free families give a left adjoint of restriction.**  A restriction of symmetric monoidal
functors with values in sets has a left adjoint when every strong family has a universal natural
family of maps to the restriction of a strong family. -/
theorem exists_adjunction_of_family (hR : R ≫ (FunTensor (j ≫ p') TypeProd.proj).ι =
      (FunTensor p' TypeProd.proj).ι ≫ (MonoidalClosed.pre j).app (nerve TypeProd))
    (hC : Quasicategory (FunTensor (j ≫ p') TypeProd.proj : SSet.{1}))
    (hD : Quasicategory (FunTensor p' TypeProd.proj : SSet.{1}))
    (h : ∀ A : Family (j ≫ p'), A.IsStrong → ∃ L : Family p', L.IsStrong ∧
      ∃ η : A.Hom (L.restrict j), ∀ T : Family p', T.IsStrong → ∀ φ : A.Hom (T.restrict j),
        ∃! ψ : L.Hom T, ∀ x i z, ψ.app (j.app _ x) i (η.app x i z) = φ.app x i z) :
    ∃ G : (FunTensor (j ≫ p') TypeProd.proj : SSet.{1}) ⟶ (FunTensor p' TypeProd.proj : SSet.{1}),
      Nonempty (InfinityCat.Adjunction (C := ⟨_, hC⟩) (D := ⟨_, hD⟩) (ObjectProperty.homMk G)
        (ObjectProperty.homMk R)) := by
  refine exists_adjunction hR hC hD fun a ha => ?_
  obtain ⟨A, ⟨P⟩⟩ := Family.exists_presents ha.1
  obtain ⟨L, hL, η, huniv⟩ := h A ((Family.isStrong_iff P ha.1).2 ha)
  have Q := L.presentsToMap
  refine ⟨L.toMap, (Family.isStrong_iff Q L.toMap_comp_proj).1 hL, _,
    Family.isTransformation P (Q.restrict j) η, fun t ht φ hφ => ?_⟩
  obtain ⟨T, ⟨S⟩⟩ := Family.exists_presents ht.1
  obtain ⟨φ', hφ'⟩ := Family.exists_hom P (S.restrict j) hφ
  obtain ⟨ψ, hψ, huniq⟩ := huniv T ((Family.isStrong_iff S ht.1).2 ht) φ'
  refine ⟨_, ⟨Family.isTransformation Q S ψ, fun x =>
    (Family.comp_eq_iff P Q S η ψ φ' (hφ' x)).2 (hψ x)⟩, ?_⟩
  rintro ψ₂ ⟨hψ₂, hψφ⟩
  obtain ⟨ψ', hψ'⟩ := Family.exists_hom Q S hψ₂
  have h₂ : ∀ y, ψ₂ y = (Q.iso y).inv ≫ L.vertical T (ψ'.app y) ≫ (S.iso y).hom := fun y => by
    rw [← hψ', Iso.inv_hom_id_assoc]
  obtain rfl := huniq ψ' fun x =>
    (Family.comp_eq_iff P Q S η ψ' φ' (hφ' x)).1 (h₂ (j.app _ x) ▸ hψφ x)
  exact funext h₂

/-- **The values of a left adjoint of restriction are free.**  Every symmetric monoidal functor with
values in sets has a universal natural family of maps to its value. -/
theorem exists_universal (hR : R ≫ (FunTensor (j ≫ p') TypeProd.proj).ι =
      (FunTensor p' TypeProd.proj).ι ≫ (MonoidalClosed.pre j).app (nerve TypeProd))
    {hC : Quasicategory (FunTensor (j ≫ p') TypeProd.proj : SSet.{1})}
    {hD : Quasicategory (FunTensor p' TypeProd.proj : SSet.{1})}
    {G : (FunTensor (j ≫ p') TypeProd.proj : SSet.{1}) ⟶ (FunTensor p' TypeProd.proj : SSet.{1})}
    (adj : InfinityCat.Adjunction (C := ⟨_, hC⟩) (D := ⟨_, hD⟩) (ObjectProperty.homMk G)
      (ObjectProperty.homMk R)) {a : (FunTensor (j ≫ p') TypeProd.proj : SSet.{1}) _⦋0⦌}
    {A : Family (j ≫ p')} (P : A.Presents (toMap a)) {L : Family p'}
    (Q : L.Presents (toMap (G.app _ a))) :
    ∃ η : A.Hom (L.restrict j), ∀ T : Family p', T.IsStrong → ∀ φ : A.Hom (T.restrict j),
      ∃! ψ : L.Hom T, ∀ x i z, ψ.app (j.app _ x) i (η.app x i z) = φ.app x i z := by
  obtain ⟨_, _, i, _⟩ := exists_mono p'
  obtain ⟨-, -, h⟩ := adj.isUnitTransformation
  obtain ⟨e, -, he⟩ := h a
  obtain ⟨θ, hθ, heθ⟩ := exists_hasComponents e rfl (toMap_restriction hR _)
  obtain ⟨η, hη⟩ := Family.exists_hom P (Q.restrict j) hθ
  refine ⟨η, fun T hT φ => ?_⟩
  have S := T.presentsToMap
  obtain ⟨w, hw⟩ := exists_toMap_eq ((Family.isStrong_iff S T.toMap_comp_proj).1 hT)
  obtain ⟨u, hu⟩ := exists_edge a (R.app _ w) rfl
    ((toMap_restriction hR w).trans (congrArg (j ≫ ·) hw))
    (Family.isTransformation P (S.restrict j) φ)
  obtain ⟨g, hg, huniq⟩ := SegalPart.existsUnique_of_isUniversalArrow i he w u
  have key : ∀ {g : Edge (G.app _ a) w} {ψ : L.Hom T}, HasComponents g (fun y =>
      (Q.iso y).inv ≫ L.vertical T (ψ.app y) ≫ (S.iso y).hom) →
        (Nonempty (Edge.CompStruct e (g.map R) u) ↔
          ∀ x i z, ψ.app (j.app _ x) i (η.app x i z) = φ.app x i z) := fun {g ψ} h => by
    refine (nonempty_compStruct_iff heθ (h.restriction hR) hu).trans (forall_congr' fun x => ?_)
    rw [← (Iso.inv_comp_eq _).2 (hη x).symm]
    exact Family.comp_eq_iff P Q S η ψ φ (Iso.hom_inv_id_assoc _ _)
  obtain ⟨θ', hθ', hgθ⟩ := exists_hasComponents g rfl hw
  obtain ⟨ψ, hψ⟩ := Family.exists_hom Q S hθ'
  obtain rfl : θ' = fun y => (Q.iso y).inv ≫ L.vertical T (ψ.app y) ≫ (S.iso y).hom :=
    funext fun y => ((Iso.inv_comp_eq _).2 (hψ y).symm).symm
  refine ⟨ψ, (key hgθ).1 hg, fun ψ₂ hψ₂ => ?_⟩
  obtain ⟨g₂, hg₂⟩ := exists_edge (G.app _ a) w rfl hw (Family.isTransformation Q S ψ₂)
  obtain rfl := huniq g₂ ((key hg₂).2 hψ₂)
  refine Family.Hom.ext (funext fun y => Family.vertical_injective L T ?_)
  have h := mk₁_injective ((hg₂.edge y).symm.trans (hgθ.edge y))
  rwa [cancel_epi, cancel_mono] at h

end FurtherTheory.SetHomology
