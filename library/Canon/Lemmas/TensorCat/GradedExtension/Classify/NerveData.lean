/-
Simplicial maps from the nerve of a category to the nerve of a class of bimodule categories.
-/
import Canon.Lemmas.TensorCat.Picard.Nerve.CastComposite
import Canon.Lemmas.TensorCat.Picard.Nerve.Classes
import Canon.TensorCat.Picard.BimodClass
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Maps out of the nerve of a category

The nerve of a class of bimodule categories is determined in dimensions up to four, so a
simplicial map to it from the nerve of a category is the same as objects on the morphisms,
composites on the commutative triangles and associativity isomorphisms on the chains of three
morphisms that satisfy the pentagon.

* `TensorCat.BimodClass.NerveData S J`: such data on the category `J`.
* `TensorCat.BimodClass.NerveData.comap`: the data pulled back along a functor.
* `TensorCat.BimodClass.NerveData.toMap`, `TensorCat.BimodClass.NerveData.ofMap`: the simplicial
  map of the data and the data of a simplicial map.
* `TensorCat.BimodClass.NerveData.toMap_ofMap`, `TensorCat.BimodClass.NerveData.ofMap_toMap`:
  maps and data correspond.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Opposite Simplicial

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u t v' u'

namespace BimodClass

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} {S : BimodClass.{w, v, u, t} k C}

theorem Simplex.ext' {ι : Type} [Preorder ι] {x y : S.Simplex ι}
    (he : ∀ i j p, x.edge i j p = y.edge i j p)
    (ht : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l), HEq (x.triangle p q) (y.triangle p q))
    (ha : ∀ {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m),
      HEq (x.tetrahedron p q r) (y.tetrahedron p q r)) : x = y := by
  obtain ⟨e, c, hc, a, hp⟩ := x
  obtain ⟨e', c', hc', a', hp'⟩ := y
  obtain rfl : e = e' := funext fun i => funext fun j => funext fun p => he i j p
  obtain rfl : @c = @c' := by
    funext i j l p q
    exact eq_of_heq (ht p q)
  obtain rfl : @a = @a' := by
    funext i j l m p q r
    exact eq_of_heq (ha p q r)
  rfl

section Transport

variable {A B D AB BD X A' B' D' AB' BD' X' : S.Obj}
  {cP : FinBimodCat.Composite (S.toBimod A) (S.toBimod B) (S.toBimod AB)}
  {cX : FinBimodCat.Composite (S.toBimod AB) (S.toBimod D) (S.toBimod X)}
  {cQ : FinBimodCat.Composite (S.toBimod B) (S.toBimod D) (S.toBimod BD)}
  {cY : FinBimodCat.Composite (S.toBimod A) (S.toBimod BD) (S.toBimod X)}
  {cP' : FinBimodCat.Composite (S.toBimod A') (S.toBimod B') (S.toBimod AB')}
  {cX' : FinBimodCat.Composite (S.toBimod AB') (S.toBimod D') (S.toBimod X')}
  {cQ' : FinBimodCat.Composite (S.toBimod B') (S.toBimod D') (S.toBimod BD')}
  {cY' : FinBimodCat.Composite (S.toBimod A') (S.toBimod BD') (S.toBimod X')}

theorem exists_assocIso_heq (h₁ : A = A') (h₂ : B = B') (h₃ : D = D') (h₁₂ : AB = AB')
    (h₂₃ : BD = BD') (hX : X = X') (hP : HEq cP cP') (hX' : HEq cX cX') (hQ : HEq cQ cQ')
    (hY : HEq cY cY') (a : AssocIso cP cX cQ cY) :
    ∃ a' : AssocIso cP' cX' cQ' cY', HEq a' a := by
  subst h₁ h₂ h₃ h₁₂ h₂₃ hX
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hX'
  obtain rfl := eq_of_heq hQ
  obtain rfl := eq_of_heq hY
  exact ⟨a, HEq.rfl⟩

end Transport

variable (S) in
/-- The pentagon of five associativity isomorphisms. -/
def PentagonHolds {M₁ M₂ M₃ M₄ P Q R L R' Z : S.Obj}
    {c₁ : FinBimodCat.Composite (S.toBimod M₁) (S.toBimod M₂) (S.toBimod P)}
    {c₂ : FinBimodCat.Composite (S.toBimod M₂) (S.toBimod M₃) (S.toBimod Q)}
    {c₃ : FinBimodCat.Composite (S.toBimod M₃) (S.toBimod M₄) (S.toBimod R)}
    {c₄ : FinBimodCat.Composite (S.toBimod P) (S.toBimod M₃) (S.toBimod L)}
    {c₅ : FinBimodCat.Composite (S.toBimod M₁) (S.toBimod Q) (S.toBimod L)}
    {c₆ : FinBimodCat.Composite (S.toBimod Q) (S.toBimod M₄) (S.toBimod R')}
    {c₇ : FinBimodCat.Composite (S.toBimod M₂) (S.toBimod R) (S.toBimod R')}
    {c₈ : FinBimodCat.Composite (S.toBimod L) (S.toBimod M₄) (S.toBimod Z)}
    {c₉ : FinBimodCat.Composite (S.toBimod P) (S.toBimod R) (S.toBimod Z)}
    {c₀ : FinBimodCat.Composite (S.toBimod M₁) (S.toBimod R') (S.toBimod Z)}
    (e₁ : AssocIso c₄ c₈ c₃ c₉) (e₂ : AssocIso c₁ c₉ c₇ c₀) (e₃ : AssocIso c₁ c₄ c₂ c₅)
    (e₄ : AssocIso c₅ c₈ c₆ c₀) (e₅ : AssocIso c₂ c₆ c₃ c₇) : Prop :=
  ∀ (a : (S.toBimod M₁).carrier) (b : (S.toBimod M₂).carrier) (c : (S.toBimod M₃).carrier)
      (d : (S.toBimod M₄).carrier),
    (e₁.iso ((c₁.functor.functor.obj a).obj b) c d).hom ≫
        (e₂.iso a b ((c₃.functor.functor.obj c).obj d)).hom =
      (c₈.functor.functor.map (e₃.iso a b c).hom).app d ≫
        (e₄.iso a ((c₂.functor.functor.obj b).obj c) d).hom ≫
          (c₀.functor.functor.obj a).map (e₅.iso b c d).hom

section Transport

variable {M₁ M₂ M₃ M₄ P Q R L R' Z M₁' M₂' M₃' M₄' P' Q' R₂ L' R₂' Z' : S.Obj}
  {c₁ : FinBimodCat.Composite (S.toBimod M₁) (S.toBimod M₂) (S.toBimod P)}
  {c₂ : FinBimodCat.Composite (S.toBimod M₂) (S.toBimod M₃) (S.toBimod Q)}
  {c₃ : FinBimodCat.Composite (S.toBimod M₃) (S.toBimod M₄) (S.toBimod R)}
  {c₄ : FinBimodCat.Composite (S.toBimod P) (S.toBimod M₃) (S.toBimod L)}
  {c₅ : FinBimodCat.Composite (S.toBimod M₁) (S.toBimod Q) (S.toBimod L)}
  {c₆ : FinBimodCat.Composite (S.toBimod Q) (S.toBimod M₄) (S.toBimod R')}
  {c₇ : FinBimodCat.Composite (S.toBimod M₂) (S.toBimod R) (S.toBimod R')}
  {c₈ : FinBimodCat.Composite (S.toBimod L) (S.toBimod M₄) (S.toBimod Z)}
  {c₉ : FinBimodCat.Composite (S.toBimod P) (S.toBimod R) (S.toBimod Z)}
  {c₀ : FinBimodCat.Composite (S.toBimod M₁) (S.toBimod R') (S.toBimod Z)}
  {d₁ : FinBimodCat.Composite (S.toBimod M₁') (S.toBimod M₂') (S.toBimod P')}
  {d₂ : FinBimodCat.Composite (S.toBimod M₂') (S.toBimod M₃') (S.toBimod Q')}
  {d₃ : FinBimodCat.Composite (S.toBimod M₃') (S.toBimod M₄') (S.toBimod R₂)}
  {d₄ : FinBimodCat.Composite (S.toBimod P') (S.toBimod M₃') (S.toBimod L')}
  {d₅ : FinBimodCat.Composite (S.toBimod M₁') (S.toBimod Q') (S.toBimod L')}
  {d₆ : FinBimodCat.Composite (S.toBimod Q') (S.toBimod M₄') (S.toBimod R₂')}
  {d₇ : FinBimodCat.Composite (S.toBimod M₂') (S.toBimod R₂) (S.toBimod R₂')}
  {d₈ : FinBimodCat.Composite (S.toBimod L') (S.toBimod M₄') (S.toBimod Z')}
  {d₉ : FinBimodCat.Composite (S.toBimod P') (S.toBimod R₂) (S.toBimod Z')}
  {d₀ : FinBimodCat.Composite (S.toBimod M₁') (S.toBimod R₂') (S.toBimod Z')}
  {e₁ : AssocIso c₄ c₈ c₃ c₉} {e₂ : AssocIso c₁ c₉ c₇ c₀} {e₃ : AssocIso c₁ c₄ c₂ c₅}
  {e₄ : AssocIso c₅ c₈ c₆ c₀} {e₅ : AssocIso c₂ c₆ c₃ c₇} {a₁ : AssocIso d₄ d₈ d₃ d₉}
  {a₂ : AssocIso d₁ d₉ d₇ d₀} {a₃ : AssocIso d₁ d₄ d₂ d₅} {a₄ : AssocIso d₅ d₈ d₆ d₀}
  {a₅ : AssocIso d₂ d₆ d₃ d₇}

theorem PentagonHolds.congr (he : S.PentagonHolds e₁ e₂ e₃ e₄ e₅) (hM₁ : M₁ = M₁')
    (hM₂ : M₂ = M₂') (hM₃ : M₃ = M₃') (hM₄ : M₄ = M₄') (hP : P = P') (hQ : Q = Q') (hR : R = R₂)
    (hL : L = L') (hR' : R' = R₂') (hZ : Z = Z') (k₁ : HEq c₁ d₁) (k₂ : HEq c₂ d₂)
    (k₃ : HEq c₃ d₃) (k₄ : HEq c₄ d₄) (k₅ : HEq c₅ d₅) (k₆ : HEq c₆ d₆) (k₇ : HEq c₇ d₇)
    (k₈ : HEq c₈ d₈) (k₉ : HEq c₉ d₉) (k₀ : HEq c₀ d₀) (l₁ : HEq e₁ a₁) (l₂ : HEq e₂ a₂)
    (l₃ : HEq e₃ a₃) (l₄ : HEq e₄ a₄) (l₅ : HEq e₅ a₅) : S.PentagonHolds a₁ a₂ a₃ a₄ a₅ := by
  subst hM₁ hM₂ hM₃ hM₄ hP hQ hR hL hR' hZ
  cases k₁; cases k₂; cases k₃; cases k₄; cases k₅; cases k₆; cases k₇; cases k₈; cases k₉
  cases k₀; cases l₁; cases l₂; cases l₃; cases l₄; cases l₅
  exact he

end Transport

variable (S) in
set_option linter.checkUnivs false in
/-- Objects of `S` on the morphisms of `J`, composites on the commutative triangles and
associativity isomorphisms on the chains of three morphisms, subject to the pentagon. -/
structure NerveData (J : Type u') [Category.{v'} J] where
  /-- The object on a morphism. -/
  obj {a b : J} (f : a ⟶ b) : S.Obj
  /-- The composite on a commutative triangle. -/
  comp {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h) :
    FinBimodCat.Composite (S.toBimod (obj f)) (S.toBimod (obj g)) (S.toBimod (obj h))
  /-- The composites are allowed ones. -/
  isComposite {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h) :
    S.IsComposite (comp p)
  /-- The associativity isomorphism on a chain of three morphisms. -/
  assoc {a b c d : J} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {fg : a ⟶ c} {gl : b ⟶ d} {m : a ⟶ d}
    (p : f ≫ g = fg) (q : g ≫ l = gl) (p' : fg ≫ l = m) (q' : f ≫ gl = m) :
    AssocIso (comp p) (comp p') (comp q) (comp q')
  /-- The pentagon holds. -/
  pentagon {a b c d e : J} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {n : d ⟶ e} {fg : a ⟶ c}
    {gl : b ⟶ d} {ln : c ⟶ e} {fgl : a ⟶ d} {gln : b ⟶ e} {m : a ⟶ e} (p₁ : f ≫ g = fg)
    (p₂ : g ≫ l = gl) (p₃ : l ≫ n = ln) (p₄ : fg ≫ l = fgl) (p₅ : f ≫ gl = fgl)
    (p₆ : gl ≫ n = gln) (p₇ : g ≫ ln = gln) (p₈ : fgl ≫ n = m) (p₉ : fg ≫ ln = m)
    (p₀ : f ≫ gln = m) :
    S.PentagonHolds (assoc p₄ p₃ p₈ p₉) (assoc p₁ p₇ p₉ p₀) (assoc p₁ p₂ p₄ p₅)
      (assoc p₅ p₆ p₈ p₀) (assoc p₂ p₃ p₆ p₇)

namespace NerveData

variable {J : Type u'} [Category.{v'} J] (D : S.NerveData J)

theorem map_comp {n : ℕ} (σ : ComposableArrows J n) {i j l : Fin (n + 1)} (p : i ≤ j)
    (q : j ≤ l) : σ.map (homOfLE p) ≫ σ.map (homOfLE q) = σ.map (homOfLE (p.trans q)) :=
  (σ.map_comp (homOfLE p) (homOfLE q)).symm

/-- The data pulled back along a functor. -/
def comap {I : Type*} [Category I] (F : I ⥤ J) : S.NerveData I where
  obj f := D.obj (F.map f)
  comp p := D.comp ((F.map_comp _ _).symm.trans (congrArg F.map p))
  isComposite _ := D.isComposite _
  assoc _ _ _ _ := D.assoc _ _ _ _
  pentagon _ _ _ _ _ _ _ _ _ _ := D.pentagon _ _ _ _ _ _ _ _ _ _

end NerveData

end BimodClass

namespace BimodClass.NerveData

section

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {S : BimodClass.{w, w, w + 1, t} k C} {J : Type u'} [Category.{v'} J] (D : S.NerveData J)

/-- The simplex of the data on a chain of morphisms. -/
def simplex {n : ℕ} (σ : ComposableArrows J n) : S.Simplex (Fin (n + 1)) where
  edge _ _ p := D.obj (σ.map (homOfLE p))
  triangle p q := D.comp (map_comp σ p q)
  triangle_isComposite _ _ := D.isComposite _
  exists_unit _ := S.exists_unit_of_composite _
  tetrahedron _ _ _ := D.assoc _ _ _ _
  pentagon _ _ _ _ a b c d := D.pentagon _ _ _ _ _ (map_comp σ _ _) (map_comp σ _ _) _ _ _ a b c d

end

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {J : Type} [Category.{w + 2} J]
  {S : BimodClass.{w, w, w + 1, w + 2} k C} (D : S.NerveData J)

/-- The simplicial map of the data. -/
def toMap : nerve J ⟶ S.sSet where
  app n := ↾fun σ => D.simplex σ
  naturality _ _ f := by
    ext σ
    rfl

variable (φ : nerve J ⟶ S.sSet)

private theorem eq_id_comp_id {a b : J} (f : a ⟶ b) : f = 𝟙 a ≫ f ≫ 𝟙 b := by simp

/-- The value of a simplicial map on a chain of morphisms. -/
abbrev value {n : ℕ} (σ : ComposableArrows J n) :
    S.Simplex (Fin (n + 1)) :=
  φ.app (op (SimplexCategory.mk n)) σ

theorem value_comp_monotone {m n : ℕ} (σ : ComposableArrows J n) (u : Fin (m + 1) →o Fin (n + 1)) :
    value φ (σ.whiskerLeft u.monotone.functor) = (value φ σ).pullback _ u :=
  ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.mkHom u).op) σ

/-- The object that a simplicial map puts on a morphism. -/
abbrev mapObj {a b : J} (f : a ⟶ b) : S.Obj :=
  (value φ (ComposableArrows.mk₁ f)).edge 0 1 (Fin.zero_le _)

theorem edge_eq {n : ℕ} (σ : ComposableArrows J n) {i j : Fin (n + 1)} (p : i ≤ j) :
    (value φ σ).edge i j p = mapObj φ (σ.map (homOfLE p)) := by
  let u : Fin 2 →o Fin (n + 1) :=
    ⟨![i, j], Fin.monotone_iff_le_succ.2 (Fin.forall_fin_one.2 p)⟩
  have h : σ.whiskerLeft u.monotone.functor = ComposableArrows.mk₁ (σ.map (homOfLE p)) :=
    ComposableArrows.ext₁ rfl rfl (eq_id_comp_id _)
  have h' := value_comp_monotone φ σ u
  rw [h] at h'
  exact (congrArg (fun x => x.edge 0 1 (Fin.zero_le _)) h').symm

theorem mk₂_le {n : ℕ} {i j l : Fin (n + 1)} (p : i ≤ j) (q : j ≤ l) :
    Monotone (![i, j, l] : Fin 3 → Fin (n + 1)) :=
  Fin.monotone_iff_le_succ.2 (Fin.forall_fin_two.2 ⟨p, q⟩)

theorem mk₃_le {n : ℕ} {i j l m : Fin (n + 1)} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    Monotone (![i, j, l, m] : Fin 4 → Fin (n + 1)) :=
  Fin.monotone_iff_le_succ.2 fun x => by fin_cases x <;> assumption

theorem triangle_heq {n : ℕ} (σ : ComposableArrows J n) {i j l : Fin (n + 1)} (p : i ≤ j)
    (q : j ≤ l) :
    HEq ((value φ σ).triangle p q)
      ((value φ (ComposableArrows.mk₂ (σ.map (homOfLE p)) (σ.map (homOfLE q)))).triangle
        (i := 0) (j := 1) (l := 2) (by decide) (by decide)) := by
  let u : Fin 3 →o Fin (n + 1) := ⟨![i, j, l], mk₂_le p q⟩
  have h : σ.whiskerLeft u.monotone.functor =
      ComposableArrows.mk₂ (σ.map (homOfLE p)) (σ.map (homOfLE q)) :=
    ComposableArrows.ext₂ rfl rfl rfl (eq_id_comp_id _) (eq_id_comp_id _)
  have h' := value_comp_monotone φ σ u
  rw [h] at h'
  exact (congr_arg_heq (fun x => x.triangle (i := (0 : Fin 3)) (j := 1) (l := 2) (by decide)
    (by decide)) h').symm

/-- The composite that a simplicial map puts on a commutative triangle. -/
def mapComp {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h) :
    FinBimodCat.Composite (S.toBimod (mapObj φ f))
      (S.toBimod (mapObj φ g))
      (S.toBimod (mapObj φ h)) :=
  castComposite (edge_eq φ _ _) (edge_eq φ _ _) ((edge_eq φ _ _).trans (congrArg (mapObj φ) p))
    ((value φ (ComposableArrows.mk₂ f g)).triangle (i := 0) (j := 1) (l := 2) (by decide)
      (by decide))

theorem mapComp_heq {n : ℕ} (σ : ComposableArrows J n) {i j l : Fin (n + 1)} (p : i ≤ j)
    (q : j ≤ l) : HEq ((value φ σ).triangle p q) (mapComp φ (map_comp σ p q)) :=
  (triangle_heq φ σ p q).trans (castComposite_heq _ _ _ _).symm

theorem tetrahedron_heq {n : ℕ} (σ : ComposableArrows J n) {i j l m : Fin (n + 1)} (p : i ≤ j)
    (q : j ≤ l) (r : l ≤ m) :
    HEq ((value φ σ).tetrahedron p q r)
      ((value φ (ComposableArrows.mk₃ (σ.map (homOfLE p)) (σ.map (homOfLE q))
        (σ.map (homOfLE r)))).tetrahedron (i := 0) (j := 1) (l := 2) (m := 3) (by decide)
          (by decide) (by decide)) := by
  let u : Fin 4 →o Fin (n + 1) := ⟨![i, j, l, m], mk₃_le p q r⟩
  have h : σ.whiskerLeft u.monotone.functor =
      ComposableArrows.mk₃ (σ.map (homOfLE p)) (σ.map (homOfLE q)) (σ.map (homOfLE r)) :=
    ComposableArrows.ext₃ rfl rfl rfl rfl (eq_id_comp_id _) (eq_id_comp_id _) (eq_id_comp_id _)
  have h' := value_comp_monotone φ σ u
  rw [h] at h'
  exact (congr_arg_heq (fun x => x.tetrahedron (i := (0 : Fin 4)) (j := 1) (l := 2) (m := 3)
    (by decide) (by decide) (by decide)) h').symm

theorem exists_mapAssoc {a b c d : J} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {fg : a ⟶ c}
    {gl : b ⟶ d} {m : a ⟶ d} (p : f ≫ g = fg) (q : g ≫ l = gl) (p' : fg ≫ l = m)
    (q' : f ≫ gl = m) :
    ∃ α : AssocIso (mapComp φ p) (mapComp φ p') (mapComp φ q) (mapComp φ q'),
      HEq α ((value φ (ComposableArrows.mk₃ f g l)).tetrahedron (i := 0) (j := 1) (l := 2) (m := 3)
          (by decide) (by decide) (by decide)) := by
  subst p q q'
  let σ := ComposableArrows.mk₃ f g l
  have e : ∀ {i j : Fin 4} (h : i ≤ j), (value φ σ).edge i j h = mapObj φ (σ.map (homOfLE h)) :=
    fun h => edge_eq φ σ h
  refine exists_assocIso_heq (e (i := 0) (j := 1) (by decide)) (e (i := 1) (j := 2) (by decide))
    (e (i := 2) (j := 3) (by decide)) (e (i := 0) (j := 2) (by decide))
    (e (i := 1) (j := 3) (by decide)) (e (i := 0) (j := 3) (by decide))
    (mapComp_heq φ σ (i := 0) (j := 1) (l := 2) (by decide) (by decide)) ?_
    (mapComp_heq φ σ (i := 1) (j := 2) (l := 3) (by decide) (by decide))
    (mapComp_heq φ σ (i := 0) (j := 1) (l := 3) (by decide) (by decide)) _
  exact mapComp_heq φ σ (i := 0) (j := 2) (l := 3) (by decide) (by decide)

/-- The associativity isomorphism that a simplicial map puts on a chain of three morphisms. -/
def mapAssoc {a b c d : J} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {fg : a ⟶ c}
    {gl : b ⟶ d} {m : a ⟶ d} (p : f ≫ g = fg) (q : g ≫ l = gl) (p' : fg ≫ l = m)
    (q' : f ≫ gl = m) : AssocIso (mapComp φ p) (mapComp φ p') (mapComp φ q) (mapComp φ q') :=
  (exists_mapAssoc φ p q p' q').choose

theorem mapAssoc_heq {n : ℕ} (σ : ComposableArrows J n) {i j l m : Fin (n + 1)} (p : i ≤ j)
    (q : j ≤ l) (r : l ≤ m) :
    HEq ((value φ σ).tetrahedron p q r)
      (mapAssoc φ (map_comp σ p q) (map_comp σ q r) (map_comp σ (p.trans q) r)
        (map_comp σ p (q.trans r))) :=
  (tetrahedron_heq φ σ p q r).trans (exists_mapAssoc φ _ _ _ _).choose_spec.symm

theorem mapAssoc_pentagon {a b c d e : J} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {n : d ⟶ e}
    {fg : a ⟶ c} {gl : b ⟶ d} {ln : c ⟶ e} {fgl : a ⟶ d} {gln : b ⟶ e} {m : a ⟶ e}
    (p₁ : f ≫ g = fg) (p₂ : g ≫ l = gl) (p₃ : l ≫ n = ln) (p₄ : fg ≫ l = fgl)
    (p₅ : f ≫ gl = fgl) (p₆ : gl ≫ n = gln) (p₇ : g ≫ ln = gln) (p₈ : fgl ≫ n = m)
    (p₉ : fg ≫ ln = m) (p₀ : f ≫ gln = m) :
    S.PentagonHolds (mapAssoc φ p₄ p₃ p₈ p₉) (mapAssoc φ p₁ p₇ p₉ p₀)
      (mapAssoc φ p₁ p₂ p₄ p₅) (mapAssoc φ p₅ p₆ p₈ p₀) (mapAssoc φ p₂ p₃ p₆ p₇) := by
  subst p₁ p₂ p₃ p₅ p₇ p₀
  let σ := ComposableArrows.mk₄ f g l n
  have e : ∀ {i j : Fin 5} (h : i ≤ j), (value φ σ).edge i j h = mapObj φ (σ.map (homOfLE h)) :=
    fun h => edge_eq φ σ h
  have c : ∀ {i j r : Fin 5} (h : i ≤ j) (h' : j ≤ r),
      HEq ((value φ σ).triangle h h') (mapComp φ (map_comp σ h h')) :=
    fun h h' => mapComp_heq φ σ h h'
  have t : ∀ {i j r s : Fin 5} (h : i ≤ j) (h' : j ≤ r) (h'' : r ≤ s),
      HEq ((value φ σ).tetrahedron h h' h'') (mapAssoc φ (map_comp σ h h') (map_comp σ h' h'')
        (map_comp σ (h.trans h') h'') (map_comp σ h (h'.trans h''))) :=
    fun h h' h'' => mapAssoc_heq φ σ h h' h''
  have h₀₁ : (0 : Fin 5) ≤ 1 := by decide
  have h₁₂ : (1 : Fin 5) ≤ 2 := by decide
  have h₂₃ : (2 : Fin 5) ≤ 3 := by decide
  have h₃₄ : (3 : Fin 5) ≤ 4 := by decide
  have h₀₂ := h₀₁.trans h₁₂
  have h₁₃ := h₁₂.trans h₂₃
  have h₂₄ := h₂₃.trans h₃₄
  exact PentagonHolds.congr ((value φ σ).pentagon h₀₁ h₁₂ h₂₃ h₃₄) (e h₀₁) (e h₁₂) (e h₂₃)
    (e h₃₄) (e h₀₂) (e h₁₃) (e h₂₄) (e (h₀₂.trans h₂₃)) (e (h₁₃.trans h₃₄))
    (e ((h₀₂.trans h₂₃).trans h₃₄)) (c h₀₁ h₁₂) (c h₁₂ h₂₃) (c h₂₃ h₃₄) (c h₀₂ h₂₃) (c h₀₁ h₁₃)
    (c h₁₃ h₃₄) (c h₁₂ h₂₄) (c (h₀₂.trans h₂₃) h₃₄) (c h₀₂ h₂₄) (c h₀₁ (h₁₃.trans h₃₄))
    (t h₀₂ h₂₃ h₃₄) (t h₀₁ h₁₂ h₂₄) (t h₀₁ h₁₂ h₂₃) (t h₀₁ h₁₃ h₃₄) (t h₁₂ h₂₃ h₃₄)

/-- The data of a simplicial map. -/
def ofMap : S.NerveData J where
  obj f := mapObj φ f
  comp p := mapComp φ p
  isComposite _ := isComposite_castComposite _ _ _ (Simplex.triangle_isComposite _ _ _)
  assoc p q p' q' := mapAssoc φ p q p' q'
  pentagon p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₀ := mapAssoc_pentagon φ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₀

theorem ext' {D D' : S.NerveData J} (ho : ∀ {a b : J} (f : a ⟶ b), D.obj f = D'.obj f)
    (hc : ∀ {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h),
      HEq (D.comp p) (D'.comp p))
    (ha : ∀ {a b c d : J} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {fg : a ⟶ c} {gl : b ⟶ d}
      {m : a ⟶ d} (p : f ≫ g = fg) (q : g ≫ l = gl) (p' : fg ≫ l = m) (q' : f ≫ gl = m),
      HEq (D.assoc p q p' q') (D'.assoc p q p' q')) : D = D' := by
  obtain ⟨o, c, hi, a, hp⟩ := D
  obtain ⟨o', c', hi', a', hp'⟩ := D'
  obtain rfl : @o = @o' := funext fun _ => funext fun _ => funext fun f => ho f
  obtain rfl : @c = @c' := by
    funext _ _ _ _ _ _ p
    exact eq_of_heq (hc p)
  obtain rfl : @a = @a' := by
    funext _ _ _ _ _ _ _ _ _ _ p q p' q'
    exact eq_of_heq (ha p q p' q')
  rfl

/-- The data of the map of given data are those data. -/
@[simp]
theorem ofMap_toMap : ofMap D.toMap = D := by
  refine ext' (fun f => rfl) ?_ ?_
  · intro a b c f g h p
    subst p
    exact (mapComp_heq D.toMap (ComposableArrows.mk₂ f g) (i := 0) (j := 1) (l := 2)
      (by decide) (by decide)).symm
  · intro a b c d f g l fg gl m p q p' q'
    subst p q q'
    exact (exists_mapAssoc D.toMap rfl rfl p' rfl).choose_spec

/-- A simplicial map is the map of its data. -/
@[simp]
theorem toMap_ofMap : (ofMap φ).toMap = φ := by
  ext ⟨⟨n⟩⟩ σ
  exact Simplex.ext' (fun i j p => (edge_eq φ σ p).symm) (fun p q => (mapComp_heq φ σ p q).symm)
    fun p q r => (mapAssoc_heq φ σ p q r).symm

end BimodClass.NerveData

end TensorCat

end
