import Canon.Lemmas.CategoryTheory.Sites.CechSite
import Canon.Lemmas.Supplements.WebsterWilliamson.FiniteAtlas
import Canon.StatementNotions.WebsterWilliamson.SimplicialScheme

/-!
# The simplicial scheme of a quotient stack as a Čech nerve

The schemes of the lisse-étale site of a quotient stack `[X / G]` have maps to the quotient stack.
The lifts of these maps to `X` form a presheaf on the site. The schemes that are étale over the
simplicial scheme of the quotient stack are simplices of its Čech nerve.

## Main definitions

* `WebsterWilliamson.SimplicialEtale.mapSimplex`, `WebsterWilliamson.SimplicialEtale.faceSimplex`:
  the maps of the simplices of a simplicial scheme.
* `WebsterWilliamson.QuotientStack.atlasLifts S`: the presheaf of the lifts to `X`.
* `WebsterWilliamson.SimplicialEtale.cechFunctor S`: the functor from the schemes that are étale
  over the simplicial scheme to the simplices of the Čech nerve. It is full and faithful.

## Main results

* `WebsterWilliamson.SimplicialEtale.faceSimplex_cechSimplex`,
  `WebsterWilliamson.SimplicialEtale.homToCechSite`: the maps from simplices of the Čech nerve to
  schemes that are étale over the simplicial scheme.
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace WebsterWilliamson

namespace ActionCategory

variable {G X : Type*} [Group G] [MulAction G X] {n : ℕ}

/-- A chain of maps in the groupoid of an action: its objects are the images of a point under
elements of the group. -/
def chain (x : X) (t : Fin (n + 1) → G) : Fin (n + 1) ⥤ Grpd.of (ActionCategory G X) where
  obj j := ⟨(), t j • x⟩
  map {i j} _ := ⟨(t j * (t i)⁻¹ : G), by
    change (t j * (t i)⁻¹) • t i • x = t j • x
    simp [mul_smul]⟩
  map_id j := Subtype.ext (mul_inv_cancel (t j))
  map_comp {i j l} _ _ := Subtype.ext
    (by simp : t l * (t i)⁻¹ = (t l * (t j)⁻¹) * (t j * (t i)⁻¹))

section

variable (F : Fin (n + 1) ⥤ Grpd.of (ActionCategory G X)) (j : Fin (n + 1))

/-- The element of the group that takes the first object of a chain to the given one. -/
def chainMap : G := (F.map (homOfLE (Fin.zero_le j))).1

theorem chainMap_smul : chainMap F j • (F.obj 0).back = (F.obj j).back :=
  (F.map (homOfLE (Fin.zero_le j))).2

theorem chainMap_zero : chainMap F 0 = 1 := congrArg Subtype.val (F.map_id 0)

theorem map_eq_chainMap_mul_inv {i j : Fin (n + 1)} (f : i ⟶ j) :
    (F.map f).1 = (chainMap F j * (chainMap F i)⁻¹ : G) :=
  (eq_mul_inv_of_mul_eq (congrArg Subtype.val (F.map_comp (homOfLE (Fin.zero_le i)) f)).symm :
    (show G from (F.map f).1) = chainMap F j * (chainMap F i)⁻¹)

end

/-- A chain is determined by its first object and the elements of the group. -/
theorem chain_ext {F F' : Fin (n + 1) ⥤ Grpd.of (ActionCategory G X)}
    (h : (F.obj 0).back = (F'.obj 0).back) (h' : ∀ j, chainMap F j = chainMap F' j) : F = F' := by
  refine functor_ext (fun j ↦ ?_) fun {i j} f ↦ ?_
  · rw [← chainMap_smul, ← chainMap_smul F', h, h']
  · rw [map_eq_chainMap_mul_inv, map_eq_chainMap_mul_inv, h', h']

end ActionCategory

namespace SimplicialEtale

variable {k : Type} [Field k] {X : CommAlgCat.{0} k ⥤ SSet.{0}} {A B C : CommAlgCat.{0} k}
  {l m n : SimplexCategory}

/-- The map of the simplices of a simplicial scheme that a map of algebras induces. -/
def mapSimplex (f : A →ₐ[k] B) (x : (X.obj A).obj (op n)) : (X.obj B).obj (op n) :=
  (X.map (CommAlgCat.ofHom f)).app _ x

theorem mapSimplex_comp (f : A →ₐ[k] B) (g : B →ₐ[k] C) (x : (X.obj A).obj (op n)) :
    mapSimplex (g.comp f) x = mapSimplex g (mapSimplex f x) :=
  map_comp_app f g x

/-- The map of the simplices of a simplicial scheme that a simplicial map induces. -/
def faceSimplex (φ : m ⟶ n) (x : (X.obj A).obj (op n)) : (X.obj A).obj (op m) :=
  (X.obj A).map φ.op x

theorem faceSimplex_id (x : (X.obj A).obj (op n)) : faceSimplex (𝟙 n) x = x :=
  Functor.map_id_apply _ _ _

theorem faceSimplex_comp (φ : l ⟶ m) (ψ : m ⟶ n) (x : (X.obj A).obj (op n)) :
    faceSimplex (φ ≫ ψ) x = faceSimplex φ (faceSimplex ψ x) :=
  Functor.map_comp_apply (X.obj A) ψ.op φ.op x

theorem mapSimplex_faceSimplex (f : A →ₐ[k] B) (φ : m ⟶ n) (x : (X.obj A).obj (op n)) :
    mapSimplex f (faceSimplex φ x) = faceSimplex φ (mapSimplex f x) :=
  NatTrans.naturality_apply (X.map (CommAlgCat.ofHom f)) φ.op x

/-- The lifting property of a scheme that is étale over a simplicial scheme. -/
theorem existsUnique_of_isEtalePoint {x : (X.obj A).obj (op n)}
    (hx : IsEtalePoint (X := X ⋙ (evaluation _ _).obj (op n)) x) {I : Ideal B} (hI : I ^ 2 = ⊥)
    {y : (X.obj B).obj (op n)} {f : A →ₐ[k] B ⧸ I}
    (h : mapSimplex (B := .of k (B ⧸ I)) f x =
      mapSimplex (B := .of k (B ⧸ I)) (Ideal.Quotient.mkₐ k I) y) :
    ∃! f' : A →ₐ[k] B, (Ideal.Quotient.mkₐ k I).comp f' = f ∧ mapSimplex f' x = y :=
  hx B I hI y f h

/-- The lifting property makes a scheme étale over a simplicial scheme. -/
theorem isEtalePoint_of_existsUnique {x : (X.obj A).obj (op n)}
    (h : ∀ (B : CommAlgCat.{0} k) (I : Ideal B), I ^ 2 = ⊥ → ∀ (y : (X.obj B).obj (op n))
      (f : A →ₐ[k] B ⧸ I), mapSimplex (B := .of k (B ⧸ I)) f x =
        mapSimplex (B := .of k (B ⧸ I)) (Ideal.Quotient.mkₐ k I) y →
          ∃! f' : A →ₐ[k] B, (Ideal.Quotient.mkₐ k I).comp f' = f ∧ mapSimplex f' x = y) :
    IsEtalePoint (X := X ⋙ (evaluation _ _).obj (op n)) x :=
  h

theorem isEtalePoint_mapSimplex {x : (X.obj A).obj (op n)}
    (hx : IsEtalePoint (X := X ⋙ (evaluation _ _).obj (op n)) x) (f : A →ₐ[k] B)
    (hf : f.toRingHom.FormallyEtale) :
    IsEtalePoint (X := X ⋙ (evaluation _ _).obj (op n)) (mapSimplex f x) :=
  hx.map f hf

variable {p q : SimplicialEtale X}

/-- A map of schemes over a simplicial scheme is a map over a simplicial map. -/
theorem faceSimplex_simplex (f : p ⟶ q) :
    faceSimplex f.face p.simplex = mapSimplex f.algHom q.simplex :=
  f.map_simplex

/-- The map of schemes over a simplicial scheme that a map over a simplicial map gives. -/
@[simps]
def homMk (φ : q.degree ⟶ p.degree) (f : q.ring →ₐ[k] p.ring)
    (h : faceSimplex φ p.simplex = mapSimplex f q.simplex) : p ⟶ q :=
  ⟨φ, f, h⟩

variable (p)

/-- A scheme over one of the schemes over a simplicial scheme, in the same degree. -/
@[simps]
def restrict {A : CommAlgCat.{0} k} (i : p.ring →ₐ[k] A) (hA : Algebra.FiniteType k A)
    (hi : IsEtalePoint (X := X ⋙ (evaluation _ _).obj (op p.degree)) (mapSimplex i p.simplex)) :
    SimplicialEtale X :=
  ⟨p.degree, A, _, hA, hi⟩

/-- The map from a scheme in the same degree. -/
@[simps! face algHom]
def restrictMap {A : CommAlgCat.{0} k} (i : p.ring →ₐ[k] A) (hA : Algebra.FiniteType k A)
    (hi : IsEtalePoint (X := X ⋙ (evaluation _ _).obj (op p.degree)) (mapSimplex i p.simplex)) :
    p.restrict i hA hi ⟶ p :=
  homMk (𝟙 _) i (faceSimplex_id _)

end SimplicialEtale

namespace QuotientStack

open SimplicialEtale

section

variable {k : Type} [Field k] {S : QuotientStack k} {A B : CommAlgCat.{0} k}
  {n m : SimplexCategory}

variable (S A n) in
/-- The simplices of the simplicial scheme of a quotient stack, with values in an algebra. -/
abbrev Simplex : Type := (S.simplicialScheme.obj A).obj (op n)

variable (S A n) in
/-- The simplices of the simplicial scheme of a quotient stack are the chains of maps in the
groupoid of the action. -/
def simplexEquiv :
    S.Simplex A n ≃ (Fin (n.len + 1) ⥤ Grpd.of (ActionCategory (S.Group A) (S.Points A))) :=
  .refl _

section

variable (x : S.Simplex A n) (j : Fin (n.len + 1))

/-- The first vertex of a simplex of the simplicial scheme of a quotient stack. -/
def firstVertex : S.Points A := ((simplexEquiv S A n x).obj 0).back

/-- The element of the group that takes the first vertex of a simplex to the given one. -/
def simplexEdge : S.Group A := ActionCategory.chainMap (simplexEquiv S A n x) j

@[simp]
theorem simplexEdge_zero : simplexEdge x 0 = 1 :=
  ActionCategory.chainMap_zero _

theorem firstVertex_mapSimplex (f : A →ₐ[k] B) :
    firstVertex (mapSimplex f x) = mapPoint f (firstVertex x) := rfl

theorem simplexEdge_mapSimplex (f : A →ₐ[k] B) :
    simplexEdge (mapSimplex f x) j = mapGroup f (simplexEdge x j) := rfl

end

/-- A simplex is determined by its first vertex and the elements of the group. -/
theorem simplex_ext {x y : S.Simplex A n} (h : firstVertex x = firstVertex y)
    (h' : ∀ j, simplexEdge x j = simplexEdge y j) : x = y :=
  (simplexEquiv S A n).injective (ActionCategory.chain_ext h h')

/-- A simplex of the simplicial scheme of a quotient stack: its vertices are the images of a point
of the space under elements of the group. -/
def orbitSimplex (x : S.Points A) (t : Fin (n.len + 1) → S.Group A) : S.Simplex A n :=
  (simplexEquiv S A n).symm (ActionCategory.chain x t)

theorem faceSimplex_orbitSimplex (φ : m ⟶ n) (x : S.Points A) (t : Fin (n.len + 1) → S.Group A) :
    faceSimplex φ (orbitSimplex x t) = orbitSimplex x (t ∘ φ.toOrderHom) := rfl

theorem mapSimplex_orbitSimplex (f : A →ₐ[k] B) (x : S.Points A)
    (t : Fin (n.len + 1) → S.Group A) :
    mapSimplex f (orbitSimplex x t) = orbitSimplex (mapPoint f x) fun j ↦ mapGroup f (t j) :=
  simplex_ext (mapPoint_smul f (t 0) x) fun j ↦ by
    refine (map_mul (mapGroup f) (t j) (t 0)⁻¹).trans ?_
    rw [map_inv]
    rfl

/-- The simplices with a given orbit. -/
theorem orbitSimplex_eq_iff {x : S.Points A} {t : Fin (n.len + 1) → S.Group A}
    {y : S.Simplex A n} : orbitSimplex x t = y ↔
      t 0 • x = firstVertex y ∧ ∀ j, simplexEdge y j * t 0 = t j := by
  refine ⟨?_, fun h ↦ simplex_ext h.1 fun j ↦ mul_inv_eq_of_eq_mul (h.2 j).symm⟩
  rintro rfl
  exact ⟨rfl, fun j ↦ inv_mul_cancel_right (t j) (t 0)⟩

end

variable {k : Type} [Field k] (S : QuotientStack k)

/-- The lifts of the maps from the schemes of the lisse-étale site to the space `X`. Such a lift is
an element of the group, as the maps to the quotient stack come from maps to the space. -/
def atlasLifts : (LisseEtale S k)ᵒᵖ ⥤ Type where
  obj p := S.Group p.unop.ring
  map u := ↾fun s ↦ mapGroup u.unop.algHom s * u.unop.translation
  map_id p := by
    ext s
    change mapGroup (AlgHom.id k _) s * 1 = s
    rw [mapGroup_id, mul_one]
  map_comp u v := by
    ext s
    change mapGroup (v.unop.algHom.comp u.unop.algHom) s *
      (mapGroup v.unop.algHom u.unop.translation * v.unop.translation) =
        mapGroup v.unop.algHom (mapGroup u.unop.algHom s * u.unop.translation) * v.unop.translation
    rw [mapGroup_comp, map_mul, mul_assoc]

instance (p : (LisseEtale S k)ᵒᵖ) : Nonempty (S.atlasLifts.obj p) :=
  inferInstanceAs (Nonempty (S.Group p.unop.ring))

variable {S}

/-- The lifting property of a scheme that is étale over the simplicial scheme, for the map to the
quotient stack. -/
theorem exists_lift_firstVertex [S.IsAlgebraic] {A B : CommAlgCat.{0} k} {n : SimplexCategory}
    {x : S.Simplex A n}
    (hx : IsEtalePoint (X := S.simplicialScheme ⋙ (evaluation _ _).obj (op n)) x) {I : Ideal B}
    (hI : I ^ 2 = ⊥) {y : S.Points B} {f : A →ₐ[k] B ⧸ I} {g : S.Group (B ⧸ I)}
    (h : g • mapPoint f (firstVertex x) = mapPoint (Ideal.Quotient.mkₐ k I) y) :
    ∃ (f' : A →ₐ[k] B) (g' : S.Group B), (Ideal.Quotient.mkₐ k I).comp f' = f ∧
      mapGroup (Ideal.Quotient.mkₐ k I) g' = g ∧ g' • mapPoint f' (firstVertex x) = y := by
  have hG := Supplements.WebsterWilliamson.surjective_mapGroup (S := S) hI
  obtain ⟨g, rfl⟩ := hG g
  choose s hs using fun j ↦ hG (mapGroup f (simplexEdge x j))
  have hs₀ : mapGroup (Ideal.Quotient.mkₐ k I) (s 0) = 1 := by
    rw [hs, simplexEdge_zero, map_one]
  have hz : mapSimplex (B := .of k (B ⧸ I)) f x = mapSimplex (B := .of k (B ⧸ I))
      (Ideal.Quotient.mkₐ k I) (orbitSimplex y fun j ↦ s j * g⁻¹) := by
    refine ((mapSimplex_orbitSimplex _ _ _).trans (orbitSimplex_eq_iff.2 ⟨?_, fun j ↦ ?_⟩)).symm
    · rw [firstVertex_mapSimplex, map_mul, map_inv, hs₀, one_mul, ← h, inv_smul_smul]
    · rw [simplexEdge_mapSimplex, ← hs, map_mul, map_mul, hs₀, one_mul]
  obtain ⟨f', ⟨h₁, h₂⟩, -⟩ := existsUnique_of_isEtalePoint hx hI hz
  have h₃ : (s 0 * g⁻¹) • y = mapPoint f' (firstVertex x) :=
    (orbitSimplex_eq_iff.1 h₂.symm).1.trans (firstVertex_mapSimplex x f')
  exact ⟨f', g * (s 0)⁻¹, h₁, by rw [map_mul, map_inv, hs₀, inv_one, mul_one], by
    rw [← h₃, mul_smul, mul_smul, inv_smul_smul, smul_inv_smul]⟩

/-- A scheme that is étale over the simplicial scheme is smooth over the quotient stack. -/
theorem isSmooth_firstVertex [S.IsAlgebraic] {A : CommAlgCat.{0} k} {n : SimplexCategory}
    {x : S.Simplex A n}
    (hx : IsEtalePoint (X := S.simplicialScheme ⋙ (evaluation _ _).obj (op n)) x) :
    IsSmooth (firstVertex x) := fun B _ _ _ hI _ _ _ h ↦
  exists_lift_firstVertex (B := .of k B) hx hI h

/-- The simplex of the simplicial scheme that a simplex of the Čech nerve gives. -/
def cechSimplex (P : CechSite S.atlasLifts) : S.Simplex P.base.ring P.dim :=
  orbitSimplex P.base.point P.vertex

end QuotientStack

namespace SimplicialEtale

open QuotientStack

variable {k : Type} [Field k] {S : QuotientStack k} [S.IsAlgebraic]

section

variable (p : SimplicialEtale S.simplicialScheme)

/-- A scheme that is étale over the simplicial scheme, as a scheme over the quotient stack. -/
def toLisseEtale : LisseEtale S k :=
  ⟨⟨p.ring, Algebra.ofId k p.ring, firstVertex p.simplex⟩,
    RingHom.finiteType_algebraMap.2 p.finiteType, isSmooth_firstVertex p.isEtalePoint⟩

/-- A scheme that is étale over the simplicial scheme, as a simplex of the Čech nerve. -/
def toCechSite : CechSite S.atlasLifts := ⟨p.degree, toLisseEtale p, simplexEdge p.simplex⟩

theorem cechSimplex_toCechSite : cechSimplex (toCechSite p) = p.simplex :=
  have h := simplexEdge_zero p.simplex
  orbitSimplex_eq_iff.2 ⟨(congrArg (· • firstVertex p.simplex) h).trans (one_smul _ _),
    fun j ↦ (congrArg (simplexEdge p.simplex j * ·) h).trans (mul_one _)⟩

end

variable {p : SimplicialEtale S.simplicialScheme} {P : CechSite S.atlasLifts}

theorem translation_eq (g : P ⟶ toCechSite p) :
    g.base.translation = P.vertex (g.face.toOrderHom 0) := by
  have h : mapGroup g.base.algHom (simplexEdge p.simplex 0) = 1 :=
    (congrArg _ (simplexEdge_zero p.simplex)).trans (map_one _)
  exact (one_mul _).symm.trans ((congrArg (· * g.base.translation) h.symm).trans (g.map_vertex 0))

/-- A map from a simplex of the Čech nerve to a scheme that is étale over the simplicial scheme is
determined by the simplicial map and the map of functions. -/
theorem hom_toCechSite_ext {g g' : P ⟶ toCechSite p} (h : g.face = g'.face)
    (h' : g.base.algHom = g'.base.algHom) : g = g' :=
  CechSite.hom_ext h (LisseEtale.Hom.ext h' (by rw [translation_eq, translation_eq, h]))

/-- A map from a simplex of the Čech nerve to a scheme that is étale over the simplicial scheme is a
map over the simplicial scheme. -/
theorem faceSimplex_cechSimplex (g : P ⟶ toCechSite p) :
    faceSimplex g.face (cechSimplex P) = mapSimplex g.base.algHom p.simplex := by
  refine (faceSimplex_orbitSimplex _ _ _).trans (orbitSimplex_eq_iff.2 ⟨?_, fun j ↦ ?_⟩)
  · exact (congrArg (· • P.base.point) (translation_eq g).symm).trans
      (g.base.translation_smul.trans (firstVertex_mapSimplex p.simplex g.base.algHom).symm)
  · refine Eq.trans ?_ (g.map_vertex j)
    exact congrArg₂ (· * ·) (simplexEdge_mapSimplex _ _ _) (translation_eq g).symm

/-- A map over the simplicial scheme, as a map from a simplex of the Čech nerve. -/
def homToCechSite (φ : p.degree ⟶ P.dim) (f : p.ring →ₐ[k] P.base.ring)
    (h : faceSimplex φ (cechSimplex P) = mapSimplex f p.simplex) : P ⟶ toCechSite p :=
  have h' := orbitSimplex_eq_iff.1 ((faceSimplex_orbitSimplex _ _ _).symm.trans h)
  { face := φ
    base := .mk f (by ext) (P.vertex (φ.toOrderHom 0))
      (h'.1.trans (firstVertex_mapSimplex p.simplex f))
    map_vertex j := (congrArg (· * _) (simplexEdge_mapSimplex p.simplex j f).symm).trans (h'.2 j) }

variable (S) in
/-- The schemes that are étale over the simplicial scheme, as simplices of the Čech nerve. -/
@[simps obj]
def cechFunctor : SimplicialEtale S.simplicialScheme ⥤ CechSite S.atlasLifts where
  obj := toCechSite
  map {p _} f := homToCechSite (P := toCechSite p) f.face f.algHom
    ((congrArg _ (cechSimplex_toCechSite p)).trans (faceSimplex_simplex f))
  map_id _ := hom_toCechSite_ext rfl rfl
  map_comp _ _ := hom_toCechSite_ext rfl rfl

section

variable {q : SimplicialEtale S.simplicialScheme} (f : p ⟶ q)

@[simp]
theorem face_cechFunctor_map : ((cechFunctor S).map f).face = f.face := rfl

@[simp]
theorem algHom_cechFunctor_map : ((cechFunctor S).map f).base.algHom = f.algHom := rfl

end

instance : (cechFunctor S).Full where
  map_surjective {p _} g := ⟨homMk g.face g.base.algHom
    ((congrArg (faceSimplex g.face) (cechSimplex_toCechSite p).symm).trans
      (faceSimplex_cechSimplex g)),
    hom_toCechSite_ext (face_cechFunctor_map _) (algHom_cechFunctor_map _)⟩

instance : (cechFunctor S).Faithful where
  map_injective {_ _ f g} h := SimplicialEtale.Hom.ext
    (by rw [← face_cechFunctor_map, h, face_cechFunctor_map])
    (by rw [← algHom_cechFunctor_map, h, algHom_cechFunctor_map])

end SimplicialEtale

end WebsterWilliamson
