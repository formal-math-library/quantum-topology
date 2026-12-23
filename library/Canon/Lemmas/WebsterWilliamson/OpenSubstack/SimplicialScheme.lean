import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.Sites
import Canon.StatementNotions.WebsterWilliamson.Restriction

/-!
# The simplicial scheme of an open substack

Let an algebraic group `G` act on a variety `X`, and let `U` be an open subspace of `X` that the
group preserves. Then the schemes `G ^ n × U` are open in the schemes `G ^ n × X`. So a sheaf on the
simplicial scheme `(G ^ n × X)_n` has a restriction to `(G ^ n × U)_n`.

## Main definitions

* `WebsterWilliamson.SimplicialEtale.openSimplex`: a simplex of the simplicial scheme of an open
  substack, as a simplex of that of the whole stack.
* `WebsterWilliamson.SimplicialEtale.openFunctor U`: the schemes that are étale over the simplicial
  scheme of an open substack, as étale schemes over that of the whole stack.

## Main results

* `WebsterWilliamson.SimplicialEtale.isEtaleFibration_openFunctor`
-/

open CategoryTheory Functor Opposite

noncomputable section

namespace WebsterWilliamson.SimplicialEtale

open QuotientStack

variable {k : Type} [Field k] {S : QuotientStack k} {U : OpenPart S} {A B : CommAlgCat.{0} k}
  {m n : SimplexCategory}

variable (U A) in
/-- The inclusion of the groupoid of an open substack. -/
def openGroupoid :
    Grpd.of (ActionCategory ((Weil.openSubstack U).Group A) ((Weil.openSubstack U).Points A)) ⥤
      Grpd.of (ActionCategory (S.Group A) (S.Points A)) where
  obj x := ⟨(), (show (Weil.openSubstack U).Points A from x.back).1⟩
  map g := ⟨g.1, congrArg Subtype.val g.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A simplex of the simplicial scheme of an open substack, as a simplex of that of the whole
stack. -/
def openSimplex (x : (Weil.openSubstack U).Simplex A n) : S.Simplex A n :=
  (simplexEquiv S A n).symm (simplexEquiv (Weil.openSubstack U) A n x ⋙ openGroupoid U A)

section

variable {x : (Weil.openSubstack U).Simplex A n}

theorem mapSimplex_openSimplex (f : A →ₐ[k] B) :
    mapSimplex f (openSimplex x) = openSimplex (mapSimplex f x) := rfl

theorem faceSimplex_openSimplex (φ : m ⟶ n) :
    faceSimplex φ (openSimplex x) = openSimplex (faceSimplex φ x) := rfl

end

theorem openSimplex_injective :
    Function.Injective (openSimplex : (Weil.openSubstack U).Simplex A n → S.Simplex A n) :=
  fun _ _ h ↦ simplex_ext (Subtype.ext (congrArg (firstVertex (S := S)) h)) fun j ↦
    congrArg (fun y : S.Simplex A n ↦ simplexEdge y j) h

/-- A simplex lies in the simplicial scheme of an open substack, if its first vertex lies in the
open subspace. -/
theorem exists_openSimplex_eq {y : S.Simplex A n} (h : firstVertex y ∈ U.1 A) :
    ∃ x : (Weil.openSubstack U).Simplex A n, openSimplex x = y := by
  have h₀ := simplexEdge_zero y
  refine ⟨orbitSimplex (S := Weil.openSubstack U) ⟨firstVertex y, h⟩
    fun j ↦ (simplexEdge y j : S.Group A), simplex_ext ?_ fun j ↦ ?_⟩
  · exact (congrArg (· • firstVertex y) h₀).trans (one_smul _ _)
  · exact (congrArg (fun t ↦ simplexEdge y j * t⁻¹) h₀).trans (by rw [inv_one, mul_one])

/-- A scheme is étale over the simplicial scheme of an open substack if and only if it is étale over
that of the whole stack. -/
theorem isEtalePoint_openSimplex_iff {x : (Weil.openSubstack U).Simplex A n} :
    IsEtalePoint (X := S.simplicialScheme ⋙ (evaluation _ _).obj (op n)) (openSimplex x) ↔
      IsEtalePoint (X := (Weil.openSubstack U).simplicialScheme ⋙ (evaluation _ _).obj (op n))
        x := by
  have key {B : CommAlgCat.{0} k} {I : Ideal B} {f : A →ₐ[k] B ⧸ I}
      {y : (Weil.openSubstack U).Simplex B n} :
      (∃! f' : A →ₐ[k] B, (Ideal.Quotient.mkₐ k I).comp f' = f ∧
        mapSimplex f' (openSimplex x) = openSimplex y) ↔
      ∃! f' : A →ₐ[k] B, (Ideal.Quotient.mkₐ k I).comp f' = f ∧ mapSimplex f' x = y :=
    existsUnique_congr fun f' ↦ and_congr_right' (by
      rw [mapSimplex_openSimplex, openSimplex_injective.eq_iff])
  refine ⟨fun hx ↦ isEtalePoint_of_existsUnique fun B I hI y f h ↦
    key.1 (existsUnique_of_isEtalePoint hx hI ?_),
    fun hx ↦ isEtalePoint_of_existsUnique fun B I hI y f h ↦ ?_⟩
  · rw [mapSimplex_openSimplex, mapSimplex_openSimplex, h]
  · have hy : firstVertex y ∈ U.1 B := OpenPart.of_quotient ⟨2, hI⟩ (by
      have h₁ := congrArg (firstVertex (S := S)) h
      rw [firstVertex_mapSimplex, firstVertex_mapSimplex] at h₁
      exact h₁ ▸ OpenPart.map f (firstVertex x).2)
    obtain ⟨y, rfl⟩ := exists_openSimplex_eq hy
    rw [mapSimplex_openSimplex, mapSimplex_openSimplex, openSimplex_injective.eq_iff] at h
    exact key.2 (existsUnique_of_isEtalePoint hx hI h)

theorem faceSimplex_openSimplex_eq_iff {x : (Weil.openSubstack U).Simplex B n}
    {y : (Weil.openSubstack U).Simplex A m} {φ : m ⟶ n} {f : A →ₐ[k] B} :
    faceSimplex φ (openSimplex x) = mapSimplex f (openSimplex y) ↔
      faceSimplex φ x = mapSimplex f y := by
  rw [faceSimplex_openSimplex, mapSimplex_openSimplex, openSimplex_injective.eq_iff]

variable (U) in
/-- The schemes that are étale over the simplicial scheme of an open substack, as étale schemes over
that of the whole stack. -/
def openFunctor : SimplicialEtale (Weil.openSubstack U).simplicialScheme ⥤
    SimplicialEtale S.simplicialScheme where
  obj p := ⟨p.degree, p.ring, openSimplex p.simplex, p.finiteType,
    isEtalePoint_openSimplex_iff.2 p.isEtalePoint⟩
  map f := homMk f.face f.algHom (faceSimplex_openSimplex_eq_iff.2 (faceSimplex_simplex f))

instance : (openFunctor U).Faithful where
  map_injective h := Hom.ext (congrArg Hom.face h :) (congrArg Hom.algHom h :)

instance : (openFunctor U).Full where
  map_surjective {p q} f := ⟨homMk (p := p) (q := q) f.face f.algHom
    (faceSimplex_openSimplex_eq_iff.1 (faceSimplex_simplex f)), rfl⟩

theorem firstVertex_faceSimplex (φ : m ⟶ n) (y : S.Simplex A n) :
    firstVertex (faceSimplex φ y) = simplexEdge y (φ.toOrderHom 0) • firstVertex y :=
  (ActionCategory.chainMap_smul (simplexEquiv S A n y) (φ.toOrderHom 0)).symm

/-- A scheme lies over the simplicial scheme of an open substack, if it has a map to such a
scheme. -/
theorem exists_openFunctor_obj_eq {q : SimplicialEtale S.simplicialScheme}
    {p : SimplicialEtale (Weil.openSubstack U).simplicialScheme} (f : q ⟶ (openFunctor U).obj p) :
    ∃ q', (openFunctor U).obj q' = q := by
  have h : firstVertex q.simplex ∈ U.1 q.ring := by
    refine ((U.1 q.ring).smul_mem_iff' (simplexEdge q.simplex (f.face.toOrderHom 0))).1 ?_
    rw [← firstVertex_faceSimplex, faceSimplex_simplex, firstVertex_mapSimplex]
    exact OpenPart.map f.algHom (firstVertex p.simplex).2
  obtain ⟨d, A, x, hA, hx⟩ := q
  obtain ⟨x, rfl⟩ := exists_openSimplex_eq (A := A) (n := d) h
  exact ⟨⟨d, A, x, hA, isEtalePoint_openSimplex_iff.1 hx⟩, rfl⟩

variable (U) in
/-- The étale morphisms to a scheme over the simplicial scheme of an open substack are the same as
those over the simplicial scheme of the whole stack. -/
theorem isEtaleFibration_openFunctor : IsEtaleFibration (openFunctor U) (etale _) (etale _) where
  map_mem hf := hf
  exists_lift b hb := by
    obtain ⟨q, rfl⟩ := exists_openFunctor_obj_eq b
    obtain ⟨f, rfl⟩ := (openFunctor U).map_surjective b
    exact ⟨q, f, Iso.refl _, hb, (Category.id_comp _).symm⟩
  exists_map h b _ g e := by
    obtain ⟨f, rfl⟩ := (openFunctor U).map_surjective g
    exact ⟨f, (openFunctor U).map_injective (((openFunctor U).map_comp f b).trans e), rfl⟩

instance : (openFunctor U).IsContinuous (topology _) (topology _) := by
  refine isContinuous_of_coverPreserving
    (compatiblePreservingOfDownwardsClosed _ _ fun {p q} f ↦ ?_) ⟨fun {p R} hR P ↦ ?_⟩
  · have h := exists_openFunctor_obj_eq f
    exact ⟨h.choose, eqToIso h.choose_spec⟩
  · obtain ⟨q, f, hf, hf', hP⟩ := hR P
    exact ⟨_, (openFunctor U).map f, ⟨q, f, 𝟙 _, hf, (Category.id_comp _).symm⟩, hf', hP⟩

instance : (openFunctor U).IsCocontinuous (topology _) (topology _) where
  cover_lift {p T} hT P := by
    obtain ⟨q, b, hb, hb', hP⟩ := hT P
    obtain ⟨q, rfl⟩ := exists_openFunctor_obj_eq b
    obtain ⟨f, rfl⟩ := (openFunctor U).map_surjective b
    exact ⟨q, f, hb, hb', hP⟩

end WebsterWilliamson.SimplicialEtale
