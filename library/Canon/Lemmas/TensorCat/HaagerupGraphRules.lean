/-
The fusion rules of a fusion category whose generator has the Haagerup graph.
-/
import Canon.Lemmas.Grothendieck.HaagerupTable
import Canon.Lemmas.Grothendieck.SimpleFamily
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.HaagerupRules
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.PrincipalGraph.Haagerup
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The Haagerup fusion rules from the dimensions of spaces of morphisms

Let `C` be a fusion category over an algebraically closed field with six simple objects, pairwise
non-isomorphic and representing all simple objects, labelled by the even vertices
`0, 2, 4, 6, 7, 9` of the first graph of the Haagerup pair, the one at the vertex `0` being the
unit object, and let `G` be an object such that `dim Hom(T v ⊗ G, T v')` is the number of common
neighbours of `v` and `v'`. In the application `C` is the even part of a Haagerup subfactor
`N ⊆ M`, the `T v` are the bimodules that label the even vertices of the principal graph, and
`G` is the bimodule `M`.

* `TensorCat.GrothendieckRing.isUnit_mk_of_isInvertible`: the class of an invertible object is
  a unit of the Grothendieck ring.
* `TensorCat.haagerup_rules_of_gram`: the fusion rules, for six objects indexed by `Fin 6` and
  the multiplicities `dim Hom(T j, T i ⊗ G)` given by `TensorCat.HaagerupTable.gram`.
* `TensorCat.hasHaagerupFusionRules_of_graph`: `C` has the Haagerup fusion rules, as soon as
  the object `α = T 6` satisfies `G ⊗ α ≅ G` if it is invertible and `α ⊗ G ≅ G ⊗ α` (the
  information of the second graph).
* `TensorCat.hasHaagerupFusionRules_fullSubcategory`: the same for a full monoidal subcategory,
  with all the hypotheses stated in the ambient category.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Module

universe w v u

section Unit

variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C] [MonoidalCategory C]

/-- The class of an invertible object is a unit of the Grothendieck ring. -/
theorem GrothendieckRing.isUnit_mk_of_isInvertible {X : C} (h : IsInvertible X) :
    IsUnit (mk X : GrothendieckRing C) := by
  obtain ⟨Y, p, hε, hη⟩ := h
  have h1 : (mk X : GrothendieckRing C) * mk Y = 1 := by
    rw [← mk_tensor, ← mk_unit (C := C)]
    exact (mk_eq_of_iso (asIso (η_ X Y))).symm
  have h2 : (mk Y : GrothendieckRing C) * mk X = 1 := by
    rw [← mk_tensor, ← mk_unit (C := C)]
    exact mk_eq_of_iso (asIso (ε_ X Y))
  exact ⟨⟨mk X, mk Y, h1, h2⟩, rfl⟩

end Unit

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

include k in
/-- **The Haagerup fusion rules from the multiplicities.** Let `C` be a fusion category over an
algebraically closed field with six simple objects `T 0 ≅ 𝟙, …, T 5`, pairwise non-isomorphic
and representing all simple objects, and an object `G` such that `dim Hom(T j, T i ⊗ G)` is the
number of common odd neighbours of the `i`-th and the `j`-th of the even vertices
`0, 2, 4, 6, 7, 9` of the first graph of the Haagerup pair. Suppose that `G ⊗ T 3 ≅ G` if `T 3`
is invertible and `T 3 ⊗ G ≅ G ⊗ T 3`. Then the classes `a = [T 3]` and `r = [T 1]` in the
Grothendieck ring satisfy `a ^ 3 = 1`, `a ≠ 1`, `r * a = a ^ 2 * r`,
`r ^ 2 = 1 + (1 + a + a ^ 2) * r` and `a * r ≠ r`, and the class of every simple object is one
of `1, a, a ^ 2, r, a * r, a ^ 2 * r`. -/
theorem haagerup_rules_of_gram (G : C) (T : Fin 6 → C) [∀ i, Simple (T i)]
    (hinj : ∀ i j, Nonempty (T i ≅ T j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ T i)) (h0 : Nonempty (T 0 ≅ 𝟙_ C))
    (hG : ∀ i j, finrank k (T j ⟶ T i ⊗ G) = HaagerupTable.gram i j)
    (hcomm : ∀ β : C, Nonempty (T 3 ⊗ β ≅ 𝟙_ C) → Nonempty (β ⊗ T 3 ≅ 𝟙_ C) →
      Nonempty (T 3 ⊗ G ≅ G ⊗ T 3) → Nonempty (G ⊗ T 3 ≅ G)) :
    (GrothendieckRing.mk (T 3) : GrothendieckRing C) ^ 3 = 1 ∧
      (GrothendieckRing.mk (T 3) : GrothendieckRing C) ≠ 1 ∧
      (GrothendieckRing.mk (T 1) : GrothendieckRing C) * GrothendieckRing.mk (T 3) =
        GrothendieckRing.mk (T 3) ^ 2 * GrothendieckRing.mk (T 1) ∧
      (GrothendieckRing.mk (T 1) : GrothendieckRing C) ^ 2 =
        1 + (1 + GrothendieckRing.mk (T 3) + GrothendieckRing.mk (T 3) ^ 2) *
          GrothendieckRing.mk (T 1) ∧
      (GrothendieckRing.mk (T 3) : GrothendieckRing C) * GrothendieckRing.mk (T 1) ≠
        GrothendieckRing.mk (T 1) ∧
      ∀ X : C, Simple X → (GrothendieckRing.mk X : GrothendieckRing C) ∈
        ({1, GrothendieckRing.mk (T 3), GrothendieckRing.mk (T 3) ^ 2, GrothendieckRing.mk (T 1),
          GrothendieckRing.mk (T 3) * GrothendieckRing.mk (T 1),
          GrothendieckRing.mk (T 3) ^ 2 * GrothendieckRing.mk (T 1)} :
            Set (GrothendieckRing C)) := by
  obtain ⟨χ, hχ⟩ := FrobeniusPerron.exists_ringHom_eq_FPdim k (C := C)
  have hinv : ∀ i, χ (GrothendieckRing.mk (T i)) = 1 → IsInvertible (T i) := fun i hi =>
    (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k (T i)).mpr ((hχ (T i)).symm.trans hi)
  have ht0 : (GrothendieckRing.mk (T 0) : GrothendieckRing C) = 1 := by
    obtain ⟨e⟩ := h0
    exact (GrothendieckRing.mk_eq_of_iso e).trans GrothendieckRing.mk_unit
  have hpos : ∀ i, 1 ≤ χ (GrothendieckRing.mk (T i)) := fun i => by
    rw [hχ]
    exact FrobeniusPerron.one_le_FPdim k (T i) (Simple.not_isZero (T i))
  have hg : ∀ i, (GrothendieckRing.mk (T i) : GrothendieckRing C) * GrothendieckRing.mk G =
      ∑ j, HaagerupTable.gram i j • GrothendieckRing.mk (T j) := fun i => by
    rw [← GrothendieckRing.mk_tensor,
      GrothendieckRing.mk_eq_sum_finrank_smul_of_family k T hinj hsurj]
    exact Finset.sum_congr rfl fun j _ => by rw [hG i j, natCast_zsmul]
  have hsimple : ∀ i j, χ (GrothendieckRing.mk (T j)) = 1 →
      ∃ l, (GrothendieckRing.mk (T i) : GrothendieckRing C) * GrothendieckRing.mk (T j) =
        GrothendieckRing.mk (T l) := fun i j hj => by
    have hs : Simple (T i ⊗ T j) := (hinv j hj).simple_tensor_right k (T i)
    obtain ⟨l, ⟨e⟩⟩ := hsurj _ hs
    exact ⟨l, by rw [← GrothendieckRing.mk_tensor]; exact GrothendieckRing.mk_eq_of_iso e⟩
  have hc : χ (GrothendieckRing.mk (T 3)) = 1 →
      (GrothendieckRing.mk (T 3) : GrothendieckRing C) * GrothendieckRing.mk G =
        GrothendieckRing.mk G * GrothendieckRing.mk (T 3) →
      (GrothendieckRing.mk G : GrothendieckRing C) * GrothendieckRing.mk (T 3) =
        GrothendieckRing.mk G := fun h3 h => by
    obtain ⟨Y, p, hε, hη⟩ := hinv 3 h3
    rw [← GrothendieckRing.mk_tensor, ← GrothendieckRing.mk_tensor] at h
    obtain ⟨e⟩ := hcomm Y ⟨(asIso (η_ (T 3) Y)).symm⟩ ⟨asIso (ε_ (T 3) Y)⟩
      (GrothendieckRing.nonempty_iso_of_mk_eq_of_isFusion k h)
    rw [← GrothendieckRing.mk_tensor]
    exact GrothendieckRing.mk_eq_of_iso e
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := HaagerupTable.rules_of_gram
    (fun i => (GrothendieckRing.mk (T i) : GrothendieckRing C)) (GrothendieckRing.mk G) χ
    (GrothendieckRing.linearIndependent_mk_of_family k T hinj) ht0 hpos hg
    (fun i hi => GrothendieckRing.isUnit_mk_of_isInvertible (hinv i hi)) hsimple hc
  refine ⟨r1, r2, r3, r4, r5, fun X hX => ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := hsurj X hX
  rw [GrothendieckRing.mk_eq_of_iso e]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases i
  · exact Or.inl ht0
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl r6))))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr r7))))
  · exact Or.inr (Or.inr (Or.inl r8))

/-- The even vertices of the first graph of the Haagerup pair, in increasing order. -/
private def evenVertex : Fin 6 → Fin 10 :=
  ![0, 2, 4, 6, 7, 9]

/-- The numbers of common neighbours of the even vertices of the first graph of the Haagerup
pair are the entries of `TensorCat.HaagerupTable.gram`. -/
private theorem sum_adj_evenVertex (i j : Fin 6) :
    ∑ w, PointedGraph.haagerup.adj (evenVertex i) w * PointedGraph.haagerup.adj (evenVertex j) w =
      HaagerupTable.gram i j := by
  fin_cases i <;> fin_cases j <;> decide

include k in
/-- **The Haagerup fusion rules from the graphs.** Let `C` be a fusion category over an
algebraically closed field and `T v`, for `v` among the even vertices `0, 2, 4, 6, 7, 9` of the
first graph of the Haagerup pair, simple objects of `C`, pairwise non-isomorphic and
representing all simple objects, with `T 0 ≅ 𝟙`. Let `G` be an object such that
`dim Hom(T v ⊗ G, T v')` is the number of common neighbours of `v` and `v'` in the graph, and
such that `G ⊗ T 6 ≅ G` if `T 6` is invertible and `T 6 ⊗ G ≅ G ⊗ T 6`. Then `C` has the
Haagerup fusion rules, with `α = T 6` and `ρ = T 2`. -/
theorem hasHaagerupFusionRules_of_graph (G : C) (T : Fin 10 → C)
    (hT : ∀ v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)), Simple (T v))
    (hinj : ∀ v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)),
      ∀ v' ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)), Nonempty (T v ≅ T v') → v = v')
    (hsurj : ∀ X : C, Simple X →
      ∃ v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)), Nonempty (X ≅ T v))
    (h0 : Nonempty (T 0 ≅ 𝟙_ C))
    (hG : ∀ v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)),
      ∀ v' ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)),
        finrank k (T v ⊗ G ⟶ T v') =
          ∑ w, PointedGraph.haagerup.adj v w * PointedGraph.haagerup.adj v' w)
    (hcomm : ∀ β : C, Nonempty (T 6 ⊗ β ≅ 𝟙_ C) → Nonempty (β ⊗ T 6 ≅ 𝟙_ C) →
      Nonempty (T 6 ⊗ G ≅ G ⊗ T 6) → Nonempty (G ⊗ T 6 ≅ G)) :
    HasHaagerupFusionRules C := by
  have hmem : ∀ i, evenVertex i ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)) := by decide
  have hsur : ∀ v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)), ∃ i, evenVertex i = v := by decide
  have hei : Function.Injective evenVertex := by decide
  have : ∀ i, Simple (T (evenVertex i)) := fun i => hT _ (hmem i)
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X hX f =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k X hX f
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := haagerup_rules_of_gram k G (fun i => T (evenVertex i))
    (fun i j h => hei (hinj _ (hmem i) _ (hmem j) h))
    (fun X hX => by
      obtain ⟨v, hv, e⟩ := hsurj X hX
      obtain ⟨i, rfl⟩ := hsur v hv
      exact ⟨i, e⟩)
    h0
    (fun i j => by
      rw [finrank_hom_symm_of_split k hsplit, hG _ (hmem i) _ (hmem j), sum_adj_evenVertex])
    hcomm
  exact ⟨T 6, T 2, hT 6 (by decide), hT 2 (by decide), r1, r2, r3, r4, r5, r6⟩

/-- **The Haagerup fusion rules of a full monoidal subcategory.** Let `P` be a class of objects
of a linear monoidal category `D` over an algebraically closed field, containing the unit and
closed under tensor products, whose full subcategory is a fusion category in which an object is
simple exactly when it is simple in `D`. Let `S v`, for `v` among the even vertices
`0, 2, 4, 6, 7, 9` of the first graph of the Haagerup pair, be simple objects of `D` in `P`,
pairwise non-isomorphic, representing all simple objects in `P`, with `S 0 ≅ 𝟙`. Let `G` be an
object in `P` such that `dim Hom(S v ⊗ G, S v')` is the number of common neighbours of `v` and
`v'`, and such that `G ⊗ S 6 ≅ G` if `S 6` has an inverse in `P` and `S 6 ⊗ G ≅ G ⊗ S 6`.
Then the full subcategory on `P` has the Haagerup fusion rules. -/
theorem hasHaagerupFusionRules_fullSubcategory {D : Type u} [Category.{v} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] (P : ObjectProperty D) [P.IsMonoidal]
    [IsFusion k P.FullSubcategory]
    (hsimple : ∀ X : P.FullSubcategory, Simple X ↔ Simple X.obj) (G : D) (hPG : P G)
    (S : Fin 10 → D) (hPS : ∀ v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)), P (S v))
    (hS : ∀ v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)), Simple (S v))
    (hinj : ∀ v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)),
      ∀ v' ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)), Nonempty (S v ≅ S v') → v = v')
    (hsurj : ∀ Y : D, P Y → Simple Y →
      ∃ v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)), Nonempty (Y ≅ S v))
    (h0 : Nonempty (S 0 ≅ 𝟙_ D))
    (hG : ∀ v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)),
      ∀ v' ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)),
        finrank k (S v ⊗ G ⟶ S v') =
          ∑ w, PointedGraph.haagerup.adj v w * PointedGraph.haagerup.adj v' w)
    (hcomm : ∀ β : D, P β → Nonempty (S 6 ⊗ β ≅ 𝟙_ D) → Nonempty (β ⊗ S 6 ≅ 𝟙_ D) →
      Nonempty (S 6 ⊗ G ≅ G ⊗ S 6) → Nonempty (G ⊗ S 6 ≅ G)) :
    HasHaagerupFusionRules P.FullSubcategory := by
  classical
  let T : Fin 10 → P.FullSubcategory := fun v =>
    if h : v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)) then ⟨S v, hPS v h⟩ else 𝟙_ _
  have hT : ∀ v (h : v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10))), T v = ⟨S v, hPS v h⟩ :=
    fun v h => dif_pos h
  refine hasHaagerupFusionRules_of_graph k (⟨G, hPG⟩ : P.FullSubcategory) T ?_ ?_ ?_ ?_ ?_ ?_
  · intro v hv
    rw [hT v hv]
    exact (hsimple _).mpr (hS v hv)
  · intro v hv v' hv' ⟨e⟩
    rw [hT v hv, hT v' hv'] at e
    exact hinj v hv v' hv' ⟨P.ι.mapIso e⟩
  · intro X hX
    obtain ⟨v, hv, ⟨e⟩⟩ := hsurj X.obj X.property ((hsimple X).mp hX)
    refine ⟨v, hv, ⟨?_⟩⟩
    rw [hT v hv]
    exact P.isoMk e
  · obtain ⟨e⟩ := h0
    rw [hT 0 (by decide)]
    exact ⟨P.isoMk e⟩
  · intro v hv v' hv'
    rw [hT v hv, hT v' hv', ← hG v hv v' hv']
    exact (InducedCategory.homLinearEquiv (R := k)).finrank_eq
  · rw [hT 6 (by decide)]
    intro β ⟨e1⟩ ⟨e2⟩ ⟨e3⟩
    obtain ⟨e⟩ := hcomm β.obj β.property ⟨P.ι.mapIso e1⟩ ⟨P.ι.mapIso e2⟩ ⟨P.ι.mapIso e3⟩
    exact ⟨P.isoMk e⟩

end TensorCat
