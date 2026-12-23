import Canon.Lemmas.Supergeometry.Line.CoreSpinor
import Canon.Lemmas.Supergeometry.Line.DiracOperator
import Canon.Lemmas.Supergeometry.Line.EmptyObject
import Canon.Lemmas.Supergeometry.Line.FamilyUnion

/-!
# Disjoint unions of families of super Euclidean lines

## Main definitions

* `Supermanifold.LineFamily.disjointUnion A B`: the disjoint union of two families, with the
  isometries `inl` and `inr` of these to it.

## Main results

* `Supermanifold.LineFamily.bijective_pullback`: its functions are the pairs of functions on the two
  families.
* `Supermanifold.LineFamily.mem_harmonicSpinors_disjointUnion_iff`: the same for harmonic spinors.
-/

open TopologicalSpace Set Topology

noncomputable section

namespace Supermanifold

section

variable {A M : Supermanifold.{0}} {a : Hom A M}

/-- A function is a multiple of another near a point if this holds after an open embedding. -/
theorem IsMultipleAt.of_pullback (ha : a.IsOpenEmbeddingOn ⊤) {U V : Opens M.space}
    {f : M.functions U} {g : M.functions V} {x : A.space} {r : ℝ}
    (h : IsMultipleAt (a.pullback U f) (a.pullback V g) x r) : IsMultipleAt f g (a x) r := by
  obtain ⟨O, hU, hV, hx, e⟩ := h
  let P : Opens M.space := ⟨a '' O, ha.isOpenEmbedding.isOpenMap _ O.2⟩
  have hPU : P ≤ U := image_subset_iff.2 hU
  have hPV : P ≤ V := image_subset_iff.2 hV
  have hP : Opens.comap a.toContinuousMap P ≤ O :=
    (preimage_image_eq _ ha.isOpenEmbedding.injective).subset
  refine ⟨P, hPU, hPV, ⟨x, hx, rfl⟩, (ha.bijective_pullback (image_subset_range _ _)).1 ?_⟩
  have e' := congrArg (A.restrict hP) e
  rw [map_smul, A.restrict_restrict, A.restrict_restrict] at e'
  rw [map_smul, a.pullback_restrict, a.pullback_restrict]
  exact e'

/-- An open embedding identifies the functions on the part of an open subset in its image with the
functions on the preimage. -/
theorem Hom.IsOpenEmbeddingOn.bijective_pullTo (ha : a.IsOpenEmbeddingOn ⊤) (U : Opens M.space) :
    Function.Bijective (a.pullTo (V := U ⊓ ⟨range a, ha.isOpenEmbedding.isOpen_range⟩)
      (W := Opens.comap a.toContinuousMap U) fun x hx => ⟨hx, x, rfl⟩) :=
  have e : Opens.comap a.toContinuousMap (U ⊓ ⟨range a, ha.isOpenEmbedding.isOpen_range⟩) =
      Opens.comap a.toContinuousMap U := Opens.ext (inter_eq_left.2 fun x _ => ⟨x, rfl⟩)
  (FurtherNotions.Superfamily.functionsEquiv A e).bijective.comp (ha.bijective_pullback fun _ h => h.2)

end

namespace LineFamily

variable {S : Supermanifold.{0}} (A B : LineFamily S)

/-- The isometry from the empty family. -/
def ofEmpty : Isometry (.id S) (emptyObject S).toLineFamily A :=
  ⟨default, Subsingleton.elim _ _, fun _ h => h.elim⟩

theorem exists_isUnion_ofEmpty : ∃ (M : LineFamily S) (a : Isometry (.id S) A M)
    (b : Isometry (.id S) B M), IsUnion a.map b.map A.ofEmpty.map B.ofEmpty.map :=
  exists_isUnion A.ofEmpty B.ofEmpty (fun x => isEmptyElim x) (fun x => isEmptyElim x) (by
    rw [range_eq_empty]
    exact isClosed_empty)

/-- The disjoint union of two families. -/
def disjointUnion : LineFamily S :=
  (A.exists_isUnion_ofEmpty B).choose

/-- The first family as a part of the disjoint union. -/
def inl : Isometry (.id S) A (A.disjointUnion B) :=
  (A.exists_isUnion_ofEmpty B).choose_spec.choose

/-- The second family as a part of the disjoint union. -/
def inr : Isometry (.id S) B (A.disjointUnion B) :=
  (A.exists_isUnion_ofEmpty B).choose_spec.choose_spec.choose

theorem isUnion_disjointUnion :
    IsUnion (A.inl B).map (A.inr B).map A.ofEmpty.map B.ofEmpty.map :=
  (A.exists_isUnion_ofEmpty B).choose_spec.choose_spec.choose_spec

variable {A B}

theorem disjoint_range : Disjoint (range (A.inl B).map) (range (A.inr B).map) :=
  disjoint_left.2 fun x hx hx' => by
    obtain ⟨w, -⟩ := (A.isUnion_disjointUnion B).inter_subset ⟨hx, hx'⟩
    exact isEmptyElim w

/-- The functions on an open subset of a disjoint union are the pairs of functions on the two
parts. -/
theorem bijective_pullback (U : Opens (A.disjointUnion B).total.space) :
    Function.Bijective fun s => ((A.inl B).map.pullback U s, (A.inr B).map.pullback U s) := by
  have h := A.isUnion_disjointUnion B
  let M := (A.disjointUnion B).total
  let V : Bool → Opens M.space := fun k => k.rec
    (U ⊓ ⟨range (A.inl B).map, h.left.isOpenEmbedding.isOpen_range⟩)
    (U ⊓ ⟨range (A.inr B).map, h.right.isOpenEmbedding.isOpen_range⟩)
  have hV k : V k ≤ U := by cases k <;> exact inf_le_left
  have hU x (hx : x ∈ U) : ∃ k, x ∈ V k := (h.cover.ge (mem_univ x)).elim
    (fun h => ⟨false, hx, h⟩) fun h => ⟨true, hx, h⟩
  have hd {k l} (hkl : k ≠ l) : Subsingleton (M.functions (V k ⊓ V l)) :=
    M.subsingleton_functions fun x hx => by
      have hx' : x ∈ range (A.inl B).map ∩ range (A.inr B).map := by
        cases k <;> cases l <;> first | exact (hkl rfl).elim | exact ⟨hx.1.2, hx.2.2⟩ |
          exact ⟨hx.2.2, hx.1.2⟩
      exact disjoint_left.1 disjoint_range hx'.1 hx'.2
  have ha (s : M.functions U) : (A.inl B).map.pullTo (V := V false)
      (W := Opens.comap (A.inl B).map.toContinuousMap U) (fun x hx => ⟨hx, x, rfl⟩)
        (M.restrict (hV false) s) = (A.inl B).map.pullback U s :=
    (congrArg (fun r : SuperCommAlgebra.Hom _ _ => r s)
      ((A.inl B).map.pullTo_comp_restrict _ (hV false))).trans (A.total.restrict_refl _ _)
  have hb (s : M.functions U) : (A.inr B).map.pullTo (V := V true)
      (W := Opens.comap (A.inr B).map.toContinuousMap U) (fun x hx => ⟨hx, x, rfl⟩)
        (M.restrict (hV true) s) = (A.inr B).map.pullback U s :=
    (congrArg (fun r : SuperCommAlgebra.Hom _ _ => r s)
      ((A.inr B).map.pullTo_comp_restrict _ (hV true))).trans (B.total.restrict_refl _ _)
  refine ⟨fun s t e => ?_, fun ⟨f, g⟩ => ?_⟩
  · refine (existsUnique_glue hV hU (fun k => M.restrict (hV k) t) fun k l => ?_).unique
      (fun k => ?_) fun k => rfl
    · rw [M.restrict_restrict, M.restrict_restrict]
    · cases k
      · exact (h.left.bijective_pullTo U).1 ((ha s).trans ((congrArg Prod.fst e).trans (ha t).symm))
      · exact (h.right.bijective_pullTo U).1 ((hb s).trans ((congrArg Prod.snd e).trans
          (hb t).symm))
  · obtain ⟨f, rfl⟩ := (h.left.bijective_pullTo U).2 f
    obtain ⟨g, rfl⟩ := (h.right.bijective_pullTo U).2 g
    obtain ⟨s, hs, -⟩ := existsUnique_glue hV hU (fun k => k.rec f g) fun k l => by
      by_cases hkl : k = l
      · subst hkl
        rfl
      · exact (hd hkl).elim _ _
    exact ⟨s, Prod.ext ((ha s).symm.trans (congrArg _ (hs false)))
      ((hb s).symm.trans (congrArg _ (hs true)))⟩

section

variable [Subsingleton S.space] (hS : S.oddDim = 0)

include hS

/-- The pullback of a harmonic spinor along an isometry is harmonic. -/
theorem Isometry.pullback_mem_harmonicSpinors {M : LineFamily S} (a : Isometry (.id S) A M)
    {U : Opens M.total.space} {f : M.total.functions U} (hf : f ∈ harmonicSpinors M U) :
    a.map.pullback U f ∈ harmonicSpinors A _ := mem_harmonicSpinors_of_exists hS fun x hx => by
  obtain ⟨e, he, hxe⟩ := A.exists_chart x
  obtain ⟨c, hc, hxc⟩ := M.exists_chart (a.map x)
  obtain ⟨r, hr⟩ := exists_isMultipleAt hS hf hc hxc hx
  obtain ⟨ε, -, hε⟩ := (a.isometricAt e he c hc x hxe hxc).exists_isMultipleAt hS
  exact ⟨e, he, hxe, r * ε, (hr.pullback a.map).trans hε⟩

/-- The harmonic spinors on an open subset of a disjoint union are the pairs of harmonic spinors on
the two parts. -/
theorem mem_harmonicSpinors_disjointUnion_iff {U : Opens (A.disjointUnion B).total.space}
    {f : (A.disjointUnion B).total.functions U} : f ∈ harmonicSpinors (A.disjointUnion B) U ↔
      (A.inl B).map.pullback U f ∈ harmonicSpinors A _ ∧
        (A.inr B).map.pullback U f ∈ harmonicSpinors B _ := by
  refine ⟨fun hf => ⟨(A.inl B).pullback_mem_harmonicSpinors hS hf,
    (A.inr B).pullback_mem_harmonicSpinors hS hf⟩,
      fun hf => mem_harmonicSpinors_of_exists hS fun x hx => ?_⟩
  have h := A.isUnion_disjointUnion B
  have key {A M : LineFamily S} {a : Isometry (.id S) A M} (ha : a.map.IsOpenEmbeddingOn ⊤)
      {U : Opens M.total.space} {f : M.total.functions U}
      (hf : a.map.pullback U f ∈ harmonicSpinors A _) (y : A.total.space) (hy : a.map y ∈ U) :
      ∃ c ∈ M.atlas, a.map y ∈ c.domain ∧ ∃ r, IsMultipleAt f c.coords.odd (a.map y) r := by
    obtain ⟨e, he, hye⟩ := A.exists_chart y
    obtain ⟨c, hc, hyc⟩ := M.exists_chart (a.map y)
    obtain ⟨r, hr⟩ := exists_isMultipleAt hS hf he hye hy
    obtain ⟨ε, -, hε⟩ := (a.isometricAt e he c hc y hye hyc).symm.exists_isMultipleAt hS
    exact ⟨c, hc, hyc, r * ε, (hr.trans hε).of_pullback ha⟩
  rcases h.cover.ge (mem_univ x) with ⟨y, rfl⟩ | ⟨y, rfl⟩
  exacts [key h.left hf.1 y hx, key h.right hf.2 y hx]

end

end LineFamily

end Supermanifold

end
