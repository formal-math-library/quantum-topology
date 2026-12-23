/-
A second ideal triangulation of a surface, read in the universal cover and on the Farey set of
the first.
-/
import Canon.Lemmas.FareySet.OrderForced

/-!
# Transport of a lifted triangulation between two universal covers of one surface

Two ideal triangulations of one connected surface `S` each give a universal cover of `S` with
its group of deck transformations and its Farey set: `p : X → S` with `G` and `C` for the first
and `p' : X' → S` with `G'` and `C'` for the second.  The two covers are related by a
homeomorphism `Ψ : X ≃ₜ X'` over `S`, which induces an isomorphism `ρ : G ≃* G'` of the groups
and a bijection `φ : C ≃ C'` of the cusps (`Canon/Lemmas/QuantumTrace/Bridge/CoveringPart.lean`).

This file shows that, when `φ` preserves the cyclic order, the lift of the second triangulation
to `X'` becomes a lift of it to `X`, on the Farey set `C`: the labelling of the pairs of cusps,
the map of corners and the lifts of the faces are carried along `φ` and `Ψ`.  It also shows
that `φ` preserves the cyclic order as soon as it sends the corners of the second lifted
triangulation to counterclockwise triples.

## Main statements

* `FareySet.crosses_map_iff`: a bijection that preserves the cyclic order preserves crossing.
* `FareySet.IdealTriangulation.isCorner_map_iff`: the corners of the transported labelling.
* `FareySet.IdealTriangulation.IsLabelling.comp_equiv`: the transported labelling has the laws
  of a lifted triangulation.
* `FareySet.IdealTriangulation.IsCornerMap.comp_equiv`: the transported map of corners.
* `FareySet.IdealTriangulation.IsLabelling.sbtw_equiv_iff_of_forall_isCorner`: a bijection of
  the cusps whose inverse sends corners to counterclockwise triples preserves the cyclic order.
* `FareySet.IdealTriangulation.isLabelling`: the labelled pairs of an ideal triangulation on a
  Farey set have the laws of a labelling.
* `FareySet.HasFaceLifts.comp_homeomorph`: the transported lifts of the faces.
-/

open Filter Topology Surface

namespace FareySet

variable {C C' : Type*} [CircularOrder C] [CircularOrder C']

/-- A bijection of cyclically ordered sets that preserves the cyclic order preserves and
reflects the crossing of pairs. -/
theorem crosses_map_iff (φ : C ≃ C')
    (hord : ∀ a b c : C, sbtw (φ a) (φ b) (φ c) ↔ sbtw a b c) (s t : Sym2 C) :
    Crosses (Sym2.map φ s) (Sym2.map φ t) ↔ Crosses s t := by
  induction s using Sym2.ind with
  | _ a b =>
    induction t using Sym2.ind with
    | _ c d =>
      rw [Sym2.map_mk, Sym2.map_mk, crosses_iff, crosses_iff, hord, hord, hord, hord]

namespace IdealTriangulation

variable {G G' : Type*} [Group G] [Group G'] [MulAction G C] [MulAction G' C'] {ι : Type*}
  {label' : Sym2 C' → Option ι}

/-- The corners of a labelling carried along a bijection of the cusps that preserves the cyclic
order are the triples that go to corners. -/
theorem isCorner_map_iff (φ : C ≃ C')
    (hord : ∀ a b c : C, sbtw (φ a) (φ b) (φ c) ↔ sbtw a b c) {v x y : C} :
    IsCorner (fun s => label' (Sym2.map φ s)) v x y ↔ IsCorner label' (φ v) (φ x) (φ y) := by
  simp only [IsCorner, Sym2.map_mk, hord]

/-- **The transported labelling is a lifted triangulation.**  Let `label'` have the laws of the
lifted edges of an ideal triangulation, for the group `G'` and the Farey set `C'`, and let
`φ : C ≃ C'` preserve the cyclic order and intertwine the actions of `G` and `G'` through an
isomorphism `ρ`.  Then the labelling `s ↦ label' (φ s)` of the pairs of points of `C` has these
laws for the group `G`. -/
theorem IsLabelling.comp_equiv (hT' : IsLabelling G' label') (ρ : G ≃* G') (φ : C ≃ C')
    (hφρ : ∀ (g : G) (c : C), φ (g • c) = ρ g • φ c)
    (hord : ∀ a b c : C, sbtw (φ a) (φ b) (φ c) ↔ sbtw a b c) :
    IsLabelling G fun s => label' (Sym2.map φ s) := by
  have hmap : ∀ (g : G) (s : Sym2 C), Sym2.map φ (Sym2.map (fun x => g • x) s) =
      Sym2.map (fun x => ρ g • x) (Sym2.map φ s) := by
    intro g s
    rw [Sym2.map_map, Sym2.map_map]
    congr 1
    funext x
    exact hφρ g x
  have hinj : Function.Injective (Sym2.map φ) := Sym2.map.injective φ.injective
  refine ⟨fun g s => ?_, fun s t i hs ht => ?_, fun s hs => ?_, fun s t hs ht hc => ?_,
    fun s => ?_, fun s hs hl => ?_, ?_⟩
  · show label' (Sym2.map φ (Sym2.map (fun x => g • x) s)) = label' (Sym2.map φ s)
    rw [hmap, hT'.label_smul]
  · obtain ⟨g', hg'⟩ := hT'.exists_smul_eq _ _ i hs ht
    refine ⟨ρ.symm g', hinj ?_⟩
    rw [hmap, MulEquiv.apply_symm_apply]
    exact hg'
  · exact hT'.label_eq_none_of_isDiag _ (Sym2.IsDiag.map hs)
  · exact hT'.not_crosses _ _ hs ht ((crosses_map_iff φ hord s t).2 hc)
  · refine ((hT'.finite_crosses (Sym2.map φ s)).preimage hinj.injOn).subset ?_
    rintro t ⟨ht, hc⟩
    exact ⟨ht, (crosses_map_iff φ hord s t).2 hc⟩
  · have hs' : ¬ (Sym2.map φ s).IsDiag := fun h => hs ((Sym2.isDiag_map φ.injective).1 h)
    obtain ⟨t', ht', hc⟩ := hT'.exists_crosses _ hs' hl
    refine ⟨Sym2.map φ.symm t', ?_, ?_⟩
    · show (label' (Sym2.map φ (Sym2.map φ.symm t'))).isSome
      rw [Sym2.map_map]
      simpa using ht'
    · rw [← crosses_map_iff φ hord, Sym2.map_map]
      simpa using hc
  · obtain ⟨a, b, c, hab, hbc, hac⟩ := hT'.exists_three
    exact ⟨φ.symm a, φ.symm b, φ.symm c, fun h => hab (φ.symm.injective h),
      fun h => hbc (φ.symm.injective h), fun h => hac (φ.symm.injective h)⟩

variable {n : ℕ} {side : Fin n → Fin 3 → ι} {π' : C' × C' × C' → Fin n × Fin 3}

/-- **The transported map of corners.**  A map of the corners of `label'` onto the corners of
the triangles of a table, composed with a bijection of the cusps that preserves the cyclic
order and intertwines the actions of the two groups, is a map of corners for the transported
labelling. -/
theorem IsCornerMap.comp_equiv (hπ' : IsCornerMap G' label' side π') (ρ : G ≃* G')
    (φ : C ≃ C') (hφρ : ∀ (g : G) (c : C), φ (g • c) = ρ g • φ c)
    (hord : ∀ a b c : C, sbtw (φ a) (φ b) (φ c) ↔ sbtw a b c) :
    IsCornerMap G (fun s => label' (Sym2.map φ s)) side
      fun t => π' (φ t.1, φ t.2.1, φ t.2.2) := by
  refine ⟨fun v x y h => ?_, fun v x y h => ?_, fun c => ?_, fun v x y v' x' y' h h' => ?_⟩
  · exact hπ'.label_eq _ _ _ ((isCorner_map_iff φ hord).1 h)
  · exact hπ'.rotate _ _ _ ((isCorner_map_iff φ hord).1 h)
  · obtain ⟨v, x, y, h, hc⟩ := hπ'.surj c
    refine ⟨φ.symm v, φ.symm x, φ.symm y, (isCorner_map_iff φ hord).2 ?_, ?_⟩
    · simpa using h
    · simpa using hc
  · rw [hπ'.eq_iff _ _ _ _ _ _ ((isCorner_map_iff φ hord).1 h) ((isCorner_map_iff φ hord).1 h')]
    constructor
    · rintro ⟨g', hg'⟩
      refine ⟨ρ.symm g', ?_⟩
      have e1 : g' • φ v = φ v' := congrArg Prod.fst hg'
      have e2 : g' • φ x = φ x' := congrArg (fun t : C' × C' × C' => t.2.1) hg'
      have e3 : g' • φ y = φ y' := congrArg (fun t : C' × C' × C' => t.2.2) hg'
      have key : ∀ a a' : C, g' • φ a = φ a' → ρ.symm g' • a = a' := fun a a' e =>
        φ.injective (by rw [hφρ, MulEquiv.apply_symm_apply, e])
      exact Prod.ext (key v v' e1) (Prod.ext (key x x' e2) (key y y' e3))
    · rintro ⟨g, hg⟩
      refine ⟨ρ g, ?_⟩
      have e1 : g • v = v' := congrArg Prod.fst hg
      have e2 : g • x = x' := congrArg (fun t : C × C × C => t.2.1) hg
      have e3 : g • y = y' := congrArg (fun t : C × C × C => t.2.2) hg
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show ρ g • φ v = φ v'
        rw [← hφρ, e1]
      · show ρ g • φ x = φ x'
        rw [← hφρ, e2]
      · show ρ g • φ y = φ y'
        rw [← hφρ, e3]

/-- **The corners decide whether a bijection of the cusps preserves the cyclic order.**  Let
`label'` have the laws of the lifted edges of an ideal triangulation on the Farey set `C'`, and
let `φ : C ≃ C'` be a bijection whose inverse sends the three cusps of every corner of `label'`
to three points in counterclockwise order.  Then `φ` preserves and reflects the cyclic order. -/
theorem IsLabelling.sbtw_equiv_iff_of_forall_isCorner (hT' : IsLabelling G' label')
    (φ : C ≃ C')
    (h : ∀ v x y : C', IsCorner label' v x y → sbtw (φ.symm v) (φ.symm x) (φ.symm y))
    (a b c : C) : sbtw (φ a) (φ b) (φ c) ↔ sbtw a b c := by
  have key := hT'.sbtw_map_iff_of_forall_isCorner (h := φ.symm) h (a := φ a) (b := φ b)
    (c := φ c)
  simpa using key.symm

/-- The labelled pairs of cusps of an ideal triangulation on a Farey set have the laws of the
lifted edges of an ideal triangulation. -/
theorem isLabelling {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] [MulAction G X]
    [SimplyConnectedSpace X] {p : X → S} {cusp : C → Filter X}
    (T : IdealTriangulation G p cusp ι) : IsLabelling G T.label :=
  ⟨T.label_smul, T.exists_smul_eq, T.label_eq_none_of_isDiag, T.not_crosses, T.finite_crosses,
    T.exists_crosses, T.exists_three⟩

end IdealTriangulation

open IdealTriangulation

variable {ι : Type*} {label' : Sym2 C' → Option ι} {n : ℕ} {π' : C' × C' × C' → Fin n × Fin 3}
  {S X X' : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace X']
  {p : X → S} {p' : X' → S} {cusp : C → Filter X} {cusp' : C' → Filter X'}
  {T₀ : Surface.IdealTriangulation S (Fin n) ι}

/-- **The transported lifts of the faces.**  Let the faces of the lifted triangulation `label'`
be lifts of the faces of `T₀` through `p' : X' → S`, with their vertices at the cusps `cusp'`.
Let `Ψ : X ≃ₜ X'` be a homeomorphism over `S` that carries the neighbourhoods of the cusp `c`
to those of the cusp `φ c`, for a bijection `φ` of the cusps that preserves the cyclic order.
Then the faces of the transported labelling are lifts of the faces of `T₀` through `p`, with
their vertices at the cusps `cusp`. -/
theorem HasFaceLifts.comp_homeomorph (hL' : HasFaceLifts p' cusp' label' T₀ π') (Ψ : X ≃ₜ X')
    (φ : C ≃ C') (hΨ : ∀ z, p' (Ψ z) = p z) (hφ : ∀ c : C, map Ψ (cusp c) = cusp' (φ c))
    (hord : ∀ a b c : C, sbtw (φ a) (φ b) (φ c) ↔ sbtw a b c) :
    HasFaceLifts p cusp (fun s => label' (Sym2.map φ s)) T₀
      fun t => π' (φ t.1, φ t.2.1, φ t.2.2) := by
  intro v x y h
  obtain ⟨L, hLc, hLp, hLv, hLx, hLy⟩ := hL' _ _ _ ((isCorner_map_iff φ hord).1 h)
  have hback : ∀ c : C, Tendsto Ψ.symm (cusp' (φ c)) (cusp c) := by
    intro c
    rw [← hφ c, tendsto_map'_iff]
    have e : (Ψ.symm ∘ Ψ : X → X) = id := funext fun z => Ψ.symm_apply_apply z
    rw [e]
    exact tendsto_id
  refine ⟨fun z => Ψ.symm (L z), Ψ.symm.continuous.comp hLc, fun z => ?_,
    (hback v).comp hLv, (hback x).comp hLx, (hback y).comp hLy⟩
  rw [← hΨ, Homeomorph.apply_symm_apply]
  exact hLp z

end FareySet
