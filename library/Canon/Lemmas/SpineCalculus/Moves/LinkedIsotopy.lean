/-
Isotopies of linked triangulations.
-/
import Canon.Lemmas.SpineCalculus.Moves.CellMaps
import Canon.Lemmas.SpineCalculus.Moves.LinkedTriangulation
import Canon.SpineCalculus.HMoves

/-!
# Isotopies of linked triangulations

A homeomorphism of the space carries one linked triangulation to another when it maps every
tetrahedron onto one of the other, affinely in a renaming of the vertices, and link edges onto
link edges. It then carries the link and the free vertices along. Linked triangulations joined in
this way by the last stage of an ambient isotopy are isotopic; for H-triangulations this is
`SpineCalculus.IsIsotopic`.

## Main definitions

* `SpineCalculus.LinkedTriangulation.Carrying f X Y`: `f` carries `X` to `Y`.
* `SpineCalculus.LinkedTriangulation.IsIsotopicTo X Y`: an ambient isotopy carries `X` to `Y`.
-/

open TuraevViro
open scoped unitInterval

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M]

namespace LinkedTriangulation

/-- The homeomorphism `f` carries the linked triangulation `X` to `Y`: tetrahedra onto tetrahedra,
affinely for a renaming of the vertices, and edges of the link onto edges of the link. -/
structure Carrying (f : M ≃ₜ M) (X Y : LinkedTriangulation M) where
  /-- The tetrahedron onto which each is mapped. -/
  tet : X.tri.Tet ≃ Y.tri.Tet
  /-- The renaming of its vertices. -/
  vertex : X.tri.Tet → Equiv.Perm (Fin 4)
  map_eq : ∀ t x, f (X.tri.tetrahedronMap t (simplexPoint X.quasiRegular t x)) =
    Y.tri.tetrahedronMap (tet t) (simplexPoint Y.quasiRegular (tet t) (renamePoint (vertex t) x))
  link_iff : ∀ t a b, a ≠ b → (edgeOf Y.tri (tet t) (vertex t a) (vertex t b) ∈ Y.linkEdges ↔
    edgeOf X.tri t a b ∈ X.linkEdges)

namespace Carrying

variable {f g : M ≃ₜ M} {X Y Z : LinkedTriangulation M}

/-- The identity carries a linked triangulation to itself. -/
protected def refl (X : LinkedTriangulation M) : Carrying (Homeomorph.refl M) X X where
  tet := Equiv.refl _
  vertex _ := 1
  map_eq _ _ := rfl
  link_iff _ _ _ _ := Iff.rfl

/-- Composites of carrying homeomorphisms carry. -/
protected def trans (C : Carrying f X Y) (D : Carrying g Y Z) : Carrying (f.trans g) X Z where
  tet := C.tet.trans D.tet
  vertex t := D.vertex (C.tet t) * C.vertex t
  map_eq t x := (congrArg g (C.map_eq t x)).trans (D.map_eq _ _)
  link_iff t a b h := (D.link_iff _ _ _ ((C.vertex t).injective.ne h)).trans (C.link_iff t a b h)

/-- The inverse of a carrying homeomorphism carries back. -/
protected def symm (C : Carrying f X Y) : Carrying f.symm Y X where
  tet := C.tet.symm
  vertex t := (C.vertex (C.tet.symm t))⁻¹
  map_eq t x := by
    obtain ⟨t, rfl⟩ := C.tet.surjective t
    apply f.injective
    have h : ∀ u, u = t → ∀ (y : stdSimplex ℝ (Fin 4)),
        f (X.tri.tetrahedronMap u (simplexPoint X.quasiRegular u (renamePoint (C.vertex u)⁻¹ y))) =
          Y.tri.tetrahedronMap (C.tet t) (simplexPoint Y.quasiRegular (C.tet t) y) := by
      rintro u rfl y
      rw [C.map_eq, renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]
    rw [f.apply_symm_apply, h _ (C.tet.symm_apply_apply t)]
  link_iff t a b h := by
    obtain ⟨t, rfl⟩ := C.tet.surjective t
    rw [C.tet.symm_apply_apply]
    have := C.link_iff t _ _ ((C.vertex t)⁻¹.injective.ne h)
    simpa using this.symm

/-- A corner goes to the renamed corner. -/
theorem apply_cornerPoint (C : Carrying f X Y) (t : X.tri.Tet) (a : Fin 4) :
    f (cornerPoint X.quasiRegular t a) =
      cornerPoint Y.quasiRegular (C.tet t) (C.vertex t a) := by
  rw [cornerPoint, C.map_eq, renamePoint_vertex]
  rfl

/-- The link is carried into the link. -/
theorem image_carrier_subset (C : Carrying f X Y) : f '' X.carrier ⊆ Y.carrier := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨e, he, t, s, x, rfl, hx, rfl⟩ := Set.mem_iUnion₂.1 hp
  obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.1 s.2
  have hse : X.tri.edge t s = edgeOf X.tri t i j := by
    rw [edgeOf_eq hij]
    exact congrArg (X.tri.edge t) (Subtype.ext hs)
  have hY := (C.link_iff t i j hij).2 (hse ▸ he)
  rw [edgeOf_eq ((C.vertex t).injective.ne hij)] at hY
  refine Set.mem_biUnion hY ⟨C.tet t, _, _, rfl, fun c hc => ?_, (C.map_eq t ⟨x.1, x.2.1⟩).symm⟩
  refine hx _ fun h => hc ?_
  simp only [hs, Finset.mem_insert, Finset.mem_singleton, Equiv.symm_apply_eq] at h ⊢
  exact h

/-- The link is carried onto the link. -/
theorem image_carrier (C : Carrying f X Y) : f '' X.carrier = Y.carrier :=
  C.image_carrier_subset.antisymm fun p hp =>
    ⟨f.symm p, C.symm.image_carrier_subset ⟨p, hp, rfl⟩, f.apply_symm_apply p⟩

/-- A free vertex goes to a free vertex. -/
theorem isFree_apply (C : Carrying f X Y) {p : M} (hp : X.IsFree p) : Y.IsFree (f p) := by
  obtain ⟨⟨t, a, rfl⟩, h⟩ := hp
  refine ⟨⟨_, _, (C.apply_cornerPoint t a).symm⟩, fun e he hpe => ?_⟩
  obtain ⟨u, i, j, hij, rfl⟩ := exists_edgeOf_eq e
  obtain ⟨u, rfl⟩ := C.tet.surjective u
  obtain ⟨i, rfl⟩ := (C.vertex u).surjective i
  obtain ⟨j, rfl⟩ := (C.vertex u).surjective j
  have hij' : i ≠ j := fun h' => hij (congrArg _ h')
  refine h _ ((C.link_iff u i j hij').1 he) ?_
  rw [edgeEnds_edgeOf _ hij, Sym2.mem_iff, ← C.apply_cornerPoint, ← C.apply_cornerPoint] at hpe
  rw [edgeEnds_edgeOf _ hij', Sym2.mem_iff]
  exact hpe.imp (fun h' => f.injective h') fun h' => f.injective h'

/-- The free vertices correspond. -/
theorem isFree_apply_iff (C : Carrying f X Y) (p : M) : Y.IsFree (f p) ↔ X.IsFree p :=
  ⟨fun h => f.symm_apply_apply p ▸ C.symm.isFree_apply h, C.isFree_apply⟩

/-- Carried triangulations have the same level. -/
theorem level_eq (C : Carrying f X Y) : Y.level = X.level := by
  have h : {p | Y.IsFree p} = f '' {p | X.IsFree p} := by
    ext p
    rw [f.image_eq_preimage_symm, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      ← C.isFree_apply_iff, f.apply_symm_apply]
  rw [level, level, h, Set.ncard_image_of_injective _ f.injective]

end Carrying

/-- Linked triangulations are isotopic when the last stage of an ambient isotopy carries one to
the other. -/
def IsIsotopicTo (X Y : LinkedTriangulation M) : Prop :=
  ∃ h : I → M ≃ₜ M, Continuous (fun p : I × M => h p.1 p.2) ∧ h 0 = Homeomorph.refl M ∧
    Nonempty (Carrying (h 1) X Y)

variable {X Y Z : LinkedTriangulation M}

/-- A carrying by the identity is an isotopy. -/
theorem IsIsotopicTo.of_carrying (C : Carrying (Homeomorph.refl M) X Y) : X.IsIsotopicTo Y :=
  ⟨fun _ => Homeomorph.refl M, by simpa using continuous_snd, rfl, ⟨C⟩⟩

/-- Every linked triangulation is isotopic to itself. -/
theorem IsIsotopicTo.refl (X : LinkedTriangulation M) : X.IsIsotopicTo X :=
  .of_carrying (Carrying.refl X)

/-- Isotopy of linked triangulations is transitive. -/
theorem IsIsotopicTo.trans (h₁ : X.IsIsotopicTo Y) (h₂ : Y.IsIsotopicTo Z) :
    X.IsIsotopicTo Z := by
  obtain ⟨h, hc, h0, ⟨C⟩⟩ := h₁
  obtain ⟨k, kc, k0, ⟨D⟩⟩ := h₂
  refine ⟨fun t => (h t).trans (k t), kc.comp (continuous_fst.prodMk hc), ?_, ⟨C.trans D⟩⟩
  ext x
  simp [h0, k0]

/-- Isotopy of linked triangulations is symmetric. -/
theorem IsIsotopicTo.symm (h₁ : X.IsIsotopicTo Y) : Y.IsIsotopicTo X := by
  obtain ⟨h, hc, h0, ⟨C⟩⟩ := h₁
  have hlast : (h 1).symm.trans (h (unitInterval.symm 1)) = (h 1).symm := by
    ext x
    simp [h0]
  have D : Carrying ((h 1).symm.trans (h (unitInterval.symm 1))) Y X := by
    rw [hlast]
    exact C.symm
  refine ⟨fun t => (h 1).symm.trans (h (unitInterval.symm t)), ?_, ?_, ⟨D⟩⟩
  · exact hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((h 1).symm.continuous.comp continuous_snd))
  · ext x
    simp

/-- The links of isotopic linked triangulations are ambient isotopic. -/
theorem IsIsotopicTo.ambientIsotopic (h₁ : X.IsIsotopicTo Y) :
    Knot.AmbientIsotopic X.carrier Y.carrier := by
  obtain ⟨h, hc, h0, ⟨C⟩⟩ := h₁
  exact ⟨h, hc, h0, C.image_carrier⟩

/-- Isotopic linked triangulations have the same level. -/
theorem IsIsotopicTo.level_eq (h₁ : X.IsIsotopicTo Y) : Y.level = X.level := by
  obtain ⟨h, -, -, ⟨C⟩⟩ := h₁
  exact C.level_eq

/-- Isotopic linked triangulations without free vertices are isotopic H-triangulations. -/
theorem IsIsotopicTo.isIsotopic (h₁ : X.IsIsotopicTo Y) (hX : X.level = 0) (hY : Y.level = 0) :
    IsIsotopic (X.toHTriangulation hX) (Y.toHTriangulation hY) := by
  obtain ⟨h, hc, h0, ⟨C⟩⟩ := h₁
  refine ⟨h, C.tet, C.vertex, hc, h0, fun t p p' hp => ?_, fun (t : X.tri.Tet) s s' hs' => ?_⟩
  · refine (C.map_eq t ⟨p.1, p.2.1⟩).trans (congrArg (Y.tri.tetrahedronMap (C.tet t))
      (Subtype.ext (funext fun a => ?_)))
    change p.1 ((C.vertex t).symm a) = p'.1 a
    rw [← hp, Equiv.apply_symm_apply]
  · obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.1 s.2
    have h1 : edgeOf X.tri t i j = X.tri.edge t s := by
      rw [edgeOf_eq hij]
      exact congrArg (X.tri.edge t) (Subtype.ext hs.symm)
    have hij' := (C.vertex t).injective.ne hij
    have h2 : edgeOf Y.tri (C.tet t) (C.vertex t i) (C.vertex t j) = Y.tri.edge (C.tet t) s' := by
      rw [edgeOf_eq hij']
      refine congrArg (Y.tri.edge (C.tet t)) (Subtype.ext ?_)
      simp [hs', hs, Finset.image_insert]
    exact h1 ▸ h2 ▸ C.link_iff t i j hij

end LinkedTriangulation

end SpineCalculus
