/-
Splittings with marked surface subgroups at their vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.FreeSplitting.Vertices
import Mathlib.Algebra.Group.End

/-!
# Piece trees and their correspondence

A piece tree is a splitting with free edges with one vertex chosen for each piece, for each colour
a subgroup with an invariant connected part of the tree, and in the group of each piece the groups
of its boundary components, each carried onto the stabiliser of its colour at a vertex of the part.
This is the algebra of a system of discs in a manifold: pieces, the images of the groups of the
boundary components, and the boundary components of the pieces.  An isomorphism carrying the
colours to conjugates pairs the pieces and their boundary components.

## Main definitions

* `LowDimensionalTopology.PieceTree`.
* `LowDimensionalTopology.PieceTree.Corresponds`: two marked subgroups correspond.

## Main results

* `LowDimensionalTopology.PieceTree.exists_correspondence`: the pairing.

This file contains lemmas and auxiliary definitions only.
-/

open MulAction SimpleGraph TreeAction

universe u

namespace LowDimensionalTopology

section Conj

variable {G : Type u} [Group G]

/-- Membership in a conjugate. -/
theorem mem_map_conj_iff {S : Subgroup G} {x y : G} :
    y ∈ S.map (MulAut.conj x).toMonoidHom ↔ x⁻¹ * y * x ∈ S := by
  refine Subgroup.mem_map_equiv.trans ?_
  rw [MulAut.conj_symm_apply]

/-- Membership in the stabiliser of a translate. -/
theorem mem_stabilizer_smul_iff {V : Type*} [MulAction G V] {g y : G} {v : V} :
    y ∈ stabilizer G (g • v) ↔ g⁻¹ * y * g ∈ stabilizer G v := by
  simp [mul_smul, inv_smul_eq_iff]

end Conj

/-- A splitting with free edges, marked by pieces, colours and boundary components. -/
structure PieceTree (G : Type u) [Group G] (ι : Type*) (J : ι → Type*) (κ : Type*) where
  /-- The vertices. -/
  Vertex : Type u
  /-- The group acts on them. -/
  [action : MulAction G Vertex]
  /-- The tree. -/
  graph : SimpleGraph Vertex
  /-- The group acts on it freely on the edges. -/
  isFreeOnEdges : IsFreeOnEdges G graph
  /-- The vertex of a piece. -/
  vertex : ι → Vertex
  /-- The group of a piece is not trivial. -/
  vertex_ne_bot : ∀ i, stabilizer G (vertex i) ≠ ⊥
  /-- The group of a piece is indecomposable. -/
  vertex_fixes : ∀ i, FixesVertexInTrees (stabilizer G (vertex i))
  /-- Every nontrivial stabiliser belongs to one piece. -/
  existsUnique_vertex : ∀ v : Vertex, stabilizer G v ≠ ⊥ → ∃! i, v ∈ orbit G (vertex i)
  /-- The colour of a boundary component. -/
  colour : ∀ i, J i → κ
  /-- The group of a boundary component. -/
  surf : ∀ i, J i → Subgroup G
  /-- The group of a colour. -/
  sub : κ → Subgroup G
  /-- The part of the tree of a colour. -/
  part : κ → Set Vertex
  /-- It is not empty. -/
  part_nonempty : ∀ b, (part b).Nonempty
  /-- It is connected. -/
  part_connected : ∀ b, (graph.induce (part b)).Preconnected
  /-- The group of the colour keeps it. -/
  part_invariant : ∀ b, ∀ h ∈ sub b, ∀ v ∈ part b, h • v ∈ part b
  /-- The element carrying a boundary component into the part of its colour. -/
  carry : ∀ i, J i → G
  /-- It carries the piece into the part. -/
  carry_mem : ∀ i j, carry i j • vertex i ∈ part (colour i j)
  /-- The stabiliser of the colour there is the carried group of the component. -/
  inf_stabilizer : ∀ i j, sub (colour i j) ⊓ stabilizer G (carry i j • vertex i) =
    (surf i j).map (MulAut.conj (carry i j)).toMonoidHom
  /-- The group of a component is not trivial. -/
  surf_ne_bot : ∀ i j, surf i j ≠ ⊥
  /-- The group of a component is indecomposable. -/
  surf_fixes : ∀ i j, FixesVertexInTrees (surf i j)
  /-- In a part every nontrivial stabiliser belongs to one component of the colour. -/
  part_cover : ∀ b, ∀ v ∈ part b, sub b ⊓ stabilizer G v ≠ ⊥ →
    ∃! p : Σ i, J i, colour p.1 p.2 = b ∧
      ∃ h ∈ sub b, v = h • carry p.1 p.2 • vertex p.1

namespace PieceTree

variable {G G' : Type u} [Group G] [Group G'] {ι ι' : Type*} {J : ι → Type*} {J' : ι' → Type*}
  {κ κ' : Type*} (A : PieceTree G ι J κ) (A' : PieceTree G' ι' J' κ')

instance instMulActionVertex : MulAction G A.Vertex := A.action

/-- A nontrivial stabiliser is indecomposable. -/
theorem fixesVertexInTrees_stabilizer (v : A.Vertex) (hv : stabilizer G v ≠ ⊥) :
    FixesVertexInTrees (stabilizer G v) := by
  obtain ⟨i, ⟨g, rfl⟩, -⟩ := A.existsUnique_vertex v hv
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact (A.vertex_fixes i).of_mulEquiv ((stabilizer G (A.vertex i)).equivMapOfInjective _
    (MulAut.conj g).injective)

/-- Translates of the vertices of pieces have nontrivial stabilisers. -/
theorem stabilizer_smul_ne_bot (g : G) (i : ι) : stabilizer G (g • A.vertex i) ≠ ⊥ := by
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact fun h => A.vertex_ne_bot i
    ((Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj g).injective).1 h)

/-- Vertices of pieces with equal stabilisers are equal. -/
theorem eq_of_stabilizer_eq {g g' : G} {i i' : ι}
    (h : stabilizer G (g • A.vertex i) = stabilizer G (g' • A.vertex i')) :
    g • A.vertex i = g' • A.vertex i' ∧ i = i' := by
  have e := eq_of_le_stabilizer A.isFreeOnEdges (A.stabilizer_smul_ne_bot g i) le_rfl h.le
  exact ⟨e, (A.existsUnique_vertex _ (A.stabilizer_smul_ne_bot g i)).unique ⟨g, rfl⟩
    ⟨g', e.symm⟩⟩

/-- Pieces correspond under an isomorphism of the groups. -/
def PieceCorresponds (φ : G ≃* G') (i : ι) (i' : ι') : Prop :=
  ∃ a : G', stabilizer G' (a • A'.vertex i') = (stabilizer G (A.vertex i)).map φ.toMonoidHom

/-- The correspondence of pieces is symmetric. -/
theorem PieceCorresponds.symm {φ : G ≃* G'} {i : ι} {i' : ι'}
    (h : A.PieceCorresponds A' φ i i') : A'.PieceCorresponds A φ.symm i' i := by
  obtain ⟨a, ha⟩ := h
  refine ⟨φ.symm a⁻¹, ?_⟩
  ext g
  have h2 := SetLike.ext_iff.1 ha (a * φ g * a⁻¹)
  rw [mem_stabilizer_smul_iff, Subgroup.mem_map_equiv] at h2
  rw [mem_stabilizer_smul_iff, Subgroup.mem_map_equiv]
  simpa [mul_assoc] using h2.symm

/-- **Each piece corresponds to one.** -/
theorem existsUnique_pieceCorresponds (φ : G ≃* G') (i : ι) :
    ∃! i', A.PieceCorresponds A' φ i i' := by
  obtain ⟨w, hw, -⟩ := existsUnique_stabilizer_eq_map A.isFreeOnEdges A'.isFreeOnEdges φ
    A'.fixesVertexInTrees_stabilizer (A.vertex_ne_bot i) (A.vertex_fixes i)
  have hw0 : stabilizer G' w ≠ ⊥ := fun h => A.vertex_ne_bot i
    ((Subgroup.map_eq_bot_iff_of_injective _ φ.injective).1 (hw.symm.trans h))
  obtain ⟨i', ⟨a, rfl⟩, -⟩ := A'.existsUnique_vertex w hw0
  exact ⟨i', ⟨a, hw⟩, fun k ⟨c, hc⟩ => (A'.eq_of_stabilizer_eq (hc.trans hw.symm)).2⟩

/-- Boundary components correspond under an isomorphism `ψ` and a matching `τ` of the colours: their
colours are matched, `ψ` carries the group of the one colour onto that of the other, and, up to an
element of the latter group, it carries the stabiliser of the vertex in the part of the one colour
onto the stabiliser of that in the part of the other. -/
def Corresponds (ψ : G ≃* G') (τ : κ → κ') (p : Σ i, J i) (p' : Σ i, J' i) : Prop :=
  A'.colour p'.1 p'.2 = τ (A.colour p.1 p.2) ∧
    (A.sub (A.colour p.1 p.2)).map ψ.toMonoidHom = A'.sub (A'.colour p'.1 p'.2) ∧
    ∃ h ∈ A'.sub (A'.colour p'.1 p'.2),
      stabilizer G' (h • A'.carry p'.1 p'.2 • A'.vertex p'.1) =
        (stabilizer G (A.carry p.1 p.2 • A.vertex p.1)).map ψ.toMonoidHom

/-- The correspondence of components is symmetric. -/
theorem Corresponds.symm {ψ : G ≃* G'} {τ : κ ≃ κ'} {p : Σ i, J i} {p' : Σ i, J' i}
    (h : A.Corresponds A' ψ τ p p') : A'.Corresponds A ψ.symm τ.symm p' p := by
  obtain ⟨hc, hψ, h, hh, he⟩ := h
  refine ⟨by rw [hc, τ.symm_apply_apply], ?_, ψ.symm h⁻¹, ?_, ?_⟩
  · ext g
    rw [← hψ, Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, MulEquiv.symm_symm,
      ψ.symm_apply_apply]
  · have := hψ ▸ inv_mem hh
    exact Subgroup.mem_map_equiv.1 this
  · ext g
    have h2 := SetLike.ext_iff.1 he (h * ψ g * h⁻¹)
    rw [mem_stabilizer_smul_iff, Subgroup.mem_map_equiv] at h2
    rw [mem_stabilizer_smul_iff, Subgroup.mem_map_equiv]
    simpa [mul_assoc] using h2.symm

/-- The isomorphism carries the group of a component onto a conjugate of that of the corresponding
one. -/
theorem map_surf_eq {ψ : G ≃* G'} {p : Σ i, J i} {p' : Σ i, J' i} {h : G'}
    (hψ : (A.sub (A.colour p.1 p.2)).map ψ.toMonoidHom = A'.sub (A'.colour p'.1 p'.2))
    (hh : h ∈ A'.sub (A'.colour p'.1 p'.2))
    (he : stabilizer G' (h • A'.carry p'.1 p'.2 • A'.vertex p'.1) =
      (stabilizer G (A.carry p.1 p.2 • A.vertex p.1)).map ψ.toMonoidHom) :
    (A.surf p.1 p.2).map ψ.toMonoidHom = (A'.surf p'.1 p'.2).map
      (MulAut.conj ((ψ (A.carry p.1 p.2))⁻¹ * h * A'.carry p'.1 p'.2)).toMonoidHom := by
  ext y
  have h1 := SetLike.ext_iff.1 (A.inf_stabilizer p.1 p.2)
    (A.carry p.1 p.2 * ψ.symm y * (A.carry p.1 p.2)⁻¹)
  have h2 := SetLike.ext_iff.1 (A'.inf_stabilizer p'.1 p'.2)
    (h⁻¹ * (ψ (A.carry p.1 p.2) * y * (ψ (A.carry p.1 p.2))⁻¹) * h)
  have h3 := SetLike.ext_iff.1 hψ (ψ (A.carry p.1 p.2) * y * (ψ (A.carry p.1 p.2))⁻¹)
  have h4 := SetLike.ext_iff.1 he (ψ (A.carry p.1 p.2) * y * (ψ (A.carry p.1 p.2))⁻¹)
  simp only [Subgroup.mem_inf, MulAut.conj_symm_apply, mem_stabilizer_smul_iff,
    Subgroup.mem_map_equiv, Subgroup.mul_mem_cancel_right _ hh,
    Subgroup.mul_mem_cancel_left _ (inv_mem hh)] at h1 h2 h3 h4
  rw [Subgroup.mem_map_equiv, mem_map_conj_iff]
  simp only [map_mul, map_inv, MulEquiv.symm_apply_apply, mul_assoc, inv_mul_cancel_left,
    inv_mul_cancel, mul_one, mul_inv_rev, inv_inv] at *
  rw [← h1, ← h2, h3, h4]

/-- **Each component corresponds to one of the paired colour.** -/
theorem existsUnique_corresponds (ψ : G ≃* G') (τ : κ → κ') (p : Σ i, J i)
    (hψ : (A.sub (A.colour p.1 p.2)).map ψ.toMonoidHom = A'.sub (τ (A.colour p.1 p.2))) :
    ∃! p', A.Corresponds A' ψ τ p p' := by
  obtain ⟨i, j⟩ := p
  have hv := A.stabilizer_smul_ne_bot (A.carry i j) i
  have hK : A.sub (A.colour i j) ⊓ stabilizer G (A.carry i j • A.vertex i) ≠ ⊥ := by
    rw [A.inf_stabilizer]
    exact fun h => A.surf_ne_bot i j
      ((Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj (A.carry i j)).injective).1 h)
  have hKfix : FixesVertexInTrees
      (A.sub (A.colour i j) ⊓ stabilizer G (A.carry i j • A.vertex i) : Subgroup G) := by
    rw [A.inf_stabilizer]
    exact (A.surf_fixes i j).of_mulEquiv
      ((A.surf i j).equivMapOfInjective _ (MulAut.conj (A.carry i j)).injective)
  obtain ⟨w, hw, -⟩ := existsUnique_stabilizer_eq_map A.isFreeOnEdges A'.isFreeOnEdges ψ
    A'.fixesVertexInTrees_stabilizer hv (A.fixesVertexInTrees_stabilizer _ hv)
  have hmem := mem_of_stabilizer_eq_map A'.isFreeOnEdges ψ (A'.part_nonempty _)
    (A'.part_connected _) (fun h hh => A'.part_invariant _ h (hψ.le hh)) hK hKfix hw
  rw [hψ] at hmem
  have hK' : A'.sub (τ (A.colour i j)) ⊓ stabilizer G' w ≠ ⊥ := by
    rw [hmem.2]
    exact fun h => hK ((Subgroup.map_eq_bot_iff_of_injective _ ψ.injective).1 h)
  obtain ⟨p', ⟨hc, h, hh, rfl⟩, huniq⟩ := A'.part_cover _ w hmem.1 hK'
  refine ⟨p', ⟨hc, hc ▸ hψ, h, hc ▸ hh, hw⟩, ?_⟩
  rintro q ⟨hqc, -, k, hk, hkw⟩
  refine huniq q ⟨hqc, k, hqc ▸ hk, ?_⟩
  have e := hw.trans hkw.symm
  simp only [← mul_smul] at e ⊢
  exact (A'.eq_of_stabilizer_eq e).1

/-- Different components, whether of one piece or not, correspond to different ones. -/
theorem Corresponds.left_unique {ψ : G ≃* G'} {τ : κ ≃ κ'} {p q : Σ i, J i} {p' : Σ i, J' i}
    (hp : A.Corresponds A' ψ τ p p') (hq : A.Corresponds A' ψ τ q p') : p = q :=
  have h := hp.symm A A'
  (A'.existsUnique_corresponds A ψ.symm τ.symm p' (h.1 ▸ h.2.1)).unique h (hq.symm A A')

/-- A relation with unique partners both ways is an equivalence. -/
theorem exists_equiv_of_existsUnique {α β : Sort*} {R : α → β → Prop} (h₁ : ∀ a, ∃! b, R a b)
    (h₂ : ∀ b, ∃! a, R a b) : ∃ e : α ≃ β, ∀ a, R a (e a) :=
  ⟨⟨fun a => (h₁ a).choose, fun b => (h₂ b).choose,
      fun a => (h₂ _).unique (h₂ _).choose_spec.1 (h₁ a).choose_spec.1,
      fun b => (h₁ _).unique (h₁ _).choose_spec.1 (h₂ b).choose_spec.1⟩,
    fun a => (h₁ a).choose_spec.1⟩

/-- **An isomorphism that carries colours to conjugates pairs the pieces and their boundary
components**: it carries the group of each piece and, in it, the group of each component onto
conjugates of those of the partners, the conjugators meeting the carriers in the groups of the
colours. -/
theorem exists_correspondence (φ : G ≃* G') (τ : κ ≃ κ') (t : κ → G')
    (hsub : ∀ b, (A.sub b).map φ.toMonoidHom =
      (A'.sub (τ b)).map (MulAut.conj (t b)).toMonoidHom) :
    ∃ (π : ι ≃ ι') (σ : ∀ i, J i ≃ J' (π i)) (a : ι → G') (s : ∀ i, J i → G'),
      (∀ i, (stabilizer G (A.vertex i)).map φ.toMonoidHom =
        (stabilizer G' (A'.vertex (π i))).map (MulAut.conj (a i)).toMonoidHom) ∧
      (∀ i j, A'.colour (π i) (σ i j) = τ (A.colour i j)) ∧
      (∀ i j, s i j ∈ stabilizer G' (A'.vertex (π i))) ∧
      (∀ i j, (A.surf i j).map φ.toMonoidHom =
        (A'.surf (π i) (σ i j)).map (MulAut.conj (a i * s i j)).toMonoidHom) ∧
      ∀ i j, ∃ h ∈ A'.sub (τ (A.colour i j)),
        φ (A.carry i j) * (a i * s i j) =
          t (A.colour i j) * h * A'.carry (π i) (σ i j) := by
  obtain ⟨π, hπ⟩ := exists_equiv_of_existsUnique (A.existsUnique_pieceCorresponds A' φ) fun i' => by
    obtain ⟨i, hi, huniq⟩ := A'.existsUnique_pieceCorresponds A φ.symm i'
    exact ⟨i, by simpa using hi.symm, fun k hk => huniq k hk.symm⟩
  choose a ha using hπ
  -- the isomorphism corrected at a colour
  let ψ : κ → (G ≃* G') := fun b => φ.trans (MulAut.conj (t b)⁻¹)
  have hψ : ∀ b, (A.sub b).map (ψ b).toMonoidHom = A'.sub (τ b) := fun b => by
    ext y
    have h2 := SetLike.ext_iff.1 (hsub b) (t b * y * (t b)⁻¹)
    rw [Subgroup.mem_map_equiv, mem_map_conj_iff] at h2
    rw [Subgroup.mem_map_equiv]
    simpa [ψ, mul_assoc, MulAut.conj_symm_apply] using h2
  have key : ∀ i j (p' : Σ i, J' i), A.Corresponds A' (ψ (A.colour i j)) τ ⟨i, j⟩ p' →
      ∃ s : G', ∃ h ∈ A'.sub (A'.colour p'.1 p'.2), p'.1 = π i ∧
        s • A'.vertex (π i) = A'.vertex (π i) ∧
        (A.surf i j).map φ.toMonoidHom =
          (A'.surf p'.1 p'.2).map (MulAut.conj (a i * s)).toMonoidHom ∧
        φ (A.carry i j) * (a i * s) = t (A.colour i j) * h * A'.carry p'.1 p'.2 := by
    rintro i j ⟨i', j'⟩ ⟨-, hc, h, hh, he⟩
    set x := (φ (A.carry i j))⁻¹ * t (A.colour i j) * h * A'.carry i' j' with hxd
    have hx : stabilizer G' (x • A'.vertex i') =
        (stabilizer G (A.vertex i)).map φ.toMonoidHom := by
      ext y
      have h2 := SetLike.ext_iff.1 he
        ((t (A.colour i j))⁻¹ * (φ (A.carry i j) * y * (φ (A.carry i j))⁻¹) * t (A.colour i j))
      simp only [← mul_smul, mem_stabilizer_smul_iff, Subgroup.mem_map_equiv] at h2
      rw [mem_stabilizer_smul_iff, Subgroup.mem_map_equiv]
      simpa [x, ψ, mul_assoc, MulAut.conj_symm_apply] using h2
    have hsurf : (A.surf i j).map φ.toMonoidHom =
        (A'.surf i' j').map (MulAut.conj x).toMonoidHom := by
      ext y
      have h2 := SetLike.ext_iff.1 (A.map_surf_eq A' hc hh he)
        ((t (A.colour i j))⁻¹ * y * t (A.colour i j))
      rw [mem_map_conj_iff, Subgroup.mem_map_equiv] at h2 ⊢
      simpa [x, ψ, mul_assoc, MulAut.conj_symm_apply] using h2
    obtain ⟨e, rfl⟩ := A'.eq_of_stabilizer_eq (hx.trans (ha i).symm)
    refine ⟨(a i)⁻¹ * x, h, hh, rfl, ?_, ?_, ?_⟩
    · rw [mul_smul, e, inv_smul_smul]
    · rw [mul_inv_cancel_left, hsurf]
    · simp [x, mul_assoc]
  have hσ : ∀ i, ∃ e : J i ≃ J' (π i), ∀ j,
      A.Corresponds A' (ψ (A.colour i j)) τ ⟨i, j⟩ ⟨π i, e j⟩ := by
    intro i
    refine exists_equiv_of_existsUnique
      (R := fun j j' => A.Corresponds A' (ψ (A.colour i j)) τ ⟨i, j⟩ ⟨π i, j'⟩) (fun j => ?_)
      fun j' => ?_
    · obtain ⟨⟨i', j'⟩, hcor, huniq⟩ :=
        A.existsUnique_corresponds A' (ψ (A.colour i j)) τ ⟨i, j⟩ (hψ _)
      obtain ⟨-, -, -, rfl, -⟩ := key i j _ hcor
      exact ⟨j', hcor, fun k hk => eq_of_heq (Sigma.mk.inj (huniq ⟨π i, k⟩ hk)).2⟩
    · set b := τ.symm (A'.colour (π i) j') with hb
      have hψ' : (A'.sub (A'.colour (π i) j')).map (ψ b).symm.toMonoidHom = A.sub b := by
        ext y
        rw [show A'.colour (π i) j' = τ b from (τ.apply_symm_apply _).symm, ← hψ b,
          Subgroup.mem_map_equiv, Subgroup.mem_map_equiv]
        simp
      obtain ⟨⟨i₀, j⟩, hcor, huniq⟩ :=
        A'.existsUnique_corresponds A (ψ b).symm τ.symm ⟨π i, j'⟩ hψ'
      have hc : A.colour i₀ j = b := hcor.1
      have hback : A.Corresponds A' (ψ b) τ ⟨i₀, j⟩ ⟨π i, j'⟩ := hcor.symm A' A
      obtain ⟨-, -, -, hi, -⟩ := key i₀ j _ (by rwa [hc])
      obtain rfl := π.injective hi
      rw [← hc] at hback
      refine ⟨j, hback, fun k hk => ?_⟩
      have hk1 : A.colour i k = b := by rw [hb, hk.1, τ.symm_apply_apply]
      have := hk.symm A A'
      exact eq_of_heq (Sigma.mk.inj (huniq ⟨i, k⟩ (by rwa [hk1] at this))).2
  choose σ hσ using hσ
  choose s h hh _ hs hsurf heq using fun i j => key i j _ (hσ i j)
  refine ⟨π, σ, a, s, fun i => ?_, fun i j => (hσ i j).1, hs, hsurf,
    fun i j => ⟨h i j, (hσ i j).1 ▸ hh i j, heq i j⟩⟩
  rw [← MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact (ha i).symm

end PieceTree

end LowDimensionalTopology
