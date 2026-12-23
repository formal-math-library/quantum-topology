/-
Relations of edge positions that follow 2–3 moves.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.BipyramidLinks
import Canon.Lemmas.Topology.TetrahedralGluing.VPatch

/-!
# Position relations

A position is an end pair with two ends.  A position relation relates positions of one gluing and
follows relabellings, 2–3 moves and the thickening of a tetrahedron of several.  It cannot tell apart two representatives of
one oriented edge.
-/

open Equiv

namespace TetrahedralGluing

variable {σ σ' : Type}

/-- An end pair read after a relabelling. -/
def pairMap (e : σ ≃ σ') (π : σ → Perm (Fin 4)) (x : σ × Fin 4 × Fin 4) : σ' × Fin 4 × Fin 4 :=
  (e x.1, π x.1 x.2.1, π x.1 x.2.2)

/-- The classes of end pairs of a relabelled gluing. -/
def relabelEndPair (K : TetrahedralGluing σ) (e : σ ≃ σ') (π : σ → Perm (Fin 4)) :
    K.EndPair ≃ (K.relabel e π).EndPair where
  toFun := Quot.lift (fun x => (K.relabel e π).endPair (pairMap e π x)) fun _ _ h =>
    endPair_eq_of_iso (K := K) (L := K.relabel e π) (e := e) (π := π)
      (fun f => by simp [relabel]) h
  invFun := Quot.lift (fun x => K.endPair (e.symm x.1, (π (e.symm x.1))⁻¹ x.2.1,
      (π (e.symm x.1))⁻¹ x.2.2)) fun _ _ h =>
    endPair_eq_of_iso (K := K.relabel e π) (L := K) (e := e.symm)
      (π := fun s => (π (e.symm s))⁻¹) (fun f => by
        simp [relabel, mul_assoc]) h
  left_inv u := by
    obtain ⟨x, rfl⟩ := K.exists_endPair u
    simp [endPair, pairMap]
    rfl
  right_inv u := by
    obtain ⟨x, rfl⟩ := (K.relabel e π).exists_endPair u
    simp [endPair, pairMap]
    rfl

/-- The class of a relabelled end pair. -/
theorem relabelEndPair_endPair (K : TetrahedralGluing σ) (e : σ ≃ σ') (π : σ → Perm (Fin 4))
    (x : σ × Fin 4 × Fin 4) :
    K.relabelEndPair e π (K.endPair x) = (K.relabel e π).endPair (pairMap e π x) :=
  rfl

/-- Tails after relabelling. -/
theorem tail_relabelEndPair (K : TetrahedralGluing σ) (e : σ ≃ σ') (π : σ → Perm (Fin 4))
    (u : K.EndPair) :
    (K.relabel e π).tail (K.relabelEndPair e π u) = K.relabelEndPair e π (K.tail u) := by
  obtain ⟨x, rfl⟩ := K.exists_endPair u
  rfl

/-- A relabelled gluing has the deficits of the gluing. -/
theorem deficit_relabel [Fintype σ] [Fintype σ'] (K : TetrahedralGluing σ) (e : σ ≃ σ')
    (π : σ → Perm (Fin 4)) (v : K.EndPair) :
    (K.relabel e π).deficit (K.relabelEndPair e π v) = K.deficit v := by
  classical
  let := Fintype.ofFinite K.EndPair
  let := Fintype.ofFinite (K.relabel e π).EndPair
  let c : σ × Fin 4 ≃ σ' × Fin 4 :=
    { toFun := fun x => (e x.1, π x.1 x.2)
      invFun := fun x => (e.symm x.1, (π (e.symm x.1))⁻¹ x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  simp only [deficit]
  rw [← c.sum_comp, ← (K.relabelEndPair e π).sum_comp]
  simp only [tail_relabelEndPair, EmbeddingLike.apply_eq_iff_eq, ne_eq]
  congr 1
  refine Finset.sum_congr rfl fun x _ => if_congr ?_ rfl rfl
  exact ((K.relabelEndPair e π).apply_eq_iff_eq (x := K.endPair (x.1, x.2, x.2)))

/-- Two different tetrahedra that share a face become, after relabelling, the bipyramid of a
2–3 move. -/
theorem exists_relabel_eq_twoBipyramid (K : TetrahedralGluing σ) {t : σ} (a : Fin 4)
    (h : (K.partner (t, a)).1 ≠ t) (ρ : Perm (Fin 4)) (hρ : ρ a = 3) :
    ∃ (τ : Type) (e : σ ≃ τ ⊕ Fin 2) (π : σ → Perm (Fin 4))
      (C : Context τ (Fin 2 × Fin 3)), K.relabel e π = Patch.twoBipyramid.assemble C ∧
        e t = .inr 0 ∧ π t = ρ ∧ e (K.partner (t, a)).1 = .inr 1 ∧
        π (K.partner (t, a)).1 = ρ * (K.vertexMap (t, a))⁻¹ := by
  classical
  set t' := (K.partner (t, a)).1 with ht'
  let e : σ ≃ {s : σ // s ≠ t ∧ s ≠ t'} ⊕ Fin 2 :=
    { toFun := fun s => if h0 : s = t then .inr 0 else if h1 : s = t' then .inr 1
        else .inl ⟨s, h0, h1⟩
      invFun := Sum.elim Subtype.val ![t, t']
      left_inv := fun s => by
        dsimp only
        split_ifs with h0 h1 <;> simp [*]
      right_inv := fun x => by
        rcases x with ⟨s, h0, h1⟩ | i
        · simp [h0, h1]
        · fin_cases i <;> simp [h] }
  let π : σ → Perm (Fin 4) := fun s => if s = t then ρ else ρ * (K.vertexMap (t, a))⁻¹
  have e0 : e t = .inr 0 := by simp [e]
  have e1 : e t' = .inr 1 := by simp [e, h]
  have p0 : π t = ρ := by simp [π]
  have p1 : π t' = ρ * (K.vertexMap (t, a))⁻¹ := by simp [π, h]
  have s0 : e.symm (.inr 0) = t := by rw [← e0, e.symm_apply_apply]
  have ha : ρ⁻¹ 3 = a := by rw [← hρ]; exact ρ.symm_apply_apply a
  obtain ⟨C, hC⟩ := exists_eq_twoBipyramid (K := K.relabel e π) (by
      simp only [relabel, s0, p0, ha, ← ht', e1, p1]
      rw [← K.vertexMap_self (t, a)]
      simp [hρ]) (by
      simp only [relabel, s0, p0, ha, ← ht', p1]
      simp)
  exact ⟨_, e, π, C, hC, e0, p0, e1, p1⟩

namespace Patch.Replacement

variable {α α' B τ ι : Type} [DecidableEq α] {P : Patch α B} {Q : Patch α' B}

/-- An end pair carried through a replacement. -/
def carry (R : Replacement P Q ι) : (τ ⊕ α) × Fin 4 × Fin 4 → (τ ⊕ α') × Fin 4 × Fin 4
  | (.inl t, p) => (.inl t, p)
  | (.inr s, p) => (.inr (R.fwd (s, p)).1, (R.fwd (s, p)).2)

/-- The class of a carried end pair. -/
theorem oldClass_endPair (R : Replacement P Q ι) (C : Context τ B)
    (x : (τ ⊕ α) × Fin 4 × Fin 4) :
    R.oldClass C ((P.assemble C).endPair x) = (Q.assemble C).endPair (R.carry x) := by
  rcases x with ⟨t | s, p⟩ <;> rfl

/-- Carrying keeps vertices and edges apart. -/
theorem isVertexPair_carry (R : Replacement P Q ι) (x : (τ ⊕ α) × Fin 4 × Fin 4) :
    IsVertexPair (R.carry x) ↔ IsVertexPair x := by
  rcases x with ⟨t | s, p⟩
  · rfl
  · exact R.fwd_kind (s, p)

end Patch.Replacement

open Patch in
/-- The axioms of a position relation. -/
structure IsPositionRelation
    (R : ∀ ⦃σ : Type⦄, TetrahedralGluing σ → σ × Fin 4 × Fin 4 → σ × Fin 4 × Fin 4 → Prop) :
    Prop where
  /-- Every position is related to itself. -/
  refl : ∀ ⦃σ : Type⦄ [Finite σ] (K : TetrahedralGluing σ) (x : σ × Fin 4 × Fin 4),
    ¬IsVertexPair x → R K x x
  /-- The relation is symmetric. -/
  symm : ∀ ⦃σ : Type⦄ ⦃K : TetrahedralGluing σ⦄ ⦃x y : σ × Fin 4 × Fin 4⦄, R K x y → R K y x
  /-- The relation is transitive. -/
  trans : ∀ ⦃σ : Type⦄ ⦃K : TetrahedralGluing σ⦄ ⦃x y z : σ × Fin 4 × Fin 4⦄,
    R K x y → R K y z → R K x z
  /-- The relation descends from a relabelled gluing. -/
  relabel : ∀ ⦃σ σ' : Type⦄ [Finite σ] (K : TetrahedralGluing σ) (e : σ ≃ σ')
    (π : σ → Perm (Fin 4)) (x y : σ × Fin 4 × Fin 4), ¬IsVertexPair x → ¬IsVertexPair y →
    R (K.relabel e π) (pairMap e π x) (pairMap e π y) → R K x y
  /-- Across a face of a tetrahedron glued to another of its faces, a position stays related. -/
  fold : ∀ ⦃σ : Type⦄ [Finite σ] (K : TetrahedralGluing σ) (t : σ) (a i j : Fin 4),
    (K.partner (t, a)).1 = t → a ≠ i → a ≠ j → i ≠ j →
      R K (t, i, j) (t, K.vertexMap (t, a) i, K.vertexMap (t, a) j)
  /-- A 2–3 move neither separates nor joins carried positions. -/
  move : ∀ ⦃τ : Type⦄ [Finite τ] (C : Context τ (Fin 2 × Fin 3))
    (x y : (τ ⊕ Fin 2) × Fin 4 × Fin 4), ¬IsVertexPair x → ¬IsVertexPair y →
      (R (twoBipyramid.assemble C) x y ↔
        R (threeBipyramid.assemble C) (bipyramidReplacement.carry x) (bipyramidReplacement.carry y))
  /-- Thickening one of several tetrahedra neither separates nor joins carried positions. -/
  thicken : ∀ ⦃τ : Type⦄ [Finite τ] [Nonempty τ] (C : Context τ (Fin 4))
    (x y : (τ ⊕ Fin 1) × Fin 4 × Fin 4), ¬IsVertexPair x → ¬IsVertexPair y →
      (R (tetrahedron.assemble C) x y ↔
        R (thickTetrahedron.assemble C) (thickReplacement.carry x) (thickReplacement.carry y))

namespace IsPositionRelation

variable {R : ∀ ⦃σ : Type⦄, TetrahedralGluing σ → σ × Fin 4 × Fin 4 → σ × Fin 4 × Fin 4 → Prop}
  (hR : IsPositionRelation R)

include hR

/-- A position is related to the one that corresponds to it across a face. -/
theorem of_pairGlued [Finite σ] {K : TetrahedralGluing σ} {x y : σ × Fin 4 × Fin 4}
    (hx : ¬IsVertexPair x) (h : K.PairGlued x y) : R K x y := by
  obtain ⟨a, hi, hj, rfl⟩ := h
  obtain ⟨t, i, j⟩ := x
  by_cases ht : (K.partner (t, a)).1 = t
  · simp only [ht]
    exact hR.fold K t a i j ht hi hj hx
  obtain ⟨τ, e, π, C, hC, e0, p0, e1, p1⟩ :=
    K.exists_relabel_eq_twoBipyramid a ht (swap a 3) (swap_apply_left a 3)
  have : Finite τ := by
    have : Finite (τ ⊕ Fin 2) := Finite.of_equiv _ e
    exact Finite.of_injective _ (Sum.inl_injective (β := Fin 2))
  have hy : ¬IsVertexPair ((K.partner (t, a)).1, K.vertexMap (t, a) i, K.vertexMap (t, a) j) :=
    fun h => hx ((K.vertexMap (t, a)).injective h)
  refine hR.relabel K e π _ _ hx hy ?_
  rw [hC]
  have ex : pairMap e π (t, i, j) = (.inr 0, swap a 3 i, swap a 3 j) := by
    simp [pairMap, e0, p0]
  have ey : pairMap e π ((K.partner (t, a)).1, K.vertexMap (t, a) i, K.vertexMap (t, a) j) =
      (.inr 1, swap a 3 i, swap a 3 j) := by
    simp [pairMap, e1, p1]
  have hne : swap a 3 i ≠ swap a 3 j := (swap a 3).injective.ne hx
  have h3 : swap a 3 i ≠ 3 ∧ swap a 3 j ≠ 3 := by
    refine ⟨fun h => hi ?_, fun h => hj ?_⟩ <;>
      exact (swap a 3).injective ((swap_apply_left a 3).trans h.symm)
  have hfwd : ∀ b c : Fin 4, b ≠ 3 → c ≠ 3 →
      Patch.bipyramidReplacement.fwd (0, b, c) = Patch.bipyramidReplacement.fwd (1, b, c) := by
    decide +kernel
  rw [ex, ey, hR.move C (.inr 0, _, _) (.inr 1, _, _) hne hne]
  simp only [Patch.Replacement.carry, hfwd _ _ h3.1 h3.2]
  exact hR.refl _ _ fun h => hne ((Patch.bipyramidReplacement.fwd_kind (1, _, _)).1 h)

/-- Representatives of one oriented edge are related. -/
theorem of_endPair_eq [Finite σ] {K : TetrahedralGluing σ} {x y : σ × Fin 4 × Fin 4}
    (h : K.endPair x = K.endPair y) (hx : ¬IsVertexPair x) : R K x y := by
  have key : ∀ {u v}, Relation.EqvGen K.PairGlued u v → ¬IsVertexPair u → R K u v := by
    intro u v huv
    induction huv with
    | rel u v h => exact fun hu => hR.of_pairGlued hu h
    | refl u => exact hR.refl K u
    | symm u v h ih =>
      refine fun hv => hR.symm (ih fun hu => hv ?_)
      exact (K.isVertexPair_iff_of_eq (Quot.eqvGen_sound h)).1 hu
    | trans u v w h _ ih ih' =>
      refine fun hu => hR.trans (ih hu) (ih' fun hv => hu ?_)
      exact (K.isVertexPair_iff_of_eq (Quot.eqvGen_sound h)).2 hv
  exact key (Quot.eqvGen_exact h) hx

/-- Related positions may be replaced by others on the same oriented edges. -/
theorem congr [Finite σ] {K : TetrahedralGluing σ} {x y x' y' : σ × Fin 4 × Fin 4}
    (h : R K x' y') (hx : K.endPair x = K.endPair x') (hy : K.endPair y = K.endPair y')
    (hx' : ¬IsVertexPair x) (hy' : ¬IsVertexPair y) : R K x y :=
  hR.trans (hR.of_endPair_eq hx hx') (hR.trans h (hR.symm (hR.of_endPair_eq hy hy')))

end IsPositionRelation

end TetrahedralGluing
