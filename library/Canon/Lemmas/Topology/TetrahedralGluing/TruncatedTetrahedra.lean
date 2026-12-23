/-
The ideal triangulation of a gluing all of whose vertices are roots.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.CornerCut
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff
import Canon.TuraevViro.IdealTriangulation

/-!
# Gluings cut off at all vertices

When every vertex of a finite gluing is a root and no edge is reversed, the space cut off at the
roots is glued from truncated tetrahedra, so a space homeomorphic to it has an ideal
triangulation.
-/

open Equiv Set

noncomputable section

namespace TetrahedralGluing

variable {σ : Type} [Finite σ] (K : TetrahedralGluing σ) {S : Set K.EndPair}

/-- A space homeomorphic to a gluing cut off at all its vertices, with no reversed edge, has an
ideal triangulation. -/
theorem exists_isIdeal_of_homeomorph (hall : ∀ c, K.cornerClass c ∈ S)
    (hK : K.HasNoReversedEdge) {M : Type*} [TopologicalSpace M]
    (e : {z : K.space // K.rootHeight S z ≤ 2 / 3} ≃ₜ M) :
    ∃ T : TuraevViro.GluedTetrahedra M, T.IsIdeal := by
  classical
  have := Fintype.ofFinite σ
  let o := Fintype.equivFin (σ × Fin 4)
  -- of each pair of partners the side that comes first stands for the face
  let Face := {f : σ × Fin 4 // o f < o (K.partner f)}
  have hne : ∀ f, o f ≠ o (K.partner f) := fun f h => K.partner_ne f (o.injective h).symm
  let side : Face × Bool ≃ σ × Fin 4 :=
    { toFun := fun z => if z.2 then K.partner z.1.1 else z.1.1
      invFun := fun f => if h : o f < o (K.partner f) then (⟨f, h⟩, false)
        else (⟨K.partner f, by
          rw [K.partner_partner]; exact lt_of_le_of_ne (not_lt.1 h) (hne f).symm⟩, true)
      left_inv := fun ⟨⟨f, hf⟩, b⟩ => by
        cases b
        · simp [hf]
        · simp [K.partner_partner, not_lt.2 hf.le]
      right_inv := fun f => by
        dsimp only
        by_cases h : o f < o (K.partner f) <;> simp [h, K.partner_partner] }
  let perm : Face → Perm (Fin 4) := fun f => K.vertexMap f.1
  let I : σ → Fin 4 → Prop := fun _ _ => True
  have hmem : ∀ p : Σ t : σ, TuraevViro.truncatedTetrahedron (I t),
      K.pieceHeight S ⟨p.1, p.2.1, p.2.2.1⟩ ≤ 2 / 3 := fun p =>
    (K.pieceHeight_le_iff S _ (by norm_num)).2 fun a _ => p.2.2.2 a trivial
  let back : (Σ t : σ, TuraevViro.truncatedTetrahedron (I t)) →
      {z : K.space // K.rootHeight S z ≤ 2 / 3} := fun p =>
    ⟨Quot.mk _ ⟨p.1, p.2.1, p.2.2.1⟩, hmem p⟩
  let Φ : TuraevViro.GluedSpace side perm I → {z : K.space // K.rootHeight S z ≤ 2 / 3} :=
    Quot.lift back fun p q h => by
      obtain ⟨f, hp, hx, hq, hy⟩ := h
      obtain ⟨t, x⟩ := p
      obtain ⟨s, y⟩ := q
      simp only [side, coe_fn_mk, Bool.false_eq_true, if_false, if_true] at hp hx hq hy
      subst hp hq
      refine Subtype.ext (Quot.sound ⟨f.1.2, hx, rfl, fun c => ?_⟩)
      show (y : Fin 4 → ℝ) (perm f c) = (x : Fin 4 → ℝ) c
      rw [hy]
      simp
  have hsurj : Function.Surjective Φ := by
    rintro ⟨z, hz⟩
    obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep z
    have hx := (K.pieceHeight_le_iff S ⟨t, x⟩ (by norm_num)).1 hz
    exact ⟨Quot.mk _ ⟨t, x, x.2, fun a _ => hx a (hall (t, a))⟩, rfl⟩
  have hinj : Function.Injective Φ := by
    -- a step of the gluing between uncut points is a step of the truncated tetrahedra
    let down : ∀ p : Σ _ : σ, stdSimplex ℝ (Fin 4), K.pieceHeight S p ≤ 2 / 3 →
        TuraevViro.GluedSpace side perm I := fun p hp =>
      Quot.mk _ ⟨p.1, p.2, p.2.2, fun a _ =>
        (K.pieceHeight_le_iff S p (by norm_num)).1 hp a (hall (p.1, a))⟩
    have step : ∀ p q hp hq, K.Glued p q → down p hp = down q hq := by
      rintro ⟨t, x⟩ ⟨s, y⟩ hp hq ⟨i, hi, hs, hc⟩
      dsimp only at hi hs hc
      obtain ⟨⟨f, b⟩, hf⟩ := side.surjective (t, i)
      simp only [side, coe_fn_mk] at hf
      subst hs
      cases b
      · simp only [Bool.false_eq_true, if_false] at hf
        refine Quot.sound ⟨f, ?_, ?_, ?_, ?_⟩
        · simp [side, hf]
        · simp [side, hf, hi]
        · simp [side, hf]
        · funext c
          have := hc ((K.vertexMap (t, i)).symm c)
          simp [perm, hf] at this ⊢
          exact this
      · simp only [if_true] at hf
        have hf' : f.1 = K.partner (t, i) := by rw [← hf, K.partner_partner]
        refine (Quot.sound ⟨f, ?_, ?_, ?_, ?_⟩).symm
        · simp [side, hf']
        · have := hc i
          rw [K.vertexMap_self] at this
          simp [side, hf', this, hi]
        · simp [side, hf', K.partner_partner]
        · funext c
          have := hc c
          simp [perm, hf', K.vertexMap_partner] at this ⊢
          exact this.symm
    have key : ∀ p q, Relation.EqvGen K.Glued p q → ∀ hp hq, down p hp = down q hq := by
      intro p q h
      induction h with
      | rel p q h => exact fun hp hq => step p q hp hq h
      | refl p => exact fun _ _ => rfl
      | symm p q _ ih => exact fun hp hq => (ih hq hp).symm
      | trans p q r h _ ih ih' =>
        intro hp hr
        have hq : K.pieceHeight S q ≤ 2 / 3 :=
          (congrArg (K.rootHeight S) (Quot.eqvGen_sound h)).symm.trans_le hp
        exact (ih hp hq).trans (ih' hq hr)
    rintro ⟨p⟩ ⟨q⟩ h
    exact key _ _ (Quot.eqvGen_exact (congrArg Subtype.val h)) (hmem p) (hmem q)
  have hΦ : Continuous Φ := by
    refine continuous_quot_lift _ (Continuous.subtype_mk (continuous_quot_mk.comp
      (continuous_sigma fun t => (continuous_sigmaMk (σ := fun _ : σ => stdSimplex ℝ (Fin 4))
        (i := t)).comp (continuous_subtype_val.subtype_mk _))) _)
  have : ∀ t : σ, CompactSpace (TuraevViro.truncatedTetrahedron (I t)) := fun t => by
    have hc : IsClosed {x : Fin 4 → ℝ | ∀ a, I t a → x a ≤ 2 / 3} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply a) continuous_const
    exact isCompact_iff_compactSpace.1 ((isCompact_stdSimplex ℝ (Fin 4)).inter_right hc)
  have : CompactSpace (Σ t : σ, ↥(TuraevViro.truncatedTetrahedron (I t))) :=
    @instCompactSpaceSigmaOfFinite _ _ _ _ this
  have : CompactSpace (TuraevViro.GluedSpace side perm I) := Quot.compactSpace
  have := K.t2Space_space
  let T : TuraevViro.GluedTetrahedra M :=
    { Tet := σ
      Face := Face
      side := side
      perm := perm
      perm_apex := fun f => by simp [side, perm, K.vertexMap_self]
      ideal := I
      ideal_perm := fun _ _ _ => Iff.rfl
      homeo := (hΦ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hinj, hsurj⟩)).trans e }
  refine ⟨T, fun _ _ => trivial, ?_⟩
  rintro ⟨t, b, c, hbc, h⟩
  have key : ∀ x y, Relation.EqvGen T.DirectedEdgeStep x y → K.endPair x = K.endPair y := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨f, hx, hb, hc, rfl⟩ := h
      obtain ⟨t, i, j⟩ := x
      simp only [T, side, perm, coe_fn_mk, Bool.false_eq_true, if_false, if_true] at hx hb hc ⊢
      subst hx
      exact (K.endPair_map (Ne.symm hb) (Ne.symm hc)).symm
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  exact hK t b c hbc (key _ _ h)

end TetrahedralGluing
