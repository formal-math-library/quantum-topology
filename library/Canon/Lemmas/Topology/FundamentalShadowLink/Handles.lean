/-
The space of a fundamental shadow link as doubled blocks joined by handles.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Pillow
import Canon.Lemmas.Topology.FundamentalShadowLink.Slab

/-!
# Blocks and handles

The space of the link consists of a doubled block for each vertex of the graph and of a sphere times
an interval for each edge.  The sphere is a doubled triangle, and along the handle it may be moved,
if it arrives at the second end as the gluing prescribes.

## Main definitions

* `FundamentalShadowLink.Handles`: the movements along the edges.
* `FundamentalShadowLink.Handles.core`: the doubled blocks.
* `FundamentalShadowLink.Handles.handle`: the handles.

## Main results

* `FundamentalShadowLink.Handles.core_eq_core_iff`, `handle_eq_handle_iff`, `handle_eq_core_iff`:
  where they meet.
* `FundamentalShadowLink.Handles.exists_eq`: they fill the space.
-/

noncomputable section

open Set Topology

open scoped unitInterval

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The coordinates of a point of the triangle, permuted. -/
def permSimplex (s : Equiv.Perm (Fin 3)) (w : stdSimplex ℝ (Fin 3)) : stdSimplex ℝ (Fin 3) :=
  ⟨w.1 ∘ s.symm, fun _ => w.2.1 _, (Equiv.sum_comp s.symm w.1).trans w.2.2⟩

/-- Movements of a doubled triangle along the edges of the graph, from the corners `start` at the
first end to the corners `stop` at the second. -/
structure Handles where
  /-- The corners at the first end. -/
  start : D.ShadowEdge → Equiv.Perm (Fin 4)
  /-- The corners at the second end. -/
  stop : D.ShadowEdge → Equiv.Perm (Fin 4)
  start_zero : ∀ e, start e 0 = e.1.2
  stop_zero : ∀ e, stop e 0 = (D.partner e.1).2
  /-- Which layer of a block is above. -/
  side : Fin g → Bool
  sign_eq_iff : ∀ e, Equiv.Perm.sign (start e) = Equiv.Perm.sign (stop e) ↔
    side e.1.1 ≠ side (D.partner e.1).1
  /-- What the gluing does to the triangle. -/
  turn : D.ShadowEdge → Equiv.Perm (Fin 3)
  gluing_start : ∀ e k, D.gluing e.1 (start e k.succ) = stop e (turn e k).succ
  /-- The movement. -/
  isotopy : D.ShadowEdge → I × Pillow ≃ₜ I × Pillow
  isotopy_fst : ∀ e y, (isotopy e y).1 = y.1
  isotopy_zero : ∀ e x, isotopy e (0, x) = (0, x)
  isotopy_one : ∀ e x, isotopy e (1, x) = (1, Pillow.turn (turn e) x)

/-- The points of a slab over the pillow. -/
def slabRep (v : Fin g) (π : Equiv.Perm (Fin 4)) (b : Bool) (x : I × Pillow) : D.Space :=
  Quot.mk D.Glued (v, permBlock π (slab x.1 x.2.base), xor (decide (x.2.1.2 < 0)) b)

variable {D}

theorem continuous_slabRep (v : Fin g) (π : Equiv.Perm (Fin 4)) (b : Bool) :
    Continuous (D.slabRep v π b) := by
  have hs : Continuous fun x : I × Pillow => permBlock π (slab x.1 x.2.base) :=
    (continuous_permBlock π).comp (continuous_slab.comp
      (continuous_fst.prodMk (Pillow.continuous_base.comp continuous_snd)))
  have hc : ∀ c : Bool, Continuous fun x : I × Pillow =>
      Quot.mk D.Glued (v, permBlock π (slab x.1 x.2.base), c) := fun c => by
    have : Continuous fun x : I × Pillow =>
        ((v, permBlock π (slab x.1 x.2.base), c) : Fin g × Block × Bool) :=
      continuous_const.prodMk (hs.prodMk continuous_const)
    exact continuous_quot_mk.comp this
  have hh : Continuous fun x : I × Pillow => x.2.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have h := continuous_if_le (f' := fun x : I × Pillow =>
      Quot.mk D.Glued (v, permBlock π (slab x.1 x.2.base), b))
    (g' := fun x => Quot.mk D.Glued (v, permBlock π (slab x.1 x.2.base), !b))
    (continuous_const (y := (0 : ℝ))) hh (hc b).continuousOn (hc (!b)).continuousOn fun x hx => by
      refine D.mk_eq_mk_iff.2 (Or.inl ⟨rfl, rfl, Or.inr ?_⟩)
      obtain ⟨k, hk⟩ := x.2.2.2.1
      refine ⟨π k.succ, ?_⟩
      rw [permBlock_slab_succ]
      show _ * x.2.1.1 k = 0
      rw [hk, ← hx, abs_zero, mul_zero]
  refine h.congr fun x => ?_
  unfold slabRep
  split_ifs with h1
  · rw [decide_eq_false (not_lt.2 h1), Bool.false_xor]
  · rw [decide_eq_true (not_le.1 h1), Bool.true_xor]

/-- A second end is no first end. -/
theorem ShadowEdge.partner_ne (e e' : D.ShadowEdge) : D.partner e.1 ≠ e'.1 := fun h => by
  have h1 := e.2
  have h2 := e'.2
  rw [← h, D.partner_partner] at h2
  exact h1.asymm h2

namespace Handles

variable (H : D.Handles)

/-- The first ends of the edges at a vertex. -/
def firstEnds (D : FundamentalShadowLink g) (v : Fin g) : Set (Fin 4) :=
  {i | toLex (v, i) < toLex (D.partner (v, i))}

/-- **The doubled blocks**, with room for the handles at the first ends of the edges. -/
def core (b : Bool) : C(Fin g × Block, D.Space) where
  toFun x := Quot.mk D.Glued (x.1, squeeze (firstEnds D x.1) x.2, xor b (H.side x.1))
  continuous_toFun := by
    refine continuous_prod_of_discrete_left.2 fun v => ?_
    have h : Continuous fun p : Block => ((v, squeeze (firstEnds D v) p, xor b (H.side v)) :
        Fin g × Block × Bool) :=
      continuous_const.prodMk ((squeeze _).continuous.prodMk continuous_const)
    exact continuous_quot_mk.comp h

/-- **The handles**: a doubled triangle for each place along an edge. -/
def handle : C(D.ShadowEdge × stdSimplex ℝ (Fin 3) × I × Bool, D.Space) where
  toFun x := D.slabRep x.1.1.1 (H.start x.1) (H.side x.1.1.1)
    ((H.isotopy x.1).symm (x.2.2.1, Pillow.ofLayer x.2.2.2 x.2.1))
  continuous_toFun := by
    refine continuous_prod_of_discrete_left.2 fun e => ?_
    have h : Continuous fun x : stdSimplex ℝ (Fin 3) × I × Bool =>
        ((x.2.1, Pillow.ofLayer x.2.2 x.1) : I × Pillow) :=
      (continuous_fst.comp continuous_snd).prodMk (Pillow.continuous_ofLayer.comp
        ((continuous_snd.comp continuous_snd).prodMk continuous_fst))
    exact (continuous_slabRep e.1.1 (H.start e) (H.side e.1.1)).comp
      ((H.isotopy e).symm.continuous.comp h)

/-- One of the two ends of an edge is the first. -/
theorem mem_firstEnds_or (e : Fin g × Fin 4) :
    e.2 ∈ firstEnds D e.1 ∨ (D.partner e).2 ∈ firstEnds D (D.partner e).1 := by
  by_contra! h
  have h1 : ¬toLex e < toLex (D.partner e) := h.1
  have h2 : ¬toLex (D.partner e) < toLex (D.partner (D.partner e)) := h.2
  rw [D.partner_partner] at h2
  exact D.partner_ne e (toLex.injective (le_antisymm (not_lt.1 h1) (not_lt.1 h2)))

/-- The two layers of a block meet on the faces, and the doubled blocks are disjoint. -/
theorem core_eq_core_iff (b b' : Bool) (x y : Fin g × Block) :
    H.core b x = H.core b' y ↔ x = y ∧ (b = b' ∨ ∃ k, x.2.1 k = 0) := by
  obtain ⟨v, p⟩ := x
  obtain ⟨v', p'⟩ := y
  constructor
  · intro h
    rcases D.mk_eq_mk_iff.1 h with ⟨h1, h2, h3⟩ | ⟨i, hi, h1, h2, -⟩
    · simp only at h1 h2 h3
      subst h1
      obtain rfl := injective_squeeze _ h2
      exact ⟨rfl, h3.imp (fun h4 => by simpa using h4) fun ⟨k, hk⟩ =>
        ⟨k, (squeeze_eq_zero_iff p).1 hk⟩⟩
    · exfalso
      simp only [acrossTriangle] at hi h1 h2
      have h3 := ((squeeze_eq_two_thirds_iff p).1 hi).1
      have h4 : (squeeze (firstEnds D v') p').1 (D.partner (v, i)).2 = 2 / 3 := by
        rw [← h2, ← D.gluing_apply, permBlock_apply]
        exact hi
      have h5 := ((squeeze_eq_two_thirds_iff p').1 h4).1
      rw [← h1] at h5
      exact (mem_firstEnds_or (v, i)).elim h3 h5
  · rintro ⟨h, h'⟩
    rw [← h]
    rcases h' with rfl | ⟨k, hk⟩
    · rfl
    · exact D.mk_eq_mk_iff.2 (Or.inl ⟨rfl, rfl, Or.inr ⟨k, (squeeze_eq_zero_iff p).2 hk⟩⟩)

/-- The corners at the two ends and those of the gluing differ by the turn. -/
theorem permBlock_gluing_slab (e : D.ShadowEdge) (t : I) (w : stdSimplex ℝ (Fin 3)) :
    permBlock (D.gluing e.1) (permBlock (H.start e) (slab t w)) =
      permBlock (H.stop e) (slab t (permSimplex (H.turn e) w)) := by
  refine Subtype.ext (funext fun k => ?_)
  obtain ⟨k, rfl⟩ := (D.gluing e.1 * H.start e).surjective k
  rw [Equiv.Perm.mul_apply, permBlock_apply, permBlock_apply]
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [H.start_zero, D.gluing_apply, ← H.stop_zero, permBlock_slab_zero, slab_zero]
  · rw [H.gluing_start, permBlock_slab_succ, slab_succ]
    simp [permSimplex]

theorem sign_turn (e : D.ShadowEdge) : Equiv.Perm.sign (H.turn e) =
    Equiv.Perm.sign (H.stop e) * Equiv.Perm.sign (D.gluing e.1) * Equiv.Perm.sign (H.start e) := by
  have h : D.gluing e.1 * H.start e = H.stop e * Equiv.Perm.decomposeFin.symm (0, H.turn e) := by
    refine Equiv.ext fun k => ?_
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [Equiv.Perm.decomposeFin_symm_apply_zero, H.start_zero, D.gluing_apply, H.stop_zero]
    · rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
        H.gluing_start]
  have h1 := congrArg Equiv.Perm.sign h
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.decomposeFin.symm_sign, if_pos rfl,
    one_mul] at h1
  rw [mul_assoc, h1, ← mul_assoc, Int.units_mul_self, one_mul]

theorem isotopy_symm_fst (e : D.ShadowEdge) (y : I × Pillow) :
    ((H.isotopy e).symm y).1 = y.1 :=
  (H.isotopy_fst e ((H.isotopy e).symm y)).symm.trans
    (congrArg Prod.fst ((H.isotopy e).apply_symm_apply y))

/-- **The points of the slabs** at the first ends are different. -/
theorem slabRep_eq_iff (e e' : D.ShadowEdge) (b b' : Bool) (x x' : I × Pillow)
    (hb : e = e' → b = b') :
    D.slabRep e.1.1 (H.start e) b x = D.slabRep e'.1.1 (H.start e') b' x' ↔ e = e' ∧ x = x' := by
  constructor
  · intro h
    rcases D.mk_eq_mk_iff.1 h with ⟨h1, h2, h3⟩ | ⟨k, hk, h1, h2, -⟩
    · simp only at h1 h2 h3
      have h4 : H.start e 0 = H.start e' 0 :=
        eq_of_permBlock_slab (t := x'.1) (w := x'.2.base) <| by
          rw [← h2, permBlock_slab_zero]
          linarith [x.1.2.1]
      rw [H.start_zero, H.start_zero] at h4
      obtain rfl : e = e' := Subtype.ext (Prod.ext h1 h4)
      obtain rfl := hb rfl
      obtain ⟨h6, h7⟩ := slab_injective (injective_permBlock _ h2)
      refine ⟨rfl, Prod.ext h6 ?_⟩
      rw [← Pillow.ofLayer_base x.2, ← Pillow.ofLayer_base x'.2, Pillow.ofLayer_eq_iff]
      refine ⟨h7, h3.imp (fun h8 => ?_) fun ⟨k, hk⟩ => ?_⟩
      · simpa using h8
      · obtain ⟨k, rfl⟩ := (H.start e).surjective k
        revert hk
        refine Fin.cases (fun hk => ?_) (fun k hk => ⟨k, ?_⟩) k
        · rw [permBlock_slab_zero] at hk
          linarith [x.1.2.1]
        · rw [permBlock_slab_succ] at hk
          exact (mul_eq_zero.1 hk).resolve_left (by linarith [x.1.2.2])
    · exfalso
      simp only [acrossTriangle] at h1 h2 hk
      obtain rfl : k = H.start e 0 := eq_of_permBlock_slab (t := x.1) (w := x.2.base) <| by
        rw [hk]
        norm_num
      have h3 : (D.partner e.1).2 = H.start e' 0 :=
        eq_of_permBlock_slab (t := x'.1) (w := x'.2.base) <| by
          rw [← h2, H.start_zero, ← D.gluing_apply, permBlock_apply, ← H.start_zero, hk]
          norm_num
      rw [H.start_zero] at h1 h3
      exact ShadowEdge.partner_ne e e' (Prod.ext h1 h3)
  · rintro ⟨rfl, rfl⟩
    rw [hb rfl]

/-- The points of the handles are different, except that the sides of the pillow meet. -/
theorem handle_eq_handle_iff (e e' : D.ShadowEdge) (w w' : stdSimplex ℝ (Fin 3)) (t t' : I)
    (b b' : Bool) : H.handle (e, w, t, b) = H.handle (e', w', t', b') ↔
      e = e' ∧ w = w' ∧ t = t' ∧ (b = b' ∨ ∃ k, w.1 k = 0) := by
  refine (H.slabRep_eq_iff e e' _ _ _ _ fun h => h ▸ rfl).trans ?_
  constructor
  · rintro ⟨rfl, h⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((H.isotopy e).symm.injective h)
    exact ⟨rfl, (Pillow.ofLayer_eq_iff.1 h2).1, h1, (Pillow.ofLayer_eq_iff.1 h2).2⟩
  · rintro ⟨rfl, rfl, rfl, h⟩
    exact ⟨rfl, congrArg (fun y => (H.isotopy e).symm (t, y)) (Pillow.ofLayer_eq_iff.2 ⟨rfl, h⟩)⟩

/-- At its first end a handle fits the doubled block. -/
theorem handle_zero (e : D.ShadowEdge) (w : stdSimplex ℝ (Fin 3)) (b : Bool) :
    H.handle (e, w, 0, b) = H.core b (e.1.1, permBlock (H.start e) (slab 1 w)) := by
  have h1 : (H.isotopy e).symm (0, Pillow.ofLayer b w) = (0, Pillow.ofLayer b w) := by
    rw [Homeomorph.symm_apply_eq]
    exact (H.isotopy_zero e _).symm
  have h2 : H.start e 0 ∈ firstEnds D e.1.1 := by
    rw [H.start_zero]
    exact e.2
  show D.slabRep _ _ _ ((H.isotopy e).symm (0, Pillow.ofLayer b w)) =
    Quot.mk D.Glued (e.1.1, squeeze (firstEnds D e.1.1) _, _)
  rw [h1, squeeze_permBlock_slab h2]
  refine D.mk_eq_mk_iff.2 (Or.inl ⟨rfl, rfl, ?_⟩)
  rcases (Pillow.ofLayer_eq_iff.1 (Pillow.ofLayer_base (Pillow.ofLayer b w))).2 with h | ⟨k, hk⟩
  · exact Or.inl (congrArg (fun c => xor c (H.side e.1.1)) h)
  · refine Or.inr ⟨H.start e k.succ, ?_⟩
    rw [permBlock_slab_succ]
    exact mul_eq_zero_of_right _ hk

/-- The layers fit at the second end of a handle. -/
theorem xor_flip : ∀ (a b c : ℤˣ) (l l' x : Bool), (a = b ↔ l ≠ l') →
    (if c = 1 then !xor (if b * c * a = 1 then x else !x) l
      else xor (if b * c * a = 1 then x else !x) l) = xor x l' := by
  decide

/-- The side of a turned point of the pillow. -/
theorem decide_height {s : Equiv.Perm (Fin 3)} {x : Pillow} {b : Bool} {w : stdSimplex ℝ (Fin 3)}
    (h : Pillow.turn s x = Pillow.ofLayer b w) (hw : ∀ k, w.1 k ≠ 0) :
    decide (x.1.2 < 0) = if Equiv.Perm.sign s = 1 then b else !b := by
  have h1 : ((Equiv.Perm.sign s : ℤ) : ℝ) * x.1.2 = Pillow.heightOf b w.1 :=
    congrArg (fun x : Pillow => x.1.2) h
  have h2 : 0 < Pillow.least w.1 := by
    obtain ⟨k, hk⟩ := Pillow.exists_eq_least w.1
    exact hk ▸ lt_of_le_of_ne (w.2.1 k) (hw k).symm
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h3 | h3 <;>
    cases b <;> simp only [h3, Pillow.heightOf, Units.val_one, Units.val_neg, Int.cast_one,
      Int.cast_neg, one_mul, neg_mul, if_true, Bool.false_eq_true, if_false] at h1 <;>
    simp [h3] <;> linarith

/-- At its second end a handle fits the doubled block. -/
theorem handle_one (e : D.ShadowEdge) (w : stdSimplex ℝ (Fin 3)) (b : Bool) :
    H.handle (e, w, 1, b) =
      H.core b ((D.partner e.1).1, permBlock (H.stop e) (slab 1 w)) := by
  obtain ⟨x, hx⟩ : ∃ x, (H.isotopy e).symm (1, Pillow.ofLayer b w) = (1, x) :=
    ⟨((H.isotopy e).symm (1, Pillow.ofLayer b w)).2, Prod.ext (H.isotopy_symm_fst e _) rfl⟩
  have hturn : Pillow.turn (H.turn e) x = Pillow.ofLayer b w := by
    have h := H.isotopy_one e x
    rw [Homeomorph.symm_apply_eq] at hx
    exact (Prod.ext_iff.1 (hx.trans h)).2.symm
  have hbase : permSimplex (H.turn e) x.base = w :=
    Subtype.ext (congrArg (fun x : Pillow => x.1.1) hturn)
  have hglue := (H.permBlock_gluing_slab e 1 x.base).trans
    (congrArg (fun w => permBlock (H.stop e) (slab 1 w)) hbase)
  have h2 : H.stop e 0 ∉ firstEnds D (D.partner e.1).1 := by
    rw [H.stop_zero]
    intro h
    exact ShadowEdge.partner_ne e ⟨D.partner e.1, h⟩ rfl
  have h3 : (permBlock (H.stop e) (slab 1 w)).1 (H.stop e 0) = 2 / 3 := by
    rw [permBlock_slab_zero]
    norm_num
  show D.slabRep _ _ _ ((H.isotopy e).symm (1, Pillow.ofLayer b w)) =
    Quot.mk D.Glued ((D.partner e.1).1, squeeze (firstEnds D (D.partner e.1).1) _, _)
  rw [hx, squeeze_eq_self _ h2 h3]
  refine D.mk_eq_mk_iff.2 (Or.inr ⟨e.1.2, ?_, rfl, hglue, ?_⟩)
  · rw [← H.start_zero]
    exact (permBlock_slab_zero _ _ _).trans (by norm_num)
  by_cases h0 : ∃ k, w.1 k = 0
  · obtain ⟨k, hk⟩ := h0
    refine Or.inr ⟨H.stop e k.succ, ?_⟩
    refine (congrArg (fun p : Block => p.1 (H.stop e k.succ)) hglue).trans ?_
    simp only [permBlock_slab_succ, hk, mul_zero]
  · left
    have h4 := decide_height hturn (not_exists.1 h0)
    simp only [acrossTriangle, flipLayer, h4]
    rw [H.sign_turn]
    exact xor_flip _ _ _ _ _ _ (H.sign_eq_iff e)

/-- **A handle meets the doubled blocks** in its two ends. -/
theorem handle_eq_core_iff (e : D.ShadowEdge) (w : stdSimplex ℝ (Fin 3)) (t : I) (b b' : Bool)
    (x : Fin g × Block) : H.handle (e, w, t, b) = H.core b' x ↔
      (t = 0 ∧ x = (e.1.1, permBlock (H.start e) (slab 1 w)) ∨
        t = 1 ∧ x = ((D.partner e.1).1, permBlock (H.stop e) (slab 1 w))) ∧
      (b = b' ∨ ∃ k, w.1 k = 0) := by
  have h0 : H.handle (e, w, 0, b) = H.core b' x ↔
      x = (e.1.1, permBlock (H.start e) (slab 1 w)) ∧ (b = b' ∨ ∃ k, w.1 k = 0) := by
    rw [H.handle_zero, H.core_eq_core_iff, exists_permBlock_slab_eq_zero_iff, eq_comm]
  have h1 : H.handle (e, w, 1, b) = H.core b' x ↔
      x = ((D.partner e.1).1, permBlock (H.stop e) (slab 1 w)) ∧ (b = b' ∨ ∃ k, w.1 k = 0) := by
    rw [H.handle_one, H.core_eq_core_iff, exists_permBlock_slab_eq_zero_iff, eq_comm]
  constructor
  · intro h
    have ht : t = 0 ∨ t = 1 := by
      have hx := H.isotopy_symm_fst e (t, Pillow.ofLayer b w)
      change D.slabRep _ _ _ ((H.isotopy e).symm (t, Pillow.ofLayer b w)) = _ at h
      generalize (H.isotopy e).symm (t, Pillow.ofLayer b w) = y at h hx
      change y.1 = t at hx
      rcases D.mk_eq_mk_iff.1 h with ⟨h2, h3, -⟩ | ⟨k, hk, -⟩
      · left
        simp only at h2 h3
        have h4 : H.start e 0 ∈ firstEnds D x.1 := by
          rw [H.start_zero, ← h2]
          exact e.2
        have h5 := squeeze_le x.2 h4
        rw [← h3, permBlock_slab_zero] at h5
        exact hx ▸ Subtype.ext (show (y.1 : ℝ) = 0 by linarith [y.1.2.1])
      · right
        simp only at hk
        obtain rfl : k = H.start e 0 := eq_of_permBlock_slab (t := y.1) (w := y.2.base) <| by
          rw [hk]
          norm_num
        rw [permBlock_slab_zero] at hk
        exact hx ▸ Subtype.ext (show (y.1 : ℝ) = 1 by linarith)
    rcases ht with rfl | rfl
    · exact ⟨Or.inl ⟨rfl, (h0.1 h).1⟩, (h0.1 h).2⟩
    · exact ⟨Or.inr ⟨rfl, (h1.1 h).1⟩, (h1.1 h).2⟩
  · rintro ⟨⟨rfl, h⟩ | ⟨rfl, h⟩, h'⟩
    · exact h0.2 ⟨h, h'⟩
    · exact h1.2 ⟨h, h'⟩

/-- **The doubled blocks and the handles fill the space.** -/
theorem exists_eq (x : D.Space) : (∃ b y, H.core b y = x) ∨ ∃ y, H.handle y = x := by
  obtain ⟨⟨v, p, c⟩, rfl⟩ := Quot.exists_rep x
  by_cases h : ∀ i ∈ firstEnds D v, p.1 i ≤ 7 / 12
  · obtain ⟨q, rfl⟩ := exists_squeeze_eq h
    refine Or.inl ⟨xor c (H.side v), (v, q), ?_⟩
    exact congrArg (fun c => Quot.mk D.Glued (v, squeeze (firstEnds D v) q, c)) (by simp)
  · push Not at h
    obtain ⟨i, hi, hp⟩ := h
    let e : D.ShadowEdge := ⟨(v, i), hi⟩
    obtain ⟨t, w, rfl⟩ := exists_permBlock_slab_eq (π := H.start e) (p := p)
      (hp.le.trans (congrArg p.1 (H.start_zero e)).ge)
    have ht := H.isotopy_symm_fst e (H.isotopy e (t, Pillow.ofLayer (xor c (H.side v)) w))
    rw [Homeomorph.symm_apply_apply] at ht
    have hx := (H.isotopy e).symm_apply_apply (t, Pillow.ofLayer (xor c (H.side v)) w)
    generalize H.isotopy e (t, Pillow.ofLayer (xor c (H.side v)) w) = y at ht hx
    obtain ⟨t', y⟩ := y
    refine Or.inr ⟨(e, y.base, t', decide (y.1.2 < 0)), ?_⟩
    show D.slabRep _ _ _ ((H.isotopy e).symm (t', Pillow.ofLayer _ y.base)) = _
    rw [Pillow.ofLayer_base, hx]
    refine D.mk_eq_mk_iff.2 (Or.inl ⟨rfl, rfl, ?_⟩)
    rcases (Pillow.ofLayer_eq_iff.1 (Pillow.ofLayer_base
      (Pillow.ofLayer (xor c (H.side v)) w))).2 with h4 | h4
    · left
      show xor (decide _) (H.side v) = c
      rw [h4]
      simp
    · exact Or.inr (exists_permBlock_slab_eq_zero_iff.2 h4)

end Handles

end FundamentalShadowLink
