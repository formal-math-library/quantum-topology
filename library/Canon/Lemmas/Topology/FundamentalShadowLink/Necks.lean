/-
The necks between the blocks of a fundamental shadow link's manifold.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Handles

/-!
# Necks

Around the sphere over an edge of the graph two slabs, one of each of the two blocks, form a sphere
times an interval.

## Main definitions

* `FundamentalShadowLink.neck`: this part of the space.

## Main results

* `FundamentalShadowLink.continuous_neck`, `neck_injOn`: it is embedded.
* `FundamentalShadowLink.mk_mem_edgeSphere_iff`: its middle.
-/

noncomputable section

open Set

open scoped unitInterval

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The corner `0` is moved to the corner of an end. -/
def toCorner (e : Fin g × Fin 4) : Equiv.Perm (Fin 4) := Equiv.swap 0 e.2

theorem toCorner_zero (e : Fin g × Fin 4) : toCorner e 0 = e.2 := Equiv.swap_apply_left 0 e.2

/-- The sphere over an edge, moved into the block at one end for negative times and into the block
at the other end for positive ones. -/
def neck (e : Fin g × Fin 4) (x : ℝ × Pillow) : D.Space :=
  if x.1 ≤ 0 then D.slabRep e.1 (toCorner e) false (projIcc 0 1 zero_le_one (1 + x.1), x.2)
  else D.slabRep (D.partner e).1 (D.gluing e * toCorner e)
    (decide (Equiv.Perm.sign (D.gluing e) = 1)) (projIcc 0 1 zero_le_one (1 - x.1), x.2)

/-- The two slabs fit along the sphere. -/
theorem slabRep_one_eq (e : Fin g × Fin 4) (x : Pillow) :
    D.slabRep e.1 (toCorner e) false (1, x) =
      D.slabRep (D.partner e).1 (D.gluing e * toCorner e)
        (decide (Equiv.Perm.sign (D.gluing e) = 1)) (1, x) := by
  refine D.mk_eq_mk_iff.2 (Or.inr ⟨e.2, ?_, rfl, rfl, Or.inl ?_⟩)
  · rw [← toCorner_zero e]
    exact (permBlock_slab_zero _ _ _).trans (by norm_num)
  · simp only [acrossTriangle, flipLayer]
    split_ifs with h <;> simp [h]

theorem continuous_neck (e : Fin g × Fin 4) : Continuous (D.neck e) := by
  refine Continuous.if_le ((continuous_slabRep _ _ _).comp ?_) ((continuous_slabRep _ _ _).comp ?_)
    continuous_fst continuous_const fun x hx => ?_
  · exact (continuous_projIcc.comp (continuous_const.add continuous_fst)).prodMk continuous_snd
  · exact (continuous_projIcc.comp (continuous_const.sub continuous_fst)).prodMk continuous_snd
  · rw [hx, add_zero, sub_zero]
    exact (congrArg (fun t => D.slabRep _ _ _ (t, x.2)) (projIcc_right _)).trans
      ((D.slabRep_one_eq e x.2).trans (congrArg (fun t => D.slabRep _ _ _ (t, x.2))
        (projIcc_right _).symm))

variable {D}

/-- The points of a slab are different. -/
theorem slabRep_injective (e : Fin g × Fin 4) {π : Equiv.Perm (Fin 4)} (hπ : π 0 = e.2) (b : Bool) :
    Function.Injective (D.slabRep e.1 π b) := by
  intro x x' h
  rcases D.mk_eq_mk_iff.1 h with ⟨-, h2, h3⟩ | ⟨k, hk, h1, h2, -⟩
  · simp only at h2 h3
    obtain ⟨h6, h7⟩ := slab_injective (injective_permBlock _ h2)
    refine Prod.ext h6 ?_
    rw [← Pillow.ofLayer_base x.2, ← Pillow.ofLayer_base x'.2, Pillow.ofLayer_eq_iff]
    refine ⟨h7, h3.imp (fun h8 => ?_) fun h8 => exists_permBlock_slab_eq_zero_iff.1 h8⟩
    simpa using h8
  · exfalso
    simp only [acrossTriangle] at h1 h2 hk
    obtain rfl : k = π 0 := eq_of_permBlock_slab (t := x.1) (w := x.2.base) <| by
      rw [hk]
      norm_num
    rw [hπ] at h1 h2 hk
    have h3 : (D.partner e).2 = π 0 :=
      eq_of_permBlock_slab (t := x'.1) (w := x'.2.base) <| by
        rw [← h2, ← D.gluing_apply, permBlock_apply, hk]
        norm_num
    exact D.partner_ne e (Prod.ext h1 (h3.trans hπ))

/-- A point of the slab at one end off the sphere is not in the slab at the other end. -/
theorem slabRep_ne (e : Fin g × Fin 4) {π π' : Equiv.Perm (Fin 4)} (hπ : π 0 = e.2)
    (hπ' : π' 0 = (D.partner e).2) (b b' : Bool) {x x' : I × Pillow} (hx : x'.1 ≠ 1) :
    D.slabRep e.1 π b x ≠ D.slabRep (D.partner e).1 π' b' x' := by
  intro h
  rcases D.mk_eq_mk_iff.1 h with ⟨h1, h2, -⟩ | ⟨k, hk, -, h2, -⟩
  · simp only at h1 h2
    have h4 : π 0 = π' 0 := eq_of_permBlock_slab (t := x'.1) (w := x'.2.base) <| by
      rw [← h2, permBlock_slab_zero]
      linarith [x.1.2.1]
    exact D.partner_ne e (Prod.ext h1.symm (by rw [← hπ', ← h4, hπ]))
  · simp only [acrossTriangle] at h2 hk
    obtain rfl : k = π 0 := eq_of_permBlock_slab (t := x.1) (w := x.2.base) <| by
      rw [hk]
      norm_num
    rw [hπ] at h2 hk
    refine hx (Subtype.ext ?_)
    have h3 : (permBlock π' (slab x'.1 x'.2.base)).1 (π' 0) = 2 / 3 := by
      rw [← h2, hπ', ← D.gluing_apply, permBlock_apply, hk]
    rw [permBlock_slab_zero] at h3
    show (x'.1 : ℝ) = 1
    linarith

/-- **The neck is embedded.** -/
theorem neck_injOn (e : Fin g × Fin 4) : InjOn (D.neck e) {x | x.1 ∈ Ioo (-1 : ℝ) 1} := by
  have hσ : (D.gluing e * toCorner e) 0 = (D.partner e).2 := by
    rw [Equiv.Perm.mul_apply, toCorner_zero, D.gluing_apply]
  have h01 : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < t → projIcc 0 1 zero_le_one (1 - t) ≠ 1 := by
    intro t ht h0 h
    rw [projIcc_of_mem zero_le_one ⟨by linarith [ht.2], by linarith⟩] at h
    have : 1 - t = 1 := congrArg Subtype.val h
    linarith
  rintro ⟨t, x⟩ ht ⟨t', x'⟩ ht' h
  simp only [mem_ofPred_eq] at ht ht'
  unfold neck at h
  dsimp only at h
  split_ifs at h with h1 h2 h2
  · have h3 := slabRep_injective e (toCorner_zero e) _ h
    rw [projIcc_of_mem zero_le_one ⟨by linarith [ht.1], by linarith⟩,
      projIcc_of_mem zero_le_one ⟨by linarith [ht'.1], by linarith⟩] at h3
    have h4 := congrArg (fun y : I × Pillow => (y.1 : ℝ)) h3
    simp only [add_right_inj] at h4
    exact Prod.ext h4 (congrArg Prod.snd h3 :)
  · exact absurd h (slabRep_ne e (toCorner_zero e) hσ _ _ (h01 t' ht' (not_le.1 h2)))
  · exact absurd h.symm (slabRep_ne e (toCorner_zero e) hσ _ _ (h01 t ht (not_le.1 h1)))
  · have h3 := slabRep_injective (D.partner e) hσ _ h
    rw [projIcc_of_mem zero_le_one ⟨by linarith [ht.2], by linarith [not_le.1 h1]⟩,
      projIcc_of_mem zero_le_one ⟨by linarith [ht'.2], by linarith [not_le.1 h2]⟩] at h3
    have h4 := congrArg (fun y : I × Pillow => (y.1 : ℝ)) h3
    simp only [sub_right_inj] at h4
    exact Prod.ext h4 (congrArg Prod.snd h3 :)

variable (D)

/-- The sphere over an edge. -/
def edgeSphere (e : Fin g × Fin 4) : Set D.Space := range fun x => D.neck e (0, x)

/-- The sphere over an edge consists of the truncation triangles at its ends. -/
theorem mk_mem_edgeSphere_iff (e : Fin g × Fin 4) (y : Fin g × Block × Bool) :
    Quot.mk D.Glued y ∈ D.edgeSphere e ↔
      ∃ i, y.2.1.1 i = 2 / 3 ∧ ((y.1, i) = e ∨ (y.1, i) = D.partner e) := by
  have h0 : ∀ x, D.neck e (0, x) = D.slabRep e.1 (toCorner e) false (1, x) := fun x => by
    simp only [neck, le_refl, if_true, add_zero]
    exact congrArg (fun t => D.slabRep _ _ _ (t, x)) (projIcc_right _)
  have h1 : ∀ w, (permBlock (toCorner e) (slab 1 w)).1 e.2 = 2 / 3 := fun w => by
    rw [← toCorner_zero e]
    exact (permBlock_slab_zero _ _ _).trans (by norm_num)
  constructor
  · rintro ⟨x, hx⟩
    rcases D.mk_eq_mk_iff.1 ((h0 x).symm.trans hx) with ⟨h2, h3, -⟩ | ⟨k, hk, h2, h3, -⟩
    · exact ⟨e.2, h3 ▸ h1 _, Or.inl (Prod.ext h2.symm rfl)⟩
    · simp only [acrossTriangle] at h2 h3 hk
      obtain rfl : k = e.2 := eq_of_eq_two_thirds _ hk (h1 _)
      refine ⟨(D.partner e).2, ?_, Or.inr (Prod.ext h2.symm rfl)⟩
      rw [← h3, ← D.gluing_apply, permBlock_apply, h1]
  · have key : ∀ (p : Block) (b : Bool), p.1 e.2 = 2 / 3 →
        Quot.mk D.Glued (e.1, p, b) ∈ D.edgeSphere e := fun p b hp => by
      obtain ⟨w, rfl⟩ := exists_permBlock_slab_one_eq (π := toCorner e)
        ((congrArg p.1 (toCorner_zero e)).trans hp)
      refine ⟨Pillow.ofLayer b w, (h0 _).trans (D.mk_eq_mk_iff.2 (Or.inl ⟨rfl, rfl, ?_⟩))⟩
      rcases (Pillow.ofLayer_eq_iff.1 (Pillow.ofLayer_base (Pillow.ofLayer b w))).2 with h | h
      · left
        simpa using h
      · exact Or.inr (exists_permBlock_slab_eq_zero_iff.2 h)
    obtain ⟨v, p, b⟩ := y
    rintro ⟨i, hi, rfl | h⟩
    · exact key p b hi
    · have h2 : D.partner (v, i) = e := by rw [h, D.partner_partner]
      rw [show Quot.mk D.Glued (v, p, b) = Quot.mk D.Glued (D.acrossTriangle (v, p, b) i) from
        D.mk_eq_mk_iff.2 (Or.inr ⟨i, hi, rfl, rfl, Or.inl rfl⟩)]
      subst h2
      refine key _ _ ?_
      show (permBlock (D.gluing (v, i)) p).1 (D.partner (v, i)).2 = 2 / 3
      rw [← D.gluing_apply, permBlock_apply]
      exact hi

end FundamentalShadowLink
