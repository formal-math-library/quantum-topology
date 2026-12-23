/-
Surgery on the round circle of framing one gives the cube back.
-/
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.RingBlowDown
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.Placement
import Canon.Lemmas.FiniteTypeFoundations.Topology.Presentation.MatchedCollars
import Canon.Lemmas.Topology.GluedSpace

/-!
# Blowing down a circle of framing one

The solid torus that replaces a tube of framing one round the ring of the cube fits back into the
cube, once the cube is cut along the disc of the ring and turned fully on one side of it.

## Main results

* `StatementNotions.exists_homeomorph_blowDown`: gluing in the solid torus gives the cube.
* `StatementNotions.exists_attachingMap_blowDown`: so does attaching a 2-handle to a collar.
-/

open FiniteTypeFoundations Metric Set Topology
open scoped unitInterval Real

noncomputable section

namespace StatementNotions

theorem ringGlue_mem_openCube (p) : ringGlue p ∈ openCube := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1
  have e := ringGlue_exp (θ / (2 * π)) p.2
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hθ] at e
  rw [e]
  exact ringTube_interior _ ((mem_closedBall_zero_iff.1 p.2.2).trans one_le_two)

/-- **Blowing down**: if the tube round the ring is replaced by a solid torus whose discs are
bounded by the parallels of framing one, the cube comes back. -/
theorem exists_homeomorph_blowDown {W : Type} [TopologicalSpace W] [T2Space W]
    {f : standardCube → W} {d : closedBall (0 : ℂ) 1 × Circle → W}
    (hf : Continuous f) (hi : Function.Injective f) (hd : Continuous d) (hdi : Function.Injective d)
    (hg : ∀ q u b, f q = d (u, b) ↔
      ∃ t : ℝ, (u : ℂ) = Circle.exp (2 * π * t) ∧ (q : Space) = ringTwistTube (t, b)) :
    ∃ e : standardCube ≃ₜ ↥(f '' {q | 1 / 12 ≤ ‖ringCoord (q : Space)‖} ∪ range d),
      ∀ q : standardCube, (q : Space) ∉ openCube → (e q : W) = f q := by
  let X := {q : standardCube | 1 / 12 ≤ ‖ringCoord (q : Space)‖} ⊕ Circle × closedBall (0 : ℂ) 1
  let u : X → standardCube := Sum.elim (fun q => ⟨discTwist q.1, discTwist_mem_cube q.1.2⟩)
    fun p => ⟨blowDownTorus p, openCube_subset_standardCube (ringGlue_mem_openCube _)⟩
  let v : X → W := Sum.elim (fun q => f q) fun p => d (p.2, p.1)
  have : CompactSpace {q : standardCube | 1 / 12 ≤ ‖ringCoord (q : Space)‖} :=
    isCompact_iff_compactSpace.1 (isClosed_le continuous_const
      (continuous_ringCoord.comp continuous_subtype_val).norm).isCompact
  have hX {t : ℝ} {p : Circle × closedBall (0 : ℂ) 1} (ht : (p.2 : ℂ) = Circle.exp (2 * π * t)) :
      discTwist (ringTwistTube (t, p.1)) = blowDownTorus p := by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1
    rw [← hθ, discTwist_ringTwistTube]
    exact congrArg blowDownTorus (Prod.ext hθ (Subtype.ext ht.symm))
  have hmix (q : {q : standardCube | 1 / 12 ≤ ‖ringCoord (q : Space)‖}) (p) :
      u (.inl q) = u (.inr p) ↔ v (.inl q) = v (.inr p) := by
    refine Iff.trans ?_ (hg q p.2 p.1).symm
    constructor
    · intro e
      have e' : discTwist (q : standardCube) = blowDownTorus p := congrArg Subtype.val e
      have h1 : 1 / 12 ≤ ‖ringCoord (q : standardCube)‖ := q.2
      rw [← ringCoord_discTwist, e', ringCoord_blowDownTorus] at h1
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨p.2, mem_sphere_zero_iff_norm.2
        (le_antisymm (mem_closedBall_zero_iff.1 p.2.2) (by linarith))⟩
      have ht : (p.2 : ℂ) = Circle.exp (2 * π * (θ / (2 * π))) := by
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hθ]
      exact ⟨_, ht, discTwist_injective (e'.trans (hX ht).symm)⟩
    · rintro ⟨t, ht, hq⟩
      exact Subtype.ext ((congrArg discTwist hq).trans (hX ht))
  have huv (x y : X) : u x = u y ↔ v x = v y := by
    rcases x with q | p <;> rcases y with q' | p'
    · exact ⟨fun e => congrArg (v ∘ .inl) (Subtype.ext (Subtype.ext (discTwist_injective
        (congrArg Subtype.val e :)))), fun e => congrArg (u ∘ .inl) (Subtype.ext (hi e))⟩
    · exact hmix q p'
    · exact eq_comm.trans ((hmix q' p).trans eq_comm)
    · refine ⟨fun e => congrArg (v ∘ .inr) (blowDownTorus_injective (congrArg Subtype.val e :)),
        fun e => congrArg (u ∘ .inr) ?_⟩
      obtain ⟨e1, e2⟩ := Prod.mk.inj (hdi e)
      exact Prod.ext e2 e1
  have hv : ∀ x, v x ∈ f '' {q | 1 / 12 ≤ ‖ringCoord (q : Space)‖} ∪ range d := by
    rintro (q | p)
    exacts [Or.inl ⟨q, q.2, rfl⟩, Or.inr ⟨_, rfl⟩]
  obtain ⟨e, he⟩ := exists_homeomorph_of_surjective (u := u)
    (v := fun x => (⟨v x, hv x⟩ : ↥(f '' {q | 1 / 12 ≤ ‖ringCoord (q : Space)‖} ∪ range d)))
    (((continuousOn_discTwist.comp_continuous (by fun_prop) fun q => q.2).subtype_mk _).sumElim
      (continuous_blowDownTorus.subtype_mk _))
    ((Continuous.sumElim (by fun_prop) (by fun_prop)).subtype_mk _)
    (fun x => by
      by_cases hx : ‖ringCoord (x : Space)‖ ≤ 1 / 12
      · exact (exists_blowDownTorus hx).imp' .inr fun p hp => Subtype.ext hp
      · obtain ⟨q, hq⟩ := exists_discTwist_eq (x : Space)
        have hq' : q ∈ standardCube := by
          have hx := x.2
          unfold discTwist at hq
          split_ifs at hq with h
          · rw [← hq] at hx
            refine ⟨?_, (turnAxis_radius _ q).2 ▸ hx.2.1, ?_⟩ <;>
              exact (sq_le_one_iff_abs_le_one _).1 (by nlinarith)
          · exact hq ▸ hx
        refine ⟨.inl ⟨⟨q, hq'⟩, ?_⟩, Subtype.ext hq⟩
        show 1 / 12 ≤ ‖ringCoord q‖
        rw [← ringCoord_discTwist q, hq]
        exact (not_le.1 hx).le)
    (by
      rintro ⟨_, ⟨q, hq, rfl⟩ | ⟨p, rfl⟩⟩
      exacts [⟨.inl ⟨q, hq⟩, rfl⟩, ⟨.inr (p.2, p.1), rfl⟩])
    fun x y => (huv x y).trans Subtype.mk_eq_mk.symm
  refine ⟨e, fun q hq => ?_⟩
  have hfar : 1 / 12 ≤ ‖ringCoord (q : Space)‖ := not_lt.1 fun h => hq (by
    obtain ⟨p, hp, -⟩ := exists_ringGlue h.le
    exact hp ▸ ringGlue_mem_openCube p)
  have hu : u (.inl ⟨q, hfar⟩) = q := by
    refine Subtype.ext ?_
    show discTwist (q : Space) = q
    unfold discTwist
    split_ifs with h
    · have h1 : |(q : Space) 1| = 1 := le_antisymm q.2.2.1 (not_lt.1 fun h1 => hq
        ⟨(sq_lt_one_iff_abs_lt_one _).1 (by nlinarith), h1,
          (sq_lt_one_iff_abs_lt_one _).1 (by nlinarith)⟩)
      rcases eq_or_eq_neg_of_abs_eq h1 with hy | hy <;> rw [hy]
      · rw [Real.arccos_of_le_neg_one (by norm_num)]
        exact PiLp.ext fun k => by fin_cases k <;> simp [turnAxis]
      · rw [Real.arccos_of_one_le (by norm_num)]
        exact PiLp.ext fun k => by fin_cases k <;> simp [turnAxis]
    · rfl
  exact (congrArg (fun x => (e x : W)) hu.symm).trans (congrArg Subtype.val (he _))

/-- The tube of framing one round the ring, turned by `ζ`, as the attaching map of a 2-handle on a
collar of the cube: what is left of the front of the collar and the free part of the handle together
are the cube again. -/
theorem exists_attachingMap_blowDown {B : Set Space} (hB : B = standardCube) {ι : Type}
    [TopologicalSpace ι] [Subsingleton ι] (i₀ : ι) (ζ : Circle) :
    ∃ τ : ι × Circle × closedBall (0 : ℂ) 1 → B,
      (∀ i (t : ℝ) w, (τ (i, Circle.exp (2 * π * t), w) : Space) = ringTwistTube (t, ζ * w)) ∧
      let f : B → GluedSpace (fun p => ((τ p, 1) : B × I)) fun p => ((p.1,
        ⟨p.2.1, mem_closedBall_zero_iff.2 p.2.1.norm_coe.le⟩, p.2.2) :
          ι × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) := fun q => GluedSpace.inl _ _ (q, 1)
      ∃ e : standardCube ≃ₜ ↥(f '' {q | ∀ i a b, τ (i, a, b) = q → ‖(b : ℂ)‖ = 1} ∪
          GluedSpace.inr _ _ '' {p | ‖(p.2.2 : ℂ)‖ = 1}),
        ∀ (q : standardCube) (q' : B), (q : Space) ∉ openCube → (q' : Space) = q →
          (e q).1 = f q' := by
  subst hB
  let rim (b : Circle) : closedBall (0 : ℂ) 1 := ⟨b, mem_closedBall_zero_iff.2 b.norm_coe.le⟩
  let turn (z : Circle) (w : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 := ⟨z * w, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 w.2⟩
  have norm_turn (z w) : ‖(turn z w : ℂ)‖ = ‖(w : ℂ)‖ := by
    rw [norm_mul, Circle.norm_coe, one_mul]
  have turn_turn (z w) : turn z⁻¹ (turn z w) = w :=
    Subtype.ext (inv_mul_cancel_left₀ z.coe_ne_zero _)
  let τ : ι × Circle × closedBall (0 : ℂ) 1 → standardCube :=
    fun p => ⟨ringGlue (p.2.1, turn (p.2.1 * ζ) p.2.2),
      openCube_subset_standardCube (ringGlue_mem_openCube _)⟩
  have hτ : Continuous τ := (continuous_ringGlue.comp (by fun_prop)).subtype_mk _
  have hτi : Function.Injective τ := fun p q e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ringGlue_injective (congrArg Subtype.val e :))
    have e3 := congrArg (turn (p.2.1 * ζ)⁻¹) e2
    rw [← e1, turn_turn, turn_turn] at e3
    exact Prod.ext (Subsingleton.elim _ _) (Prod.ext e1 e3)
  have hτu (i) (u : ℝ) (w) :
      (τ (i, Circle.exp (2 * π * u), w) : Space) = ringTwistTube (u, ζ * w) :=
    (ringGlue_exp u _).trans (congrArg (fun x => ringTube (u, x)) (mul_assoc _ _ _))
  have hτb (i) (t : ℝ) (b : Circle) :
      (τ (i, Circle.exp (2 * π * t), rim (ζ⁻¹ * b)) : Space) = ringTwistTube (t, b) :=
    (hτu i t _).trans (congrArg (fun x => ringTwistTube (t, x))
      (congrArg Subtype.val (mul_inv_cancel_left ζ b)))
  have ha := (hτ.prodMk (continuous_const (y := (1 : I)))).isClosedEmbedding
    fun p q e => hτi (Prod.mk.inj e).1
  let s (p : ι × Circle × closedBall (0 : ℂ) 1) : ι × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 :=
    (p.1, rim p.2.1, p.2.2)
  have hb : IsClosedEmbedding s := Continuous.isClosedEmbedding (by fun_prop) fun p q e => by
    simp only [s, rim, Prod.mk.injEq, Subtype.mk.injEq] at e
    exact Prod.ext e.1 (Prod.ext (Circle.ext e.2.1) e.2.2)
  have := GluedSpace.t2Space ha hb
  obtain ⟨e, he⟩ := exists_homeomorph_blowDown
    (f := fun q => GluedSpace.inl (fun p => (τ p, 1)) s (q, (1 : I)))
    (d := fun p => GluedSpace.inr _ _ (i₀, p.1, rim (ζ⁻¹ * p.2)))
    (GluedSpace.continuous_inl.comp (by fun_prop))
    (fun p q e => (Prod.mk.inj (GluedSpace.inl_injective ha.injective hb.injective e)).1)
    (GluedSpace.continuous_inr.comp (by fun_prop))
    (fun p q e => by
      obtain ⟨-, e'⟩ := Prod.mk.inj (GluedSpace.inr_injective ha.injective hb.injective e)
      obtain ⟨e1, e2⟩ := Prod.mk.inj e'
      exact Prod.ext e1 (mul_left_cancel (Circle.ext (congrArg Subtype.val e2 :))))
    (fun q u b => by
      refine (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).trans ⟨?_, ?_⟩
      · rintro ⟨⟨i, z, w⟩, hp, hu⟩
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
        simp only [s, Prod.mk.injEq] at hu hp
        obtain ⟨-, hu, rfl⟩ := hu
        have hθ : 2 * π * (θ / (2 * π)) = θ := mul_div_cancel₀ _ Real.two_pi_pos.ne'
        refine ⟨θ / (2 * π), by rw [hθ, hu], ?_⟩
        rw [← hτb i, hθ]
        exact congrArg Subtype.val hp.1
      · rintro ⟨t, ht, hq⟩
        exact ⟨(i₀, Circle.exp (2 * π * t), rim (ζ⁻¹ * b)),
          Prod.ext (Subtype.ext (hq.trans (hτb _ t b).symm)) rfl,
          Prod.ext rfl (Prod.ext (Subtype.ext ht) rfl)⟩)
  refine ⟨τ, hτu, e.trans (Homeomorph.setCongr (congrArg₂ _ (congrArg _ ?_) ?_)),
    fun q q' hq h => (he q hq).trans (by rw [Subtype.ext h])⟩
  · ext q
    constructor
    · intro (h1 : 1 / 12 ≤ ‖ringCoord (q : Space)‖) i a b e
      refine le_antisymm (mem_closedBall_zero_iff.1 b.2) ?_
      rw [← show ringGlue (a, turn (a * ζ) b) = q from congrArg Subtype.val e, ringCoord_ringGlue,
        norm_div, norm_turn, Complex.norm_ofNat] at h1
      linarith
    · refine fun hq => not_lt.1 fun h : ‖ringCoord (q : Space)‖ < 1 / 12 => ?_
      obtain ⟨⟨a, b⟩, hp, hp'⟩ := exists_ringGlue h.le
      have hb := turn_turn (a * ζ)⁻¹ b
      rw [inv_inv] at hb
      have h1 := hq i₀ a _ (Subtype.ext ((congrArg (fun w => ringGlue (a, w)) hb).trans hp))
      rw [norm_turn, hp', norm_mul, Complex.norm_ofNat] at h1
      linarith
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      exact ⟨_, Circle.norm_coe _, rfl⟩
    · rintro _ ⟨⟨i, a, b⟩, hb, rfl⟩
      exact ⟨(a, ζ * ⟨b, mem_sphere_zero_iff_norm.2 hb⟩), congrArg _
        (Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (congrArg rim (inv_mul_cancel_left ζ _))))⟩

end StatementNotions

end
