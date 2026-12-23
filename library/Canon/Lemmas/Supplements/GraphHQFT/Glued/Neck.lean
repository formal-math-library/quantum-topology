/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Glued.Manifold
import Canon.Lemmas.Supplements.GraphHQFT.Glued.Twist
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Bead
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Prolong

/-!
# Coupons between two glued ribbon graphs

The manifolds of two coloured cobordisms are glued along collars of a surface that follow the arcs
of both.  At every marked point of the surface there is a coupon across it, to which these arcs are
attached.

## Main definitions

* `Supplements.GraphHQFT.Neck`: the glued manifold with the collars.
* `Supplements.GraphHQFT.Neck.bead`: the coupon at a marked point.

## Main results

* `Supplements.GraphHQFT.nonempty_neck`: the gluing exists.
* `Supplements.GraphHQFT.Neck.isThick_bead`: the coupons are thickened strata.
* `Supplements.GraphHQFT.Neck.bead_joint`: arcs are attached to them.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory TensorCat HQFT Manifold Clasper
open FurtherTheory.GraphHQFT RibbonGraphB
open FurtherTheorems.GraphHQFT (unitTile inward inward_inward inward_mem contDiff_inward IsRegularAt
  lift contDiff_lift det_fderiv_lift)
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} (P : ColouredCobordism L M) (R : ColouredCobordism M N)

section Range

variable {Q : ColouredXGraph S φ} {o : Bool} {f : M.EndIso Q o} {T : M.marks → ℝ × ℝ → M.M}
  (c : f.Collar T) {p : ℝ × ℝ × ℝ}

include c

/-- An arc meets a surface only in its ends there. -/
theorem arc_notMem_range {r : Fin Q.graph.arcs} (hp : p ∈ box)
    (h : ∀ a, (f.tip a).1 = r → p.2.1 ≠ level (f.tip a).2) : Q.graph.arc r p ∉ range f.toFun := by
  rintro ⟨m, hm⟩
  obtain ⟨a, ha, -, hd⟩ := c.exists_of_map_eq _ _ r p hp ((c.map_zero m).trans hm)
  refine h a ha (hd.trans ?_)
  rw [halfLineCoord_mk_of_nonneg le_rfl, c.height_zero]
  cases (f.tip a).2 <;> simp [inward, level]

/-- A coupon does not meet the surface. -/
theorem coupon_notMem_range (d : Fin Q.graph.coupons) (hp : p ∈ box) :
    Q.graph.coupon d p ∉ range f.toFun := by
  rintro ⟨m, hm⟩
  exact c.notMem_coupon (halfLineMk 0) m d ⟨p, hp, ((c.map_zero m).trans hm).symm⟩

end Range

/-- **The manifolds of two coloured cobordisms, glued** along collars of the surface between them
that follow the arcs of both. -/
structure Neck where
  /-- The squares in which arcs end. -/
  twist : Twist (sideEnd P R)
  /-- The collars. -/
  collar : ∀ b, (sideEnd P R b).Collar (twist.tile b)
  /-- The glued manifold. -/
  bare : XCobordism.{0} PUnit.{1} PUnit.unit 2
  /-- It is glued from both manifolds. -/
  gluing : XCobordism.Gluing P.bare R.bare bare (seam P R)
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
    (bicollar fun b => sideMap gluing b ∘ (collar b).map)

theorem nonempty_neck : Nonempty (Neck P R) := by
  obtain ⟨D⟩ := nonempty_twist (sideEnd P R)
  have c := fun b => ((sideEnd P R b).nonempty_collar (D.endsIn b)).some
  obtain ⟨W, g, h⟩ := exists_bicollar P R (fun b => (c b).isLocalDiffeomorph)
    (fun b => (c b).injective) fun b => (c b).map_zero
  exact ⟨⟨D, c, W, g, h⟩⟩

namespace Neck

variable {P R} (D : Neck P R)

/-- The two-sided collar, along which the surface is turned by the isotopy. -/
def tube (p : ℝ × M.M) : D.bare.W :=
  bicollar (fun b => sideMap D.gluing b ∘ (D.collar b).map)
    (p.1, D.twist.isotopy.toFun (p.1 + 1 / 2) p.2)

theorem isLocalDiffeomorph_tube :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ D.tube := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      fun p : ℝ × M.M => (p.1 + 1 / 2, p.2) :=
    (contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst |>.prodMk contMDiff_snd
  let e : (ℝ × M.M) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × M.M) :=
    { toFun := fun p => (p.1, D.twist.isotopy.toFun (p.1 + 1 / 2) p.2)
      invFun := fun p => (p.1, D.twist.isotopy.invFun (p.1 + 1 / 2) p.2)
      left_inv := fun p => Prod.ext rfl (D.twist.isotopy.left_inv _ _)
      right_inv := fun p => Prod.ext rfl (D.twist.isotopy.right_inv _ _)
      contMDiff_toFun := contMDiff_fst.prodMk (D.twist.isotopy.contMDiff_toFun.comp hs)
      contMDiff_invFun := contMDiff_fst.prodMk (D.twist.isotopy.contMDiff_invFun.comp hs) }
  exact fun p => (e.isLocalDiffeomorph p).comp _ _ (D.isLocalDiffeomorph _)

theorem tube_eq (b : Bool) {t : ℝ} (ht : 0 ≤ cond b t (-t)) (m : M.M) : D.tube (t, m) =
    sideMap D.gluing b ((D.collar b).map
      (halfLineMk (cond b t (-t)), D.twist.isotopy.toFun (t + 1 / 2) m)) :=
  bicollar_sideMap D.gluing (fun b => (D.collar b).map_zero) b ht _

/-- A point of the two-sided collar on the side `b` is on this side of it. -/
theorem exists_of_tube_eq {b : Bool} {t : ℝ} {m : M.M} {w : (half P R b).space.W}
    (h : D.tube (t, m) = sideMap D.gluing b w) : 0 ≤ cond b t (-t) ∧
      (D.collar b).map (halfLineMk (cond b t (-t)), D.twist.isotopy.toFun (t + 1 / 2) m) = w := by
  by_cases ht : 0 ≤ cond b t (-t)
  · exact ⟨ht, (isClosedEmbedding_sideMap D.gluing b).injective ((D.tube_eq b ht m).symm.trans h)⟩
  · have ht' : 0 < cond (!b) t (-t) := by cases b <;> simpa using ht
    rw [D.tube_eq _ ht'.le] at h
    obtain ⟨m', -, h'⟩ := exists_sideEnd_eq D.gluing h.symm
    have h₁ := congrArg (fun q : EuclideanHalfSpace 1 × M.M => halfLineCoord q.1)
      ((D.collar !b).injective (((D.collar !b).map_zero m').trans h'))
    rw [halfLineCoord_mk_of_nonneg le_rfl, halfLineCoord_mk_of_nonneg ht'.le] at h₁
    exact (ht'.ne h₁).elim

theorem injective_tube : Injective D.tube := by
  rintro ⟨t, m⟩ ⟨t', m'⟩ h
  obtain ⟨b, hb⟩ : ∃ b : Bool, 0 ≤ cond b t (-t) := by
    rcases le_total 0 t with h | h
    exacts [⟨true, h⟩, ⟨false, neg_nonneg.2 h⟩]
  obtain ⟨hb', h⟩ := D.exists_of_tube_eq (h.symm.trans (D.tube_eq b hb m))
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ((D.collar b).injective h)
  have h₁ := congrArg halfLineCoord h₁
  rw [halfLineCoord_mk_of_nonneg hb, halfLineCoord_mk_of_nonneg hb'] at h₁
  obtain rfl : t' = t := by
    cases b
    exacts [neg_injective h₁, h₁]
  exact Prod.ext rfl ((D.twist.isotopy.diffeo _).injective h₂).symm

/-- The lines over the squares run in the arcs, if they are not near the surface. -/
theorem tube_square (b : Bool) (a : M.marks) {q : ℝ × ℝ} (hq : q ∈ unitTile) {t : ℝ}
    (ht : 1 / 2 ≤ cond b t (-t)) : D.tube (t, D.twist.square a ((1 + q.1) / 3, q.2)) =
      sideMap D.gluing b ((half P R b).graph.arc ((sideEnd P R b).tip a).1 (q.1,
        inward ((sideEnd P R b).tip a).2 ((D.collar b).height (cond b t (-t))), q.2)) := by
  have ht₀ : 0 ≤ cond b t (-t) := by linarith
  have h : D.twist.isotopy.toFun (t + 1 / 2) (D.twist.tile false a q) = D.twist.tile b a q := by
    cases b
    · exact D.twist.isotopy_of_le _ (by linarith [show 1 / 2 ≤ -t from ht]) _
    · exact D.twist.isotopy_of_ge _ (by linarith [show 1 / 2 ≤ t from ht]) a q hq
  rw [D.tube_eq b ht₀, D.twist.square_eq a q hq, h, (D.collar b).map_square a q hq,
    halfLineCoord_mk_of_nonneg ht₀]

/-- **The coupon at a marked point.** -/
def bead (a : M.marks) (p : ℝ × ℝ × ℝ) : D.bare.W :=
  D.tube (2 * p.2.1 - 1, D.twist.square a (inward (!M.sign a) p.1, p.2.2))

theorem mem_dom (a : M.marks) (ε : Bool) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) : (inward ε s, z) ∈ D.twist.dom a :=
  D.twist.subset_dom a ⟨inward_mem hs, hz⟩

theorem eq_of_bead_eq {a a' : M.marks} {p p' : ℝ × ℝ × ℝ} (hp : p ∈ box) (hp' : p' ∈ box)
    (h : D.bead a p = D.bead a' p') : a = a' ∧ p = p' := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (D.injective_tube h)
  have hq := D.mem_dom a (!M.sign a) hp.1 hp.2.2
  have hq' := D.mem_dom a' (!M.sign a') hp'.1 hp'.2.2
  obtain rfl : a = a' := by_contra fun ha => (D.twist.disjoint ha).ne_of_mem
    (mem_image_of_mem _ hq) (mem_image_of_mem _ hq') h₂
  obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 (D.twist.injOn a hq hq' h₂)
  have h₃ : inward (!M.sign a) p.1 = inward (!M.sign a) p'.1 := h₃
  have h₁ : 2 * p.2.1 - 1 = 2 * p'.2.1 - 1 := h₁
  exact ⟨rfl, Prod.ext (by rw [← inward_inward (!M.sign a) p.1, h₃, inward_inward])
    (Prod.ext (by linarith) h₄)⟩

/-- **An arc is attached to the coupon**: this continues it up to the surface between both
manifolds. -/
theorem bead_joint (b : Bool) (a : M.marks) {s z t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) (ht : |t| < 1 / 12) :
    let d := (sideEnd P R b).tip a
    D.bead a (joint 1 0 d.2 b s t z) = sideMap D.gluing b ((half P R b).graph.arc d.1
      (s, inward d.2 ((D.collar b).height (1 + 6 * inward d.2 (level d.2 + t))), z)) := by
  intro d
  have hσ : (!M.sign a) = (d.2 == b) := by
    rw [(sideEnd P R b).sign_eq]
    cases d.2 <;> cases b <;> rfl
  have key : joint 1 0 d.2 b s t z = (inward (d.2 == b) ((1 + s) / 3),
      (1 + cond b 1 (-1) * (1 + 6 * inward d.2 (level d.2 + t))) / 2, z) := by
    cases d.2 <;> cases b <;>
      simp [joint, FieldTheoryResults.SurgeryHQFT.portPlace, inward, level] <;> constructor <;> ring
  have hu : |inward d.2 (level d.2 + t)| < 1 / 12 := by
    cases d.2 <;> simpa [inward, level] using ht
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hu
  set u : ℝ := 1 + 6 * inward d.2 (level d.2 + t) with hu
  have hv : cond b (cond b 1 (-1) * u) (-(cond b 1 (-1) * u)) = u := by cases b <;> simp
  rw [key, bead, hσ, inward_inward, mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_left,
    D.tube_square b a (q := (s, z)) ⟨hs, hz⟩ (hv.symm ▸ by linarith), hv]

theorem strictMono_height (b : Bool) : StrictMono (D.collar b).height :=
  strictMono_of_deriv_pos (D.collar b).deriv_height_pos

/-- The coupon meets an arc only near an end of it, and not beyond the place where the arc is
attached, if it is. -/
theorem exists_of_bead_eq_arc {b : Bool} {a : M.marks} {p q : ℝ × ℝ × ℝ}
    {r : Fin (half P R b).graph.arcs} (hp : p ∈ box) (hq : q ∈ box)
    (h : D.bead a p = sideMap D.gluing b ((half P R b).graph.arc r q)) :
    ∃ a', ((sideEnd P R b).tip a').1 = r ∧
      inward ((sideEnd P R b).tip a').2 q.2.1 ≤ (D.collar b).height 1 ∧
      ((D.collar b).height 1 ≤ inward ((sideEnd P R b).tip a').2 q.2.1 → a' = a) := by
  obtain ⟨ht, h⟩ := D.exists_of_tube_eq h
  obtain ⟨a', ha, hT, hd⟩ := (D.collar b).exists_of_map_eq _ _ _ q hq h
  have hd : inward ((sideEnd P R b).tip a').2 q.2.1 =
      (D.collar b).height (cond b (2 * p.2.1 - 1) (-(2 * p.2.1 - 1))) := by
    rw [hd, inward_inward, halfLineCoord_mk_of_nonneg ht]
  have h₁ : cond b (2 * p.2.1 - 1) (-(2 * p.2.1 - 1)) ≤ 1 := by
    cases b
    · show -(2 * p.2.1 - 1) ≤ 1
      linarith [hp.2.1.1]
    · show 2 * p.2.1 - 1 ≤ 1
      linarith [hp.2.1.2]
  refine ⟨a', ha, hd.trans_le ((D.strictMono_height b).monotone h₁), fun h₂ => ?_⟩
  have h₁ := h₁.antisymm ((D.strictMono_height b).le_iff_le.1 (h₂.trans_eq hd))
  have hq' : (q.1, q.2.2) ∈ unitTile := ⟨hq.1, hq.2.2⟩
  have h₃ : D.twist.tile false a' (q.1, q.2.2) =
      D.twist.square a (inward (!M.sign a) p.1, p.2.2) := by
    cases b
    · rw [hT]
      exact D.twist.isotopy_of_le _ (by linarith [show -(2 * p.2.1 - 1) = 1 from h₁]) _
    · refine (D.twist.isotopy.diffeo (2 * p.2.1 - 1 + 1 / 2)).injective (Eq.trans ?_ hT)
      exact D.twist.isotopy_of_ge _ (by linarith [show 2 * p.2.1 - 1 = 1 from h₁]) a' _ hq'
  rw [← D.twist.square_eq a' _ hq'] at h₃
  exact by_contra fun ha => (D.twist.disjoint ha).ne_of_mem
    (mem_image_of_mem _ (D.mem_dom a' false ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩ hq.2.2))
    (mem_image_of_mem _ (D.mem_dom a _ hp.1 hp.2.2)) h₃

theorem bead_ne_coupon {b : Bool} {a : M.marks} {p q : ℝ × ℝ × ℝ} (hq : q ∈ box)
    (c : Fin (half P R b).graph.coupons) :
    D.bead a p ≠ sideMap D.gluing b ((half P R b).graph.coupon c q) := fun h =>
  (D.collar b).notMem_coupon _ _ c ⟨q, hq, (D.exists_of_tube_eq h).2.symm⟩

theorem bead_ne_point {b : Bool} {a : M.marks} {p : ℝ × ℝ × ℝ} {w : (half P R b).space.W}
    (hw : w ∈ (half P R b).points) : D.bead a p ≠ sideMap D.gluing b w := fun h =>
  (D.collar b).notMem_points _ _ ((D.exists_of_tube_eq h).2 ▸ hw)

/-- The coupon contains no base points of the surface. -/
theorem bead_ne_basepoint {a : M.marks} {p : ℝ × ℝ × ℝ} (hp : p ∈ box) {m : M.M}
    (hm : m ∈ M.basepoints) : D.bead a p ≠ D.gluing.j₀ (P.target.toFun m) := fun h => by
  obtain ⟨ht, h⟩ := D.exists_of_tube_eq (b := false) h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ((D.collar false).injective
    (h.trans ((D.collar false).map_zero m).symm))
  have h₁ := congrArg halfLineCoord h₁
  rw [halfLineCoord_mk_of_nonneg ht, halfLineCoord_mk_of_nonneg le_rfl] at h₁
  have h₁ : 2 * p.2.1 - 1 = 0 := neg_eq_zero.1 h₁
  rw [h₁, zero_add] at h₂
  exact D.twist.notMem_basepoints a (inward (!M.sign a) p.1, p.2.2) ⟨inward_mem hp.1, hp.2.2⟩
    ((congrArg (· ∈ M.basepoints) h₂).mpr hm)

theorem isRegularAt_sideMap {b : Bool} {f : ℝ × ℝ × ℝ → (half P R b).space.W} {p : ℝ × ℝ × ℝ}
    (hf : IsRegularAt f p) (hp : f p ∉ range (sideEnd P R b).toFun) :
    IsRegularAt (W := D.bare.toCobordism) (sideMap D.gluing b ∘ f) p :=
  have h := isLocalDiffeomorphAt_sideMap D.gluing hp
  ⟨hf.1.comp _ _ h.1, h.2.neg.comp hf.2 (h.1.contMDiffAt.mdifferentiableAt (by simp))
    (hf.1.contMDiffAt.mdifferentiableAt (by simp))⟩

/-- The coupon is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_bead (a : M.marks) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (D.bead a) p := by
  have hi := contDiff_inward (!M.sign a)
  let e : (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
    { toFun := fun p => (2 * p.2.1 - 1, inward (!M.sign a) p.1, p.2.2)
      invFun := fun q => (inward (!M.sign a) q.2.1, (q.1 + 1) / 2, q.2.2)
      left_inv := fun p => Prod.ext (inward_inward _ _) (Prod.ext (by simp) rfl)
      right_inv := fun q => Prod.ext (by simp; ring) (Prod.ext (inward_inward _ _) rfl)
      contMDiff_toFun := by
        refine ContMDiff.prodMk (ContDiff.contMDiff ?_) (ContDiff.contMDiff ?_)
        · fun_prop
        · exact (hi.comp contDiff_fst).prodMk (by fun_prop)
      contMDiff_invFun := by
        refine ContMDiff.prodMk_space ?_ (ContMDiff.prodMk_space ?_ ?_)
        · exact (hi.comp contDiff_fst).contMDiff.comp contMDiff_snd
        · exact (show ContDiff ℝ ∞ fun t : ℝ => (t + 1) / 2 by fun_prop).contMDiff.comp
            contMDiff_fst
        · exact contDiff_snd.contMDiff.comp contMDiff_snd }
  have h₁ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (Prod.map id (D.twist.square a)) (e p) :=
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap
      (D.twist.isLocalDiffeomorphAt a _ (D.mem_dom a _ hp.1 hp.2.2))
  exact (e.isLocalDiffeomorph p).comp _ _ (h₁.comp _ _ (D.isLocalDiffeomorph_tube _))

/-- **The coupon is a thickened stratum.** -/
theorem isThick_bead (a : M.marks) : IsThick D.bare.toCobordism ∅ (D.bead a) := by
  let d := P.target.tip a
  let κ := (D.collar false).height
  have hκ := (D.collar false).contDiff_height
  have hκd := (D.collar false).deriv_height_pos
  have hκ₀ : 0 < κ (3 / 4) :=
    (D.collar false).height_zero.symm.trans_lt (D.strictMono_height false (by norm_num))
  have hκ₁ : κ (3 / 4) < 1 / 2 := (D.collar false).height_lt _
  -- the orientation at a point in an arc
  have h₀ : IsRegularAt (W := D.bare.toCobordism) (D.bead a) (1 / 2, 1 / 8, 0) := by
    obtain ⟨η, hη, -, H⟩ := FurtherTheorems.GraphHQFT.exists_isRegularAt (P.graph.isThick_arc d.1)
    let A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
      subBox (cond d.2 (-1) 2) (cond d.2 3 (-3)) (cond d.2 0 1) (cond d.2 2 (-2))
    have hA : A (1 / 2, 1 / 8, 0) = (1 / 2, inward d.2 (3 / 4), 0) := by
      simp only [A, subBox]
      cases d.2 <;> norm_num [inward]
    have hq : lift (fromTip d.2 κ) (A (1 / 2, 1 / 8, 0)) = (1 / 2, inward d.2 (κ (3 / 4)), 0) := by
      rw [hA, lift, fromTip, inward_inward]
    have hl : inward d.2 (κ (3 / 4)) ∈ Ioo (0 : ℝ) 1 := by
      cases d.2 <;> constructor <;> simp [inward] <;> linarith
    have h₁ : IsRegularAt (P.graph.arc d.1) (lift (fromTip d.2 κ) (A (1 / 2, 1 / 8, 0))) :=
      hq ▸ H _ ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [hl.1], by linarith [hl.2]⟩,
        fun _ => hl.1, fun _ => hl.2⟩
    have hn : ∀ e, inward d.2 (κ (3 / 4)) ≠ level e
      | false => hl.1.ne'
      | true => hl.2.ne
    have h₂ : P.graph.arc d.1 (lift (fromTip d.2 κ) (A (1 / 2, 1 / 8, 0))) ∉
        range P.target.toFun := by
      rw [hq]
      exact arc_notMem_range (D.collar false) ⟨by norm_num, Ioo_subset_Icc_self hl, by norm_num⟩
        fun a _ => hn _
    refine (((D.isRegularAt_sideMap (b := false) h₁ h₂).comp
      (contDiff_lift (contDiff_fromTip d.2 hκ)) ?_).comp
        (p := (1 / 2, 1 / 8, 0)) (A := A) ?_ ?_).congr ?_
    · rw [det_fderiv_lift (contDiff_fromTip d.2 hκ)]
      exact deriv_fromTip_pos d.2 hκ hκd _
    · unfold A subBox
      fun_prop
    · rw [det_fderiv_subBox]
      cases d.2 <;> norm_num
    · have hσ : (!M.sign a) = !d.2 := by
        rw [P.target.sign_eq]
        cases (P.target.tip a).2 <;> rfl
      filter_upwards [((isOpen_Ioo (a := (1 / 3 : ℝ)) (b := 2 / 3)).prod ((isOpen_Iio
        (a := (1 / 4 : ℝ))).prod (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)))).mem_nhds
          (show ((1 / 2, 1 / 8, 0) : ℝ × ℝ × ℝ) ∈ _ by norm_num)] with p hp
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hp
      have h₅ : inward (!d.2) p.1 = (1 + (A p).1) / 3 := by
        simp only [A, subBox]
        cases d.2 <;>
          simp only [inward, cond_true, cond_false, Bool.not_true, Bool.not_false] <;> ring
      have h₆ : inward d.2 (A p).2.1 = 1 - 2 * p.2.1 := by
        simp only [A, subBox]
        cases d.2 <;> simp only [inward, cond_true, cond_false] <;> ring
      have h₇ : (A p).1 ∈ Icc (0 : ℝ) 1 := by
        simp only [A, subBox]
        cases d.2 <;> constructor <;> simp <;> linarith
      have h₈ := D.tube_square false a (q := ((A p).1, p.2.2)) ⟨h₇, Ioo_subset_Icc_self h₄⟩
        (t := 2 * p.2.1 - 1)
        (show 1 / 2 ≤ -(2 * p.2.1 - 1) by linarith [show p.2.1 < 1 / 4 from h₃])
      rw [bead, hσ, h₅, h₈]
      refine congrArg (fun t => D.gluing.j₀ (P.graph.arc d.1 ((A p).1, inward d.2 (κ t), p.2.2))) ?_
      rw [h₆]
      exact neg_sub _ _
  have ho : ∀ p ∈ box, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) couponOrientation).PreservesAt
      (-D.bare.orientation.toOrientation) (D.bead a) p := fun p hp =>
    h₀.2.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      ((convex_Icc (0 : ℝ) 1).prod ((convex_Icc (0 : ℝ) 1).prod
        (convex_Icc (-1 : ℝ) 1))).isPreconnected (fun q hq => D.isLocalDiffeomorphAt_bead a hq)
      ⟨by norm_num, by norm_num, by norm_num⟩ hp
  exact FurtherTheorems.GraphHQFT.isThick_of_nhds (fun p hp p' hp' h => (D.eq_of_bead_eq hp hp' h).2)
    fun p hp => FurtherTheorems.GraphHQFT.Thickening.exists_isThickOn
      ⟨D.isLocalDiffeomorphAt_bead a hp, ho p hp⟩ fun _ h => h.elim

theorem tile_mid (b : Bool) (a : M.marks) : D.twist.tile b a (1 / 2, 0) = a :=
  (sideEnd P R b).injective ((D.twist.endsIn b a (1 / 2, 0) ⟨by norm_num, by norm_num⟩).trans
    ((sideEnd P R b).apply_mark a).symm)

theorem inward_half (e : Bool) : inward e (1 / 2) = 1 / 2 := by
  cases e <;> norm_num [inward]

/-- The middle of the coupon is the marked point. -/
theorem bead_mid (a : M.marks) : D.bead a (1 / 2, 1 / 2, 0) = D.gluing.j₀ (P.target.toFun a) := by
  have h : D.twist.square a (1 / 2, 0) = a :=
    (congrArg (fun s => D.twist.square a (s, 0)) (by norm_num)).trans
      ((D.twist.square_eq a (1 / 2, 0) ⟨by norm_num, by norm_num⟩).trans (D.tile_mid false a))
  rw [bead, inward_half, h, mul_one_div_cancel two_ne_zero, sub_self,
    D.tube_eq false (neg_zero.symm.le), (D.twist.keepsRay _ a).1]
  exact congrArg D.gluing.j₀ ((congrArg (fun t => (D.collar false).map (halfLineMk t, (a : M.M)))
    neg_zero).trans ((D.collar false).map_zero a))

/-- **The middle line of the coupon runs along the arcs**, with the framing. -/
theorem exists_bead_middle (b : Bool) (a : M.marks) {t : ℝ}
    (ht : 0 ≤ cond b (2 * t - 1) (-(2 * t - 1))) : ∃ t' ∈ Icc (0 : ℝ) 1,
      let c := fun z => D.bead a (1 / 2, t, z)
      let d := fun z => sideMap D.gluing b
        ((half P R b).graph.arc ((sideEnd P R b).tip a).1 (1 / 2, t', z))
      c 0 = d 0 ∧ SameRay ℝ (velocity (W := D.bare.toCobordism) c)
        (velocity (W := D.bare.toCobordism) d) := by
  let e := ((sideEnd P R b).tip a).2
  let v := cond b (2 * t - 1) (-(2 * t - 1))
  let F : M.M → D.bare.W := fun m => sideMap D.gluing b ((D.collar b).map (halfLineMk v, m))
  have hF : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) F a := by
    have h₁ : F = (bicollar fun b => sideMap D.gluing b ∘ (D.collar b).map) ∘ fun m =>
        (2 * t - 1, m) :=
      funext fun m => (bicollar_sideMap D.gluing (fun b => (D.collar b).map_zero) b ht m).symm
    rw [h₁]
    exact (D.isLocalDiffeomorph.contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) _
  have h₁ : ∀ z ∈ Icc (-1 : ℝ) 1, sideMap D.gluing b ((half P R b).graph.arc
      ((sideEnd P R b).tip a).1 (1 / 2, inward e ((D.collar b).height v), z)) =
        F (D.twist.tile b a (1 / 2, z)) := fun z hz => by
    refine congrArg (sideMap D.gluing b) (((D.collar b).map_square a (1 / 2, z)
      ⟨by norm_num, hz⟩ _).trans ?_).symm
    rw [halfLineCoord_mk_of_nonneg ht]
  have h₂ : ∀ z ∈ Icc (-1 : ℝ) 1, D.bead a (1 / 2, t, z) =
      F (D.twist.isotopy.toFun (2 * t - 1 + 1 / 2) (D.twist.tile false a (1 / 2, z))) :=
    fun z hz => by
    have h₃ : inward (!M.sign a) (1 / 2) = (1 + 1 / 2) / 3 := by
      rw [inward_half]
      norm_num
    rw [bead, h₃, D.tube_eq b ht, D.twist.square_eq a (1 / 2, z) ⟨by norm_num, hz⟩]
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hn : ∀ᶠ z : ℝ in 𝓝 0, z ∈ Icc (-1 : ℝ) 1 := Icc_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨hm, I, hI, l, hl, hv⟩ := D.twist.keepsRay (2 * t - 1 + 1 / 2) a
  obtain ⟨A, hA, l₀, hl₀, hA₁⟩ := D.twist.tile_ray false a
  obtain ⟨B, hB, l₁, hl₁, hB₁⟩ := D.twist.tile_ray b a
  have hhalf := (D.collar b).height_lt v
  have hpos : 0 ≤ (D.collar b).height v :=
    (D.collar b).height_zero.symm.trans_le ((D.strictMono_height b).monotone ht)
  refine ⟨inward e ((D.collar b).height v), inward_mem ⟨hpos, by linarith⟩, ?_, ?_⟩
  · refine ((h₂ 0 hz).trans ?_).trans (h₁ 0 hz).symm
    rw [D.tile_mid, D.tile_mid, hm]
  · let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) F a
    have hL : ∀ m : M.M, m = a → HasMFDerivAt (𝓡 2) (𝓡∂ (2 + 1)) F m L := by
      rintro _ rfl
      exact hF.hasMFDerivAt
    have h₃ := HasMFDerivAt.comp (g := F) (f := fun z => D.twist.tile b a (1 / 2, z)) 0
      (hL _ (D.tile_mid b a)) hB
    have h₄ := HasMFDerivAt.comp (g := F ∘ D.twist.isotopy.toFun (2 * t - 1 + 1 / 2))
      (f := fun z => D.twist.tile false a (1 / 2, z)) 0
      ((D.tile_mid false a).symm ▸ HasMFDerivAt.comp _ (hL _ hm) hI) hA
    have h₃ : velocity (W := D.bare.toCobordism) _ = L (B 1) :=
      DFunLike.congr_fun (h₃.congr_of_eventuallyEq (hn.mono h₁)).mfderiv (1 : ℝ)
    have h₄ : velocity (W := D.bare.toCobordism) _ = L (I (A 1)) :=
      DFunLike.congr_fun (h₄.congr_of_eventuallyEq (hn.mono h₂)).mfderiv (1 : ℝ)
    let v₀ : EuclideanSpace ℝ (Fin 2) := (M.direction a).someVector
    have hv : I v₀ = l • v₀ := hv
    have hA₁ : A 1 = l₀ • v₀ := hA₁
    have hB₁ : B 1 = l₁ • v₀ := hB₁
    rw [h₃, h₄, hA₁, hB₁, map_smul, hv, map_smul, map_smul, map_smul]
    exact ((SameRay.refl _).pos_smul_left hl |>.pos_smul_left hl₀).pos_smul_right hl₁

end Neck

end Supplements.GraphHQFT
