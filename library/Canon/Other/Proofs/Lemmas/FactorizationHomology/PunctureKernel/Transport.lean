import Canon.Other.Proofs.Lemmas.FactorizationHomology.DiscFamilies
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PunctureKernel.Fibres
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PunctureTranslation

/-!
# Moving families off a point

A family of discs paired with a nearby point `y` off the discs shrunk by `ρ` gives, by shrinking
and translating `y` to the centre `x` of `d`, a family off `x`, isotopic to the first family in the
surface. So isotopies between families off `x` can be moved off `x`, and functors on the families
off `x` are reduced to the space of pairs.

## Main definitions

* `Canon.PunctureKernel.moveOff`: the family off the centre given by a pair.
* `Canon.PunctureKernel.toPairs`: a family off the centre, paired with the centre.

## Main results

* `Canon.exists_path_includeOpen`: isotopies move off the centre.
* `Canon.PunctureKernel.map_eq_of_killsFibreLoops`: identification of isotopies in the filled
  surface reduces to loops in fibres of the space of pairs.
-/

open CategoryTheory Set Metric Topology Filter
open scoped unitInterval

noncomputable section

namespace Canon.PunctureKernel

universe v w u

open FibreDescent

variable {S : Type u} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  {d : DiscEmbeddings o 1} {r : ℕ}

variable (d) in
/-- The families off the centre of `d`. -/
abbrev Punctured (r : ℕ) : Type u :=
  DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r

variable (d) in
/-- Including families off the centre into the surface. -/
abbrev incl : C(Punctured d r, DiscEmbeddings o r) :=
  DiscEmbeddings.includeOpen isClosed_singleton.isOpen_compl

variable (d) in
/-- A family shrunk by `ρ` and translated by `-y` near the centre. -/
def moved (y : ℂ) (hy : ‖y‖ < 1 / 2) (ρ : ℝ) (hρ : ρ ∈ Ioc (0 : ℝ) 1) (e : DiscEmbeddings o r) :
    DiscEmbeddings o r :=
  ⟨(⟨d.translate y, d.continuous_translate hy⟩ : C(S, S)).comp
      ((DiscConfiguration.shrink r ρ hρ).precomp e).1,
    (d.isOpenEmbedding_translate hy).comp ((DiscConfiguration.shrink r ρ hρ).precomp e).2.1,
    fun i z hz => by
      refine (d.isPositiveAt_translate_comp hy
        (((DiscConfiguration.shrink r ρ hρ).precomp e).2.2 i z hz)).congr ?_
      filter_upwards [isOpen_ball.eventually_mem hz] with w hw
      simp [discToPlane, hw]⟩

theorem moved_apply (y : ℂ) (hy : ‖y‖ < 1 / 2) (ρ : ℝ) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (e : DiscEmbeddings o r) (i : Fin r) (z : PlaneDisc) :
    (moved d y hy ρ hρ e).1 (i, z) = d.translate y (slot e i (ρ * z)) :=
  congrArg (d.translate y) (DiscConfiguration.shrink_apply e ρ hρ i z)

theorem moved_zero (ρ : ℝ) (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : ‖(0 : ℂ)‖ < 1 / 2)
    (e : DiscEmbeddings o r) :
    moved d 0 h ρ hρ e = (DiscConfiguration.shrink r ρ hρ).precomp e :=
  DiscEmbeddings.ext fun _ _ => d.translate_zero _

theorem continuous_moved {B : Type*} [TopologicalSpace B] {y : B → ℂ} (hy : Continuous y)
    (hy' : ∀ b, ‖y b‖ < 1 / 2) {ρ : B → ℝ} (hρ : Continuous ρ)
    (hρ' : ∀ b, ρ b ∈ Ioc (0 : ℝ) 1) {e : B → DiscEmbeddings o r} (he : Continuous e) :
    Continuous fun b => moved d (y b) (hy' b) (ρ b) (hρ' b) (e b) := by
  refine DiscEmbeddings.continuous_of_discs fun i => continuous_iff_continuousAt.2 fun p => ?_
  exact (d.continuousAt_translate (hy' p.1) _).comp_of_eq
    (f := fun q : B × PlaneDisc =>
      (y q.1, ((DiscConfiguration.shrink r (ρ q.1) (hρ' q.1)).precomp (e q.1)).1 (i, q.2)))
    ((hy.comp continuous_fst).prodMk (DiscEmbeddings.continuous_eval_disc
      ((DiscEmbeddings.continuous_precomp_shrink he hρ hρ').comp continuous_fst)
      (continuous_const.prodMk continuous_snd))).continuousAt rfl

omit [T2Space S] in
theorem norm_lt_half (b : pairs d r) : ‖b.1.2.1‖ < 1 / 2 := b.2.1.trans (by norm_num)

omit [T2Space S] in
theorem mem_Ioc_factor (b : pairs d r) : b.1.2.2 ∈ Ioc (0 : ℝ) 1 := ⟨b.2.2.1.1, b.2.2.1.2.le⟩

variable (d) in
/-- The moved family of a pair, in the surface. -/
def movedPair : C(pairs d r, DiscEmbeddings o r) :=
  ⟨fun b => moved d b.1.2.1 (norm_lt_half b) b.1.2.2 (mem_Ioc_factor b) b.1.1,
    continuous_moved (by fun_prop) _ (by fun_prop) _ (by fun_prop)⟩

theorem movedPair_ne (b : pairs d r) (p : Fin r × PlaneDisc) :
    (movedPair d b).1 p ∈ ({d.centrePoint}ᶜ : Set S) := by
  obtain ⟨i, z⟩ := p
  intro h
  exact b.2.2.2.2 i z (ball_subset_closedBall z.2)
    ((d.translate_eq_centrePoint_iff (b.2.1.le.trans (by norm_num))).1
      ((moved_apply _ (norm_lt_half b) _ (mem_Ioc_factor b) b.1.1 i z).symm.trans h))

variable (d) in
/-- The family off the centre given by a pair. -/
def moveOff : C(pairs d r, Punctured d r) :=
  DiscEmbeddings.intoOpen _ (movedPair d) movedPair_ne

theorem incl_moveOff (b : pairs d r) : incl d (moveOff d b) = movedPair d b :=
  DiscEmbeddings.includeOpen_intoOpen _ _ _ b

omit [T2Space S] in
theorem half_mem : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem mem_pairs_incl (e : Punctured d r) : (incl d e, ((0 : ℂ), (1 / 2 : ℝ))) ∈ pairs d r := by
  have hne : ∀ (i : Fin r) (z : ℂ), z ∈ ball (0 : ℂ) 1 → slot (incl d e) i z ≠ d.centrePoint :=
    fun i z hz => by
      rw [slot_of_mem _ i hz]
      exact DiscEmbeddings.includeOpen_mem _ e _
  refine ⟨by simp, ⟨by norm_num, by norm_num⟩, fun i j _ => ?_, fun i u hu => ?_⟩
  · rw [norm_zero]
    exact lt_max_of_lt_left ((d.nearness_nonneg _).lt_of_ne fun h =>
      hne i 0 (mem_ball_self one_pos) (d.nearness_eq_zero h.symm))
  · have hz := real_mul_mem_ball (ρ := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩ hu
    have h0 : d.coord.symm 0 = d.centrePoint := by
      rw [← d.coord_centrePoint, d.coord.left_inv d.centrePoint_mem]
    exact fun h => hne i _ hz (h.trans h0)

variable (d) in
/-- A family off the centre paired with the centre. -/
def toPairs : C(Punctured d r, pairs d r) :=
  ⟨fun e => ⟨(incl d e, (0, 1 / 2)), mem_pairs_incl e⟩, by fun_prop⟩

omit [T2Space S] in
theorem lerp_mem {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) (t : I) :
    1 - (t : ℝ) + t * ρ ∈ Ioc (0 : ℝ) 1 := by
  constructor
  · rcases t.2.1.eq_or_lt with h | h
    · simp [← h]
    · nlinarith [t.2.2, mul_pos h hρ.1]
  · nlinarith [t.2.1, hρ.2]

variable (d) in
/-- A family off the centre shrinks to half. -/
def shrinkHomotopy :
    ContinuousMap.Homotopy (ContinuousMap.id (Punctured d r)) ((moveOff d).comp (toPairs d)) where
  toFun p := (DiscConfiguration.shrink r _ (lerp_mem half_mem p.1)).precomp p.2
  continuous_toFun := DiscEmbeddings.continuous_precomp_shrink continuous_snd (by fun_prop) _
  map_zero_left e := by
    refine DiscEmbeddings.ext fun i z => ?_
    rw [DiscConfiguration.shrink_apply]
    simp [discToPlane_coe]
  map_one_left e := DiscEmbeddings.injective_includeOpen _ (by
    refine DiscEmbeddings.ext fun i z => ?_
    change _ = (incl d (moveOff d (toPairs d e))).1 (i, z)
    rw [incl_moveOff, DiscEmbeddings.includeOpen_precomp, DiscConfiguration.shrink_apply]
    refine Eq.trans ?_
      (moved_apply 0 (norm_lt_half (toPairs d e)) (1 / 2) half_mem (incl d e) i z).symm
    simp [d.translate_zero, slot])

omit [T2Space S] in
theorem norm_smul_lt (t : I) {y : ℂ} (hy : ‖y‖ < 1 / 2) : ‖((t : ℝ) : ℂ) * y‖ < 1 / 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
  exact (mul_le_of_le_one_left (norm_nonneg y) t.2.2).trans_lt hy

variable (d) in
/-- In the surface the moved family is isotopic to the family. -/
def moveHomotopy :
    ContinuousMap.Homotopy (⟨fun b : pairs d r => b.1.1, by fun_prop⟩ : C(_, DiscEmbeddings o r))
      ((incl d).comp (moveOff d)) where
  toFun p := moved d ((p.1 : ℝ) * p.2.1.2.1) (norm_smul_lt p.1 (norm_lt_half p.2))
    _ (lerp_mem (mem_Ioc_factor p.2) p.1) p.2.1.1
  continuous_toFun := continuous_moved (by fun_prop) _ (by fun_prop) _ (by fun_prop)
  map_zero_left b := by
    refine DiscEmbeddings.ext fun i z => ?_
    rw [moved_apply]
    simp [d.translate_zero, slot, discToPlane_coe]
  map_one_left b := by
    refine Eq.trans ?_ (incl_moveOff b).symm
    refine DiscEmbeddings.ext fun i z => ?_
    change _ = (moved d _ (norm_lt_half b) _ (mem_Ioc_factor b) b.1.1).1 (i, z)
    rw [moved_apply, moved_apply]
    simp

theorem incl_shrinkHomotopy (t : I) (e : Punctured d r) :
    incl d (shrinkHomotopy d (t, e)) = moveHomotopy d (t, toPairs d e) := by
  refine DiscEmbeddings.ext fun i z => ?_
  change (incl d ((DiscConfiguration.shrink r _ (lerp_mem half_mem t)).precomp e)).1 (i, z) =
    (moved d _ (norm_smul_lt t (norm_lt_half (toPairs d e))) _
      (lerp_mem (mem_Ioc_factor (toPairs d e)) t) (toPairs d e).1.1).1 (i, z)
  rw [DiscEmbeddings.includeOpen_precomp, DiscConfiguration.shrink_apply, moved_apply]
  simp [toPairs, d.translate_zero, slot]

/-- Isotopies in the surface between families off the centre can be moved off it. -/
theorem _root_.Canon.exists_path_includeOpen (d : DiscEmbeddings o 1) {r : ℕ}
    {e e' : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r}
    (p : Path (DiscEmbeddings.includeOpen (o := o) isClosed_singleton.isOpen_compl e)
      (DiscEmbeddings.includeOpen (o := o) isClosed_singleton.isOpen_compl e')) :
    ∃ q : Path e e', (q.map (DiscEmbeddings.includeOpen (o := o)
      (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl (r := r)).continuous).Homotopic
        p := by
  obtain ⟨δ, hδ⟩ := exists_lift_homotopic (isOpen_pairs (d := d) (r := r)) fibresConnected_pairs
    exists_mem_pairs (a := toPairs d e) (b := toPairs d e') p
  let K := moveHomotopy d (r := r)
  let H := shrinkHomotopy d (r := r)
  let va : Path e (moveOff d (toPairs d e)) := H.evalAt e
  let vb : Path e' (moveOff d (toPairs d e')) := H.evalAt e'
  let qa : Path (incl d e) (incl d (moveOff d (toPairs d e))) := K.evalAt (toPairs d e)
  let qb : Path (incl d e') (incl d (moveOff d (toPairs d e'))) := K.evalAt (toPairs d e')
  let m : Path (moveOff d (toPairs d e)) (moveOff d (toPairs d e')) :=
    δ.map (moveOff d).continuous
  let pr : Path (incl d e) (incl d e') := δ.map (f := fun y : pairs d r => y.1.1) (by fun_prop)
  have ha : va.map (incl d).continuous = qa := Path.ext (funext fun t => incl_shrinkHomotopy t e)
  have hb : vb.map (incl d).continuous = qb := Path.ext (funext fun t => incl_shrinkHomotopy t e')
  refine ⟨(va.trans m).trans vb.symm, Path.Homotopic.trans ?_ hδ⟩
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, ha, hb]
  have hK : (pr.trans qb).Homotopic (qa.trans (m.map (incl d).continuous)) :=
    Path.Homotopic.map_trans_evalAt K δ
  exact ((hK.symm.hcomp (Path.Homotopic.refl qb.symm)).trans
    (Path.Homotopic.trans_assoc pr qb qb.symm)).trans
      (((Path.Homotopic.refl pr).hcomp (Path.Homotopic.trans_symm qb)).trans
        (Path.Homotopic.trans_refl pr))

variable {C : Type w} [Category.{v} C]

/-- A functor on the families off the centre identifies isotopies which are homotopic in the
surface if it kills the moved loops in the fibres of the space of pairs. -/
theorem map_eq_of_killsFibreLoops (F : FundamentalGroupoid (Punctured d r) ⥤ C)
    (hF : KillsFibreLoops (FundamentalGroupoid.map (moveOff d) ⋙ F)) {e e' : Punctured d r}
    (p q : Path e e') (hpq : (p.map (incl d).continuous).Homotopic (q.map (incl d).continuous)) :
    pathImage F p = pathImage F q := by
  let H := shrinkHomotopy d (r := r)
  let va : Path e (moveOff d (toPairs d e)) := H.evalAt e
  let vb : Path e' (moveOff d (toPairs d e')) := H.evalAt e'
  let T : Path e e' → Path (moveOff d (toPairs d e)) (moveOff d (toPairs d e')) := fun l =>
    (l.map (toPairs d).continuous).map (moveOff d).continuous
  have h : ∀ l : Path e e', pathImage F l ≫ pathImage F vb = pathImage F va ≫ pathImage F (T l) :=
    fun l => by
      rw [← pathImage_trans, ← pathImage_trans]
      exact pathImage_congr F (Path.Homotopic.map_trans_evalAt H l)
  have he : pathImage F (T p) = pathImage F (T q) :=
    map_eq_of_homotopic (isOpen_pairs (d := d) (r := r)) fibresConnected_pairs exists_mem_pairs hF
      (p.map (toPairs d).continuous) (q.map (toPairs d).continuous) hpq
  have hpq' := (h p).trans ((congrArg (pathImage F va ≫ ·) he).trans (h q).symm)
  have hv : pathImage F vb ≫ pathImage F vb.symm = 𝟙 _ := by
    rw [← pathImage_trans, pathImage_congr F (Path.Homotopic.trans_symm vb), pathImage_refl]
  simpa [Category.assoc, hv] using congrArg (· ≫ pathImage F vb.symm) hpq'

end Canon.PunctureKernel

end
