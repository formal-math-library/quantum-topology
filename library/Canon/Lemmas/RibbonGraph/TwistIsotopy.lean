/-
A motion of space keeps the linking integral of a single ribbon over the centre of the square with
its push-offs along the framing.
-/
import Canon.RibbonGraph.Isotopy
import Canon.Lemmas.RibbonGraph.Twist
import Canon.Lemmas.RibbonGraph.StackIsotopy

/-!
# The twist of a single ribbon is kept by motions of space

* `RibbonGraphB.Twist.map_ribbonFigure`: the image of a single ribbon under a map of space.
* `RibbonGraphB.Twist.isFramedArc_map`: a single ribbon over the centre of the square, moved by
  one map of an isotopy, is a framed arc after the quarter turn.
* `RibbonGraphB.Twist.hasTwist_of_isIsotopy`: if a diagram over the centre of the square is a
  single ribbon whose linking integral with its push-offs is `L`, every diagram that a motion of
  space carries it to is such a ribbon with the same value.

The ribbons moved by the maps of the isotopy form a family of framed arcs, along which the
linking integral is constant (`GaussLinking.exists_pos_forall_pushLinking_eq`).
-/

open CategoryTheory MonoidalCategory Set FurtherNotions.CouponTurn
open scoped ContDiff Topology

universe v u

namespace RibbonGraphB.Twist

variable {C : Type u} [Category.{v} C]

/-- The quarter turn is injective. -/
theorem turn_injective : Function.Injective turn := by
  intro p q h
  simp only [turn, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact Prod.ext (by linarith) (Prod.ext (by linarith) h3)

/-- The linear part of the quarter turn is additive and homogeneous. -/
theorem turnL_add_smul (a b : ℝ) (x y : ℝ × ℝ × ℝ) :
    turnL (a • x + b • y) = a • turnL x + b • turnL y := by
  simp only [turnL, Prod.smul_mk, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Prod.mk.injEq]
  exact ⟨trivial, by ring, trivial⟩

/-- The linear part of the quarter turn only kills the zero vector. -/
theorem eq_zero_of_turnL_eq_zero {w : ℝ × ℝ × ℝ} (h : turnL w = 0) : w = 0 := by
  simp only [turnL, Prod.mk_eq_zero, neg_eq_zero] at h
  exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)

/-- The velocity of a curve after the quarter turn is the image of its velocity under the
linear part of the quarter turn. -/
theorem hasDerivAt_turn {g : ℝ → ℝ × ℝ × ℝ} {g' : ℝ × ℝ × ℝ} {t : ℝ} (h : HasDerivAt g g' t) :
    HasDerivAt (fun s => turn (g s)) (turnL g') t := by
  have h' := h.hasFDerivAt
  have key := ((h'.snd.fst.sub_const (1 / 2 : ℝ)).prodMk
    ((h'.fst.const_sub (1 / 2 : ℝ)).prodMk h'.snd.snd)).hasDerivAt
  exact key.congr_deriv (by simp [turnL])

/-- The derivative of a map at a point where it is differentiable is the identity, if the map
is the identity on a set through the point that has unique differentials there. -/
theorem fderiv_eq_id_of_forall_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {T : Set E} {p : E} (hf : DifferentiableAt ℝ f p)
    (hT : UniqueDiffWithinAt ℝ T p) (hp : p ∈ T) (h : ∀ q ∈ T, f q = q) :
    fderiv ℝ f p = ContinuousLinearMap.id ℝ E := by
  rw [← hf.fderivWithin hT, fderivWithin_congr (fun q hq => h q hq) (h p hp)]
  exact fderivWithin_id hT

/-- The image of the figure of a single ribbon under a map of space is the figure of the
ribbon along the image curve, framed by the image of the field under the derivative. -/
theorem map_ribbonFigure {c v : ℝ → ℝ × ℝ × ℝ} (hc : Differentiable ℝ c)
    {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hh : Differentiable ℝ h) (X : C) (d : Bool) :
    (ribbonFigure c v X d).map h =
      ribbonFigure (fun s => h (c s)) (fun s => fderiv ℝ h (c s) (v s)) X d := by
  have hd : ∀ s, deriv (fun s => h (c s)) s = fderiv ℝ h (c s) (deriv c s) := fun s =>
    ((hh (c s)).hasFDerivAt.comp_hasDerivAt s (hc s).hasDerivAt).deriv
  refine Prod.ext (Set.ext fun z => ?_) (by simp [Figure.map, ribbonFigure])
  simp only [Figure.map, ribbonFigure, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
    refine ⟨s, hs, a, ha, b, hb, e, ?_⟩
    simp only [hd, map_smul, map_add]
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    refine ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, ?_⟩
    simp only [hd, map_smul, map_add]

variable [MonoidalCategory C] [RightRigidCategory C]

/-- A ribbon over the centre of the square that is moved by a map of space fixing the
complement of the open cube, injective on the diagram of the ribbon and carrying it onto a
diagram, is again a framed arc after the quarter turn. -/
theorem isFramedArc_map {A B : Boundary C} (hA : ∀ a ∈ A.pts, a.1 = (1 / 2, 1 / 2))
    (hB : ∀ a ∈ B.pts, a.1 = (1 / 2, 1 / 2)) {D E : Diagram A B} {c v : ℝ → ℝ × ℝ × ℝ} {X : C}
    {d : Bool} (hp : IsParam c v) (hfig : D.figure = ribbonFigure c v X d)
    {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hh : Differentiable ℝ h) (hfix : ∀ q ∉ openCube, h q = q)
    (hinj : InjOn h D.support) (hE : E.figure = D.figure.map h) :
    GaussLinking.IsFramedArc (fun s => turn (h (c s)))
      fun s => turnL (fderiv ℝ h (c s) (v s)) := by
  have hc : Differentiable ℝ c := hp.contDiff.differentiable (by simp)
  -- the points of the ribbon are points of the diagram
  have hmemfig : ∀ s ∈ Icc (0 : ℝ) 1,
      (c s, (1 * outward d) • deriv c s, (1 : ℝ) • v s + (0 : ℝ) • deriv c s, X) ∈ D.figure.1 :=
    fun s hs => by
      rw [hfig]
      exact ⟨s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
  have hsupp : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ D.support := fun s hs =>
    D.fst_mem_support_of_mem_figure (hmemfig s hs)
  have hEsupp : ∀ s ∈ Icc (0 : ℝ) 1, h (c s) ∈ E.support := fun s hs => by
    rw [D.support_eq_image_of_figure_eq E hE]
    exact mem_image_of_mem _ (hsupp s hs)
  have hcinj : InjOn c (Icc 0 1) := fun s hs t ht hst =>
    hp.isFramedArc.injOn hs ht (by simp only [hst])
  have hhcinj : InjOn (fun s => h (c s)) (Icc 0 1) := fun s hs t ht hst =>
    hcinj hs ht (hinj (hsupp s hs) (hsupp t ht) hst)
  -- the end points and the derivative there
  have hbot : ∀ q : ℝ × ℝ × ℝ, q ∈ (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Iic (0 : ℝ)) →
      h q = q := fun q hq => hfix q fun hq' => absurd hq'.2.1 (not_lt.2 hq.2.2)
  have htop : ∀ q : ℝ × ℝ × ℝ, q ∈ (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Ici (1 : ℝ)) →
      h q = q := fun q hq => hfix q fun hq' => absurd hq'.2.2 (not_lt.2 hq.2.2)
  have h0mem : c 0 ∈ (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Iic (0 : ℝ)) := by
    rw [hp.start]
    exact ⟨mem_univ _, mem_univ _, mem_Iic.2 le_rfl⟩
  have h1mem : c 1 ∈ (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Ici (1 : ℝ)) := by
    rw [hp.finish]
    exact ⟨mem_univ _, mem_univ _, mem_Ici.2 le_rfl⟩
  have hd0 : fderiv ℝ h (c 0) = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
    fderiv_eq_id_of_forall_mem (hh _)
      ((uniqueDiffOn_univ.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Iic 0))) _ h0mem) h0mem hbot
  have hd1 : fderiv ℝ h (c 1) = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
    fderiv_eq_id_of_forall_mem (hh _)
      ((uniqueDiffOn_univ.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 1))) _ h1mem) h1mem htop
  have hderiv : ∀ t, deriv (fun s => turn (h (c s))) t =
      turnL (fderiv ℝ h (c t) (deriv c t)) := fun t =>
    (hasDerivAt_turn ((hh (c t)).hasFDerivAt.comp_hasDerivAt t (hc t).hasDerivAt)).deriv
  refine ⟨fun s hs t ht hst => hhcinj hs ht (turn_injective hst), fun t ht => ?_, ?_, ?_, ?_, ?_,
    fun t ht => ?_, fun t ht e he _ e3 => ?_⟩
  · -- independence of the velocity and the field
    have hz : (h (c t), fderiv ℝ h (c t) ((1 * outward d) • deriv c t),
        fderiv ℝ h (c t) ((1 : ℝ) • v t + (0 : ℝ) • deriv c t), X) ∈ E.figure.1 := by
      rw [hE]
      exact ⟨_, hmemfig t ht, rfl⟩
    obtain ⟨r, s', hs', a, ha, b, hb, e, hz'⟩ := hz
    simp only [Prod.mk.injEq, one_mul, one_smul, zero_smul, add_zero, map_smul] at hz'
    obtain ⟨-, hx, hy, -⟩ := hz'
    have hind := E.framing_independent r s' hs'
    rw [LinearIndependent.pair_iff] at hind
    have ho : outward d * outward d = 1 := by cases d <;> simp [outward]
    have hx' : fderiv ℝ h (c t) (deriv c t) =
        (outward d * (a * outward (E.graph.dir r))) • deriv (E.strand r) s' := by
      rw [mul_smul, ← hx, smul_smul, ho, one_smul]
    have hκ : outward d * (a * outward (E.graph.dir r)) ≠ 0 := by
      have h1 : outward d ≠ 0 := by cases d <;> simp [outward]
      have h2 : outward (E.graph.dir r) ≠ 0 := by cases E.graph.dir r <;> simp [outward]
      exact mul_ne_zero h1 (mul_ne_zero ha.ne' h2)
    rw [hderiv, LinearIndependent.pair_iff]
    intro α β hαβ
    rw [← turnL_add_smul] at hαβ
    have h0 := eq_zero_of_turnL_eq_zero hαβ
    rw [hx', hy, smul_smul, smul_add, smul_smul, smul_smul, add_comm (_ • E.framing r s'),
      ← add_assoc, ← add_smul] at h0
    obtain ⟨e1, e2⟩ := hind _ _ h0
    have hβ : β = 0 := by
      rcases mul_eq_zero.1 e2 with h | h
      · exact h
      · exact absurd h hb.ne'
    rw [hβ, zero_mul, add_zero] at e1
    exact ⟨(mul_eq_zero.1 e1).resolve_right hκ, hβ⟩
  · simp only [hd0, ContinuousLinearMap.id_apply]
    exact hp.isFramedArc.frame_zero
  · simp only [hd1, ContinuousLinearMap.id_apply]
    exact hp.isFramedArc.frame_one
  · simp only [hbot _ h0mem]
    exact hp.isFramedArc.snd_zero
  · simp only [htop _ h1mem]
    exact hp.isFramedArc.snd_one
  · have hsq := (E.mem_openSquare_and_mem_Icc_of_mem_support (hEsupp t ht)).1
    have h1 : (h (c t)).1 ∈ Ioo (0 : ℝ) 1 := hsq.1
    simp only [turn]
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2]
  · -- a point of the moved ribbon on the bottom or top face is its end point
    have h3 : (h (c t)).2.2 = (h (c e)).2.2 := e3
    rcases he with rfl | rfl
    · rw [hbot _ h0mem, hp.start] at h3
      obtain ⟨a, ha, hq⟩ := E.exists_pt_of_mem_support false (hEsupp t ht)
        (by rw [h3]; simp [level])
      have ha' := hA a ha
      refine hhcinj ht (left_mem_Icc.2 zero_le_one) ?_
      change h (c t) = h (c 0)
      rw [hbot _ h0mem, hp.start, hq, ha']
      simp [level]
    · rw [htop _ h1mem, hp.finish] at h3
      obtain ⟨a, ha, hq⟩ := E.exists_pt_of_mem_support true (hEsupp t ht)
        (by rw [h3]; simp [level])
      have ha' := hB a ha
      refine hhcinj ht (right_mem_Icc.2 zero_le_one) ?_
      change h (c t) = h (c 1)
      rw [htop _ h1mem, hp.finish, hq, ha']
      simp [level]

/-- A motion of space keeps the linking integral of a single ribbon over the centre of the square
with its push-offs: if the first diagram is such a ribbon with the value `L`, so is the second. -/
theorem hasTwist_of_isIsotopy {A B : Boundary C} (hA : ∀ a ∈ A.pts, a.1 = (1 / 2, 1 / 2))
    (hB : ∀ a ∈ B.pts, a.1 = (1 / 2, 1 / 2)) {D D' : Diagram A B}
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : D.IsIsotopy H D') {L : ℝ}
    (hL : HasTwist D.figure L) : HasTwist D'.figure L := by
  obtain ⟨hH, h0, ⟨K, -, hK, hKfix⟩, hmid, hend⟩ := h
  obtain ⟨c, v, X, d, hp, hfig, ε₀, hε₀, hval⟩ := hL
  replace hend := (eq_of_forgetParameters_eq hend.symm (by rw [hfig]; exact image_empty _)).symm
  have hfix : ∀ t, ∀ q ∉ openCube, H t q = q := fun t q hq =>
    hKfix t q fun hq' => hq (interior_cube_subset_openCube (interior_mono hK hq'))
  have hHu : ∀ u, ContDiff ℝ ∞ (H u) := fun u =>
    hH.comp (contDiff_const.prodMk contDiff_id)
  have hHd : ∀ u, Differentiable ℝ (H u) := fun u => (hHu u).differentiable (by simp)
  have hc : Differentiable ℝ c := hp.contDiff.differentiable (by simp)
  -- the derivative of the deformation in the direction of space
  have hpart : ∀ u p, fderiv ℝ (H u) p =
      (fderiv ℝ (fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2) (u, p)).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ)) := fun u p =>
    (((hH.differentiable (by simp)) (u, p)).hasFDerivAt.comp p
      (hasFDerivAt_prodMk_right u p)).fderiv
  -- the family of the moved ribbons is smooth
  have hc1 : ContDiff ℝ 1 fun q : ℝ × ℝ => turn (H q.1 (c q.2)) := by
    have e : ContDiff ℝ ∞ fun q : ℝ × ℝ => H q.1 (c q.2) :=
      hH.comp (contDiff_fst.prodMk (hp.contDiff.comp contDiff_snd))
    have e' := e.of_le (m := 1) (by simp)
    exact (e'.snd.fst.sub contDiff_const).prodMk
      ((contDiff_const.sub e'.fst).prodMk e'.snd.snd)
  have hv1 : ContDiff ℝ 1 fun q : ℝ × ℝ => turnL (fderiv ℝ (H q.1) (c q.2) (v q.2)) := by
    have e : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        fderiv ℝ (fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2) (q.1, c q.2) (0, v q.2) :=
      ((hH.fderiv_right (m := ∞) (by simp)).comp
        (contDiff_fst.prodMk (hp.contDiff.comp contDiff_snd))).clm_apply
        (contDiff_const.prodMk (hp.contDiff_frame.comp contDiff_snd))
    have e' : ContDiff ℝ 1 fun q : ℝ × ℝ => fderiv ℝ (H q.1) (c q.2) (v q.2) := by
      have eq : (fun q : ℝ × ℝ => fderiv ℝ (H q.1) (c q.2) (v q.2)) = fun q : ℝ × ℝ =>
          fderiv ℝ (fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2) (q.1, c q.2) (0, v q.2) := by
        funext q
        rw [hpart]
        rfl
      rw [eq]
      exact e.of_le (by simp)
    exact e'.snd.fst.prodMk (e'.fst.neg.prodMk e'.snd.snd)
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, GaussLinking.IsFramedArc (fun s => turn (H u (c s)))
      fun s => turnL (fderiv ℝ (H u) (c s) (v s)) := fun u hu => by
    obtain ⟨hinj, E, hE⟩ := hmid u hu
    exact isFramedArc_map hA hB hp hfig (hHd u) (hfix u) hinj hE
  obtain ⟨ε₁, hε₁, heq⟩ := GaussLinking.exists_pos_forall_pushLinking_eq
    (c := fun u s => turn (H u (c s))) (v := fun u s => turnL (fderiv ℝ (H u) (c s) (v s)))
    hc1 hv1 hfam
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hbot : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∉ openCube := fun hq => lt_irrefl _ hq.2.1
  have htop : ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∉ openCube := fun hq => lt_irrefl _ hq.2.2
  refine ⟨fun s => H 1 (c s), fun s => fderiv ℝ (H 1) (c s) (v s), X, d,
    ⟨(hHu 1).comp hp.contDiff, ?_, hfam 1 h1, ?_, ?_⟩, ?_, min ε₀ ε₁, lt_min hε₀ hε₁,
    fun ε hε => ?_⟩
  · exact (((hHu 1).fderiv_right (m := ∞) (by simp)).comp hp.contDiff).clm_apply
      hp.contDiff_frame
  · simp only [hp.start]
    exact hfix 1 _ hbot
  · simp only [hp.finish]
    exact hfix 1 _ htop
  · rw [hend, hfig, map_ribbonFigure hc (hHd 1)]
  · have hε₀' : ε ∈ Ioc (0 : ℝ) ε₀ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
    have hε₁' : ε ∈ Ioc (0 : ℝ) ε₁ := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
    have hH0 : H 0 = id := funext h0
    have key := heq 1 h1 0 h0' ε hε₁' ε hε₁'
    simp only [hH0, id_eq, fderiv_id, ContinuousLinearMap.id_apply] at key
    rw [key]
    exact hval ε hε₀'

end RibbonGraphB.Twist
