import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ModelPieces
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ExchangeCircles

/-!
# The tubes of a chain form a family

Each member of a chain in the solid torus, with its disc turned as often as its framing says, is a
tube inside the open solid torus, and different members have disjoint tubes.

## Main definitions

* `Canon.closedMeridianTube`: the closed tube of a meridian circle of the core;
* `Canon.chainTubes`: the turned tubes of a chain with given framings.

## Main results

* `Canon.closedChainTube_succ`
* `Canon.isTubeFamily_chainTubes`
-/

noncomputable section

open Set Metric Topology Complex
open scoped ComplexConjugate

namespace Canon

/-- The closed tube of a meridian circle of the core. -/
def closedMeridianTube (p : SolidTorus) : SolidTorus :=
  ((meridianTube (p.1, p.2)).1, ⟨(meridianTube (p.1, p.2)).2, mem_closedBall_zero_iff.2
    ((norm_meridianTube_snd_le (mem_closedBall_zero_iff.1 p.2.2)).trans (by norm_num))⟩)

/-- The tubes of the chain with framings `l`: the `k`-th is turned `l[k]` times. -/
def chainTubes (l : List ℤ) : Fin l.length → SolidTorus → SolidTorus :=
  fun k => closedChainTube k ∘ solidTwist l[k]

/-- The next member of a chain is the one before it in the tube of a meridian circle. -/
theorem chainTube_succ (k : ℕ) : chainTube (k + 1) = meridianTube ∘ chainTube k := by
  rw [chainTube, chainTube, Function.iterate_succ']
  rfl

/-- The next closed member of a chain is the one before it in the closed meridian tube. -/
theorem closedChainTube_succ (k : ℕ) :
    closedChainTube (k + 1) = closedMeridianTube ∘ closedChainTube k := by
  funext p
  refine Prod.ext ?_ (Subtype.ext ?_) <;>
    simp [closedChainTube, closedMeridianTube, chainTube_succ]

/-- The first tube keeps the position along the circle. -/
@[simp] theorem closedChainTube_zero_fst (p : SolidTorus) : (closedChainTube 0 p).1 = p.1 := rfl

/-- The first tube shrinks the disc by eight. -/
@[simp] theorem closedChainTube_zero_snd (p : SolidTorus) :
    ((closedChainTube 0 p).2 : ℂ) = p.2 / 8 := rfl

/-- The first tube lies within an eighth of the core. -/
theorem norm_closedChainTube_zero_le (p : SolidTorus) :
    ‖((closedChainTube 0 p).2 : ℂ)‖ ≤ 1 / 8 := by
  simp only [closedChainTube_zero_snd, norm_div, Complex.norm_ofNat]
  have := mem_closedBall_zero_iff.1 p.2.2
  linarith

/-- The first tube is injective. -/
theorem closedChainTube_zero_injective : Function.Injective (closedChainTube 0) := fun p q e => by
  have h := congrArg (fun r : SolidTorus => (r.2 : ℂ)) e
  simp only [closedChainTube_zero_snd] at h
  exact Prod.ext (congrArg Prod.fst e :) (Subtype.ext ((div_left_inj' (by norm_num)).1 h))

/-- The closed ball of radius an eighth is the image of the first tube. -/
theorem exists_closedChainTube_zero {q : SolidTorus} (hq : ‖(q.2 : ℂ)‖ ≤ 1 / 8) :
    ∃ p : SolidTorus, closedChainTube 0 p = q ∧ ‖(p.2 : ℂ)‖ = 8 * ‖(q.2 : ℂ)‖ := by
  refine ⟨(q.1, ⟨8 * q.2, mem_closedBall_zero_iff.2 ?_⟩),
    Prod.ext rfl (Subtype.ext ?_), ?_⟩
  · rw [norm_mul, Complex.norm_ofNat]
    linarith
  · simp
  · simp

/-- The shifted disc of radius two stays away from the centre. -/
theorem norm_half_add_conj_ge {x : ℂ} (hx : ‖x‖ ≤ 2) : (1 : ℝ) / 4 ≤ ‖1 / 2 + conj x / 8‖ := by
  have h := norm_sub_norm_le (1 / 2 : ℂ) (-(conj x / 8))
  simp only [sub_neg_eq_add, norm_neg, norm_div, norm_one, Complex.norm_ofNat,
    Complex.norm_conj] at h
  linarith

/-- The meridian tube keeps three eighths away from the core. -/
theorem three_eighths_le_norm_closedMeridianTube (p : SolidTorus) :
    (3 : ℝ) / 8 ≤ ‖((closedMeridianTube p).2 : ℂ)‖ := by
  show _ ≤ ‖(exchangeCircles (_, _)).2‖
  rw [norm_exchangeCircles_snd]
  have h := norm_sub_norm_le (1 / 2 : ℂ) (-(conj (p.2 : ℂ) / 8))
  simp only [sub_neg_eq_add, norm_neg, norm_div, norm_one, Complex.norm_ofNat,
    Complex.norm_conj] at h
  linarith [mem_closedBall_zero_iff.1 p.2.2]

/-- The meridian tube lies in the open solid torus. -/
theorem closedMeridianTube_mem_openPart (p : SolidTorus) :
    closedMeridianTube p ∈ SolidTorus.openPart :=
  (norm_meridianTube_snd_le (mem_closedBall_zero_iff.1 p.2.2)).trans_lt (by norm_num)

/-- The shifted disc of radius two misses the core. -/
theorem half_add_conj_mem_offCore {q : Circle × ℂ} (hq : ‖q.2‖ ≤ 2) :
    ((q.1, 1 / 2 + conj q.2 / 8) : Circle × ℂ) ∈ (offCore : Set (Circle × ℂ)) := fun e => by
  have := norm_half_add_conj_ge hq
  rw [show (1 / 2 : ℂ) + conj q.2 / 8 = 0 from e, norm_zero] at this
  norm_num at this

/-- The shift of the disc before the exchange, as a homeomorphism. -/
private def shiftConj : Circle × ℂ ≃ₜ Circle × ℂ where
  toFun q := (q.1, 1 / 2 + conj q.2 / 8)
  invFun q := (q.1, conj (8 * (q.2 - 1 / 2)))
  left_inv q := Prod.ext rfl (by simp [mul_div_cancel₀])
  right_inv q := Prod.ext rfl (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The meridian tube is continuous on the open solid torus of radius two. -/
theorem continuousOn_meridianTube :
    ContinuousOn meridianTube (univ ×ˢ ball (0 : ℂ) 2) :=
  continuousOn_exchangeCircles.comp (f := shiftConj) shiftConj.continuous.continuousOn
    fun _ hq => half_add_conj_mem_offCore (mem_ball_zero_iff.1 hq.2).le

/-- The meridian tube is injective up to radius two. -/
theorem injOn_meridianTube : InjOn meridianTube {q | ‖q.2‖ ≤ 2} := by
  intro q hq q' hq' e
  have h : shiftConj q = shiftConj q' := by
    rw [← exchangeCircles_exchangeCircles (p := shiftConj q) (half_add_conj_mem_offCore hq),
      ← exchangeCircles_exchangeCircles (p := shiftConj q') (half_add_conj_mem_offCore hq')]
    exact congrArg exchangeCircles e
  exact shiftConj.injective h

/-- The meridian tube is open on the open solid torus of radius two. -/
theorem isOpen_image_meridianTube {V : Set (Circle × ℂ)} (hV : IsOpen V)
    (hVU : V ⊆ univ ×ˢ ball (0 : ℂ) 2) : IsOpen (meridianTube '' V) := by
  have hsub : shiftConj '' V ⊆ (offCore : Set (Circle × ℂ)) := by
    rintro _ ⟨q, hq, rfl⟩
    exact half_add_conj_mem_offCore (mem_ball_zero_iff.1 (hVU hq).2).le
  have h : meridianTube '' V =
      (offCore : Set (Circle × ℂ)) ∩ exchangeCircles ⁻¹' (shiftConj '' V) := by
    rw [show meridianTube = exchangeCircles ∘ shiftConj from rfl, image_comp]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨exchangeCircles_snd_ne_zero (hsub hx), by
        rw [mem_preimage, exchangeCircles_exchangeCircles (hsub hx)]; exact hx⟩
    · rintro ⟨hy, hx⟩
      exact ⟨_, hx, exchangeCircles_exchangeCircles hy⟩
  rw [h]
  exact continuousOn_exchangeCircles.isOpen_inter_preimage offCore.isOpen
    (shiftConj.isOpenMap _ hV)

/-- A tube in the solid torus from an open embedding of the open solid torus of radius two into
the open unit one. -/
theorem isTube_of_mapsTo {g : Circle × ℂ → Circle × ℂ} {τ : SolidTorus → SolidTorus}
    (hc : ContinuousOn g (univ ×ˢ ball (0 : ℂ) 2)) (hi : InjOn g (univ ×ˢ ball (0 : ℂ) 2))
    (ho : ∀ V, IsOpen V → V ⊆ univ ×ˢ ball (0 : ℂ) 2 → IsOpen (g '' V))
    (hg : ∀ q : Circle × ℂ, ‖q.2‖ < 2 → ‖(g q).2‖ < 1)
    (hτ : ∀ p : SolidTorus, ((τ p).1, ((τ p).2 : ℂ)) = g (p.1, p.2)) : IsTube τ := by
  let incl : SolidTorus → Circle × ℂ := fun p => (p.1, (p.2 : ℂ))
  let clamp : Circle × ℂ → SolidTorus := fun q => (q.1, ⟨q.2 / (max 1 ‖q.2‖ : ℝ),
    mem_closedBall_zero_iff.2 (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (lt_max_of_lt_left one_pos), div_le_one (lt_max_of_lt_left one_pos)]
      exact le_max_right _ _)⟩)
  have hclamp : Continuous clamp :=
    continuous_fst.prodMk (Continuous.subtype_mk (continuous_snd.div (by fun_prop) fun q => by
      exact_mod_cast (lt_max_of_lt_left one_pos : (0 : ℝ) < max 1 ‖q.2‖).ne') _)
  have hincl : ∀ p, clamp (incl p) = p := fun p => Prod.ext rfl (Subtype.ext (by
    simp [clamp, incl, max_eq_left (mem_closedBall_zero_iff.1 p.2.2)]))
  have hclamp' : ∀ q : Circle × ℂ, ‖q.2‖ < 1 → incl (clamp q) = q := fun q hq => by
    simp [clamp, incl, max_eq_left hq.le]
  have hU : ∀ q, q ∈ univ ×ˢ ball (0 : ℂ) 2 → incl (clamp (g q)) = g q := fun q hq =>
    hclamp' _ (hg q (mem_ball_zero_iff.1 hq.2))
  have key := isTube_of_isOpenEmbedding (f := clamp ∘ g) (hclamp.comp_continuousOn hc)
    (fun q hq q' hq' e => hi hq hq' (by rw [← hU q hq, ← hU q' hq']; exact congrArg incl e))
    (fun V hV hVU => by
      have h : (clamp ∘ g) '' V = incl ⁻¹' (g '' V) := by
        ext p
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨q, hq, (hU q (hVU hq)).symm⟩
        · rintro ⟨q, hq, e⟩
          exact ⟨q, hq, (congrArg clamp e).trans (hincl p)⟩
      rw [h]
      exact (ho V hV hVU).preimage (by fun_prop))
  convert key using 1
  funext p
  exact (hincl _).symm.trans (congrArg clamp (hτ p))

/-- The closed meridian tube is a tube. -/
theorem isTube_closedMeridianTube : IsTube closedMeridianTube :=
  isTube_of_mapsTo continuousOn_meridianTube
    (injOn_meridianTube.mono fun _ hq => (mem_ball_zero_iff.1 hq.2).le)
    (fun _ => isOpen_image_meridianTube)
    (fun _ hq => (norm_meridianTube_snd_le hq.le).trans_lt (by norm_num)) fun _ => rfl

/-- The tube map of a member of a chain is an open embedding of the solid torus of radius two. -/
theorem chainTube_openEmbedding (k : ℕ) :
    ContinuousOn (chainTube k) (univ ×ˢ ball (0 : ℂ) 2) ∧
      InjOn (chainTube k) (univ ×ˢ ball (0 : ℂ) 2) ∧
      ∀ V, IsOpen V → V ⊆ univ ×ˢ ball (0 : ℂ) 2 → IsOpen (chainTube k '' V) := by
  induction k with
  | zero =>
    let e : Circle × ℂ ≃ₜ Circle × ℂ :=
      { toFun := coreTube
        invFun := fun q => (q.1, 8 * q.2)
        left_inv := fun q => Prod.ext rfl (by simp [coreTube, mul_div_cancel₀])
        right_inv := fun q => Prod.ext rfl (by simp [coreTube])
        continuous_toFun := by unfold coreTube; fun_prop
        continuous_invFun := by fun_prop }
    exact ⟨e.continuous.continuousOn, e.injective.injOn, fun V hV _ => e.isOpenMap V hV⟩
  | succ k ih =>
    obtain ⟨hc, hi, ho⟩ := ih
    have hlt : ∀ q ∈ univ ×ˢ ball (0 : ℂ) 2, ‖(chainTube k q).2‖ < 1 := fun q hq =>
      norm_chainTube_snd_lt k (mem_ball_zero_iff.1 hq.2).le
    have hmaps : MapsTo (chainTube k) (univ ×ˢ ball (0 : ℂ) 2) (univ ×ˢ ball (0 : ℂ) 2) :=
      fun q hq => ⟨mem_univ _, mem_ball_zero_iff.2 (by linarith [hlt q hq])⟩
    rw [chainTube_succ]
    refine ⟨continuousOn_meridianTube.comp hc hmaps,
      (injOn_meridianTube.mono fun q hq => (mem_ball_zero_iff.1 hq.2).le).comp hi hmaps,
      fun V hV hVU => ?_⟩
    rw [image_comp]
    exact isOpen_image_meridianTube (ho V hV hVU) (image_subset_iff.2 fun q hq => hmaps (hVU hq))

/-- Turning the discs keeps the distance from the core. -/
theorem solidTwist_norm (c : ℤ) (p : SolidTorus) :
    ‖((solidTwist c p).2 : ℂ)‖ = ‖(p.2 : ℂ)‖ := by
  simp [solidTwist, Circle.norm_coe]

/-- A turned member of a chain is a tube. -/
theorem isTube_closedChainTube_twist (k : ℕ) (c : ℤ) :
    IsTube (closedChainTube k ∘ solidTwist c) := by
  obtain ⟨hc, hi, ho⟩ := chainTube_openEmbedding k
  let e : Circle × ℂ ≃ₜ Circle × ℂ :=
    { toFun := fun q => (q.1, ((q.1 ^ c : Circle) : ℂ) * q.2)
      invFun := fun q => (q.1, ((q.1 ^ (-c) : Circle) : ℂ) * q.2)
      left_inv := fun q => Prod.ext rfl (by simp [zpow_ne_zero])
      right_inv := fun q => Prod.ext rfl (by simp [zpow_ne_zero])
      continuous_toFun := continuous_fst.prodMk ((continuous_subtype_val.comp
        ((continuous_fst (X := Circle) (Y := ℂ)).zpow c)).mul continuous_snd)
      continuous_invFun := continuous_fst.prodMk ((continuous_subtype_val.comp
        ((continuous_fst (X := Circle) (Y := ℂ)).zpow (-c))).mul continuous_snd) }
  have hn : ∀ q, ‖(e q).2‖ = ‖q.2‖ := fun q => by
    show ‖((q.1 ^ c : Circle) : ℂ) * q.2‖ = _
    rw [norm_mul, Circle.norm_coe, one_mul]
  have hmaps : MapsTo e (univ ×ˢ ball (0 : ℂ) 2) (univ ×ˢ ball (0 : ℂ) 2) := fun q hq =>
    ⟨mem_univ _, mem_ball_zero_iff.2 ((hn q).symm ▸ mem_ball_zero_iff.1 hq.2)⟩
  refine isTube_of_mapsTo (g := chainTube k ∘ e) (hc.comp e.continuous.continuousOn hmaps)
    (hi.comp e.injective.injOn hmaps) (fun V hV hVU => ?_)
    (fun q hq => norm_chainTube_snd_lt k ((hn q).trans_le hq.le)) fun p => rfl
  rw [image_comp]
  exact ho _ (e.isOpenMap V hV) (image_subset_iff.2 fun q hq => hmaps (hVU hq))

/-- Different members of a chain are apart. -/
theorem closedChainTube_ne (k d : ℕ) (p q : SolidTorus) :
    closedChainTube k p ≠ closedChainTube (k + (d + 1)) q := by
  induction k with
  | zero =>
    rw [zero_add, closedChainTube_succ]
    intro e
    have h := three_eighths_le_norm_closedMeridianTube (closedChainTube d q)
    rw [show closedMeridianTube (closedChainTube d q) = closedChainTube 0 p from e.symm] at h
    linarith [norm_closedChainTube_zero_le p]
  | succ k ih =>
    rw [Nat.add_right_comm k 1, closedChainTube_succ, closedChainTube_succ]
    exact fun e => ih (isTube_closedMeridianTube.isEmbedding.injective e)

/-- The turned tubes of a chain are a family of tubes. -/
theorem isTubeFamily_chainTubes (l : List ℤ) : IsTubeFamily (chainTubes l) where
  isTube k := isTube_closedChainTube_twist k _
  disjoint i k hik := by
    show Disjoint (range (chainTubes l i)) (range (chainTubes l k))
    rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, e⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hik) with h | h
    · obtain ⟨d, hd⟩ : ∃ d, (k : ℕ) = i + (d + 1) := ⟨k - i - 1, by omega⟩
      simp only [chainTubes, Function.comp_apply, hd] at e
      exact closedChainTube_ne _ _ _ _ e.symm
    · obtain ⟨d, hd⟩ : ∃ d, (i : ℕ) = k + (d + 1) := ⟨i - k - 1, by omega⟩
      simp only [chainTubes, Function.comp_apply, hd] at e
      exact closedChainTube_ne _ _ _ _ e

/-- The tubes of a chain lie in the open solid torus. -/
theorem chainTubes_mem_openPart (l : List ℤ) (k : Fin l.length) (p : SolidTorus) :
    chainTubes l k p ∈ SolidTorus.openPart :=
  closedChainTube_mem_openPart k _

/-- A chain after its first member is the shorter chain in the meridian tube. -/
theorem chainTubes_cons_succ (c : ℤ) (l : List ℤ) (k : Fin l.length) :
    chainTubes (c :: l) k.succ = closedMeridianTube ∘ chainTubes l k := by
  funext p
  simp [chainTubes, closedChainTube_succ]

end Canon

end
