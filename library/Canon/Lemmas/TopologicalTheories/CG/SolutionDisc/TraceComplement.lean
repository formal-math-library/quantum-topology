/-
Coverings of the complement of the surface in a trace and of the complement of the disc.
-/
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.DeckSquare
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.PowerSpan
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.InteriorPush
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.TraceSphere

/-!
# From the complement of the surface to the complement of the disc

In the interior of a trace the complement of the surface is covered by the open handle without its
core, on which the meridian turns, and an open set that deforms into the filling and is pushed from
there into the interior of the filling without the disc.  So over any covering, for a deck map `τ`
at which the lifts of the meridian end, `(τ - 1) ^ 2` moves every homology class into the image of
the part over the interior of the filling without the disc.

## Main definitions

* `FarTopology.CG.traceInterior`: the interior of the trace without the surface.
* `FarTopology.CG.traceDiscPart`: the interior of the filling without the disc in it.

## Main results

* `FarTopology.CG.exists_sub_one_sub_one_eq_trace`.
-/

open CategoryTheory AlgebraicTopology SingularHomology CyclicCovering
open Set Metric Topology Function TopManifold TopManifold.SolidTorusGluing
open scoped Manifold unitInterval

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q] [CompactSpace Q]
  {e : C(Sphere₃, Q)} {D : Set Q} {k : Fin 1 × Circle → Sphere₃}

/-- The points of the trace off its boundary and off the surface. -/
def traceInterior (T : Tube L) (e : C(Sphere₃, Q)) (D : Set Q) :
    Set (Glued (e ∘ T.circleTubeMap) handleTorus) :=
  (boundary 4 (Glued (e ∘ T.circleTubeMap) handleTorus) ∪ traceSphere T e D)ᶜ

/-- The points of the filling off its boundary and off the disc, in the trace. -/
def traceDiscPart (T : Tube L) (e : C(Sphere₃, Q)) (D : Set Q) : Set ↥(traceInterior T e D) :=
  Subtype.val ⁻¹' (inlMap (e ∘ T.circleTubeMap) handleTorus '' (boundary 4 Q ∪ D)ᶜ)

/-- The points of the handle with `0 < ‖p₁‖ < 1`. -/
abbrev PuncturedHandle : Type := {p : Handle // 0 < ‖p.1.1‖ ∧ ‖p.1.1‖ < 1}

/-- A turn keeps the norm of the first coordinate. -/
theorem norm_turn (d : ℤ) (s : I) (p : Handle) :
    ‖(Circle.exp (2 * Real.pi * d * (s : ℝ)) : ℂ) * p.1.1‖ = ‖p.1.1‖ := by
  rw [norm_mul, Circle.norm_coe, one_mul]

/-- A turn of the first coordinate keeps a point in the handle. -/
theorem turn_mem (d : ℤ) (s : I) (p : Handle) :
    ((Circle.exp (2 * Real.pi * d * (s : ℝ)) : ℂ) * p.1.1, p.1.2) ∈ closedBall (0 : ℂ × ℂ) 1 :=
  mem_closedBall_zero_iff.2 (by
    rw [Prod.norm_mk, norm_turn]
    exact max_le (norm_fst_handle _) (norm_snd_handle _))

/-- `d` turns of the first coordinate of the handle. -/
def handleTurn (d : ℤ) : C(I × PuncturedHandle, PuncturedHandle) :=
  ⟨fun q => ⟨⟨_, turn_mem d q.1 q.2.1⟩, (norm_turn d q.1 q.2.1).symm ▸ q.2.2⟩,
    ((by fun_prop : Continuous fun q : I × PuncturedHandle =>
      ((Circle.exp (2 * Real.pi * d *
          (q.1 : ℝ)) : ℂ) * q.2.1.1.1, q.2.1.1.2)).subtype_mk _).subtype_mk _⟩

/-- The coordinates of a turned point. -/
theorem coe_handleTurn (d : ℤ) (q : I × PuncturedHandle) : (handleTurn d q).1.1 =
    ((Circle.exp (2 * Real.pi * d * (q.1 : ℝ)) : ℂ) * q.2.1.1.1, q.2.1.1.2) := rfl

/-- The turns start at the identity. -/
theorem handleTurn_zero (d : ℤ) (p : PuncturedHandle) : handleTurn d (0, p) = p := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [coe_handleTurn]
  simp

/-- A whole number of turns ends at the identity. -/
theorem handleTurn_one (d : ℤ) (p : PuncturedHandle) : handleTurn d (1, p) = p := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [coe_handleTurn]
  simp [mul_comm (2 * Real.pi) (d : ℝ)]

/-- The punctured handle is path connected. -/
theorem joined_puncturedHandle (p q : PuncturedHandle) : Joined p q := by
  let C : Set (((ℝ × ℝ) × ℂ)) := (Ioo (0 : ℝ) 1 ×ˢ univ) ×ˢ closedBall 0 1
  have hC : IsPathConnected C :=
    (((convex_Ioo 0 1).prod convex_univ).prod (convex_closedBall _ _)).isPathConnected
      ⟨((1 / 2, 0), 0), ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩, mem_closedBall_self zero_le_one⟩
  have := isPathConnected_iff_pathConnectedSpace.1 hC
  have hle : ∀ c : ↥C, ‖((c.1.1.1 : ℂ) * Complex.exp
      (c.1.1.2 * Complex.I), c.1.2)‖ ≤ 1 := fun c => by
    rw [Prod.norm_mk, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg c.2.1.1.1.le]
    exact max_le c.2.1.1.2.le (mem_closedBall_zero_iff.1 c.2.2)
  have hp1 : ∀ c : ↥C, 0 < ‖(c.1.1.1 : ℂ) * Complex.exp (c.1.1.2 * Complex.I)‖ ∧
      ‖(c.1.1.1 : ℂ) * Complex.exp (c.1.1.2 * Complex.I)‖ < 1 := fun c => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg c.2.1.1.1.le]
    exact c.2.1.1
  let f : C(↥C, PuncturedHandle) :=
    ⟨fun c => ⟨⟨_, mem_closedBall_zero_iff.2 (hle c)⟩, hp1 c⟩,
      ((by fun_prop : Continuous fun c : ↥C =>
        ((c.1.1.1 : ℂ) * Complex.exp (c.1.1.2 * Complex.I), c.1.2)).subtype_mk _).subtype_mk _⟩
  have hf : ∀ p : PuncturedHandle, ∃ c, f c = p := fun p =>
    ⟨⟨((‖p.1.1.1‖, p.1.1.1.arg), p.1.1.2), ⟨p.2, mem_univ _⟩,
      mem_closedBall_zero_iff.2 (norm_snd_handle _)⟩,
      Subtype.ext (Subtype.ext (Prod.ext (Complex.norm_mul_exp_arg_mul_I _) rfl))⟩
  obtain ⟨a, ha⟩ := hf p
  obtain ⟨b, hb⟩ := hf q
  rw [← ha, ← hb]
  exact ⟨(PathConnectedSpace.joined a b).somePath.map f.continuous⟩

variable (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e) (heb : range e = boundary 4 Q)
  (hD : IsSliceDisc D (e '' range k)) (hk : ∀ i t, k (i, Circle.exp t) = L i t)

include hQ he heb

/-- A point of the handle off the boundary and the surface has `0 < ‖p₁‖ < 1`. -/
theorem punctured_of_mem_traceInterior {p : Handle}
    (hp : inrMap (e ∘ T.circleTubeMap) handleTorus p ∈ traceInterior T e D) :
    0 < ‖p.1.1‖ ∧ ‖p.1.1‖ < 1 := by
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  refine ⟨norm_pos_iff.2 fun h => hp (Or.inr (Or.inr ⟨p, h, rfl⟩)),
    lt_of_le_of_ne (norm_fst_handle p) fun h => hp (Or.inl ?_)⟩
  rw [boundary_glued hQ hj ((range_comp_subset_range _ _).trans heb.subset)
    isTopologicalManifold_handle isEmbedding_handleTorus range_handleTorus_subset,
    boundary_handle_diff]
  exact Or.inr ⟨p, h, rfl⟩

include hD hk

/-- The points of the punctured handle are off the boundary and the surface. -/
theorem mem_traceInterior_of_punctured (p : PuncturedHandle) :
    inrMap (e ∘ T.circleTubeMap) handleTorus p.1 ∈ traceInterior T e D := by
  have := hQ.t2Space
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  have hr := isClosedEmbedding_inrMap hQ hj isTopologicalManifold_handle isEmbedding_handleTorus
  have hseam : ∀ {x : Q}, inlMap _ _ x = inrMap (e ∘ T.circleTubeMap) handleTorus p.1 →
      ∃ q : Circle × ℂ, ‖q.2‖ ≤ 1 ∧ e (T.circleTubeMap q) = x ∧ q.2 = p.1.1.1 := fun {x} h => by
    obtain ⟨q, hq, hx, hp⟩ :=
      (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).1 h
    exact ⟨q, hq, hx, by rw [← hp, handleTorus_of_norm_le hq]⟩
  rw [traceInterior, boundary_glued hQ hj ((range_comp_subset_range _ _).trans heb.subset)
    isTopologicalManifold_handle isEmbedding_handleTorus range_handleTorus_subset,
    boundary_handle_diff]
  rintro ((⟨x, ⟨-, hx⟩, h⟩ | ⟨q, hq, h⟩) | (⟨x, hx, h⟩ | ⟨q, hq, h⟩))
  · obtain ⟨q, -, hqx, hq⟩ := hseam h
    exact hx ⟨q, show ‖q.2‖ < 1 from hq ▸ p.2.2, hqx⟩
  · exact p.2.2.ne (show ‖p.1.1.1‖ = 1 by rw [← hr.injective h]; exact hq)
  · obtain ⟨q, -, hqx, hq⟩ := hseam h
    obtain ⟨-, ⟨⟨i, u⟩, rfl⟩, hu⟩ := hD.boundary_eq_inter_boundary.superset
      ⟨hx, heb.subset ⟨_, hqx⟩⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hcore : T.circleTubeMap (u, 0) = k (0, u) := by
      rw [← Circle.exp_arg u, T.circleTubeMap_exp, T.core, hk]
    have h0 := (Prod.ext_iff.1 (T.isOpenEmbedding_circleTubeMap.injective
      (hcore.trans (he.injective (hu.trans hqx.symm))))).2
    have h1 := p.2.1
    rw [← hq, ← h0, norm_zero] at h1
    exact lt_irrefl _ h1
  · have h1 := p.2.1
    rw [← hr.injective h, show q.1.1 = 0 from hq, norm_zero] at h1
    exact lt_irrefl _ h1

/-- **Coverings of the complement.**  If the lifts of `d` turns of the first coordinate of the
handle end at the images of their starts under a map `τ` over the base, `(τ - 1) ^ 2` moves every
class into the image of the part over the filling without the disc. -/
theorem exists_sub_one_sub_one_eq_trace {U : Type} [TopologicalSpace U]
    {π : U → ↥(traceInterior T e D)} (hπ : IsCoveringMap π) (τ : C(U, U))
    (hτ : ∀ u, π (τ u) = π u) (d : ℤ) (p₀ : PuncturedHandle)
    (hmer : ∀ γ : C(I, U), (∀ s, (π (γ s) : Glued (e ∘ T.circleTubeMap) handleTorus) =
      inrMap _ _ (handleTurn d (s, p₀)).1) → γ 1 = τ (γ 0)) (m : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of U)) :
    let t : _ →+ _ := (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom τ)).hom.toAddMonoidHom
    ∃ v, overHom π (traceDiscPart T e D) (m + 1) v = t (t x - x) - (t x - x) := by
  intro t
  classical
  have := hQ.t2Space
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  set l := inlMap (e ∘ T.circleTubeMap) handleTorus
  set r := inrMap (e ∘ T.circleTubeMap) handleTorus
  have hl : IsClosedEmbedding l :=
    isClosedEmbedding_inlMap hQ hj isTopologicalManifold_handle isEmbedding_handleTorus
  have hr : IsClosedEmbedding r :=
    isClosedEmbedding_inrMap hQ hj isTopologicalManifold_handle isEmbedding_handleTorus
  have hlr : ∀ y, y ∈ range l ∨ y ∈ range r := fun y =>
    (GluedSpace.exists_inl_or_inr y).imp (fun ⟨q, hq⟩ => ⟨q, hq.symm⟩) fun ⟨q, hq⟩ => ⟨q, hq.symm⟩
  have hseam : ∀ {x : Q} {p : Handle}, l x = r p → ‖p.1.2‖ = 1 := fun {x p} h => by
    obtain ⟨q, hq, -, rfl⟩ :=
      (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).1 h
    rw [handleTorus_of_norm_le hq]
    exact Circle.norm_coe _
  have hseam' : ∀ p : Handle, ‖p.1.2‖ = 1 → r p ∈ range l := fun p hp => by
    obtain ⟨c, hc, hcp⟩ := image_handleTorus_le.superset hp
    exact ⟨e (T.circleTubeMap c),
      (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).2 ⟨c, hc, rfl, hcp⟩⟩
  have hmemY := mem_traceInterior_of_punctured hQ he heb hD hk (T := T)
  -- the loop at a point of the handle, lifted
  let F : C(I × PuncturedHandle, ↥(traceInterior T e D)) :=
    ⟨fun q => ⟨r (handleTurn d q).1, hmemY _⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have hall : ∀ (p : PuncturedHandle) (γ : C(I, U)), (∀ s, π (γ s) = F (s, p)) →
      γ 1 = τ (γ 0) := fun p γ hγ =>
    lift_endpoint_eq_of_joined hπ τ hτ F
      (fun v => Subtype.ext (congrArg (fun z : PuncturedHandle => r z.1)
        ((handleTurn_one d v).trans (handleTurn_zero d v).symm)))
      (joined_puncturedHandle p p₀)
      (fun γ hγ => hmer γ fun s => congrArg Subtype.val (hγ s)) γ hγ
  -- the two sets
  let A : Set ↥(traceInterior T e D) := {y | (y : Glued _ _) ∉ r '' {p | ‖p.1.2‖ ≤ 1 / 2}}
  let B : Set ↥(traceInterior T e D) := {y | (y : Glued _ _) ∉ range l}
  have hA : IsOpen A := ((hr.isClosedMap _ (isClosed_le
    (by fun_prop : Continuous fun p : Handle => ‖p.1.2‖) continuous_const)).preimage
      continuous_subtype_val).isOpen_compl
  have hB : IsOpen B := (hl.isClosed_range.preimage continuous_subtype_val).isOpen_compl
  have hAB : A ∪ B = univ := eq_univ_of_forall fun y => by
    by_contra hy
    simp only [mem_union, A, B, mem_ofPred_eq, not_or, not_not] at hy
    obtain ⟨⟨p, hp : ‖p.1.2‖ ≤ 1 / 2, hpy⟩, x, hx⟩ := hy
    have := hseam (hx.trans hpy.symm)
    linarith
  -- turning a set of points of the handle
  have hturn : ∀ W : Set ↥(traceInterior T e D), (∀ y ∈ W, (y : Glued _ _) ∈ range r) →
      (∀ q : I × PuncturedHandle, F (0, q.2) ∈ W → F q ∈ W) →
      ∃ R : C(I × ↥(π ⁻¹' W), ↥(π ⁻¹' W)),
        (∀ u, R (0, u) = u) ∧ ∀ u, (R (1, u) : U) = τ u := by
    intro W hWr hWs
    let c : C(↥W, Handle) := ⟨fun y => hr.isEmbedding.toHomeomorph.symm ⟨y.1, hWr y y.2⟩,
      hr.isEmbedding.toHomeomorph.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
    have hc : ∀ y : ↥W, r (c y) = y.1 := fun y =>
      congrArg Subtype.val (hr.isEmbedding.toHomeomorph.apply_symm_apply ⟨y.1, hWr y y.2⟩)
    let c' : C(↥W, PuncturedHandle) :=
      ⟨fun y => ⟨c y, punctured_of_mem_traceInterior hQ he heb ((hc y).symm ▸ y.1.2)⟩,
        c.continuous.subtype_mk _⟩
    have hF : ∀ y, F (0, c' y) = y.1 := fun y => Subtype.ext (by
      show r (handleTurn d (0, c' y)).1 = _
      rw [handleTurn_zero]
      exact hc y)
    let R₀ : C(I × ↥W, ↥W) := ⟨fun q => ⟨F (q.1, c' q.2), hWs (q.1, c' q.2) (by
        rw [hF]
        exact q.2.2)⟩,
      (F.continuous.comp (continuous_fst.prodMk (c'.continuous.comp continuous_snd))).subtype_mk _⟩
    refine exists_homotopy_of_loop hπ τ R₀ (fun y => Subtype.ext (hF y)) fun u => ?_
    let track : C(I, ↥(traceInterior T e D)) :=
      ⟨fun s => (R₀ (s, ⟨π u, u.2⟩)).1, by fun_prop⟩
    have htr : track 0 = π u := hF ⟨π u, u.2⟩
    let γ := hπ.liftPath track u htr
    have hγ : ∀ s, π (γ s) = track s := fun s => congrFun (hπ.liftPath_lifts track u htr) s
    exact ⟨γ, hπ.liftPath_zero track u htr, by
      rw [hall (c' ⟨π u, u.2⟩) γ hγ, hπ.liftPath_zero], hγ⟩
  have hkeep : ∀ q : I × PuncturedHandle, ((handleTurn d q).1.1).2 = q.2.1.1.2 :=
    fun q => by rw [coe_handleTurn]
  have hkeepB : ∀ q : I × PuncturedHandle, F (0, q.2) ∈ B → F q ∈ B := fun q hq ⟨x, hx⟩ =>
    hq (hseam' _ (by
      show ‖((handleTurn d (0, q.2)).1.1).2‖ = 1
      rw [hkeep, ← hkeep q]
      exact hseam hx))
  obtain ⟨RB, hB₀, hB₁⟩ := hturn B (fun y hy => (hlr y.1).resolve_left hy) hkeepB
  obtain ⟨RN, hN₀, hN₁⟩ := hturn (A ∩ B) (fun y hy => (hlr y.1).resolve_left hy.2) fun q hq => by
    refine ⟨fun ⟨p, hp, hpq⟩ => hq.1 ⟨(handleTurn d (0, q.2)).1, ?_, rfl⟩, hkeepB q hq.2⟩
    show ‖((handleTurn d (0, q.2)).1.1).2‖ ≤ 1 / 2
    rw [hkeep, ← hkeep q, ← hr.injective hpq]
    exact hp
  obtain ⟨a, ha⟩ := exists_sub_one_sub_one_eq τ (hA.preimage hπ.continuous)
    (hB.preimage hπ.continuous) (by rw [← preimage_union, hAB, preimage_univ])
    (fun u hu => by rwa [mem_preimage, hτ]) (fun u hu => by rwa [mem_preimage, hτ])
    RB hB₀ hB₁ RN hN₀ hN₁ m x
  -- the first push
  let A₀ : Set ↥(traceInterior T e D) := {y | (y : Glued _ _) ∈ range l}
  let V := traceDiscPart T e D
  have hA₀A : A₀ ⊆ A := fun y ⟨x, hx⟩ ⟨p, hp, hpy⟩ => by
    have := hseam (hx.trans hpy.symm)
    linarith [show ‖p.1.2‖ ≤ 1 / 2 from hp]
  have hVA₀ : V ⊆ A₀ := fun y ⟨x, _, hx⟩ => ⟨x, hx⟩
  let g : C(I × Handle, ℂ × ℂ) := ⟨fun q => (q.2.1.1,
      ((1 - (q.1 : ℝ)) + q.1 * max ‖q.2.1.2‖ (1 / 2))⁻¹ • q.2.1.2),
    (by fun_prop : Continuous fun q : I × Handle => q.2.1.1).prodMk
      (((by fun_prop : Continuous fun q : I × Handle =>
        (1 - (q.1 : ℝ)) + q.1 * max ‖q.2.1.2‖ (1 / 2)).inv₀ fun q => by
          nlinarith [q.1.2.1, q.1.2.2, le_max_right ‖q.2.1.2‖ (1 / 2)]).smul (by fun_prop))⟩
  have hden : ∀ (s : I) (p : Handle), ‖p.1.2‖ ≤ (1 - (s : ℝ)) + s * max ‖p.1.2‖ (1 / 2) ∧
      (0 : ℝ) < (1 - (s : ℝ)) + s * max ‖p.1.2‖ (1 / 2) ∧
      (1 - (s : ℝ)) + s * max ‖p.1.2‖ (1 / 2) ≤ 1 := fun s p => by
    have h1 := norm_snd_handle p
    have h2 : max ‖p.1.2‖ (1 / 2) ≤ 1 := max_le h1 (by norm_num)
    have h3 := le_max_left ‖p.1.2‖ (1 / 2)
    have h4 := le_max_right ‖p.1.2‖ (1 / 2)
    exact ⟨by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1]⟩
  have hgn : ∀ q, ‖(g q).2‖ = ‖q.2.1.2‖ / ((1 - (q.1 : ℝ)) + q.1 * max ‖q.2.1.2‖ (1 / 2)) :=
    fun q => by
      show ‖_⁻¹ • q.2.1.2‖ = _
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hden q.1 q.2).2.1.le), inv_mul_eq_div]
  let g' : C(I × Handle, Handle) := ⟨fun q => ⟨g q, mem_closedBall_zero_iff.2 (max_le
      (norm_fst_handle q.2) (by
        rw [hgn, div_le_one (hden q.1 q.2).2.1]
        exact (hden q.1 q.2).1))⟩,
    g.continuous.subtype_mk _⟩
  have hg_one : ∀ s p, ‖p.1.2‖ = 1 → g' (s, p) = p := fun s p h => by
    refine Subtype.ext (Prod.ext rfl ?_)
    show (_ : ℝ) • p.1.2 = p.1.2
    rw [h, max_eq_left (by norm_num), mul_one, sub_add_cancel, inv_one, one_smul]
  let f : I × ↥A → Glued (e ∘ T.circleTubeMap) handleTorus := fun q =>
    if h : (q.2.1 : Glued _ _) ∈ range l then q.2.1
    else r (g' (q.1, hr.isEmbedding.toHomeomorph.symm ⟨q.2.1, (hlr _).resolve_left h⟩))
  have hfr : ∀ q p, r p = q.2.1 → f q = r (g' (q.1, p)) := fun q p hp => by
    by_cases h : (q.2.1 : Glued _ _) ∈ range l
    · obtain ⟨x, hx⟩ := h
      rw [show f q = q.2.1 from dif_pos ⟨x, hx⟩, hg_one _ _ (hseam (hx.trans hp.symm)), hp]
    · rw [show f q = _ from dif_neg h]
      congr 3
      exact hr.injective ((congrArg Subtype.val
        (hr.isEmbedding.toHomeomorph.apply_symm_apply _)).trans hp.symm)
  have hfmem : ∀ q, ∃ h : f q ∈ traceInterior T e D, (⟨f q, h⟩ : ↥(traceInterior T e D)) ∈ A := by
    intro q
    rcases hlr q.2.1 with hq | ⟨p, hp⟩
    · rw [show f q = q.2.1 from dif_pos hq]
      exact ⟨q.2.1.2, q.2.2⟩
    · rw [hfr q p hp]
      refine ⟨hmemY ⟨g' (q.1, p), punctured_of_mem_traceInterior hQ he heb (p := p)
        (hp ▸ q.2.1.2)⟩, fun ⟨p', hp', h⟩ => ?_⟩
      rw [hr.injective h] at hp'
      have h1 : ¬ ‖p.1.2‖ ≤ 1 / 2 := fun h => q.2.2 ⟨p, h, hp⟩
      have h2 : ‖(g (q.1, p)).2‖ ≤ 1 / 2 := hp'
      rw [hgn, div_le_iff₀ (hden q.1 p).2.1] at h2
      nlinarith [(hden q.1 p).2.2]
  have hfc : Continuous f := by
    have huniv : ({q | (q.2.1 : Glued _ _) ∈ range l} ∪ {q | (q.2.1 : Glued _ _) ∈ range r} :
        Set (I × ↥A)) = univ := eq_univ_of_forall fun q => hlr q.2.1
    rw [← continuousOn_univ, ← huniv]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hl.isClosed_range.preimage (by fun_prop))
      (hr.isClosed_range.preimage (by fun_prop))
    · have hcl : Continuous fun q : I × ↥A =>
          (q.2.1 : Glued (e ∘ T.circleTubeMap) handleTorus) := by fun_prop
      exact hcl.continuousOn.congr fun q hq => dif_pos hq
    · rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun q : ↥{q : I × ↥A | (q.2.1 : Glued _ _) ∈ range r} =>
          r (g' (q.1.1, hr.isEmbedding.toHomeomorph.symm ⟨q.1.2.1, q.2⟩)) :=
        r.continuous.comp (g'.continuous.comp ((by fun_prop : Continuous
          fun q : ↥{q : I × ↥A | (q.2.1 : Glued _ _) ∈ range r} => q.1.1).prodMk
            (hr.isEmbedding.toHomeomorph.symm.continuous.comp
              (Continuous.subtype_mk (by fun_prop) _))))
      convert hc using 1
      funext q
      exact hfr q.1 _ (congrArg Subtype.val (hr.isEmbedding.toHomeomorph.apply_symm_apply _))
  let R₁ : C(I × ↥A, ↥A) := ⟨fun q => ⟨⟨f q, (hfmem q).1⟩, (hfmem q).2⟩,
    (hfc.subtype_mk _).subtype_mk _⟩
  have hR₁0 : ∀ y, R₁ (0, y) = y := fun y => Subtype.ext (Subtype.ext (by
    show f (0, y) = y.1
    rcases hlr y.1 with h | ⟨p, hp⟩
    · exact dif_pos h
    · rw [hfr (0, y) p hp, ← hp]
      congr 1
      exact Subtype.ext (Prod.ext rfl (by
        show (_ : ℝ) • p.1.2 = p.1.2
        simp))))
  have hR₁1 : ∀ y, (R₁ (1, y)).1 ∈ A₀ := fun y => by
    show f (1, y) ∈ range l
    rcases hlr y.1 with h | ⟨p, hp⟩
    · rw [show f (1, y) = y.1 from dif_pos h]
      exact h
    · rw [hfr (1, y) p hp]
      have h1 : ¬ ‖p.1.2‖ ≤ 1 / 2 := fun h => y.2 ⟨p, h, hp⟩
      have h2 : ‖(g' (1, p)).1.2‖ = 1 := by
        show ‖(g (1, p)).2‖ = 1
        rw [hgn, show ((1 : I) : ℝ) = 1 from rfl, sub_self, zero_add, one_mul,
          max_eq_left (le_of_not_ge h1)]
        exact div_self (by linarith [le_of_not_ge h1])
      exact hseam' _ h2
  -- the second push
  obtain ⟨G, hG0, hG1, hGb⟩ := exists_push_interior_compl hQ he heb hD.isProperSubmanifold.2.1
  let ρ : C(↥A₀, ↥Dᶜ) := ⟨fun y => ⟨hl.isEmbedding.toHomeomorph.symm ⟨y.1.1, y.2⟩, fun h =>
      y.1.2 (Or.inr (Or.inl ⟨_, h, congrArg Subtype.val
        (hl.isEmbedding.toHomeomorph.apply_symm_apply ⟨y.1.1, y.2⟩)⟩))⟩,
    Continuous.subtype_mk (hl.isEmbedding.toHomeomorph.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)) _⟩
  have hρl : ∀ y : ↥A₀, l (ρ y).1 = y.1.1 := fun y =>
    congrArg Subtype.val (hl.isEmbedding.toHomeomorph.apply_symm_apply ⟨y.1.1, y.2⟩)
  have hint : ∀ x : Q, x ∉ boundary 4 Q → x ∉ D → l x ∈ traceInterior T e D := fun x hxb hxD => by
    rw [traceInterior, boundary_glued hQ hj ((range_comp_subset_range _ _).trans heb.subset)
      isTopologicalManifold_handle isEmbedding_handleTorus range_handleTorus_subset]
    rintro ((⟨x', hx', h⟩ | ⟨p, -, h⟩) | (⟨x', hx', h⟩ | ⟨p, -, h⟩))
    · exact hxb (hl.injective h ▸ hx'.1)
    · obtain ⟨q, -, hq, -⟩ :=
        (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).1 h.symm
      exact hxb (hq ▸ heb.subset (mem_range_self _))
    · exact hxD (hl.injective h ▸ hx')
    · obtain ⟨q, -, hq, -⟩ :=
        (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).1 h.symm
      exact hxb (hq ▸ heb.subset (mem_range_self _))
  have hR₂ : ∀ q : I × ↥A₀, l (G (ρ q.2, q.1)).1 ∈ traceInterior T e D := fun q => by
    by_cases h : ((G (ρ q.2, q.1)).1 : Q) ∈ boundary 4 Q
    · rw [hGb _ _ h, hρl]
      exact q.2.1.2
    · exact hint _ h (G (ρ q.2, q.1)).2
  let R₂ : C(I × ↥A₀, ↥A₀) := ⟨fun q => ⟨⟨_, hR₂ q⟩, mem_range_self _⟩,
    (Continuous.subtype_mk (by fun_prop) _).subtype_mk _⟩
  obtain ⟨a₀, ha₀⟩ := surjective_preimageHomologyMap_of_push hπ hA₀A R₁ hR₁0 hR₁1 (m + 1) a
  obtain ⟨v, hv⟩ := surjective_preimageHomologyMap_of_push hπ hVA₀ R₂
    (fun y => Subtype.ext (Subtype.ext (by
      show l (G (ρ y, 0)).1 = y.1.1
      rw [hG0, hρl])))
    (fun y => ⟨(G (ρ y, 1)).1, fun h => h.elim (hG1 _) (G (ρ y, 1)).2, rfl⟩) (m + 1) a₀
  refine ⟨v, ?_⟩
  rw [← overHom_preimageHomologyMap (p := π) hVA₀, hv, ← overHom_preimageHomologyMap (p := π) hA₀A,
    ha₀]
  exact ha

end FarTopology.CG

end
