import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureBoxes
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureTurns
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LinkExteriorClasses
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.RelativeCocycleFinite
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Signature

/-!
# The form of a cocycle in the boxes of a Kirby diagram

Let a cocycle of the manifold of a Kirby diagram vanish outside a compact piece of the interior of
the handlebody and be the coboundary of a cochain on the dotted ball whose values on far loops are
linked by numbers `d`. Then in the boxes it is `-d` times the cocycle of the core, up to a
coboundary vanishing outside the piece, and on the interior of the handlebody it is `-A d` times
the cocycles of the cocores, up to a coboundary, `A` being the linking matrix.

## Main definitions

* `Canon.SpatialFramedLink.IsHandlebodyEmbedding.tubeSign`
* `Canon.SpatialFramedLink.IsHandlebodyEmbedding.HasBoxForm`

## Main results

* `Canon.SpatialFramedLink.IsHandlebodyEmbedding.hasBoxForm_of_values`
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Metric Function Matrix Topology

namespace Canon

open BoxCochain Link

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A cochain whose coboundary vanishes on the simplices in a set is closed on it. -/
theorem isClosedOn_of_coboundaryOne_eq_zero {O : Set X} {u : SingularSimplex X 1 → ℝ}
    (h : ∀ s : SingularSimplex X 2, range s ⊆ O → coboundaryOne u s = 0) : IsClosedOn u O :=
  fun _ hc => AddSubgroup.mem_bot.1 (map_mem_of_mem_chainsOf
    ((evalChain u).comp (singularBoundary X 1)) (H := ⊥) (fun s hs => AddSubgroup.mem_bot.2
      ((coboundaryOne_eq_evalChain u s).symm.trans (h s hs))) hc)

/-- A cochain closed on a set has zero coboundary on the simplices in it. -/
theorem IsClosedOn.coboundaryOne_eq_zero {O : Set X} {u : SingularSimplex X 1 → ℝ}
    (h : IsClosedOn u O) {s : SingularSimplex X 2} (hs : range s ⊆ O) : coboundaryOne u s = 0 :=
  (coboundaryOne_eq_evalChain u s).trans (h _ (toChain_mem_chainsOf hs))

/-- Coboundaries commute with maps. -/
theorem coboundaryOne_comp (f : C(X, Y)) (u : SingularSimplex Y 1 → ℝ)
    (s : SingularSimplex X 2) :
    coboundaryOne (fun e => u (f.comp e)) s = coboundaryOne u (f.comp s) := rfl

/-- A carried cochain has the carried coboundary. -/
theorem coboundaryOne_boxPullback_comp {β : C(X, Y)} (hβ : Injective β)
    (u : SingularSimplex X 1 → ℝ) (s : SingularSimplex X 2) :
    coboundaryOne (boxPullback β u) (β.comp s) = coboundaryOne u s := by
  show boxPullback β u (β.comp (s.face 0)) - boxPullback β u (β.comp (s.face 1)) +
    boxPullback β u (β.comp (s.face 2)) = _
  simp only [boxPullback_comp hβ]
  rfl

/-- Cocycles pull back. -/
theorem comp_mem_relativeTwoCocycles {a : SingularSimplex Y 2 → ℝ}
    (ha : a ∈ relativeTwoCocycles (∅ : Set Y)) (f : C(X, Y)) :
    (fun s => a (f.comp s)) ∈ relativeTwoCocycles (∅ : Set X) :=
  ⟨fun τ => ha.1 (f.comp τ), fun _ hs => absurd (hs ⟨simplexVertex 0, rfl⟩) (notMem_empty _)⟩

/-- The coboundary of the difference of the values of a function at the ends is zero. -/
theorem coboundaryOne_vertex_sub (k : X → ℝ) (s : SingularSimplex X 2) :
    coboundaryOne (fun e => k (e (simplexVertex 1)) - k (e (simplexVertex 0))) s = 0 := by
  have h : ∀ (i : Fin 3) (l : Fin 2),
      (s.face i) (simplexVertex l) = s (simplexVertex (i.succAbove l)) := fun i l =>
    congrArg s (stdSimplex.map_vertex i.succAbove l)
  simp only [coboundaryOne, h]
  simp [Fin.succAbove, Fin.lt_def]

/-- On a contractible space every cocycle is a coboundary. -/
theorem exists_eq_coboundaryOne_of_contractible [ContractibleSpace X]
    {a : SingularSimplex X 2 → ℝ} (ha : a ∈ relativeTwoCocycles (∅ : Set X)) :
    ∃ b, ∀ s, a s = coboundaryOne b s := by
  obtain ⟨b, hb⟩ := exists_eq_coboundary_of_forall_cycle (a := a) fun z hz => by
    have : ContractibleSpace (univ : Set X) := (Homeomorph.Set.univ X).contractibleSpace
    obtain ⟨w, -, hw⟩ := exists_boundary_eq_of_contractible (V := (univ : Set X))
      (by rw [chainsWithin_univ]; exact AddSubgroup.mem_top z) (show z ∈ reducedCycles X 2 from hz)
    rw [← hw, evalChain_singularBoundary_eq_zero ha]
  exact ⟨b, fun s => (hb s).trans (coboundaryOne_eq_evalChain b s).symm⟩

namespace SpatialFramedLink.IsHandlebodyEmbedding

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {F : SpatialFramedLink} {S : Finset (Fin F.numComponents)}
  {o : ManifoldOrientation (𝓡 4) W}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : E4 → W} {σ : {i // i ∉ S} → ℂ × ℂ → W}

/-- The dotted ball mapped to the manifold. -/
def ballMap (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) : C(↥(F.toLink.dottedBall S Δ), W) :=
  ⟨fun x => ψ x, h.isOpenEmbedding_ball.continuous⟩

/-- A point of a handle is in the ball exactly on the collar. -/
theorem mem_range_ballMap_iff (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) (j : {i // i ∉ S})
    (p : ℂ × ℂ) : h.handleMap j p ∈ range h.ballMap ↔ 1 < ‖p.1‖ :=
  Iff.trans (by simp [ballMap, handleMap]) (h.handle_mem_image_ball_iff j p)

/-- The linking number of the meridian of a tube with its core. -/
def tubeSign (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) (j : {i // i ∉ S}) : ℝ :=
  Canon.linkingNumber (h.tubes.1.areDisjointLoops_tubeMeridian j.1 j.1)

/-- The sign of a tube is a unit, and is the linking number of the meridian with the core, the
linking numbers with the other components being zero. -/
theorem linkingNumber_tubeMeridian (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ)
    (j : {i // i ∉ S}) : (h.tubeSign j = 1 ∨ h.tubeSign j = -1) ∧
      ∀ l, (Canon.linkingNumber (h.tubes.1.areDisjointLoops_tubeMeridian j.1 l) : ℝ) =
        if l = j.1 then h.tubeSign j else 0 := by
  rcases preservesOrientationAt_or_neg (o := SolidTorus.coverManifoldOrientation)
    (o' := standardOrientation 3) (f := τ j) (x := 0)
    (by rw [differential, mfderiv_eq_fderiv]; exact h.tubes.1.deriv_bijective j 0) with hp | hp
  · refine ⟨.inl ?_, fun l => ?_⟩
    · rw [tubeSign, h.tubes.1.linkingNumber_tubeMeridian_of_positive hp, if_pos rfl, Int.cast_one]
    · rw [tubeSign, h.tubes.1.linkingNumber_tubeMeridian_of_positive hp,
        h.tubes.1.linkingNumber_tubeMeridian_of_positive hp, if_pos rfl]
      split_ifs <;> simp
  · refine ⟨.inr ?_, fun l => ?_⟩
    · rw [tubeSign, h.tubes.1.linkingNumber_tubeMeridian_of_negative hp, if_pos rfl]
      simp
    · rw [tubeSign, h.tubes.1.linkingNumber_tubeMeridian_of_negative hp,
        h.tubes.1.linkingNumber_tubeMeridian_of_negative hp, if_pos rfl]
      split_ifs <;> simp

/-- A meridian of any radius links the components as the one of radius one. -/
theorem exists_meridian (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) (j : {i // i ∉ S}) {R : ℝ}
    (hR : 0 < R) : ∃ hd : ∀ l, AreDisjointLoops (fun t => τ j (0, (R : ℂ) * unitPoint t))
        (F.curve l),
      ∀ l, (Canon.linkingNumber (hd l) : ℝ) = if l = j.1 then h.tubeSign j else 0 := by
  have hτ := h.tubes.1
  have hf : ContDiff ℝ ∞ (uncurry fun r t : ℝ => τ j (0, (r : ℂ) * unitPoint t)) :=
    (hτ.smooth j).comp (contDiff_const.prodMk
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (contDiff_unitPoint.comp contDiff_snd)))
  have hd : ∀ (r : Ioi (0 : ℝ)) l,
      AreDisjointLoops (fun t => τ j (0, ((r : ℝ) : ℂ) * unitPoint t)) (F.curve l) := fun r l =>
    { contDiff_left := (hf.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
      contDiff_right := (F.smooth l).of_le (by simp)
      periodic_left := fun t => by simp only [unitPoint_add_one]
      periodic_right := F.periodic l
      apply_ne := fun s t e => mul_ne_zero (Complex.ofReal_ne_zero.2 r.2.ne')
        (Circle.coe_ne_zero _) (hτ.eq_imp j l _ _ (e.trans (hτ.core l t).symm)).2.1 }
  refine ⟨hd ⟨R, hR⟩, fun l => ?_⟩
  rw [← (h.linkingNumber_tubeMeridian j).2 l]
  congr 1
  refine linkingNumber_eq_of_eq_intCast _ ?_
  have : PreconnectedSpace (Ioi (0 : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioi
  have key := gaussLinkingIntegral_eq_of_homotopy
    (Γ := fun (r : Ioi (0 : ℝ)) t => τ j (0, ((r : ℝ) : ℂ) * unitPoint t))
    (Δ := fun _ => F.curve l)
    (hf.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    ((contDiff_deriv_snd hf).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    ((F.smooth l).continuous.comp continuous_snd)
    (((F.smooth l).continuous_deriv (by simp)).comp continuous_snd) (fun r => hd r l)
    ⟨R, hR⟩ ⟨1, mem_Ioi.2 one_pos⟩
  simp only [Complex.ofReal_one, one_mul] at key
  rw [key]
  exact (linkingNumber_cast (hτ.areDisjointLoops_tubeMeridian j.1 l)).symm

/-- A longitude of any radius links the components as the linking matrix says. -/
theorem exists_longitude (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) (j : {i // i ∉ S}) {R : ℝ}
    (hR : 0 < R) : ∃ hd : ∀ l, AreDisjointLoops (fun t => τ j (t, (R : ℂ))) (F.curve l),
      ∀ l, Canon.linkingNumber (hd l) = F.linkingMatrix j l := by
  have hτ := h.tubes.1
  have hd : ∀ l, AreDisjointLoops (F.curve l) fun t => τ j (t, (R : ℂ)) := fun l =>
    { contDiff_left := (F.smooth l).of_le (by simp)
      contDiff_right := ((hτ.smooth j).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
      periodic_left := F.periodic l
      periodic_right := fun t => hτ.periodic j t _
      apply_ne := fun s t e => hR.ne' (Complex.ofReal_eq_zero.1
        (hτ.eq_imp j l _ _ (e.symm.trans (hτ.core l s).symm)).2.1) }
  exact ⟨fun l => (hd l).symm, fun l => by
    rw [linkingNumber_comm (hd l), linkingNumber_longitude_of_pos h.tubes j l hR (hd l)]⟩

open scoped Classical in
/-- The cocycle `y` is given in the boxes by the numbers `d`: it vanishes on an open set which with
the interior of the handlebody is everything and misses the closed cores; in each box it is `-d`
times the cocycle of the core up to a coboundary vanishing on that set; near each point of the
interior it is the combination of the cocycles of the cocores by `-A d` up to a coboundary. -/
def HasBoxForm (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) (y : SingularSimplex W 2 → ℝ)
    (d : Fin F.numComponents → ℝ) : Prop :=
  ∃ (V : Set W) (g : SingularSimplex W 1 → ℝ), IsOpen V ∧
    (ψ '' F.toLink.dottedBall S Δ ∪ ⋃ i, range (σ i)) ∪ V = univ ∧
    (∀ j, Disjoint (closure (h.handleBox h.tubeSign j '' {w | offCorePair w = 0})) V) ∧
    (∀ s : SingularSimplex W 2, range s ⊆ V → y s = 0) ∧
    (∀ q ∈ ψ '' F.toLink.dottedBall S Δ ∪ ⋃ i, range (σ i), ∃ N ∈ 𝓝 q,
      ∀ s : SingularSimplex W 2, range s ⊆ N → y s = ∑ j : {i // i ∉ S},
        -((F.linkingMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ d) j *
          boxPullback (h.handleBox h.tubeSign j) (planeCocycle offCocorePair) s +
            coboundaryOne g s) ∧
    ∀ j : {i // i ∉ S}, ∃ k : SingularSimplex (Fin 4 → ℝ) 1 → ℝ,
      (∀ e, range ((h.handleBox h.tubeSign j).comp e) ⊆ V → k e = 0) ∧
        ∀ s, y ((h.handleBox h.tubeSign j).comp s) =
          -d j * planeCocycle offCorePair s + coboundaryOne k s

/-- Outside a piece, the coboundary of a cochain of the ball is that of a cocycle vanishing
there, so the cochain is closed on the free region. -/
theorem isClosedOn_freeRegion (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) {ε r R : ℝ} (hε : 0 < ε)
    (hr : 1 < r) (ha : Disjoint (thickening ε (F.toLink.pushedDiscs S Δ)) (F.toLink.tubeCone S τ R))
    {y : SingularSimplex W 2 → ℝ}
    (hyV : ∀ s : SingularSimplex W 2, range s ⊆ (F.toLink.keptSet S Δ ψ σ ε r R)ᶜ → y s = 0)
    {G : SingularSimplex ↥(F.toLink.dottedBall S Δ) 1 → ℝ}
    (hG : ∀ s, y (h.ballMap.comp s) = coboundaryOne G s) :
    IsClosedOn G (F.toLink.freeRegion S τ Δ ε (collarRadius r) R) :=
  isClosedOn_of_coboundaryOne_eq_zero fun s hs => by
    rw [← hG]
    refine hyV _ ?_
    rintro _ ⟨t, rfl⟩ hk
    exact (h.ball_mem_keptSet_iff hε hr ha (s t)).1 hk (hs ⟨t, rfl⟩)

/-- In a handle the cocycle has a primitive which on the collar differs from that of the ball by
`A d` times the turns of the first coordinate and outside the piece turns by `±d` times the second
coordinate, up to coboundaries of functions. -/
private theorem exists_primitive (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) {ε r R ρ : ℝ}
    (hε : 0 < ε) (hr : 1 < r) (hR : 0 ≤ R)
    (hρ : ρ ∈ Ioo (collarRadius r) 1) {y : SingularSimplex W 2 → ℝ}
    (hy : y ∈ relativeTwoCocycles (∅ : Set W))
    (hyV : ∀ s : SingularSimplex W 2, range s ⊆ (F.toLink.keptSet S Δ ψ σ ε r R)ᶜ → y s = 0)
    {G : SingularSimplex ↥(F.toLink.dottedBall S Δ) 1 → ℝ}
    (hG : ∀ s, y (h.ballMap.comp s) = coboundaryOne G s) {d : Fin F.numComponents → ℝ}
    (hval : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ l, AreDisjointLoops γ (F.curve l)),
      Continuous γ → Periodic γ 1 →
      (∀ i ∉ S, ∀ t s z, ‖z‖ < R + 2 → γ t ≠ τ i (s, z)) →
      ∀ p : C(Circle, ↥(F.toLink.dottedBall S Δ)),
        (∀ t : ℝ, (p (Circle.exp (2 * π * t))).1 = ρ • (toSphereThree (γ t)).1) →
          G (circleEdge p) = ∑ l, (Canon.linkingNumber (hγ l) : ℝ) * d l)
    (j : {i // i ∉ S}) :
    ∃ (P : SingularSimplex (ℂ × ℂ) 1 → ℝ) (k k' : ℂ × ℂ → ℝ),
      (∀ s, y ((h.handleMap j).comp s) = coboundaryOne P s) ∧
      (∀ e : SingularSimplex (ℂ × ℂ) 1, range e ⊆ {p | 1 < ‖p.1‖} →
        boxPullback h.ballMap G ((h.handleMap j).comp e) - P e =
          ((F.linkingMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ d) j * planeTurns ContinuousMap.fst e +
            (k (e (simplexVertex 1)) - k (e (simplexVertex 0)))) ∧
      ∀ e : SingularSimplex (ℂ × ℂ) 1, range e ⊆ {p | p.1 ∈ ball (0 : ℂ) r ∧ R < ‖p.2‖} →
        P e = h.tubeSign j * d j * planeTurns ContinuousMap.snd e +
          (k' (e (simplexVertex 1)) - k' (e (simplexVertex 0))) := by
  obtain ⟨r₁, hr₁, hρ₁⟩ :=
    exists_collarRadius_eq (ρ := ρ) ⟨(collarRadius_mem hr).1.trans hρ.1, hρ.2⟩
  have hr₁r : r₁ < r := (collarRadius_lt_iff (by linarith) (by linarith)).1 (hρ₁ ▸ hρ.1)
  have hR2 : 0 < R + 2 := by linarith
  have hJ := h.isOpenEmbedding_ball
  obtain ⟨P, hP⟩ :=
    exists_eq_coboundaryOne_of_contractible (comp_mem_relativeTwoCocycles hy (h.handleMap j))
  have hcl : IsClosedOn (fun e => boxPullback h.ballMap G ((h.handleMap j).comp e) - P e)
      {p | 1 < ‖p.1‖} := isClosedOn_of_coboundaryOne_eq_zero fun s hs => by
    obtain ⟨t, ht⟩ := exists_comp_eq (β := h.ballMap) (σ := (h.handleMap j).comp s) hJ.isEmbedding
      (by rintro _ ⟨t, rfl⟩; exact (h.mem_range_ballMap_iff j _).2 (hs ⟨t, rfl⟩))
    have h1 : coboundaryOne (fun e => boxPullback h.ballMap G ((h.handleMap j).comp e)) s =
        y ((h.handleMap j).comp s) := by
      rw [coboundaryOne_comp, ← ht, coboundaryOne_boxPullback_comp hJ.injective, hG]
    have h2 := hP s
    simp only [coboundaryOne] at h1 h2 ⊢
    linarith
  have hclA : IsClosedOn P {p | p.1 ∈ ball (0 : ℂ) r ∧ R < ‖p.2‖} :=
    isClosedOn_of_coboundaryOne_eq_zero fun s hs => by
      rw [← hP]
      refine hyV _ ?_
      rintro _ ⟨t, rfl⟩
      exact h.handle_notMem_keptSet hε hr j (mem_ball_zero_iff.1 (hs ⟨t, rfl⟩).1) (hs ⟨t, rfl⟩).2
  obtain ⟨c, k, hk⟩ := exists_eq_turns_fst_of_isClosedOn zero_le_one hcl
  obtain ⟨q, k', hk'⟩ := exists_eq_turns_snd_of_isClosedOn (convex_ball (0 : ℂ) r)
    (mem_ball_self (by linarith)) hR hclA
  -- the multipliers, from loops at the radius `ρ`
  have hloop : ∀ (Q : C(Circle, ℂ × ℂ)) (γ : ℝ → EuclideanSpace ℝ (Fin 3))
      (hγ : ∀ l, AreDisjointLoops γ (F.curve l)), Continuous γ → Periodic γ 1 →
      (∀ i ∉ S, ∀ t s z, ‖z‖ < R + 2 → γ t ≠ τ i (s, z)) →
      (∀ z, ‖(Q z).1‖ = r₁ ∧ R < ‖(Q z).2‖) →
      (∀ t : ℝ, σ j (Q (Circle.exp (2 * π * t))) = ψ (ρ • (toSphereThree (γ t)).1)) →
      ∑ l, (Canon.linkingNumber (hγ l) : ℝ) * d l =
        c * planeTurns ContinuousMap.fst (circleEdge Q) +
          q * planeTurns ContinuousMap.snd (circleEdge Q) := by
    intro Q γ hγ hc hp hout hQ hQγ
    have hmem : ∀ t, ρ • (toSphereThree (γ t)).1 ∈ F.toLink.dottedBall S Δ := fun t =>
      smul_toSphereThree_mem_dottedBall
        ⟨half_lt.trans ((collarRadius_mem hr).1.trans hρ.1), hρ.2⟩ fun hm => by
          obtain ⟨l, s, hs⟩ := mem_iUnion.1 hm
          exact (hγ l).apply_ne t s hs.symm
    have hQJ : ∀ z, h.handleMap j (Q z) ∈ range h.ballMap := fun z =>
      (h.mem_range_ballMap_iff j _).2 ((hQ z).1 ▸ hr₁)
    obtain ⟨p, hpz⟩ : ∃ p : C(Circle, ↥(F.toLink.dottedBall S Δ)),
        ∀ z, h.ballMap (p z) = h.handleMap j (Q z) :=
      ⟨⟨fun z => hJ.isEmbedding.toHomeomorph.symm ⟨_, hQJ z⟩, (Homeomorph.continuous _).comp
        (((h.handleMap j).continuous.comp Q.continuous).subtype_mk _)⟩, fun z =>
          congrArg Subtype.val (hJ.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hQJ z⟩)⟩
    have hG' := hval γ hγ hc hp hout p fun t =>
      h.ball_injective (p _).2 (hmem t) ((hpz _).trans (hQγ t))
    have h1 := hk (circleEdge Q) (by
      rintro _ ⟨t, rfl⟩
      exact hr₁.trans_eq (hQ _).1.symm)
    have h2 := hk' (circleEdge Q) (by
      rintro _ ⟨t, rfl⟩
      exact ⟨mem_ball_zero_iff.2 ((hQ _).1.trans_lt hr₁r), (hQ _).2⟩)
    have hv : circleEdge Q (simplexVertex 1) = circleEdge Q (simplexVertex 0) := by
      simp [circleEdge, simplexVertex]
    have hbp : boxPullback h.ballMap G ((h.handleMap j).comp (circleEdge Q)) =
        G (circleEdge p) := by
      rw [show (h.handleMap j).comp (circleEdge Q) = h.ballMap.comp (circleEdge p) from
        ContinuousMap.ext fun t => (hpz _).symm, boxPullback_comp hJ.injective]
    rw [hbp, hG', hv] at h1
    rw [hv] at h2
    linarith
  have hturn : ∀ (Q : C(Circle, ℂ × ℂ)) (a : C(ℂ × ℂ, ℂ)) (m : ℝ), 0 < m →
      (∀ z : Circle, a (Q z) = (m : ℂ) * z) → planeTurns a (circleEdge Q) = 1 := by
    intro Q a m hm hQ
    rw [← planeTurns_circleEdge (ContinuousMap.id Circle)
      ⟨fun z : Circle => (z : ℂ), continuous_subtype_val⟩ fun _ => rfl]
    exact planeTurns_congr (fun t => Circle.coe_ne_zero _) fun t =>
      ⟨m, hm, (hQ _).trans (Complex.real_smul).symm⟩
  have hc : c = ((F.linkingMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ d) j := by
    obtain ⟨hd, hlk⟩ := h.exists_longitude j hR2
    let Q : C(Circle, ℂ × ℂ) := ⟨fun z => ((r₁ : ℂ) * z, ((R + 2 : ℝ) : ℂ)), by fun_prop⟩
    have h1 := hloop Q _ hd (hd j.1).contDiff_left.continuous (hd j.1).periodic_left
      (fun i _ t s z hz he => by
        have hn := congrArg norm (h.tubes.1.eq_imp j.1 i _ _ he).2.1
        rw [Complex.norm_real, Real.norm_of_nonneg hR2.le] at hn
        linarith)
      (fun z => ⟨by simp [Q, Circle.norm_coe, abs_of_pos (one_pos.trans hr₁)], by
        simp only [Q, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_of_nonneg hR2.le]
        linarith⟩)
      fun t => by
        have := h.attach j t ((R + 2 : ℝ) : ℂ) r₁ hr₁
        simpa [Q, unitPoint, hρ₁] using this
    rw [hturn Q ContinuousMap.fst r₁ (by linarith) fun z => rfl,
      planeTurns_eq_zero_of_const (c := ((R + 2 : ℝ) : ℂ))
        (Complex.ofReal_ne_zero.2 hR2.ne') fun t => rfl] at h1
    simp only [mul_one, mul_zero, add_zero] at h1
    rw [← h1]
    simp only [mulVec, dotProduct, Matrix.map_apply, hlk]
  have hq : q = h.tubeSign j * d j := by
    obtain ⟨hd, hlk⟩ := h.exists_meridian j hR2
    let Q : C(Circle, ℂ × ℂ) := ⟨fun z => ((r₁ : ℂ), ((R + 2 : ℝ) : ℂ) * z), by fun_prop⟩
    have h1 := hloop Q _ hd (hd j.1).contDiff_left.continuous (hd j.1).periodic_left
      (fun i _ t s z hz he => by
        have hn := congrArg norm (h.tubes.1.eq_imp j.1 i _ _ he).2.1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR2.le, unitPoint, Circle.norm_coe,
          mul_one] at hn
        linarith)
      (fun z => ⟨by simp [Q, abs_of_pos (one_pos.trans hr₁)], by
        simp only [Q, ContinuousMap.coe_mk, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hR2.le]
        linarith⟩)
      fun t => by
        have := h.attach j 0 (((R + 2 : ℝ) : ℂ) * unitPoint t) r₁ hr₁
        simpa [Q, unitPoint, hρ₁] using this
    rw [hturn Q ContinuousMap.snd (R + 2) hR2 fun z => rfl,
      planeTurns_eq_zero_of_const (c := (r₁ : ℂ))
        (Complex.ofReal_ne_zero.2 (by linarith)) fun t => rfl] at h1
    simp only [hlk, mul_zero, zero_add, mul_one, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h1
    exact h1.symm
  subst hc hq
  exact ⟨P, k, k', hP, hk, hk'⟩

/-- Primitives of the ball and of the handles compared by turns make one cochain near the interior
of the handlebody, by which the cocycle is a combination of the cocycles of the cocores. -/
private theorem exists_normalForm (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ)
    {y : SingularSimplex W 2 → ℝ} {G : SingularSimplex ↥(F.toLink.dottedBall S Δ) 1 → ℝ}
    (hG : ∀ s, y (h.ballMap.comp s) = coboundaryOne G s)
    (P : {i // i ∉ S} → SingularSimplex (ℂ × ℂ) 1 → ℝ) (k : {i // i ∉ S} → ℂ × ℂ → ℝ)
    (c : {i // i ∉ S} → ℝ) (hP : ∀ j s, y ((h.handleMap j).comp s) = coboundaryOne (P j) s)
    (hk : ∀ j (e : SingularSimplex (ℂ × ℂ) 1), range e ⊆ {p | 1 < ‖p.1‖} →
      boxPullback h.ballMap G ((h.handleMap j).comp e) - P j e =
        c j * planeTurns ContinuousMap.fst e +
          (k j (e (simplexVertex 1)) - k j (e (simplexVertex 0)))) :
    ∃ g : SingularSimplex W 1 → ℝ, ∀ x ∈ ψ '' F.toLink.dottedBall S Δ ∪ ⋃ i, range (σ i),
      ∃ N ∈ 𝓝 x, ∀ s : SingularSimplex W 2, range s ⊆ N → y s = ∑ j : {i // i ∉ S},
        -c j * boxPullback (h.handleBox h.tubeSign j) (planeCocycle offCocorePair) s +
          coboundaryOne g s := by
  classical
  have hJ := h.isOpenEmbedding_ball
  have hsinj : ∀ j, Injective (h.handleMap j) := fun j => (h.isOpenEmbedding_handle j).injective
  have hdisj : ∀ {n : ℕ} (i j : {i // i ∉ S}) (e e' : SingularSimplex (ℂ × ℂ) n),
      (h.handleMap i).comp e = (h.handleMap j).comp e' → i = j := fun i j e e' he =>
    (h.handle_injective i j _ _ (DFunLike.congr_fun he (simplexVertex 0))).1
  let P' : {i // i ∉ S} → SingularSimplex (ℂ × ℂ) 1 → ℝ := fun j e =>
    P j e + c j * planeTurns ContinuousMap.fst e +
      (k j (e (simplexVertex 1)) - k j (e (simplexVertex 0)))
  let g : SingularSimplex W 1 → ℝ := fun e =>
    if range e ⊆ range h.ballMap then boxPullback h.ballMap G e
    else ∑ j, boxPullback (h.handleMap j) (P' j) e
  have hgσ : ∀ j e, g ((h.handleMap j).comp e) = P' j e := fun j e => by
    simp only [g]
    split_ifs with hr'
    · have := hk j e (by
        rintro _ ⟨t, rfl⟩
        exact (h.mem_range_ballMap_iff j _).1 (hr' ⟨t, rfl⟩))
      simp only [P']
      linarith
    · rw [Finset.sum_eq_single j (fun i _ hij => boxPullback_eq_zero fun e' he' => absurd
        (hdisj i j e' e he') hij) (fun hj => absurd (Finset.mem_univ j) hj),
        boxPullback_comp (hsinj j)]
  have hδg : ∀ j (s : SingularSimplex (ℂ × ℂ) 2), coboundaryOne g ((h.handleMap j).comp s) =
      coboundaryOne (P j) s + c j * planeCocycle ContinuousMap.fst s := fun j s => by
    show g ((h.handleMap j).comp (s.face 0)) - g ((h.handleMap j).comp (s.face 1)) +
      g ((h.handleMap j).comp (s.face 2)) = _
    rw [hgσ, hgσ, hgσ]
    have h0 := coboundaryOne_vertex_sub (k j) s
    simp only [P', coboundaryOne, planeCocycle] at h0 ⊢
    linear_combination h0
  have hne : ∀ j, h.tubeSign j ≠ 0 := fun j => by
    rcases (h.linkingNumber_tubeMeridian j).1 with e | e <;> rw [e] <;> norm_num
  refine ⟨g, fun x hx => ?_⟩
  by_cases hxC : x ∈ range h.ballMap
  · refine ⟨_, hJ.isOpen_range.mem_nhds hxC, fun s hs => ?_⟩
    obtain ⟨t, rfl⟩ := exists_comp_eq (β := h.ballMap) hJ.isEmbedding hs
    have hz : ∀ j : {i // i ∉ S},
        boxPullback (h.handleBox h.tubeSign j) (planeCocycle offCocorePair)
          (h.ballMap.comp t) = 0 :=
      fun j => boxPullback_eq_zero fun e he => absurd
        ((h.mem_range_ballMap_iff j _).1 ⟨_, (DFunLike.congr_fun he (simplexVertex 0)).symm⟩)
        (norm_boxMap_fst_lt _ _).not_gt
    rw [Finset.sum_eq_zero fun j _ => by rw [hz j, mul_zero], zero_add, hG]
    have hg : ∀ e : SingularSimplex ↥(F.toLink.dottedBall S Δ) 1, g (h.ballMap.comp e) = G e :=
      fun e => (if_pos (range_comp_subset_range e h.ballMap)).trans
        (boxPullback_comp hJ.injective _ e)
    simp only [coboundaryOne]
    exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (hg _).symm (hg _).symm) (hg _).symm
  · obtain ⟨j, p, rfl⟩ := mem_iUnion.1 (hx.resolve_left fun hm => hxC (by
      obtain ⟨w, hw, rfl⟩ := hm; exact ⟨⟨w, hw⟩, rfl⟩))
    have hp1 : ‖p.1‖ ≤ 1 := not_lt.1 fun hp => hxC ((h.mem_range_ballMap_iff j p).2 hp)
    have hothers : ∀ (s : SingularSimplex (ℂ × ℂ) 2) i, i ≠ j →
        boxPullback (h.handleBox h.tubeSign i) (planeCocycle offCocorePair)
          ((h.handleMap j).comp s) = 0 :=
      fun s i hij => boxPullback_eq_zero fun e he => absurd
        (hdisj i j ((boxMap (h.tubeSign i)).comp e) s he) hij
    rcases hp1.lt_or_eq with hlt | heq
    · refine ⟨range (h.handleBox h.tubeSign j), ?_, fun s hs => ?_⟩
      · refine (h.isOpenEmbedding_handleBox j (hne j)).isOpen_range.mem_nhds ?_
        show σ j p ∈ range (σ j ∘ boxMap _)
        rw [range_comp, range_boxMap (hne j)]
        exact mem_image_of_mem _ ⟨mem_ball_zero_iff.2 hlt, trivial⟩
      obtain ⟨e, rfl⟩ := exists_comp_eq (h.isOpenEmbedding_handleBox j (hne j)).isEmbedding hs
      have he : (h.handleBox h.tubeSign j).comp e =
          (h.handleMap j).comp ((boxMap (h.tubeSign j)).comp e) := rfl
      have hpc : planeCocycle ContinuousMap.fst ((boxMap (h.tubeSign j)).comp e) =
          planeCocycle offCocorePair e := by
        have hface : ∀ i, SingularSimplex.face ((boxMap (h.tubeSign j)).comp e) i =
            (boxMap (h.tubeSign j)).comp (SingularSimplex.face e i) := fun i => rfl
        simp only [planeCocycle, hface, planeTurns_fst_comp_boxMap]
      rw [Finset.sum_eq_single j (fun i _ hij => by rw [he, hothers _ i hij, mul_zero])
        (fun hj => absurd (Finset.mem_univ j) hj),
        boxPullback_comp (h.isOpenEmbedding_handleBox j (hne j)).injective _ e, he, hδg j, hP j,
        hpc]
      ring
    · have hopen : IsOpen {w : ℂ × ℂ | w.1 ≠ 0} := isOpen_ne.preimage continuous_fst
      refine ⟨σ j '' {w | w.1 ≠ 0}, ((h.isOpenEmbedding_handle j).isOpenMap _ hopen).mem_nhds
        (mem_image_of_mem _ (norm_pos_iff.1 (heq ▸ one_pos))), fun s hs => ?_⟩
      obtain ⟨e, rfl⟩ := exists_comp_eq (β := h.handleMap j)
        (h.isOpenEmbedding_handle j).isEmbedding (hs.trans (image_subset_range _ _))
      have hnz : ∀ t, (e t).1 ≠ 0 := fun t => by
        obtain ⟨w, hw, he⟩ := hs ⟨t, rfl⟩
        exact (hsinj j he) ▸ hw
      have hz : boxPullback (h.handleBox h.tubeSign j) (planeCocycle offCocorePair)
          ((h.handleMap j).comp e) = 0 := boxPullback_eq_zero fun e' he => by
        refine planeCocycle_eq_zero fun t ht => hnz t ?_
        have he' : (boxMap (h.tubeSign j)) (e' t) = e t := hsinj j (DFunLike.congr_fun he t)
        exact he' ▸ boxMap_fst_eq_zero_iff.2 ht
      rw [Finset.sum_eq_single j (fun i _ hij => by rw [hothers _ i hij, mul_zero])
        (fun hj => absurd (Finset.mem_univ j) hj), hz, mul_zero, zero_add, hδg j, hP j,
        planeCocycle_eq_zero (a := ContinuousMap.fst) hnz, mul_zero, add_zero]

/-- A cocycle vanishing outside a piece, a coboundary on the ball with far values linked by `d`,
has the form of `d` in the boxes. -/
theorem hasBoxForm_of_values [T2Space W] (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) {ε r R ρ : ℝ}
    (hε : 0 < ε) (hr : 1 < r) (hR : 0 ≤ R)
    (ha : Disjoint (thickening ε (F.toLink.pushedDiscs S Δ)) (F.toLink.tubeCone S τ R))
    (hρ : ρ ∈ Ioo (collarRadius r) 1) {y : SingularSimplex W 2 → ℝ}
    (hy : y ∈ relativeTwoCocycles (∅ : Set W))
    (hyV : ∀ s : SingularSimplex W 2, range s ⊆ (F.toLink.keptSet S Δ ψ σ ε r R)ᶜ → y s = 0)
    {G : SingularSimplex ↥(F.toLink.dottedBall S Δ) 1 → ℝ}
    (hG : ∀ s, y (h.ballMap.comp s) = coboundaryOne G s) {d : Fin F.numComponents → ℝ}
    (hval : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ l, AreDisjointLoops γ (F.curve l)),
      Continuous γ → Periodic γ 1 →
      (∀ i ∉ S, ∀ t s z, ‖z‖ < R + 2 → γ t ≠ τ i (s, z)) →
      ∀ p : C(Circle, ↥(F.toLink.dottedBall S Δ)),
        (∀ t : ℝ, (p (Circle.exp (2 * π * t))).1 = ρ • (toSphereThree (γ t)).1) →
          G (circleEdge p) = ∑ l, (Canon.linkingNumber (hγ l) : ℝ) * d l) :
    h.HasBoxForm y d := by
  classical
  choose P k k' hP hk hk' using h.exists_primitive hε hr hR hρ hy hyV hG hval
  obtain ⟨g, hg⟩ := h.exists_normalForm hG P k _ hP hk
  refine ⟨(F.toLink.keptSet S Δ ψ σ ε r R)ᶜ, g,
    (h.isCompact_keptSet hε hr R).isClosed.isOpen_compl, ?_, fun j => ?_, hyV, hg, fun j => ?_⟩
  · exact eq_univ_of_forall fun x => (em (x ∈ F.toLink.keptSet S Δ ψ σ ε r R)).imp
      (fun hx => Link.keptSet_subset hε hr R hx) id
  · have hC : IsCompact (σ j '' (closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℂ))) :=
      ((isCompact_closedBall _ _).prod isCompact_singleton).image
        (h.isOpenEmbedding_handle j).continuous
    refine disjoint_compl_right.mono_left ((closure_minimal ?_ hC.isClosed).trans ?_)
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, ⟨mem_closedBall_zero_iff.2 (norm_boxMap_fst_lt _ w).le,
        (boxMap_snd_eq_zero_iff (h.linkingNumber_tubeMeridian j).1).2 hw⟩, rfl⟩
    · rintro _ ⟨⟨a, z⟩, ⟨-, hz⟩, rfl⟩
      exact h.handle_mem_keptSet hr ha j (p := (a, z))
        (by rw [mem_singleton_iff.1 hz]; simpa using hR)
  · let B := boxMap (h.tubeSign j)
    refine ⟨fun e => P j (B.comp e) - h.tubeSign j * d j * planeTurns ContinuousMap.snd (B.comp e) -
      (k' j (B.comp e (simplexVertex 1)) - k' j (B.comp e (simplexVertex 0))), fun e he => ?_,
      fun (s : SingularSimplex (Fin 4 → ℝ) 2) => ?_⟩
    · have := hk' j (B.comp e) (by
        rintro _ ⟨t, rfl⟩
        refine ⟨mem_ball_zero_iff.2 ((norm_boxMap_fst_lt _ _).trans hr), not_le.1 fun hle => ?_⟩
        exact he ⟨t, rfl⟩ (h.handle_mem_keptSet hr ha j hle))
      linarith
    · have hs2 : (h.tubeSign j) ^ 2 = 1 := by
        rcases (h.linkingNumber_tubeMeridian j).1 with e | e <;> rw [e] <;> norm_num
      have h0 := coboundaryOne_vertex_sub (fun w => k' j (B w)) s
      have ht : ∀ i, planeTurns ContinuousMap.snd (B.comp (s.face i)) =
          -h.tubeSign j * planeTurns offCorePair (s.face i) := fun i =>
        planeTurns_snd_comp_boxMap (h.linkingNumber_tubeMeridian j).1 _
      rw [show (h.handleBox h.tubeSign j).comp s = (h.handleMap j).comp (B.comp s) from rfl, hP j]
      show P j (B.comp (s.face 0)) - P j (B.comp (s.face 1)) + P j (B.comp (s.face 2)) = _
      simp only [coboundaryOne, planeCocycle, ht, ContinuousMap.comp_apply] at h0 ⊢
      linear_combination h0 -
        d j * (planeTurns offCorePair (s.face 0) - planeTurns offCorePair (s.face 1) +
          planeTurns offCorePair (s.face 2)) * hs2

end SpatialFramedLink.IsHandlebodyEmbedding

end Canon

end
