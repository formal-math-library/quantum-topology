/-
One cube of a stack, filled and pushed away from the seam.
-/
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.JuxtaposedSurgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.Stack.StraightPresentation
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleExterior
import Canon.Lemmas.StatementNotions.Tubes.MarginPush

/-!
# Half of a stacked filling

In one of two stacked cubes the tubes ending on the seam become parts of circles.  What is left
of that cube goes into the glued manifold by the filling followed by the push away from those
tubes, and the tubes ending on the other face keep their discs.

## Main definitions and results

* `StatementNotions.Tubes.halfDomain`.
* `StatementNotions.Tubes.exists_halfFilling`.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

open FiniteTypeFoundations

namespace StatementNotions.Tubes

variable {g f k : ℕ}

/-- The cube without the open tubes of the link and of the arcs ending on the face `top`. -/
def halfDomain (K : ArcIndex g f → ℝ × ℂ → Space) (J : Fin k → ℝ × ℂ → Space) (top : Bool) :
    Set Space :=
  {y | y ∈ cubeExterior J ∧
    ∀ a, ArcIndex.isTop a = top → y ∉ K a '' {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ ‖p.2‖ < 1}}

variable {S : FramedTangleB (g + f) k} {K : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space}

/-- The tubes of the arcs are outside those of the link. -/
theorem arc_mem_cubeExterior (hT : AreTubesOf S K J) (a : ArcIndex g f) (p : TubeDomain) :
    K a ((p.1 : ℝ), (p.2 : ℂ)) ∈ cubeExterior J := by
  obtain ⟨-, -, hend, hint, -, -, -, hdisj⟩ := hT
  have hw := mem_closedBall_zero_iff.1 p.2.2
  refine ⟨?_, fun h => ?_⟩
  · rcases eq_or_ne (p.1 : ℝ) 0 with h | h
    · rw [h, (hend a _ hw).1]
      exact (mem_modelSurface_zero.1 (endPoint a false (p.2 : ℂ)).2).1
    rcases eq_or_ne (p.1 : ℝ) 1 with h' | h'
    · rw [h', (hend a _ hw).2]
      exact (mem_modelSurface_zero.1 (endPoint a true (p.2 : ℂ)).2).1
    obtain ⟨h0, h1, h2⟩ := hint a _ ⟨p.1.2.1.lt_of_ne h.symm, p.1.2.2.lt_of_ne h'⟩ _ hw
    exact ⟨h0.le, h1.le, h2.le⟩
  · obtain ⟨j, ⟨t', w'⟩, hw', e⟩ := mem_iUnion.1 h
    exact hdisj a j _ _ t' w' p.1.2 hw
      ((show ‖w'‖ < 1 from hw').le.trans one_le_two) e.symm

variable {T : BottomTopTangle g f}

/-- **Half of a stacked filling.** For a map `lam` of the exterior into a space and discs `u` of
the tubes ending off the face `top`, there are a map of the half domain and maps of the solid tori
with the listed properties. -/
theorem exists_halfFilling (hT : AreTubesOf S K J) (hF : IsFilledBy K J T) (top : Bool)
    {X : Type} [TopologicalSpace X] [T2Space X] (lam : C(T.exterior, X))
    (hlam : Function.Injective lam) (u : ArcIndex g f → C(TubeDomain, X))
    (hu : ∀ a p (hp : T.tube a p ∈ T.exterior), ArcIndex.isTop a ≠ top → ‖(p.2 : ℂ)‖ = 1 →
      u a p = lam ⟨_, hp⟩)
    (hu' : ∀ a p, ArcIndex.isTop a ≠ top → ‖(p.2 : ℂ)‖ < 1 → u a p ∉ range lam)
    (hui : ∀ a a' p p', ArcIndex.isTop a ≠ top → ArcIndex.isTop a' ≠ top → ‖(p.2 : ℂ)‖ ≤ 1 →
      ‖(p'.2 : ℂ)‖ ≤ 1 → u a p = u a' p' → a = a' ∧ p = p') :
    ∃ (m : C(halfDomain K J top, X)) (μ : Fin k → C(Circle × closedBall (0 : ℂ) 1, X)),
      Function.Injective m ∧
      Function.Injective (fun p : Fin k × (Circle × closedBall (0 : ℂ) 1) => μ p.1 p.2) ∧
      (∀ (y : halfDomain K J top) a p, ArcIndex.isTop a ≠ top → ‖(p.2 : ℂ)‖ ≤ 1 →
        (y : Space) = K a ((p.1 : ℝ), (p.2 : ℂ)) → m y = u a p) ∧
      (∀ (y : halfDomain K J top) a p hp, ArcIndex.isTop a = top →
        (y : Space) = K a ((p.1 : ℝ), (p.2 : ℂ)) →
        m y = lam ⟨T.tube a (pushParam p), hp⟩) ∧
      (∀ (y : halfDomain K J top) (q : modelSurface 0 0) hq, (y : Space) = q →
        m y = lam ⟨T.param q, hq⟩) ∧
      (∀ (y : halfDomain K J top) (x : T.exterior), m y = lam x → (x : T.carrier) ∈ T.dugFace top →
        (y : Space) 2 = faceHeight top) ∧
      (∀ i p (x : T.exterior), (x : T.carrier) ∈ T.dugFace top → μ i p ≠ lam x) ∧
      (∀ i p, μ i p ∈ range lam) ∧
      (∀ y i p, m y = μ i p →
        ‖(p.2 : ℂ)‖ = 1 ∧ ∃ t θ, (y : Space) = J i (t, Circle.exp θ)) ∧
      (∀ (y : halfDomain K J top) i t θ, (y : Space) = J i (t, Circle.exp θ) →
        m y = μ i (Circle.exp θ,
          ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩)) ∧
      (∀ x, lam x ∈ range m ∨ (∃ i p, μ i p = lam x) ∨
        ∃ a p, ArcIndex.isTop a = top ∧ ‖(p.2 : ℂ)‖ < 1 + marginHeight p.1 ∧
          (x : T.carrier) = T.tube a p) ∧
      (∀ y, m y ∈ range lam ∨
        ∃ a p, ArcIndex.isTop a ≠ top ∧ ‖(p.2 : ℂ)‖ < 1 ∧ m y = u a p) ∧
      ∀ a p (x : T.exterior), ArcIndex.isTop a = top → (x : T.carrier) = T.tube a p →
        (‖(p.2 : ℂ)‖ < 1 + marginHeight p.1 → ∀ y, m y ≠ lam x) ∧ ∀ i q, μ i q ≠ lam x := by
  classical
  obtain ⟨hm, ν, hmi, hνi, hcov, hmeet, hparam, htube, hglue⟩ := hF
  obtain ⟨Ψ, hΨi, hΨt, hΨfix⟩ := exists_marginPush T top
  have hKmem := arc_mem_cubeExterior hT
  have hcirc := fun i t (ζ : Circle) => hT.circle_mem_cubeExterior i t (Circle.norm_coe ζ)
  have hQ : ∀ q : modelSurface 0 0, (q : Space) ∈ cubeExterior J := fun q =>
    hT.boundary_mem_cubeExterior (mem_modelSurface_zero.1 q.2).1 (mem_modelSurface_zero.1 q.2).2
  obtain ⟨hKt, -, hend, -, hJ, hKinj, -, hdisj⟩ := hT
  have hhK : ∀ a p, hm ⟨_, hKmem a p⟩ = T.tube a p := fun a p => htube ⟨_, hKmem a p⟩ a p rfl
  -- the common points with a solid torus
  have hrim : ∀ y i p, hm y = ν i p → ∃ t θ, (y : Space) = J i (t, Circle.exp θ) := by
    rintro y i ⟨ζ, z⟩ e
    have hz := hmeet _ _ _ e
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
    obtain ⟨φ, hφ⟩ := Circle.exp_surjective
      ⟨(z : ℂ), by simpa [Submonoid.unitSphere] using hz⟩
    have ht : 2 * Real.pi * (φ / (2 * Real.pi)) = φ := mul_div_cancel₀ _ (by positivity)
    refine ⟨φ / (2 * Real.pi), θ, congrArg Subtype.val (hmi (e.trans ?_) :
      y = ⟨_, hcirc i (φ / (2 * Real.pi)) (Circle.exp θ)⟩)⟩
    rw [hglue _ i _ θ rfl]
    refine congrArg (fun w => ν i (Circle.exp θ, w)) (Subtype.ext ?_)
    show (z : ℂ) = (Circle.exp (2 * Real.pi * (φ / (2 * Real.pi))) : ℂ)
    rw [ht, hφ]
  have hνK : ∀ i p a p', ν i p ≠ T.tube a p' := fun i p a p' e => by
    obtain ⟨t, θ, hy⟩ := hrim ⟨_, hKmem a p'⟩ i p ((hhK a p').trans e.symm)
    exact hdisj a i _ _ t _ p'.1.2 (mem_closedBall_zero_iff.1 p'.2.2)
      ((Circle.norm_coe (Circle.exp θ)).trans_le one_le_two) hy
  have hνQ : ∀ i p q, ν i p ≠ T.param q := fun i p q e => by
    obtain ⟨t, θ, hy⟩ := hrim ⟨_, hQ q⟩ i p ((hparam _ q rfl).trans e.symm)
    exact (mem_modelSurface_zero.1 q.2).2 (by
      rw [show (q : Space) = J i (t, Circle.exp θ) from hy]
      exact (hJ i t _ ((Circle.norm_coe _).trans_le one_le_two)).1)
  have hνE : ∀ i p, ν i p ∈ T.exterior := fun i p h => by
    obtain ⟨a, q, -, e⟩ := mem_iUnion.1 h
    exact hνK i p a q e.symm
  -- what the push fixes
  have hfixν : ∀ i p, Ψ ⟨_, hνE i p⟩ = ⟨_, hνE i p⟩ := fun i p =>
    hΨfix _ fun a _ q _ e => hνK i p a q e
  have hfixK : ∀ a p hp, ArcIndex.isTop a ≠ top →
      Ψ ⟨T.tube a p, hp⟩ = ⟨T.tube a p, hp⟩ := fun a p hp ha =>
    hΨfix _ fun a' ha' q _ e => ha (by
      rw [(Prod.mk.inj (T.isEmbedding_tube.injective (a₁ := (a, p)) (a₂ := (a', q)) e)).1, ha'])
  have hfixQ : ∀ q hq, Ψ ⟨T.param q, hq⟩ = ⟨T.param q, hq⟩ := fun q hq => by
    by_cases hc : ∃ a, ArcIndex.isTop a = top ∧ ∃ p, T.param q = T.tube a p
    · obtain ⟨a, ha, p, hp⟩ := hc
      have hb : p.1 = 0 ∨ p.1 = 1 := (T.tube_mem_boundary_iff a p).1 (by
        show T.tube a p ∈ TopManifold.manifoldBoundary 3 T.carrier
        rw [← hp, ← T.range_param]
        exact mem_range_self q)
      rw [show (⟨T.param q, hq⟩ : T.exterior) = ⟨T.tube a p, hp ▸ hq⟩ from Subtype.ext hp]
      refine Subtype.ext ((hΨt a ha p _).trans ?_)
      rw [pushParam_eq_self (hb.imp id Or.inl)]
    · exact hΨfix _ fun a ha p _ e => hc ⟨a, ha, p, e⟩
  have hΨimg : ∀ z a p, ArcIndex.isTop a = top → ‖(p.2 : ℂ)‖ < 2 →
      (Ψ z : T.carrier) = T.tube a p →
      ∃ p', (z : T.carrier) = T.tube a p' ∧ 1 ≤ ‖(p'.2 : ℂ)‖ ∧ pushParam p' = p :=
    fun z a p ha hp e => by
      by_cases hz : ∃ b, ArcIndex.isTop b = top ∧ ∃ q, (z : T.carrier) = T.tube b q
      · obtain ⟨b, hb, q, hq⟩ := hz
        have hmem : T.tube b q ∈ T.exterior := hq ▸ z.2
        rw [show z = ⟨_, hmem⟩ from Subtype.ext hq, hΨt b hb q] at e
        obtain ⟨rfl, e2⟩ := Prod.mk.inj (T.isEmbedding_tube.injective
          (a₁ := (b, pushParam q)) (a₂ := (a, p)) e)
        exact ⟨q, hq, (T.tube_mem_exterior_iff b q).1 hmem, e2⟩
      · rw [hΨfix z fun b hb q _ e' => hz ⟨b, hb, q, e'⟩] at e
        exact absurd ⟨a, ha, p, e⟩ hz
  have hlens : ∀ z a p, ArcIndex.isTop a = top → (Ψ z : T.carrier) = T.tube a p →
      1 + marginHeight p.1 ≤ ‖(p.2 : ℂ)‖ := fun z a p ha e => by
    by_cases hp : ‖(p.2 : ℂ)‖ < 2
    · obtain ⟨p', -, hp', rfl⟩ := hΨimg z a p ha hp e
      exact one_le_norm_pushParam hp'
    · linarith [marginHeight_le p.1]
  -- the map
  let P := {a : ArcIndex g f // ArcIndex.isTop a ≠ top} × {p : TubeDomain | ‖(p.2 : ℂ)‖ ≤ 1}
  have : CompactSpace {p : TubeDomain | ‖(p.2 : ℂ)‖ ≤ 1} := isCompact_iff_compactSpace.1
    (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const).isCompact
  have hKconn : ∀ (a : ArcIndex g f) (p : TubeDomain), ArcIndex.isTop a ≠ top →
      K a ((p.1 : ℝ), (p.2 : ℂ)) ∈ halfDomain K J top := by
    refine fun a p ha => ⟨hKmem a p, ?_⟩
    rintro a' ha' ⟨⟨s, v⟩, ⟨hs, hv⟩, e⟩
    have e' := hKinj (x₁ := (a', s, v)) (x₂ := (a, (p.1 : ℝ), (p.2 : ℂ)))
      ⟨hs, (show ‖v‖ < 1 from hv).le.trans one_le_two⟩
      ⟨p.1.2, mem_closedBall_zero_iff.1 p.2.2⟩ e
    obtain ⟨rfl, -⟩ := Prod.mk.inj e'
    exact ha ha'
  let b : P → halfDomain K J top := fun q => ⟨_, hKconn q.1.1 q.2.1 q.1.2⟩
  let ym : halfDomain K J top → T.carrier := fun y => hm ⟨y, y.2.1⟩
  have hym : Continuous ym := hm.continuous.comp (continuous_subtype_val.subtype_mk _)
  let Z : Set (halfDomain K J top) := ym ⁻¹' T.exterior
  have hout : ∀ y, y ∉ Z → ∃ q : P, b q = y ∧ ‖(q.2.1.2 : ℂ)‖ < 1 := fun y hy => by
    obtain ⟨a, p, hp, e⟩ := mem_iUnion.1 (not_not.1 hy)
    have e' : (y : Space) = K a ((p.1 : ℝ), (p.2 : ℂ)) :=
      congrArg Subtype.val (hmi (e.symm.trans (hhK a p).symm) :
        (⟨y, y.2.1⟩ : cubeExterior J) = ⟨_, hKmem a p⟩)
    by_cases ha : ArcIndex.isTop a = top
    · exact absurd ⟨((p.1 : ℝ), (p.2 : ℂ)), ⟨p.1.2, hp⟩, e'.symm⟩ (y.2.2 a ha)
    · exact ⟨(⟨a, ha⟩, ⟨p, (show ‖(p.2 : ℂ)‖ < 1 from hp).le⟩), Subtype.ext e'.symm, hp⟩
  have hb : Continuous b := Continuous.subtype_mk (continuous_prod_of_discrete_left.2 fun a =>
    (hKt a.1).1.continuous.comp (((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_subtype_val)) _
  have hbi : Function.Injective b := fun q q' e => by
    have e' : hm ⟨_, hKmem q.1.1 q.2.1⟩ = hm ⟨_, hKmem q'.1.1 q'.2.1⟩ :=
      congrArg hm (Subtype.ext (congrArg Subtype.val e :))
    rw [hhK, hhK] at e'
    obtain ⟨e1, e2⟩ := Prod.mk.inj (T.isEmbedding_tube.injective (a₁ := (q.1.1, q.2.1))
      (a₂ := (q'.1.1, q'.2.1)) e')
    exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)
  let y₀ : sideFaces := ⟨!₂[1, 0, 0], by simp, by simp⟩
  let v : halfDomain K J top → X := fun y =>
    if h : ym y ∈ T.exterior then lam (Ψ ⟨ym y, h⟩) else lam ⟨_, T.side_mem_exterior y₀⟩
  have hv : ContinuousOn v Z := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (lam.continuous.comp (Ψ.continuous.comp
      ((hym.comp continuous_subtype_val).subtype_mk fun y : Z => y.2))).congr fun y =>
        (show v y.1 = _ from dif_pos y.2).symm
  obtain ⟨m, hmb, hmZ⟩ := exists_map_of_cover hb hbi (T.isClosed_exterior.preimage hym)
    (eq_univ_of_forall fun y => (em (y ∈ Z)).symm.imp
      (fun h => let ⟨q, hq, _⟩ := hout y h; ⟨q, hq⟩) id)
    (u := fun q : P => u q.1.1 q.2.1) (continuous_prod_of_discrete_left.2 fun a =>
      (u a.1).continuous.comp continuous_subtype_val) hv fun q hq => by
      have hq' : T.tube q.1.1 q.2.1 ∈ T.exterior := hhK q.1.1 q.2.1 ▸ hq
      have hn : ‖(q.2.1.2 : ℂ)‖ = 1 := le_antisymm q.2.2 ((T.tube_mem_exterior_iff _ _).1 hq')
      show _ = dite _ _ _
      rw [dif_pos (show ym (b q) ∈ T.exterior from hq), hu _ _ hq' q.1.2 hn]
      refine congrArg lam ((hfixK _ _ hq' q.1.2).symm.trans ?_)
      exact congrArg Ψ (Subtype.ext (hhK q.1.1 q.2.1).symm)
  have hin : ∀ y (hy : ym y ∈ T.exterior), m y = lam (Ψ ⟨ym y, hy⟩) := fun y hy =>
    (hmZ y hy).trans (dif_pos hy)
  have hofLam : ∀ y x, m y = lam x → ∃ hy : ym y ∈ T.exterior, Ψ ⟨ym y, hy⟩ = x := fun y x e => by
    by_cases hy : ym y ∈ T.exterior
    · exact ⟨hy, hlam ((hin y hy).symm.trans e)⟩
    · obtain ⟨q, rfl, hq⟩ := hout y hy
      exact absurd ⟨x, e.symm.trans (hmb q)⟩ (hu' _ _ q.1.2 hq)
  let μ : Fin k → C(Circle × closedBall (0 : ℂ) 1, X) := fun i =>
    lam.comp ⟨fun p => ⟨ν i p, hνE i p⟩, (ν i).continuous.subtype_mk _⟩
  refine ⟨m, μ, ?_, fun p q e => hνi (congrArg Subtype.val (hlam e) :), fun y a p ha hp e => ?_,
    fun y a p hp ha e => ?_, fun y q hq e => ?_, fun y x e hx => ?_, fun i p x hx e => ?_,
    fun i p => mem_range_self _, fun y i p e => ?_, fun y i t θ e => ?_, fun x => ?_,
    fun y => ?_, fun a p x ha hx => ⟨fun hp y e => ?_, fun i q e => ?_⟩⟩
  · intro y y' e
    by_cases hy : y ∈ Z
    · obtain ⟨hy', h2⟩ := hofLam y' (Ψ ⟨ym y, hy⟩) (e.symm.trans (hin y hy))
      exact Subtype.ext (congrArg Subtype.val (hmi (congrArg Subtype.val (hΨi h2)).symm :) :)
    · obtain ⟨q, rfl, hq⟩ := hout y hy
      by_cases hy' : y' ∈ Z
      · exact absurd ⟨_, (hin y' hy').symm.trans (e.symm.trans (hmb q))⟩ (hu' _ _ q.1.2 hq)
      · obtain ⟨q', rfl, -⟩ := hout y' hy'
        rw [hmb, hmb] at e
        obtain ⟨e1, e2⟩ := hui _ _ _ _ q.1.2 q'.1.2 q.2.2 q'.2.2 e
        exact congrArg b (Prod.ext (Subtype.ext e1) (Subtype.ext e2))
  · rw [show y = b (⟨a, ha⟩, ⟨p, hp⟩) from Subtype.ext e, hmb]
  · have hy : ym y = T.tube a p := htube ⟨y, y.2.1⟩ a p e
    have h1 : T.tube a p ∈ T.exterior := (T.tube_mem_exterior_iff a p).2 (not_lt.1 fun hlt =>
      y.2.2 a ha ⟨_, ⟨p.1.2, hlt⟩, e.symm⟩)
    rw [hin y (hy ▸ h1)]
    refine congrArg lam ((congrArg Ψ (Subtype.ext hy : (⟨ym y, hy ▸ h1⟩ : T.exterior) =
      ⟨_, h1⟩)).trans (Subtype.ext (hΨt a ha p h1)))
  · have hy : ym y = T.param q := hparam ⟨y, y.2.1⟩ q e
    rw [hin y (hy ▸ hq), show (⟨ym y, hy ▸ hq⟩ : T.exterior) = ⟨_, hq⟩ from Subtype.ext hy,
      hfixQ]
  · obtain ⟨hy, rfl⟩ := hofLam y x e
    rcases hx with ⟨⟨q, hq, e'⟩, hqE⟩ | hx
    · have e'' : Ψ ⟨ym y, hy⟩ = Ψ ⟨T.param q, e' ▸ hqE⟩ := (hfixQ q _).symm ▸ Subtype.ext e'.symm
      have h3 : hm ⟨y, y.2.1⟩ = hm ⟨_, hQ q⟩ :=
        (congrArg Subtype.val (hΨi e'') :).trans (hparam _ q rfl).symm
      rw [show (y : Space) = q from congrArg Subtype.val (hmi h3)]
      exact hq
    · obtain ⟨a, ha, p, hp, e'⟩ := mem_iUnion₂.1 hx
      have hp1 : ‖(p.2 : ℂ)‖ = 1 := hp
      have hends := hlens _ a p ha e'.symm
      rw [hp1] at hends
      have h01 : p.1 = 0 ∨ p.1 = 1 :=
        marginHeight_eq_zero_iff.1 (le_antisymm (by linarith) (marginHeight_nonneg _))
      obtain ⟨p', hp', -, hpp⟩ := hΨimg _ a p ha (by linarith) e'.symm
      have hfst : (pushParam p').1 = p.1 := congrArg Prod.fst hpp
      rw [show (y : Space) = K a ((p'.1 : ℝ), (p'.2 : ℂ)) from congrArg Subtype.val
        (hmi (hp'.trans (hhK a p').symm) : (⟨y, y.2.1⟩ : cubeExterior J) = ⟨_, hKmem a p'⟩),
        show p'.1 = p.1 from hfst]
      obtain ⟨he0, he1⟩ := hend a (p'.2 : ℂ) (mem_closedBall_zero_iff.1 p'.2.2)
      rcases h01 with h | h <;> rw [h]
      · rw [Icc.coe_zero, he0, endPoint, facePoint_apply_two, ha]
      · rw [Icc.coe_one, he1, endPoint, facePoint_apply_two, ha]
  · have e' : ν i p = x := congrArg Subtype.val (hlam e)
    rcases hx with ⟨⟨q, -, hq⟩, -⟩ | hx
    · exact hνQ i p q (e'.trans hq.symm)
    · obtain ⟨a, -, q, -, hq⟩ := mem_iUnion₂.1 hx
      exact hνK i p a q (e'.trans hq.symm)
  · obtain ⟨hy, h2⟩ := hofLam y _ e
    have e' : hm ⟨y, y.2.1⟩ = ν i p :=
      (congrArg Subtype.val (hΨi (h2.trans (hfixν i p).symm)) :)
    exact ⟨hmeet _ i p e', hrim _ i p e'⟩
  · have hy := hglue ⟨y, y.2.1⟩ i t θ e
    rw [hin y (show ym y ∈ T.exterior by show hm _ ∈ T.exterior; rw [hy]; exact hνE i _)]
    exact congrArg lam ((congrArg Ψ (Subtype.ext hy)).trans (hfixν i _))
  · obtain ⟨z, hz⟩ | hn : (∃ z, Ψ z = x) ∨ ∃ a p, ArcIndex.isTop a = top ∧
        ‖(p.2 : ℂ)‖ < 1 + marginHeight p.1 ∧ (x : T.carrier) = T.tube a p := by
      by_cases hx : ∃ a, ArcIndex.isTop a = top ∧ ∃ p, (x : T.carrier) = T.tube a p
      · obtain ⟨a, ha, p, hp⟩ := hx
        by_cases hlt : ‖(p.2 : ℂ)‖ < 1 + marginHeight p.1
        · exact Or.inr ⟨a, p, ha, hlt, hp⟩
        · obtain ⟨q, hq, rfl⟩ := exists_pushParam_eq (not_lt.1 hlt)
          exact Or.inl ⟨⟨_, (T.tube_mem_exterior_iff a q).2 hq⟩,
            Subtype.ext ((hΨt a ha q _).trans hp.symm)⟩
      · exact Or.inl ⟨x, hΨfix x fun a ha p _ e => hx ⟨a, ha, p, e⟩⟩
    · rcases hcov.symm.subset (mem_univ (z : T.carrier)) with ⟨y, hy⟩ | h
      · have hdom : (y : Space) ∈ halfDomain K J top := by
          refine ⟨y.2, ?_⟩
          rintro a ha ⟨⟨s, w⟩, ⟨hs, hw⟩, e⟩
          let p : TubeDomain := (⟨s, hs⟩,
            ⟨w, mem_closedBall_zero_iff.2 ((show ‖w‖ < 1 from hw).le.trans one_le_two)⟩)
          have e' : hm y = T.tube a p := htube y a p e.symm
          exact z.2 (mem_iUnion.2 ⟨a, p, hw, e'.symm.trans hy⟩)
        have hyE : ym ⟨y, hdom⟩ ∈ T.exterior := by
          show hm y ∈ T.exterior
          rw [hy]
          exact z.2
        exact Or.inl ⟨⟨y, hdom⟩, (hin _ hyE).trans
          (congrArg lam ((congrArg Ψ (Subtype.ext hy)).trans hz))⟩
      · obtain ⟨i, p, hp⟩ := mem_iUnion.1 h
        refine Or.inr (Or.inl ⟨i, p, congrArg lam ?_⟩)
        rw [← hz, show z = ⟨_, hνE i p⟩ from Subtype.ext hp.symm, hfixν]
        rfl
    · exact Or.inr (Or.inr hn)
  · by_cases hy : y ∈ Z
    · exact Or.inl ⟨_, (hin y hy).symm⟩
    · obtain ⟨q, rfl, hq⟩ := hout y hy
      exact Or.inr ⟨q.1.1, q.2.1, q.1.2, hq, hmb q⟩
  · obtain ⟨hy, rfl⟩ := hofLam y x e
    linarith [hlens _ a p ha hx]
  · exact hνK i q a p ((congrArg Subtype.val (hlam e) :).trans hx)

end StatementNotions.Tubes

end
