/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.SurfaceCorrespondence.Components
import Canon.Lemmas.Bordism.PositiveCircles
import Canon.Lemmas.Links3.Topology.TorusClass
import Canon.Lemmas.QuantisationTheory.SurfacePresentation.ComponentLoops
import Canon.Lemmas.QuantisationTheory.SurfacePresentation.ParallelTransport

/-!
# The flat connections of an actual surface

Let `W` be a surface of type `T`. The flat connections `T.Connection G` are the parallel transports
along the paths in `W` between base points on its outgoing circles. Gauge transformations at these
points act at the ends of a path, and the restrictions of a connection to the boundary circles are
its parallel transports around them.

## Main results

* `KTheory.ConjugationTwisting.SurfaceType.IsTypeOf.exists_mulEquiv_loops`: the loops of `W`.
* `KTheory.ConjugationTwisting.SurfaceType.exists_parallelTransport`: its flat connections.
-/

noncomputable section

open BordismB QuantisationTheory.SurfacePresentation Set
open FundamentalGroup (Concat)
open Path.Homotopic (Quotient)
open Published3 (turnLoop)
open scoped Manifold ContDiff

namespace BordismB

variable {p q : ℕ} (W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle q))

/-- The base point of the `j`-th incoming circle of a surface. -/
def inPoint (j : Fin p) : W.carrier :=
  W.inEnd (circleIncl p j (1 : Circle))

/-- The base point of the `k`-th outgoing circle of a surface. -/
def outPoint (k : Fin q) : W.carrier :=
  W.outEnd (circleIncl q k (1 : Circle))

/-- The `j`-th incoming circle of a surface, run through once anticlockwise. -/
def inTurn (j : Fin p) : Path (W.inPoint j) (W.inPoint j) :=
  turnLoop.map (W.inEnd.continuous.comp (continuous_circleIncl p j))

/-- The `k`-th outgoing circle of a surface, run through once anticlockwise. -/
def outTurn (k : Fin q) : Path (W.outPoint k) (W.outPoint k) :=
  turnLoop.map (W.outEnd.continuous.comp (continuous_circleIncl q k))

end BordismB

namespace KTheory.ConjugationTwisting

/-- The points of the `k`-th circle have the number `k`. -/
theorem circleIndex_circleIncl : ∀ {n : ℕ} (k : Fin n) (z : circle.carrier),
    circleIndex n (circleIncl n k z) = k
  | 0, k, _ => k.elim0
  | n + 1, k, z => by
    induction k using Fin.cases with
    | zero => rfl
    | succ k => exact congrArg Fin.succ (circleIndex_circleIncl k z)

/-- Functions on the pairs of elements of each fibre give one on all pairs. -/
theorem exists_forall_sigma_eq {ι J A : Type*} {κ : ι → Type*} (σ : (Σ i, κ i) ≃ J)
    {Q : J → J → Type*} (hQ : ∀ s s' : Σ i, κ i, Q (σ s) (σ s') → s.1 = s'.1)
    (f : ∀ i k l, Q (σ ⟨i, k⟩) (σ ⟨i, l⟩) → A) : ∃ F : ∀ k l, Q k l → A,
      ∀ i k l (α : Q (σ ⟨i, k⟩) (σ ⟨i, l⟩)), F _ _ α = f i k l α := by
  let F : ∀ s s' : Σ i, κ i, Q (σ s) (σ s') → A
    | ⟨i, k⟩, ⟨j, l⟩, α => by
      obtain rfl : i = j := hQ _ _ α
      exact f i k l α
  refine ⟨fun k l α => F (σ.symm k) (σ.symm l)
    (cast (by rw [σ.apply_symm_apply, σ.apply_symm_apply]) α), fun i k l α => ?_⟩
  have h : ∀ (s s' : Σ i, κ i) (_ : s = ⟨i, k⟩) (_ : s' = ⟨i, l⟩)
      (h : Q (σ ⟨i, k⟩) (σ ⟨i, l⟩) = Q (σ s) (σ s')), F s s' (cast h α) = f i k l α := by
    rintro _ _ rfl rfl _
    rfl
  exact h _ _ (σ.symm_apply_apply _) (σ.symm_apply_apply _) _

namespace SurfaceType

variable {p q : ℕ} {T : SurfaceType p q}
  {W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle q)}

/-- **The loops of a surface.**  Paths stay in one component of a surface of type `T`, whose
fundamental group is free on the loops that `T` gives. -/
theorem IsTypeOf.exists_mulEquiv_loops (hW : T.IsTypeOf W) :
    (∀ s s' : Σ i, Fin (T.outgoing i + 1),
      Quotient (W.outPoint (T.outCircle s)) (W.outPoint (T.outCircle s')) → s.1 = s'.1) ∧
    ∀ i, ∃ (x : W.carrier)
      (e : Loops (T.genus i) (T.incoming i) (T.outgoing i) ≃* Concat W.carrier x)
      (r : ∀ j, Path x (W.inPoint (T.inCircle ⟨i, j⟩)))
      (d : ∀ k, Path x (W.outPoint (T.outCircle ⟨i, k⟩))),
      (∀ j, e (.of (.inr (.inl j))) =
        Concat.mk ((r j).trans ((W.inTurn (T.inCircle ⟨i, j⟩)).trans (r j).symm))) ∧
      ∀ k, e (outLoop k) =
        Concat.mk ((d k).trans ((W.outTurn (T.outCircle ⟨i, k⟩)).trans (d k).symm)) := by
  obtain ⟨c, hc, hin, hout⟩ := hW
  rw [show (0 : EuclideanHalfSpace 1) = Manifold.halfLineMk 0 from
    (Manifold.val_zero_eq_zero_iff 0).1 rfl] at hin hout
  have hin' : ∀ s z, c (W.inEnd (circleIncl p (T.inCircle s) z)) = s.1 := fun s z =>
    (hin _).trans (by rw [circleIndex_circleIncl, T.inCircle.symm_apply_apply])
  have hout' : ∀ s z, c (W.outEnd (circleIncl q (T.outCircle s) z)) = s.1 := fun s z =>
    (hout _).trans (by rw [circleIndex_circleIncl, T.outCircle.symm_apply_apply])
  have hE := W.isClosedEmbedding_sumElim_ends.injective
  refine ⟨fun s s' α => ?_, fun i => ?_⟩
  · have h : c (α.out 0) = c (α.out 1) :=
      (isPreconnected_range (c.continuous.comp α.out.continuous)).subsingleton
        (mem_range_self 0) (mem_range_self 1)
    rw [α.out.source, α.out.target] at h
    exact (hout' s _).symm.trans (h.trans (hout' s' _))
  let U : TopologicalSpace.Opens W.carrier :=
    ⟨c ⁻¹' {i}, (isOpen_discrete _).preimage c.continuous⟩
  let γ : Fin (T.incoming i) ⊕ Fin (T.outgoing i + 1) → ℝ → W.carrier := Sum.elim
    (fun j t => W.inEnd (circleIncl p (T.inCircle ⟨i, j⟩) (Circle.exp (2 * Real.pi * -t))))
    fun k t => W.outEnd (circleIncl q (T.outCircle ⟨i, k⟩) (Circle.exp (2 * Real.pi * t)))
  have hγU : ∀ s t, γ s t ∈ U := by
    rintro (j | k) t
    · exact hin' _ _
    · exact hout' _ _
  have hγ : ∀ s, Surface.IsPositiveBoundaryCircle W.orientation (γ s) := by
    rintro (j | k)
    · exact W.isPositiveBoundaryCircle_inEnd (contMDiff_circleIncl _ _) (injective_circleIncl _ _)
        (isClopen_range_circleIncl _ _) (preserves_circleIncl _ _)
    · exact W.isPositiveBoundaryCircle_outEnd (contMDiff_circleIncl _ _) (injective_circleIncl _ _)
        (isClopen_range_circleIncl _ _) (preserves_circleIncl _ _)
  have hd : Pairwise fun s s' => Disjoint (range (γ s)) (range (γ s')) := fun s s' hs => by
    refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨t', h⟩
    refine hs ?_
    rcases s with j | k <;> rcases s' with j' | k'
    · simpa using (T.inCircle.injective
        (eq_of_circleIncl_eq (Sum.inl_injective (@hE (.inl _) (.inl _) h)))).symm
    · exact (Sum.inr_ne_inl (@hE (.inr _) (.inl _) h)).elim
    · exact (Sum.inl_ne_inr (@hE (.inl _) (.inr _) h)).elim
    · simpa using (T.outCircle.injective
        (eq_of_circleIncl_eq (Sum.inr_injective (@hE (.inr _) (.inr _) h)))).symm
  have hexp : ∀ w : Circle, ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = w := fun w => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    exact ⟨t / (2 * Real.pi), by rw [mul_div_cancel₀ _ (by positivity)]⟩
  have hb : ∀ z ∈ U, z ∈ (𝓡∂ 2).boundary W.carrier → ∃ s t, γ s t = z := fun z hz hz' => by
    obtain ⟨x | x, rfl⟩ := W.range_sumElim_ends.ge hz'
    · obtain ⟨a, w, rfl⟩ := exists_circleIncl_eq x
      obtain ⟨⟨i', j⟩, rfl⟩ := T.inCircle.surjective a
      obtain rfl : i' = i := (hin' _ _).symm.trans hz
      obtain ⟨t, rfl⟩ := hexp w
      exact ⟨.inl j, -t, by simp [γ]⟩
    · obtain ⟨a, w, rfl⟩ := exists_circleIncl_eq x
      obtain ⟨⟨i', k⟩, rfl⟩ := T.outCircle.surjective a
      obtain rfl : i' = i := (hout' _ _).symm.trans hz
      obtain ⟨t, rfl⟩ := hexp w
      exact ⟨.inr k, t, rfl⟩
  let y : Fin (T.incoming i) ⊕ Fin (T.outgoing i + 1) → W.carrier :=
    Sum.elim (fun j => W.inPoint (T.inCircle ⟨i, j⟩)) fun k => W.outPoint (T.outCircle ⟨i, k⟩)
  let l : ∀ s, Path (y s) (y s)
    | .inl j => (W.inTurn (T.inCircle ⟨i, j⟩)).symm
    | .inr k => W.outTurn (T.outCircle ⟨i, k⟩)
  have hl : ∀ s (t : unitInterval), l s t = γ s t := by
    rintro (j | k) t
    · refine congrArg (fun w => W.inEnd (circleIncl p (T.inCircle ⟨i, j⟩) w)) ?_
      show Circle.exp (2 * Real.pi * (1 - t)) = Circle.exp (2 * Real.pi * -t)
      rw [← Circle.exp_add_two_pi (2 * Real.pi * -t)]
      ring_nf
    · rfl
  obtain ⟨e, d, he, he'⟩ := exists_mulEquiv_loops_component W.orientation (U := U)
    ((isClosed_discrete {i}).preimage c.continuous) (hc i) ⟨γ (.inr 0) 0, hγU _ _⟩ hγ hγU hd hb l hl
  exact ⟨_, e, fun j => d (.inl j), fun k => d (.inr k), fun j => (he j).trans (congrArg (fun a =>
    Concat.mk ((d (.inl j)).trans (a.trans (d (.inl j)).symm))) (Path.symm_symm _)), he'⟩

/-- **The flat connections of a surface.**  For a surface `W` of type `T`, every connection
`x : T.Connection G` has a parallel transport `P x` along the paths of `W` between the base points
of the outgoing circles, such that

* `P x` is multiplicative, and every multiplicative function on the homotopy classes of these paths
  is the parallel transport of exactly one `x`;
* gauge transformations act at the ends of a path;
* `T.outMap` gives the parallel transports around the outgoing circles, and `T.inMap` those around
  the incoming circles, along fixed paths `r j` from the base points that `T.inHom` uses;
* the topology of `T.Connection G` is that of pointwise convergence. -/
theorem exists_parallelTransport (hW : T.IsTypeOf W) (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    ∃ (P : T.Connection G → ∀ k l, Quotient (W.outPoint k) (W.outPoint l) → G)
      (r : ∀ j, Quotient (W.outPoint (T.outCircle ⟨(T.inCircle.symm j).1, 0⟩)) (W.inPoint j)),
      (∀ x {k l n} (α : Quotient (W.outPoint k) (W.outPoint l))
        (β : Quotient (W.outPoint l) (W.outPoint n)), P x k n (α.trans β) = P x k l α * P x l n β) ∧
      (∀ F : ∀ k l, Quotient (W.outPoint k) (W.outPoint l) → G,
        (∀ k l n α β, F k n (α.trans β) = F k l α * F l n β) → ∃! x, P x = F) ∧
      (∀ (u : Fin q → G) x k l α, P (u • x) k l α = u k * P x k l α * (u l)⁻¹) ∧
      (∀ x k, (T.outMap G).1 x k = Conjugation.mk (P x k k (.mk (W.outTurn k)))) ∧
      (∀ x j, ((T.inMap G).1 x).out j = Conjugation.mk
        (P x _ _ ((r j).trans (.trans (.mk (W.inTurn j)) (r j).symm)))) ∧
      Topology.IsEmbedding fun x (α : Σ k l, Quotient (W.outPoint k) (W.outPoint l)) =>
        P x _ _ α.2.2 := by
  obtain ⟨hQ, h⟩ := hW.exists_mulEquiv_loops
  choose x₀ e ρ d he he' using h
  let D : ∀ i k, Quotient (x₀ i) (W.outPoint (T.outCircle ⟨i, k⟩)) := fun i k => .mk (d i k)
  have hℓ : ∀ i k, e i (outLoop k) = loopClass ((D i k).trans (.trans
      (.mk (W.outTurn (T.outCircle ⟨i, k⟩))) (D i k).symm)) := he'
  obtain ⟨F, hF⟩ := exists_forall_sigma_eq
    (Q := fun k l => Quotient (W.outPoint k) (W.outPoint l)) T.outCircle hQ
    fun i k l α (x : T.Connection G) => transportAlong (e i) (D i) α (x i)
  have hF' : ∀ i k l α x, F _ _ α x = transportAlong (k := k) (l := l) (e i) (D i) α (x i) :=
    fun i k l α x => congrFun (hF i k l α) x
  have hr : ∀ j, ∃ r : Quotient (W.outPoint (T.outCircle ⟨(T.inCircle.symm j).1, 0⟩)) (W.inPoint j),
      ∀ x, ((T.inMap G).1 x).out j = Conjugation.mk
        (F _ _ (r.trans (.trans (.mk (W.inTurn j)) r.symm)) x) := fun j => by
    suffices h : ∀ s, j = T.inCircle s →
        ∃ r : Quotient (W.outPoint (T.outCircle ⟨s.1, 0⟩)) (W.inPoint j),
          ∀ x : T.Connection G, (x s.1).transport (.inr (.inl s.2)) =
            F _ _ (r.trans (.trans (.mk (W.inTurn j)) r.symm)) x from
      (h _ (T.inCircle.apply_symm_apply j).symm).imp fun r hr x => congrArg Conjugation.mk (hr x)
    rintro ⟨i, j⟩ rfl
    refine ⟨(D i 0).symm.trans (.mk (ρ i j)), fun x => ?_⟩
    let w : Quotient (x₀ i) (x₀ i) := .trans (.mk (ρ i j)) (.trans
      (.mk (W.inTurn (T.inCircle ⟨i, j⟩))) (.symm (.mk (ρ i j))))
    have hw : (e i).symm (loopClass w) = .of (.inr (.inl j)) := (e i).symm_apply_eq.2 (he i j).symm
    rw [hF', ← loopHom_inLoop, ← hw, ← transportAlong_loop (d := D i)]
    simp only [w, symm_trans_eq, symm_symm_eq, Quotient.trans_assoc]
  choose r hr using hr
  refine ⟨fun x k l α => F k l α x, r, fun x k l n α β => ?_, fun F₀ hF₀ => ?_, fun u x k l α => ?_,
    fun x k => ?_, fun x j => hr j x, ?_⟩
  · obtain ⟨⟨i, k⟩, rfl⟩ := T.outCircle.surjective k
    obtain ⟨⟨i', l⟩, rfl⟩ := T.outCircle.surjective l
    obtain ⟨⟨i'', n⟩, rfl⟩ := T.outCircle.surjective n
    obtain rfl : i = i' := hQ _ _ α
    obtain rfl : i = i'' := hQ _ _ β
    dsimp only
    rw [hF', hF', hF', transportAlong_trans]
  · choose x hx hx' using fun i => existsUnique_transportAlong (hℓ i) (fun {_ _} α => F₀ _ _ α)
      fun α β => hF₀ _ _ _ α β
    refine ⟨x, ?_, fun y hy => funext fun i => hx' i _ fun α => ?_⟩
    · funext k l α
      obtain ⟨⟨i, k⟩, rfl⟩ := T.outCircle.surjective k
      obtain ⟨⟨i', l⟩, rfl⟩ := T.outCircle.surjective l
      obtain rfl : i = i' := hQ _ _ α
      exact (hF' i k l α x).trans (hx i α)
    · exact (hF' i _ _ α y).symm.trans (congrFun (congrFun (congrFun hy _) _) α)
  · obtain ⟨⟨i, k⟩, rfl⟩ := T.outCircle.surjective k
    obtain ⟨⟨i', l⟩, rfl⟩ := T.outCircle.surjective l
    obtain rfl : i = i' := hQ _ _ α
    dsimp only
    rw [hF', hF']
    exact transportAlong_smul (e := e i) (d := D i) α (fun k => u (T.outCircle ⟨i, k⟩)) (x i)
  · suffices h : ∀ s, k = T.outCircle s → (SurfaceConnection.outMap G _ _ _).1 (x s.1) s.2 =
        Conjugation.mk (F k k (.mk (W.outTurn k)) x) from
      h _ (T.outCircle.apply_symm_apply k).symm
    rintro ⟨i, k⟩ rfl
    rw [hF', transportAlong_outLoop (hℓ i)]
    induction k using Fin.cases <;> rfl
  · choose f hf hf' using fun i => exists_leftInverse_transportAlong (G := G) (hℓ i)
    refine Function.LeftInverse.isEmbedding (f := fun P i => f i fun α => P ⟨_, _, α.2.2⟩)
      (fun x => funext fun i => ?_) (continuous_pi fun i => (hf i).comp
        (continuous_pi fun α => continuous_apply _)) (continuous_pi fun α => ?_)
    · refine (congrArg (f i) (funext fun α => ?_)).trans (hf' i (x i))
      exact hF' _ _ _ _ _
    · obtain ⟨k, l, α⟩ := α
      obtain ⟨⟨i, k⟩, rfl⟩ := T.outCircle.surjective k
      obtain ⟨⟨i', l⟩, rfl⟩ := T.outCircle.surjective l
      obtain rfl : i = i' := hQ _ _ α
      exact ((continuous_transportAlong (e := e i) (d := D i) α).comp (continuous_apply i)).congr
        fun x => (hF' i k l α x).symm

end SurfaceType

end KTheory.ConjugationTwisting
