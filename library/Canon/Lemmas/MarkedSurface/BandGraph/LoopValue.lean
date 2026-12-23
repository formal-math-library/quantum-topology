/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Farey.DeckTrace
import Canon.Lemmas.Cluster.SnakeGraph.BandVariable
import Canon.Lemmas.MarkedSurface.BandGraph.EssentialLoopCurve
import Canon.Lemmas.MarkedSurface.BandGraph.LiftedLoop
import Canon.Lemmas.MarkedSurface.CircleReparam
import Canon.Lemmas.MarkedSurface.SnakeGraph.GoodMatchingsSum

/-!
# The variable of a loop

The band of a closed path along which a representative of an essential loop runs has a normalised
sum that depends only on the loop, and it is the value of the good matchings of its band graph.

## Main definitions

* `MarkedSurface.CrossingPath.loopVar`: the normalised sum of the band of a closed path.

## Main results

* `MarkedSurface.EssentialLoop.exists_deck_conj`: the deck transformations of one loop.
* `MarkedSurface.CrossingPath.exists_sum_eq_mul_loopVar`: the good matchings.
* `MarkedSurface.CrossingPath.RunsAround.loopVar_eq`: independence of the path.
* `MarkedSurface.CrossingPath.FollowsLoop.loopVar_eq`: the same for loops that may cross
  themselves, and for the reversed loop.
-/

open Set Filter Topology Surface Surface.TriangleDisc FareySet FareySet.IdealTriangulation
open scoped Manifold

noncomputable section

namespace MarkedSurface

/-! ### The deck transformations of one loop -/

section Deck

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  {M : Finset S}
  {G C E : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
  {ι : Type*} (L : FareySet.IdealTriangulation G p cusp ι)

include L in
/-- **The deck transformations of two parametrised representatives of one loop** are conjugate,
up to inversion. -/
theorem EssentialLoop.exists_deck_conj {ℓ : EssentialLoop (𝓡∂ 2) M}
    {f f' : ℝ → {x : S // x ∉ (↑M : Set S)}} (hf : Continuous f) (hfp : Function.Periodic f 1)
    (hfi : ∀ s t, f s = f t → ∃ k : ℤ, t = s + k) (hf' : Continuous f')
    (hfp' : Function.Periodic f' 1) (hfi' : ∀ s t, f' s = f' t → ∃ k : ℤ, t = s + k)
    (hr : ℓ.IsRepresentative (range fun s => (f s).1))
    (hr' : ℓ.IsRepresentative (range fun s => (f' s).1)) {g g' : G} (hg : IsLoopDeck p f g)
    (hg' : IsLoopDeck p f' g') : ∃ h : G, g' = h * g * h⁻¹ ∨ g' = h * g⁻¹ * h⁻¹ := by
  obtain ⟨Φ, hΦ, hΦ0, hΦM, hΦ1⟩ := hr.ambientIsotopic hr'
  have hmem : ∀ u x, x ∉ (↑M : Set S) → Φ u x ∉ (↑M : Set S) := fun u x hx h =>
    hx ((Φ u).injective (hΦM u _ h) ▸ h)
  let H : ℝ × ℝ → {x : S // x ∉ (↑M : Set S)} := fun q =>
    ⟨Φ (projIcc 0 1 zero_le_one q.2) (f q.1).1, hmem _ _ (f q.1).2⟩
  have hH : Continuous H := (hΦ.comp (((continuous_projIcc (h := zero_le_one' ℝ)).comp
    continuous_snd).prodMk (continuous_subtype_val.comp (hf.comp continuous_fst)))).subtype_mk _
  obtain ⟨g₀, hg₀⟩ := L.exists_isLoopDeck_homotopy hH fun t s =>
    Subtype.ext (by simp only [H, hfp t])
  have h0 : (fun t => H (t, 0)) = f := funext fun t => Subtype.ext (by simp [H, hΦ0])
  obtain ⟨k, hk⟩ := L.exists_eq_conj hg (h0 ▸ hg₀ 0)
  obtain ⟨φ, d, hφ, hd, hstep, hval⟩ := Canon.MarkedSurface.exists_reparam_of_periodic
    (c := fun t => H (t, 1)) (hH.comp (continuous_id.prodMk continuous_const))
    (fun t => Subtype.ext (by simp only [H, hfp t]))
    (fun s t e => hfi s t (Subtype.ext ((Φ _).injective (congrArg Subtype.val e))))
    hf' hfp' hfi' (by
      rintro _ ⟨t, rfl⟩
      obtain ⟨_, ⟨s, rfl⟩, hs⟩ : (f' t).1 ∈ Φ 1 '' range fun s => (f s).1 := by
        rw [hΦ1]
        exact ⟨t, rfl⟩
      exact ⟨s, Subtype.ext (by simpa [H] using hs)⟩)
  have e : (fun t => H (t, 1)) ∘ φ = f' := funext hval
  rcases (hg₀ 1).comp hφ hd hstep with h | h <;> rw [e] at h <;>
    obtain ⟨k', hk'⟩ := L.exists_eq_conj h hg'
  · exact ⟨k' * k, Or.inl (by rw [hk', hk]; group)⟩
  · exact ⟨k' * k, Or.inr (by rw [hk', hk]; group)⟩

end Deck

/-! ### The band of a closed path -/

namespace CrossingPath

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {d : ℕ} (c : CrossingPath R.triangulation.side d)
  {K P F : Type*} [Field K] [ClusterAlgebra.CoefficientSemifield P] [Field F]
  {H : Cluster.Farey.Chart (Fin R.faceCount × Fin 3) K} (Ev : H.Evaluation P F)

/-- The turns once round a closed path. -/
abbrev loopTurns (hd : 0 < d) : List Bool :=
  c.turnBits ++ [c.closingTurn hd]

/-- The normalised sum of the band of a closed path, over the product of the crossed variables. -/
def loopVar (hd : 0 < d) : F :=
  Ev.normalized (Cluster.Farey.bandSum H.rot H.glue H.x H.y (c.entryDart ⟨0, hd⟩) (c.loopTurns hd) /
    ∏ j, H.x (c.entryDart j))

variable {c}

/-- The product of the variables along the darts of a band. -/
theorem prod_stripDarts_take {A : Type*} [CommMonoid A] (f : Fin R.faceCount × Fin 3 → A)
    {glue : Fin R.faceCount × Fin 3 → Fin R.faceCount × Fin 3}
    (hglue : ∀ j, glue (c.exitDart j) = c.entryDart j) (hd : 0 < d) :
    (((Cluster.Farey.stripDarts (fun a => (a.1, a.2 + 1)) glue (c.entryDart ⟨0, hd⟩)
      (c.loopTurns hd)).take (c.loopTurns hd).length).map f).prod = ∏ j, f (c.entryDart j) := by
  have hcut : ∀ (l : List Bool) (b : Bool) e,
      (Cluster.Farey.stripDarts (fun a : Fin R.faceCount × Fin 3 => (a.1, a.2 + 1)) glue e
        (l ++ [b])).take (l.length + 1) =
      Cluster.Farey.stripDarts (fun a => (a.1, a.2 + 1)) glue e l := by
    intro l b
    induction l with
    | nil => intro e; simp [Cluster.Farey.stripDarts]
    | cons a l ih =>
      intro e
      simp [Cluster.Farey.stripDarts, ih]
  rw [loopTurns, List.length_append, List.length_singleton, hcut, ← hglue ⟨0, hd⟩,
    c.stripDarts_turnBits hglue hd, List.map_ofFn, List.prod_ofFn]
  rfl

/-- **The good matchings of a band graph give its loop variable.** -/
theorem exists_sum_eq_mul_loopVar (hc : c.IsClosed) (hd : 0 < d)
    (hrot : H.rot = fun a => (a.1, a.2 + 1))
    (hglue : ∀ j, H.glue (c.exitDart j) = c.entryDart j) {w : ι → F} {v : ι → P}
    (hx : ∀ e, Ev.toF (H.x e) = Sum.elim w (fun _ => 1) (R.triangulation.side e.1 e.2))
    (hy : ∀ e, Ev.toP (H.y e) = Sum.elim v (fun _ => 1) (R.triangulation.side e.1 e.2))
    {Pmin : Finset c.SnakeEdge} (hmin : c.IsMinimalMatching Pmin)
    (J : Finset c.SnakeEdge → Finset (Fin d))
    (hJ : ∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin Q (J Q)) :
    ∃ s : P,
      (s : WithZero P) =
        ∑ Q ∈ c.goodMatchings, ((∏ j ∈ J Q, v (c.label j) : P) : WithZero P) ∧
      Ev.coeff s * (∏ j, w (c.label j)) * c.loopVar Ev hd =
        ∑ Q ∈ c.goodMatchings, Ev.coeff (∏ j ∈ J Q, v (c.label j)) * c.goodWeight hc w Q := by
  classical
  let _ := Cluster.RankTwo.semiringWithZero P
  obtain ⟨s, hs, hsum⟩ := Ev.exists_normalized_band (c.entryDart ⟨0, hd⟩) (c.loopTurns hd)
  rw [hrot] at hs hsum
  rw [c.prod_stripDarts_take (fun e => H.x e) hglue hd,
    c.prod_stripDarts_take (fun e => Ev.toF (H.x e)) hglue hd] at hsum
  refine ⟨s, ?_, ?_⟩
  · have key := c.sum_goodMatchings_eq_bandSum (A := WithZero P) (fun _ => 1)
      (fun i => ((v i : P) : WithZero P)) hc hd hglue hmin J hJ
    have h1 : ∀ Q, c.matchingWeight (fun _ => (1 : WithZero P)) Q = 1 := fun Q =>
      Finset.prod_eq_one fun e _ => by cases c.edgeLabel e <;> rfl
    have hcut : Sum.elim (fun _ => (1 : WithZero P)) (fun _ => 1) (c.cutLabel hd) = 1 := by
      rcases c.cutLabel hd with i | i <;> rfl
    have e1 : (fun e : Fin R.faceCount × Fin 3 => Sum.elim (fun _ => (1 : WithZero P))
        (fun _ => 1) (R.triangulation.side e.1 e.2)) = fun _ => 1 := by
      funext e
      rcases R.triangulation.side e.1 e.2 with i | i <;> rfl
    have e2 : (fun e : Fin R.faceCount × Fin 3 => Sum.elim
        (fun i => ((v i : P) : WithZero P)) (fun _ => 1)
        (R.triangulation.side e.1 e.2)) = fun e => ((Ev.toP (H.y e) : P) : WithZero P) := by
      funext e
      rw [hy e]
      rcases R.triangulation.side e.1 e.2 with i | i <;> simp
    simp only [h1, mul_one, hcut, one_mul, e1, e2, hglue] at key
    rw [show (∑ Q ∈ c.goodMatchings, ((∏ j ∈ J Q, v (c.label j) : P) : WithZero P)) =
      ∑ Q ∈ c.goodMatchings, ∏ j ∈ J Q, ((v (c.label j) : P) : WithZero P) from
      Finset.sum_congr rfl fun Q _ => map_prod WithZero.coeMonoidHom _ _, hs]
    exact key.symm
  · have key := c.sum_goodMatchings_eq_bandSum (A := F) w (fun i => Ev.coeff (v i)) hc hd hglue
      hmin J hJ
    have e1 : (fun e : Fin R.faceCount × Fin 3 => Sum.elim w (fun _ => 1)
        (R.triangulation.side e.1 e.2)) = fun e => Ev.toF (H.x e) := funext fun e => (hx e).symm
    have e2 : (fun e : Fin R.faceCount × Fin 3 => Sum.elim
        (fun i => Ev.coeff (v i)) (fun _ => 1)
        (R.triangulation.side e.1 e.2)) = fun e => Ev.coeff (Ev.toP (H.y e)) := by
      funext e
      rw [hy e]
      rcases R.triangulation.side e.1 e.2 with i | i <;> simp
    have hne : Sum.elim w (fun _ => (1 : F)) (c.cutLabel hd) ≠ 0 := by
      rw [cutLabel]
      exact fun h => Ev.toF_ne_zero (H.x_mem (c.face 0, _)) ((hx (c.face 0, _)).trans h)
    rw [e1, e2, hglue] at key
    have hw : ∀ j, Ev.toF (H.x (c.entryDart j)) = w (c.label j) := fun j => by
      rw [hx]
      show Sum.elim _ _ (R.triangulation.side (c.face j.succ) (c.entry j)) = _
      rw [c.side_entry j]
      rfl
    simp only [hw] at hsum
    rw [loopVar, hrot, hsum]
    rw [Finset.sum_congr rfl fun Q hQ => congrArg (_ * ·) (c.goodWeight_eq_div hc w hQ hne)]
    simp only [map_prod, ← mul_div_assoc, ← Finset.sum_div]
    rw [key, mul_div_cancel_left₀ _ hne]

section Chart

variable {G C E : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}}
  {cusp : C → Filter E} {L : FareySet.IdealTriangulation G p cusp (ι ⊕ Fin R.segmentCount)}
  {π : C × C × C → Fin R.faceCount × Fin 3}
  (Mod : Cluster.Farey.CuspModel H G L.label π)

/-- The trace of a deck word of a closed path that lifts to a chain of triangles is, up to a sign
and a monomial, the trace of its turns. -/
theorem exists_wordTrace_eq_loopTurns (hc : c.IsClosed) (hd : 0 < d) {cl : ℕ → Fin 3 → C} {g : G}
    (hcl : ∀ i (hi : i < d + 1), L.IsLiftedFace π (c.face ⟨i, hi⟩) (cl i))
    (hlink : ∀ i (hi : i < d), cl (i + 1) (c.entry ⟨i, hi⟩) = cl i (c.exit ⟨i, hi⟩ + 1) ∧
      cl (i + 1) (c.entry ⟨i, hi⟩ + 1) = cl i (c.exit ⟨i, hi⟩))
    (hg : ∀ k, cl d k = g • cl 0 k) {γ : List Cluster.Farey.Move} (hγ : Mod.IsDeckWord g γ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ m ∈ H.mono,
      H.wordTrace Mod.base γ =
        (ε : K) * m * H.wordTrace (c.entryDart ⟨0, hd⟩) (Cluster.Farey.turns (c.loopTurns hd)) := by
  have := L.isFareyAction
  let a : ℕ → Fin 3 → C := fun j k =>
    if h : j < d then cl (j + 1) (c.entry ⟨j, h⟩ + k) else g • cl 1 (c.entry ⟨0, hd⟩ + k)
  have hlt : ∀ j (h : j < d) k, a j k = cl (j + 1) (c.entry ⟨j, h⟩ + k) := fun j h k => dif_pos h
  have hlast : ∀ k, a d k = g • a 0 k := fun k => by
    rw [hlt 0 hd, show a d k = g • cl 1 (c.entry ⟨0, hd⟩ + k) from dif_neg (lt_irrefl d)]
  have hlen : (c.loopTurns hd).length = d := by simp [loopTurns, turnBits]; omega
  have hstart : π (a 0 0, a 0 1, a 0 2) = c.entryDart ⟨0, hd⟩ := by
    simp only [hlt 0 hd, add_zero]
    exact (hcl 1 (by omega) _).2
  rw [← hstart]
  refine hγ.exists_wordTrace_chain (c.loopTurns hd) (u := fun j => a j 0) (v := fun j => a j 1)
    (w := fun j => a j 2) (fun j hj => ?_) (fun j hj => ?_) ?_
  · rcases lt_or_ge j d with h | h
    · simp only [hlt j h, add_zero]
      exact (hcl (j + 1) (by omega) _).1
    · obtain rfl : j = d := by omega
      simp only [hlast, hlt 0 hd, add_zero]
      exact isCorner_smul L.label_smul g (hcl 1 (by omega) _).1
  · have f0 : ∀ b : Fin 3, b + 1 + 1 = b + 2 ∧ b + 2 + 1 = b := by decide
    have hj' : j < d := hlen ▸ hj
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj') with h | h
    · have hget : (c.loopTurns hd)[j] =
          decide (c.exit ⟨j + 1, h⟩ ≠ c.entry ⟨j, by omega⟩ + 1) := by
        rw [List.getElem_append_left (by simp [turnBits]; omega)]
        simp [turnBits]
      have hx := c.exit_succ_eq j h
      simp only [hget, hlt j hj', hlt (j + 1) h, add_zero, (hlink (j + 1) h).1, (hlink (j + 1) h).2]
      generalize decide (c.exit ⟨j + 1, h⟩ ≠ c.entry ⟨j, by omega⟩ + 1) = b at hx ⊢
      rw [hx]
      cases b <;> simp [f0]
    · have hget : (c.loopTurns hd)[j] = c.closingTurn hd := by
        rw [List.getElem_append_right (by simp [turnBits]; omega)]
        simp
      have hx := c.exit_zero_eq hc hd
      have hjd : (⟨j, hj'⟩ : Fin d) = ⟨d - 1, by omega⟩ := Fin.ext (show j = d - 1 by omega)
      have hjd' : j + 1 = d := h
      simp only [hget, hjd', hlast, hlt 0 hd, hlt j hj', add_zero, hjd, (hlink 0 hd).1,
        (hlink 0 hd).2, ← hg]
      generalize c.closingTurn hd = b at hx ⊢
      rw [hx]
      cases b <;> simp [f0]
  · rw [hlen]
    exact ⟨hlast 0, hlast 1⟩

/-- **Two closed paths with conjugate or inverse deck transformations have one variable.** -/
theorem loopVar_eq_of_conj {d' : ℕ} {c' : CrossingPath R.triangulation.side d'} (hc : c.IsClosed)
    (hc' : c'.IsClosed) (hd : 0 < d) (hd' : 0 < d') (hrot : H.rot = fun a => (a.1, a.2 + 1))
    (hglue : ∀ j, H.glue (c.exitDart j) = c.entryDart j)
    (hglue' : ∀ j, H.glue (c'.exitDart j) = c'.entryDart j)
    (Mod : Cluster.Farey.CuspModel H G L.label π) {cl cl' : ℕ → Fin 3 → C} {g g' h : G}
    (hcl : ∀ i (hi : i < d + 1), L.IsLiftedFace π (c.face ⟨i, hi⟩) (cl i))
    (hlink : ∀ i (hi : i < d), cl (i + 1) (c.entry ⟨i, hi⟩) = cl i (c.exit ⟨i, hi⟩ + 1) ∧
      cl (i + 1) (c.entry ⟨i, hi⟩ + 1) = cl i (c.exit ⟨i, hi⟩))
    (hg : ∀ k, cl d k = g • cl 0 k)
    (hcl' : ∀ i (hi : i < d' + 1), L.IsLiftedFace π (c'.face ⟨i, hi⟩) (cl' i))
    (hlink' : ∀ i (hi : i < d'), cl' (i + 1) (c'.entry ⟨i, hi⟩) = cl' i (c'.exit ⟨i, hi⟩ + 1) ∧
      cl' (i + 1) (c'.entry ⟨i, hi⟩ + 1) = cl' i (c'.exit ⟨i, hi⟩))
    (hg' : ∀ k, cl' d' k = g' • cl' 0 k) (hh : g' = h * g * h⁻¹ ∨ g' = h * g⁻¹ * h⁻¹) :
    c'.loopVar Ev hd' = c.loopVar Ev hd := by
  obtain ⟨γ, hγ⟩ := Mod.exists_deck_word g
  obtain ⟨γ', hγ'⟩ := Mod.exists_deck_word g'
  obtain ⟨ε₀, hε₀, m₀, hm₀, e₀⟩ := Cluster.Farey.CuspModel.IsDeckWord.exists_wordTrace_eq
    (hcl 0 (Nat.succ_pos d) 0).1 (hγ : Mod.IsDeckWord g γ) (hγ' : Mod.IsDeckWord g' γ') hh
  obtain ⟨ε, hε, m, hm, e⟩ := exists_wordTrace_eq_loopTurns Mod hc hd hcl hlink hg hγ
  obtain ⟨ε', hε', m', hm', e'⟩ := exists_wordTrace_eq_loopTurns Mod hc' hd' hcl' hlink' hg' hγ'
  have band : ∀ {n : ℕ} {q : CrossingPath R.triangulation.side n} (hn : 0 < n),
      (∀ j, H.glue (q.exitDart j) = q.entryDart j) →
      ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧
        H.wordTrace (q.entryDart ⟨0, hn⟩) (Cluster.Farey.turns (q.loopTurns hn)) = (δ : K) *
          (Cluster.Farey.bandSum H.rot H.glue H.x H.y (q.entryDart ⟨0, hn⟩) (q.loopTurns hn) /
            ∏ j, H.x (q.entryDart j)) := by
    intro n q hn hq
    have h := H.trace_band (q.entryDart ⟨0, hn⟩) (q.loopTurns hn)
    rw [hrot, q.prod_stripDarts_take H.x hq hn] at h
    refine ⟨(-1) ^ (q.loopTurns hn).length, neg_one_pow_eq_or ℤ _, ?_⟩
    rw [hrot, ← mul_div_assoc, eq_div_iff (Finset.prod_ne_zero_iff.2 fun j _ => H.x_ne_zero _)]
    push_cast
    exact h
  obtain ⟨δ, hδ, b⟩ := band hd hglue
  obtain ⟨δ', hδ', b'⟩ := band hd' hglue'
  have mem : ∀ {n : ℕ} {q : CrossingPath R.triangulation.side n} (hn : 0 < n),
      (∀ j, H.glue (q.exitDart j) = q.entryDart j) →
        Cluster.Farey.bandSum H.rot H.glue H.x H.y (q.entryDart ⟨0, hn⟩) (q.loopTurns hn) /
          ∏ j, H.x (q.entryDart j) ∈ H.pos := fun {n q} hn hq => by
    refine H.pos.div_mem (H.bandSum_mem _ _) ?_
    rw [← q.prod_stripDarts_take H.x hq hn]
    exact (Ev.toF_prod_x _).1
  rw [e, b, e', b'] at e₀
  have hm0 : m' ≠ 0 := H.mono_ne_zero hm'
  have hunit : ∀ {z : ℤ}, z = 1 ∨ z = -1 → (z : K) * z = 1 := by
    rintro z (rfl | rfl) <;> simp
  refine Ev.normalized_eq_of_eq_mul (mem hd' hglue') (mem hd hglue) (ε := ε' * δ' * ε₀ * ε * δ)
    (m := m'⁻¹ * m₀ * m) (H.mono.mul_mem (H.mono.mul_mem (H.mono_inv hm') hm₀) hm) ?_ ?_
  · rcases hε' with rfl | rfl <;> rcases hδ' with rfl | rfl <;> rcases hε₀ with rfl | rfl <;>
      rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp
  · push_cast
    generalize Cluster.Farey.bandSum H.rot H.glue H.x H.y (c'.entryDart ⟨0, hd'⟩)
      (c'.loopTurns hd') / ∏ j, H.x (c'.entryDart j) = Y at e₀ ⊢
    generalize Cluster.Farey.bandSum H.rot H.glue H.x H.y (c.entryDart ⟨0, hd⟩)
      (c.loopTurns hd) / ∏ j, H.x (c.entryDart j) = X at e₀ ⊢
    field_simp
    linear_combination ((ε' : K) * δ') * e₀ - (m' * Y * δ' * δ') * hunit hε' - (m' * Y) * hunit hδ'

variable [T2Space S]

/-- **Two closed paths followed by one loop have one variable.** -/
theorem RunsAround.loopVar_eq {d' : ℕ} {c' : CrossingPath R.triangulation.side d'}
    {ℓ : EssentialLoop (𝓡∂ 2) M} (hc : c.RunsAround ℓ) (hc' : c'.RunsAround ℓ) (hd : 0 < d)
    (hd' : 0 < d') (hrot : H.rot = fun a => (a.1, a.2 + 1))
    (hglue : ∀ j, H.glue (c.exitDart j) = c.entryDart j)
    (hglue' : ∀ j, H.glue (c'.exitDart j) = c'.entryDart j)
    (hπ : IsCornerMap G L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side π)
    (hL : HasFaceLifts p cusp L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) π)
    (Mod : Cluster.Farey.CuspModel H G L.label π) :
    c'.loopVar Ev hd' = c.loopVar Ev hd := by
  obtain ⟨f, g, cl, hf, hfp, hfi, hr, hdeck, hcl, hlink, hg⟩ := hc.exists_isLoopDeck hπ hL
  obtain ⟨f', g', cl', hf', hfp', hfi', hr', hdeck', hcl', hlink', hg'⟩ :=
    hc'.exists_isLoopDeck hπ hL
  obtain ⟨h, hh⟩ := EssentialLoop.exists_deck_conj L hf hfp hfi hf' hfp' hfi' hr hr' hdeck hdeck'
  exact loopVar_eq_of_conj Ev hc.1 hc'.1 hd hd' hrot hglue hglue' Mod hcl hlink hg hcl' hlink' hg'
    hh

/-- **Two closed paths followed by one closed loop, or by it and by its reverse, have one
variable.** The loops may cross themselves. -/
theorem FollowsLoop.loopVar_eq {d' : ℕ} {c' : CrossingPath R.triangulation.side d'}
    {ζ ζ' η η' : C(Circle, {x : S // x ∉ (↑M : Set S)})} (hc : c.FollowsLoop η)
    (hη : ζ.Homotopic η) (hc' : c'.FollowsLoop η') (hη' : ζ'.Homotopic η')
    (hζ : ζ' = ζ ∨ ∀ z, ζ' z = ζ z⁻¹) (hd : 0 < d) (hd' : 0 < d')
    (hrot : H.rot = fun a => (a.1, a.2 + 1))
    (hglue : ∀ j, H.glue (c.exitDart j) = c.entryDart j)
    (hglue' : ∀ j, H.glue (c'.exitDart j) = c'.entryDart j)
    (hπ : IsCornerMap G L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side π)
    (hL : HasFaceLifts p cusp L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) π)
    (Mod : Cluster.Farey.CuspModel H G L.label π) :
    c'.loopVar Ev hd' = c.loopVar Ev hd := by
  obtain ⟨g, cl, hdeck, hcl, hlink, hg⟩ := hc.exists_isLoopDeck hη hπ hL
  obtain ⟨g', cl', hdeck', hcl', hlink', hg'⟩ := hc'.exists_isLoopDeck hη' hπ hL
  obtain ⟨h, hh⟩ : ∃ h : G, g' = h * g * h⁻¹ ∨ g' = h * g⁻¹ * h⁻¹ := by
    rcases hζ with rfl | hrev
    · obtain ⟨h, hh⟩ := L.exists_eq_conj hdeck hdeck'
      exact ⟨h, Or.inl hh⟩
    · have e : loopCurve ζ ∘ Neg.neg = loopCurve ζ' := funext fun t => by
        simp [loopCurve, hrev, Circle.exp_neg]
      rcases hdeck.comp continuous_neg (Or.inr rfl) (fun t => by ring) with h | h <;>
        rw [e] at h <;> obtain ⟨k, hk⟩ := L.exists_eq_conj h hdeck'
      exacts [⟨k, Or.inl hk⟩, ⟨k, Or.inr hk⟩]
  exact loopVar_eq_of_conj Ev hc.1 hc'.1 hd hd' hrot hglue hglue' Mod hcl hlink hg hcl' hlink' hg'
    hh

end Chart

end CrossingPath

end MarkedSurface
