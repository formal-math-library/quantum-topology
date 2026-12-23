/-
The swap identity for the uniqueness of the quantum trace: a fan of corner arcs glued to the ends
of an arc system on one edge.
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcInjective
import Canon.Lemmas.QuantumTrace.Unique.ArcIsotopy
import Canon.Lemmas.QuantumTrace.Unique.ArcParam
import Canon.Lemmas.QuantumTrace.Unique.Assembly
import Canon.Lemmas.QuantumTrace.Unique.FanArc
import Canon.Lemmas.QuantumTrace.Unique.FanTrace
import Canon.Lemmas.QuantumTrace.Unique.GluedTangle
import Canon.Lemmas.Surface.IdealTriangulation.GlueTriangle
import Canon.Lemmas.Surface.ModelTriangle

/-!
# The swap identity

The uniqueness of the quantum trace of Bonahon and Wong on a triangulated surface all of whose
edges are boundary edges rests on the *swap identity*: when the heights of two ends of an arc
system, consecutive on one edge, are exchanged, the values of a quantum trace before and after
the exchange are related through the values of a fan of corner arcs of a triangle glued to that
edge.

The surface is glued along the edge to a model triangle; the arcs that end on the edge are
continued by the arcs of a fan, the two exchanged ends going to one side of the triangle and
the other ends to the other side, or all to one side.  The glued tangles for the two height
systems are isotopic, since the exchanged ends now lie on different edges or, for a fan with
two groups, their order on the outer edges is unchanged.  The State Sum Property at the two
glued tangles gives the identity.

## Main statements

* `Skein.swap_succ_lt_swap_succ_iff`: the exchange of two consecutive indices keeps the order of
  every other pair.
* `Skein.IsQuantumTrace.chekhovFockHom_apply_mk_eq_sum_fanValue`: the State Sum Property at a
  glued tangle whose pieces are an arc system, with any states at the glued ends, and a fan.
* `Skein.IsQuantumTrace.exists_swap_identity`: the swap identity.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite Set Surface

universe u v t

noncomputable section

namespace Skein

/-- The exchange of two consecutive indices keeps the order of every pair of indices other than
the exchanged pair. -/
theorem swap_succ_lt_swap_succ_iff {n : ℕ} (i₀ : Fin n) (hi₀ : (i₀ : ℕ) + 1 < n) {i i' : Fin n}
    (h : ¬(i = i₀ ∧ i' = ⟨(i₀ : ℕ) + 1, hi₀⟩)) (h' : ¬(i = ⟨(i₀ : ℕ) + 1, hi₀⟩ ∧ i' = i₀)) :
    Equiv.swap i₀ ⟨(i₀ : ℕ) + 1, hi₀⟩ i < Equiv.swap i₀ ⟨(i₀ : ℕ) + 1, hi₀⟩ i' ↔ i < i' := by
  have hv : ∀ j : Fin n, ((Equiv.swap i₀ ⟨(i₀ : ℕ) + 1, hi₀⟩ j : Fin n) : ℕ) =
      if (j : ℕ) = i₀ then (i₀ : ℕ) + 1 else if (j : ℕ) = (i₀ : ℕ) + 1 then (i₀ : ℕ) else j := by
    intro j
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2 h3 h4 <;> simp_all [Fin.ext_iff]
  have h1 : ¬((i : ℕ) = i₀ ∧ (i' : ℕ) = (i₀ : ℕ) + 1) := fun hh =>
    h ⟨Fin.ext hh.1, Fin.ext hh.2⟩
  have h2 : ¬((i : ℕ) = (i₀ : ℕ) + 1 ∧ (i' : ℕ) = i₀) := fun hh =>
    h' ⟨Fin.ext hh.1, Fin.ext hh.2⟩
  rw [Fin.lt_def, Fin.lt_def, hv, hv]
  split_ifs <;> omega

namespace IsQuantumTrace

variable {R : Type*} [CommRing R] {w : Rˣ}

section StateSum

variable {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}

/-- **The State Sum Property at a glued fan.**  Let a triangulated surface be glued from
`(S, lam)` and a triangle `(T, lam₂)`, and let `M` be a stated tangle of the glued surface whose
pairs of pieces are exactly an arc system of `lam` with the heights `η`, restated by any states
`t` at the ends listed by `ends`, and a fan of corner arcs of the triangle with the states `t`
at its starts and `s` at its far ends.  Then a quantum trace sends `M`, seen in the tensor
product of the two Chekhov–Fock algebras, to the sum over `t` of the value of the arc system
tensor the value of the fan. -/
theorem chekhovFockHom_apply_mk_eq_sum_fanValue (hTr : IsQuantumTrace w Tr) {S T Q : Type u}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T] [IsManifold (𝓡∂ 2) ∞ T]
    [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 2) Q] [IsManifold (𝓡∂ 2) ∞ Q]
    {o : Manifold.Orientation (𝓡∂ 2) S} {o₂ : Manifold.Orientation (𝓡∂ 2) T}
    {oQ : Manifold.Orientation (𝓡∂ 2) Q} {F F₂ FQ : Type v} {E E₂ EQ : Type t} [Fintype F]
    [Fintype F₂] [Subsingleton F₂] [Fintype FQ] {lam : Surface.IdealTriangulation S F E}
    {lam₂ : Surface.IdealTriangulation T F₂ E₂} {lamQ : Surface.IdealTriangulation Q FQ EQ}
    (h : lam.IsSmooth (𝓡∂ 2) o) (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂) (hQ : lamQ.IsSmooth (𝓡∂ 2) oQ)
    (G : Surface.IdealTriangulation.Gluing lam lam₂ lamQ)
    (hm₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁) (hp₁ : o.Preserves oQ G.map₁)
    (hm₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂) (hp₂ : o₂.Preserves oQ G.map₂) (f₂ : F₂)
    (hinj : Function.Injective (lam₂.side f₂)) (l : Fin 3) {m n : ℕ} {f : Fin m → F}
    {x : Fin m → ℝ → Fin 3 → ℝ} {η : Fin m → ℝ → ℝ} {r : ℝ} (hη : IsArcParam lam f x η r)
    {y : Fin n → ℝ → Fin 3 → ℝ} (hy : IsArcSystem lam₂ (fun _ => f₂) y) (κ : Fin n → Bool)
    (h0 : ∀ i, y i 0 (l + 2) = 0) (h1 : ∀ i, y i 1 ((if κ i then l + 1 else l + 2) + 2) = 0)
    {c : Fin n → ℝ} (hc : IsArcParam lam₂ (fun _ => f₂) y (fun i _ => c i) r)
    {ord : List (Fin n)} (hperm : ord.Perm (List.finRange n))
    (hsorted : ord.Pairwise fun i i' => c i < c i') (ends : Fin n → Fin m × Bool)
    (σ : Fin m → Bool → ℤˣ) (s : Fin n → ℤˣ) {M : StatedSurfaceTangle (𝓡∂ 2) Q}
    (hM : ∀ (L₁ : StatedSurfaceTangle (𝓡∂ 2) S) (L₂ : StatedSurfaceTangle (𝓡∂ 2) T),
      StatedTangle.IsGluing G.map₁ G.map₂ M L₁ L₂ ↔ ∃ t : Fin n → ℤˣ,
        L₁ = arcSystemTangle hη (restate σ ends t) ∧
        L₂ = arcSystemTangle hc fun i b => if b then s i else t i) :
    G.chekhovFockHom w
        (Tr Q oQ FQ EQ lamQ hQ (op (CoarseStatedSkein.mk oQ R _ M)) : ChekhovFock R w lamQ.side) =
      ∑ t : Fin n → ℤˣ,
        (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _
          (arcSystemTangle hη (restate σ ends t)))) : ChekhovFock R w lam.side) ⊗ₜ[R]
          fanValue (R := R) w lam₂.side f₂ l κ ord t s := by
  classical
  set pair : (Fin n → ℤˣ) → StatedSurfaceTangle (𝓡∂ 2) S × StatedSurfaceTangle (𝓡∂ 2) T :=
    fun t => (arcSystemTangle hη (restate σ ends t),
      arcSystemTangle hc fun i b => if b then s i else t i) with hpair
  have hpinj : Function.Injective pair := by
    intro t t' htt
    have h2 := arcSystemTangle_injective hc (congrArg Prod.snd htt)
    funext i
    simpa using congrFun (congrFun h2 i) false
  have hiff : ∀ q : StatedSurfaceTangle (𝓡∂ 2) S × StatedSurfaceTangle (𝓡∂ 2) T,
      StatedTangle.IsGluing G.map₁ G.map₂ M q.1 q.2 ↔ q ∈ Set.range pair := by
    intro q
    rw [hM]
    constructor
    · rintro ⟨t, h1, h2⟩
      exact ⟨t, Prod.ext h1.symm h2.symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl, rfl⟩
  rw [hTr.1 S T Q o o₂ oQ F F₂ FQ E E₂ EQ lam lam₂ lamQ h h₂ hQ G hm₁ hp₁ hm₂ hp₂ M
    (pair fun _ => 1).1 (pair fun _ => 1).2 ((hiff _).2 ⟨_, rfl⟩)]
  unfold stateSum
  have hsum : ∀ Φ : StatedSurfaceTangle (𝓡∂ 2) S × StatedSurfaceTangle (𝓡∂ 2) T →
      ChekhovFock R w lam.side ⊗[R] ChekhovFock R w lam₂.side,
      (∑ᶠ (q) (_ : StatedTangle.IsGluing G.map₁ G.map₂ M q.1 q.2), Φ q) =
        ∑ᶠ q ∈ Set.range pair, Φ q := fun Φ =>
    finsum_congr fun q => finsum_congr_Prop (propext (hiff q)) fun _ => rfl
  rw [hsum, finsum_mem_range hpinj, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact congrArg (fun z => (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _
    (arcSystemTangle hη (restate σ ends t)))) : ChekhovFock R w lam.side) ⊗ₜ[R] z)
    (apply_mk_arcSystemTangle_fan hTr h₂ f₂ hinj l hy κ h0 h1 hc hperm hsorted t s)

end StateSum

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  [Fintype F] {lam : Surface.IdealTriangulation S F E} {m : ℕ}

/-- **The swap identity.**  Let `η`, `η'` be admissible heights of an arc system with the same
half-width, constant near the ends on the edge `e`; let `ends` list the ends on `e` by
increasing `η`-height, and let `η'` have at these ends the heights of `η` with those of the two
consecutive ends `ends i₀`, `ends (i₀ + 1)` exchanged, the orders on the other edges being the
same.  Then there are a triangle (its sides `side₂`), a side `l` of it and a fan `κ` such that
for every quantum trace family `Tr`, every state `σ` and all outer states `s`, the sum over the
states `t` on `e` of `Tr [arcs, η, σ restated by t] ⊗ₜ fanValue κ (increasing order) t s` equals
the same sum for `η'` with the two arcs exchanged in the order. -/
theorem exists_swap_identity (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) {f : Fin m → F}
    {x : Fin m → ℝ → Fin 3 → ℝ} (hx : IsArcSystem lam f x) {η η' : Fin m → ℝ → ℝ} {r : ℝ}
    (hη : IsArcParam lam f x η r) (hη' : IsArcParam lam f x η' r) (e : E) {n : ℕ}
    (ends : Fin n → Fin m × Bool) (hends : Function.Injective ends)
    (hrange : ∀ p, EndOn lam f x p e ↔ p ∈ Set.range ends)
    (hmono : StrictMono fun i => arcEndHeight η (ends i)) (i₀ : Fin n) (hi₀ : (i₀ : ℕ) + 1 < n)
    (hη'e : ∀ i, arcEndHeight η' (ends i) =
      arcEndHeight η (ends (Equiv.swap i₀ ⟨(i₀ : ℕ) + 1, hi₀⟩ i)))
    (hflat : ∀ i, ∃ δ > 0, ∀ τ, |τ - endParam (ends i).2| ≤ δ →
      η (ends i).1 τ = arcEndHeight η (ends i) ∧ η' (ends i).1 τ = arcEndHeight η' (ends i))
    (hother : ∀ (p q : Fin m × Bool) (e' : E), e' ≠ e → EndOn lam f x p e' →
      EndOn lam f x q e' → (arcEndHeight η p < arcEndHeight η q ↔ arcEndHeight η' p < arcEndHeight η' q)) :
    ∃ (E₂ : Type t) (side₂ : PUnit.{v + 1} → Fin 3 → E₂)
      (_ : Function.Injective (side₂ PUnit.unit)) (l : Fin 3) (κ : Fin n → Bool),
      ∀ (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
          [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
          (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
          lam.IsSmooth (𝓡∂ 2) o →
            ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))),
        IsQuantumTrace w Tr → ∀ (σ : Fin m → Bool → ℤˣ) (s : Fin n → ℤˣ),
        ∑ t : Fin n → ℤˣ,
          (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _
            (arcSystemTangle hη (restate σ ends t)))) : ChekhovFock R w lam.side) ⊗ₜ[R]
            fanValue (R := R) w side₂ PUnit.unit l κ (List.finRange n) t s =
        ∑ t : Fin n → ℤˣ,
          (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _
            (arcSystemTangle hη' (restate σ ends t)))) : ChekhovFock R w lam.side) ⊗ₜ[R]
            fanValue (R := R) w side₂ PUnit.unit l κ
              ((List.finRange n).map (Equiv.swap i₀ ⟨(i₀ : ℕ) + 1, hi₀⟩)) t s := by
  classical
  -- the model triangle glued to `e`
  obtain ⟨Fm, sideQ, hfact, lamQ, lam₂, G, φ, hφ, hstd, hQ, h₂, hk₂, hG₁, hG₂, hm₁, hp₁, hm₂,
    hp₂⟩ := Surface.IdealTriangulation.exists_gluing_modelTriangle h hside e
  have := hfact
  have hside₂ : Function.Injective fun q : PUnit.{v + 1} × Fin 3 => lam₂.side q.1 q.2 := by
    rintro ⟨⟨⟩, k⟩ ⟨⟨⟩, k'⟩ hkk
    simp only [hk₂] at hkk
    exact Prod.ext rfl (ULift.up_injective hkk)
  have hinj₂ : Function.Injective (lam₂.side PUnit.unit) := fun k k' hkk => by
    rw [hk₂, hk₂] at hkk
    exact ULift.up_injective hkk
  have hmemI : ∀ b : Bool, endParam b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endParam]
  -- the side of `e` and the positions of the ends on it
  obtain ⟨f₀, k₀, he₀⟩ := lam.side_surjective e
  have hend : ∀ i, f (ends i).1 = f₀ ∧ x (ends i).1 (endParam (ends i).2) (k₀ + 2) = 0 := by
    intro i
    obtain ⟨k, hk, hke⟩ := (hrange (ends i)).2 ⟨i, rfl⟩
    have hfk := hside (a₁ := (f (ends i).1, k)) (a₂ := (f₀, k₀)) (hke.trans he₀.symm)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hfk
    simp only at h1 h2
    subst h2
    exact ⟨h1, hk⟩
  have hsum : ∀ i, x (ends i).1 (endParam (ends i).2) k₀ +
      x (ends i).1 (endParam (ends i).2) (k₀ + 1) = 1 := by
    intro i
    have h1 := (hx.isFaceArc (ends i).1).sum_eq (endParam (ends i).2)
    have h2 := (hend i).2
    fin_cases k₀ <;> simp at h2 ⊢ <;> linarith
  set p : Fin n → ℝ := fun i => x (ends i).1 (endParam (ends i).2) k₀ with hp
  have hp01 : ∀ i, p i ∈ Ioo (0 : ℝ) 1 := by
    intro i
    have hmem := hx.end_mem (ends i)
    have h0 := hmem.1.1 k₀
    have h0' := hmem.1.1 (k₀ + 1)
    have hne := hmem.2 (k₀ + 1)
    have hne' := hmem.2 k₀
    have hs := hsum i
    exact ⟨lt_of_le_of_ne h0 fun h => hne (by linarith), lt_of_le_of_ne (by linarith) hne'⟩
  have hpinj : Function.Injective p := by
    intro i i' hii
    have hXeq : x (ends i).1 (endParam (ends i).2) = x (ends i').1 (endParam (ends i').2) := by
      funext q
      have hq : ∀ k q : Fin 3, q = k ∨ q = k + 1 ∨ q = k + 2 := by decide
      rcases hq k₀ q with rfl | rfl | rfl
      · exact hii
      · have := hsum i
        have := hsum i'
        have hii' : x (ends i).1 (endParam (ends i).2) k₀ =
            x (ends i').1 (endParam (ends i').2) k₀ := hii
        linarith
      · rw [(hend i).2, (hend i').2]
    have hj : (ends i).1 = (ends i').1 :=
      hx.disjoint _ _ ((hend i).1.trans (hend i').1.symm) _ (hmemI _) _ (hmemI _) hXeq
    have hb : endParam (ends i).2 = endParam (ends i').2 := by
      rw [← hj] at hXeq
      exact (hx.isFaceArc _).injOn (hmemI _) (hmemI _) hXeq
    have hb' : (ends i).2 = (ends i').2 := by
      revert hb
      cases (ends i).2 <;> cases (ends i').2 <;> simp [endParam]
    exact hends (Prod.ext hj hb')
  -- the fan: the ends at or after the later of the two exchanged ends bend to the side `1`
  set b : Fin n := ⟨(i₀ : ℕ) + 1, hi₀⟩ with hb
  have hab : i₀ ≠ b := fun hh => by
    have := congrArg Fin.val hh
    simp [hb] at this
  set κ : Fin n → Bool := fun i => decide (max (p i₀) (p b) ≤ p i) with hκ
  have hκlt : ∀ i i', κ i = false → κ i' = true → p i < p i' := by
    intro i i' h1 h2
    simp only [hκ, decide_eq_false_iff_not, not_le, decide_eq_true_eq] at h1 h2
    exact lt_of_lt_of_le h1 h2
  have hκab : κ i₀ ≠ κ b := by
    have hne : p i₀ ≠ p b := fun hh => hab (hpinj hh)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : κ i₀ = false := by simp [hκ, hlt]
      have h2 : κ b = true := by simp [hκ, hlt.le]
      rw [h1, h2]
      simp
    · have h1 : κ i₀ = true := by simp [hκ, hlt.le]
      have h2 : κ b = false := by simp [hκ, hlt]
      rw [h1, h2]
      simp
  obtain ⟨y, hy, hy0, hy1⟩ :=
    exists_isArcSystem_fan lam₂ hside₂ PUnit.unit 0 p hp01 hpinj κ hκlt
  have hy0z : ∀ i, y i 0 ((0 : Fin 3) + 2) = 0 := fun i => by
    rw [hy0]
    simp [Surface.collarPoint]
  have hyE0 : ∀ i, EndOn lam₂ (fun _ => PUnit.unit) y (i, false) G.edge₂ := fun i =>
    ⟨0, hy0z i, by rw [hk₂, hG₂]⟩
  have hyside : ∀ (i : Fin n) (k : Fin 3), y i 1 (k + 2) = 0 →
      k = if κ i then (0 : Fin 3) + 1 else 0 + 2 := fun i k hk =>
    hy.eq_of_apply_eq_zero i (τ := 1) ⟨zero_le_one, le_rfl⟩ hk (hy1 i)
  have hyE1 : ∀ i, ¬ EndOn lam₂ (fun _ => PUnit.unit) y (i, true) G.edge₂ := by
    rintro i ⟨k, hk, hke⟩
    rw [hk₂, hG₂] at hke
    have hk0 : k = 0 := ULift.up_injective hke
    have := hyside i k hk
    rw [hk0] at this
    revert this
    cases κ i <;> simp
  -- the fan continues the ends on `e`
  have hjoin : ∀ i, G.map₁ (lam.arcCurve (f (ends i).1) (x (ends i).1) (endParam (ends i).2)) =
      G.map₂ (lam₂.arcCurve PUnit.unit (y i) 0) := by
    intro i
    have hymem : y i 0 ∈ Surface.idealTriangle := (hy.isFaceArc i).mem 0 ⟨le_rfl, zero_le_one⟩
    rw [lam.arcCurve_of_mem _ (hx.end_mem (ends i)), lam₂.arcCurve_of_mem _ hymem,
      G.map₁_faceMap, G.map₂_faceMap]
    refine congrArg lamQ.toHomeomorph (Quot.sound ⟨k₀, 0, ?_, ?_, (hend i).2, hy0z i, ?_, ?_⟩)
    · intro hh
      have h1 : Sum.elim G.faceMap₁ G.faceMap₂ (Sum.inl (f (ends i).1)) =
          Sum.elim G.faceMap₁ G.faceMap₂ (Sum.inr PUnit.unit) := congrArg Prod.fst hh
      exact Sum.inl_ne_inr (G.faceMap_bijective.1 h1)
    · rw [G.side_faceMap₁, G.side_faceMap₂]
      exact (G.edgeMap_eq_iff _ _).2 ⟨by rw [(hend i).1, he₀, hG₁], by rw [hk₂, hG₂]⟩
    · have := hsum i
      change y i 0 0 = x (ends i).1 (endParam (ends i).2) (k₀ + 1)
      rw [hy0]
      simp only [Surface.collarPoint, if_true, hp]
      linarith
    · change y i 0 (0 + 1) = x (ends i).1 (endParam (ends i).2) k₀
      rw [hy0]
      simp [Surface.collarPoint, hp]
  -- the heights of the fan
  have hsep : ∀ {θ : Fin m → ℝ → ℝ}, IsArcParam lam f x θ r →
      ∀ (P P' : Fin n × Bool) (e₂ : ULift.{t} (Fin 3)), P ≠ P' →
        EndOn lam₂ (fun _ => PUnit.unit) y P e₂ → EndOn lam₂ (fun _ => PUnit.unit) y P' e₂ →
        2 * r < |arcEndHeight (fun i (_ : ℝ) => arcEndHeight θ (ends i)) P -
          arcEndHeight (fun i (_ : ℝ) => arcEndHeight θ (ends i)) P'| := by
    intro θ hθ P P' e₂ hPP hP hP'
    have hne : P.1 ≠ P'.1 := by
      intro h1
      obtain ⟨i, c⟩ := P
      obtain ⟨i', c'⟩ := P'
      simp only at h1
      subst h1
      have hcc : c ≠ c' := fun hh => hPP (by rw [hh])
      cases c <;> cases c' <;> simp at hcc
      · obtain rfl := (hy.existsUnique_endOn (i, false)).unique hP (hyE0 i)
        exact hyE1 i hP'
      · obtain rfl := (hy.existsUnique_endOn (i, false)).unique hP' (hyE0 i)
        exact hyE1 i hP
    exact hθ.two_mul_lt_abs_arcEndHeight_sub hside hx (fun hh => hne (hends hh))
      ((hrange _).2 ⟨_, rfl⟩) ((hrange _).2 ⟨_, rfl⟩)
  have hζ : IsArcParam lam₂ (fun _ => PUnit.unit) y (fun i _ => arcEndHeight η (ends i)) r :=
    hy.isArcParam h₂ hside₂ (fun _ => contDiff_const) hη.2.1 (hsep hη)
  have hζ' : IsArcParam lam₂ (fun _ => PUnit.unit) y (fun i _ => arcEndHeight η' (ends i)) r :=
    hy.isArcParam h₂ hside₂ (fun _ => contDiff_const) hη'.2.1 (hsep hη')
  -- the far ends on one outer side are ordered in the same way
  have hord₂ : ∀ (i i' : Fin n) (e₂ : ULift.{t} (Fin 3)),
      EndOn lam₂ (fun _ => PUnit.unit) y (i, true) e₂ →
      EndOn lam₂ (fun _ => PUnit.unit) y (i', true) e₂ →
      (arcEndHeight η (ends i) < arcEndHeight η (ends i') ↔
        arcEndHeight η' (ends i) < arcEndHeight η' (ends i')) := by
    intro i i' e₂ hi hi'
    have hside_of : ∀ j, EndOn lam₂ (fun _ => PUnit.unit) y (j, true) e₂ →
        e₂ = ULift.up (if κ j then (0 : Fin 3) + 1 else 0 + 2) := by
      rintro j ⟨k, hk, hke⟩
      rw [← hke, hk₂, hyside j k hk]
    have hκeq : κ i = κ i' := by
      have h1 := ULift.up_injective ((hside_of i hi).symm.trans (hside_of i' hi'))
      revert h1
      cases κ i <;> cases κ i' <;> simp
    have e1 : arcEndHeight η (ends i) < arcEndHeight η (ends i') ↔ i < i' := hmono.lt_iff_lt
    have e2 : arcEndHeight η (ends (Equiv.swap i₀ b i)) <
        arcEndHeight η (ends (Equiv.swap i₀ b i')) ↔ Equiv.swap i₀ b i < Equiv.swap i₀ b i' :=
      hmono.lt_iff_lt
    rw [hη'e i, hη'e i', e1, e2]
    exact (swap_succ_lt_swap_succ_iff i₀ hi₀
      (fun hh => hκab (by
        have h1 : i = i₀ := hh.1
        have h2 : i' = b := hh.2
        rw [← h1, ← h2]
        exact hκeq))
      (fun hh => hκab (by
        have h1 : i = b := hh.1
        have h2 : i' = i₀ := hh.2
        rw [← h1, ← h2]
        exact hκeq.symm))).symm
  have hrange' : ∀ p, EndOn lam f x p G.edge₁ ↔ p ∈ Set.range ends := by
    rw [hG₁]
    exact hrange
  have hother' : ∀ (p q : Fin m × Bool) (e' : E), e' ≠ G.edge₁ → EndOn lam f x p e' →
      EndOn lam f x q e' →
      (arcEndHeight η p < arcEndHeight η q ↔ arcEndHeight η' p < arcEndHeight η' q) := by
    rw [hG₁]
    exact hother
  refine ⟨ULift.{t} (Fin 3), lam₂.side, hinj₂, 0, κ, fun Tr hTr σ s => ?_⟩
  -- the two isotopic glued tangles and the State Sum Property
  obtain ⟨M, M', hiso, hM, hM'⟩ := exists_isotopicB_isGluing_iff G hφ hstd hside hside₂ hx hy
    ends hends hrange' hyE1 hjoin hη hη' hflat hζ hζ' hother' hord₂ σ s
  have hsorted : (List.finRange n).Pairwise fun i i' =>
      arcEndHeight η (ends i) < arcEndHeight η (ends i') :=
    (List.sortedLT_finRange n).pairwise.imp fun hlt => hmono hlt
  have hsorted' : ((List.finRange n).map (Equiv.swap i₀ b)).Pairwise fun i i' =>
      arcEndHeight η' (ends i) < arcEndHeight η' (ends i') :=
    List.pairwise_map.2 ((List.sortedLT_finRange n).pairwise.imp fun {i i'} hlt => by
      rw [hη'e, hη'e, Equiv.swap_apply_self, Equiv.swap_apply_self]
      exact hmono hlt)
  have e1 := chekhovFockHom_apply_mk_eq_sum_fanValue hTr h h₂ hQ G hm₁ hp₁ hm₂ hp₂ PUnit.unit
    hinj₂ 0 hη hy κ hy0z hy1 hζ (List.Perm.refl _) hsorted ends σ s hM
  have e2 := chekhovFockHom_apply_mk_eq_sum_fanValue hTr h h₂ hQ G hm₁ hp₁ hm₂ hp₂ PUnit.unit
    hinj₂ 0 hη' hy κ hy0z hy1 hζ' (Equiv.Perm.map_finRange_perm (Equiv.swap i₀ b)) hsorted' ends
    σ s hM'
  have hMM : CoarseStatedSkein.mk (IdealRealization.orientation (side := sideQ)) R (w⁻¹ ^ 2) M =
      CoarseStatedSkein.mk IdealRealization.orientation R (w⁻¹ ^ 2) M' :=
    TangleSkein.mk_eq_of_isotopicB _ _ ℤˣ R _ hiso
  rw [← e1, ← e2, hMM]

end IsQuantumTrace

end Skein
