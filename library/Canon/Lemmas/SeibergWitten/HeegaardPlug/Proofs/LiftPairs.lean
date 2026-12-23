/-
The signs of pairs of lifts, and of full turns.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FirstLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.CommonSignsExist
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PairTurns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillTurns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.TurnPotentials
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillUnique

/-!
# Signs of pairs of lifts

The generators of a Heegaard diagram have lifts to the collars of its curves. There are static
fields for them, and the monopoles near these fields have signs in pairs. If both lifts make a full
turn about curves of one side of the diagram, then this sign changes by the signs of these turns.

## Main result

* `SeibergWitten.HeegaardPlug.exists_pairSigns`
-/

open Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T) {a : ℝ}
  (haL : a < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  (ha : ∀ (x : E.spinGenerators s) (i : ℕ), (F 0).action x.1.1 + i ≠ a)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  (hmc : HoldsForFineFields F w A P ν ε δ fun _ N =>
    ∀ j, ∀ y ∈ (N.handle j).target, m y = ![-1, 0, 0])
  {or : E.Orientations} (Ω : StripSigns E or P ν δ₀)
include hE hD hz hF ht hcl hshort hpos hwind hv hw hA hx' hLT haL hx ha hm hm1

omit hE hD hz hF ht hcl hshort hpos hwind hv hw hA hx' hLT haL hx ha hm hm1 in
/-- **Properties of fine fields** are properties of their stars. -/
private theorem HoldsForFineFields.holdsForStars {Φ : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ},
    ℝ → AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → Prop}
    (h : HoldsForFineFields F w A P ν ε δ Φ) {J : Type*}
    {b : J → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} :
    HoldsForStars F w A P ν ε δ a x' m b fun _ η N _ _ _ _ _ _ => Φ η N :=
  ⟨1, one_pos, fun _ _ _ _ _ _ _ _ => h.holdsWithScale.mono fun _ _ _ h _ _ _ _ _ _ _ _ _ =>
    .of_forall fun _ _ _ => h⟩

include hmc

/-- **The signs of pairs of lifts, and of full turns.** The labels are `v = (x, k)`, with lifts
`x' x + t w`, where `t j` is the number of turns about the handle `j`. There are signs `e` of pairs
of lifts and `f` of turns from the lifts `x'` to other ones. The still fields of the lifts `u j` are
given. -/
theorem exists_pairSigns [Nonempty (E.spinGenerators s)] (C : ℤ) {J : Type} [Finite J]
    (u : J → {l : E.spinGenerators s × ℕ // (F 0).action l.1.1.1 + l.2 ≤ a} ×
      (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℤ)) (hu : ∀ j i, |(u j).2 i| ≤ C) :
    ∃ n₁ : ℕ, ∀ n₀ ≥ n₁, HoldsForStars F w A P ν ε δ a x' m
      (fun j i => x' (u j).1.1.1 i + (u j).2 i * w) fun {n _ _ _ _} σ η N Q r G₀ G G' lab =>
      letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      let V := {l : E.spinGenerators s × ℕ // (F 0).action l.1.1.1 + l.2 ≤ a}
      let H := Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)
      let h := (F n).reducibleValue (A n) / 4 * r ^ 2
      ∀ {ρ κ}, (Q.opposite.datum r).IsLimitLine ρ → SliceDatum.IsPathSign ρ κ →
        ∃ (σ₀ : ℤˣ) (e : V × (H → ℤ) → V × (H → ℤ) → ℤˣ) (f : V → (H → ℤ) → ℤˣ),
          (∀ b, (∀ i, |b.2 i| ≤ C) → ∃ e', N.IsCommonSign Ω n₀ σ η Q r ρ σ₀ e' ∧
            ∀ v t, (∀ i, |t i| ≤ C) → e' (fun i => x' v.1.1 i + t i * w, v.1.2) = e (v, t) b) ∧
          (∀ v, f v 0 = 1) ∧
          (∀ j, Q.opposite.HasTurnSign r h (r • G₀.field) (r • (G (u j).1.1.1).field)
            (r • (G' j).field) lab a ρ κ (u j).1.1 (f (u j).1 (u j).2)) ∧
          (∀ v v' t t' i i', i.isLeft = i'.isLeft → (∀ i, |t i| ≤ C) → (∀ i, |t' i| ≤ C) →
            e (v, t) (v', t') * e (v, t + Pi.single i 1) (v', t' + Pi.single i' 1) =
              f v t * f v (t + Pi.single i 1) * (f v' t' * f v' (t' + Pi.single i' 1))) ∧
          ∀ v t t', (∀ i, |t i| ≤ C) → (∀ i, |t' i| ≤ C) → e (v, t) (v, t') = e (v, t') (v, t) := by
  classical
  obtain ⟨C', hC'⟩ : ∃ C', C' = |C| + 1 := ⟨_, rfl⟩
  have hCC' : C ≤ C' := by linarith [le_abs_self C]
  have hC0 : 0 ≤ C' := by linarith [abs_nonneg C]
  -- all lifts
  have hlift (x : E.spinGenerators s) (t : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℤ)
      (i : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) :
      P i (x' x i + t i * w : ℝ) ∈ SymmetricProductSpace.points x.1.1 := by
    have h1 := ((hA.isCollar i).eq_iff (x' x i) (x' x i + t i * w : ℝ) (by simpa using hA.pos)
      (by simpa using hA.pos)).2 ⟨t i, by push_cast; ring⟩
    rw [← h1]
    exact hx' x i
  let V := {l : E.spinGenerators s × ℕ // (F 0).action l.1.1.1 + l.2 ≤ a}
  let H := Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)
  let B := {t : H → ℤ // ∀ i, |t i| ≤ C'}
  have hV : Finite V := by
    have h2 : Finite (E.spinGenerators s) := by
      have h1 : Finite E.Generator := ((FloerAnalysis.finite_generators hD.isCurveFamily_lower
        hD.isCurveFamily_upper hD.crosses).subset fun x hx => ⟨hx.2, hx.1⟩).to_subtype
      infer_instance
    refine Finite.of_injective (fun l : V => (⟨l.1.1, ⟨l.1.2, ?_⟩⟩ :
      Σ x : E.spinGenerators s, Fin (⌈a - (F 0).action x.1.1⌉₊ + 1))) fun l m h => ?_
    · exact Nat.lt_succ_of_le (Nat.cast_le.1 ((le_sub_iff_add_le'.2 l.2).trans (Nat.le_ceil _)))
    · obtain ⟨⟨x, k⟩, hk⟩ := l
      obtain ⟨⟨y, l⟩, hl⟩ := m
      simp only [Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain rfl : k = l := by simpa using h
      rfl
  have hB : Finite B := by
    refine Set.Finite.to_subtype ((Set.finite_Icc (fun _ : H => -C') fun _ => C').subset ?_)
    exact fun t ht => ⟨fun i => (abs_le.1 (ht i)).1, fun i => (abs_le.1 (ht i)).2⟩
  let y (p : V × B) : H → ℝ := fun i => x' p.1.1.1 i + p.2.1 i * w
  have hy (p : V × B) (i : H) : P i (y p i) ∈ SymmetricProductSpace.points p.1.1.1.1.1 :=
    hlift _ _ _
  -- the properties, over all still fields
  have hVB : Nonempty (V × B) := by
    obtain ⟨x₀⟩ := ‹Nonempty (E.spinGenerators s)›
    exact ⟨⟨(x₀, 0), by simpa using hx x₀⟩, 0, fun i => by simpa using hC0⟩
  obtain ⟨n₁, h1⟩ := exists_holdsForStars_arePairSigns (x' := x') hE hD hz hF hcl ht hv hwind hm hm1
    hw hA Ω hLT haL (fun p : V × B => p.1.1) (fun p => p.1.2) y hy
  have h3 := HoldsForStars.finite_forall fun p : V × (Fin 3 → B) =>
    (exists_holdsForStars_turns hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx ha hm
      hm1 p.1.1 (fun i => y (p.1, p.2 i)) fun i k => hy _ _).comp (b' := y)
        (fun i => (p.1, p.2 i)) fun _ => rfl
  have hstep (q : V × B × B × H) (h : q.2.2.1.1 = q.2.1.1 + Pi.single q.2.2.2 1) :
      y (q.1, q.2.2.1) = Function.update (y (q.1, q.2.1)) q.2.2.2 (y (q.1, q.2.1) q.2.2.2 + w) := by
    funext j
    by_cases hj : j = q.2.2.2
    · subst hj
      simp only [y, h, Pi.add_apply, Pi.single_eq_same, Function.update_self]
      push_cast
      ring
    · simp [y, h, Pi.single_eq_of_ne hj, Function.update_of_ne hj]
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  choose n₂ h2 using fun q : {q : Fin 2 → V × B × B × H //
      (q 0).2.2.2.isLeft = (q 1).2.2.2.isLeft ∧
        ∀ i, (q i).2.2.1.1 = (q i).2.1.1 + Pi.single (q i).2.2.2 1} =>
    exists_holdsForStars_turn hE hD hz hF ht hcl hshort hpos hwind hv hw hA Ω hLT haL hx ha hx' hm
      hm1 (fun i => (q.1 i).1.1) (fun i => y ((q.1 i).1, (q.1 i).2.1)) (fun i j => hy _ _)
        (fun i => (q.1 i).2.2.2) q.2.1
  obtain ⟨n₃, hn₃⟩ := Finite.exists_le n₂
  refine ⟨max n₁ n₃, fun n₀ hn₀ => ?_⟩
  replace h1 := (h1 n₀ ((le_max_left _ _).trans hn₀)).comp (b' := y) Empty.elim nofun
  replace h2 := HoldsForStars.finite_forall fun q =>
    (h2 q n₀ ((hn₃ q).trans ((le_max_right _ _).trans hn₀))).comp (b' := y)
      (Sum.elim (fun i => ((q.1 i).1, (q.1 i).2.1)) fun i => ((q.1 i).1, (q.1 i).2.2.1))
        (Sum.rec (fun _ => rfl) fun i => hstep (q.1 i) (q.2.2 i))
  have : CompactSpace E.Surface := by
    have h := E.isDiagram.complexStructure
    refine ⟨h.isEmbedding.isCompact_iff.2 ?_⟩
    rw [image_univ, h.range_eq]
    exact (h.isHeegaardSplitting.isClosed_fst.inter h.isHeegaardSplitting.isClosed_snd).isCompact
  have h4 := hA.holds_isStill hD hw (x := fun p : V × B => p.1.1.1.1.1)
    (fun p => ⟨p.1.1.1.1.2.2, p.1.1.1.1.2.1⟩) hy
  refine (((h1.and h2).and (h3.and hmc.holdsForStars)).exists_still
    (b := fun j i => x' (u j).1.1.1 i + (u j).2 i * w) h4 (hA.holds_field_eq hw)).mono
      fun {n d H' μ B' σ η N Q r G₀ G G' lab} h {ρ κ} hρ hκ => ?_
  obtain ⟨G'', hG, hG', ⟨h1, h2⟩, h3, hmc⟩ := h
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  have hva (v : V) : (F n).action v.1.1.1.1 + v.1.2 ≤ a := by
    rw [hF.action_eq]
    exact v.2
  obtain ⟨σ₀, e, he, hcom, hsym⟩ := h1 hρ
  let φ (v : V) (t : H → ℤ) : Y → Fin 3 → ℝ :=
    if h : ∀ i, |t i| ≤ C' then (G'' (v, ⟨t, h⟩)).field else 0
  have hφ (v : V) {t : H → ℤ} (ht : ∀ i, |t i| ≤ C') : φ v t = (G'' (v, ⟨t, ht⟩)).field :=
    dif_pos ht
  let e' (p q : V × (H → ℤ)) : ℤˣ := e (fun i => x' p.1.1.1 i + p.2 i * w, p.1.1.2)
    (fun i => x' q.1.1.1 i + q.2 i * w, q.1.1.2)
  obtain ⟨f, hf0, hf, hfe⟩ := exists_turnSigns (V := V) (k := Sum.isLeft) hC0 (e := e')
    (T := fun v s t c => Q.opposite.HasTurnSign r ((F n).reducibleValue (A n) / 4 * r ^ 2)
      (r • G₀.field) (r • φ v s) (r • φ v t) lab a ρ κ v.1 (c : ℤˣ))
    (fun v s t u hs ht hu => by
      simp only [hφ v hs, hφ v ht, hφ v hu]
      exact h3 (v, ![⟨s, hs⟩, ⟨t, ht⟩, ⟨u, hu⟩]) (hva v) hρ hκ)
    (fun v v' t t' i i' hi ht ht' hs hs' => by
      obtain ⟨c, hc, hc'⟩ := h2 ⟨![(v, ⟨t, ht⟩, ⟨_, hs⟩, i), (v', ⟨t', ht'⟩, ⟨_, hs'⟩, i')], hi,
        Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩ (Fin.forall_fin_two.2 ⟨hva v, hva v'⟩) hmc hρ hκ σ₀ e he
      simp only [hφ v ht, hφ v hs, hφ v' ht', hφ v' hs']
      refine ⟨c 0, c 1, (h3 (v, ![⟨_, hs⟩, ⟨t, ht⟩, ⟨t, ht⟩]) (hva v) hρ hκ).2.1 _ (hc 0),
        (h3 (v', ![⟨_, hs'⟩, ⟨t', ht'⟩, ⟨t', ht'⟩]) (hva v') hρ hκ).2.1 _ (hc 1), hc'.trans ?_⟩
      have h5 := hstep (v, ⟨t, ht⟩, ⟨_, hs⟩, i) rfl
      have h6 := hstep (v', ⟨t', ht'⟩, ⟨_, hs'⟩, i') rfl
      exact congrArg _ (congrArg₂ e (congrArg (·, _) h5.symm) (congrArg (·, _) h6.symm)))
  refine ⟨σ₀, e', f, fun b hb => ⟨_, hcom (b.1, ⟨b.2, fun i => (hb i).trans hCC'⟩),
    fun _ _ _ => rfl⟩, hf0, fun j => ?_, fun v v' t t' i i' hi ht ht' => ?_,
      fun v t t' ht ht' => ?_⟩
  · have h5 := hf (u j).1 (u j).2 fun i => (hu j i).trans hCC'
    have h6 : φ (u j).1 0 = (G (u j).1.1.1).field := by
      rw [hφ _ fun i => by simpa using hC0]
      exact hG _ _ (funext fun i => by simp [y])
    have h7 : φ (u j).1 (u j).2 = (G' j).field := by
      rw [hφ _ fun i => (hu j i).trans hCC']
      exact hG' _ _ rfl
    rwa [h6, h7] at h5
  · have h5 {t : H → ℤ} (ht : ∀ i, |t i| ≤ C) (i j : H) :
        |(t + Pi.single i 1 : H → ℤ) j| ≤ C' := by
      have h6 : |(Pi.single i 1 : H → ℤ) j| ≤ 1 := by
        by_cases h : j = i
        · subst h
          simp
        · simp [h]
      have h7 := abs_add_le (t j) ((Pi.single i 1 : H → ℤ) j)
      rw [Pi.add_apply, hC']
      linarith [ht j, le_abs_self C]
    exact hfe v v' t t' i i' hi (fun j => (ht j).trans hCC') (fun j => (ht' j).trans hCC') (h5 ht i)
      (h5 ht' i')
  · exact hsym (v, ⟨t, fun i => (ht i).trans hCC'⟩) (v, ⟨t', fun i => (ht' i).trans hCC'⟩) rfl

end SeibergWitten.HeegaardPlug

