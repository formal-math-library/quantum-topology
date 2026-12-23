/-
The legs of two turns at rest, and the signs of static ends at their stops.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSignsExist
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StopFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnDiscs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.CopyLegNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LegNumbers

/-!
# The signs of the legs at rest

In five of the seven legs of a turn all lines rest, but the data change. Such a leg has a sign for
each turn. For two turns about handles of one kind, the product of both signs is that of the signs
of pairs of static ends at the stops of the leg.

## Main result

* `SeibergWitten.HeegaardPlug.holdsForTurns_legs_mul_eq`
-/

open Filter HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o} {or : E.Orientations} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)} (hE : IsGenericDiagram E)
  (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀) (hLT : L ≤ T) {a : ℝ}
  (haL : a < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  (ha : ∀ (x : E.spinGenerators s) (i : ℕ), (F 0).action x.1.1 + i ≠ a)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ points x.1.1)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  (l : Fin 2 → E.spinGenerators s × ℕ)
  (x : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
  (hxl : ∀ i j, P j (x i j) ∈ points (l i).1.1.1)
  (j : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) (hj : (j 0).isLeft = (j 1).isLeft)
  (n₀ : ℕ)

include hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx hm hm1 ha hxl hj

/-- **The legs of two turns at rest.** The product of the signs of both turns for such a leg is that
of the signs of pairs of static ends at its stops. -/
theorem holdsForTurns_legs_mul_eq :
    HoldsForTurns F w A P ν ε δ a x' m (fun i => (l i).1) x j
      fun {n _ _ _ _} σ _ N _ r _ Z₀ Z₁ K _ X X' lab =>
      let h := (F n).reducibleValue (A n) / 4 * r ^ 2
      let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
      let v (i : Fin 2) (u : Fin 8) : StopEnd E :=
        (if u = 0 then Z₁ i else if u = 7 then Z₀ i else K i (u, 0), (l i).1.1, (l i).2)
      (∀ i, act (l i) ≤ a) → (∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) →
        ∀ O : OfficialLines, ∃ S : Fin 3 → StopEnd E × ℤ → StopEnd E → ℤˣ,
        (∀ u : Fin 8, u ≠ 3 → u ≠ 7 → N.AreStopSigns Ω n₀ σ r (X 0) (X 1) (u, 0) (O.line _)
          (O.line _) (swapMatrix (j 0) (j 1)) (S (stopFrame u))) ∧
        ∃ r₁ > 0, ∃ c : Fin 2 → Fin 7 → ℤˣ, ∀ u : Fin 7, u ≠ 1 → u ≠ 4 →
          (∀ i, if u = 6 then (X' i).HasEntry (Icc 0 7 ×ˢ Icc 0 1) h lab (l i) (O.signs r₁ act a)
              (6, 1) (7, 1) (c i u)
            else (X i).HasEntry (Icc 0 6 ×ˢ Icc 0 1) h lab (l i) (O.signs r₁ act a) (u, 0)
              (u + 1, 0) (c i u)) ∧
          c 0 u * c 1 u = S (stopFrame u.castSucc) (v 0 u.castSucc, 0) (v 1 u.castSucc) *
            S (stopFrame u.succ) (v 0 u.succ, 0) (v 1 u.succ) := by
  have hS := holdsForTurns_exists_areDiscSigns hA hw Ω n₀ (a := a) (x' := x') (m := m)
    (fun i => (l i).1) x hj
  have hL (u : {u : Fin 7 // u = 0 ∨ 5 ≤ u}) := exists_holdsForTurns_leg_mul_eq hE hD hz hF ht hcl
    hshort hwind hv hw hA Ω hLT haL hx ha hx' hm hm1 l x hxl j hj n₀ u.2
  have hL' := holdsForTurns_leg_three_mul_eq hE hD hz hF ht hcl hshort hwind hv hw hA Ω hLT haL hx
    ha hx' hm hm1 l x hxl j hj n₀
  refine ((holdsForTurns_isLegDisc hm hm1 (fun i => (l i).1) x j).and
    (hS.and ((HoldsForTurns.finite_forall hL).and hL'))).mono_of_isTurnWay ?_
  rintro n d H μ B σ η N G R r G₀ Z₀ Z₁ K K' X X' lab ζ₀ - - hK hX ⟨⟨Q, p, hQ⟩, hS, hL, hL'⟩
  intro h act v hl hm' O
  obtain ⟨S, ⟨Z, hZ, h1⟩, h2⟩ := hS hm' Q p hQ O
  choose r₁ hr₁ c hc hc' using fun u => hL u hl hm' Q p hQ O Z S hZ h1
  obtain ⟨r₂, hr₂, c₂, c₃, e, h4, h5, h6⟩ := hL' hl hm' Q p hQ O Z S hZ h1
  obtain ⟨r₀, hr₀, hr0⟩ := ((eventually_all.2 fun u => (eventually_le_nhds (hr₁ u)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  have hv (i : Fin 2) (u : Fin 8) (h0 : u ≠ 0) (h7 : u ≠ 7) :
      v i u = (K i (u, 0), (l i).1.1, (l i).2) := by
    simp only [v, if_neg h0, if_neg h7]
  have hC : ∃ C : Fin 2 → Fin 7 → ℤˣ, (∀ i, C i 2 = c₂ i) ∧ (∀ i, C i 3 = c₃ i) ∧
      ∀ i u hu, C i u = c ⟨u, hu⟩ i := by
    refine ⟨fun i u => if u = 2 then c₂ i else if u = 3 then c₃ i else if hu : u = 0 ∨ 5 ≤ u then
      c ⟨u, hu⟩ i else 1, fun i => if_pos rfl, fun i => ?_, fun i u hu => ?_⟩
    · beta_reduce
      rw [if_neg (by decide), if_pos rfl]
    · have h10 : u ≠ 2 ∧ u ≠ 3 := by
        clear * - hu
        revert u
        decide
      beta_reduce
      rw [if_neg h10.1, if_neg h10.2, dif_pos hu]
  obtain ⟨C, hC, hC', hC''⟩ := hC
  have hS' : ∃ S' : Fin 3 → StopEnd E × ℤ → StopEnd E → ℤˣ, (∀ k ≠ 2, S' k = S k) ∧
      ∀ q q', S' 2 q q' = e :=
    ⟨fun k => if k = 2 then fun _ _ => e else S k, fun _ hk => if_neg hk, fun _ _ => rfl⟩
  obtain ⟨S', h7, h8⟩ := hS'
  refine ⟨S', fun u h3 hu => ?_, min r₀ r₂, lt_min hr0 hr₂, C, fun u hu hu' => ?_⟩
  · have hf (i) : (X i).frame (u, 0) = (Q i).frame (p (stopFrame u)) := by
      obtain ⟨-, h9, Θ, h4⟩ := hK i
      have h5 (v : ℝ) (hv : v = 0 ∨ 4 ≤ v) :
          (fun k y => -(K i (v, 0)).frame k y) = (Q i).frame (p 0) := by
        have h6 : (K i (v, 0)).frame = (Z₁ i).frame := by
          obtain rfl | hv := hv
          exacts [(h4.isCopyWay.start 0).1, h4.isCopyWay.frame_slide' v hv]
        rw [h6, h9.frame_eq]
        exact funext₂ fun k y => (hQ.frame_eq i k y).symm
      have h6 : (Q i).frame (p 1) = fun l y => -(K i (1, 0)).frame l y := by
        obtain ⟨γ, ψ, -, -, -, -, h7, -, h8, h9⟩ := hQ.exists_way 0
        refine (congrArg _ h8.symm).trans ((h9 _ _).trans ?_)
        rw [h7]
        norm_num
      rw [((hX i).1.eq _).1]
      fin_cases u
      · exact h5 _ (.inl (by norm_num))
      · refine Eq.trans ?_ h6.symm
        simp
      · refine Eq.trans ?_ h6.symm
        simp [h4.isCopyWay.frame_slide 2 (by norm_num)]
      · exact absurd rfl h3
      · exact h5 _ (.inr (by norm_num))
      · exact h5 _ (.inr (by norm_num))
      · exact h5 _ (.inr (by norm_num))
      · exact absurd rfl hu
    rw [h7 _ (by clear * - h3; revert u; decide)]
    exact (h2 (stopFrame u)).congr (hf 0) (hf 1) ((hX 0).1.direction_eq.trans
      (hQ.direction_eq 0).symm) ((hX 1).1.direction_eq.trans (hQ.direction_eq 1).symm)
  · obtain rfl | rfl | hu₀ : u = 2 ∨ u = 3 ∨ (u = 0 ∨ 5 ≤ u) := by
      revert hu hu'
      clear_value v act
      clear * -
      revert u
      decide
    · refine ⟨fun i => ?_, ?_⟩
      · rw [if_neg (by decide), hC]
        convert (h4 i).1.of_signs_le (min_le_right r₀ r₂) using 2 <;> norm_num
      · rw [hC, hC, h5]
        refine congrArg₂ (· * ·) ?_ (h8 _ _).symm
        refine Eq.trans ?_ (congrFun₂ (h7 1 (by decide)) (v 0 2, 0) (v 1 2)).symm
        rw [hv 0 2 (by decide) (by decide), hv 1 2 (by decide) (by decide)]
        norm_num
    · refine ⟨fun i => ?_, ?_⟩
      · rw [if_neg (by decide), hC']
        convert (h4 i).2.of_signs_le (min_le_right r₀ r₂) using 2 <;> norm_num
      · rw [hC', hC', h6]
        refine congrArg₂ (· * ·) (h8 _ _).symm ?_
        refine Eq.trans ?_ (congrFun₂ (h7 0 (by decide)) (v 0 4, 0) (v 1 4)).symm
        rw [hv 0 4 (by decide) (by decide), hv 1 4 (by decide) (by decide)]
        norm_num
    · rw [hC'' _ _ hu₀, hC'' _ _ hu₀]
      refine ⟨fun i => ?_, ?_⟩
      · have h3 := hc ⟨u, hu₀⟩ i
        rw [hC'' _ _ hu₀]
        split_ifs with h4
        · rw [if_pos h4] at h3
          exact h3.of_signs_le ((min_le_left _ _).trans (hr₀ _))
        · rw [if_neg h4] at h3
          exact h3.of_signs_le ((min_le_left _ _).trans (hr₀ _))
      · have h11 : stopFrame u.castSucc ≠ 2 ∧ stopFrame u.succ ≠ 2 := by
          clear * - hu₀
          revert u
          decide
        rw [h7 _ h11.1, h7 _ h11.2]
        exact hc' ⟨u, hu₀⟩

end SeibergWitten.HeegaardPlug
