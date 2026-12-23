/-
The ends of both copies on the resting legs of a turn.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndsOfLegs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LegFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RestingTurns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StopCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnDiscs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantData

/-!
# The ends on the first and on the last leg of a turn

Two copies of the plug turn about two handles. On the first and on the last leg nothing moves near
the lines of the generators. So the ends of the monopoles are carried along these legs, and they
represent the static ends of both stops.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holdsForTurns_hasLegEnds`
-/

open Filter HeegaardFloer Metric FurtherProofs.MonopoleKnot Set SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}
  {s : Manifold.VectorFieldClass (𝓡 3) Y} {E : AnalyticDiagram o}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}

omit [CompactSpace Y] in
/-- The pairs near a generator are the pairs with its labels, for all degrees. -/
private theorem labelSet_eq {thin : Set (E.Surface × ℝ)}
    {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {m : Y → Fin 3 → ℝ} {ε r a : ℝ}
    {D : SymmetricProductSpace E.Surface (E.genus + 1 - 1) × ℕ → MonopoleFloer.Field Y → ℤ}
    {l : E.spinGenerators s × ℕ} (h : F.action l.1.1.1 + l.2 ≤ a) : F.labelSet m ε r l.1.1.1 l.2 =
      ⋃ d, F.gradedSet m ε r a D (fun x : E.spinGenerators s => x.1.1) ⟨l, d⟩ := by
  ext z
  simp only [mem_iUnion, PlugField.gradedSet, mem_ofPred_eq]
  exact ⟨fun h' => ⟨_, h, h', (neg_neg _).symm⟩, fun ⟨_, _, h, _⟩ => h⟩

/-- **The ends of both copies on the first and on the last leg of a turn.** They are carried along
the leg, and they represent the static ends at both of its stops. -/
theorem exists_holdsForTurns_hasLegEnds [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {or : E.Orientations} {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ} {A : ℕ → Set Y}
    {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
    {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
    (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
    (hz : c.symm 0 = E.basepoint) (hF : IsThinning F) (ht : (F 0).HasTime)
    (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) (hw : 0 < w)
    (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀) (hLT : L ≤ T) {a : ℝ}
    (haL : a < L) {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    (l : Fin 2 → E.spinGenerators s × ℕ)
    (x : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
    (hxl : ∀ i j, P j (x i j) ∈ points (l i).1.1.1)
    (j : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
    (hj : (j 0).isLeft = (j 1).isLeft) (n₀ : ℕ) {u : Fin 7} (hu : u = 0 ∨ u = 6) :
    HoldsForTurns F w A P ν ε δ a x' m (fun i => (l i).1) x j
      fun {n _ _ _ _} σ _ N _ r _ Z₀ Z₁ K _ X X' lab =>
      let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
      let v (i : Fin 2) (u : Fin 8) : StopEnd E :=
        (if u = 0 then Z₁ i else if u = 7 then Z₀ i else K i (u, 0), (l i).1.1, (l i).2)
      (∀ i, act (l i) ≤ a) → (∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) →
        ∀ Q p, N.IsLegDisc m j K Q p → ∀ Z, N.IsStripSize σ Z →
        ∀ {X₁ : Fin 2 → DataPath Y (ℝ × ℝ)} {ψ : ℝ → ℝ} {γ : ℝ → ℂ}
          {ℓ : unitInterval → closedBall (0 : ℂ) 1}, X₁ = (if u = 6 then X' else X) →
        ContDiff ℝ ∞ ψ → (∀ t, ψ t ∈ Icc 0 1) → ψ 0 = 0 → ψ 1 = 1 → ContDiff ℝ ∞ γ →
        (∀ v, γ v ∈ closedBall (0 : ℂ) 1) → (∀ v, (ℓ v : ℂ) = γ v) →
        (∀ i t, (X₁ i).frame (u + ψ t, if u = 6 then 1 else 0) = (Q i).frame (γ t)) →
        ∀ {t t' u₁ u₁' J C f}, (Q 0).AreSignsOver (Q 1) (closedBall 0 1) Z.green t t' u₁ u₁' J C f →
        (∀ z : closedBall (0 : ℂ) 1, ∃ G G' : ExactField (-o), G.form = N.form ∧ G'.form = N.form ∧
          ((Q 0).frame z = fun k y => -G.frame k y) ∧ ((Q 1).frame z = fun k y => -G'.frame k y) ∧
            N.IsExchange σ Z G G' (swapMatrix (j 0) (j 1)) (t z).term (t' z).term (J z) (C z)) →
          N.HasLegEnds Ω n₀ σ m r Z lab l X₁ (fun t => (u + ψ t, if u = 6 then 1 else 0)) (Q 0)
            (Q 1) ℓ t t' J C (fun i => v i u.castSucc) fun i => v i u.succ := by
  refine (exists_holdsWithScale_isEndCurve_stops hE hD hz hF ht hcl hwind hv hw hA Ω hLT haL
    (x' := x') hm hm1 l x hxl j).elim fun k h1 => ?_
  refine (exists_holdsWithScale_isRestingLeg (s := s) hD hz hF hcl hv hwind hm hm1 hw hA Ω k).elim
    fun ε₀ h2 => ?_
  refine ⟨1, one_pos, ε₀, h2.1, fun ζ _ ε₁ hε₁ hfine C _ _ _ _ => ?_⟩
  have h3 := (h1.2.and (HoldsWithScale.finite_forall fun i => h2.2 ε₁ hε₁ hfine (l i).1 (x i)
    (hxl i) (j i))).and ((holdsWithScale_hasLegEnds hF hD hwind hA hw (y := (l 0).1.1) (hxl 0) Ω hm
      hm1 n₀ k).and (hA.holds_exists_partnerStrip hw k h1.1))
  refine h3.mono ?_
  rintro n d H μ B σ η N ⟨⟨⟨hkσ, hstop⟩, hleg⟩, hcore, Z, hZ, hZe, hZk, hZp, hZr, hedge⟩ G G₀ Q₀ hG
    hQm hG₀ hs Z₀ Z₁ K K' hK
  by_cases hact : ∀ i, (F n).action (l i).1.1.1 + (l i).2 ≤ a
  swap
  · exact .of_forall fun r D _ X X' _ h => (hact h).elim
  by_cases hN : ∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]
  swap
  · exact .of_forall fun r D _ X X' _ _ h => (hN h).elim
  have hT (i : Fin 2) : ((l i).2 : ℝ) < T := by
    obtain ⟨n', hn⟩ := hv.exists
    have h1 := PlugField.action_nonneg hn.hasMildZeros (x := (l i).1.1.1) fun h => by
      obtain ⟨k, hk⟩ := mem_iUnion.1
        (mem_circleSet_of_mem_points ⟨(l i).1.1.2.2, (l i).1.1.2.1⟩ h).1
      exact disjoint_left.1 (hD.disjoint_lower k) hk ⟨0, by simp, rfl⟩
    have h2 := hact i
    rw [hF.action_eq] at h1 h2
    linarith
  have hstop := fun i => hstop G G₀ Q₀ hG hQm hs ζ Z₀ Z₁ K K' hK i (hact i)
  choose Θ hΘ using fun i => (hK i).2.2
  have hleg := fun i => hleg i G₀ (Z₀ i) (Z₁ i) Q₀ hG.frame_eq hG.isFieldPath hG.isFitting hQm hs
    (hK i).1 (hK i).2.1 ζ (Θ i) (K i) (K' i) (hΘ i)
  have hlegs := fun i => (hΘ i).legs_eq ((hK i).1.frame_eq.trans (hK i).2.1.frame_eq.symm)
  -- the exchange of the cores
  obtain ⟨R, -, -, hR, hR'⟩ := exists_continuous_swapMatrix (j 0) (j 1)
  have hM : swapMatrix (j 0) (j 1) * (swapMatrix (j 0) (j 1)).transpose = 1 := by
    rw [← hR]
    exact (Matrix.mem_orthogonalGroup_iff _ _).1 (hR' 1).1
  have hM' (i i') (h : swapMatrix (j 0) (j 1) i i' ≠ 0) : i.isLeft = i'.isLeft := by
    rw [← hR] at h
    obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (hR' 1).2 i i' h
    exacts [rfl, hj, hj.symm]
  -- the labels of static ends, and the ends on any leg
  let L (D : Fin 2 → ExactField (-o)) (hD : ∀ i, D i = Z₀ i ∨ D i = Z₁ i ∨
      ∃ t ∈ Icc (1 : ℝ) 2 ∪ Icc 4 6, D i = K i (t, 0)) (i : Fin 2) : N.StripLabel Ω σ n₀ m :=
    ⟨((D i, (l i).1.1, (l i).2), 0), by simp, k n σ, hkσ, _, hstop i (D i) (hD i)⟩
  have key := fun (D : Fin 2 → ℝ → ExactField (-o)) (D₀ D₁ : Fin 2 → ExactField (-o)) hD₀ hD₁
      (h₁ : ∀ i, (D₁ i).frame = (D i 1).frame ∧ (D₁ i).field = (D i 1).field)
      (hN₁ : ∀ i, (D₁ i).frame = N.frame) (B₀ B : Fin 2 → Set Y)
      (hB : ∀ i, (L D₀ hD₀ i).IsRestingLeg ε₁ (D i) (B₀ i) (B i)) (P₀ : Fin 2 → DataPath Y ℝ)
      (hP₀ : ∀ i, (P₀ i).direction = m ∧ ∀ t, (P₀ i).form t = 0 ∧
        (P₀ i).frame t = fun q y => -(D i t).frame q y) =>
    hcore hN Z hZ hZe hZk hZp hZr hedge (L D₀ hD₀) (L D₁ hD₁)
      (fun i => ⟨hstop i _ (hD₀ i), hstop i _ (hD₁ i), rfl, rfl, hN₁ i⟩)
        ((hF.isFine_iff n).2 hfine) (fun i => ⟨hB i, h₁ i⟩) hP₀ hM' hM
  have hm0 (y : Y) : m y ≠ 0 := fun h => by simpa [h] using hm1 y
  rcases hu with rfl | rfl
  · have hD₀ (i : Fin 2) : K i (1, 0) = Z₀ i ∨ K i (1, 0) = Z₁ i ∨
        ∃ t ∈ Icc (1 : ℝ) 2 ∪ Icc 4 6, K i (1, 0) = K i (t, 0) :=
      .inr (.inr ⟨1, .inl ⟨le_rfl, one_le_two⟩, rfl⟩)
    have hD₁ (i : Fin 2) : (Z₁ i).frame = (K i (1 - 1, 0)).frame ∧
        (Z₁ i).field = (K i (1 - 1, 0)).field := by
      rw [sub_self]
      exact ⟨(hlegs i).1.1.symm, (hlegs i).1.2.symm⟩
    choose B₀ B hB using fun i => hleg i (fun t => K i (1 - t, 0)) (.inl rfl)
    choose P₀ hP₀ using fun i => (hΘ i).isVariantFamily.exists_dataPath hm hm0 0
    have hp : ContDiff ℝ ∞ fun t : ℝ => ((1 - t, 0) : ℝ × ℝ) := by fun_prop
    filter_upwards [key (fun i t => K i (1 - t, 0)) (fun i => K i (1, 0)) Z₁ hD₀
      (fun i => .inr (.inl rfl)) hD₁ (fun i => (hK i).2.1.frame_eq) B₀ B
      (fun i => hB i (L (fun i => K i (1, 0)) hD₀ i) rfl (by simp [L]) (by simp [L]) rfl (hT i)
        (hstop i _ (hD₀ i))) (fun i => (P₀ i).comp hp) (fun i => ⟨(hP₀ i).2.1, fun t =>
          ⟨((hP₀ i).2.2 _).trans (zero_smul ℝ _), (hP₀ i).1 _⟩⟩)] with r hr D _ X X' hX e v _ _ Q p
        hQ Z' hZ' X₁ ψ γ ℓ hX₁ hψ hψI hψ0 hψ1 hγ hγ1 hℓ hfr t t' u₁ u₁' J C f hsig hexch
    have hX₁ : X₁ = X := hX₁
    subst hX₁
    have hway (v : ℝ) : (((0 : Fin 7) + ψ v, if (0 : Fin 7) = 6 then 1 else 0) : ℝ × ℝ) =
        (1 - (1 - ψ v), 0) := by simp
    have hQ₀ (i : Fin 2) (v : ℝ) :
        (Q i).frame (γ v) = fun q y => -(K i (1 - (1 - ψ v), 0)).frame q y := by
      rw [← hfr, hway]
      exact ((hX i).1.eq _).1
    have h4 := (hr X₁ (fun t => (1 - t, 0))
      ((F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1) l hp
      (fun i => ⟨(hX i).1.direction_eq, labelSet_eq (hact i), fun t => ((hX i).1.eq _).1,
        fun t _ => ((hX i).1.eq _).2⟩) Q γ (fun v => 1 - ψ v) ℓ
          (fun i => ⟨hQ.direction_eq i, hQ.form_eq i, hQ₀ i⟩) hγ (contDiff_const.sub hψ)
            (fun v => ⟨by linarith [(hψI v).2], by linarith [(hψI v).1]⟩) hγ1 hℓ Z' hZ' hsig
              hexch).2 (by simp [hψ0]) (by simp [hψ1])
    have h5 (i : Fin 2) : v i (Fin.castSucc 0) = (Z₁ i, (l i).1.1, (l i).2) := by simp [v]
    have h6 (i : Fin 2) : v i (Fin.succ 0) = (K i (1, 0), (l i).1.1, (l i).2) := by simp [v]
    simp only [hway, h5, h6]
    exact h4
  · have hD₀ (i : Fin 2) : K i (6, 0) = Z₀ i ∨ K i (6, 0) = Z₁ i ∨
        ∃ t ∈ Icc (1 : ℝ) 2 ∪ Icc 4 6, K i (6, 0) = K i (t, 0) :=
      .inr (.inr ⟨6, .inr ⟨by norm_num, le_rfl⟩, rfl⟩)
    have h6 (i : Fin 2) : (K i (6, 0)).frame = (K' i (6 + 0, 1)).frame ∧
        (K i (6, 0)).field = (K' i (6 + 0, 1)).field := by
      rw [add_zero]
      exact ⟨(hlegs i).2.1.1.symm, (hlegs i).2.1.2.symm⟩
    have hD₁ (i : Fin 2) : (Z₀ i).frame = (K' i (6 + 1, 1)).frame ∧
        (Z₀ i).field = (K' i (6 + 1, 1)).field := by
      rw [show (6 + 1 : ℝ) = 7 by norm_num]
      exact ⟨(hlegs i).2.2.1.symm, (hlegs i).2.2.2.symm⟩
    choose B₀ B hB using fun i => hleg i (fun t => K' i (6 + t, 1)) (.inr (.inr rfl))
    choose P₀ hP₀ using fun i => (hΘ i).isVariantFamily_straight.exists_dataPath hm hm0 0
    have hp : ContDiff ℝ ∞ fun t : ℝ => ((6 + t, 1) : ℝ × ℝ) := by fun_prop
    filter_upwards [key (fun i t => K' i (6 + t, 1)) (fun i => K i (6, 0)) Z₀ hD₀
      (fun i => .inl rfl) hD₁ (fun i => (hK i).1.frame_eq) B₀ B
      (fun i => hB i (L (fun i => K i (6, 0)) hD₀ i) rfl (h6 i).1 (h6 i).2 rfl (hT i)
        (hstop i _ (hD₀ i))) (fun i => (P₀ i).comp hp) (fun i => ⟨(hP₀ i).2.1, fun t =>
          ⟨((hP₀ i).2.2 _).trans (zero_smul ℝ _), (hP₀ i).1 _⟩⟩)] with r hr D _ X X' hX e v _ _ Q p
        hQ Z' hZ' X₁ ψ γ ℓ hX₁ hψ hψI hψ0 hψ1 hγ hγ1 hℓ hfr t t' u₁ u₁' J C f hsig hexch
    have hX₁ : X₁ = X' := hX₁
    subst hX₁
    have hway (v : ℝ) : (((6 : Fin 7) + ψ v, if (6 : Fin 7) = 6 then 1 else 0) : ℝ × ℝ) =
        (6 + ψ v, 1) := by simp
    have hQ₀ (i : Fin 2) (v : ℝ) :
        (Q i).frame (γ v) = fun q y => -(K' i (6 + ψ v, 1)).frame q y := by
      rw [← hfr, hway]
      exact ((hX i).2.eq _).1
    have h4 := (hr X₁ (fun t => (6 + t, 1))
      ((F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1) l hp
      (fun i => ⟨(hX i).2.direction_eq, labelSet_eq (hact i), fun t => ((hX i).2.eq _).1,
        fun t _ => ((hX i).2.eq _).2⟩) Q γ ψ ℓ (fun i => ⟨hQ.direction_eq i, hQ.form_eq i, hQ₀ i⟩)
          hγ hψ hψI hγ1 hℓ Z' hZ' hsig hexch).1 hψ0 hψ1
    have h5 (i : Fin 2) : v i (Fin.castSucc 6) = (K i (6, 0), (l i).1.1, (l i).2) := by simp [v]
    have h7 (i : Fin 2) : v i (Fin.succ 6) = (Z₀ i, (l i).1.1, (l i).2) := by simp [v]
    simp only [h5, h7]
    exact h4

end SeibergWitten.HeegaardPlug
