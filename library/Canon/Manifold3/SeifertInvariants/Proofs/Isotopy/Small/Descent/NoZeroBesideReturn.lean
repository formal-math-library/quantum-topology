/-
No piece of winding zero beside a return in the other part.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.FreeLevels
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.PartsHom
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.ReturnClasses
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TwistWordLength
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.IndexTwoWaves
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.NoZeroPiece
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Twin

/-!
# No piece of winding zero beside a return

Where two waves take both levels of a part of multiplicity two and a passage of the other part
comes back to its side, a piece of winding zero makes the twisted circle shorter in the group of
the part tori than its pieces allow for a least dividing circle.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_twisted_word`: the short word of the twisted circle.
* `Manifold3.SeifertIsotopy.LevelBlocks.winding_ne_zero_beside_return`: no piece of winding zero.
-/

open Set Function Topology MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelBlocks

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {L A A' D F E E' : Set M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- A loop of the level read from another point has a conjugate value. -/
theorem isConj_value_shift {H : Type*} [Group H] {Ψ : ∀ a b : L, Path a b → H}
    (hΨ : VanKampen.IsCocycleOn univ Ψ) (e : C(ℝ, L)) (hper : Periodic e 1) (x : ℝ) :
    IsConj (Ψ _ _ ((Path.segment (0 : ℝ) 1).map e.continuous))
      (Ψ _ _ ((Path.segment x (x + 1)).map e.continuous)) := by
  set c : C(ℝ, L) := e.comp ⟨fun t => x + t, by fun_prop⟩
  rw [VanKampen.congr_of_forall_eq Ψ ((Path.segment x (x + 1)).map e.continuous)
    ((Path.segment (0 : ℝ) 1).map c.continuous) fun r => by
      simp [c, AffineMap.lineMap_apply_module]; congr 1; ring]
  exact (hΨ.isConj_of_loopHomotopic
    ⟨fun q : ℝ × ℝ => e ((1 - q.1) * x + q.2), by fun_prop, fun t => by simp [c],
      fun t => by simp, fun u t => by simp only; rw [← add_assoc]; exact hper _⟩).symm

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] in
/-- **The short word of the twisted circle.** The value of the twisted circle under the cocycle of
the part tori is a product of two letters fewer than the crossings with the dividing circle. -/
theorem exists_twisted_word {α β : Fin 3 → ℤ} {Φ : LevelFrame L A A' D F α β} {γ : C(ℝ, L)}
    (hT : Φ.IsTautCircle γ) {Ψ₀ : ∀ a b : L, Path a b → PartsGroup}
    (hΨ₀ : VanKampen.IsCocycleOn univ Ψ₀) {h : C(L, L)} {c : L → PartsGroup} {i j : Fin 3}
    {Q R : Subgroup PartsGroup} (hQ : ∀ x ∈ Q, ∃ v, x = partLetter i v)
    (hR : ∀ x ∈ R, ∃ v, x = partLetter j v) {T : TwistTable Q R} {k d : ℤ}
    (hread : Φ.IsTwistReading T k d fun a b p => c a * Ψ₀ _ _ (p.map h.continuous) * (c b)⁻¹)
    {σ : Bool} {h₀ h₁ hs t : ℝ} {n : ℕ} {ν : ℕ → ℝ}
    (hP : Φ.IsCutPair γ k d h₀ h₁ hs (ν 0) t (ν 1)) (hν : Φ.IsCutTimes γ n ν)
    (hret : Φ.HasSideReturn γ (k - 1) σ)
    (hfree : ∀ high : Bool, Φ.HasFreeLevel γ k σ (if high then d else d - 1))
    (hd : HasLevel (Φ.crossingEnds γ k) d) (hd' : HasLevel (Φ.crossingEnds γ k) (d - 1))
    (hpair : Φ.IsPiece (fun x => (γ x : M)) (stripPart k) (ν 0) (ν 1)) :
    ∃ w : List (Fin 3 × (ℤ × ℤ)), w.length ≤ max (n - 2) 1 ∧
      IsConj (Ψ₀ _ _ ((Path.segment (0 : ℝ) 1).map (h.comp γ).continuous))
        (w.map fun l => partLetter l.1 l.2).prod := by
  obtain ⟨w, hlen, hmem, hconj⟩ := hP.exists_short_word hT hν hret hfree hread hd hd' hpair
  have hlet : ∀ x : {x // x ∈ w}, ∃ l : Fin 3 × (ℤ × ℤ), x.1 = partLetter l.1 l.2 := fun x => by
    rcases hmem x.1 x.2 with hx | hx
    · exact (hQ _ hx).elim fun v hv => ⟨(i, v), hv⟩
    · exact (hR _ hx).elim fun v hv => ⟨(j, v), hv⟩
  choose l hl using hlet
  refine ⟨w.attach.map l, by simpa using hlen, ?_⟩
  have hw : ((w.attach.map l).map fun l => partLetter l.1 l.2) = w := by
    rw [List.map_map]
    exact (List.map_congr_left fun x _ => (hl x).symm).trans w.attach_map_subtype_val
  rw [hw]
  have hper : Periodic (h.comp γ) 1 := fun x => congrArg h (hT.isCrossingCircle.periodic x)
  refine (isConj_value_shift hΨ₀ (h.comp γ) hper (ν 0)).trans (IsConj.trans ?_ hconj)
  refine isConj_iff.2 ⟨c (γ (ν 0)), ?_⟩
  rw [congrArg c (hT.isCrossingCircle.periodic (ν 0))]
  rfl

/-- **No piece of winding zero beside a return.** Where two waves keep neither level of a part of
multiplicity two, one of them thin in it, and a passage of the other part comes back between gaps,
the twist of the part would give the circle a word too short for its crossings. -/
theorem winding_ne_zero_beside_return (X X₀ : LevelBlocks o L A A') (hX : X.IsReady E E')
    (hcores : X.CoresIn X₀) (hE : IsSideDisc L A E) (hDF : X.IsFramed D F)
    (hleast : ∀ D₁ F₁, X.IsFramed D₁ F₁ → (D ∩ E ∩ L).encard ≤ (D₁ ∩ E ∩ L).encard)
    (hminY : ∀ (Y : LevelBlocks o L A A') (D₂ F₂ : Set M), Y.IsReady E E' → Y.CoresIn X₀ →
      Y.IsFramed D₂ F₂ → (D₂ ∩ E ∩ L).encard = (D ∩ E ∩ L).encard →
      (∀ x : L, (x : M) ∈ F₂ → (x : M) ∈ D₂ → (x : M) ∉ E) →
      (F ∩ E ∩ L).encard ≤ (F₂ ∩ E ∩ L).encard)
    (Φ : LevelFrame L A A' D F X.α X.β) {q r : Fin 3} (hq : q ≠ 0) (hqr : q ≠ r)
    (hβq : X.β q = 2) {e : ℤ} (he : X.α q + 2 * e = -1) {γ : C(ℝ, L)}
    (hfin : (range γ ∩ Subtype.val ⁻¹' F).Finite) {a b a' b' : ℝ} {c c' : ℝ → ℂ}
    (hw : Φ.IsWave E γ a b c) (hw' : Φ.IsWave E γ a' b' c')
    (hcl : latticeClass (c a) = latticeClass 0)
    (hcl' : latticeClass (c' a') = latticeClass (1 / 2 : ℝ))
    (hthin : IsThinIn X.α X.β q c a b ∨ IsThinIn X.α X.β q c' a' b')
    (hlev : ∀ j d, j ≠ 0 → (X.α j + X.β j * d = 1 ∨ X.α j + X.β j * d = -1) →
      ¬IsLevelThrough d j c a b ∧ ¬IsLevelThrough d j c' a' b')
    {j : ℤ} {u w : ℝ} {z : ℝ → ℂ} (hj : stripPart j = r) (hz : Φ.IsPassage γ j u w z)
    (hu : z u ∉ spots) (hv : z w ∉ spots) (hre : (z u).re = (z w).re)
    (htwist : ∀ (G : Fin 3 → M → Circle × Circle),
      (∀ i, i ≠ 0 → ∃ W R, Φ.IsPartMap i W (G i) R) →
      ∀ {Ψ₀ : ∀ a b : L, Path a b → PartsGroup}, VanKampen.IsCocycleOn univ Ψ₀ →
      (∀ i, i ≠ 0 → ∀ {a b : L} (p : Path a b) (v : ℤ × ℤ),
        Φ.HasPartTurns G i p v → Ψ₀ _ _ p = partLetter i v) →
      ∀ k, stripPart k = q → ∃ (g : M ≃ₜ M) (h : C(L, L)) (c : L → PartsGroup)
        (Q R : Subgroup PartsGroup) (T : TwistTable Q R),
        IsSideIsotopy L A A' g ∧ g '' D ∩ L = D ∩ L ∧ (∀ x, g (h x) = x) ∧
        (∀ x ∈ Q, ∃ v, x = partLetter q v) ∧ (∀ x ∈ R, ∃ v, x = partLetter r v) ∧
        Φ.IsTwistReading T k (e + 1) fun a b p => c a * Ψ₀ _ _ (p.map h.continuous) * (c b)⁻¹)
    {W : M → Circle} {G : M → Circle × Circle} {R : M → ℝ} (hM : Φ.IsPartMap q W G R)
    {a₀ b₀ : ℝ} {n : ℤ} (hpiece : Φ.IsPiece (fun t => (γ t : M)) q a₀ b₀)
    (hn : HasWinding W (fun t => (γ t : M)) a₀ b₀ n) : n ≠ 0 := by
  rintro rfl
  have hT := hw.taut
  have hunit : ∀ d, d = e ∨ d = e + 1 → X.α q + X.β q * d = 1 ∨ X.α q + X.β q * d = -1 :=
    fun d hd => by rw [hβq]; omega
  obtain ⟨k, hk⟩ : ∃ k : ℤ, stripPart k = q := by
    fin_cases q
    exacts [absurd rfl hq, ⟨0, rfl⟩, ⟨1, rfl⟩]
  -- the two levels
  obtain ⟨hd, hd'⟩ : HasLevel (Φ.crossingEnds γ k) (e + 1) ∧
      HasLevel (Φ.crossingEnds γ k) (e + 1 - 1) := by
    suffices key : ∀ {a₁ b₁ : ℝ} {c₁ : ℝ → ℂ}, Φ.IsWave E γ a₁ b₁ c₁ →
        IsThinIn X.α X.β q c₁ a₁ b₁ → (∀ d, d = e ∨ d = e + 1 → ¬IsLevelThrough d q c₁ a₁ b₁) →
        HasLevel (Φ.crossingEnds γ k) (e + 1) ∧ HasLevel (Φ.crossingEnds γ k) (e + 1 - 1) by
      rcases hthin with h | h
      exacts [key hw h fun d hd => (hlev q d hq (hunit d hd)).1,
        key hw' h fun d hd => (hlev q d hq (hunit d hd)).2]
    intro a₁ b₁ c₁ h₁ ht hl
    have h := fun d hd => h₁.isReturn.hasLevel_of_not_isLevelThrough hT hM hq hβq he h₁.short.le ht
      hd (hl d hd) hk
    exact ⟨by simpa [show 2 * e + 1 - e = e + 1 by ring] using h e (.inl rfl),
      by simpa [show 2 * e + 1 - (e + 1) = e by ring] using h (e + 1) (.inr rfl)⟩
  obtain ⟨σ, h₀, h₁, hs, t, N, ν, hP, hν, hpair, hret, hfree⟩ :=
    hT.exists_free_cutPair hfin hM hβq (X.blocks.isCoprime q) hk hd hd' hpiece
      (hpiece.le_add_one hw.periodic) hn (hj ▸ Ne.symm hqr) hz hu hv hre hw.isReturn hw'.isReturn
      hw.left_mem hw.right_mem hw'.left_mem hw'.right_mem hcl hcl'
      (fun l hl => hlev q l hq (hunit l (by omega)))
  -- the cocycle of the part tori and the twist
  choose! W' G' R' hM' using fun i (hi : i ≠ (0 : Fin 3)) =>
    (show ∃ W G R, Φ.IsPartMap i W G R from
      let ⟨W, G, R, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩ := Φ.exists_partMap_chart hi
      ⟨W, G, R, ⟨h₁, h₂, h₁₁⟩, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₂⟩)
  obtain ⟨Ψ₀, hΨ₀, hval⟩ := Φ.exists_partsCocycle G' (fun i hi => (hM' i hi).continuousOn)
    fun i hi x hx hxF => ((hM' i hi).eq_one_iff x hx).2 hxF
  have hG : ∀ i, i ≠ 0 → ∃ W R, Φ.IsPartMap i W (G' i) R := fun i hi => ⟨_, _, hM' i hi⟩
  obtain ⟨g, h, c₀, Q, R₀, T, hg, hgD, hgh, hQ, hR, hread⟩ := htwist G' hG hΨ₀ hval k hk
  obtain ⟨l, hlen, hconj⟩ :=
    exists_twisted_word hT hΨ₀ hQ hR hread hP hν hret hfree hd hd' hpair
  exact X.false_of_short_word X₀ hX hcores hE hDF hleast hminY Φ hG hΨ₀ hval hg hgD
    hT.isCrossingCircle.periodic hT.isCrossingCircle.injOn hw.range_eq hν (e := h.comp γ)
    (fun t => hgh (γ t)) hlen hconj

end Manifold3.SeifertIsotopy.LevelBlocks

end
