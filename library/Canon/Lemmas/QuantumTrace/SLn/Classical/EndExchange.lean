/-
The exchange of two consecutive ends of separated upward arcs.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.PairWindow
import Canon.Lemmas.Skein.SLnCut.ParallelExchange
import Canon.Lemmas.Skein.SLnCut.MixedExchange
import Canon.Lemmas.Skein.SLnCut.PlugCongr
import Canon.Lemmas.QuantumTrace.SLn.Classical.VerticalArcsValue
import Canon.Lemmas.QuantumTrace.Lead.HalfDiscExchange
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# The exchange of two consecutive ends of separated upward arcs

Let two ends of separated upward arcs follow each other on a wall and let them be two points of a
chart at the wall.  The arcs are the webs of level legs plugged at the two ends, so their class
is unchanged by the exchange of the two heights when that of the level legs is.  At `v = 1` this
holds for two legs of either directions, and in disjoint triangles any two ends on a wall have
such a chart.

## Main results

* `Skein.RiseArcs.mk_riseWeb_exchange_of_window`: from the level legs to the arcs.
* `Skein.RiseArcs.mk_plug_level_swap`: two legs at `v = 1`.
* `Skein.hasEndExchange_isTransverseArc`: the exchange of ends in disjoint triangles at `q = 1`.
-/

open scoped Manifold ContDiff Topology
open Set Real

noncomputable section

namespace Skein

namespace RiseArcs

open WebPicture WallTangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {m n : ℕ}
  {R : Type*} [CommRing R] {v : Rˣ}
  {γ : Fin m → ℝ → S} {η η' : Fin m → ℝ → ℝ} {above : Fin m → Fin m → Prop}
  {loc : Fin 2 → Fin m × Bool} {ψ : EuclideanHalfSpace 2 → S} {κ : Fin 2 → ℝ} {M : ℝ}

/-- **The exchange of the arcs from the exchange of the level legs.** -/
theorem mk_riseWeb_exchange_of_window (hP : IsPairWindow o γ loc ψ κ) (hγ : IsArcs (𝓡∂ 2) γ)
    (hs : IsSeparated (𝓡∂ 2) γ η above) (hs' : IsSeparated (𝓡∂ 2) γ η' above)
    (hwidth : ∀ i, |endHeight η (loc i) - M| ≤ 3)
    (hout : ∀ p, (∀ i, loc i ≠ p) → endWall (𝓡∂ 2) γ p = endWall (𝓡∂ 2) γ (loc 0) →
      3 < |endHeight η p - M|)
    (hwall : ∀ i, endWall (𝓡∂ 2) γ (loc i) = endWall (𝓡∂ 2) γ (loc 0))
    (hord : ∀ p q, endWall (𝓡∂ 2) γ p = endWall (𝓡∂ 2) γ q →
      (endHeight η p < endHeight η q ↔
        endHeight η' (Equiv.swap (loc 0) (loc 1) p) < endHeight η' (Equiv.swap (loc 0) (loc 1) q)))
    (hplug : ∀ (nC nE : ℕ) (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (f : ℝ → ℝ)
      (l : Fin 2 → Fin nE × Bool) (δ : Fin 2 → ℝ) (hB : IsBase o ψ f n c e l δ pairLine)
      (s : Fin nE → Bool → Fin n) (h : Fin 2 → ℝ) (st : Fin 2 → Fin n),
      (∀ i, (l i).2 = (loc i).2) → (∀ i, |h i| ≤ 3) → Function.Injective h →
      ∀ (hT : IsTangle (fun i => (l i).2) pairLine
          (levelTangle (fun i => (l i).2) pairLine pairLine h st))
        (hT' : IsTangle (fun i => (l i).2) pairLine
          (levelTangle (fun i => (l i).2) pairLine pairLine (h ∘ Equiv.swap 0 1) st)),
      StatedSLnSkein.mk o R v (hB.plug s hT) = StatedSLnSkein.mk o R v (hB.plug s hT'))
    (s : Fin m → Bool → Fin n) :
    StatedSLnSkein.mk o R v (riseWeb hγ hs s) = StatedSLnSkein.mk o R v (riseWeb hγ hs' s) := by
  set h₀ : Fin 2 → ℝ := fun i => endHeight η (loc i) - M with hh₀
  have hinj : Function.Injective h₀ := fun i i' e => by
    by_contra hne
    exact hs.end_ne _ _ (hP.injective.ne hne) ((hwall i).trans (hwall i').symm)
      (sub_left_injective e)
  have hinj' : Function.Injective (h₀ ∘ Equiv.swap 0 1) := hinj.comp (Equiv.injective _)
  have hh' : ∀ i, |(h₀ ∘ Equiv.swap 0 1) i| ≤ 3 := fun i => hwidth _
  set σ := Equiv.swap (loc 0) (loc 1)
  have hσ : ∀ i, σ (loc i) = loc (Equiv.swap 0 1 i) := fun i => by
    fin_cases i <;> simp [σ]
  have hσ' : ∀ p, (∀ i, loc i ≠ p) → σ p = p := fun p hp =>
    Equiv.swap_apply_of_ne_of_ne (hp 0).symm (hp 1).symm
  have hσw : ∀ p, endWall (𝓡∂ 2) γ (σ p) = endWall (𝓡∂ 2) γ p := fun p => by
    by_cases hp : ∃ i, loc i = p
    · obtain ⟨i, rfl⟩ := hp
      rw [hσ]
      exact (hwall _).trans (hwall i).symm
    · simp only [not_exists] at hp
      rw [hσ' p hp]
  -- the heights at the ends
  have hend : ∀ (h : Fin 2 → ℝ) p,
      (∀ i, loc i = p → windowHeight (endHeight η) loc κ M h p.1 (endTime p.2) = M + h i) ∧
      ((∀ i, loc i ≠ p) →
        windowHeight (endHeight η) loc κ M h p.1 (endTime p.2) = endHeight η p) :=
    fun h p => ⟨fun i hi => hi ▸ hP.windowHeight_endTime i,
      fun hp => hP.windowHeight_endTime_of_ne hp⟩
  have he₀ : ∀ p, windowHeight (endHeight η) loc κ M h₀ p.1 (endTime p.2) = endHeight η p := by
    intro p
    by_cases hp : ∃ i, loc i = p
    · obtain ⟨i, rfl⟩ := hp
      rw [(hend h₀ _).1 i rfl, hh₀, add_sub_cancel]
    · exact (hend h₀ p).2 (not_exists.1 hp)
  have he₁ : ∀ p, windowHeight (endHeight η) loc κ M (h₀ ∘ Equiv.swap 0 1) p.1 (endTime p.2) =
      endHeight η (σ p) := by
    intro p
    by_cases hp : ∃ i, loc i = p
    · obtain ⟨i, rfl⟩ := hp
      rw [(hend _ _).1 i rfl, hσ, Function.comp_apply, hh₀, add_sub_cancel]
    · rw [(hend _ p).2 (not_exists.1 hp), hσ' p (not_exists.1 hp)]
  -- the base and the plugged webs
  have hA₀ := hP.isApart hs hwidth hout hwall hwidth hinj
  have hA₁ := hP.isApart hs hwidth hout hwall hh' hinj'
  have hB := hP.isBase (n := n) hγ hs hwidth hout hwall hwidth hinj
  set st : Fin 2 → Fin n := fun i => s (loc i).1 (loc i).2
  have hT : ∀ h : Fin 2 → ℝ, (∀ i, |h i| ≤ 3) → Function.Injective h →
      IsTangle (fun i => (loc i).2) pairLine
        (levelTangle (fun i => (loc i).2) pairLine pairLine h st) := fun h hh hi =>
    isTangle_level abs_pairLine injective_pairLine abs_pairLine hh hi
  obtain ⟨f₀, v₀, s₀⟩ := hB.plug_eq_of_eqOn (s := s) (hT h₀ hwidth hinj)
    (hP.eqOn_plug hB st) (fun _ => rfl) (fun _ _ => rfl)
  obtain ⟨f₁, v₁, s₁⟩ := hB.plug_eq_of_eqOn (s := s) (hT _ hh' hinj')
    (hP.eqOn_plug hB st) (fun _ => rfl) (fun _ _ => rfl)
  calc StatedSLnSkein.mk o R v (riseWeb hγ hs s)
      = StatedSLnSkein.mk o R v (hB.plug s (hT h₀ hwidth hinj)) :=
        StatedSLnSkein.mk_eq_of_isotopic (isotopic_of_apart hγ hs.isApart hA₀
          (fun p q _ => by rw [he₀, he₀]; rfl) s rfl rfl rfl f₀ v₀ s₀)
    _ = StatedSLnSkein.mk o R v (hB.plug s (hT _ hh' hinj')) :=
        hplug _ _ _ _ _ _ _ hB s h₀ st (fun _ => rfl) hwidth hinj _ _
    _ = StatedSLnSkein.mk o R v (riseWeb hγ hs' s) :=
        StatedSLnSkein.mk_eq_of_isotopic (isotopic_of_apart hγ hA₁ hs'.isApart
          (fun p q hw => by
            rw [he₁, he₁]
            have h' := hord (σ p) (σ q) ((hσw p).trans (hw.trans (hσw q).symm))
            rw [Equiv.swap_apply_self, Equiv.swap_apply_self] at h'
            exact h') s f₁ v₁ s₁ rfl rfl rfl)

/-- At `v = 1` two level legs of one direction may exchange their heights. -/
theorem mk_plug_level_swap_of_side {nC nE : ℕ} {f : ℝ → ℝ}
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {l : Fin 2 → Fin nE × Bool} {δ : Fin 2 → ℝ} (hB : IsBase o ψ f n c e l δ pairLine)
    (hv : v = 1) (s : Fin nE → Bool → Fin n) {h : Fin 2 → ℝ} {st : Fin 2 → Fin n}
    (hside : (l 0).2 = (l 1).2) (hh : ∀ i, |h i| ≤ 3) (hinj : Function.Injective h)
    (hT : IsTangle (fun i => (l i).2) pairLine
      (levelTangle (fun i => (l i).2) pairLine pairLine h st))
    (hT' : IsTangle (fun i => (l i).2) pairLine
      (levelTangle (fun i => (l i).2) pairLine pairLine (h ∘ Equiv.swap 0 1) st)) :
    StatedSLnSkein.mk o R v (hB.plug s hT) = StatedSLnSkein.mk o R v (hB.plug s hT') := by
  subst hv
  have hcons : ∀ k : Fin 2, k ≠ 0 → k ≠ 1 → False := fun k => by fin_cases k <;> simp
  have hij : pairLine 0 < pairLine 1 := by norm_num [pairLine]
  have hT'' : IsTangle (fun i => (l i).2) pairLine (levelTangle (fun i => (l i).2) pairLine
      pairLine (h ∘ Equiv.swap 0 1) (st ∘ Equiv.swap 0 1)) :=
    isTangle_level abs_pairLine injective_pairLine abs_pairLine (fun i => hh _)
      (hinj.comp (Equiv.injective _))
  rcases lt_or_gt_of_ne (hinj.ne (show (0 : Fin 2) ≠ 1 by decide)) with hlt | hlt
  · refine (hB.mk_plug_level_neg (R := R) (v := 1) s abs_pairLine injective_pairLine abs_pairLine
      hh hinj hij hside hlt (fun k h0 h1 => (hcons k h0 h1).elim) hT hT'' hT').trans ?_
    simp [SLnSkein.negStay, SLnSkein.negSwap, SLnSkein.qParam]
  · refine (hB.mk_plug_level_pos (R := R) (v := 1) s abs_pairLine injective_pairLine abs_pairLine
      hh hinj hij hside hlt (fun k h0 h1 => (hcons k h0 h1).elim) hT hT'' hT').trans ?_
    simp [SLnSkein.posStay, SLnSkein.posSwap, SLnSkein.qParam]

/-- At `v = 1` two level legs of opposite directions may exchange their heights. -/
theorem mk_plug_level_swap_of_side_ne {nC nE : ℕ} {f : ℝ → ℝ}
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {l : Fin 2 → Fin nE × Bool} {δ : Fin 2 → ℝ} (hB : IsBase o ψ f n c e l δ pairLine)
    (hv : v = 1) (s : Fin nE → Bool → Fin n) {h : Fin 2 → ℝ} {st : Fin 2 → Fin n}
    (hside : (l 0).2 ≠ (l 1).2) (hh : ∀ i, |h i| ≤ 3) (hlt : h 1 < h 0)
    (hT : IsTangle (fun i => (l i).2) pairLine
      (levelTangle (fun i => (l i).2) pairLine pairLine h st))
    (hT' : IsTangle (fun i => (l i).2) pairLine
      (levelTangle (fun i => (l i).2) pairLine pairLine (h ∘ Equiv.swap 0 1) st)) :
    StatedSLnSkein.mk o R v (hB.plug s hT) = StatedSLnSkein.mk o R v (hB.plug s hT') := by
  subst hv
  have hinj : Function.Injective h := fun i j e => by
    fin_cases i <;> fin_cases j <;> simp_all
  refine (hB.mk_plug_level_mixed (R := R) (v := 1) s (i := 0) (j := 1)
    (fun x => by fin_cases x <;> norm_num [pairLine]) abs_pairLine hh (by norm_num [pairLine])
    hside hlt hT fun g => isTangle_level abs_pairLine injective_pairLine abs_pairLine
      (fun i => hh _) (hinj.comp (Equiv.injective _))).trans ?_
  simp [SLnSkein.negStay, SLnSkein.negSwap, SLnSkein.qParam]

/-- **At `v = 1` two level legs at a wall may exchange their heights.** -/
theorem mk_plug_level_swap {nC nE : ℕ} {f : ℝ → ℝ}
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {l : Fin 2 → Fin nE × Bool} {δ : Fin 2 → ℝ} (hB : IsBase o ψ f n c e l δ pairLine)
    (hv : v = 1) (s : Fin nE → Bool → Fin n) {h : Fin 2 → ℝ} {st : Fin 2 → Fin n}
    (hh : ∀ i, |h i| ≤ 3) (hinj : Function.Injective h)
    (hT : IsTangle (fun i => (l i).2) pairLine
      (levelTangle (fun i => (l i).2) pairLine pairLine h st))
    (hT' : IsTangle (fun i => (l i).2) pairLine
      (levelTangle (fun i => (l i).2) pairLine pairLine (h ∘ Equiv.swap 0 1) st)) :
    StatedSLnSkein.mk o R v (hB.plug s hT) = StatedSLnSkein.mk o R v (hB.plug s hT') := by
  by_cases hside : (l 0).2 = (l 1).2
  · exact mk_plug_level_swap_of_side hB hv s hside hh hinj hT hT'
  rcases lt_or_gt_of_ne (hinj.ne (show (0 : Fin 2) ≠ 1 by decide)) with hlt | hlt
  · have hs : (h ∘ Equiv.swap (0 : Fin 2) 1) ∘ Equiv.swap (0 : Fin 2) 1 = h := by
      funext i
      simp
    have hT'' : IsTangle (fun i => (l i).2) pairLine (levelTangle (fun i => (l i).2) pairLine
        pairLine ((h ∘ Equiv.swap (0 : Fin 2) 1) ∘ Equiv.swap (0 : Fin 2) 1) st) := by rwa [hs]
    have hcongr : ∀ (g : Fin 2 → ℝ) (hg : IsTangle (fun i => (l i).2) pairLine
        (levelTangle (fun i => (l i).2) pairLine pairLine g st)), g = h →
        StatedSLnSkein.mk o R v (hB.plug s hg) = StatedSLnSkein.mk o R v (hB.plug s hT) := by
      rintro g hg rfl
      rfl
    exact ((mk_plug_level_swap_of_side_ne hB hv s hside (fun i => hh _) (by simpa using hlt)
      hT' hT'').trans (hcongr _ hT'' hs)).symm
  · exact mk_plug_level_swap_of_side_ne hB hv s hside hh hlt hT hT'

/-- **The exchange of two consecutive ends in a chart at the wall**, at `v = 1`. -/
theorem mk_riseWeb_exchange_of_halfDisc [T2Space S] (hv : v = 1) {ψ₀ : EuclideanHalfSpace 2 → S}
    (hψ₀ : IsOrientedHalfDisc o ψ₀) (hγ : IsArcs (𝓡∂ 2) γ) (hs : IsSeparated (𝓡∂ 2) γ η above)
    (hs' : IsSeparated (𝓡∂ 2) γ η' above) {a c : Fin m × Bool}
    (hex : IsEndExchange (𝓡∂ 2) γ η η' a c) {a' c' : Fin m × Bool}
    (hac : a' = a ∧ c' = c ∨ a' = c ∧ c' = a)
    (ha : γ a'.1 (endTime a'.2) = ψ₀ (halfPlanePt 0 (-1)))
    (hc : γ c'.1 (endTime c'.2) = ψ₀ (halfPlanePt 0 1))
    (hta : IsTransverseEnd (γ a'.1) (endTime a'.2)) (htc : IsTransverseEnd (γ c'.1) (endTime c'.2))
    (s : Fin m → Bool → Fin n) :
    StatedSLnSkein.mk o R v (riseWeb hγ hs s) = StatedSLnSkein.mk o R v (riseWeb hγ hs' s) := by
  obtain ⟨hwall, -, hlt, hcons, hord⟩ := hex
  obtain ⟨ψ, κ, hP⟩ := exists_isPairWindow hψ₀ hγ ha hc hta htc
  set k : ℝ := 6 / (endHeight η c - endHeight η a) with hk
  have hk0 : 0 < k := div_pos (by norm_num) (sub_pos.2 hlt)
  set η₁ : Fin m → ℝ → ℝ := fun j t => k * η j t
  have hend : ∀ p, endHeight η₁ p = k * endHeight η p := fun p => rfl
  have hiff : ∀ p q, endHeight η p < endHeight η q ↔ endHeight η₁ p < endHeight η₁ q :=
    fun p q => by rw [hend, hend]; exact (mul_lt_mul_iff_right₀ hk0).symm
  have h₁ : IsSeparated (𝓡∂ 2) γ η₁ above :=
    ⟨fun j => contDiffOn_const.mul (hs.contDiffOn j), hs.above_or_above,
      fun j j' h t ht t' ht' => mul_lt_mul_of_pos_left (hs.lt_of_above j j' h t ht t' ht') hk0,
      fun p q hpq hw e => hs.end_ne p q hpq hw (mul_left_cancel₀ hk0.ne' e)⟩
  rw [StatedSLnSkein.mk_eq_of_isotopic (isotopic_riseWeb hγ hs h₁ (fun p q _ => hiff p q) s)]
  set M : ℝ := k * ((endHeight η a + endHeight η c) / 2) with hM
  have hd : k * (endHeight η c - endHeight η a) = 6 :=
    div_mul_cancel₀ _ (sub_pos.2 hlt).ne'
  have hwidth : ∀ p, p = a ∨ p = c → |endHeight η₁ p - M| ≤ 3 := by
    rintro p (rfl | rfl) <;> rw [hend, hM, ← mul_sub, abs_le] <;> constructor <;> nlinarith
  have hab : ∀ i, ![a', c'] i = a ∨ ![a', c'] i = c := by
    rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro i <;> fin_cases i <;> simp
  have hwl : ∀ i, endWall (𝓡∂ 2) γ (![a', c'] i) = endWall (𝓡∂ 2) γ a := fun i => by
    rcases hab i with e | e <;> rw [e]
    exact hwall.symm
  have hsw : Equiv.swap a' c' = Equiv.swap a c := by
    rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, Equiv.swap_comm _ _]
  refine mk_riseWeb_exchange_of_window (M := M) hP hγ h₁ hs' (fun i => hwidth _ (hab i))
    (fun p hp hw => ?_) (fun i => (hwl i).trans (hwl 0).symm) (fun p q hw => ?_)
    (fun nC nE c e f l δ hB s h st _ hh hi hT hT' => mk_plug_level_swap hB hv s hh hi hT hT') s
  · have hwa : endWall (𝓡∂ 2) γ p = endWall (𝓡∂ 2) γ a := hw.trans (hwl 0)
    have hpa : p ≠ a := fun e => by
      rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hp 0 e.symm, hp 1 e.symm]
    have hpc : p ≠ c := fun e => by
      rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hp 1 e.symm, hp 0 e.symm]
    have hne1 := hs.end_ne p a hpa hwa
    have hne2 := hs.end_ne p c hpc (hwa.trans hwall)
    rcases lt_or_gt_of_ne hne1 with h | h
    · rw [hend, hM, lt_abs]
      right
      have := mul_lt_mul_of_pos_left (show endHeight η p < endHeight η a from h) hk0
      nlinarith
    · rcases lt_or_gt_of_ne hne2 with h' | h'
      · exact absurd ⟨h, h'⟩ (hcons p hwa)
      · rw [hend, hM, lt_abs]
        left
        have := mul_lt_mul_of_pos_left (show endHeight η c < endHeight η p from h') hk0
        nlinarith
  · show endHeight η₁ p < endHeight η₁ q ↔ endHeight η' (Equiv.swap a' c' p) <
      endHeight η' (Equiv.swap a' c' q)
    rw [hsw, ← hiff]
    exact hord p q hw

end RiseArcs

open RiseArcs Surface Surface.IdealTriangulation

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {oD : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*} {n : ℕ}
  {R : Type*} [CommRing R] {τ : IdealTriangulation D F E}

/-- **The exchange of ends in disjoint triangles at `q = 1`**: two consecutive ends of separated
transverse arcs on one wall may exchange their heights. -/
theorem hasEndExchange_isTransverseArc (hτ : τ.IsSmooth (𝓡∂ 2) oD)
    (hsep : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) :
    HasEndExchange n oD R ((1 : Rˣ) ^ n) (IsTransverseArc (D := D)) := by
  intro m γ η η' above hγ h h' a c htr hex s
  have := τ.t2Space
  have hbd : ∀ e, τ.IsBoundaryEdge e := isBoundaryEdge_of_injective hsep
  have hpt : ∀ p : Fin m × Bool, ∃ (g : F) (l : Fin 3) (t : ℝ),
      τ.IsSidePoint g l t (γ p.1 (endTime p.2)) ∧
        endWall (𝓡∂ 2) γ p = τ.edgeSet (τ.side g l) := by
    intro p
    have hb : γ p.1 (endTime p.2) ∈ (𝓡∂ 2).boundary D :=
      (hγ.mem_boundary_iff p.1 _ (endTime_mem _)).2 (by cases p.2 <;> simp [endTime])
    obtain ⟨e, -, g, l, x, rfl, hx, hxe⟩ := mem_boundary_iff.1 hb
    exact ⟨g, l, _, ⟨x, hx, rfl, hxe⟩,
      connectedComponentIn_boundary_eq (hbd _) (hxe ▸ τ.faceMap_mem_edgeSet hx)⟩
  obtain ⟨g, l, ta, hqa, hwa⟩ := hpt a
  obtain ⟨g', l', tc, hqc, hwc⟩ := hpt c
  have hne : γ a.1 (endTime a.2) ≠ γ c.1 (endTime c.2) := hex.2.1
  obtain ⟨rfl, rfl⟩ : g' = g ∧ l' = l := by
    by_contra hgl
    have hd := τ.edgeSet_disjoint (e := τ.side g' l') (e' := τ.side g l) fun e =>
      hgl (Prod.ext_iff.1 (hsep (a₁ := (g', l')) (a₂ := (g, l)) e))
    obtain ⟨x, hx, -, hxe⟩ := hqc
    have hm : γ c.1 (endTime c.2) ∈ τ.edgeSet (τ.side g' l') := hxe ▸ τ.faceMap_mem_edgeSet hx
    rw [← hwa, hex.1, hwc] at hd
    exact Set.disjoint_left.1 hd hm hm
  have htne : ta ≠ tc := by
    rintro rfl
    obtain ⟨x, hx, hx1, hxe⟩ := hqa
    obtain ⟨y, hy, hy1, hye⟩ := hqc
    refine hne ?_
    rw [← hxe, ← hye]
    congr 1
    have key : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
    have hsum : ∀ z : idealTriangle, (z : Fin 3 → ℝ) l' + (z : Fin 3 → ℝ) (l' + 1) +
        (z : Fin 3 → ℝ) (l' + 2) = 1 := fun z => by
      have h1 : ∑ i, (z : Fin 3 → ℝ) i = 1 := z.2.1.2
      rw [Fin.sum_univ_three] at h1
      fin_cases l' <;> simp at h1 ⊢ <;> linarith
    refine Subtype.ext (funext fun i => ?_)
    rcases key l' i with rfl | rfl | rfl
    · linarith [hsum x, hsum y]
    · linarith
    · rw [hx, hy]
  rcases lt_or_gt_of_ne htne with ht | ht
  · obtain ⟨ψ₀, hψ₀, ec, ea⟩ :=
      exists_isOrientedHalfDisc_of_isSidePoint hτ (hbd _) hqc hqa ht
    exact mk_riseWeb_exchange_of_halfDisc (one_pow n) hψ₀ hγ h h' hex (.inr ⟨rfl, rfl⟩) ec ea
      (htr _ _) (htr _ _) s
  · obtain ⟨ψ₀, hψ₀, ea, ec⟩ :=
      exists_isOrientedHalfDisc_of_isSidePoint hτ (hbd _) hqa hqc ht
    exact mk_riseWeb_exchange_of_halfDisc (one_pow n) hψ₀ hγ h h' hex (.inl ⟨rfl, rfl⟩) ea ec
      (htr _ _) (htr _ _) s

end Skein
