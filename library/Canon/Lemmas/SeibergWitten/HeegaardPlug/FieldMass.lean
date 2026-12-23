/-
The mass of exact lines that follow a disc, at all times.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OfficialPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageMeans
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceBounds

/-!
# The mass of lines that follow a disc

The field of a plug may move in a closed set `A` behind the pages. Exact lines of large multiples of
this field that follow a disc are near generators at early and late times. So their mass off the set
`A` is bounded at all times, and they are sequences of solutions for one field.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.inner`: the points on the pages, outside the plug and near
  the short orbit.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.FollowDisc.exists_forall_mass_le`: the mass.
* `SeibergWitten.HeegaardPlug.PlugField.FollowDisc.exists_forall_isFieldSequence`: the sequences.
-/

open Complex Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer Metric Set
open SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}

/-- The points on the pages, outside the plug and near the short orbit. The pages end at the times
`1 + ε` and `2 - ε`. -/
def PlugField.inner (F : PlugField o ι a b c thin T L) (ε : ℝ) : Set M :=
  F.page '' (F.page.source ∩ univ ×ˢ Ioo (1 + ε) (2 - ε)) ∪ F.back.target ∪
    F.short.image F.short.radius

theorem PlugField.isOpen_inner (F : PlugField o ι a b c thin T L) (ε : ℝ) : IsOpen (F.inner ε) :=
  ((F.page.isOpen_image_source_inter (isOpen_univ.prod isOpen_Ioo)).union F.back.open_target).union
    (F.short.isOpen_image F.isFrame le_rfl)

variable {F : PlugField o ι a b c thin T L} [MeasurableSpace M] [BorelSpace M] {P : PathSequence o}
  {A : Set M} {ε D : ℝ}

/-- Exact lines after the choice of a subsequence and with moved times. -/
theorem eventually_isPathOn_shift [CompactSpace M] {U : Set M}
    (hP : ∀ᶠ n in atTop, ∀ S, LargeField.IsPathOn (P.field n).isFrame
      (fun x => (P.field n).vector (P.direction x) x) (P.field n).field 0 (P.strength n) D S U
        (P.path n)) {φ : ℕ → ℕ} (hφ : StrictMono φ) (τ : ℕ → ℝ) :
    ∀ᶠ n in atTop, ∀ S, LargeField.IsPathOn (((P.comp hφ).shift τ).field n).isFrame
      (fun x => (((P.comp hφ).shift τ).field n).vector (((P.comp hφ).shift τ).direction x) x)
        (((P.comp hφ).shift τ).field n).field 0 (((P.comp hφ).shift τ).strength n) D S U
          (((P.comp hφ).shift τ).path n) := by
  filter_upwards [hφ.tendsto_atTop.eventually hP,
    (P.comp hφ).tendsto_strength.eventually_ge_atTop 0] with n hn hr S
  have h1 := (hn (|τ n| + max S 1)).comp_add_const hr le_rfl (by simp)
  exact h1.mono hr le_rfl subset_rfl (le_max_left S 1) (by simp)

section

variable (hPF : ∀ n, P.field n = F.toExactField) (hH : Disjoint F.handles (F.inner ε))
  (hp : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
    F.toExactField.IsProductAt F.height F.page q)
  (hP : ∀ᶠ n in atTop, ∀ S, LargeField.IsPathOn (P.field n).isFrame
    (fun x => (P.field n).vector (P.direction x) x) (P.field n).field 0 (P.strength n) D S
      (F.inner ε) (P.path n))
include hPF hH hp hP

/-- **The lines** of one field are steady. -/
theorem isSteadyOver_inner : P.IsSteadyOver F D (Ioo (1 + ε) (2 - ε)) := by
  have hs (y : M) (hy : y ∈ F.inner ε) : P.IsSteadyAt D y := by
    have hO := (F.isOpen_inner ε).mem_nhds hy
    refine ⟨⟨0, ?_⟩, F.inner ε, hO, fun s => hP.mono fun n hn => hn s⟩
    filter_upwards [hO] with y hy n _
    rw [hPF, hPF]
    exact ⟨fun _ => rfl, rfl, F.dotProduct_self y fun h1 => disjoint_left.1 hH h1 hy⟩
  have hJ : (F.page.restr (univ ×ˢ Ioo (1 + ε) (2 - ε))).source =
      F.page.source ∩ univ ×ˢ Ioo (1 + ε) (2 - ε) :=
    F.page.restr_source' _ (isOpen_univ.prod isOpen_Ioo)
  refine ⟨⟨F.isSmoothChart_page.restrOpen isOpen_interior, fun x hx => hs _ (.inl (.inl
    ⟨x, hJ.le hx, rfl⟩)), fun x hx => ?_⟩, ⟨F.isSmoothChart_back, fun x hx => hs _ (.inl (.inr
      (F.back.map_source hx))), fun x hx => ?_⟩, fun p hp => hs _ (.inr ⟨p, hp, rfl⟩),
        fun n q hq => ?_⟩
  · filter_upwards [tendsto_snd.eventually ((F.page.restr _).open_source.mem_nhds hx)] with q hq
    rw [hPF]
    exact (hp q.2 (hJ.le hq).1 (hJ.le hq).2.2).mfderiv_apply
  · filter_upwards [tendsto_snd.eventually (F.back.open_source.mem_nhds hx)] with q hq
    rw [hPF]
    exact (F.isProductAt_back q.2 hq).mfderiv_apply
  · rw [hPF]
    exact F.mfderiv_turn hq

variable [T2Space M] [CompactSpace M] [RiemannSurface S]

/-- The mass at the points of the lines, if the paths are near a generator at some time. -/
theorem isBoundedAt_of_mem_inner (hD : IsPlugDiagram a b c T) (hε : ε < 3 / 8) {ε₁ : ℝ}
    (hF : F.IsFine ε₁) {x : SymmetricProductSpace S g}
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {k : ℕ} {t₀ : ℝ}
    (hn : ∀ᶠ n in atTop, ∀ s ∈ Ioo (t₀ - 2) (t₀ + 2), IsNearLabel P F ε₁ x k n s) {y : M}
    (hy : y ∈ F.inner ε) : P.IsBoundedAt y := by
  have hS := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hct := (closedBall_subset_closedBall one_le_two).trans hD.closedBall_subset
  have h := isSteadyOver_inner hPF hH hp hP
  obtain (⟨q, hq, rfl⟩ | hy) | ⟨p, hp, rfl⟩ := hy
  · exact h.isBoundedAt_page hF hx hct hD.lt hD.irrational hn isOpen_Ioo
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) ordConnected_Ioo hq.1 hq.2.2
  · rw [← F.back.right_inv hy]
    exact h.isBoundedAt_back hF hx hct hD.lt hD.irrational hn (F.back.map_target hy)
  · exact h.isBoundedAt_tube hF hx hct hD.lt hD.irrational hn hp

variable (hD : IsPlugDiagram a b c T) (hε : ε < 3 / 8) {ε₁ : ℝ} (hF : F.IsFine ε₁)
  {x y : SymmetricProductSpace S g}
  (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
  (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {k l : ℕ} {R : ℝ}
  (hn : ∀ᶠ n in atTop, ∀ t, (t < -R → IsNearLabel P F ε₁ x k n t) ∧
    (R < t → IsNearLabel P F ε₁ y l n t))
include hD hε hF hx hy hn

/-- The mass of a subsequence with moved times. -/
theorem exists_mass_le_comp {K : Set M} (hK : IsCompact K) (hKF : K ⊆ F.inner ε) {s : ℝ}
    (hs : 0 ≤ s) {φ : ℕ → ℕ} (hφ : StrictMono φ) (τ : ℕ → ℝ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ C,
      ∀ᶠ n in atTop, (P.shift fun _ => τ (ψ n)).mass (φ (ψ n)) s K ≤ C := by
  -- the paths are near one generator at some time
  obtain ⟨ψ, hψ, t₀, z, hz, j, h3⟩ : ∃ (ψ : ℕ → ℕ) (_ : StrictMono ψ) (t₀ : ℝ),
      ∃ z ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∃ j : ℕ, ∀ᶠ n in atTop,
        ∀ s ∈ Ioo (t₀ - 2) (t₀ + 2), IsNearLabel P F ε₁ z j (φ (ψ n)) (s + τ (ψ n)) := by
    by_cases h3 : ∃ᶠ n in atTop, -R ≤ τ n
    · obtain ⟨ψ, hψ, h4⟩ := extraction_of_frequently_atTop h3
      refine ⟨ψ, hψ, 2 * R + 2, y, hy, l, ?_⟩
      filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually hn] with n hn s hs
        using (hn _).2 (by linarith [hs.1, h4 n])
    · refine ⟨id, strictMono_id, -2, x, hx, k, ?_⟩
      filter_upwards [hφ.tendsto_atTop.eventually hn, not_frequently.1 h3] with n hn h4 s hs
      have h5 := not_le.1 h4
      exact (hn (s + τ n)).1 (by linarith [hs.2])
  have hQ := eventually_isPathOn_shift hP (hφ.comp hψ) (τ ∘ ψ)
  have h4 (w : M) (hw : w ∈ K) : ((P.comp (hφ.comp hψ)).shift (τ ∘ ψ)).IsBoundedAt w :=
    isBoundedAt_of_mem_inner (P := (P.comp (hφ.comp hψ)).shift (τ ∘ ψ)) (fun n => hPF _) hH hp hQ
      hD hε hF hz (h3.mono fun n hn s hs => isNearLabel_shift_iff.2 (isNearLabel_comp_iff.2
        (hn s hs))) (hKF hw)
  have h5 := PathSequence.exists_mass_le hK h4 (hQ.mono fun n hn =>
    ((hn 1).isPathAt 0 (by simp) (F.short.toFun 0) (.inr ⟨0, by
      simpa using F.short.radius_pos, rfl⟩)).smooth) hs
  exact ⟨ψ, hψ, h5⟩

/-- **The mass at all times** over a compact set off the edges of the pages is bounded, if the paths
are near generators at early and late times. -/
theorem exists_forall_mass_le {K : Set M} (hK : IsCompact K) (hKF : K ⊆ F.inner ε) {s : ℝ}
    (hs : 0 ≤ s) : ∃ C, ∀ᶠ n in atTop, ∀ τ, (P.shift fun _ => τ).mass n s K ≤ C := by
  by_contra hcon
  have h1 (m : ℕ) : ∃ᶠ n in atTop, ∃ τ, (m : ℝ) < (P.shift fun _ => τ).mass n s K := by
    by_contra h1
    exact hcon ⟨m, (not_frequently.1 h1).mono fun n hn τ => not_lt.1 fun h => hn ⟨τ, h⟩⟩
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_frequently h1
  choose τ hτ using h2
  obtain ⟨ψ, hψ, C, hC⟩ := exists_mass_le_comp hPF hH hp hP hD hε hF hx hy hn hK hKF hs hφ τ
  obtain ⟨n, h5, h6⟩ := (hC.and (hψ.tendsto_atTop.eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)))).exists
  exact ((hτ (ψ n)).trans_le h5).not_ge h6

/-- **Exact lines for one field**, with any moves of the times. -/
theorem exists_forall_isFieldSequence : ∃ N, ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ),
    (∀ n, N ≤ φ n) → IsFieldSequence F (F.inner ε)ᶜ ε D ((P.comp hφ).shift s) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hP.and (P.tendsto_strength.eventually_ge_atTop 0))
  refine ⟨N, fun φ hφ s hs => ⟨(F.isOpen_inner ε).isClosed_compl, hH.subset_compl_right,
    disjoint_compl_left_iff_subset.2 fun y hy => ?_, fun q hq ht => ⟨fun h => h (.inl (.inl
      ⟨q, ⟨hq, trivial, ht⟩, rfl⟩)), hp q hq ht⟩, fun n => hPF _, fun n S => ?_, fun w hw S => ?_⟩⟩
  · exact hy.elim (fun hy => .inl (.inr hy)) .inr
  · obtain ⟨h1, hr⟩ := hN (φ n) (hs n)
    have h2 := (h1 (|s n| + max S 1)).comp_add_const hr le_rfl (by simp)
    exact h2.mono hr le_rfl (compl_compl _).le (le_max_left S 1) (by simp)
  · have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
    obtain ⟨K, hK, hwK, hKF⟩ := exists_compact_subset (F.isOpen_inner ε) (not_not.1 hw)
    obtain ⟨C, hC⟩ := exists_forall_mass_le hPF hH hp hP hD hε hF hx hy hn hK hKF
      (le_max_right S 0)
    refine ⟨K, mem_interior_iff_mem_nhds.1 hwK, C, ?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually hC,
      (P.comp hφ).tendsto_strength.eventually_ge_atTop 0] with n hn hr
    have h1 := ((hN (φ n) (hs n)).1 (|s n| + 1)).comp_add_const hr le_rfl one_pos
    exact (LargeField.mass_mono (P.contMDiff_direction_field (φ n)) (P.field (φ n)).contMDiff
      (h1.isPathAt 0 (by simp) w (not_not.1 hw)).smooth hr subset_rfl (le_max_left S 0)
        (le_max_right S 0)).trans (hn (s n))

end

namespace PlugField.FollowDisc

variable [T2Space M] [CompactSpace M] {d : M → Fin 3 → ℝ} {ε₁ c₀ : ℝ} {J : Type*}
  {E : ℝ → SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ}
  {q : J → SymmetricProductSpace S g} {C : PageFunction c → ℝ}
  {V : Set ((Weight × PageFunction c → ℝ) × (Weight × PageFunction c → ℝ))}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {x y : J × ℕ}

/-- Exact lines that follow a disc solve the equations of the plug where its field does not move. -/
theorem eventually_isPathOn (h : F.FollowDisc A d ε₁ c₀ D E q C V u x y P) (hA : IsClosed A)
    (hFA : F.handles ⊆ A) : ∀ᶠ n in atTop, ∀ S, LargeField.IsPathOn (P.field n).isFrame
      (fun x => (P.field n).vector (P.direction x) x) (P.field n).field 0 (P.strength n) D S Aᶜ
        (P.path n) := by
  obtain ⟨f, hf, κ, h1⟩ := h.exists_isFlowOn
  have hd := P.contMDiff_direction
  have hd1 := P.direction_self
  rw [h.direction_eq] at hd hd1
  filter_upwards [P.tendsto_strength.eventually (F.eventually_isPathAt hA hFA hd hd1 hf κ D)]
    with n hn S
  obtain ⟨v, z, hv, hz, hPz, hE, -⟩ := h1 n
  obtain ⟨-, h2, h3⟩ := hn v hv z hz hE
  rw [h.field_eq, h.direction_eq, funext hPz]
  exact ⟨fun t _ y hy => (h2 t y hy).1, fun t _ y hy => (h2 t y hy).2, h3 S⟩

/-- The same over the pages, outside the plug and near the short orbit. -/
theorem eventually_isPathOn_inner (h : F.FollowDisc A d ε₁ c₀ D E q C V u x y P) (hA : IsClosed A)
    (hFA : F.handles ⊆ A) (hAF : Disjoint A (F.inner ε)) : ∀ᶠ n in atTop, ∀ S,
      LargeField.IsPathOn (P.field n).isFrame (fun x => (P.field n).vector (P.direction x) x)
        (P.field n).field 0 (P.strength n) D S (F.inner ε) (P.path n) := by
  filter_upwards [h.eventually_isPathOn hA hFA, P.tendsto_strength.eventually_ge_atTop 0]
    with n hn hr S
  exact (hn (max S 1)).mono hr le_rfl hAF.subset_compl_left (le_max_left S 1) (by simp)

variable [RiemannSurface S] (h : F.FollowDisc A d ε₁ c₀ D E q C V u x y P) (hA : IsClosed A)
  (hFA : F.handles ⊆ A) (hAF : Disjoint A (F.inner ε))
  (hp : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
    F.toExactField.IsProductAt F.height F.page q)
  (hD : IsPlugDiagram a b c T) (hε : ε < 3 / 8) (hF : F.IsFine ε₁)
  (hx : q x.1 ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
  (hy : q y.1 ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {R : ℝ}
  (hn : ∀ᶠ n in atTop, ∀ t, (t < -R → IsNearLabel P F ε₁ (q x.1) x.2 n t) ∧
    (R < t → IsNearLabel P F ε₁ (q y.1) y.2 n t))
include h hA hFA hAF hp hD hε hF hx hy hn

/-- **The mass of lines that follow a disc** is bounded at all times, over each compact set off the
edges of the pages. -/
theorem exists_forall_mass_le {K : Set M} (hK : IsCompact K) (hKF : K ⊆ F.inner ε) {s : ℝ}
    (hs : 0 ≤ s) : ∃ C, ∀ᶠ n in atTop, ∀ τ, (P.shift fun _ => τ).mass n s K ≤ C :=
  HeegaardPlug.exists_forall_mass_le h.field_eq (hAF.mono_left hFA) hp
    (h.eventually_isPathOn_inner hA hFA hAF) hD hε hF hx hy hn hK hKF hs

/-- **Lines that follow a disc** are exact lines for one field, with any moves of the times. -/
theorem exists_forall_isFieldSequence : ∃ N, ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ),
    (∀ n, N ≤ φ n) → IsFieldSequence F (F.inner ε)ᶜ ε D ((P.comp hφ).shift s) :=
  HeegaardPlug.exists_forall_isFieldSequence h.field_eq (hAF.mono_left hFA) hp
    (h.eventually_isPathOn_inner hA hFA hAF) hD hε hF hx hy hn

end PlugField.FollowDisc

end SeibergWitten.HeegaardPlug
