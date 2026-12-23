/-
Generators at the lower ends of the limits of solutions.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.FlatTuples
import Canon.Lemmas.FloerAnalysis.SheetCurves.Ends
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FarCrossings
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearLimit

/-!
# The generator below

Far down the limit of the solutions of a level consists of the lines of the points of a tuple of
crossings and of a multiple of the short orbit. So the solutions are near this generator, at all
times that are far down in the level.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.IsFine.eventually_eq_one`: the ends of sheets.
* `SeibergWitten.HeegaardPlug.IsLevelSequence.exists_eventually_isNearLabel`: the generator below.
-/

open Complex EmbeddedContact Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer
open HeegaardFloer.CurveFamily Manifold Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {N : ℂ → S → ℕ∞} {y : SymmetricProductSpace S g}
  {ε : ℝ}

/-- **The ends of sheets**: sheets that tend to a tuple of crossings have in the end one point near
each point of the tuple, and no others. -/
theorem PlugField.IsFine.eventually_eq_one {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
    (hε : F.IsFine ε) (ha : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {l : Filter ℝ}
    (hNy : IsEndOf a b N l y) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ t : ℝ in l, ∀ s ∈ Icc δ (1 - δ),
      (∀ p, N (s + t * I) p ≠ 0 → ∃ q ∈ points y, p ∈ chartDisc q ε) ∧
      ∀ p ∈ points y, ∃ q ∈ chartDisc p ε, ∀ p' ∈ chartDisc p (3 * ε),
        (p' = q → N (s + t * I) p' = 1) ∧ (p' ≠ q → N (s + t * I) p' = 0) := by
  classical
  have hcross (p : S) (hp : p ∈ points y) : p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b :=
    ⟨mem_circleSet_of_mem_torus hy.1 hp, mem_circleSet_of_mem_torus hy.2 hp⟩
  obtain ⟨⟨r, hr, rfl⟩, -⟩ := hy
  have hp (i : Fin g) : r i ∈ points (SymmetricProductSpace.mk r) := mem_points_mk.2 ⟨i, rfl⟩
  have hinj (i j : Fin g) (hij : i ≠ j) :
      Disjoint (chartDisc (r i) (3 * ε)) (chartDisc (r j) (3 * ε)) :=
    hε.disjoint _ _ (hcross _ (hp i)) (hcross _ (hp j)) fun h1 =>
      disjoint_left.1 (ha hij) (hr i) (h1 ▸ hr j)
  have hU : SymmetricProductSpace.mk '' {q : Fin g → S | ∀ i, q i ∈ chartDisc (r i) ε} ∈
      𝓝 (SymmetricProductSpace.mk r) := by
    refine (isOpenMap_mk _ ?_).mem_nhds ⟨r, fun i => ⟨_, mem_ball_self hε.pos,
      (chartAt ℂ (r i)).left_inv (mem_chart_source ℂ (r i))⟩, rfl⟩
    simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun i => IsOpen.preimage (continuous_apply i) ?_
    exact (chartAt ℂ (r i)).isOpen_image_symm_of_subset_target isOpen_ball
      ((ball_subset_ball (by linarith [hε.pos])).trans (hε.ball_subset _ (hcross _ (hp i))))
  have hsub (i : Fin g) : chartDisc (r i) ε ⊆ chartDisc (r i) (3 * ε) :=
    image_mono (ball_subset_ball (by linarith [hε.pos]))
  filter_upwards [hNy.eventually_mem _ hU δ hδ] with t ht s hs
  obtain ⟨_, ⟨q, hq, rfl⟩, hNq⟩ := ht s hs
  have hq0 (p : S) (h1 : N (s + t * I) p ≠ 0) : ∃ i, q i = p := by
    refine mem_points_mk.1 (Multiset.count_ne_zero.1 fun h2 => h1 ?_)
    rw [hNq, h2, Nat.cast_zero]
  refine ⟨fun p h1 => ?_, fun p h1 => ?_⟩
  · obtain ⟨i, rfl⟩ := hq0 p h1
    exact ⟨r i, hp i, hq i⟩
  · obtain ⟨i, rfl⟩ := mem_points_mk.1 h1
    refine ⟨q i, hq i, fun p' hp' => ⟨?_, fun h2 => ?_⟩⟩
    · rintro rfl
      rw [hNq, Multiset.count_eq_one_of_mem _ (mem_points_mk.2 ⟨i, rfl⟩), Nat.cast_one]
      rw [points_mk]
      refine Multiset.coe_nodup.2 (List.nodup_ofFn.2 fun j j' h2 => ?_)
      by_contra h3
      exact disjoint_left.1 (hinj j j' h3) (hsub j (hq j)) (h2 ▸ hsub j' (hq j'))
    · by_contra h3
      obtain ⟨j, rfl⟩ := hq0 p' h3
      exact disjoint_left.1 (hinj j i fun h4 => h2 (h4 ▸ rfl)) (hsub j (hq j)) hp'

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  [CompactSpace S] [ConnectedSpace S] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {D : ℝ} {P : PathSequence o}
  {B E : ℂ → ℂ → ℕ∞} {δ : ℝ} {x : SymmetricProductSpace S g} {k l : ℕ} {η : ℂ → ℂ} {k₀ : ℂ}
  {f : ℂ → Polynomial ℂ}

/-- **The generator below**: the solutions are near `[y, l]` if the limit is. -/
theorem IsLevelSequence.exists_eventually_isNearLabel (hD : IsPlugDiagram a b c T)
    (h : IsLevelSequence F A D P ε x k) (hL : HasLimit P (F 0) N B E)
    (hf : HasPolynomials (F 0) B E k δ η k₀ f) (hN : IsStripLimit (F 0) N (f 0))
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hNy : IsEndOf a b N atBot y) {S₁ : ℝ} (hE : ∀ Z w : ℂ, Z.re < -S₁ →
      ‖w‖ ≤ (F 0).short.radius / 2 → E (I * Z) w = if w = 0 then (l : ℕ∞) else 0) :
    ∃ S₂, ∀ S, ∀ᶠ n in atTop, ∀ s ∈ Ioo (-S) (-S₂), IsNearLabel P (F 0) ε y l n s := by
  have hT := hD.lt
  have hε := h.isFine
  obtain ⟨H, hH, hH'⟩ := (F 0).exists_height_le (by linarith)
  have h1 := hε.eventually_eq_one (fun _ _ hij => hD.isCurveFamily_lower.disjoint hij) hy
    hNy (δ := 1 / 4) (by norm_num)
  -- the limit leaves the pages outside the plug
  have hC : (F 0).slab (11 / 4) (13 / 4) ∩ {x | ε ≤ ‖(F 0).winding x‖} ⊆ (F 0).back.target := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨q, hq, -, rfl⟩ := (F 0).exists_back_eq hT (by norm_num) (by linarith) hx fun h2 => by
      rw [mem_ofPred_eq, h2, norm_zero] at hx'
      exact hε.pos.not_ge hx'
    exact (F 0).back.map_source hq
  have h2 := (h.tendsToCrossings hD hL hf hN (.inr rfl)).2 _
    ((((F 0).isCompact_slab _ _).inter_right (isClosed_le continuous_const
      (F 0).contMDiff_winding.continuous.norm)).image_of_continuousOn
        ((F 0).back.continuousOn_symm.mono hC))
    (image_subset_iff.2 fun x hx => (F 0).back.map_target (hC hx))
  obtain ⟨S₃, h3⟩ := eventually_atBot.1 (h1.and h2)
  refine ⟨|S₃| + |H| + |S₁| + 2, fun S => ?_⟩
  have h4 (s₀ : ℝ) (hs₀ : s₀ ∈ Icc (-S) (-(|S₃| + |H| + |S₁| + 2))) :
      {z : ℕ × ℝ | IsNearLabel P (F 0) ε y l z.1 z.2} ∈ atTop ×ˢ 𝓝 s₀ := by
    have h5 (t : ℝ) (ht : t ∈ Icc (s₀ - 1) (s₀ + 1)) : t < -S₁ ∧ t ≤ S₃ ∧ t + H ≤ S₃ := by
      refine ⟨?_, ?_, ?_⟩ <;> linarith [ht.2, hs₀.2, neg_abs_le S₃, le_abs_self H, le_abs_self S₁,
        abs_nonneg H, abs_nonneg S₁, abs_nonneg S₃]
    refine (h.hasScreenLimit hL).eventually_isNearLabel hT hε (fun p hp =>
        ⟨mem_circleSet_of_mem_torus hy.1 hp, mem_circleSet_of_mem_torus hy.2 hp⟩)
      (fun t ht q hq hqt hqy => ?_) ?_ (fun t ht q hq hqt hqε => ?_)
      fun Z w hZ hw => hE Z w (h5 _ hZ).1 hw
    · by_contra h6
      obtain ⟨p, hp, hpq⟩ := ((h3 (t + (F 0).height q.1) (by linarith [hH q hq, h5 t ht])).1
        (2 - q.2) ⟨by linarith [hqt.2], by linarith [hqt.1]⟩).1 q.1 (by push_cast; exact h6)
      exact hqy p hp hpq
    · have h6 := ((h3 s₀ (h5 s₀ ⟨by linarith, by linarith⟩).2.1).1 (1 / 2)
        ⟨by norm_num, by norm_num⟩).2
      push_cast at h6
      exact h6
    · have h6 := (h3 (t + (F 0).backHeight q.1) (by linarith [hH' q hq, h5 t ht])).2 q
        ⟨(F 0).back q, ⟨(F 0).mem_slab hqt ((F 0).winding_back q hq), hqε⟩, (F 0).back.left_inv hq⟩
      push_cast at h6
      exact h6
  filter_upwards [Filter.Eventually.curry (isCompact_Icc.mem_prod_nhdsSet_of_forall h4)]
    with n hn s hs
  exact hn.self_of_nhdsSet s ⟨hs.1.le, hs.2.le⟩

end SeibergWitten.HeegaardPlug
