/-
The generator near which a solution is.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearTuple

/-!
# The generator near which a solution is

A solution on a manifold with a plug is near at most one generator of the Floer complex of the
Heegaard diagram at each time.

## Main results

* `SeibergWitten.HeegaardPlug.IsNearLabel.eq`: **the generator is unique**.
* `SeibergWitten.HeegaardPlug.IsPlugSequence.eventually_eq_of_isNearLabel`
-/

open Complex EmbeddedContact Filter HeegaardFloer Manifold MeasureTheory Metric Set
open SymmetricProductSpace Topology
open scoped ContDiff Manifold Real

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {D : ℝ} {P : PathSequence o} {ε : ℝ}

omit [RiemannSurface S] [ChartedSpace ℂ S] in
/-- The points of a generator are crossings of the curves. -/
theorem mem_circleSet_of_mem_points {x : SymmetricProductSpace S g}
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {p : S}
    (hp : p ∈ points x) : p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b := by
  have h1 (a : Fin g → Circle → S) (hx : x ∈ torus fun j => range (a j)) :
      p ∈ Manifold3.circleSet a := by
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
    exact mem_iUnion.2 ⟨k, hq k⟩
  exact ⟨h1 a hx.1, h1 b hx.2⟩

omit [RiemannSurface S] in
/-- The points of a generator are different. -/
theorem nodup_points (ha : CurveFamily.IsCurveFamily a) {x : SymmetricProductSpace S g}
    (hx : x ∈ torus fun j => range (a j)) : (points x).Nodup := by
  obtain ⟨q, hq, rfl⟩ := hx
  refine nodup_points_mk.2 fun i j hij => ?_
  by_contra h
  exact disjoint_left.1 (ha.disjoint h) (hq i) (hij ▸ hq j)

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S] in
/-- **The generator is unique**: a path is near at most one generator at each time, if the two-form
of its zeros vanishes where the spinor is large. -/
theorem IsNearLabel.eq {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
    (hD : IsPlugDiagram a b c T) (hε : F.IsFine ε) {n : ℕ} {s : ℝ}
    (h0 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b,
      ∀ w ∈ closedBall (chartAt ℂ p p) (2 * ε),
        (s, F.page ((chartAt ℂ p).symm w, 3 / 2)) ∉ P.smallSet n →
          P.form n (s, F.page ((chartAt ℂ p).symm w, 3 / 2)) = 0)
    {x y : SymmetricProductSpace S g} {k l : ℕ}
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hxk : IsNearLabel P F ε x k n s) (hyl : IsNearLabel P F ε y l n s) : x = y ∧ k = l := by
  have key {x y : SymmetricProductSpace S g}
      (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
      (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {k l : ℕ}
      (hxk : IsNearLabel P F ε x k n s) (hyl : IsNearLabel P F ε y l n s) :
      points x ⊆ points y := fun p hp => by
    by_contra hpy
    have hpX := mem_circleSet_of_mem_points hx hp
    have h1 := hxk.integral_page p hp
    rw [setIntegral_eq_zero_of_forall_eq_zero] at h1
    · exact zero_ne_one h1
    intro w hw
    set w' := chartAt ℂ p p + 2 * ε * w
    have hw' : w' ∈ closedBall (chartAt ℂ p p) (2 * ε) := by
      rw [mem_closedBall, dist_self_add_left, norm_mul, norm_mul, norm_real, norm_ofNat,
        Real.norm_of_nonneg hε.pos.le]
      exact mul_le_of_le_one_right (by linarith [hε.pos]) (mem_ball_zero_iff.1 hw).le
    have hw3 := mem_image_of_mem (chartAt ℂ p).symm
      (closedBall_subset_ball (by linarith [hε.pos] : 2 * ε < 3 * ε) hw')
    have h3 := hε.mem_page_source hpX hw3 (by norm_num : (3 / 2 : ℝ) ∈ Ioo 1 2)
    have h5 : F.winding (F.page ((chartAt ℂ p).symm w', 3 / 2)) =
        exp (2 * π / T * ((3 / 2 : ℝ) * I)) := by
      rw [F.winding_page _ h3, F.height_eq_zero _ (hε.notMem_basepoint hpX hw3), ofReal_zero,
        zero_add]
    rw [discDensity, h0 p hpX w' hw' (hyl.notMem s (by simp) _
      (.inl (.inl (mem_iUnion₂.2 ⟨3 / 2, by norm_num, 1, zero_le_one, by simpa using h5⟩))) ?_ ?_)]
    · rfl
    · rw [h5, show (2 * π / T * ((3 / 2 : ℝ) * I) : ℂ) = (2 * π / T * (3 / 2) : ℝ) * I by
        push_cast; ring, norm_exp_ofReal_mul_I]
      exact hε.lt_one.le
    · intro p' hp' q hq t ht h6
      have hpY := mem_circleSet_of_mem_points hy hp'
      have hq' := image_mono (ball_subset_ball (by linarith [hε.pos] : ε ≤ 3 * ε)) hq
      have h7 : (chartAt ℂ p).symm w' = q :=
        congrArg Prod.fst (F.page.injOn h3 (hε.mem_page_source hpY hq' ht) h6)
      exact disjoint_left.1 (hε.disjoint p p' hpX hpY fun h => hpy (h ▸ hp')) hw3 (h7 ▸ hq')
  exact ⟨SymmetricProductSpace.ext (((Multiset.le_iff_subset
    (nodup_points hD.isCurveFamily_lower hx.1)).2 (key hx hy hxk hyl)).antisymm
      ((Multiset.le_iff_subset (nodup_points hD.isCurveFamily_lower hy.1)).2 (key hy hx hyl hxk))),
    Nat.cast_injective (hxk.integral_short.symm.trans hyl.integral_short)⟩

/-- For large `n` the path `n` is near at most one generator at each time. -/
theorem IsPlugSequence.eventually_eq_of_isNearLabel (hD : IsPlugDiagram a b c T)
    (h : IsPlugSequence F A D P) (hε : (F 0).IsFine ε) : ∀ᶠ n in atTop,
      ∀ x ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)),
      ∀ y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ (k l : ℕ) (s : ℝ),
        IsNearLabel P (F 0) ε x k n s → IsNearLabel P (F 0) ε y l n s → x = y ∧ k = l := by
  have hfin : (Manifold3.circleSet a ∩ Manifold3.circleSet b).Finite :=
    FloerAnalysis.finite_curves_inter hD.isCurveFamily_lower hD.isCurveFamily_upper hD.crosses
  have hball (p : S) : closedBall (chartAt ℂ p p) (2 * ε) ⊆ ball (chartAt ℂ p p) (3 * ε) :=
    closedBall_subset_ball (by linarith [hε.pos])
  have hpage (p : S) (hp : p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b) (w : ℂ)
      (hw : w ∈ closedBall (chartAt ℂ p p) (2 * ε)) :
      ((chartAt ℂ p).symm w, 3 / 2) ∈ (F 0).page.source :=
    hε.mem_page_source hp (mem_image_of_mem _ (hball p hw)) (by norm_num)
  obtain ⟨D', N, O, hO, hKO⟩ := P.exists_isSteadyOn (D := D)
    (hfin.isCompact_biUnion fun p hp => (isCompact_closedBall (chartAt ℂ p p)
      (2 * ε)).image_of_continuousOn (f := fun w => (F 0).page ((chartAt ℂ p).symm w, 3 / 2))
        ((F 0).page.continuousOn.comp (((chartAt ℂ p).continuousOn_symm.mono
          ((hball p).trans (hε.ball_subset p hp))).prodMk continuousOn_const) fun w hw =>
            hpage p hp w hw)) fun y hy => by
      obtain ⟨p, hp, w, hw, rfl⟩ := mem_iUnion₂.1 hy
      exact h.isSteadyAt (.inl (.inl ((F 0).page.map_source (hpage p hp w hw))))
  filter_upwards [hO.eventually_form_eq_zero] with n hn x hx y hy k l s hxk hyl
  exact hxk.eq hD hε (fun p hp w hw => hn.1 _ (hKO (mem_iUnion₂.2 ⟨p, hp, w, hw, rfl⟩))) hx hy hyl

end SeibergWitten.HeegaardPlug
