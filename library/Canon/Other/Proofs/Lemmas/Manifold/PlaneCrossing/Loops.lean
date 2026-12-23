import Canon.Other.Proofs.Lemmas.Manifold.PlaneCrossing.Covered
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Crossing loops that are moved to each other along one path

Two pairs of loops which cross once in coordinates, and which are conjugate along one path, are
joined by a motion of loops with common track in a surface covered by the plane. If two maps to
the circle tell the loops apart, the lifted coordinates at the two crossings have one sense.

## Main definitions

* `Canon.IsCrossing`: two loops that cross once along the axes of a coordinate system.

## Main results

* `Canon.exists_loopMotion`
* `Canon.IsCrossing.exists_lifts_iff`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Canon

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {x x' : S}
  {e e' : EuclideanPlane → S} {A B : Path x x} {A' B' : Path x' x'}

/-- Two loops meet only at their ends and leave the point, and come back, along the axes of a
coordinate system, the first along the first axis. -/
structure IsCrossing (e : EuclideanPlane → S) (A B : Path x x) : Prop where
  isOpenEmbedding : IsOpenEmbedding e
  map_zero : e 0 = x
  injOn_left : InjOn A {t | t ≠ 1}
  injOn_right : InjOn B {t | t ≠ 1}
  range_inter : range A ∩ range B = {x}
  axes : ∀ᶠ t : I in 𝓝[≠] 0,
    (∃ a > 0, A t = e (EuclideanSpace.single 0 a)) ∧
    (∃ a < 0, A (unitInterval.symm t) = e (EuclideanSpace.single 0 a)) ∧
    (∃ a > 0, B t = e (EuclideanSpace.single 1 a)) ∧
    (∃ a < 0, B (unitInterval.symm t) = e (EuclideanSpace.single 1 a))

/-- A homeomorphism carries a crossing to a crossing. -/
theorem IsCrossing.map (h : IsCrossing e A B) (f : S ≃ₜ T) :
    IsCrossing (f ∘ e) (A.map f.continuous) (B.map f.continuous) where
  isOpenEmbedding := f.isOpenEmbedding.comp h.isOpenEmbedding
  map_zero := congrArg f h.map_zero
  injOn_left _ hs _ ht he := h.injOn_left hs ht (f.injective he)
  injOn_right _ hs _ ht he := h.injOn_right hs ht (f.injective he)
  range_inter := by
    rw [Path.map_coe, Path.map_coe, range_comp, range_comp, ← image_inter f.injective,
      h.range_inter, image_singleton]
  axes := h.axes.mono fun t ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩, ⟨c, hc, h3⟩, ⟨d, hd, h4⟩⟩ =>
    ⟨⟨a, ha, congrArg f h1⟩, ⟨b, hb, congrArg f h2⟩, ⟨c, hc, congrArg f h3⟩,
      ⟨d, hd, congrArg f h4⟩⟩

/-- A loop run again and again. -/
def periodicLoop (A : Path x x) (s : ℝ) : S :=
  A ⟨Int.fract s, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩

theorem periodicLoop_apply (A : Path x x) (t : I) : periodicLoop A t = A t := by
  rcases t.2.2.lt_or_eq with h | h
  · exact congrArg A (Subtype.ext (Int.fract_eq_self.2 ⟨t.2.1, h⟩))
  · rw [show t = 1 from Subtype.ext h, A.target]
    exact (congrArg A (Subtype.ext (by simp : Int.fract ((1 : I) : ℝ) = ((0 : I) : ℝ)))).trans
      A.source

/-- Just after the start of a period. -/
theorem eventually_periodicLoop_pos (A : Path x x) {P : S → Prop}
    (h : ∀ᶠ t : I in 𝓝[≠] 0, P (A t)) : ∀ᶠ s in 𝓝[>] (0 : ℝ), P (periodicLoop A s) := by
  have hc : Tendsto (projIcc (0 : ℝ) 1 zero_le_one) (𝓝[>] 0) (𝓝[≠] (0 : I)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_projIcc (h := zero_le_one)).tendsto' _ _ (projIcc_left _)), by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs e
      rw [mem_singleton_iff, projIcc_of_mem zero_le_one (Ioc_subset_Icc_self hs)] at e
      exact hs.1.ne' (congrArg Subtype.val e)⟩
  filter_upwards [hc.eventually h, Ioc_mem_nhdsGT zero_lt_one] with s hs hs'
  rw [projIcc_of_mem zero_le_one (Ioc_subset_Icc_self hs')] at hs
  exact (periodicLoop_apply A ⟨s, Ioc_subset_Icc_self hs'⟩).symm ▸ hs

/-- Just before the start of a period. -/
theorem eventually_periodicLoop_neg (A : Path x x) {P : S → Prop}
    (h : ∀ᶠ t : I in 𝓝[≠] 0, P (A (unitInterval.symm t))) :
    ∀ᶠ s in 𝓝[<] (0 : ℝ), P (periodicLoop A s) := by
  have hneg : Tendsto (fun s : ℝ => -s) (𝓝[<] 0) (𝓝[>] 0) := by
    simpa using tendsto_neg_nhdsLT (a := (0 : ℝ))
  refine (hneg.eventually (eventually_periodicLoop_pos A.symm h)).mono fun s hs => ?_
  convert hs using 1
  show A _ = A (unitInterval.symm _)
  rcases eq_or_ne (Int.fract s) 0 with h0 | h0
  · have z0 : ∀ (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1), r = 0 → (⟨r, hr⟩ : I) = 0 := fun _ _ e =>
      Subtype.ext e
    erw [z0 _ _ h0, z0 _ _ (Int.fract_neg_eq_zero.2 h0), unitInterval.symm_zero, A.source,
      A.target]
  · refine congrArg A (Subtype.ext ?_)
    simp [Int.fract_neg h0]

variable {π : EuclideanPlane → S}

/-- Loops conjugate along a path are joined by a motion of loops along it. -/
theorem exists_loopMotion (hπ : IsCoveringMap π) {z : EuclideanPlane} (hz : π z = x)
    (c : Path x x') (h : (A.trans c).Homotopic (c.trans A')) :
    ∃ P : I → ℝ → S, Continuous (fun y : I × ℝ => P y.1 y.2) ∧ (∀ u s, P u (s + 1) = P u s) ∧
      (∀ u, P u 0 = c u) ∧ P 0 = periodicLoop A ∧ P 1 = periodicLoop A' := by
  obtain ⟨γ, hγ, hγ0⟩ := hπ.exists_path_lifts c.toContinuousMap z (by simp [hz])
  obtain ⟨L, hL, hL0⟩ := hπ.exists_path_lifts A.toContinuousMap z (by simp [hz])
  have hπ' := fun t => congrFun hγ t
  have hπL := fun t => congrFun hL t
  obtain ⟨γ', hγ', hγ'0⟩ := hπ.exists_path_lifts c.toContinuousMap (L 1)
    (by simpa using (hπL 1).symm)
  obtain ⟨L', hL', hL'0⟩ := hπ.exists_path_lifts A'.toContinuousMap (γ 1)
    (by simpa using (hπ' 1).symm)
  have hπγ' := fun t => congrFun hγ' t
  have hπL' := fun t => congrFun hL' t
  simp only [Function.comp_apply, Path.coe_toContinuousMap] at hπ' hπL hπγ' hπL'
  -- the four lifted sides close up
  let ρ : Path z (γ' 1) :=
    (⟨L, hL0, rfl⟩ : Path z (L 1)).trans ⟨γ', hγ'0, rfl⟩
  let ρ' : Path z (L' 1) :=
    (⟨γ, hγ0, rfl⟩ : Path z (γ 1)).trans ⟨L', hL'0, rfl⟩
  have hρ : ρ.toContinuousMap = hπ.liftPath (A.trans c).toContinuousMap z (by simp [hz]) := by
    rw [hπ.eq_liftPath_iff']
    refine ⟨funext fun t => ?_, ρ.source⟩
    simp only [ρ, Function.comp_apply, Path.coe_toContinuousMap, Path.trans_apply]
    split_ifs <;> simp [hπL, hπγ']
  have hρ' : ρ'.toContinuousMap = hπ.liftPath (c.trans A').toContinuousMap z (by simp [hz]) := by
    rw [hπ.eq_liftPath_iff']
    refine ⟨funext fun t => ?_, ρ'.source⟩
    simp only [ρ', Function.comp_apply, Path.coe_toContinuousMap, Path.trans_apply]
    split_ifs <;> simp [hπ', hπL']
  have hend : γ' 1 = L' 1 := by
    have := hπ.liftPath_apply_one_eq_of_homotopicRel h z (by simp [hz]) (by simp [hz])
    rw [← hρ, ← hρ'] at this
    simpa using this
  -- fill in by straight interpolation
  let Z : I → ℝ → EuclideanPlane := fun u s =>
    (1 - (u : ℝ)) • L (projIcc 0 1 zero_le_one s) + (u : ℝ) • L' (projIcc 0 1 zero_le_one s) +
      (1 - s) • (γ u - (1 - (u : ℝ)) • γ 0 - (u : ℝ) • γ 1) +
      s • (γ' u - (1 - (u : ℝ)) • γ' 0 - (u : ℝ) • γ' 1)
  have hZ : Continuous fun y : I × ℝ => Z y.1 y.2 := by
    have hp : Continuous fun y : I × ℝ => projIcc (0 : ℝ) 1 zero_le_one y.2 :=
      continuous_projIcc.comp continuous_snd
    have hu : Continuous fun y : I × ℝ => (y.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    simp only [Z]
    fun_prop
  have hZ0 : ∀ u, Z u 0 = γ u := fun u => by
    have e0 : projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) := projIcc_left _
    simp only [Z, e0, hL0, hL'0, hγ0, sub_zero, one_smul, zero_smul, add_zero]
    module
  have hZ1 : ∀ u, Z u 1 = γ' u := fun u => by
    have e1 : projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : I) := projIcc_right _
    simp only [Z, e1, ← hend, hγ'0, sub_self, one_smul, zero_smul, add_zero]
    module
  refine ⟨fun u s => π (Z u (Int.fract s)), ?_, fun u s => by simp, fun u => ?_, ?_, ?_⟩
  · exact ContinuousOn.comp_fract (s := fun y : I × ℝ => y.2) (f := fun y s => π (Z y.1 s))
      ((hπ.continuous.comp (hZ.comp ((continuous_fst.comp continuous_fst).prodMk
        continuous_snd))).continuousOn) continuous_snd
      fun y => by rw [hZ0, hZ1, hπ', hπγ']
  · simp [hZ0, hπ']
  · funext s
    have hs : projIcc (0 : ℝ) 1 zero_le_one (Int.fract s) =
        ⟨Int.fract s, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ :=
      projIcc_of_mem _ _
    simp [Z, hs, hπL, periodicLoop]
  · funext s
    have hs : projIcc (0 : ℝ) 1 zero_le_one (Int.fract s) =
        ⟨Int.fract s, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ :=
      projIcc_of_mem _ _
    simp [Z, hs, hπL', periodicLoop]

/-- A map to the circle whose real lifts along a loop rise by `2πn` turns `n` times along it. -/
theorem turnsAlong_periodicLoop {f : C(S, Circle)} {n : ℤ} (hc : Continuous (periodicLoop A))
    (hf : ∀ L : C(I, ℝ), (∀ t, Circle.exp (L t) = f (A t)) → L 1 = L 0 + 2 * Real.pi * n) :
    TurnsAlong f (periodicLoop A) n := by
  obtain ⟨r, hr⟩ := Circle.exp_surjective (f (periodicLoop A 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (f.comp ⟨_, hc⟩) 0 r hr
  refine ⟨L, L.continuous, congrFun hL, ?_⟩
  have := hf (L.comp ⟨Subtype.val, continuous_subtype_val⟩) fun t => by
    simpa [periodicLoop_apply] using congrFun hL (t : ℝ)
  simpa using this

/-- Crossings conjugate along one path, told apart by two maps to the circle: the lifted
coordinates have one sense. -/
theorem IsCrossing.exists_lifts_iff (h : IsCrossing e A B) (h' : IsCrossing e' A' B')
    (hπ : IsCoveringMap π) {z : EuclideanPlane} (hz : π z = x) (c : Path x x')
    (hA : (A.trans c).Homotopic (c.trans A')) (hB : (B.trans c).Homotopic (c.trans B'))
    {f : Fin 2 → C(S, Circle)}
    (hfA : ∀ i, ∀ L : C(I, ℝ), (∀ t, Circle.exp (L t) = f i (A t)) →
      L 1 = L 0 + 2 * Real.pi * ((if i = 0 then 1 else 0 : ℤ) : ℝ))
    (hfB : ∀ i, ∀ L : C(I, ℝ), (∀ t, Circle.exp (L t) = f i (B t)) →
      L 1 = L 0 + 2 * Real.pi * ((if i = 1 then 1 else 0 : ℤ) : ℝ)) :
    ∃ G G' : EuclideanPlane → EuclideanPlane, IsOpenEmbedding G ∧ IsOpenEmbedding G' ∧ G 0 = z ∧
      (∀ v, π (G v) = e v) ∧ (∀ v, π (G' v) = e' v) ∧
        (IsOrientationPreservingAt G 0 ↔ IsOrientationPreservingAt G' 0) := by
  obtain ⟨P, hP, hP1, hPc, hP0, hPe⟩ := exists_loopMotion hπ hz c hA
  obtain ⟨Q, hQ, hQ1, hQc, hQ0, hQe⟩ := exists_loopMotion hπ hz c hB
  have cA : Continuous (periodicLoop A) := hP0 ▸ hP.comp (Continuous.prodMk_right 0)
  have cB : Continuous (periodicLoop B) := hQ0 ▸ hQ.comp (Continuous.prodMk_right 0)
  have one : ∀ {y : S} {e : EuclideanPlane → S} {C D : Path y y}, IsCrossing e C D →
      ∀ s t, periodicLoop C s = periodicLoop D t → (∃ n : ℤ, s = n) ∧ ∃ m : ℤ, t = m := by
    intro y e C D hc s t hst
    have hy : periodicLoop C s = y :=
      hc.range_inter.subset ⟨mem_range_self _, hst ▸ mem_range_self _⟩
    have key : ∀ (E : Path y y) (r : ℝ), InjOn E {t | t ≠ 1} → periodicLoop E r = y →
        ∃ n : ℤ, r = n := fun E r hE hr => by
      let w : I := ⟨Int.fract r, Int.fract_nonneg r, (Int.fract_lt_one r).le⟩
      have hw : w = 0 := hE (x₁ := w) (x₂ := 0)
        (fun e => (Int.fract_lt_one r).ne (congrArg Subtype.val e)) zero_ne_one
        (hr.trans E.source.symm)
      exact ⟨⌊r⌋, sub_eq_zero.1 ((Int.self_sub_floor r).trans (congrArg Subtype.val hw))⟩
    exact ⟨key C s hc.injOn_left hy, key D t hc.injOn_right (hst ▸ hy)⟩
  have pos := fun {y : S} (C : Path y y) {P : S → Prop} => eventually_periodicLoop_pos C (P := P)
  have neg := fun {y : S} (C : Path y y) {P : S → Prop} => eventually_periodicLoop_neg C (P := P)
  refine exists_lifts_isOrientationPreservingAt_iff hπ hP hQ hP1 hQ1
    (fun u => (hPc u).trans (hQc u).symm) (f₁ := f 0) (f₂ := f 1)
    (hP0 ▸ turnsAlong_periodicLoop cA (hfA 0)) (hQ0 ▸ turnsAlong_periodicLoop cB (hfB 0))
    (hP0 ▸ turnsAlong_periodicLoop cA (hfA 1)) (hQ0 ▸ turnsAlong_periodicLoop cB (hfB 1))
    ?_ (by rw [hPc, c.source, hz]) h.isOpenEmbedding h'.isOpenEmbedding
    (by rw [hPc, c.source, h.map_zero]) (by rw [hPc, c.target, h'.map_zero]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro u (rfl | rfl) s t hst
    · exact one h s t (by rwa [← hP0, ← hQ0])
    · exact one h' s t (by rwa [← hPe, ← hQe])
  · rw [hP0]
    exact pos A (P := fun y => ∃ a > (0 : ℝ), y = e (EuclideanSpace.single 0 a))
      (h.axes.mono fun _ h => h.1)
  · rw [hP0]
    exact neg A (P := fun y => ∃ a < (0 : ℝ), y = e (EuclideanSpace.single 0 a))
      (h.axes.mono fun _ h => h.2.1)
  · rw [hQ0]
    exact pos B (P := fun y => ∃ a > (0 : ℝ), y = e (EuclideanSpace.single 1 a))
      (h.axes.mono fun _ h => h.2.2.1)
  · rw [hQ0]
    exact neg B (P := fun y => ∃ a < (0 : ℝ), y = e (EuclideanSpace.single 1 a))
      (h.axes.mono fun _ h => h.2.2.2)
  · rw [hPe]
    exact pos A' (P := fun y => ∃ a > (0 : ℝ), y = e' (EuclideanSpace.single 0 a))
      (h'.axes.mono fun _ h => h.1)
  · rw [hPe]
    exact neg A' (P := fun y => ∃ a < (0 : ℝ), y = e' (EuclideanSpace.single 0 a))
      (h'.axes.mono fun _ h => h.2.1)
  · rw [hQe]
    exact pos B' (P := fun y => ∃ a > (0 : ℝ), y = e' (EuclideanSpace.single 1 a))
      (h'.axes.mono fun _ h => h.2.2.1)
  · rw [hQe]
    exact neg B' (P := fun y => ∃ a < (0 : ℝ), y = e' (EuclideanSpace.single 1 a))
      (h'.axes.mono fun _ h => h.2.2.2)

end Canon

end
