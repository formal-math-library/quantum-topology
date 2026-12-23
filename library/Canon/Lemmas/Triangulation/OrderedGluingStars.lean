/-
Small stars of points of an ordered gluing.
-/
import Canon.Lemmas.Triangulation.OrderedGluingSpace

/-!
# Small stars in a glued space

A small closed ball about each of the finitely many points identified with a given point is
carried by the gluing steps to such balls, distances being preserved. The part of a side near a
point with two nonzero coordinates stays connected and dense without this point.

## Main results

* `OrderedGluing.dist_map_le`
* `OrderedGluing.exists_radius`: a radius at which the balls behave.
* `OrderedGluing.isPreconnected_and_dense_punctured`
-/

noncomputable section

open Set Topology Filter

namespace stdSimplex

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Maps that agree on the support give the same image. -/
theorem map_congr {φ ψ : ι → κ} {z : stdSimplex ℝ ι}
    (h : EqOn φ ψ (Function.support (z : ι → ℝ))) : map φ z = map ψ z := by
  refine Subtype.ext (funext fun c => ?_)
  show map φ z c = map ψ z c
  simp only [map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : (z : ι → ℝ) a = 0
  · split_ifs <;> first | rfl | exact ha | exact ha.symm
  · rw [h ha]

/-- A map that is injective on two supports does not increase distances. -/
theorem dist_map_le {φ : ι → κ} {s : Set ι} (hφ : InjOn φ s) {z w : stdSimplex ℝ ι}
    (hz : Function.support (z : ι → ℝ) ⊆ s) (hw : Function.support (w : ι → ℝ) ⊆ s) :
    dist (map φ z) (map φ w) ≤ dist z w := by
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_pi_le_iff dist_nonneg]
  intro c
  by_cases hc : c ∈ φ '' s
  · obtain ⟨a, ha, rfl⟩ := hc
    show dist (map φ z (φ a)) (map φ w (φ a)) ≤ _
    rw [map_apply_of_injOn hφ hz ha, map_apply_of_injOn hφ hw ha]
    exact dist_le_pi_dist (z : ι → ℝ) (w : ι → ℝ) a
  · have h : ∀ u : stdSimplex ℝ ι, Function.support (u : ι → ℝ) ⊆ s → map φ u c = 0 :=
      fun u hu => by
        by_contra h
        exact hc (image_mono hu (support_map φ u ▸ h))
    show dist (map φ z c) (map φ w c) ≤ _
    rw [h z hz, h w hw, dist_self]
    exact dist_nonneg

end stdSimplex

namespace OrderedGluing

variable {K : OrderedGluing}

/-- The points identified with a point. -/
def fiber (K : OrderedGluing) (t : Fin K.numTet) (x : stdSimplex ℝ (Fin 4)) :
    Set (Fin K.numTet × stdSimplex ℝ (Fin 4)) :=
  {a | K.toSpace t x = K.toSpace a.1 a.2}

/-- Only finitely many points are identified with one point. -/
theorem finite_fiber (t : Fin K.numTet) (x : stdSimplex ℝ (Fin 4)) : (K.fiber t x).Finite :=
  (finite_range fun p : Fin K.numTet × (Fin 4 → Fin 4) => (p.1, stdSimplex.map p.2 x)).subset
    fun a ha => by
    obtain ⟨φ, -, hφ⟩ := toSpace_eq_toSpace_iff_exists_isTransfer.1 ha
    exact ⟨(a.1, φ), Prod.ext rfl hφ.symm⟩

/-- Two transfers to one point agree on the support. -/
theorem IsTransfer.eqOn {t t' t'' : Fin K.numTet} {φ ψ : Fin 4 → Fin 4}
    {x : stdSimplex ℝ (Fin 4)}
    (hφ : K.IsTransfer t t' φ (Function.support (x : Fin 4 → ℝ)))
    (hψ : K.IsTransfer t t'' ψ (Function.support (x : Fin 4 → ℝ)))
    (h : stdSimplex.map φ x = stdSimplex.map ψ x) :
    EqOn φ ψ (Function.support (x : Fin 4 → ℝ)) := by
  have hr : range ((Function.support (x : Fin 4 → ℝ)).domRestrict φ) =
      range ((Function.support (x : Fin 4 → ℝ)).domRestrict ψ) := by
    rw [Set.range_domRestrict, Set.range_domRestrict, ← stdSimplex.support_map,
      ← stdSimplex.support_map, h]
  have := (StrictMono.range_inj (f := (Function.support (x : Fin 4 → ℝ)).domRestrict φ)
    (g := (Function.support (x : Fin 4 → ℝ)).domRestrict ψ)
    (fun a b hab => hφ.strictMonoOn a.2 b.2 hab) fun a b hab => hψ.strictMonoOn a.2 b.2 hab).1 hr
  exact fun a ha => congrFun this ⟨a, ha⟩

/-- **A good radius.** For all small radii the nonzero coordinates of identified points exceed
twice the radius, two of them in one tetrahedron are more than twice the radius apart, and their
balls lie in a given neighbourhood. -/
theorem exists_radius (t : Fin K.numTet) (x : stdSimplex ℝ (Fin 4))
    {U : Set (Fin K.numTet × stdSimplex ℝ (Fin 4))} (hU : IsOpen U)
    (hfU : K.fiber t x ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ c ∈ K.fiber t x,
      (∀ j, c.2 j ≠ 0 → 2 * r < c.2 j) ∧
      (∀ z, dist z c.2 ≤ r → (c.1, z) ∈ U) ∧
      ∀ c' ∈ K.fiber t x, c'.1 = c.1 → c'.2 ≠ c.2 → 2 * r < dist c'.2 c.2 := by
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c ∈ K.fiber t x,
      (∀ j, c.2 j ≠ 0 → 2 * r < c.2 j) ∧
      (∀ z, dist z c.2 ≤ r → (c.1, z) ∈ U) ∧
      ∀ c' ∈ K.fiber t x, c'.1 = c.1 → c'.2 ≠ c.2 → 2 * r < dist c'.2 c.2 := by
    have hlt : ∀ {d : ℝ}, 0 < d → ∀ᶠ r in 𝓝[>] (0 : ℝ), 2 * r < d := fun {d} hd =>
      eventually_nhdsWithin_of_eventually_nhds
        ((eventually_lt_nhds (half_pos hd)).mono fun r hr => by linarith)
    refine (finite_fiber t x).eventually_all.2 fun c hc => ?_
    refine (eventually_all.2 fun j => ?_).and (Filter.Eventually.and ?_
      ((finite_fiber t x).eventually_all.2 fun c' _ => ?_))
    · rcases eq_or_ne (c.2 j) 0 with h | h
      · exact .of_forall fun r hr => absurd h hr
      · exact (hlt ((stdSimplex.zero_le c.2 j).lt_of_ne' h)).mono fun r hr _ => hr
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hU.preimage (Continuous.prodMk_right c.1)) c.2
        (hfU hc)
      refine (hlt hδ).and self_mem_nhdsWithin |>.mono fun r hr z hz => hball ?_
      have h0 : (0 : ℝ) < r := hr.2
      exact lt_of_le_of_lt hz (by linarith [hr.1])
    · rcases eq_or_ne c'.2 c.2 with h | h
      · exact .of_forall fun r _ h' => absurd h h'
      · exact (hlt (dist_pos.2 h)).mono fun r hr _ _ => hr
  obtain ⟨r, hr, hr'⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨r, hr', hr⟩

/-- A gluing step from near an identified point leads near an identified point, through a transfer
of the side. -/
theorem exists_transfer_near {t : Fin K.numTet} {x : stdSimplex ℝ (Fin 4)}
    {c : Fin K.numTet × stdSimplex ℝ (Fin 4)} (hc : c ∈ K.fiber t x) {r : ℝ}
    (hr : ∀ j, c.2 j ≠ 0 → r < c.2 j) {z : stdSimplex ℝ (Fin 4)} (hz : dist z c.2 ≤ r)
    {b : Fin K.numTet × stdSimplex ℝ (Fin 4)} (h : K.GlueStep (c.1, z) b) :
    ∃ i φ, c.2 i = 0 ∧ z i = 0 ∧ K.IsTransfer c.1 b.1 φ {j | j ≠ i} ∧
      b.2 = stdSimplex.map φ z ∧ (b.1, stdSimplex.map φ c.2) ∈ K.fiber t x ∧
      dist b.2 (stdSimplex.map φ c.2) ≤ dist z c.2 := by
  obtain ⟨i, hi, hb, hj⟩ := h
  obtain ⟨φ, hφ, hmap⟩ := exists_isTransfer_side (K := K) c.1 i
  have hb2 : b.2 = stdSimplex.map φ z := hmap z b.2 hi hj
  have hci : c.2 i = 0 := by
    by_contra h0
    have h1 := dist_le_pi_dist (z : Fin 4 → ℝ) (c.2 : Fin 4 → ℝ) i
    rw [Real.dist_eq, show (z : Fin 4 → ℝ) i = 0 from hi, zero_sub, abs_neg,
      abs_of_nonneg (stdSimplex.zero_le c.2 i)] at h1
    exact absurd (hr i h0) (not_lt.2 (h1.trans hz))
  have hs : ∀ w : stdSimplex ℝ (Fin 4), w i = 0 →
      Function.support (w : Fin 4 → ℝ) ⊆ {j | j ≠ i} := fun w hw j hj' (e : j = i) =>
    hj' (e ▸ hw)
  rw [← hb] at hφ
  exact ⟨i, φ, hci, hi, hφ, hb2, hc.trans (hφ.toSpace_map c.2 (hs _ hci)),
    hb2 ▸ stdSimplex.dist_map_le hφ.strictMonoOn.injOn (hs _ hi) (hs _ hci)⟩

/-- **The punctured side.** Near a point of a side with two nonzero coordinates, both larger than
twice the radius, the side without this point is preconnected, and dense. -/
theorem isPreconnected_and_dense_punctured (x : stdSimplex ℝ (Fin 4)) (i a b : Fin 4)
    (hab : a ≠ b) (hi : x i = 0) {r : ℝ} (hr : 0 < r) (ha : 2 * r < x a) (hb : 2 * r < x b) :
    IsPreconnected {w : {w : stdSimplex ℝ (Fin 4) // w i = 0 ∧ dist w x ≤ r} | w.1 ≠ x} ∧
      Dense {w : {w : stdSimplex ℝ (Fin 4) // w i = 0 ∧ dist w x ≤ r} | w.1 ≠ x} := by
  have hai : a ≠ i := fun e => by rw [e, hi] at ha; linarith
  have hbi : b ≠ i := fun e => by rw [e, hi] at hb; linarith
  have key : ∀ i a b : Fin 4, a ≠ b → a ≠ i → b ≠ i → ∃ c : Fin 4, c ≠ a ∧ c ≠ b ∧ c ≠ i ∧
      ∀ j, j = a ∨ j = b ∨ j = c ∨ j = i := by
    intro i a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> decide
  obtain ⟨c, hca, hcb, hci, hall⟩ := key i a b hab hai hbi
  set Y : Set (Fin 4 → ℝ) := stdSimplex ℝ (Fin 4) ∩ {f | f i = 0} ∩
    Metric.closedBall (x : Fin 4 → ℝ) r
  have hY : Convex ℝ Y := ((convex_stdSimplex ℝ _).inter
    (convex_hyperplane (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).isLinear 0)).inter
    (convex_closedBall _ _)
  -- the point moved by `(u, v)` at `a` and `b`
  let move : ℝ → ℝ → Fin 4 → ℝ := fun u v j =>
    (x : Fin 4 → ℝ) j +
      ((if j = a then u else 0) + (if j = b then v else 0) + if j = c then -u - v else 0)
  have hmove : ∀ u v : ℝ, |u| ≤ r → |v| ≤ r → |u + v| ≤ r → 0 ≤ x c - u - v →
      move u v ∈ Y := fun u v hu hv huv hc0 => by
    refine ⟨⟨⟨fun j => ?_, ?_⟩, ?_⟩, ?_⟩
    · rcases hall j with h | h | h | h <;>
        simp [move, h, hab, hab.symm, hca, hcb, hca.symm, hcb.symm, hai.symm, hbi.symm,
          hci.symm, hi] <;>
        linarith [abs_le.1 hu, abs_le.1 hv]
    · simp only [move, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [stdSimplex.sum_eq_one x]
      ring
    · simp [move, hai.symm, hbi.symm, hci.symm, hi]
    · rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]
      intro j
      rcases hall j with h | h | h | h <;>
        simp [move, h, hab, hab.symm, hca, hcb, hca.symm, hcb.symm, hai.symm, hbi.symm,
          hci.symm, hr.le, hu, hv] <;>
        linarith [abs_le.1 huv, show |-u - v| ≤ r by rwa [← neg_add', abs_neg]]
  have hxY : (x : Fin 4 → ℝ) ∈ Y := ⟨⟨x.2, hi⟩, Metric.mem_closedBall_self hr.le⟩
  let A : Fin 4 → Set (Fin 4 → ℝ) := fun j => Y ∩ {f | (x : Fin 4 → ℝ) j < f j}
  let B : Fin 4 → Set (Fin 4 → ℝ) := fun j => Y ∩ {f | f j < (x : Fin 4 → ℝ) j}
  have hconv : ∀ j, IsPreconnected (A j) ∧ IsPreconnected (B j) := fun j =>
    ⟨(hY.inter (convex_halfSpace_gt
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).isLinear _)).isPreconnected,
    (hY.inter (convex_halfSpace_lt
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).isLinear _)).isPreconnected⟩
  have hU : Y \ {(x : Fin 4 → ℝ)} = A a ∪ B b ∪ B a ∪ A b := by
    ext f
    constructor
    · rintro ⟨hf, hne⟩
      rcases lt_trichotomy (f a) ((x : Fin 4 → ℝ) a) with h | h | h
      · exact Or.inl (Or.inr ⟨hf, h⟩)
      · rcases lt_trichotomy (f b) ((x : Fin 4 → ℝ) b) with h' | h' | h'
        · exact Or.inl (Or.inl (Or.inr ⟨hf, h'⟩))
        · refine absurd (funext fun j => ?_) hne
          have hfi : f i = 0 := hf.1.2
          have hsum := hf.1.1.2
          have hxsum := stdSimplex.sum_eq_one x
          have huniv : (Finset.univ : Finset (Fin 4)) = {a, b, c, i} := by
            ext j; simpa using hall j
          rw [huniv, Finset.sum_insert (by simp [hab, hca.symm, hai]),
            Finset.sum_insert (by simp [hcb.symm, hbi]), Finset.sum_insert (by simp [hci]),
            Finset.sum_singleton] at hsum hxsum
          rcases hall j with rfl | rfl | rfl | rfl
          · exact h
          · exact h'
          · linarith
          · exact hfi.trans hi.symm
        · exact Or.inr ⟨hf, h'⟩
      · exact Or.inl (Or.inl (Or.inl ⟨hf, h⟩))
    · rintro (((⟨hf, h⟩ | ⟨hf, h⟩) | ⟨hf, h⟩) | ⟨hf, h⟩) <;>
        exact ⟨hf, fun e => absurd h (by rw [mem_singleton_iff.1 e]; simp)⟩
  have hε : |r / 2| ≤ r := by rw [abs_of_pos (half_pos hr)]; linarith
  have hxc := stdSimplex.zero_le x c
  have hpre : IsPreconnected (Y \ {(x : Fin 4 → ℝ)}) := by
    rw [hU]
    have h1 := hmove (r / 2) (-(r / 2)) hε (by rwa [abs_neg]) (by simp [hr.le]) (by linarith)
    have h2 := hmove (-(r / 2)) (-(r / 2)) (by rwa [abs_neg]) (by rwa [abs_neg])
      (by rw [← neg_add, abs_neg, add_halves, abs_of_pos hr]) (by linarith)
    have h3 := hmove (-(r / 2)) (r / 2) (by rwa [abs_neg]) hε (by simp [hr.le]) (by linarith)
    refine IsPreconnected.union' ⟨move (-(r / 2)) (r / 2), Or.inr ⟨h3, ?_⟩, h3, ?_⟩
      (IsPreconnected.union' ⟨move (-(r / 2)) (-(r / 2)), Or.inr ⟨h2, ?_⟩, h2, ?_⟩
        (IsPreconnected.union' ⟨move (r / 2) (-(r / 2)), ⟨h1, ?_⟩, h1, ?_⟩
          (hconv a).1 (hconv b).2) (hconv a).2) (hconv b).1 <;>
      simp [move, hab, hab.symm, hca.symm, hcb.symm, hr]
  have himage : (fun w : {w : stdSimplex ℝ (Fin 4) // w i = 0 ∧ dist w x ≤ r} =>
      (w.1 : Fin 4 → ℝ)) '' {w | w.1 ≠ x} = Y \ {(x : Fin 4 → ℝ)} := by
    ext f
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ ⟨⟨⟨w.1.2, w.2.1⟩, w.2.2⟩, fun h => hw (Subtype.ext h)⟩,
      fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ =>
        ⟨⟨⟨f, h1⟩, h2, h3⟩, fun e => h4 (congrArg Subtype.val e), rfl⟩⟩
  have hind : IsInducing (fun w : {w : stdSimplex ℝ (Fin 4) // w i = 0 ∧ dist w x ≤ r} =>
      (w.1 : Fin 4 → ℝ)) := IsInducing.subtypeVal.comp IsInducing.subtypeVal
  refine ⟨hind.isPreconnected_image.1 (himage ▸ hpre), fun w => ?_⟩
  rw [hind.closure_eq_preimage_closure_image, himage, mem_preimage]
  by_cases hw : w.1 = x
  · rw [hw]
    refine mem_closure_of_tendsto (f := fun n : ℕ => move (r / (n + 2)) (-(r / (n + 2))))
      (b := atTop) ?_ (.of_forall fun n => ?_)
    · rw [tendsto_pi_nhds]
      intro j
      have h0 : Tendsto (fun n : ℕ => r / (n + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      rcases hall j with h | h | h | h <;>
        simp [move, h, hab, hab.symm, hca, hcb, hca.symm, hcb.symm, hai.symm, hbi.symm, hci.symm]
      · simpa using h0.const_add ((x : Fin 4 → ℝ) a)
      · simpa using h0.neg.const_add ((x : Fin 4 → ℝ) b)
    · have hn : 0 < r / (n + 2 : ℝ) := div_pos hr (by positivity)
      have hn' : |r / (n + 2 : ℝ)| ≤ r := by
        rw [abs_of_pos hn, div_le_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      refine ⟨hmove _ _ hn' (by rwa [abs_neg]) (by simp [hr.le]) (by linarith), fun e => ?_⟩
      have := congrFun (mem_singleton_iff.1 e) a
      simp [move, hab, hca.symm] at this
      rcases this with h | h
      · exact hr.ne' h
      · exact absurd h (ne_of_gt (by positivity))
  · exact subset_closure ⟨⟨⟨w.1.2, w.2.1⟩, w.2.2⟩, fun h => hw (Subtype.ext h)⟩

end OrderedGluing

end
