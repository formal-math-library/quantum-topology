import Canon.Lemmas.DefectTQFT.Gray.PiecewiseAffine
import Canon.Lemmas.StatementNotions.PLPolytope.Polyhedron
import Canon.StatementNotions.PLHomeo

/-!
# Cones over polytopes

Adding to a polytope a point of its affine span does not change it up to piecewise-linear
homeomorphism: one pushes along the lines through the new point and a point of the polytope.

## Main results

* `PLBlob.PLHomeo.ofPiecewiseAffine`: homeomorphisms given by piecewise affine maps.
* `PLBlob.IsPolyhedron.exists_top`: the distance to the top of a polytope is piecewise affine.
* `PLBlob.IsPolytope.nonempty_plHomeo_convexHull_insert`: the cone over a polytope.
-/

open Set

noncomputable section

namespace PLBlob

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

open DefectTQFT (IsPiecewiseAffine)

theorem isPL_of_isPiecewiseAffine {P : Set V} {Q : Set W} {f : V → W} (hf : IsPiecewiseAffine f)
    (h : MapsTo f P Q) : IsPL (h.restrict f P Q) := by
  obtain ⟨A, hA⟩ := hf.exists_finset
  exact isPL_iff.2 ⟨hf.continuous.restrict h, fun x => ⟨univ, Filter.univ_mem, A, fun y _ => hA y⟩⟩

/-- The homeomorphism given by piecewise affine maps that are inverse to each other. -/
def PLHomeo.ofPiecewiseAffine {P : Set V} {Q : Set W} {f : V → W} {g : W → V}
    (hf : IsPiecewiseAffine f) (hg : IsPiecewiseAffine g) (hP : MapsTo f P Q) (hQ : MapsTo g Q P)
    (hgf : ∀ x ∈ P, g (f x) = x) (hfg : ∀ y ∈ Q, f (g y) = y) : PLHomeo P Q where
  toFun := hP.restrict f P Q
  invFun := hQ.restrict g Q P
  left_inv x := Subtype.ext (hgf x x.2)
  right_inv y := Subtype.ext (hfg y y.2)
  continuous_toFun := hf.continuous.restrict hP
  continuous_invFun := hg.continuous.restrict hQ
  isPL_toFun := isPL_of_isPiecewiseAffine hf hP
  isPL_invFun := isPL_of_isPiecewiseAffine hg hQ

variable [FiniteDimensional ℝ V] {P : Set V}

/-- The distance to the top of a bounded polyhedron, in a given direction, is the restriction of a
piecewise affine function. -/
theorem IsPolyhedron.exists_top (hP : IsPolyhedron P) (hb : Bornology.IsBounded P)
    (hne : P.Nonempty) {u : V} (hu : u ≠ 0) :
    ∃ τ : V → ℝ, IsPiecewiseAffine τ ∧ (∀ x t, τ (x + t • u) = τ x - t) ∧
      ∀ x ∈ P, ∀ t, 0 ≤ t → (x + t • u ∈ P ↔ t ≤ τ x) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  obtain ⟨p, hp⟩ := hne
  let T := S.filter fun l => l.linear u < 0
  have hT : T.Nonempty := by
    by_contra hT
    refine hu (eq_zero_of_forall_add_smul_mem hb (x := p) fun t ht l hl => ?_)
    have h : ¬ l.linear u < 0 := fun h => hT ⟨l, Finset.mem_filter.2 ⟨hl, h⟩⟩
    rw [affineMap_add_smul]
    exact add_nonneg (hp l hl) (mul_nonneg ht (not_lt.1 h))
  let τ (x : V) : ℝ := T.inf' hT fun l => l x / -l.linear u
  have hτ (x : V) (t : ℝ) : t ≤ τ x ↔ ∀ l ∈ T, 0 ≤ l (x + t • u) := by
    refine (Finset.le_inf'_iff _ _).trans (forall₂_congr fun l hl => ?_)
    have h := (Finset.mem_filter.1 hl).2
    rw [le_div_iff₀ (neg_pos.2 h), affineMap_add_smul]
    constructor <;> intro <;> linarith
  refine ⟨τ, ⟨?_, ?_⟩, fun x t => ?_, fun x hx t ht => ?_⟩
  · exact Continuous.finset_inf'_apply _ fun l _ =>
      l.continuous_of_finiteDimensional.div_const _
  · refine ⟨T.image fun l => (-l.linear u)⁻¹ • l, fun x => ?_⟩
    obtain ⟨l, hl, h⟩ := Finset.exists_mem_eq_inf' hT fun l => l x / -l.linear u
    exact ⟨_, Finset.mem_image_of_mem _ hl, h.trans (by simp [div_eq_inv_mul])⟩
  · refine eq_of_forall_le_iff fun a => ?_
    rw [hτ, le_sub_iff_add_le, hτ]
    simp only [add_assoc, ← add_smul, add_comm a]
  · rw [hτ]
    refine ⟨fun h l hl => h l (Finset.mem_filter.1 hl).1, fun h l hl => ?_⟩
    by_cases hlu : l.linear u < 0
    · exact h l (Finset.mem_filter.2 ⟨hl, hlu⟩)
    · rw [affineMap_add_smul]
      exact add_nonneg (hx l hl) (mul_nonneg ht (not_lt.1 hlu))

/-- Adding a point `v` to a polytope does not change it, if a line through `v` meets the polytope in
more than one point. -/
theorem IsPolytope.nonempty_plHomeo_convexHull_insert (hP : IsPolytope P) {o v : V} {ε : ℝ}
    (ho : o ∈ P) (hε : 0 < ε) (hε1 : ε ≤ 1) (hov : o + ε • (v - o) ∈ P) :
    Nonempty (PLHomeo P (convexHull ℝ (insert v P))) := by
  rcases eq_or_ne v o with rfl | hne
  · rw [insert_eq_of_mem ho, hP.convex.convexHull_eq]
    exact ⟨.refl P⟩
  obtain ⟨u, rfl⟩ : ∃ u, v = o + u := ⟨v - o, by simp⟩
  rw [add_sub_cancel_left] at hov
  have hu : u ≠ 0 := fun h => hne (by simp [h])
  have hPQ : P ⊆ convexHull ℝ (insert (o + u) P) :=
    (subset_insert _ _).trans (subset_convexHull ℝ _)
  have hb := hP.isCompact.isBounded
  have hQ := hP.isPolyhedron.convexHull_insert hb ⟨o, ho⟩ (o + u)
  obtain ⟨τ, hτ, hτu, hτP⟩ := hP.isPolyhedron.exists_top hb ⟨o, ho⟩ hu
  obtain ⟨σ, hσ, hσu, hσQ⟩ := hQ.exists_top (isBounded_convexHull.2 (hb.insert _))
    ⟨o, hPQ ho⟩ hu
  have hτ0 : ∀ x ∈ P, 0 ≤ τ x := fun x hx => (hτP x hx 0 le_rfl).1 (by simpa)
  have hσ0 : ∀ x ∈ convexHull ℝ (insert (o + u) P), 0 ≤ σ x := fun x hx =>
    (hσQ x hx 0 le_rfl).1 (by simpa)
  -- every point of the cone lies above a point of `P`
  have key : ∀ z ∈ convexHull ℝ (insert (o + u) P), ∃ q ∈ P, ∃ a, 0 ≤ a ∧ z = q + a • u ∧
      q + (a * ε) • u ∈ P := fun z hz => by
    rw [convexHull_insert ⟨o, ho⟩, hP.convex.convexHull_eq, convexJoin_singleton_left] at hz
    obtain ⟨q, hq, a, b, ha, hb, hab, rfl⟩ := mem_iUnion₂.1 hz
    refine ⟨a • o + b • q, hP.convex ho hq ha hb hab, a, ha, by module, ?_⟩
    convert hP.convex hov hq ha hb hab using 1
    module
  let r (x : V) : ℝ := max 0 (σ x - ε⁻¹ * τ x)
  let s (z : V) : ℝ := max 0 (ε * σ z - τ z)
  have hr : IsPiecewiseAffine r := (IsPiecewiseAffine.const 0).max (hσ.sub (hτ.const_mul _))
  have hs : IsPiecewiseAffine s := (IsPiecewiseAffine.const 0).max ((hσ.const_mul _).sub hτ)
  have hrs (x : V) : s (x + r x • u) = r x := by
    simp only [s, hσu, hτu]
    rcases le_total (σ x - ε⁻¹ * τ x) 0 with h | h
    · have hr : r x = 0 := max_eq_left h
      have : ε * σ x - τ x = ε * (σ x - ε⁻¹ * τ x) := by field_simp
      rw [hr, sub_zero, sub_zero, this, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hε.le h)]
    · have hr : r x = σ x - ε⁻¹ * τ x := max_eq_right h
      have : ε * (σ x - r x) - (τ x - r x) = r x := by rw [hr]; field_simp; ring
      rw [this, max_eq_right (hr ▸ h)]
  have hsr (z : V) : r (z + -s z • u) = s z := by
    simp only [r, hσu, hτu]
    rcases le_total (ε * σ z - τ z) 0 with h | h
    · have hs : s z = 0 := max_eq_left h
      have : σ z - ε⁻¹ * τ z = ε⁻¹ * (ε * σ z - τ z) := by field_simp
      rw [hs, neg_zero, sub_zero, sub_zero, this,
        max_eq_left (mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hε).le h)]
    · have hs : s z = ε * σ z - τ z := max_eq_right h
      have : σ z - -s z - ε⁻¹ * (τ z - -s z) = s z := by rw [hs]; field_simp; ring
      rw [this, max_eq_right (hs ▸ h)]
  refine ⟨.ofPiecewiseAffine (f := fun x => x + r x • u) (g := fun z => z + -s z • u)
    (IsPiecewiseAffine.id.add ((IsPiecewiseAffine.of_clm (.toSpanSingleton ℝ u)).comp hr))
    (IsPiecewiseAffine.id.add ((IsPiecewiseAffine.of_clm (.toSpanSingleton ℝ u)).comp hs.neg))
    (fun x hx => ?_) (fun z hz => ?_) (fun x _ => ?_) fun z _ => ?_⟩
  · refine (hσQ x (hPQ hx) (r x) (le_max_left _ _)).2 (max_le (hσ0 x (hPQ hx)) ?_)
    have := mul_nonneg (inv_pos.2 hε).le (hτ0 x hx)
    linarith
  · have hmem : ∀ q ∈ P, ∀ c : ℝ, 0 ≤ c → z + -s z • u = q + c • u → z + -s z • u ∈ P :=
      fun q hq c hc h => by
      have h0 : 0 ≤ τ (z + -s z • u) := by
        have := le_max_right 0 (ε * σ z - τ z)
        have := mul_nonneg hε.le (hσ0 z hz)
        rw [hτu]
        linarith
      rw [h, hτu, sub_nonneg] at h0
      exact h ▸ (hτP q hq c hc).2 h0
    obtain ⟨q, hq, a, ha, hz', -⟩ := key z hz
    rcases le_or_gt (s z) a with h | h
    · exact hmem q hq (a - s z) (sub_nonneg.2 h) (by linear_combination (norm := module) hz')
    obtain ⟨p, hp, b, hb, hw, hp'⟩ := key _ ((hσQ z hz (σ z) (hσ0 z hz)).2 le_rfl)
    have hz' : z = p + (b - σ z) • u := by linear_combination (norm := module) hw
    refine hmem p hp (b - σ z - s z) ?_ (by linear_combination (norm := module) hz')
    have h1 := (hτP p hp (b * ε) (by positivity)).1 hp'
    have h2 : τ z = τ p - (b - σ z) := by rw [← hτu, ← hz']
    have h3 : s z = ε * σ z - τ z := (max_choice _ _).resolve_left (ha.trans_lt h).ne'
    have h4 : 0 < (1 - ε) * (b - σ z) := by linarith
    have h5 := pos_of_mul_pos_right h4 (sub_nonneg.2 hε1)
    linarith [mul_pos hε h5]
  · simp only [hrs]
    module
  · simp only [hsr]
    module

end PLBlob

end
