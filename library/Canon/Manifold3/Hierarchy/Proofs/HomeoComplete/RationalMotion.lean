/-
Rational positions of the vertices of a subdivision.
-/
import Canon.Lemmas.NormalSurfaces.Haken.ListComponents
import Canon.Other.Proofs.Lemmas.Manifold.PL.GenericMotion
import Canon.Triangulation.PLEncoding
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Moving a subdivision to rational points

Rounding up the numerators moves the vertices of a subdivision of a listed complex to rational
points with the same supports, as near as wanted.  Near enough, the motion is a homeomorphism
close to the identity that keeps every closed face, and such a map is onto each of them: by a
contraction every point of a face has a preimage in the plane of the face, and the supports make
it lie in the face.

## Main results

* `NormalSurfaces.Haken.exists_image_face_iff`: images of faces given by lists;
* `NormalSurfaces.Haken.exists_rationalMotion`: the motion, for straight isotopies; it keeps the
  supports of the vertices;
* `NormalSurfaces.Haken.exists_isRationalSubdivision`: the rational subdivision alone.
-/

open Set Filter AbstractSimplicialComplex Manifold3 PLEncoding
open scoped Topology NNReal

namespace NormalSurfaces.Haken

section Rounding

variable {n : ℕ}

open Classical in
/-- The coordinates of a point of the simplex times a denominator, rounded up. -/
private noncomputable def numerators (D : ℕ) (v : Fin (n + 1) → ℝ) : List ℕ :=
  if v ∈ stdSimplex ℝ (Fin (n + 1)) then List.ofFn fun i => ⌈((D : ℝ) + 1) * v i⌉₊
  else List.replicate (n + 1) 1

open Classical in
/-- The rational position next to a point of the simplex. -/
private noncomputable def rounded (D : ℕ) (v : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  if v ∈ stdSimplex ℝ (Fin (n + 1)) then ratPoint n (numerators D v) else v

private theorem numerators_sum (D : ℕ) {v : Fin (n + 1) → ℝ}
    (hv : v ∈ stdSimplex ℝ (Fin (n + 1))) :
    ((numerators D v).sum : ℝ) = ∑ i, (⌈((D : ℝ) + 1) * v i⌉₊ : ℝ) := by
  rw [numerators, if_pos hv, List.sum_ofFn, Nat.cast_sum]

private theorem le_numerators_sum (D : ℕ) {v : Fin (n + 1) → ℝ}
    (hv : v ∈ stdSimplex ℝ (Fin (n + 1))) : (D : ℝ) + 1 ≤ ((numerators D v).sum : ℝ) := by
  rw [numerators_sum D hv]
  calc (D : ℝ) + 1 = ∑ i, ((D : ℝ) + 1) * v i := by rw [← Finset.mul_sum, hv.2, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.le_ceil _

private theorem numerators_spec (D : ℕ) (v : Fin (n + 1) → ℝ) :
    (numerators D v).length = n + 1 ∧ (numerators D v).sum ≠ 0 := by
  by_cases hv : v ∈ stdSimplex ℝ (Fin (n + 1))
  · refine ⟨by simp [numerators, if_pos hv], fun e => ?_⟩
    have := le_numerators_sum D hv
    rw [e, Nat.cast_zero] at this
    linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  · simp [numerators, if_neg hv]

private theorem rounded_apply (D : ℕ) {v : Fin (n + 1) → ℝ}
    (hv : v ∈ stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    rounded D v i = (⌈((D : ℝ) + 1) * v i⌉₊ : ℝ) / ((numerators D v).sum : ℝ) := by
  rw [rounded, if_pos hv, ratPoint]
  congr 2
  rw [numerators, if_pos hv, List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_ofFn]

/-- The rounded point has the support of the point. -/
private theorem rounded_mem (D : ℕ) {s : Finset (Fin (n + 1))} {v : Fin (n + 1) → ℝ}
    (hv : v ∈ closedFace s) : rounded D v ∈ closedFace s := by
  refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
  · rw [rounded_apply D hv.1]
    positivity
  · simp only [rounded_apply D hv.1, ← Finset.sum_div, ← numerators_sum D hv.1]
    exact div_self (Nat.cast_ne_zero.2 (numerators_spec D v).2)
  · simp [rounded_apply D hv.1, hv.2 i hi]

private theorem tendsto_rounded (v : Fin (n + 1) → ℝ) :
    Tendsto (fun D : ℕ => rounded D v) atTop (𝓝 v) := by
  by_cases hv : v ∈ stdSimplex ℝ (Fin (n + 1))
  swap
  · simp only [rounded, if_neg hv]
    exact tendsto_const_nhds
  refine tendsto_pi_nhds.2 fun i => ?_
  have hD : Tendsto (fun D : ℕ => (D : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hc : ∀ i, Tendsto (fun D : ℕ => (⌈((D : ℝ) + 1) * v i⌉₊ : ℝ) / ((D : ℝ) + 1)) atTop
      (𝓝 (v i)) := fun i =>
    ((tendsto_nat_ceil_mul_div_atTop (hv.1 i)).comp hD).congr fun D => by
      simp [mul_comm (v i)]
  have hsum : Tendsto (fun D : ℕ => ((numerators D v).sum : ℝ) / ((D : ℝ) + 1)) atTop (𝓝 1) := by
    have := tendsto_finsetSum Finset.univ fun i _ => hc i
    rw [hv.2] at this
    exact this.congr fun D => by rw [numerators_sum _ hv, Finset.sum_div]
  refine (((hc i).div hsum one_ne_zero).congr fun D => ?_).trans (by rw [div_one])
  rw [rounded_apply D hv]
  exact div_div_div_cancel_right₀ (by positivity) _ _

end Rounding

section Onto

variable {ι : Type*} [Fintype ι]

/-- The weights with the negative ones dropped, scaled down to sum at most one. -/
private noncomputable def clipped (x : ι → ℝ) : ι → ℝ :=
  fun i => max (x i) 0 / max 1 (∑ j, max (x j) 0)

private theorem dist_clipped_le (x y : ι → ℝ) :
    dist (clipped x) (clipped y) ≤ (1 + Fintype.card ι) * dist x y := by
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  set S := max 1 (∑ j, max (x j) 0)
  set T := max 1 (∑ j, max (y j) 0)
  have hS : 1 ≤ S := le_max_left _ _
  have hT : 1 ≤ T := le_max_left _ _
  have hp : ∀ j, |max (x j) 0 - max (y j) 0| ≤ dist x y := fun j =>
    (abs_max_sub_max_le_abs (x j) (y j) 0).trans (by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist x y j)
  have hST : |T - S| ≤ Fintype.card ι * dist x y := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (dist x y) fun j _ => ?_).trans (by simp)
    rw [abs_sub_comm]
    exact hp j
  have hle : max (y i) 0 ≤ T :=
    (Finset.single_le_sum (f := fun j => max (y j) 0) (fun j _ => le_max_right _ _)
      (Finset.mem_univ i)).trans (le_max_right _ _)
  rw [Real.dist_eq]
  show |max (x i) 0 / S - max (y i) 0 / T| ≤ _
  rw [show max (x i) 0 / S - max (y i) 0 / T =
    (max (x i) 0 - max (y i) 0) / S + max (y i) 0 / T * ((T - S) / S) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  rw [one_add_mul]
  refine add_le_add ?_ ?_
  · rw [abs_div, abs_of_pos (one_pos.trans_le hS)]
    exact (div_le_self (abs_nonneg _) hS).trans (hp i)
  · rw [abs_mul, abs_of_nonneg (div_nonneg (le_max_right _ _) (zero_le_one.trans hT)), abs_div,
      abs_of_pos (one_pos.trans_le hS)]
    exact (mul_le_of_le_one_left (by positivity) ((div_le_one (one_pos.trans_le hT)).2 hle)).trans
      ((div_le_self (abs_nonneg _) hS).trans hST)

/-- A map close to the identity that keeps the faces is onto every face. -/
private theorem surjOn_closedFace {G : (ι → ℝ) → ι → ℝ} {ε : ℝ≥0} {s : Finset ι}
    (hL : LipschitzWith ε fun x => G x - x) (hε : (ε : ℝ) * (1 + Fintype.card ι) < 1)
    (hmaps : MapsTo G (closedFace s) (closedFace s))
    (hzero : ∀ x ∈ closedFace s, ∀ i, x i = 0 → G x i = 0) :
    SurjOn G (closedFace s) (closedFace s) := by
  intro y hy
  set A : Set (ι → ℝ) := {x | ∑ i, x i = 1 ∧ ∀ i ∉ s, x i = 0}
  have hA : IsClosed A := by
    have e : A = {x | ∑ i, x i = 1} ∩ ⋂ i ∈ (s : Set ι)ᶜ, {x | x i = 0} := by
      ext x
      simp [A]
    rw [e]
    exact (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
      continuous_const).inter (isClosed_biInter fun i _ =>
        isClosed_eq (continuous_apply i) continuous_const)
  have hclip : ∀ x ∈ A, clipped x ∈ closedFace s := by
    rintro x ⟨hx1, hx0⟩
    have h1 : 1 ≤ ∑ j, max (x j) 0 := hx1.symm.le.trans
      (Finset.sum_le_sum fun j _ => le_max_left _ _)
    refine ⟨⟨fun i => by unfold clipped; positivity, ?_⟩, fun i hi => by simp [clipped, hx0 i hi]⟩
    simp only [clipped, ← Finset.sum_div, max_eq_right h1]
    exact div_self (one_pos.trans_le h1).ne'
  let Φ : A → A := fun x => ⟨y - (G (clipped x) - clipped x.1), by
    have h := hclip x x.2
    refine ⟨?_, fun i hi => ?_⟩
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hy.1.2, (hmaps h).1.2, h.1.2]
      norm_num
    · simp [hy.2 i hi, (hmaps h).2 i hi, h.2 i hi]⟩
  have hΦ : ContractingWith (ε * (1 + Fintype.card ι)) Φ := by
    refine ⟨NNReal.coe_lt_coe.1 (by push_cast; exact hε),
      LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_sub_left]
    refine (hL.dist_le_mul _ _).trans ?_
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (dist_clipped_le _ _) ε.2
  have : Nonempty A := ⟨⟨y, hy.1.2, hy.2⟩⟩
  have := hA.completeSpace_coe
  set x := ContractingWith.fixedPoint Φ hΦ
  have hfix : y - (G (clipped x.1) - clipped x.1) = x.1 :=
    congrArg Subtype.val hΦ.fixedPoint_isFixedPt
  have hnn : ∀ i, 0 ≤ x.1 i := fun i => by
    by_contra hi
    have hr : clipped x.1 i = 0 := by simp [clipped, max_eq_right (not_le.1 hi).le]
    have := congrFun hfix i
    simp [hr, hzero _ (hclip _ x.2) i hr] at this
    exact hi (this ▸ hy.1.1 i)
  have hr : clipped x.1 = x.1 := by
    funext i
    have : ∀ j, max (x.1 j) 0 = x.1 j := fun j => max_eq_left (hnn j)
    simp [clipped, this, x.2.1]
  rw [hr] at hfix
  exact ⟨x.1, ⟨⟨hnn, x.2.1⟩, x.2.2⟩, by rw [← sub_eq_zero]; linear_combination (norm := abel) -hfix⟩

end Onto

/-- Straight segments to a map near the identity that keeps the faces of a listed space map the
space onto itself one to one. -/
private theorem bijOn_segment {c : ℕ × List (List ℕ)}
    {G : (Fin (c.1 + 1) → ℝ) → Fin (c.1 + 1) → ℝ} {ε : ℝ≥0}
    (hLip : LipschitzWith ε fun x => G x - x)
    (hε : (ε : ℝ) * (1 + Fintype.card (Fin (c.1 + 1))) < 1)
    (hstd : ∀ x ∈ tetrahedraSpace c, G x ∈ stdSimplex ℝ (Fin (c.1 + 1)))
    (hmove : ∀ x ∈ tetrahedraSpace c, ∀ i, x i = 0 → G x i = 0) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    BijOn (fun x => x + u • (G x - x)) (tetrahedraSpace c) (tetrahedraSpace c) := by
  have hz : ∀ x ∈ tetrahedraSpace c, ∀ i, x i = 0 → (x + u • (G x - x)) i = 0 :=
    fun x hx i hi => by simp [hi, hmove x hx i hi]
  have hface : ∀ l ∈ c.2, closedFace (memberFace c l) ⊆ tetrahedraSpace c := fun l hl x hx =>
    mem_tetrahedraSpace_iff.2 ⟨l, hl, hx⟩
  have hmaps : ∀ l ∈ c.2, MapsTo (fun x => x + u • (G x - x))
      (closedFace (memberFace c l)) (closedFace (memberFace c l)) := fun l hl x hx =>
    ⟨(convex_stdSimplex ℝ _).add_smul_sub_mem hx.1 (hstd x (hface l hl hx)) hu,
      fun i hi => hz x (hface l hl hx) i (hx.2 i hi)⟩
  have hLu : LipschitzWith ε fun x => x + u • (G x - x) - x := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [add_sub_cancel_left, add_sub_cancel_left, dist_smul₀, Real.norm_of_nonneg hu.1]
    exact (mul_le_of_le_one_left dist_nonneg hu.2).trans (hLip.dist_le_mul x y)
  have hε1 : (ε : ℝ) < 1 :=
    (le_mul_of_one_le_right ε.2 (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans_lt hε
  refine ⟨fun x hx => ?_, fun x _ y _ hxy => ?_, fun y hy => ?_⟩
  · obtain ⟨l, hl, hxl⟩ := mem_tetrahedraSpace_iff.1 hx
    exact hface l hl (hmaps l hl hxl)
  · by_contra hne
    have h := hLu.dist_le_mul x y
    rw [dist_eq_norm, sub_sub_sub_comm, show x + u • (G x - x) = y + u • (G y - y) from hxy,
      sub_self, zero_sub, norm_neg, ← dist_eq_norm] at h
    nlinarith [dist_pos.2 hne]
  · obtain ⟨l, hl, hyl⟩ := mem_tetrahedraSpace_iff.1 hy
    obtain ⟨x, hx, rfl⟩ := surjOn_closedFace (s := memberFace c l) hLu hε (hmaps l hl)
      (fun x hx => hz x (hface l hl hx)) hyl
    exact ⟨x, hface l hl hx, rfl⟩

/-- The images of faces given by lists of numbered points are given by the lists of their
images. -/
theorem exists_image_face_iff {E E' : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E']
    {K : Geometry.SimplicialComplex ℝ E} {L : List (List ℕ)} {p : ℕ → E} {q : ℕ → E'}
    {f : E → E'}
    (hL : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ ∃ l ∈ L, (s : Set E) ⊆ p '' {j | j ∈ l})
    (hq : ∀ l ∈ L, ∀ j ∈ l, q j = f (p j)) (t : Finset E') :
    (∃ s ∈ K.faces, s.image f = t) ↔
      t.Nonempty ∧ ∃ l ∈ L, (t : Set E') ⊆ q '' {j | j ∈ l} := by
  classical
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hne, l, hl, hsl⟩ := (hL s).1 hs
    refine ⟨hne.image f, l, hl, fun z hz => ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    obtain ⟨j, hj, rfl⟩ := hsl hv
    exact ⟨j, hj, hq l hl j hj⟩
  · rintro ⟨hne, l, hl, hsl⟩
    refine ⟨(l.toFinset.filter fun j => q j ∈ t).image p, (hL _).2 ⟨?_, l, hl, ?_⟩, ?_⟩
    · obtain ⟨z, hz⟩ := hne
      obtain ⟨j, hj, rfl⟩ := hsl hz
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hj, hz⟩)⟩
    · intro z hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact ⟨j, List.mem_toFinset.1 (Finset.mem_filter.1 hj).1, rfl⟩
    · ext z
      simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, exists_exists_and_eq_and]
      refine ⟨?_, fun hz => ?_⟩
      · rintro ⟨j, ⟨hj, hjs⟩, rfl⟩
        rwa [← hq l hl j hj]
      · obtain ⟨j, hj, rfl⟩ := hsl hz
        exact ⟨j, ⟨hj, hz⟩, (hq l hl j hj).symm⟩

/-- **The vertices of a subdivision move to rational points by a motion near the identity**,
which is affine on each simplex and along whose straight segments the space goes onto itself one
to one, and which keeps the supports of the vertices. -/
theorem exists_rationalMotion {c : ℕ × List (List ℕ)}
    {K : Geometry.SimplicialComplex ℝ (Fin (c.1 + 1) → ℝ)} (hK : K.faces.Finite)
    (hspace : K.space = tetrahedraSpace c)
    (hsub : ∀ s ∈ K.faces, ∃ l ∈ c.2,
      (s : Set (Fin (c.1 + 1) → ℝ)) ⊆ closedFace (memberFace c l))
    {vs : List (Fin (c.1 + 1) → ℝ)} (hvs : vs.Nodup) {L : List (List ℕ)}
    (hlt : ∀ l ∈ L, ∀ j ∈ l, j < vs.length)
    (hL : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ ∃ l ∈ L,
      (s : Set (Fin (c.1 + 1) → ℝ)) ⊆ (fun j => vs.getD j 0) '' {j | j ∈ l}) :
    ∃ (P : List (List ℕ)) (G : (Fin (c.1 + 1) → ℝ) → Fin (c.1 + 1) → ℝ),
      IsRationalSubdivision c P L ∧ Continuous G ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        BijOn (fun x => x + u • (G x - x)) (tetrahedraSpace c) (tetrahedraSpace c)) ∧
      (∀ l ∈ L, ∀ j ∈ l, point c.1 P j = G (vs.getD j 0)) ∧
      (∀ s ∈ K.faces, ∃ g : (Fin (c.1 + 1) → ℝ) →ᴬ[ℝ] (Fin (c.1 + 1) → ℝ),
        EqOn G g (convexHull ℝ (s : Set (Fin (c.1 + 1) → ℝ)))) ∧
      ∀ l ∈ L, ∀ j ∈ l, ∀ i, point c.1 P j i = 0 ↔ vs.getD j 0 i = 0 := by
  classical
  set ε : ℝ≥0 := 1 / (2 * (1 + (c.1 + 1 : ℕ)))
  have hε : 0 < ε := by positivity
  have hq : Tendsto (fun D : ℕ => rounded (n := c.1) D) atTop (𝓝 id) :=
    tendsto_pi_nhds.2 fun v => tendsto_rounded v
  obtain ⟨D, G, -, -, -, hLip, hG⟩ :=
    (hq.eventually (Canon.eventually_exists_homeomorph_id hK hε)).exists
  set q := rounded (n := c.1) D
  -- the vertices
  have hvert : ∀ s ∈ K.faces, ∀ v ∈ s, v ∈ stdSimplex ℝ (Fin (c.1 + 1)) ∧ G v = q v := by
    intro s hs v hv
    obtain ⟨l, -, hl⟩ := hsub s hs
    refine ⟨(hl hv).1, ?_⟩
    have := hG {v} (hK.mem_toFinset.2 (K.down_closed hs (by simpa using hv)
      (Finset.singleton_nonempty v))) (fun _ => 1) (by simp) (by simp)
    simpa using this
  -- the support of a point is kept
  have hmove : ∀ x ∈ K.space, ∀ i, x i = 0 → G x i = 0 := by
    intro x hx i hi
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hxs
    rw [hG s (hK.mem_toFinset.2 hs) w hw hw1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    refine Finset.sum_eq_zero fun v hv => ?_
    rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun u hu =>
      mul_nonneg (hw u hu) ((hvert s hs u hu).1.1 i)).1 hi v hv) with e | e
    · simp [e]
    · simp [q, rounded_apply D (hvert s hs v hv).1, e]
  have hstd : ∀ x ∈ K.space, G x ∈ stdSimplex ℝ (Fin (c.1 + 1)) := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hxs
    rw [hG s (hK.mem_toFinset.2 hs) w hw hw1]
    obtain ⟨l, -, hl⟩ := hsub s hs
    exact (convex_stdSimplex ℝ _).sum_mem hw hw1 fun v hv => (rounded_mem D (hl hv)).1
  -- along the straight segments every closed face goes into itself and onto it
  have hseg : ∀ u ∈ Icc (0 : ℝ) 1,
      BijOn (fun x => x + u • (G x - x)) (tetrahedraSpace c) (tetrahedraSpace c) := fun u hu =>
    bijOn_segment hLip (by simp [ε]; field_simp; norm_num)
      (fun x hx => hstd x (hspace ▸ hx)) (fun x hx => hmove x (hspace ▸ hx)) hu
  have hGspace : G '' K.space = tetrahedraSpace c := by
    simpa [hspace] using (hseg 1 (right_mem_Icc.2 zero_le_one)).image_eq
  obtain ⟨K', hfaces, -, hspace'⟩ := Canon.exists_imageComplex (f := G) hK
    (fun s hs => Canon.exists_affine_eqOn_of_weights (K.indep hs) (hG s (hK.mem_toFinset.2 hs)))
    (fun s _ => G.injective.injOn)
    fun s _ t ht x _ y hy hxy => ⟨t, ht, rfl, G.injective hxy ▸ hy⟩
  set P := vs.map (numerators (n := c.1) D)
  have hpt : ∀ l ∈ L, ∀ j ∈ l, point c.1 P j = G (vs.getD j 0) := by
    intro l hl j hj
    have hs : ({vs.getD j 0} : Finset _) ∈ K.faces :=
      (hL _).2 ⟨Finset.singleton_nonempty _, l, hl, by simpa using ⟨j, hj, rfl⟩⟩
    obtain ⟨hv, hGv⟩ := hvert _ hs _ (Finset.mem_singleton_self _)
    rw [hGv]
    show _ = rounded D _
    rw [rounded, if_pos hv, point]
    simp [P, hlt l hl j hj]
  refine ⟨P, G, ⟨fun a ha => ?_, fun l hl j hj => by simpa [P] using hlt l hl j hj, ?_, K', ?_,
    hspace'.trans hGspace, ?_⟩, G.continuous, hseg, hpt,
    fun s hs => Canon.exists_affine_eqOn_of_weights (K.indep hs) (hG s (hK.mem_toFinset.2 hs)),
    fun l hl j hj i => ?_⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact numerators_spec D v
  · rintro i ⟨l, hl, hi⟩ j ⟨m, hm, hj⟩ e
    rw [hpt l hl i hi, hpt m hm j hj] at e
    have := G.injective e
    rw [List.getD_eq_getElem _ _ (hlt l hl i hi), List.getD_eq_getElem _ _ (hlt m hm j hj)] at this
    exact (hvs.getElem_inj_iff).1 this
  · intro s'
    rw [hfaces]
    exact exists_image_face_iff hL hpt s'
  · rw [hfaces]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨l, hl, hsl⟩ := hsub s hs
    refine ⟨l, hl, convexHull_min (fun z hz => ?_) (convex_closedFace _)⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    rw [(hvert s hs v hv).2]
    exact rounded_mem D (hsl hv)
  · have hs : ({vs.getD j 0} : Finset _) ∈ K.faces :=
      (hL _).2 ⟨Finset.singleton_nonempty _, l, hl, by simpa using ⟨j, hj, rfl⟩⟩
    obtain ⟨hv, hGv⟩ := hvert _ hs _ (Finset.mem_singleton_self _)
    rw [hpt l hl j hj, hGv, show q = rounded D from rfl, rounded_apply D hv, div_eq_zero_iff,
      Nat.cast_eq_zero, Nat.cast_eq_zero,
      Nat.ceil_eq_zero, or_iff_left (numerators_spec D _).2]
    refine ⟨fun h => le_antisymm (nonpos_of_mul_nonpos_right h (by positivity)) (hv.1 i),
      fun h => by simp [h]⟩

/-- **The vertices of a subdivision move to rational points.** -/
theorem exists_isRationalSubdivision {c : ℕ × List (List ℕ)}
    {K : Geometry.SimplicialComplex ℝ (Fin (c.1 + 1) → ℝ)} (hK : K.faces.Finite)
    (hspace : K.space = tetrahedraSpace c)
    (hsub : ∀ s ∈ K.faces, ∃ l ∈ c.2,
      (s : Set (Fin (c.1 + 1) → ℝ)) ⊆ closedFace (memberFace c l))
    {vs : List (Fin (c.1 + 1) → ℝ)} (hvs : vs.Nodup) {L : List (List ℕ)}
    (hlt : ∀ l ∈ L, ∀ j ∈ l, j < vs.length)
    (hL : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ ∃ l ∈ L,
      (s : Set (Fin (c.1 + 1) → ℝ)) ⊆ (fun j => vs.getD j 0) '' {j | j ∈ l}) :
    ∃ P, IsRationalSubdivision c P L :=
  (exists_rationalMotion hK hspace hsub hvs hlt hL).imp fun _ ⟨_, h, _⟩ => h

end NormalSurfaces.Haken
