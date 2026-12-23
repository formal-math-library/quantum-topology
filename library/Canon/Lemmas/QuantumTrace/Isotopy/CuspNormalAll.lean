/-
A homeomorphism of a cover glued from ideal triangles that keeps the cusps is normalised near
all cusps, one orbit of cusps at a time.
-/
import Canon.Lemmas.Covering.CuspNormal
import Canon.Lemmas.QuantumTrace.Isotopy.HalfPlaneCuspChart
import Canon.Lemmas.Topology.Isotopy

/-!
# Normalisation near all cusps

Let the triangles of a glued space `X` be the translates `(g, f)` of finitely many triangles by
the elements of a group `G`, which acts on `X` by translation of the triangles and on the set of
the names of the vertices, the cusps, and let `p : X → S` be a quotient covering map for this
action.  A homeomorphism `Φ` of `X` that commutes with the group and keeps the neighbourhoods of
every cusp is brought here to a homeomorphism that is the identity near all cusps, by
composition with a homeomorphism `Ψ` of `X` that commutes with the group and covers a
homeomorphism of `S` isotopic to the identity.

The cusps are treated one orbit at a time.  A *normalisation at a cusp* `v` of a homeomorphism
`Θ` is a homeomorphism `Ψ`, commuting with the group and covering a homeomorphism isotopic to
the identity, which moves only points of height more than `2 / 3` at a translate of `v` and
such that `Ψ ∘ Θ` is the identity on the points of height at least `H` at `v`, for some `H < 1`.
Such a `Ψ` fixes the points of height more than `1 / 3` at the cusps that are not translates of
`v`, so that the normalisations at different orbits do not disturb each other.

## Main statements

* `Surface.IdealRealization.exists_homeomorph_of_interior_cusp`: a normalisation at a cusp
  all of whose corners are followed by a corner and follow a corner.
* `Surface.IdealRealization.exists_homeomorph_forall_cusp`: from normalisations at the single
  cusps, a normalisation at all cusps: `Ψ ∘ Φ` is the identity where the sum of the squares of
  the barycentric coordinates exceeds some `r < 1`.
-/

open Set Topology Filter

/-- The composite of two homeomorphisms isotopic to the identity is isotopic to the identity. -/
theorem Homeomorph.IsotopicB.refl_trans {X : Type*} [TopologicalSpace X] {f g : X ≃ₜ X}
    (hf : (Homeomorph.refl X).IsotopicB f) (hg : (Homeomorph.refl X).IsotopicB g) :
    (Homeomorph.refl X).IsotopicB (f.trans g) :=
  hf.trans_homeomorph hg

namespace Surface

namespace IdealRealization

variable {G F₀ E C : Type*} [Group G] {side' : G × F₀ → Fin 3 → E}
  {vert : G × F₀ → Fin 3 → C} [MulAction G (IdealRealization side')] [MulAction G C]
  {S : Type*} [TopologicalSpace S] {p : IdealRealization side' → S}

/-- A point where the sum of the squares of the barycentric coordinates exceeds `r` has a
barycentric coordinate that exceeds `r`. -/
theorem exists_lt_coord_of_lt_sumSq {F : Type*} {side : F → Fin 3 → E} {r : ℝ} (f : F)
    (x : idealTriangle) (h : r < sumSq side (mk side f x)) : ∃ j, r < (x : Fin 3 → ℝ) j := by
  by_contra hno
  push Not at hno
  rw [sumSq_mk] at h
  obtain ⟨hnn, hsum, -⟩ := mem_idealTriangle_iff.1 x.2
  have h0 := hno 0
  have h1 := hno 1
  have h2 := hno 2
  have n0 := hnn 0
  have n1 := hnn 1
  have n2 := hnn 2
  nlinarith [mul_le_mul_of_nonneg_left h0 n0, mul_le_mul_of_nonneg_left h1 n1,
    mul_le_mul_of_nonneg_left h2 n2]

/-- **Normalisation at an interior cusp.**  In the setting of
`Surface.IdealRealization.exists_halfPlane_cuspChart`, let the homeomorphism `Θ` of the glued
space commute with the group and keep the neighbourhoods of the cusp `v`.  Then there are a
homeomorphism `Ψ` of the glued space commuting with the group, the homeomorphism `ψ` of the
quotient that it covers, and a height `H < 1`, such that `ψ` is isotopic to the identity, `Ψ`
fixes the points none of whose translates has height more than `2 / 3` at `v`, and `Ψ ∘ Θ` is
the identity on the points of height at least `H` at `v`. -/
theorem exists_homeomorph_of_interior_cusp [Finite F₀] (htree : IsTreeLabelling side')
    (hV : IsVertexLabelling side' vert)
    (hmk : ∀ (g : G) (p : G × F₀) (x : idealTriangle),
      g • IdealRealization.mk side' p x = IdealRealization.mk side' (g * p.1, p.2) x)
    (hmul : ∀ (g : G) (p q : G × F₀) (k l : Fin 3), side' p k = side' q l →
      side' (g * p.1, p.2) k = side' (g * q.1, q.2) l)
    (hvert : ∀ (g : G) (p : G × F₀) (j : Fin 3), vert (g * p.1, p.2) j = g • vert p j)
    {v : C} (hv : ∃ p j, vert p j = v)
    (hnext : ∀ p : (G × F₀) × Fin 3, vert p.1 p.2 = v → ∃ q, CornerNext side' p q)
    (hprev : ∀ p : (G × F₀) × Fin 3, vert p.1 p.2 = v → ∃ q, CornerNext side' q p)
    (hfan : ∀ p q : (G × F₀) × Fin 3, vert p.1 p.2 = v → vert q.1 q.2 = v →
      Relation.ReflTransGen (FanAdj side') p q)
    (hp : IsQuotientCoveringMap p G)
    (Θ : IdealRealization side' ≃ₜ IdealRealization side')
    (hΘG : ∀ (g : G) (x : IdealRealization side'), Θ (g • x) = g • Θ x)
    (hΘv : Tendsto Θ (hV.cusp v) (hV.cusp v)) :
    ∃ (Ψ : IdealRealization side' ≃ₜ IdealRealization side') (ψ : S ≃ₜ S) (H : ℝ), H < 1 ∧
      (∀ (g : G) (x : IdealRealization side'), Ψ (g • x) = g • Ψ x) ∧
      (∀ x, ψ (p x) = p (Ψ x)) ∧ (Homeomorph.refl S).IsotopicB ψ ∧
      (∀ x, (∀ g : G, hV.cuspHeight v (g • x) ≤ 2 / 3) → Ψ x = x) ∧
      ∀ z, H ≤ hV.cuspHeight v z → Ψ (Θ z) = z := by
  obtain ⟨γ, χ, hχ, hγ, hstab, hclosed, -, hheight, hsurj⟩ :=
    exists_halfPlane_cuspChart htree hV hmk hmul hvert hv hnext hprev hfan hp
  obtain ⟨⟨R₀, hR₀, hk1⟩, hk2⟩ := exists_im_le_of_tendsto_cusp hV hheight hsurj hΘv
  have hγ' : ∀ w w' : {w : ℂ // 0 < w.im}, (w' : ℂ) = w + 1 → χ w' = γ • χ w := by
    intro w w' e
    have h1 := hγ w.1 w.2
    rw [← h1]
    exact congrArg χ (Subtype.ext e)
  obtain ⟨Ψ, ψ, hΨG, hψ, hiso, hsupp, hnorm⟩ :=
    hp.exists_homeomorph_isotopicB_of_cusp hχ hγ' hstab hclosed Θ hΘG hR₀ hk1 hk2
  have hH : 1 / (3 * (1 + R₀)) < 1 / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hH0 : (0 : ℝ) < 1 / (3 * (1 + R₀)) := by positivity
  refine ⟨Ψ, ψ, 1 - 1 / (3 * (1 + R₀)), by linarith, hΨG, hψ, hiso, fun x hx => ?_,
    fun z hz => ?_⟩
  · refine hsupp x fun g hg => ?_
    obtain ⟨w, hw⟩ := hg
    have h1 := hx g
    rw [← hw, hheight] at h1
    have hw0 := w.2
    have h2 : 1 / (3 * (1 + (w : ℂ).im)) < 1 / 3 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  · obtain ⟨w, rfl⟩ := hsurj z (by linarith)
    have hw0 := w.2
    rw [hheight] at hz
    have h2 : 1 / (3 * (1 + (w : ℂ).im)) ≤ 1 / (3 * (1 + R₀)) := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h2
    have h3 := hnorm 1 w (by linarith)
    rwa [one_smul] at h3

/-- **Normalisation at all cusps.**  Let the triangles of the glued space be the translates of
finitely many triangles by the elements of a group which acts on the glued space by translation
of the triangles and permutes the names of the vertices accordingly.  Suppose that every
homeomorphism of the glued space that commutes with the group and keeps the neighbourhoods of
all cusps has a normalisation at every cusp that is a vertex of a triangle.  Then for every
such homeomorphism `Φ` there are a homeomorphism `Ψ` of the glued space commuting with the
group and the homeomorphism `ψ` of the quotient that it covers such that `ψ` is isotopic to
the identity, `Ψ ∘ Φ` keeps the neighbourhoods of all cusps, and `Ψ ∘ Φ` is the identity where
the sum of the squares of the barycentric coordinates exceeds some `r < 1`. -/
theorem exists_homeomorph_forall_cusp [Finite F₀] (hV : IsVertexLabelling side' vert)
    (hmk : ∀ (g : G) (p : G × F₀) (x : idealTriangle),
      g • IdealRealization.mk side' p x = IdealRealization.mk side' (g * p.1, p.2) x)
    (hvert : ∀ (g : G) (p : G × F₀) (j : Fin 3), vert (g * p.1, p.2) j = g • vert p j)
    (hSC : ∀ v : C, (∃ p j, vert p j = v) →
      ∀ Θ : IdealRealization side' ≃ₜ IdealRealization side',
        (∀ (g : G) (x : IdealRealization side'), Θ (g • x) = g • Θ x) →
        (∀ u : C, Tendsto Θ (hV.cusp u) (hV.cusp u)) →
        ∃ (Ψ : IdealRealization side' ≃ₜ IdealRealization side') (ψ : S ≃ₜ S) (H : ℝ), H < 1 ∧
          (∀ (g : G) (x : IdealRealization side'), Ψ (g • x) = g • Ψ x) ∧
          (∀ x, ψ (p x) = p (Ψ x)) ∧ (Homeomorph.refl S).IsotopicB ψ ∧
          (∀ x, (∀ g : G, hV.cuspHeight v (g • x) ≤ 2 / 3) → Ψ x = x) ∧
          ∀ z, H ≤ hV.cuspHeight v z → Ψ (Θ z) = z)
    (Φ : IdealRealization side' ≃ₜ IdealRealization side')
    (hΦG : ∀ (g : G) (x : IdealRealization side'), Φ (g • x) = g • Φ x)
    (hΦ : ∀ u : C, Tendsto Φ (hV.cusp u) (hV.cusp u)) :
    ∃ (Ψ : IdealRealization side' ≃ₜ IdealRealization side') (ψ : S ≃ₜ S),
      (∀ (g : G) (x : IdealRealization side'), Ψ (g • x) = g • Ψ x) ∧
      (∀ x, ψ (p x) = p (Ψ x)) ∧ (Homeomorph.refl S).IsotopicB ψ ∧
      (∀ u : C, Tendsto (Φ.trans Ψ) (hV.cusp u) (hV.cusp u)) ∧
      ∃ r : ℝ, r < 1 ∧ ∀ z, r < sumSq side' z → Ψ (Φ z) = z := by
  classical
  have := Fintype.ofFinite F₀
  -- the cusps of the base corners are normalised one after the other
  have key : ∀ s : Finset (F₀ × Fin 3),
      ∃ (Ψ : IdealRealization side' ≃ₜ IdealRealization side') (ψ : S ≃ₜ S),
        (∀ (g : G) (x : IdealRealization side'), Ψ (g • x) = g • Ψ x) ∧
        (∀ x, ψ (p x) = p (Ψ x)) ∧ (Homeomorph.refl S).IsotopicB ψ ∧
        (∀ u : C, Tendsto (Φ.trans Ψ) (hV.cusp u) (hV.cusp u)) ∧
        ∀ b ∈ s, ∃ H : ℝ, H < 1 ∧
          ∀ z, H ≤ hV.cuspHeight (vert ((1 : G), b.1) b.2) z → Ψ (Φ z) = z := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Homeomorph.refl _, Homeomorph.refl _, fun _ _ => rfl, fun _ => rfl,
        Homeomorph.IsotopicB.refl _, hΦ, fun b hb => absurd hb (Finset.notMem_empty b)⟩
    | insert b₀ s _ ih =>
      obtain ⟨Ψ, ψ, hΨG, hψ, hiso, hcusp, hnorm⟩ := ih
      set v : C := vert ((1 : G), b₀.1) b₀.2 with hv
      have hΘG : ∀ (g : G) (x : IdealRealization side'), (Φ.trans Ψ) (g • x) = g • (Φ.trans Ψ) x :=
        fun g x => by
          change Ψ (Φ (g • x)) = g • Ψ (Φ x)
          rw [hΦG, hΨG]
      obtain ⟨Ψ', ψ', H, hH, hΨ'G, hψ', hiso', hsupp, hnorm'⟩ :=
        hSC v ⟨_, _, rfl⟩ (Φ.trans Ψ) hΘG hcusp
      -- the new homeomorphism is the identity near the translates of `v`
      have horbit : ∀ (g : G) (z : IdealRealization side'), H ≤ hV.cuspHeight (g • v) z →
          Ψ' (Ψ (Φ z)) = z := by
        intro g z hz
        have h1 : H ≤ hV.cuspHeight v (g⁻¹ • z) := by
          have := cuspHeight_smul hV hmk hvert g v (g⁻¹ • z)
          rw [smul_inv_smul] at this
          rwa [← this]
        have h2 := hnorm' (g⁻¹ • z) h1
        have h3 : Ψ' (Ψ (Φ (g⁻¹ • z))) = g⁻¹ • Ψ' (Ψ (Φ z)) := by
          rw [hΦG, hΨG, hΨ'G]
        have h4 : g⁻¹ • Ψ' (Ψ (Φ z)) = g⁻¹ • z := h3.symm.trans h2
        exact smul_left_cancel _ h4
      -- and it fixes the points near the other cusps
      have hother : ∀ u : C, (∀ g : G, g • v ≠ u) → ∀ x : IdealRealization side',
          1 / 3 < hV.cuspHeight u x → Ψ' x = x := by
        intro u hu x hx
        refine hsupp x fun g => ?_
        have h1 := cuspHeight_smul hV hmk hvert g⁻¹ v (g • x)
        rw [inv_smul_smul] at h1
        have h2 := hV.cuspHeight_add_le (hu g⁻¹) x
        linarith
      refine ⟨Ψ.trans Ψ', ψ.trans ψ', fun g x => ?_, fun x => ?_, hiso.refl_trans hiso',
        fun u => ?_, fun b hb => ?_⟩
      · change Ψ' (Ψ (g • x)) = g • Ψ' (Ψ x)
        rw [hΨG, hΨ'G]
      · change ψ' (ψ (p x)) = p (Ψ' (Ψ x))
        rw [hψ, hψ']
      · by_cases hu : ∃ g : G, g • v = u
        · obtain ⟨g, rfl⟩ := hu
          have hmem : {z | H ≤ hV.cuspHeight (g • v) z} ∈ hV.cusp (g • v) :=
            preimage_mem_comap (Ici_mem_nhds hH)
          refine (tendsto_id.congr' ?_)
          filter_upwards [hmem] with z hz
          exact (horbit g z hz).symm
        · push Not at hu
          have hmem : {z | 1 / 3 < hV.cuspHeight u z} ∈ hV.cusp u :=
            preimage_mem_comap (Ioi_mem_nhds (by norm_num))
          have h1 := hcusp u
          refine h1.congr' ?_
          have h2 : ∀ᶠ z in hV.cusp u, (Φ.trans Ψ) z ∈ {z | 1 / 3 < hV.cuspHeight u z} :=
            h1 hmem
          filter_upwards [h2] with z hz
          exact (hother u hu _ hz).symm
      · by_cases hu : ∃ g : G, g • v = vert ((1 : G), b.1) b.2
        · obtain ⟨g, hg⟩ := hu
          refine ⟨H, hH, fun z hz => ?_⟩
          rw [← hg] at hz
          exact horbit g z hz
        · push Not at hu
          have hb' : b ∈ s := by
            rcases Finset.mem_insert.1 hb with rfl | hb'
            · exact absurd (one_smul G v) (hu 1)
            · exact hb'
          obtain ⟨H', hH', hn⟩ := hnorm b hb'
          refine ⟨max H' (1 / 2), max_lt hH' (by norm_num), fun z hz => ?_⟩
          have h1 : Ψ (Φ z) = z := hn z (le_trans (le_max_left _ _) hz)
          change Ψ' (Ψ (Φ z)) = z
          rw [h1]
          refine hother _ hu z ?_
          have := le_trans (le_max_right H' (1 / 2)) hz
          linarith
  obtain ⟨Ψ, ψ, hΨG, hψ, hiso, hcusp, hnorm⟩ := key Finset.univ
  choose! H hH hn using hnorm
  -- a height that works for all base corners
  obtain ⟨r, hr, hHr⟩ : ∃ r : ℝ, r < 1 ∧ ∀ b : F₀ × Fin 3, H b ≤ r := by
    by_cases hne : (Finset.univ : Finset (F₀ × Fin 3)).Nonempty
    · refine ⟨Finset.univ.sup' hne H, ?_, fun b => Finset.le_sup' H (Finset.mem_univ b)⟩
      rw [Finset.sup'_lt_iff]
      exact fun b _ => hH b (Finset.mem_univ b)
    · refine ⟨0, zero_lt_one, fun b => absurd ⟨b, Finset.mem_univ b⟩ hne⟩
  refine ⟨Ψ, ψ, hΨG, hψ, hiso, hcusp, r, hr, fun z hz => ?_⟩
  obtain ⟨q, x, rfl⟩ := exists_rep z
  obtain ⟨j, hj⟩ := exists_lt_coord_of_lt_sumSq q x hz
  -- the point is a translate of a point of a base triangle
  have hq : IdealRealization.mk side' q x =
      q.1 • IdealRealization.mk side' ((1 : G), q.2) x := by
    rw [hmk, mul_one]
  have h1 : H (q.2, j) ≤
      hV.cuspHeight (vert ((1 : G), q.2) j) (IdealRealization.mk side' ((1 : G), q.2) x) := by
    rw [hV.cuspHeight_mk_of_eq rfl]
    exact (hHr _).trans hj.le
  have h2 := hn (q.2, j) (Finset.mem_univ _) _ h1
  rw [hq, hΦG, hΨG, h2]

end IdealRealization

end Surface
