/-
The pieces of the zero surgery on a connected sum, with their values on the exteriors.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Combination.SurgeryMaps
import Canon.Lemmas.Knot.Solvable.SplicePieces

/-!
# Pieces of a sum that keep the sphere

The two pieces of the surgery along a tube that agrees with two opposite capped tubes can be
chosen to be the identity of the sphere on the two halves of the exteriors.  They cover the
surgery and meet exactly in the dividing torus.

## Main results

* `FarTopology.Rank.exists_splicePieces`: the two pieces.
* `FarTopology.Rank.exists_norm_eq_one_of_seam`: the points of the dividing torus.
-/

open Set Metric Real Topology
open Knot Knot.CappedTube Knot.SphereTube
open scoped Manifold

noncomputable section

namespace FarTopology.Rank

variable {K L L₁ L₂ : Link (𝓡 3) Sphere₃ 1} {T : Tube K} {T' : Tube L} {T₁ : Tube L₁}
  {T₂ : Tube L₂} {σ ε c : ℝ}

/-- A point of the surgery of a capped tube over the equator, outside the open solid torus of the
cap, lies on the boundary of that solid torus. -/
theorem exists_norm_eq_one_of_seam (hT : IsCapped σ ε c T') {m : T'.ZeroSurgerySpace}
    (hm : m ∉ hT.solidTorus '' {u | ‖u.2‖ < 1})
    (h : (∃ x : T'.exterior, T'.toSurgery x = m ∧ x.1.1 0 = 0) ∨
      ∃ p, T'.newTorus p = m ∧ (p.1 : ℂ).re = 0) :
    ∃ u, ‖u.2‖ = 1 ∧ hT.solidTorus u = m := by
  have hrefl : ∀ (a r : ℝ) (v : ℂ), 0 < a → 1 < r → v.re = 0 →
      ‖(a : ℂ) - v‖ < r * ‖(a : ℂ) + v‖ := by
    intro a r v ha hr hv
    have he : ‖(a : ℂ) - v‖ = ‖(a : ℂ) + v‖ := by
      simp [Complex.norm_def, Complex.normSq_apply, hv]
    have hpos : 0 < ‖(a : ℂ) + v‖ := norm_pos_iff.2 fun e => by
      simpa [hv, ha.ne'] using congrArg Complex.re e
    rw [he]
    exact lt_mul_of_one_lt_left hpos hr
  have hmem : ∀ r, 1 < r → r ≤ hT.capRadius → m ∈ capSet T' σ ε hT.gap r := by
    intro r hr _
    obtain ⟨x, rfl, hx⟩ | ⟨p, rfl, hp⟩ := h
    · have hgap : -hT.gap < σ * x.1.1 0 := by
        rw [hx, mul_zero]
        linarith [hT.isGap_gap.pos]
      refine Or.inl ⟨x, ⟨hgap, hrefl _ r _ ?_ hr ?_⟩, rfl⟩
      · exact mul_pos (radius_pos hT.eps_pos)
          (norm_pos_iff.2 (hT.wCoord_ne_zero hT.isGap_gap hgap x.2))
      · simp [mirror, zCoord, hx]
    · refine Or.inr ⟨p, ?_, rfl⟩
      have := hrefl 1 r (mirror σ (p.1 : ℂ)) one_pos hr (by simp [mirror, hp])
      simpa [capTorus] using this
  obtain ⟨q, -, rfl⟩ := (hT.image_capMap hT.one_lt_capRadius.le le_rfl).symm ▸
    hmem _ hT.one_lt_capRadius le_rfl
  have hle : ‖q.1.2‖ ≤ 1 := by
    by_contra hc
    obtain ⟨q', hq', he⟩ := (hT.image_capMap (not_le.1 hc).le q.2.le).symm ▸
      hmem _ (not_le.1 hc) q.2.le
    rw [hT.injective_capMap he] at hq'
    exact lt_irrefl _ (show ‖q.1.2‖ < ‖q.1.2‖ from hq')
  have hge : ¬ ‖q.1.2‖ < 1 := fun hlt => hm (by
    rw [hT.image_solidTorus_ball, ← hT.image_capMap le_rfl hT.one_lt_capRadius.le]
    exact ⟨q, hlt, rfl⟩)
  have hq : ‖q.1.2‖ = 1 := le_antisymm hle (not_lt.1 hge)
  refine ⟨q.1, hq, congrArg hT.capMap (Subtype.ext (Prod.ext rfl ?_))⟩
  exact hT.stretch_of_norm_eq_one hq

/-- **The pieces of a sum keep the sphere.**  If `T` agrees with the opposite capped tubes, its
surgery is covered by closed embeddings of the two complements of the caps, which meet in the
dividing torus with equal parameters; over the open halves of the open exterior each is the
identity of the sphere and misses the other. -/
theorem exists_splicePieces (hT₁ : IsCapped 1 ε c T₁) (hT₂ : IsCapped (-1) ε c T₂)
    (h₁ : ∀ t (w : ℂ), cos t ≤ 0 → T 0 (t, w) = T₁ 0 (t, w))
    (h₂ : ∀ t (w : ℂ), 0 ≤ cos t → T 0 (t, w) = T₂ 0 (t, w)) :
    ∃ (a₁ : C(↥(hT₁.solidTorus '' {u | ‖u.2‖ < 1})ᶜ, T.ZeroSurgerySpace))
      (a₂ : C(↥(hT₂.solidTorus '' {u | ‖u.2‖ < 1})ᶜ, T.ZeroSurgerySpace)),
      IsClosedEmbedding a₁ ∧ IsClosedEmbedding a₂ ∧ range a₁ ∪ range a₂ = univ ∧
      (∀ x y, a₁ x = a₂ y ↔
        ∃ u, ‖u.2‖ = 1 ∧ hT₁.solidTorus u = x.1 ∧ hT₂.solidTorus u = y.1) ∧
      ((∃ x : openExterior T, x.1.1 0 < 0) ∧ ∀ x : openExterior T, x.1.1 0 < 0 →
        ∃ (h : (x : Sphere₃) ∈ openExterior T₁)
          (hm : openSurgery T₁ ⟨x, h⟩ ∈ (hT₁.solidTorus '' {u | ‖u.2‖ < 1})ᶜ),
          a₁ ⟨_, hm⟩ = openSurgery T x ∧ openSurgery T x ∉ range a₂) ∧
      (∃ x : openExterior T, 0 < x.1.1 0) ∧ ∀ x : openExterior T, 0 < x.1.1 0 →
        ∃ (h : (x : Sphere₃) ∈ openExterior T₂)
          (hm : openSurgery T₂ ⟨x, h⟩ ∈ (hT₂.solidTorus '' {u | ‖u.2‖ < 1})ᶜ),
          a₂ ⟨_, hm⟩ = openSurgery T x ∧ openSurgery T x ∉ range a₁ := by
  have hag₁ : ∀ t (w : ℂ), 1 * cos t ≤ 0 → T 0 (t, w) = T₁ 0 (t, w) := fun t w ht =>
    h₁ t w (one_mul (cos t) ▸ ht)
  have hag₂ : ∀ t (w : ℂ), -1 * cos t ≤ 0 → T 0 (t, w) = T₂ 0 (t, w) := fun t w ht =>
    h₂ t w (by linarith)
  have hoff₁ : ∀ t (w : ℂ), 0 < 1 * cos t → 0 < 1 * (T 0 (t, w)).1 0 := fun t w ht => by
    have := hT₂.far t w (by linarith)
    rw [h₂ t w (by linarith)]
    linarith
  have hoff₂ : ∀ t (w : ℂ), 0 < -1 * cos t → 0 < -1 * (T 0 (t, w)).1 0 := fun t w ht => by
    have := hT₁.far t w (by linarith)
    rw [h₁ t w (by linarith)]
    linarith
  obtain ⟨a₁, ha₁, he₁, hn₁⟩ := hT₁.exists_pieceMap hag₁ hoff₁
  obtain ⟨a₂, ha₂, he₂, hn₂⟩ := hT₂.exists_pieceMap hag₂ hoff₂
  have hext₁ : ∀ {x : Sphere₃}, x.1 0 ≤ 0 → (x ∈ T₁.exterior ↔ x ∈ T.exterior) := fun hx =>
    hT₁.mem_exterior_iff_of_agree hag₁ hoff₁ (by linarith)
  have hext₂ : ∀ {x : Sphere₃}, 0 ≤ x.1 0 → (x ∈ T₂.exterior ↔ x ∈ T.exterior) := fun hx =>
    hT₂.mem_exterior_iff_of_agree hag₂ hoff₂ (by linarith)
  -- equal parameters give equal values
  have hglue : ∀ u, ‖u.2‖ = 1 → ∀ x y, hT₁.solidTorus u = Subtype.val x →
      hT₂.solidTorus u = Subtype.val y → a₁ x = a₂ y := by
    rintro ⟨φ, v⟩ hv ⟨m, hm⟩ ⟨n, hn⟩ rfl rfl
    by_cases hre : 0 ≤ v.re
    · obtain ⟨x₁, e₁, g₁⟩ := hT₁.solidTorus_of_re_nonneg φ hv hre
      obtain ⟨x₂, e₂, g₂⟩ := hT₂.solidTorus_of_re_nonneg φ hv hre
      have hs : x₁.1.1 0 ≤ 0 := by
        simpa using (hT₁.toSurgery_notMem_image_iff x₁).1 (g₁ ▸ hm)
      simp only [g₁, g₂]
      rw [he₁ _ _ ((hext₁ hs).1 x₁.2),
        he₂ _ _ (e₁.trans e₂.symm ▸ (hext₁ hs).1 x₁.2)]
      exact congrArg T.toSurgery (Subtype.ext (e₁.trans e₂.symm))
    · obtain ⟨p, e₁, f₁, g₁⟩ := hT₁.solidTorus_of_re_nonpos φ hv (le_of_not_ge hre)
      obtain ⟨q, e₂, f₂, g₂⟩ := hT₂.solidTorus_of_re_nonpos φ hv (le_of_not_ge hre)
      obtain rfl : p = q := Prod.ext (Subtype.ext (e₁.trans e₂.symm)) (f₁.trans f₂.symm)
      simp only [g₁, g₂]
      rw [hn₁ p _, hn₂ p _]
  -- points of the two open halves of the exterior
  have hfree : ∀ t (w : ℂ), T 0 (t, w) ∈ openExterior T ↔ 1 < ‖w‖ := fun t w => by
    refine ⟨fun h => not_le.1 fun hw => h ?_, fun hw h => ?_⟩
    · exact mem_iUnion.2 ⟨0, (t, w), ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, rfl⟩
    · obtain ⟨j, ⟨s, v⟩, ⟨-, hv⟩, he⟩ := mem_iUnion.1 h
      rw [(T.injective he).2.1, mem_closedBall_zero_iff] at hv
      exact hv.not_gt hw
  have hsub₁ : ∀ x ∈ openExterior T, x.1 0 < 0 → x ∈ openExterior T₁ := fun x hx h0 h => by
    obtain ⟨j, ⟨s, v⟩, hv, rfl⟩ := mem_iUnion.1 h
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have hs := (hT₁.nonpos_iff s v).1 (by linarith)
    exact hx (mem_iUnion.2 ⟨0, (s, v), hv, h₁ s v (by linarith)⟩)
  have hsub₂ : ∀ x ∈ openExterior T, 0 < x.1 0 → x ∈ openExterior T₂ := fun x hx h0 h => by
    obtain ⟨j, ⟨s, v⟩, hv, rfl⟩ := mem_iUnion.1 h
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have hs := (hT₂.nonpos_iff s v).1 (by linarith)
    exact hx (mem_iUnion.2 ⟨0, (s, v), hv, h₂ s v (by linarith)⟩)
  have hseam : ∀ (x : openExterior T) p, openSurgery T x ≠ T.newTorus p := fun x p h => by
    obtain ⟨t, hx, -⟩ := T.toSurgery_eq_newTorus_iff.1 h
    have h2 : T 0 (t, (p.2 : ℂ)) ∈ openExterior T := hx ▸ x.2
    rw [hfree, Circle.norm_coe] at h2
    exact lt_irrefl _ h2
  refine ⟨a₁, a₂, ha₁, ha₂, eq_univ_of_forall fun m => ?_, fun x y => ⟨fun hxy => ?_, ?_⟩,
    ⟨⟨⟨T 0 (π, 2), (hfree _ _).2 (by norm_num)⟩, ?_⟩, fun x h0 => ?_⟩,
    ⟨⟨T 0 (0, 2), (hfree _ _).2 (by norm_num)⟩, ?_⟩, fun x h0 => ?_⟩
  · obtain ⟨⟨x, hx⟩, rfl⟩ | ⟨p, rfl⟩ := T.surgery_cases m
    · refine (le_total (x.1 0) 0).imp (fun h => ?_) fun h => ?_
      · exact ⟨⟨_, (hT₁.toSurgery_notMem_image_iff ⟨x, (hext₁ h).2 hx⟩).2 (by simpa using h)⟩,
          he₁ _ _ hx⟩
      · exact ⟨⟨_, (hT₂.toSurgery_notMem_image_iff ⟨x, (hext₂ h).2 hx⟩).2 (by simpa using h)⟩,
          he₂ _ _ hx⟩
    · refine (le_total (p.1 : ℂ).re 0).imp (fun h => ?_) fun h => ?_
      · exact ⟨⟨_, (hT₁.newTorus_notMem_image_iff p).2 (by linarith)⟩, hn₁ p _⟩
      · exact ⟨⟨_, (hT₂.newTorus_notMem_image_iff p).2 (by linarith)⟩, hn₂ p _⟩
  · obtain ⟨m, hm⟩ := x
    obtain ⟨n, hn⟩ := y
    suffices h : (∃ x : T₁.exterior, T₁.toSurgery x = m ∧ x.1.1 0 = 0) ∨
        ∃ p, T₁.newTorus p = m ∧ (p.1 : ℂ).re = 0 by
      obtain ⟨u, hu, rfl⟩ := exists_norm_eq_one_of_seam hT₁ hm h
      have hu₂ : hT₂.solidTorus u ∈ (hT₂.solidTorus '' {u | ‖u.2‖ < 1})ᶜ := by
        rintro ⟨u', hu', he⟩
        rw [hT₂.isOpenEmbedding_solidTorus.injective he] at hu'
        exact (show ¬ ‖u.2‖ < 1 from hu.not_lt) hu'
      have := hglue u hu ⟨_, hm⟩ ⟨_, hu₂⟩ rfl rfl
      exact ⟨u, hu, rfl, congrArg Subtype.val (ha₂.injective (this.symm.trans hxy))⟩
    obtain ⟨x₁, rfl⟩ | ⟨p, rfl⟩ := T₁.surgery_cases m <;>
      obtain ⟨x₂, rfl⟩ | ⟨q, rfl⟩ := T₂.surgery_cases n
    · have hs₁ : x₁.1.1 0 ≤ 0 := by simpa using (hT₁.toSurgery_notMem_image_iff x₁).1 hm
      have hs₂ : 0 ≤ x₂.1.1 0 := by simpa using (hT₂.toSurgery_notMem_image_iff x₂).1 hn
      rw [he₁ _ _ ((hext₁ hs₁).1 x₁.2), he₂ _ _ ((hext₂ hs₂).1 x₂.2)] at hxy
      have he : (x₁ : Sphere₃) = x₂ :=
        congrArg Subtype.val (T.isClosedEmbedding_toSurgery.injective hxy)
      exact Or.inl ⟨x₁, rfl, le_antisymm hs₁ (he ▸ hs₂)⟩
    · have hs₁ : x₁.1.1 0 ≤ 0 := by simpa using (hT₁.toSurgery_notMem_image_iff x₁).1 hm
      have hq : 0 ≤ (q.1 : ℂ).re := by simpa using (hT₂.newTorus_notMem_image_iff q).1 hn
      rw [he₁ _ _ ((hext₁ hs₁).1 x₁.2), hn₂] at hxy
      obtain ⟨t, hx, hqt⟩ := T.toSurgery_eq_newTorus_iff.1 hxy
      rw [hqt, Complex.exp_ofReal_mul_I_re] at hq
      change (x₁ : Sphere₃) = _ at hx
      have hx₂ := hx.trans (h₂ t _ hq)
      have h0 : cos t ≤ 0 := by
        have := (hT₂.nonneg_iff t (q.2 : ℂ)).1 (by rw [← hx₂]; linarith)
        linarith
      have h' := (hT₁.nonneg_iff t (q.2 : ℂ)).2 (by linarith)
      rw [← h₁ t _ h0, ← hx] at h'
      exact Or.inl ⟨x₁, rfl, le_antisymm hs₁ (by linarith)⟩
    · have hp : (p.1 : ℂ).re ≤ 0 := by simpa using (hT₁.newTorus_notMem_image_iff p).1 hm
      have hs₂ : 0 ≤ x₂.1.1 0 := by simpa using (hT₂.toSurgery_notMem_image_iff x₂).1 hn
      rw [hn₁, he₂ _ _ ((hext₂ hs₂).1 x₂.2)] at hxy
      obtain ⟨t, hx, hpt⟩ := T.toSurgery_eq_newTorus_iff.1 hxy.symm
      change (x₂ : Sphere₃) = _ at hx
      refine Or.inr ⟨p, rfl, le_antisymm hp ?_⟩
      rw [hpt, Complex.exp_ofReal_mul_I_re] at hp ⊢
      have := (hT₁.nonneg_iff t (p.2 : ℂ)).1 (by rw [← h₁ t _ hp, ← hx]; linarith)
      linarith
    · rw [hn₁, hn₂] at hxy
      obtain rfl := T.isClosedEmbedding_newTorus.injective hxy
      have hp : (p.1 : ℂ).re ≤ 0 := by simpa using (hT₁.newTorus_notMem_image_iff p).1 hm
      exact Or.inr ⟨p, rfl,
        le_antisymm hp (by simpa using (hT₂.newTorus_notMem_image_iff p).1 hn)⟩
  · rintro ⟨u, hu, e, e'⟩
    exact hglue u hu x y e e'
  · simpa using hoff₂ π 2 (by simp)
  · refine ⟨hsub₁ _ x.2 h0, (hT₁.toSurgery_notMem_image_iff _).2
      (show 1 * x.1.1 0 ≤ 0 by linarith),
      he₁ ⟨x, openExterior_subset T₁ (hsub₁ _ x.2 h0)⟩ _ (openExterior_subset T x.2), ?_⟩
    rintro ⟨⟨n, hn⟩, he⟩
    obtain ⟨y, rfl⟩ | ⟨q, rfl⟩ := T₂.surgery_cases n
    · have hy : 0 ≤ y.1.1 0 := by simpa using (hT₂.toSurgery_notMem_image_iff y).1 hn
      rw [he₂ _ _ ((hext₂ hy).1 y.2)] at he
      exact h0.not_ge (congrArg Subtype.val (T.isClosedEmbedding_toSurgery.injective he) ▸ hy)
    · exact hseam x q ((hn₂ q _).symm.trans he).symm
  · simpa using hoff₁ 0 2 (by simp)
  · refine ⟨hsub₂ _ x.2 h0, (hT₂.toSurgery_notMem_image_iff _).2
      (show -1 * x.1.1 0 ≤ 0 by linarith),
      he₂ ⟨x, openExterior_subset T₂ (hsub₂ _ x.2 h0)⟩ _ (openExterior_subset T x.2), ?_⟩
    rintro ⟨⟨n, hn⟩, he⟩
    obtain ⟨y, rfl⟩ | ⟨q, rfl⟩ := T₁.surgery_cases n
    · have hy : y.1.1 0 ≤ 0 := by simpa using (hT₁.toSurgery_notMem_image_iff y).1 hn
      rw [he₁ _ _ ((hext₁ hy).1 y.2)] at he
      exact h0.not_ge (congrArg Subtype.val (T.isClosedEmbedding_toSurgery.injective he) ▸ hy)
    · exact hseam x q ((hn₁ q _).symm.trans he).symm

end FarTopology.Rank

end
