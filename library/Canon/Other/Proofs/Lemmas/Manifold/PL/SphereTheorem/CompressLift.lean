import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Side
import Canon.Other.Proofs.Lemmas.Topology.CompactLift
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The lift of a surface after a cut

The lift of a separating surface thickens to a lift of its closed band. From there it goes on over
a deformation of a part of the exterior onto a disc with rim in a parallel copy and over a part
retracting onto what the cut exposes, all of that lying on one side of the lift.
-/

open Set Topology
open scoped Manifold unitInterval

namespace Canon.SphereTheorem

variable {M X E F : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
  [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : X → M} {K : Geometry.SimplicialComplex ℝ E}
  {ρ : E → M} {P : E → ℝ} {S : Set E} {h : X → ℝ} {η δ : ℝ}

omit [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M] [T2Space X] in
/-- A path of the covering over a constant track does not move. -/
theorem apply_one_eq_of_constant {G : C(I, X)} {z : X} (hp : IsCoveringMap p) (hG0 : G 0 = z)
    (hG : ∀ t, p (G t) = p z) : G 1 = z := by
  rw [hp.const_of_comp G.continuous (fun t t' ↦ (hG t).trans (hG t').symm) 1 0, hG0]

/-- The lift of a surface thickens to a compact lift of its closed band, on which the separating
function has the signs of the level function. -/
theorem IsSeparatingSurface.exists_slab_lift (hS : IsSeparatingSurface p K ρ P S h)
    (hp : IsCoveringMap p) (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|) (hδ : 0 ≤ δ) (hδη : δ < η) :
    ∃ T : Set X, IsCompact T ∧ {z | h z = 0} ⊆ T ∧
      (∃ O, IsOpen O ∧
        T = O ∩ p ⁻¹' (ρ '' {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| ≤ δ})) ∧
      ∀ z ∈ T, ∀ x ∈ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| ≤ δ}, ρ x = p z →
        SignType.sign (h z) = SignType.sign (vertexMap K P x) := by
  set k := vertexMap K P with hk
  set Y := {x | x ∈ levelBand K P η S ∧ |k x| ≤ δ}
  have hlev : ∀ y ∈ S, y ∈ K.space ∧ k y = 0 := fun y hy ↦ hS.mem_level hy
  have hYc : IsCompact Y := by
    convert (isCompact_levelBand hP hS.finite hS.isCompact hlev hδη).1 using 1
    ext x
    exact ⟨fun h ↦ ⟨h.1.1, h.2, h.1.2.2⟩,
      fun h ↦ ⟨⟨h.1, h.2.1.trans_lt hδη, h.2.2⟩, h.2.1⟩⟩
  have hη : |(0 : ℝ)| < η := by rw [abs_zero]; exact hδ.trans_lt hδη
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Y, |(1 - t) * k x| ≤ δ := fun t ht x hx ↦ by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])).trans hx.2
  let Φ : ℝ × E → E := fun w ↦ levelFlow K P w.2 ((1 - w.1) * k w.2)
  have hΦval : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Y, k (Φ (t, x)) = (1 - t) * k x ∧ Φ (t, x) ∈ Y := by
    intro t ht x hx
    have hlt := (hval t ht x hx).trans_lt hδη
    have e := (levelFlow_spec hP hx.1.1 hx.1.2.1 hlt).2.1
    refine ⟨e, ⟨levelFlow_mem hP hx.1.1 hx.1.2.1 hlt, by rw [e]; exact hlt, ?_⟩, ?_⟩
    · rw [levelFlow_levelFlow hP hx.1.1 hx.1.2.1 hlt]
      exact hx.1.2.2
    · show |vertexMap K P _| ≤ δ
      rw [e]
      exact hval t ht x hx
  have hΦc : ContinuousOn Φ (Icc 0 1 ×ˢ Y) :=
    (continuousOn_levelFlow hP hS.finite).comp (continuousOn_snd.prodMk
      ((continuousOn_const.sub continuousOn_fst).mul
        (((isPiecewiseAffineOn_vertexMap hS.finite P).1).comp continuousOn_snd
          fun w hw ↦ hw.2.1.1)))
      fun w hw ↦ ⟨⟨hw.2.1.1, hw.2.1.2.1⟩, trivial⟩
  have hzero : ∃ O, IsOpen O ∧ {z | h z = 0} = O ∩ p ⁻¹' (ρ '' S) := by
    refine ⟨interior {w | p w ∈ ρ '' S → h w = 0}, _root_.isOpen_interior,
      Subset.antisymm (fun z hz ↦ ?_) fun z hz ↦ interior_subset hz.1 hz.2⟩
    refine ⟨mem_interior_iff_mem_nhds.2 ?_, hS.image_zero.subset (mem_image_of_mem p hz)⟩
    filter_upwards [hS.sign_eq z hz] with w hw ⟨y, hy, hyw⟩
    rw [← sign_eq_zero_iff, hw y (hlev y hy).1 hyw, sign_eq_zero_iff]
    exact (hlev y hy).2
  obtain ⟨T, hT, hTY, hTo, hTp⟩ := exists_compact_lift hp hYc
    (hS.isPLMapOn.1.mono fun x hx ↦ hx.1.1) (hS.injOn.mono fun x hx ↦ hx.1.1)
    (H := Φ) (A := S) hΦc (fun x _ ↦ by simp only [Φ, sub_zero, one_mul, hk, levelFlow_self])
    (fun t ht x hx ↦ (hΦval t ht x hx).2)
    (fun x hx ↦ by simpa only [Φ, sub_self, zero_mul] using hx.1.2.2) hS.isCompact_zero hzero
  refine ⟨T, hT, fun z hz ↦ ?_, hTo, fun z hz x hx hxz ↦ ?_⟩
  · obtain ⟨x, hxS, hxz⟩ := hS.image_zero.subset (mem_image_of_mem p hz)
    obtain ⟨hxK, hx0⟩ := hlev x hxS
    have hx : x ∈ Y := by
      refine ⟨⟨hxK, (hx0.symm ▸ hη :), ?_⟩, by rwa [hx0, abs_zero]⟩
      rwa [show (0 : ℝ) = vertexMap K P x from hx0.symm, levelFlow_self]
    obtain ⟨G, hG0, hGp, hGT⟩ := hTp z x hx hxz
    refine hGT.2 ?_
    rw [apply_one_eq_of_constant hp hG0 fun t ↦ by
      rw [hGp, ← hxz]
      simp only [Φ, hx0, mul_zero]
      rw [show (0 : ℝ) = vertexMap K P x from hx0.symm, levelFlow_self]]
    exact hz
  · obtain ⟨G, hG0, hGp, hGT⟩ := hTp z x hx hxz
    have hG1 : h (G 1) = 0 := hGT.1 hz
    by_cases hkx : k x = 0
    · have : G 1 = z := apply_one_eq_of_constant hp hG0 fun t ↦ by
        rw [hGp, ← hxz]
        simp only [Φ, hkx, mul_zero]
        rw [show (0 : ℝ) = vertexMap K P x from hkx.symm, levelFlow_self]
      rw [← this, hG1, hkx]
    -- the sign is constant along the track and is known near its end
    have hsc : ∀ t : I, t < 1 → k (Φ (t, x)) ≠ 0 ∧
        SignType.sign (k (Φ (t, x))) = SignType.sign (k x) := fun t ht ↦ by
      have ht' : 0 < 1 - (t : ℝ) := sub_pos.2 (by exact_mod_cast ht)
      rw [(hΦval t t.2 x hx).1]
      exact ⟨mul_ne_zero ht'.ne' hkx, by rw [sign_mul, sign_pos ht', one_mul]⟩
    have hne : ∀ t : I, t < 1 → h (G t) ≠ 0 := fun t ht h0 ↦ by
      obtain ⟨y, hy, hyG⟩ := hS.image_zero.subset (mem_image_of_mem p (show h (G t) = 0 from h0))
      refine (hsc t ht).1 ?_
      rw [hS.injOn (hΦval t t.2 x hx).2.1.1 (hlev y hy).1 ((hGp t).symm.trans hyG.symm)]
      exact (hlev y hy).2
    obtain ⟨U, hU, hGU⟩ := eventually_nhds_iff.1 ((hS.sign_eq (G 1) hG1))
    have hne1 : (𝓝[<] (1 : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
    have hnhds : G ⁻¹' U ∈ 𝓝[<] (1 : I) := mem_nhdsWithin_of_mem_nhds
      (G.continuous.continuousAt.preimage_mem_nhds (hGU.1.mem_nhds hGU.2))
    obtain ⟨t, htU, ht⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem hnhds (self_mem_nhdsWithin (s := Iio (1 : I))))
    have hsign : SignType.sign (h (G t)) = SignType.sign (k x) :=
      (hU _ htU (Φ (t, x)) (hΦval t t.2 x hx).2.1.1 (hGp t).symm).trans (hsc t ht).2
    have hconn : IsPreconnected (G '' Iio 1) := isPreconnected_Iio.image _ G.continuous.continuousOn
    rw [← hG0, ← hsign]
    have hcts := (hS.continuous.continuousOn (s := G '' Iio 1))
    have h0mem : G 0 ∈ G '' Iio 1 := mem_image_of_mem G (mem_Iio.2 zero_lt_one)
    have htmem : G t ∈ G '' Iio 1 := mem_image_of_mem G ht
    rcases lt_trichotomy (h (G 0)) 0 with h0 | h0 | h0 <;>
      rcases lt_trichotomy (h (G t)) 0 with ht0 | ht0 | ht0
    all_goals try first | exact absurd h0 (hne 0 zero_lt_one) | exact absurd ht0 (hne t ht)
    · rw [sign_neg h0, sign_neg ht0]
    · obtain ⟨_, ⟨s, hs, rfl⟩, hs0⟩ :=
        hconn.intermediate_value h0mem htmem hcts ⟨h0.le, ht0.le⟩
      exact absurd hs0 (hne s hs)
    · obtain ⟨_, ⟨s, hs, rfl⟩, hs0⟩ :=
        hconn.intermediate_value htmem h0mem hcts ⟨ht0.le, h0.le⟩
      exact absurd hs0 (hne s hs)
    · rw [sign_pos h0, sign_pos ht0]

omit [FiniteDimensional ℝ E] in
/-- The lift of the closed band goes on over a part deforming onto a disc and over a part
retracting onto the exposed one, and all that is on the side of the parallel copy. -/
theorem IsSeparatingSurface.exists_cut_lift (hS : IsSeparatingSurface p K ρ P S h)
    (hp : IsCoveringMap p) {ε : ℝ} (hε : |ε| = 1) (hδ : 0 < δ) {L : Set F} {ρ' : F → M}
    (hρ'c : ContinuousOn ρ' L) (hρi : InjOn ρ' L) (hne : ∀ z, p z ∈ ρ' '' L → h z ≠ 0)
    (hR : IsClosed (ρ '' {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| ≤ δ}))
    {T₁ : Set X} (hT₁ : IsCompact T₁)
    (hT₁o : ∃ O, IsOpen O ∧
      T₁ = O ∩ p ⁻¹' (ρ '' {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| ≤ δ}))
    (hT₁s : ∀ z ∈ T₁, ∀ x ∈ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| ≤ δ}, ρ x = p z →
      SignType.sign (h z) = SignType.sign (vertexMap K P x))
    {B₀ Q N B : Set F} (hB₀ : B₀ =
      L ∩ ρ' ⁻¹' (ρ '' {y | y ∈ levelBand K P η S ∧ vertexMap K P y = ε * δ}))
    {j : (Fin 2 → ℝ) → F} (hjc : ContinuousOn j (plBall 2)) (hji : InjOn j (plBall 2))
    (hjR : j '' plSphere 1 ⊆ B₀) (hjB : j '' plBall 2 ∩ B₀ ⊆ j '' plSphere 1)
    {H : ℝ × F → F} (hQ : IsCompact Q) (hQL : Q ⊆ L) (hjQ : j '' plBall 2 ⊆ Q)
    (hQs : ∀ y ∈ Q,
      ρ' y ∈ ρ '' {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| ≤ δ} → y ∈ B₀)
    (hH : ContinuousOn H (Icc 0 1 ×ˢ Q))
    (hHQ : ∀ x ∈ Q, H (0, x) = x ∧ H (1, x) ∈ j '' plBall 2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, H (t, x) ∈ Q ∧ (x ∈ B₀ → H (t, x) ∈ B₀))
    (hN : IsCompact N) (hNL : N ⊆ L) (hBN : B ⊆ N) (hBc : IsCompact B) (hBQ : B ⊆ B₀ ∪ Q)
    (hQN : Q ∩ N ⊆ B)
    (hNs : ∀ y ∈ N,
      ρ' y ∈ ρ '' {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| ≤ δ} → y ∈ B ∧ y ∈ B₀)
    {π : F → F} (hπ : ContinuousOn π N) (hπB : MapsTo π N B) (hπid : EqOn π id B)
    (hπseg : ∀ y ∈ N, segment ℝ (π y) y ⊆ N) :
    ∃ T : Set X, IsCompact T ∧ (∃ O, IsOpen O ∧ T = O ∩ p ⁻¹' (ρ' '' (Q ∪ N))) ∧
      T₁ ∩ p ⁻¹' (ρ' '' (Q ∪ N)) =
        T ∩ p ⁻¹' (ρ '' {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| ≤ δ}) ∧
      ∀ z ∈ T, 0 < ε * h z := by
  set R₁ := ρ '' {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| ≤ δ} with hR₁
  have hε0 : ε ≠ 0 := fun e ↦ by simp [e] at hε
  have hεε : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  have hB₀R : ∀ y ∈ B₀, ρ' y ∈ R₁ := by
    intro y hy
    rw [hB₀] at hy
    obtain ⟨x, hx, hxy⟩ := hy.2
    exact ⟨x, ⟨hx.1, by rw [hx.2, abs_mul, hε, one_mul, abs_of_pos hδ]⟩, hxy⟩
  have hB₀L : B₀ ⊆ L := hB₀ ▸ inter_subset_left
  -- points of the band lift over the parallel copy are on its side
  have hside : ∀ z ∈ T₁, ∀ y ∈ B₀, ρ' y = p z → 0 < ε * h z := by
    intro z hz y hy hyz
    rw [hB₀] at hy
    obtain ⟨x, hx, hxy⟩ := hy.2
    have := hT₁s z hz x ⟨hx.1, by rw [hx.2, abs_mul, hε, one_mul, abs_of_pos hδ]⟩
      (hxy.trans hyz)
    rw [hx.2, sign_mul, sign_pos hδ, mul_one] at this
    rw [← sign_eq_one_iff, sign_mul, this, ← sign_mul, hεε, sign_one]
  have htrack : ∀ {G : C(I, X)} {φ : I → F}, (∀ t, φ t ∈ L) → (∀ t, p (G t) = ρ' (φ t)) →
      0 < ε * h (G 1) → 0 < ε * h (G 0) := fun {G φ} hφ hG h1 ↦ by
    by_contra! h0
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (isPreconnected_range G.continuous).intermediate_value
      (mem_range_self 0) (mem_range_self 1) (continuous_const.mul hS.continuous).continuousOn
      (⟨h0, h1.le⟩ : (0 : ℝ) ∈ Icc (ε * h (G 0)) (ε * h (G 1)))
    exact hne _ ⟨_, hφ t, (hG t).symm⟩ ((mul_eq_zero.1 ht).resolve_left hε0)
  -- the disc
  have hsph := plSphere_eq_sphere 1
  have hrim : IsPathConnected (j '' plSphere 1) :=
    (hsph ▸ isPathConnected_sphere (by simp) 0 zero_le_one :
      IsPathConnected (plSphere 1)).image' (hjc.mono (plSphere_subset_plBall 1))
  obtain ⟨w₀, hw₀⟩ : (plSphere 1).Nonempty :=
    hsph ▸ NormedSpace.sphere_nonempty.2 zero_le_one
  have hw₀b := plSphere_subset_plBall 1 hw₀
  have hrL : MapsTo j (plBall 2) L := fun w hw ↦ hQL (hjQ (mem_image_of_mem j hw))
  have hr₀ : j w₀ ∈ B₀ := hjR (mem_image_of_mem j hw₀)
  obtain ⟨O₁, hO₁, hT₁eq⟩ := hT₁o
  obtain ⟨D, hD, -, hDo, hDp⟩ := exists_compact_lift hp (isCompact_plBall 2) (f := ρ' ∘ j)
    (hρ'c.comp hjc hrL) (hρi.comp hji hrL) (H := fun w ↦ (1 - w.1) • w.2 + w.1 • w₀) (A := {w₀})
    (by fun_prop) (fun w _ ↦ by simp)
    (fun t ht w hw ↦ convex_plBall 2 hw hw₀b (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _))
    (fun w _ ↦ by simp) (T := T₁ ∩ p ⁻¹' {ρ' (j w₀)})
    (hT₁.inter_right (isClosed_singleton.preimage hp.continuous))
    ⟨O₁, hO₁, by
      rw [image_singleton, hT₁eq]
      ext z
      exact ⟨fun hz ↦ ⟨hz.1.1, hz.2⟩, fun hz ↦ ⟨⟨hz.1, show p z ∈ R₁ by
        rw [show p z = ρ' (j w₀) from hz.2]; exact hB₀R _ hr₀⟩, hz.2⟩⟩⟩
  have hDside : ∀ z, ∀ w ∈ plBall 2, ρ' (j w) = p z → z ∈ D → 0 < ε * h z := by
    intro z w hw hwz hz
    obtain ⟨G, hG0, hGp, hGT⟩ := hDp z w hw hwz
    rw [← hG0]
    refine htrack (fun t ↦ hrL (convex_plBall 2 hw hw₀b (sub_nonneg.2 t.2.2) t.2.1
      (sub_add_cancel _ _))) hGp ?_
    exact hside _ (hGT.1 hz).1 _ hr₀ (hGT.1 hz).2.symm
  have hDrim : ∀ z, ∀ w ∈ plSphere 1, ρ' (j w) = p z → (z ∈ T₁ ↔ z ∈ D) := by
    intro z w hw hwz
    obtain ⟨γ, hγ⟩ := hrim.joinedIn _ (mem_image_of_mem j hw) _ (mem_image_of_mem j hw₀)
    let γ' : C(I, M) := ⟨fun t ↦ ρ' (γ t), hρ'c.comp_continuous γ.continuous fun t ↦
      hB₀L (hjR (hγ t))⟩
    have hγ0 : γ' 0 = p z := by
      show ρ' (γ 0) = _
      rw [γ.source, hwz]
    let G := hp.liftPath γ' z hγ0
    have hG : ∀ t, p (G t) = ρ' (γ t) := congrFun (hp.liftPath_lifts γ' z hγ0)
    have hG0 : G 0 = z := hp.liftPath_zero γ' z hγ0
    have hGR₁ : range G ⊆ p ⁻¹' R₁ := by
      rintro _ ⟨t, rfl⟩
      rw [mem_preimage, hG]
      exact hB₀R _ (hjR (hγ t))
    have hGD : range G ⊆ p ⁻¹' ((ρ' ∘ j) '' plBall 2) := by
      rintro _ ⟨t, rfl⟩
      rw [mem_preimage, hG]
      obtain ⟨v, hv, hvt⟩ := hγ t
      exact ⟨v, plSphere_subset_plBall 1 hv, congrArg ρ' hvt⟩
    have hc := isPreconnected_range G.continuous
    have h1 : G 1 ∈ T₁ ↔ G 1 ∈ D := by
      have hp1 : p (G 1) = ρ' (j w₀) := by rw [hG, γ.target]
      obtain ⟨G', hG'0, hG'p, hG'T⟩ := hDp (G 1) w₀ hw₀b hp1.symm
      rw [hG'T, apply_one_eq_of_constant hp hG'0 fun t ↦ by
        rw [hG'p, hp1]
        simp [← add_smul]]
      exact (and_iff_left hp1).symm
    have m₀ : G 0 ∈ range G := mem_range_self 0
    have m₁ : G 1 ∈ range G := mem_range_self 1
    constructor <;> intro hz <;> rw [← hG0] at hz ⊢
    · exact mem_of_isPreconnected_of_isCompact hD hDo hc hGD m₁ m₀
        (h1.1 (mem_of_isPreconnected_of_isCompact hT₁ ⟨O₁, hO₁, hT₁eq⟩ hc hGR₁ m₀ m₁ hz))
    · exact mem_of_isPreconnected_of_isCompact hT₁ ⟨O₁, hO₁, hT₁eq⟩ hc hGR₁ m₁ m₀
        (h1.2 (mem_of_isPreconnected_of_isCompact hD hDo hc hGD m₀ m₁ hz))
  -- the part deforming onto the disc
  obtain ⟨TQ, hTQ, hTQY, hTQo, hTQp⟩ := exists_compact_lift hp hQ (hρ'c.mono hQL) (hρi.mono hQL)
    hH (fun x hx ↦ (hHQ x hx).1) (fun t ht x hx ↦ ((hHQ x hx).2.2 t ht).1)
    (A := j '' plBall 2) (fun x hx ↦ (hHQ x hx).2.1) hD (by rwa [← image_comp])
  have hQside : ∀ z ∈ TQ, 0 < ε * h z := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hTQY hz
    obtain ⟨G, hG0, hGp, hGT⟩ := hTQp z y hy hyz
    obtain ⟨w, hw, hw1⟩ := (hHQ y hy).2.1
    rw [← hG0]
    refine htrack (fun t : I ↦ hQL ((hHQ y hy).2.2 t t.2).1) hGp
      (hDside _ w hw ?_ (hGT.1 hz))
    rw [hGp, hw1]
    rfl
  have hQcompat : ∀ z, ∀ y ∈ Q, y ∈ B₀ → ρ' y = p z → (z ∈ T₁ ↔ z ∈ TQ) := by
    intro z y hy hyB hyz
    obtain ⟨G, hG0, hGp, hGT⟩ := hTQp z y hy hyz
    have hGR₁ : range G ⊆ p ⁻¹' R₁ := by
      rintro _ ⟨t, rfl⟩
      rw [mem_preimage, hGp]
      exact hB₀R _ (((hHQ y hy).2.2 t t.2).2 hyB)
    obtain ⟨w, hw, hw1⟩ := hjB ⟨(hHQ y hy).2.1,
      ((hHQ y hy).2.2 1 ⟨zero_le_one, le_rfl⟩).2 hyB⟩
    have h1 : G 1 ∈ T₁ ↔ G 1 ∈ D := hDrim _ w hw (by rw [hGp, hw1]; rfl)
    rw [hGT, ← h1]
    have hc := isPreconnected_range G.continuous
    exact ⟨fun hz ↦ mem_of_isPreconnected_of_isCompact hT₁ ⟨O₁, hO₁, hT₁eq⟩ hc hGR₁
      ⟨0, hG0⟩ (mem_range_self 1) hz, fun hz ↦ mem_of_isPreconnected_of_isCompact hT₁
      ⟨O₁, hO₁, hT₁eq⟩ hc hGR₁ (mem_range_self 1) ⟨0, hG0⟩ hz⟩
  -- the part retracting onto the exposed one
  have hρ'Q : IsClosed (p ⁻¹' (ρ' '' Q)) :=
    (hQ.image_of_continuousOn (hρ'c.mono hQL)).isClosed.preimage hp.continuous
  have hρ'N : IsClosed (p ⁻¹' (ρ' '' N)) :=
    (hN.image_of_continuousOn (hρ'c.mono hNL)).isClosed.preimage hp.continuous
  have hρ'B : IsClosed (p ⁻¹' (ρ' '' B)) :=
    (hBc.image_of_continuousOn (hρ'c.mono (hBN.trans hNL))).isClosed.preimage hp.continuous
  have h₁Q : T₁ ∩ p ⁻¹' (ρ' '' Q) = TQ ∩ p ⁻¹' R₁ := by
    ext z
    constructor
    · rintro ⟨hz, y, hy, hyz⟩
      have hzR : p z ∈ R₁ := (hT₁eq.subset hz).2
      exact ⟨(hQcompat z y hy (hQs y hy (hyz ▸ hzR)) hyz).1 hz, hzR⟩
    · rintro ⟨hz, hzR⟩
      obtain ⟨y, hy, hyz⟩ := hTQY hz
      exact ⟨(hQcompat z y hy (hQs y hy (hyz ▸ hzR)) hyz).2 hz, y, hy, hyz⟩
  obtain ⟨O₂, hO₂, hT₁Q⟩ := exists_isOpen_union_inter (hR.preimage hp.continuous) hρ'Q
    ⟨O₁, hO₁, hT₁eq⟩ hTQo h₁Q
  obtain ⟨TN, hTN, hTNY, hTNo, hTNp⟩ := exists_compact_lift hp hN (hρ'c.mono hNL) (hρi.mono hNL)
    (H := fun w ↦ (1 - w.1) • w.2 + w.1 • π w.2) (A := B)
    ((((continuousOn_const.sub continuousOn_fst).smul continuousOn_snd).add
      (continuousOn_fst.smul (hπ.comp continuousOn_snd fun w hw ↦ hw.2))))
    (fun y _ ↦ by simp)
    (fun t ht y hy ↦ hπseg y hy
      ⟨t, 1 - t, ht.1, sub_nonneg.2 ht.2, add_sub_cancel _ _, add_comm _ _⟩)
    (fun y hy ↦ by simpa using hπB hy) (T := (T₁ ∪ TQ) ∩ p ⁻¹' (ρ' '' B))
    ((hT₁.union hTQ).inter_right hρ'B)
    ⟨O₂, hO₂, by
      rw [hT₁Q]
      ext z
      refine ⟨fun hz ↦ ⟨hz.1.1, hz.2⟩, fun hz ↦ ⟨⟨hz.1, ?_⟩, hz.2⟩⟩
      obtain ⟨y, hy, hyz⟩ := hz.2
      exact (hBQ hy).imp (fun h' ↦ by show p z ∈ R₁; rw [← hyz]; exact hB₀R y h')
        fun h' ↦ ⟨y, h', hyz⟩⟩
  have hNB : ∀ z, ∀ y ∈ B, ρ' y = p z → (z ∈ TN ↔ z ∈ T₁ ∪ TQ) := by
    intro z y hy hyz
    obtain ⟨G, hG0, hGp, hGT⟩ := hTNp z y (hBN hy) hyz
    rw [hGT, apply_one_eq_of_constant hp hG0 fun t ↦ by
      rw [hGp, ← hyz, hπid hy]
      show ρ' ((1 - (t : ℝ)) • y + (t : ℝ) • y) = _
      rw [← add_smul, sub_add_cancel, one_smul]]
    exact and_iff_left ⟨y, hy, hyz⟩
  have hQN' : TQ ∩ p ⁻¹' (ρ' '' N) = TN ∩ p ⁻¹' (ρ' '' Q) := by
    ext z
    constructor
    · rintro ⟨hz, y, hy, hyz⟩
      obtain ⟨y', hy', hyz'⟩ := hTQY hz
      obtain rfl := hρi (hQL hy') (hNL hy) (hyz'.trans hyz.symm)
      exact ⟨(hNB z y' (hQN ⟨hy', hy⟩) hyz).2 (.inr hz), y', hy', hyz⟩
    · rintro ⟨hz, y, hy, hyz⟩
      obtain ⟨y', hy', hyz'⟩ := hTNY hz
      obtain rfl := hρi (hNL hy') (hQL hy) (hyz'.trans hyz.symm)
      refine ⟨((hNB z y' (hQN ⟨hy, hy'⟩) hyz).1 hz).elim (fun h₁ ↦ ?_) id, y', hy', hyz⟩
      exact (h₁Q.subset ⟨h₁, y', hy, hyz⟩).1
  refine ⟨TQ ∪ TN, hTQ.union hTN, ?_, ?_, ?_⟩
  · rw [image_union, preimage_union]
    exact exists_isOpen_union_inter hρ'Q hρ'N hTQo hTNo hQN'
  · ext z
    constructor
    · rintro ⟨hz, y, hy | hy, hyz⟩
      · obtain ⟨h₁, h₂⟩ := h₁Q.subset ⟨hz, y, hy, hyz⟩
        exact ⟨.inl h₁, h₂⟩
      · have hzR : p z ∈ R₁ := (hT₁eq.subset hz).2
        exact ⟨.inr ((hNB z y (hNs y hy (hyz ▸ hzR)).1 hyz).2 (.inl hz)), hzR⟩
    · rintro ⟨hz | hz, hzR⟩
      · obtain ⟨h₁, y, hy, hyz⟩ := h₁Q.superset ⟨hz, hzR⟩
        exact ⟨h₁, y, .inl hy, hyz⟩
      · obtain ⟨y, hy, hyz⟩ := hTNY hz
        refine ⟨?_, y, .inr hy, hyz⟩
        rcases (hNB z y (hNs y hy (hyz ▸ hzR)).1 hyz).1 hz with h' | h'
        exacts [h', (h₁Q.superset ⟨h', hzR⟩).1]
  · rintro z (hz | hz)
    · exact hQside z hz
    · obtain ⟨y, hy, hyz⟩ := hTNY hz
      obtain ⟨G, hG0, hGp, hGT⟩ := hTNp z y hy hyz
      rw [← hG0]
      refine htrack (fun t : I ↦ hNL (hπseg y hy
        ⟨t, 1 - t, t.2.1, sub_nonneg.2 t.2.2, add_sub_cancel _ _, add_comm _ _⟩)) hGp ?_
      obtain ⟨h' | h', b, hb, hbz⟩ := hGT.1 hz
      · exact hside _ h' b (hNs b (hBN hb) (hbz ▸ (hT₁eq.subset h').2)).2 hbz
      · exact hQside _ h'

end Canon.SphereTheorem
