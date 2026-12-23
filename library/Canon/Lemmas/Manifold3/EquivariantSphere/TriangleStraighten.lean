/-
Straightening arcs in a triangle of barycentric coordinates.
-/
import Canon.Lemmas.Jordan.PolygonStraightening
import Canon.Lemmas.Manifold3.EquivariantSphere.CellCone

/-!
# Straightening in a triangle

A triangle of barycentric coordinates is read in the plane as the triangle `0, 1, i`.  Finitely
many disjoint arcs across it, none with both ends on one side, are carried onto the chords between
their ends by a homeomorphism of the triangle which fixes its boundary.

## Main results

* `EquivariantSphere.exists_triangle_straightening`
-/

open Set Topology

noncomputable section

namespace EquivariantSphere

variable {V : Type*}

/-- **Straightening in a triangle.** -/
theorem exists_triangle_straightening {F : Finset V} (hF : F.card = 3) {ι : Type*} [Finite ι]
    {γ : ι → ℝ → V → ℝ} (hc : ∀ i, ContinuousOn (γ i) (Icc 0 1))
    (hi : ∀ i, InjOn (γ i) (Icc 0 1)) (hm : ∀ i, MapsTo (γ i) (Icc 0 1) (cell F))
    (hrim : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, γ i t ∈ rim F ↔ t = 0 ∨ t = 1)
    (hret : ∀ i, ∀ v ∈ F, γ i 0 v = 0 → γ i 1 v ≠ 0)
    (hdisj : Pairwise fun i j => Disjoint (γ i '' Icc 0 1) (γ j '' Icc 0 1)) :
    ∃ φ : (V → ℝ) → V → ℝ, BijOn φ (cell F) (cell F) ∧ ContinuousOn φ (cell F) ∧
      EqOn φ id (rim F) ∧ ∀ i, φ '' (γ i '' Icc 0 1) = segment ℝ (γ i 0) (γ i 1) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hF
  let f : (V → ℝ) → ℂ := fun w => ⟨w b, w c⟩
  let g : ℂ → V → ℝ := fun z v =>
    if v = a then 1 - z.re - z.im else if v = b then z.re else if v = c then z.im else 0
  have hga : ∀ z, g z a = 1 - z.re - z.im := fun z => if_pos rfl
  have hgb : ∀ z, g z b = z.re := fun z => by simp [g, hab.symm]
  have hgc : ∀ z, g z c = z.im := fun z => by simp [g, hac.symm, hbc.symm]
  have hgo : ∀ z v, v ∉ ({a, b, c} : Finset V) → g z v = 0 := fun z v hv => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [g, hv.1, hv.2.1, hv.2.2]
  have hsum : ∀ w ∈ cell ({a, b, c} : Finset V), w a + w b + w c = 1 := fun w hw => by
    have h := hw.2.2
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at h
    linarith
  have hgf : ∀ w ∈ cell ({a, b, c} : Finset V), g (f w) = w := fun w hw => by
    funext v
    by_cases hv : v ∈ ({a, b, c} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · rw [hga]
        linarith [hsum w hw]
      · exact hgb _
      · exact hgc _
    · rw [hgo _ v hv, hw.1 v hv]
  have hfg : ∀ z, f (g z) = z := fun z => Complex.ext (hgb z) (hgc z)
  let la : Fin 3 → ℂ := ![0, 1, Complex.I]
  let lb : Fin 3 → ℂ := ![1, Complex.I, 0]
  set Δ : Set ℂ := {z | ∀ k, 0 ≤ Jordan.chordSide (la k) (lb k) z} with hΔdef
  have hside : ∀ z, Jordan.chordSide (la 0) (lb 0) z = z.im ∧
      Jordan.chordSide (la 1) (lb 1) z = 1 - z.re - z.im ∧
      Jordan.chordSide (la 2) (lb 2) z = z.re := fun z => by
    refine ⟨?_, ?_, ?_⟩ <;> (simp [Jordan.chordSide, la, lb]; try ring)
  have hΔ : ∀ z, z ∈ Δ ↔ 0 ≤ z.im ∧ 0 ≤ 1 - z.re - z.im ∧ 0 ≤ z.re := fun z => by
    obtain ⟨h0, h1, h2⟩ := hside z
    simp only [hΔdef, mem_ofPred_eq, Fin.forall_fin_succ, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true, h0, h1, h2]
  have hgΔ : ∀ z ∈ Δ, g z ∈ cell ({a, b, c} : Finset V) := fun z hz => by
    obtain ⟨h0, h1, h2⟩ := (hΔ z).1 hz
    refine ⟨hgo z, fun v => ?_, ?_⟩
    · simp only [g]
      split_ifs <;> linarith
    · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, hga, hgb, hgc]
      ring
  have hfΔ : MapsTo f (cell ({a, b, c} : Finset V)) Δ := fun w hw =>
    (hΔ _).2 ⟨hw.2.1 c, by simp only [f]; linarith [hsum w hw, hw.2.1 a], hw.2.1 b⟩
  have hgc' : Continuous g := continuous_pi fun v => by
    simp only [g]
    split_ifs <;> fun_prop
  have hfc : Continuous f := by
    have : f = fun w => ((w b : ℝ) : ℂ) + (w c : ℝ) * Complex.I :=
      funext fun w => Complex.ext (by simp [f]) (by simp [f])
    rw [this]
    fun_prop
  have hΔc : IsCompact Δ := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall (x := (0 : ℂ))
      (r := 2)).subset fun z hz => ?_)
    · simp only [hΔdef, ofPred_forall]
      exact isClosed_iInter fun k => isClosed_le continuous_const (Jordan.continuous_chordSide _ _)
    · obtain ⟨h0, h1, h2⟩ := (hΔ z).1 hz
      rw [mem_closedBall_zero_iff]
      exact (Complex.norm_le_abs_re_add_abs_im z).trans
        (by rw [abs_of_nonneg h2, abs_of_nonneg h0]; linarith)
  have hnotint : ∀ w ∈ rim ({a, b, c} : Finset V), f w ∉ interior Δ := by
    intro w hw hint
    obtain ⟨v, hv, h0⟩ := hw.2
    have key : ∀ k, Jordan.chordSide (la k) (lb k) (f w) = 0 → False := fun k hk => by
      have hne : la k ≠ lb k := by
        intro he
        fin_cases k <;> simp [la, lb, Complex.ext_iff] at he
      exact (Jordan.chordSide_pos_of_mem_interior hne (A := univ)
        (interior_mono (show Δ ⊆ univ ∩ {z | 0 ≤ Jordan.chordSide (la k) (lb k) z} from
          fun z hz => ⟨mem_univ _, hz k⟩) hint)).ne' hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact key 1 (by rw [(hside _).2.1]; simp only [f]; linarith [hsum w hw.1])
    · exact key 2 (by rw [(hside _).2.2]; exact h0)
    · exact key 0 (by rw [(hside _).1]; exact h0)
  have hint : ∀ w ∈ cell ({a, b, c} : Finset V), w ∉ rim ({a, b, c} : Finset V) →
      f w ∈ interior Δ := by
    intro w hw hr
    have hpos : ∀ v ∈ ({a, b, c} : Finset V), 0 < w v := fun v hv =>
      (hw.2.1 v).lt_of_ne fun he => hr ⟨hw, v, hv, he.symm⟩
    refine Jordan.mem_interior_polygon fun k => ?_
    fin_cases k
    · exact (hside (f w)).1 ▸ hpos c (by simp)
    · change 0 < Jordan.chordSide (la 1) (lb 1) (f w)
      rw [(hside (f w)).2.1]
      simp only [f]
      linarith [hsum w hw, hpos a (by simp)]
    · exact (hside (f w)).2.2 ▸ hpos b (by simp)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hfinj : InjOn f (cell ({a, b, c} : Finset V)) := fun w hw u hu he => by
    rw [← hgf w hw, he, hgf u hu]
  have := Fintype.ofFinite ι
  obtain ⟨G, hG, hGL⟩ := Jordan.exists_homeomorph_straighten_polygon (a := la) (b := lb) hΔc
    Finset.univ (p := fun i => f (γ i 0)) (q := fun i => f (γ i 1))
    (L := fun i => f '' (γ i '' Icc 0 1))
    (fun i _ => ⟨f ∘ γ i, hfc.comp_continuousOn (hc i), hfinj.comp (hi i) (hm i),
      image_comp f (γ i) _, rfl, rfl⟩)
    (fun i _ => by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      by_cases hr : γ i t ∈ rim ({a, b, c} : Finset V)
      · rcases (hrim i t ht).1 hr with rfl | rfl
        exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
      · exact Or.inl (hint _ (hm i ht) hr))
    (fun i _ => ⟨hfΔ (hm i h01), hfΔ (hm i h11)⟩)
    (fun i _ => ⟨hnotint _ ((hrim i 0 h01).2 (Or.inl rfl)),
      hnotint _ ((hrim i 1 h11).2 (Or.inr rfl))⟩)
    (fun i _ k => by
      fin_cases k <;> intro h h'
      · exact hret i c (by simp) ((hside (f (γ i 0))).1.symm.trans h)
          ((hside (f (γ i 1))).1.symm.trans h')
      · change Jordan.chordSide (la 1) (lb 1) (f (γ i 0)) = 0 at h
        change Jordan.chordSide (la 1) (lb 1) (f (γ i 1)) = 0 at h'
        rw [(hside _).2.1] at h h'
        simp only [f] at h h'
        exact hret i a (by simp) (by linarith [hsum _ (hm i h01)])
          (by linarith [hsum _ (hm i h11)])
      · exact hret i b (by simp) ((hside (f (γ i 0))).2.2.symm.trans h)
          ((hside (f (γ i 1))).2.2.symm.trans h'))
    (fun i _ j _ hij => disjoint_left.2 fun _ ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩ =>
      disjoint_left.1 (hdisj hij) hx
        ((hfinj ((hm j).image_subset hy) ((hm i).image_subset hx) (hyz.trans hxz.symm)) ▸ hy))
  have hGs : ∀ z, z ∉ interior Δ → G.symm z = z := fun z hz =>
    G.injective (by rw [G.apply_symm_apply, hG z hz])
  have hGΔ : ∀ H : ℂ ≃ₜ ℂ, (∀ z, z ∉ interior Δ → H z = z) → MapsTo H Δ Δ := fun H hH z hz => by
    by_cases hzi : z ∈ interior Δ
    · exact interior_subset (Jordan.mapsTo_of_fix_compl H hH hzi)
    · rwa [hH z hzi]
  refine ⟨fun w => g (G.symm (f w)), ⟨fun w hw => hgΔ _ (hGΔ _ hGs (hfΔ hw)),
    fun w hw u hu he => ?_, fun y hy => ?_⟩, ?_, fun w hw => ?_, fun i => ?_⟩
  · have := congrArg f he
    simp only [hfg] at this
    exact hfinj hw hu (G.symm.injective this)
  · refine ⟨g (G (f y)), hgΔ _ (hGΔ _ hG (hfΔ hy)), ?_⟩
    simp only [hfg, G.symm_apply_apply, hgf y hy]
  · exact (hgc'.comp (G.symm.continuous.comp hfc)).continuousOn
  · change g (G.symm (f w)) = w
    rw [hGs _ (hnotint w hw), hgf w hw.1]
  · have hseg : G.symm '' (f '' (γ i '' Icc 0 1)) = segment ℝ (f (γ i 0)) (f (γ i 1)) := by
      rw [← hGL i (Finset.mem_univ i), image_image]
      simp
    calc (fun w => g (G.symm (f w))) '' (γ i '' Icc 0 1)
        = g '' (G.symm '' (f '' (γ i '' Icc 0 1))) := by simp only [image_image]
      _ = g '' segment ℝ (f (γ i 0)) (f (γ i 1)) := by rw [hseg]
      _ = segment ℝ (γ i 0) (γ i 1) := by
        rw [segment_eq_image, segment_eq_image, image_image]
        refine image_congr fun t _ => ?_
        have h0 := hgf _ (hm i h01)
        have h1 := hgf _ (hm i h11)
        rw [← h0, ← h1, hfg, hfg]
        funext v
        simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.add_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        split_ifs <;> ring

end EquivariantSphere
