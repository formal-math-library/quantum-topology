/-
The pairs of cusps of a once-punctured monogon.
-/
import Canon.Lemmas.FareySet.PuncturedDisc
import Canon.Lemmas.Topology.DiscRecentre
import Canon.Lemmas.MarkedSurface.TaggedArc.ArcEnds
import Canon.MarkedSurface.TaggedArc.Associated

/-!
# Once-punctured monogons and loops around arcs

An arc that bounds a monogon with one puncture `b` inside is the loop around the arc from its
vertex to `b` inside the monogon: over a cusp `β` at `b` and a cusp `u` at the vertex it is the
orbit of `{u, g u}`, where `g` turns once around `β`. A loop enclosing an arc is of this form.

## Main results

* `MarkedSurface.exists_isLoopAround_of_monogon`.
* `MarkedSurface.isLoopAround_of_isEnclosingLoop`, `exists_isLoopAround_of_cutsOut`.
-/

open Filter Topology Set Metric
open scoped Manifold unitInterval

namespace MarkedSurface

/-- A path with image homeomorphic to the circle, injective apart from its ends, is closed. -/
theorem eq_of_range_eq_image_sphere {X : Type*} [TopologicalSpace X] [T2Space X] {γ : I → X}
    (hγ : Continuous γ) (hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    {e : closedBall (0 : ℂ) 1 → X} (he : IsEmbedding e)
    (hC : e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} = range γ) : γ 0 = γ 1 := by
  by_contra hne
  have hγinj : Function.Injective γ := fun s t h => by
    rcases hinj s t h with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h', absurd h hne, absurd h.symm hne]
  have hemb := (hγ.isClosedEmbedding hγinj).isEmbedding
  have hmem : ∀ x : ℝ, Complex.exp (x * (2 * Real.pi * Complex.I)) ∈ closedBall (0 : ℂ) 1 :=
    fun x => by simp [Complex.norm_exp]
  let c : ℝ → closedBall (0 : ℂ) 1 := fun x => ⟨_, hmem x⟩
  have hcr : ∀ x, e (c x) ∈ range γ := fun x => hC ▸ mem_image_of_mem e
    (show (c x : ℂ) ∈ sphere (0 : ℂ) 1 by simp [c, Complex.norm_exp])
  let f : ℝ → I := fun x => hemb.toHomeomorph.symm ⟨e (c x), hcr x⟩
  have hcc : Continuous c := (Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul continuous_const)).subtype_mk _
  have hf : Continuous f :=
    hemb.toHomeomorph.symm.continuous.comp ((he.continuous.comp hcc).subtype_mk _)
  have hfinj : ∀ x y, f x = f y → ∃ k : ℤ, x = y + k := fun x y h => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (congrArg Subtype.val (he.injective
        (congrArg Subtype.val (hemb.toHomeomorph.symm.injective h))))
    refine ⟨k, ?_⟩
    have : ((x : ℂ) - ((y + k : ℝ) : ℂ)) * (2 * Real.pi * Complex.I) = 0 := by
      push_cast
      linear_combination hk
    rcases mul_eq_zero.1 this with h | h
    · exact_mod_cast sub_eq_zero.1 h
    · exact absurd h Complex.two_pi_I_ne_zero
  have hfper : f 1 = f 0 := by
    simp [f, c, Complex.exp_two_pi_mul_I]
  let D : ℝ → ℝ := fun x => (f x : ℝ) - f (x + 1 / 2)
  have hD : Continuous D := (continuous_subtype_val.comp hf).sub
    (continuous_subtype_val.comp (hf.comp (continuous_id.add continuous_const)))
  have hhalf : D (1 / 2) = -D 0 := by
    simp only [D, zero_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, hfper]
    ring
  obtain ⟨x, -, hx⟩ : (0 : ℝ) ∈ D '' uIcc 0 (1 / 2) := by
    refine intermediate_value_uIcc hD.continuousOn ?_
    rw [hhalf, mem_uIcc]
    rcases le_total (D 0) 0 with h | h
    · exact Or.inl ⟨h, by linarith⟩
    · exact Or.inr ⟨by linarith, h⟩
  obtain ⟨k, hk⟩ := hfinj x (x + 1 / 2) (Subtype.ext (sub_eq_zero.1 hx))
  have h2 : ((2 * k : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_injective h2
  omega

/-- A simple pair of translates of one cusp around a puncture is that of one turn. -/
theorem eq_one_or_eq_neg_one_of_isSimplePair {G C : Type*} [Group G] [CircularOrder C]
    [MulAction G C] [FareySet.IsFareyAction G C] {g : G} {β μ : C}
    (hg : FareySet.TurnsOnce g β μ) {n : ℤ} (h : FareySet.IsSimplePair G s(μ, g ^ n • μ)) :
    n = 1 ∨ n = -1 := by
  obtain ⟨L, hbot, hL⟩ := FareySet.exists_linearOrder_sbtw β
  have hmono := hg.strictMono hbot hL
  have h0 : n ≠ 0 := fun e => h.1 (Sym2.mk_isDiag_iff.2 (by rw [e, zpow_zero, one_smul]))
  have h1 := h.2 g
  rw [Sym2.map_mk, FareySet.crosses_iff, ← mul_smul, ← zpow_one_add] at h1
  by_contra hne
  have m0 : g ^ (0 : ℤ) • μ = μ := by rw [zpow_zero, one_smul]
  have m1 : g ^ (1 : ℤ) • μ = g • μ := by rw [zpow_one]
  have hl : ∀ i j : ℤ, i < j → g ^ i • μ < g ^ j • μ := fun i j h => hmono h
  rcases lt_or_gt_of_ne h0 with hn | hn
  · have a1 := hl n (1 + n) (by omega)
    have a2 := hl (1 + n) 0 (by omega)
    have a3 := hl 0 1 (by omega)
    rw [m0] at a2 a3
    rw [m1] at a3
    have := hbot (g ^ n • μ)
    simp only [hL] at h1
    grind
  · have a1 := hl 0 1 (by omega)
    have a2 := hl 1 n (by omega)
    have a3 := hl n (1 + n) (by omega)
    rw [m0] at a1
    rw [m1] at a1 a2
    simp only [hL] at h1
    grind

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [T2Space S] [CompactSpace S]
  {M : Finset S} {G C E ι : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}

omit [CompactSpace S] in
/-- A disc bounded by an arc with one marked point `b` inside, recentred: `b` is at `0` and the
marked point of the arc at `1`. -/
theorem exists_recentred_disc {X : Set S} (hX : IsSimpleArcCurve (𝓡∂ 2) M X)
    {e : closedBall (0 : ℂ) 1 → S} (he : IsEmbedding e)
    (hcirc : e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} = X) {b : S}
    (hb : (range e ∩ ↑M) \ X = {b}) :
    ∃ e' : closedBall (0 : ℂ) 1 → S, IsEmbedding e' ∧ range e' = range e ∧
      e' '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} = X ∧
      (∀ z, e' z ∈ M ↔ (z : ℂ) = 0 ∨ (z : ℂ) = 1) ∧
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = 0 → e' z = b := by
  obtain ⟨⟨γ, hγ, rfl, h0, h1, hinj, hint⟩, -⟩ := hX
  have heq := eq_of_range_eq_image_sphere hγ hinj he hcirc
  obtain ⟨⟨⟨w₀, hw₀⟩, hbM⟩, hbX⟩ := hb.ge rfl
  obtain ⟨z₀, hz₀, hz₀γ⟩ : γ 0 ∈ e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} :=
    hcirc.symm ▸ mem_range_self 0
  have hw1 : ‖(w₀ : ℂ)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 w₀.2) fun h =>
    hbX (hcirc ▸ hw₀ ▸ mem_image_of_mem e (mem_sphere_zero_iff_norm.2 h))
  obtain ⟨h, hh0, hh1, hh⟩ :=
    Complex.exists_homeomorph_closedBall_recentre hw1 (mem_sphere_zero_iff_norm.1 hz₀)
  refine ⟨e ∘ h, he.comp h.isEmbedding, h.surjective.range_comp e, ?_, fun z => ⟨fun hz => ?_, ?_⟩,
    fun z hz => ?_⟩
  · rw [← hcirc, image_comp]
    refine congrArg (e '' ·) ?_
    ext z
    simp only [mem_image, mem_ofPred_eq, mem_sphere_zero_iff_norm]
    exact ⟨fun ⟨x, hx, hxz⟩ => hxz ▸ (hh x).2 hx, fun hz => ⟨h.symm z,
      (hh _).1 (by rwa [h.apply_symm_apply]), h.apply_symm_apply z⟩⟩
  · by_cases hzX : e (h z) ∈ range γ
    · obtain ⟨t, ht⟩ := hzX
      have ht0 : γ t = γ 0 := by
        by_contra hne
        exact (hint t (fun e' => hne (e' ▸ rfl)) fun e' => hne (e' ▸ heq.symm)).1 (ht ▸ hz)
      have h2 : h z = z₀ := he.injective (by rw [← ht, ht0, hz₀γ])
      refine Or.inr (congrArg Subtype.val (h.injective (a₂ := ⟨1, by simp⟩) ?_))
      exact h2.trans (Subtype.ext (hh1 _ rfl).symm)
    · have h2 : h z = w₀ := he.injective ((hb.le ⟨⟨mem_range_self _, hz⟩, hzX⟩).trans hw₀.symm)
      refine Or.inl (congrArg Subtype.val (h.injective (a₂ := ⟨0, by simp⟩) ?_))
      exact h2.trans (Subtype.ext (hh0 _ rfl).symm)
  · rintro (hz | hz)
    · rw [Function.comp_apply, show h z = w₀ from Subtype.ext (hh0 z hz), hw₀]
      exact hbM
    · rw [Function.comp_apply, show h z = z₀ from Subtype.ext (hh1 z hz), hz₀γ]
      exact h0
  · rw [Function.comp_apply, show h z = w₀ from Subtype.ext (hh0 z hz), hw₀]

omit [T2Space S] [CompactSpace S] [CircularOrder C] [MulAction G E]
  [SimplyConnectedSpace E] in
/-- The circle of a recentred disc has the pair of cusps of its lift. -/
theorem hasCuspPair_circle {X : Set S} (hX : IsSimpleArcCurve (𝓡∂ 2) M X)
    {e : closedBall (0 : ℂ) 1 → S} (he : IsEmbedding e)
    (hcirc : e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} = X)
    (hmem : ∀ z, e z ∈ M ↔ (z : ℂ) = 0 ∨ (z : ℂ) = 1) {Φ : FareySet.strip → E} {g : G} {μ : C}
    (hΦ : Continuous Φ) (hp : ∀ w, (p (Φ w)).1 = e (FareySet.discExp w))
    (hμ : ∀ k : ℤ, Tendsto Φ (FareySet.vertexEnd k) (cusp (g ^ k • μ))) :
    HasCuspPair p cusp X s(μ, g • μ) := by
  have hm : ∀ t : I, Complex.exp ((t : ℝ) * (2 * Real.pi * Complex.I)) ∈ closedBall (0 : ℂ) 1 :=
    fun t => by simp [Complex.norm_exp]
  let δ : I → closedBall (0 : ℂ) 1 := fun t => ⟨_, hm t⟩
  have hδ1 : ∀ t : I, (δ t : ℂ) = 1 → t = 0 ∨ t = 1 := fun t h => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
    have e1 : ((t : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
      rw [Complex.ofReal_intCast]
      exact mul_right_cancel₀ Complex.two_pi_I_ne_zero hk
    have e2 := Complex.ofReal_injective e1
    have h0 : (0 : ℝ) ≤ k := e2 ▸ t.2.1
    have h1 : (k : ℝ) ≤ 1 := e2 ▸ t.2.2
    norm_cast at h0 h1
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact Or.inl (Subtype.ext (by simpa using e2))
    · exact Or.inr (Subtype.ext (by simpa using e2))
  obtain ⟨u, hu⟩ := FareySet.isLiftedArc_circle hΦ hp hμ (δ := δ) fun _ => rfl
  have hr : range (e ∘ δ) = X := by
    rw [← hcirc, range_comp]
    refine congrArg (e '' ·) (Subset.antisymm ?_ fun z hz => ?_)
    · rintro _ ⟨t, rfl⟩
      simp [δ, Complex.norm_exp]
    · obtain ⟨θ, hθ⟩ := Complex.norm_eq_one_iff (z : ℂ) |>.1 (mem_sphere_zero_iff_norm.1 hz)
      refine ⟨⟨Int.fract (θ / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        Subtype.ext ?_⟩
      show Complex.exp _ = _
      rw [← hθ, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-⌊θ / (2 * Real.pi)⌋, ?_⟩
      simp only [Int.fract]
      push_cast
      field_simp
      ring
  have hend : ∀ t : I, e (δ t) ∈ M → t = 0 ∨ t = 1 := fun t h => by
    rcases (hmem _).1 h with h | h
    · exact absurd h (Complex.exp_ne_zero _)
    · exact hδ1 t h
  obtain ⟨⟨γ, -, hγr, h0, h1, -, hint⟩, -⟩ := hX
  refine ⟨e ∘ δ, he.continuous.comp ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    continuous_subtype_val).mul continuous_const)).subtype_mk _), hr, (hmem _).2 (Or.inr ?_),
    (hmem _).2 (Or.inr ?_), fun s t h => ?_, fun t n0 n1 => ?_, u, μ, g • μ, hu, rfl⟩
  · simp [δ]
  · simp [δ, Complex.exp_two_pi_mul_I]
  · obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (congrArg Subtype.val (he.injective h))
    have e1 :
        (((s : ℝ) : ℂ) - (((t : ℝ) + (k : ℝ) : ℝ) : ℂ)) * (2 * Real.pi * Complex.I) = 0 := by
      push_cast
      linear_combination hk
    have e2 : (s : ℝ) = (t : ℝ) + k :=
      Complex.ofReal_injective (sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_right
        Complex.two_pi_I_ne_zero))
    have hk0 : (-1 : ℝ) ≤ k := by linarith [s.2.1, t.2.2]
    have hk1 : (k : ℝ) ≤ 1 := by linarith [s.2.2, t.2.1]
    norm_cast at hk0 hk1
    obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    · push_cast at e2
      exact Or.inr (Or.inl ⟨Subtype.ext (show (s : ℝ) = 0 by linarith [s.2.1, t.2.2]),
        Subtype.ext (show (t : ℝ) = 1 by linarith [s.2.1, t.2.2])⟩)
    · exact Or.inl (Subtype.ext (by simpa using e2))
    · push_cast at e2
      exact Or.inr (Or.inr ⟨Subtype.ext (show (s : ℝ) = 1 by linarith [s.2.2, t.2.1]),
        Subtype.ext (show (t : ℝ) = 0 by linarith [s.2.2, t.2.1])⟩)
  · have hn : e (δ t) ∉ M := fun h => (hend t h).elim n0 n1
    refine ⟨hn, ?_⟩
    obtain ⟨t', ht'⟩ : (e ∘ δ) t ∈ range γ := hγr.symm ▸ hr ▸ mem_range_self t
    rw [← ht']
    exact (hint t' (fun h => hn (show (e ∘ δ) t ∈ M by rw [← ht', h]; exact h0))
      fun h => hn (show (e ∘ δ) t ∈ M by rw [← ht', h]; exact h1)).2

variable (T : FareySet.IdealTriangulation G p cusp ι)

/-- **An arc bounding a monogon with one marked point `b` inside is a loop around an arc at `b`**,
and every arc in the monogon through `b` is that arc. -/
theorem exists_isLoopAround_of_monogon {l : Arc (𝓡∂ 2) M} {X : Set S}
    (hl : l.IsRepresentative X) {e : closedBall (0 : ℂ) 1 → S} (he : IsEmbedding e)
    (hcirc : e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} = X) {b : S}
    (hb : (range e ∩ ↑M) \ X = {b}) :
    ∃ (o : FareySet.ArcOrbit C G) (q : FareySet.CuspOrbit C G), markedPoint T q = b ∧
      FareySet.IsLoopAround (arcOrbit T l) o q ∧
      ∀ (a : Arc (𝓡∂ 2) M) (Y : Set S), a.IsRepresentative Y → Y ⊆ range e → b ∈ Y →
        arcOrbit T a = o := by
  have := T.isFareyAction
  obtain ⟨hX, rfl⟩ := hl
  obtain ⟨e, he, hre, hcirc, hmem, he0⟩ :
      ∃ e' : closedBall (0 : ℂ) 1 → S, IsEmbedding e' ∧ range e' = range e ∧
        e' '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} = X ∧
        (∀ z, e' z ∈ M ↔ (z : ℂ) = 0 ∨ (z : ℂ) = 1) ∧
        ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = 0 → e' z = b :=
    exists_recentred_disc hX he hcirc hb
  rw [← hre]
  obtain ⟨Φ, g, β, μ, hΦ, hp, hβ, hμ, hgβ, hcβ, hcμ⟩ :=
    T.exists_lift_puncturedDisc M.finite_toSet he.continuous hmem
      (z₀ := ⟨0, by simp⟩) (z₁ := ⟨1, by simp⟩) rfl rfl
  have hbv : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = 1 → e z ≠ b := fun z hz h => by
    have := congrArg Subtype.val (he.injective (h.trans (he0 ⟨0, by simp⟩ rfl).symm))
    rw [hz] at this
    exact one_ne_zero this
  have horb : ∀ k : G, k • β ≠ μ := fun k hk => hbv ⟨1, by simp⟩ rfl (by
    rw [← hcμ, ← hk, T.cuspPoint_smul, hcβ, he0 _ rfl])
  -- the pair of the segment
  have hsimp : FareySet.IsSimplePair G s(β, μ) := by
    let δ : I → closedBall (0 : ℂ) 1 := fun t => ⟨((t : ℝ) : ℂ), by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg t.2.1]; exact t.2.2⟩
    obtain ⟨u, x, y, hu, hx, hy⟩ := FareySet.exists_isLiftedArc_puncturedDisc hΦ hp hβ hμ
      (δ := δ) ((Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _)
      (fun t n0 n1 => ⟨fun h => n0 (Subtype.ext (Complex.ofReal_injective h)),
        fun h => n1 (Subtype.ext (Complex.ofReal_injective h))⟩) (Or.inl rfl) (Or.inr rfl)
    obtain rfl : x = β := by
      rcases hx with ⟨-, h⟩ | ⟨h, -⟩
      exacts [h, absurd h (by simp [δ])]
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, y = g ^ k • μ := by
      rcases hy with ⟨h, -⟩ | ⟨-, h⟩
      exacts [absurd h (by simp [δ]), h]
    have hgk : g ^ k • x = x := zpow_mem (K := MulAction.stabilizer G x) hgβ k
    have hne : x ≠ g ^ k • μ := fun h => horb 1 (by
      rw [one_smul]; exact smul_left_cancel (g ^ k) (hgk.trans h))
    have hs : FareySet.IsSimplePair G s(x, g ^ k • μ) := ⟨by simpa using hne, fun j => by
      simpa using T.not_crosses_smul_of_injective hu
        (fun s t h => Subtype.ext (Complex.ofReal_injective
          (congrArg Subtype.val (he.injective h)) :)) j⟩
    have := hs.map (g ^ (-k))
    rwa [Sym2.map_mk, ← mul_smul _ _ μ, ← zpow_add, neg_add_cancel, zpow_zero, one_smul,
      zpow_neg, inv_smul_eq_iff.2 hgk.symm] at this
  have hloop := hasCuspPair_circle hX he hcirc hmem hΦ hp hμ
  obtain ⟨hil, hsl, hlo⟩ := arcOrbit_eq_mk T (a := Arc.mk X hX) ⟨hX, rfl⟩ hloop
  have hgμ : g • μ ≠ μ := fun h => hsl.1 (Sym2.mk_isDiag_iff.2 h.symm)
  have hpc : FareySet.IsPunctureCusp G β :=
    ⟨g, fun h => hgμ (by rw [h, one_smul]), hgβ⟩
  have hβμ : β ≠ μ := fun h => horb 1 (by rw [one_smul, h])
  obtain ⟨U, -, hU, -⟩ := T.exists_reflTransGen_isEdge hβμ fun k => by simpa using hsimp.2 k
  obtain ⟨g₀, hg₀⟩ := U.exists_turnsOnce hU hpc
  obtain ⟨n, rfl⟩ := hg₀.eq_zpow g hgβ
  have hone := eq_one_or_eq_neg_one_of_isSimplePair hg₀ hsl
  refine ⟨FareySet.ArcOrbit.mk s(β, μ) (hpc.isInnerPair hβμ) hsimp, FareySet.CuspOrbit.mk β,
    by rw [markedPoint_mk, hcβ, he0 _ rfl],
    ⟨β, μ, g₀, rfl, hg₀, horb, rfl, ?_⟩, fun a Y ha hY hbY => ?_⟩
  · rw [hlo]
    refine Quotient.sound ?_
    rcases hone with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨g₀, by
        rw [Sym2.map_mk, ← mul_smul, zpow_neg_one, mul_inv_cancel, one_smul, Sym2.eq_swap]⟩
  · obtain ⟨hYa, rfl⟩ := ha
    obtain ⟨γ, hγ, rfl, h0, h1, hinj, hint⟩ := hYa.1
    let δ : I → closedBall (0 : ℂ) 1 := fun t =>
      he.toHomeomorph.symm ⟨γ t, hY (mem_range_self t)⟩
    have hδ : ∀ t, e (δ t) = γ t := fun t =>
      congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨γ t, hY (mem_range_self t)⟩)
    have hδ01 : ∀ t, γ t ∈ M ↔ ((δ t : ℂ) = 0 ∨ (δ t : ℂ) = 1) := fun t => by
      rw [← hδ]; exact hmem _
    obtain ⟨u, x, y, hu, hx, hy⟩ := FareySet.exists_isLiftedArc_puncturedDisc hΦ hp hβ hμ
      (δ := δ) (he.toHomeomorph.symm.continuous.comp (hγ.subtype_mk _))
      (fun t n0 n1 => not_or.1 fun h => (hint t n0 n1).1 ((hδ01 t).2 h))
      ((hδ01 0).1 h0) ((hδ01 1).1 h1)
    rw [show e ∘ δ = γ from funext hδ] at hu
    have hpair : HasCuspPair p cusp (range γ) s(x, y) :=
      ⟨γ, hγ, rfl, h0, h1, hinj, hint, u, x, y, hu, rfl⟩
    obtain ⟨hi, hs, hao⟩ := arcOrbit_eq_mk T (a := Arc.mk _ hYa) ⟨hYa, rfl⟩ hpair
    rw [hao, FareySet.ArcOrbit.mk_eq_mk_iff]
    rcases hx with ⟨hx0, rfl⟩ | ⟨hx1, k, rfl⟩ <;> rcases hy with ⟨hy0, rfl⟩ | ⟨hy1, k', rfl⟩
    · exact absurd (Sym2.mk_isDiag_iff.2 rfl) hs.1
    · refine ⟨((g₀ ^ n) ^ k')⁻¹, ?_⟩
      rw [Sym2.map_mk, inv_smul_smul, inv_smul_eq_iff.2
        (show x = (g₀ ^ n) ^ k' • x from (zpow_mem (K := MulAction.stabilizer G x) hgβ k').symm)]
    · refine ⟨((g₀ ^ n) ^ k)⁻¹, ?_⟩
      rw [Sym2.map_mk, inv_smul_smul, inv_smul_eq_iff.2
        (show y = (g₀ ^ n) ^ k • y from (zpow_mem (K := MulAction.stabilizer G y) hgβ k).symm),
        Sym2.eq_swap]
    · exfalso
      obtain ⟨t, ht⟩ := hbY
      have hb0 : γ t ≠ e ⟨1, by simp⟩ := ht ▸ (hbv _ rfl).symm
      have : t = 0 ∨ t = 1 := by
        by_contra hne
        exact (hint t (fun h => hne (Or.inl h)) fun h => hne (Or.inr h)).1
          (ht ▸ (he0 ⟨0, by simp⟩ rfl) ▸ (hmem _).2 (Or.inl rfl))
      rcases this with rfl | rfl
      · exact hb0 (by rw [← hδ, show δ 0 = ⟨1, by simp⟩ from Subtype.ext hx1])
      · exact hb0 (by rw [← hδ, show δ 1 = ⟨1, by simp⟩ from Subtype.ext hy1])

/-- **A loop enclosing an arc is the loop around its orbit.** -/
theorem isLoopAround_of_isEnclosingLoop {l a : Arc (𝓡∂ 2) M} {b : S}
    (h : l.IsEnclosingLoop a b) :
    ∃ q, markedPoint T q = b ∧ FareySet.IsLoopAround (arcOrbit T l) (arcOrbit T a) q := by
  obtain ⟨hba, X, Y, hX, hY, e, he, hcirc, hYe, hb⟩ := h
  obtain ⟨o, q, hq, hlo, ho⟩ := exists_isLoopAround_of_monogon T hX he hcirc hb
  refine ⟨q, hq, ?_⟩
  obtain ⟨hYc, rfl⟩ := hY
  rw [ho _ Y ⟨hYc, rfl⟩ hYe (show b ∈ Y ∩ ↑M from hba).1]
  exact hlo

/-- An arc that cuts out a once-punctured monogon is a loop around an orbit. -/
theorem exists_isLoopAround_of_cutsOut {l : Arc (𝓡∂ 2) M}
    (h : l.CutsOutOncePuncturedMonogon) :
    ∃ o q, FareySet.IsLoopAround (arcOrbit T l) o q := by
  obtain ⟨X, hX, e, he, hcirc, hcard⟩ := h
  obtain ⟨b, hb⟩ := ncard_eq_one.1 hcard
  obtain ⟨o, q, -, hlo, -⟩ := exists_isLoopAround_of_monogon T hX he hcirc hb
  exact ⟨o, q, hlo⟩

end MarkedSurface
