/-
A return and the arc of the bottom circle between its ends.
-/
import Canon.Lemmas.Jordan.PeriodicLines
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.BankTurn
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Returns
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.SideReturn
import Canon.Lemmas.Surface.ComplementSides
import Canon.Lemmas.Surface.CrossingSides
import Canon.Lemmas.Surface.FlipParity

/-!
# The parity of the crossings on the arc of a return

Let the circle `E` of the level part it into two sides and let a segment of it return to a
translate of its spot.  The translates of its lift form a line of the plane, which has two sides,
and along the lift these agree with the sides of `E`.  An arc of the bottom circle between the
ends lies just off the spot on one side of the line, so it leaves the first end and reaches the
second on one side of `E`, and crosses `E` an even number of times between them.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.mem_side_iff`
* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.even_ncard_arc`
* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.even_ncard_arc_of_separates`
* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.even_ncard_circle`
-/

open Set Function Filter Topology Metric Complex
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {E U V : Set L} {e : ℝ → L} {a b : ℝ} {c : ℝ → ℂ} {p q : ℤ}

/-- In two open sets that are disjoint a preconnected set is in one. -/
private theorem subset_side {X : Type*} [TopologicalSpace X] {U V s : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hd : Disjoint U V) (hs : IsPreconnected s) (h : s ⊆ U ∪ V) :
    s ⊆ U ∨ s ⊆ V :=
  isPreconnected_iff_subset_of_disjoint.1 hs U V hU hV h (by rw [hd.inter_eq, inter_empty])

/-- The two halves of a small disc about a crossing are on the two sides. -/
private theorem exists_half_sides (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    (hunion : U ∪ V = Eᶜ) (hclU : E ⊆ closure U) (hclV : E ⊆ closure V)
    (k : OpenPartialHomeomorph L ℂ) {x : L} (hx : x ∈ k.source) (hx0 : k x = 0)
    (hE : ∀ y ∈ k.source, y ∈ E ↔ (k y).im = 0) :
    ∃ (τ r : ℝ), (τ = 1 ∨ τ = -1) ∧ 0 < r ∧ ball (0 : ℂ) r ⊆ k.target ∧
      ∀ y ∈ ball (0 : ℂ) r, (0 < τ * y.im → k.symm y ∈ U) ∧ (τ * y.im < 0 → k.symm y ∈ V) := by
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 k.open_target 0 (hx0 ▸ k.map_source hx)
  have hhalf : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      k.symm '' (ball (0 : ℂ) r ∩ {y | 0 < s * y.im}) ⊆ U ∨
        k.symm '' (ball (0 : ℂ) r ∩ {y | 0 < s * y.im}) ⊆ V := fun s hs => by
    have hconv : Convex ℝ (ball (0 : ℂ) r ∩ {y | 0 < s * y.im}) := by
      refine (convex_ball _ _).inter ?_
      rcases hs with rfl | rfl
      · simpa using convex_halfSpace_im_gt (0 : ℝ)
      · simpa using convex_halfSpace_im_lt (0 : ℝ)
    refine subset_side hU hV hd (hconv.isPreconnected.image _ (k.continuousOn_symm.mono
      fun y hy => hrt hy.1)) ?_
    rintro _ ⟨y, ⟨hy, hys⟩, rfl⟩
    rw [hunion, mem_compl_iff, hE _ (k.map_target (hrt hy)), k.right_inv (hrt hy)]
    intro h0
    simp [h0] at hys
  have hmeet : ∀ T : Set L, Disjoint T E → x ∈ closure T → ∃ y ∈ ball (0 : ℂ) r,
      y.im ≠ 0 ∧ k.symm y ∈ T := fun T hT hxT => by
    obtain ⟨z, ⟨hz, hzr⟩, hzT⟩ := mem_closure_iff_nhds.1 hxT _ (inter_mem
      (k.open_source.mem_nhds hx) ((k.continuousAt hx).preimage_mem_nhds
        (show ball (0 : ℂ) r ∈ 𝓝 (k x) by rw [hx0]; exact ball_mem_nhds _ hr)))
    exact ⟨k z, hzr, fun h => disjoint_left.1 hT hzT ((hE z hz).2 h), by rwa [k.left_inv hz]⟩
  have hUE : Disjoint U E := disjoint_left.2 fun z hz => hunion.le (Or.inl hz)
  have hVE : Disjoint V E := disjoint_left.2 fun z hz => hunion.le (Or.inr hz)
  have hxE : x ∈ E := (hE x hx).2 (by simp [hx0])
  obtain ⟨yU, hyU, hyU0, hyUU⟩ := hmeet U hUE (hclU hxE)
  obtain ⟨yV, hyV, hyV0, hyVV⟩ := hmeet V hVE (hclV hxE)
  obtain ⟨τ, hτ, hτU⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ 0 < τ * yU.im := by
    rcases lt_or_gt_of_ne hyU0 with h | h
    exacts [⟨-1, Or.inr rfl, by linarith⟩, ⟨1, Or.inl rfl, by linarith⟩]
  have hτ' : -τ = 1 ∨ -τ = -1 := by rcases hτ with rfl | rfl <;> norm_num
  have hUhalf : ∀ y ∈ ball (0 : ℂ) r, 0 < τ * y.im → k.symm y ∈ U := fun y hy hys =>
    ((hhalf τ hτ).resolve_right fun h => hd.le_bot ⟨hyUU, h ⟨yU, ⟨hyU, hτU⟩, rfl⟩⟩)
      ⟨y, ⟨hy, hys⟩, rfl⟩
  have hVneg : τ * yV.im < 0 := by
    rcases lt_or_gt_of_ne (mul_ne_zero (show τ ≠ 0 by rcases hτ with rfl | rfl <;> norm_num)
      hyV0) with h | h
    · exact h
    · exact absurd ⟨hUhalf yV hyV h, hyVV⟩ fun h' => hd.le_bot h'
  refine ⟨τ, r, hτ, hr, hrt, fun y hy => ⟨hUhalf y hy, fun hys => ?_⟩⟩
  exact ((hhalf (-τ) hτ').resolve_left fun h =>
      hd.le_bot ⟨h ⟨yV, ⟨hyV, show 0 < -τ * yV.im by linarith⟩, rfl⟩, hyVV⟩)
    ⟨y, ⟨hy, show 0 < -τ * y.im by linarith⟩, rfl⟩

/-- The length of the offset inside the band. -/
private theorem norm_inside {y : ℂ} (h1 : ‖y‖ < 1) (h0 : 0 < ‖y‖) :
    ‖((‖y‖⁻¹ - 1 : ℝ) : ℂ) * (y / (‖y‖ : ℂ))‖ = ‖y‖⁻¹ - 1 := by
  rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm, div_self h0.ne',
    mul_one, Real.norm_of_nonneg (sub_nonneg.2 ((one_le_inv₀ h0).2 h1.le))]

/-- The length of the offset outside the band. -/
private theorem norm_outside {y : ℂ} (h1 : 1 < ‖y‖) :
    ‖((‖y‖ - 1 : ℝ) : ℂ) * -(starRingEnd ℂ) (y / (‖y‖ : ℂ))‖ = ‖y‖ - 1 := by
  rw [norm_mul, norm_neg, Complex.norm_conj, norm_div, Complex.norm_real, Complex.norm_real,
    norm_norm, div_self (zero_lt_one.trans h1).ne', mul_one,
    Real.norm_of_nonneg (sub_nonneg.2 h1.le)]

namespace IsReturn

/-- The translates of the lift of a return form a line with two sides: a set that is open and
closed off the translates, invariant under the translation, with both values near each point of
the lift. -/
private theorem exists_lineSide (hret : F.IsReturn (fun t => (e t : M)) a b c)
    (hinj : InjOn e (Ioo a b)) (hv : c b = c a + (p + q * I)) (hv0 : (p : ℂ) + q * I ≠ 0) :
    ∃ (G : Set ℂ) (S : Set ℂ), IsOpen S ∧ IsOpen (Gᶜ \ S) ∧ IsClosed G ∧
      (∀ z, z + (p + q * I) ∈ S ↔ z ∈ S) ∧
      (∀ z ∈ G, z ∉ spots → ∃ t ∈ Ioo a b, F.chart z = e t) ∧
      ∀ t ∈ Ioo a b, c t ∈ G ∧ c t ∈ closure S ∧ c t ∈ closure (Gᶜ \ S) := by
  set v : ℂ := (p : ℂ) + q * I with hvdef
  have hab := hret.lt
  set τ : ℝ → ℝ := fun x => a + x * (b - a)
  have hτ : ∀ {x}, x ∈ Icc (0 : ℝ) 1 → τ x ∈ Icc a b := fun hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  set δ : ℝ → ℂ := fun x => c (τ x) - (x : ℂ) * v
  have hδ : ContinuousOn δ (Icc 0 1) :=
    (hret.continuousOn.comp (by fun_prop) fun x hx => hτ hx).sub (by fun_prop)
  have hδ01 : δ 0 = δ 1 := by simp [δ, τ, hv]
  set g : ℝ → ℂ := fun t => (t : ℂ) * v + δ (Int.fract t)
  have hg : Continuous g :=
    (Complex.continuous_ofReal.mul continuous_const).add (hδ.comp_fract'' hδ01)
  have hgj : ∀ t, g t = c (τ (Int.fract t)) + (⌊t⌋ : ℂ) * v := fun t => by
    have : (t : ℂ) = (⌊t⌋ : ℂ) + (Int.fract t : ℝ) := by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, Int.floor_add_fract]
    simp only [g, δ, this]
    ring
  have hnv : ∀ (n : ℤ) (z : ℂ), z + (n : ℂ) * v = z + (((n * p : ℤ) : ℂ) + ((n * q : ℤ) : ℂ) * I) :=
    fun n z => by rw [hvdef]; push_cast; ring
  have hspot : ∀ {z : ℂ} (n : ℤ), z ∈ spots → z + (n : ℂ) * v ∈ spots := fun {z} n hz =>
    mem_spots_of_class hz (latticeClass_eq_iff.2 ⟨_, _, hnv n z⟩)
  have hoff : ∀ {t}, Int.fract t ≠ 0 → τ (Int.fract t) ∈ Ioo a b := fun {t} ht => by
    have h0 := (Int.fract_nonneg t).lt_of_ne' ht
    exact ⟨by nlinarith, by nlinarith [Int.fract_lt_one t]⟩
  have hgspot : ∀ t, g t ∈ spots ↔ Int.fract t = 0 := fun t => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra h0
      refine (hret.lift _ (hoff h0)).1 ?_
      have := hspot (-⌊t⌋) h
      rw [hgj] at this
      push_cast at this
      rwa [add_assoc, ← add_mul, add_neg_cancel, zero_mul, add_zero] at this
    · rw [hgj, h]
      refine hspot _ ?_
      simpa [τ] using hret.mem_start
  set κ : ℂ := 2 * π * I / v with hκ
  have hκ0 : κ ≠ 0 := div_ne_zero two_pi_I_ne_zero hv0
  have hκv : κ * v = 2 * π * I := div_mul_cancel₀ _ hv0
  obtain ⟨hJ, -, hpre⟩ := Jordan.isJordanCurve_exp_line (F := fun t => κ * g t)
    (continuous_const.mul hg) (fun t => by
      simp only [hgj, Int.fract_add_one, Int.floor_add_one]
      push_cast
      linear_combination hκv) fun s t h => by
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
      have he : g s = g t + (n : ℂ) * v := by
        apply mul_left_cancel₀ hκ0
        linear_combination hn - (n : ℂ) * hκv
      have hfr : Int.fract t = Int.fract s := by
        by_cases hs : Int.fract s = 0
        · have := hspot (-n) ((hgspot s).2 hs)
          rw [he] at this
          push_cast at this
          rw [add_assoc, ← add_mul, add_neg_cancel, zero_mul, add_zero] at this
          rw [hs, (hgspot t).1 this]
        have ht : Int.fract t ≠ 0 := fun ht => hs ((hgspot s).1 (he ▸ hspot n ((hgspot t).2 ht)))
        have hcs : ∀ {x}, Int.fract x ≠ 0 → F.chart (g x) = e (τ (Int.fract x)) := fun {x} hx => by
          rw [hgj, hnv, F.chart_add_lattice (hret.lift _ (hoff hx)).1, (hret.lift _ (hoff hx)).2]
        have h1 := hcs hs
        rw [he, hnv, F.chart_add_lattice fun h => ht ((hgspot t).1 h), hcs ht] at h1
        have := hinj (hoff ht) (hoff hs) (Subtype.ext h1)
        simp only [τ, add_right_inj] at this
        exact mul_right_cancel₀ (sub_ne_zero.2 hab.ne') this
      exact Int.fract_eq_fract.1 hfr |>.imp fun m hm => by linarith
  set J : Set ℂ := range fun t => cexp (κ * g t)
  set φ : ℂ → ℂ := fun z => cexp (κ * z)
  have hφ : Continuous φ := by fun_prop
  have hφo : IsOpenMap φ :=
    Complex.isOpenMap_exp.comp (Homeomorph.mulLeft₀ κ hκ0).isOpenMap
  have hG : φ ⁻¹' J = range g := by
    ext z
    have := Set.ext_iff.1 hpre (κ * z)
    simp only [mem_preimage, mem_range] at this ⊢
    exact this.trans ⟨fun ⟨t, ht⟩ => ⟨t, mul_left_cancel₀ hκ0 ht⟩,
      fun ⟨t, ht⟩ => ⟨t, by rw [ht]⟩⟩
  have hcompl : (φ ⁻¹' J)ᶜ \ φ ⁻¹' Jordan.inside J = φ ⁻¹' Jordan.outside J := by
    ext z
    simp only [Set.mem_sdiff, mem_compl_iff, mem_preimage]
    exact ⟨fun ⟨h, h'⟩ => (Jordan.mem_inside_or_mem_outside h).resolve_left h',
      fun h => ⟨h.1, fun h' => (Jordan.disjoint_inside_outside J).le_bot ⟨h', h⟩⟩⟩
  refine ⟨φ ⁻¹' J, φ ⁻¹' Jordan.inside J, hJ.isOpen_inside.preimage hφ, ?_,
    hJ.isCompact.isClosed.preimage hφ, fun z => ?_, fun z hz hzs => ?_, fun t ht => ?_⟩
  · rw [hcompl]
    exact hJ.isOpen_outside.preimage hφ
  · simp only [φ, mem_preimage, mul_add, hκv, Complex.exp_add, exp_two_pi_mul_I, mul_one]
  · obtain ⟨t, rfl⟩ := hG.le hz
    have h0 : Int.fract t ≠ 0 := fun h => hzs ((hgspot t).2 h)
    exact ⟨_, hoff h0, by rw [hgj, hnv, F.chart_add_lattice (hret.lift _ (hoff h0)).1,
      (hret.lift _ (hoff h0)).2]⟩
  · have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
    have hmem : c t ∈ φ ⁻¹' J := hG.ge ⟨(t - a) / (b - a), by
      have hf : Int.fract ((t - a) / (b - a)) = (t - a) / (b - a) := Int.fract_eq_self.2
        ⟨div_nonneg (by linarith [ht.1]) (by linarith),
          (div_lt_one (by linarith)).2 (by linarith [ht.2])⟩
      rw [hgj, hf, Int.floor_eq_zero_iff.2 (hf ▸ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)]
      simp [τ, div_mul_cancel₀ _ hba]⟩
    refine ⟨hmem, hφo.preimage_closure_subset_closure_preimage
      (frontier_subset_closure (hJ.frontier_inside.ge hmem)), ?_⟩
    rw [hcompl]
    exact hφo.preimage_closure_subset_closure_preimage
      (frontier_subset_closure (hJ.frontier_outside.ge hmem))

variable (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V) (hunion : U ∪ V = Eᶜ)
  (hclU : E ⊆ closure U) (hclV : E ⊆ closure V)
  (hflat : ∀ x ∈ E, ∀ O ∈ 𝓝 x, ∃ W ⊆ O, IsOpen W ∧ x ∈ W ∧
    IsPreconnected (W ∩ U) ∧ IsPreconnected (W ∩ V))

include hU hV hd hunion hclU hclV hflat

omit hU hV hclV in
/-- Along the lift the sides of the line are the sides of `E`, one rule throughout. -/
private theorem exists_rule (hret : F.IsReturn (fun t => (e t : M)) a b c)
    (heE : ∀ t, e t ∈ E) {G S : Set ℂ} (hS : IsOpen S) (hS' : IsOpen (Gᶜ \ S))
    (hG : ∀ z ∈ G, z ∉ spots → ∃ t ∈ Ioo a b, F.chart z = e t)
    (hmem : ∀ t ∈ Ioo a b, c t ∈ G ∧ c t ∈ closure S ∧ c t ∈ closure (Gᶜ \ S)) :
    ∃ P : Prop, ∀ t ∈ Ioo a b, ∀ᶠ z in 𝓝 (c t), ∀ x : L, (x : M) = F.chart z → x ∉ E →
      (z ∈ S ↔ (x ∈ U ↔ P)) := by
  set R : ℝ → Prop → Prop := fun t P => ∀ᶠ z in 𝓝 (c t), ∀ x : L, (x : M) = F.chart z → x ∉ E →
    (z ∈ S ↔ (x ∈ U ↔ P))
  have hex : ∀ t ∈ Ioo a b, ∃ P, R t P := fun t ht => by
    obtain ⟨hts, hte⟩ := hret.lift t ht
    obtain ⟨k, hk, hkc⟩ := F.exists_chartInverse hts
    have hke : k (c t) = e t := Subtype.ext ((hkc _ hk).2.2.trans hte)
    obtain ⟨W, hWO, hW, hxW, hWU, hWV⟩ := hflat _ (heE t) k.target
      (k.open_target.mem_nhds (hke ▸ k.map_source hk))
    have hW' : IsOpen (k.source ∩ k ⁻¹' W) := k.isOpen_inter_preimage hW
    have hcW : c t ∈ k.source ∩ k ⁻¹' W := ⟨hk, show k (c t) ∈ W from hke ▸ hxW⟩
    -- off `E` a point near the lift is off the line
    have hsub : ∀ T : Set L, T ⊆ Eᶜ → k.symm '' (W ∩ T) ⊆ S ∪ (Gᶜ \ S) := by
      rintro T hT _ ⟨x, ⟨hxW, hxT⟩, rfl⟩
      have hs := k.map_target (hWO hxW)
      by_cases hxS : k.symm x ∈ S
      · exact Or.inl hxS
      refine Or.inr ⟨fun hxG => ?_, hxS⟩
      obtain ⟨u, -, hu⟩ := hG _ hxG (hkc _ hs).1
      refine hT hxT ?_
      have : x = e u := Subtype.ext (by rw [← hu, ← (hkc _ hs).2.2, k.right_inv (hWO hxW)])
      exact this ▸ heE u
    have hone : ∀ T : Set L, IsPreconnected (W ∩ T) → T ⊆ Eᶜ →
        k.symm '' (W ∩ T) ⊆ S ∨ k.symm '' (W ∩ T) ⊆ Gᶜ \ S := fun T hT hTE =>
      subset_side hS hS' (disjoint_left.2 fun z hz hz' => hz'.2 hz)
        (hT.image _ (k.continuousOn_symm.mono fun x hx => hWO hx.1)) (hsub T hTE)
    -- both sides come near the point off `E`
    have hboth : ∀ T : Set ℂ, IsOpen T → c t ∈ closure T →
        ∃ z ∈ T, z ∈ k.source ∧ k z ∈ W ∧ k z ∉ E := fun T hT hcl => by
      obtain ⟨z, hzW, hzT⟩ := mem_closure_iff.1 hcl _ hW' hcW
      by_cases hzE : k z ∈ E
      · obtain ⟨x, ⟨y, ⟨⟨hy, hyW⟩, hyT⟩, rfl⟩, hxU⟩ := mem_closure_iff.1 (hclU hzE) _
          (k.isOpen_image_of_subset_source (hW'.inter hT) fun y hy => hy.1.1)
          ⟨z, ⟨hzW, hzT⟩, rfl⟩
        exact ⟨y, hyT, hy, hyW, fun h => hunion.le (Or.inl hxU) h⟩
      · exact ⟨z, hzT, hzW.1, hzW.2, hzE⟩
    have hUE : U ⊆ Eᶜ := fun x hx => hunion.le (Or.inl hx)
    have hVE : V ⊆ Eᶜ := fun x hx => hunion.le (Or.inr hx)
    have hin : ∀ z ∈ k.source, k z ∈ W → k z ∉ E →
        z ∈ k.symm '' (W ∩ U) ∧ k z ∈ U ∨ z ∈ k.symm '' (W ∩ V) ∧ k z ∉ U := by
      intro z hz hzW hzE
      rcases hunion.ge hzE with h | h
      · exact Or.inl ⟨⟨k z, ⟨hzW, h⟩, k.left_inv hz⟩, h⟩
      · exact Or.inr ⟨⟨k z, ⟨hzW, h⟩, k.left_inv hz⟩, fun h' => hd.le_bot ⟨h', h⟩⟩
    obtain ⟨z₁, hz₁, hz₁s, hz₁W, hz₁E⟩ := hboth S hS (hmem t ht).2.1
    obtain ⟨z₂, hz₂, hz₂s, hz₂W, hz₂E⟩ := hboth _ hS' (hmem t ht).2.2
    refine ⟨k z₁ ∈ U, ?_⟩
    filter_upwards [hW'.mem_nhds hcW] with z hz x hx hxE
    obtain rfl : x = k z := Subtype.ext (hx.trans (hkc _ hz.1).2.2.symm)
    have h1 := hin z₁ hz₁s hz₁W hz₁E
    have h2 := hin z₂ hz₂s hz₂W hz₂E
    have h3 := hin z hz.1 hz.2 hxE
    rcases hone U hWU hUE with hu | hu <;> rcases hone V hWV hVE with hw | hw
    · exact (hz₂.2 (h2.elim (fun h => hu h.1) fun h => hw h.1)).elim
    · have g1 : k z₁ ∈ U := (h1.resolve_right fun h => (hw h.1).2 hz₁).2
      rcases h3 with h | h
      · exact iff_of_true (hu h.1) (iff_of_true h.2 g1)
      · exact iff_of_false (hw h.1).2 fun g => h.2 (g.2 g1)
    · have g1 : k z₁ ∉ U := (h1.resolve_left fun h => (hu h.1).2 hz₁).2
      rcases h3 with h | h
      · exact iff_of_false (hu h.1).2 fun g => g1 (g.1 h.2)
      · exact iff_of_true (hw h.1) (iff_of_false h.2 g1)
    · exact (h1.elim (fun h => (hu h.1).2 hz₁) fun h => (hw h.1).2 hz₁).elim
  obtain ⟨m, hm⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 hret.lt
  obtain ⟨P, hP⟩ := hex m hm
  refine ⟨P, fun t ht => ?_⟩
  choose! Q hQ using hex
  -- two rules that hold near one point agree
  have huniq : ∀ t ∈ Ioo a b, ∀ P P', R t P → R t P' → (P ↔ P') := fun t ht P P' hP hP' => by
    obtain ⟨hts, hte⟩ := hret.lift t ht
    obtain ⟨k, hk, hkc⟩ := F.exists_chartInverse hts
    obtain ⟨O, hO, hOopen, hcO⟩ := _root_.mem_nhds_iff.1
      ((hP.and hP').and (k.open_source.mem_nhds hk))
    have hke : k (c t) = e t := Subtype.ext ((hkc _ hk).2.2.trans hte)
    obtain ⟨x, ⟨z, hz, rfl⟩, hxU⟩ := mem_closure_iff.1 (hclU (heE t)) _
      (k.isOpen_image_of_subset_source hOopen fun z hz => (hO hz).2) (hke ▸ mem_image_of_mem k hcO)
    have hxE : k z ∉ E := fun h => hunion.le (Or.inl hxU) h
    have g := (hkc _ (hO hz).2).2.2
    have g1 := (hO hz).1.1 _ g hxE
    have g2 := (hO hz).1.2 _ g hxE
    exact ⟨fun h => (g2.1 (g1.2 (iff_of_true hxU h))).1 hxU,
      fun h => (g1.1 (g2.2 (iff_of_true hxU h))).1 hxU⟩
  have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Ioo (a := a) (b := b))
  have hloc : IsLocallyConstant fun t : Ioo a b => Q t := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    have hct : ContinuousAt c t := hret.continuousOn.continuousAt (Icc_mem_nhds t.2.1 t.2.2)
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (hct.eventually (hQ t t.2).eventually_nhds)] with s hs
    exact propext (huniq s s.2 _ _ (hQ s s.2) hs)
  have hPQ : P = Q t := (propext (huniq m hm _ _ hP (hQ m hm))).trans
    (hloc.apply_eq_of_preconnectedSpace ⟨m, hm⟩ ⟨t, ht⟩)
  exact hPQ ▸ hQ t ht

/-- **The arc of a return stays on one side.** An arc of the bottom circle between the ends of a
return to a translate of its spot leaves the first end on the side on which it reaches the
second. -/
theorem mem_side_iff [T2Space M] (hS : Port.HasPlaneCharts L)
    (hret : F.IsReturn (fun t => (e t : M)) a b c)
    (he : Continuous e) (hinj : InjOn e (Ioo a b)) (heE : ∀ t, e t ∈ E)
    (hoff : ∀ t ∈ Ioo a b, (e t : M) ∉ D) (hv : c b = c a + (p + q * I))
    (hv0 : (p : ℂ) + q * I ≠ 0) {θ : ℝ → L} (hθ : Continuous θ) {u w : ℝ} (huw : u < w)
    (hθi : InjOn θ (Icc u w)) (hθD : ∀ s, (θ s : M) ∈ D) (hu : θ u = e a) (hw : θ w = e b)
    (hcross : ∀ s, (s = u ∨ s = w) → ∃ k : OpenPartialHomeomorph L ℂ, θ s ∈ k.source ∧
      k (θ s) = 0 ∧ k '' (E ∩ k.source) = {z | z.im = 0} ∩ k.target ∧
      k '' ((Subtype.val ⁻¹' D) ∩ k.source) = {z | z.re = 0} ∩ k.target) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, (θ (u + d) ∈ U ↔ θ (w - d) ∈ U) := by
  obtain ⟨G, S, hSo, hSo', hGc, hper, hG, hmem⟩ := hret.exists_lineSide hinj hv hv0
  obtain ⟨P, hP⟩ := exists_rule hd hunion hclU hflat hret heE hSo hSo' hG hmem
  have hQ : c a ∈ spots := hret.mem_start
  obtain ⟨K, hKt, hKm, hKD⟩ := F.exists_bankChart hS hQ
  have hKdir : ∀ s, θ s ∈ K.source ∧ ‖K (θ s)‖ = 1 := fun s => by
    obtain ⟨x, hx⟩ := (F.range_bank _ hQ).ge ⟨hθD s, (θ s).2⟩
    have hxB : (x : ℂ) ∈ bankBand := by
      show ‖(x : ℂ)‖ ∈ Ioo _ _
      rw [Circle.norm_coe]
      constructor <;> norm_num
    have hxs : K.symm x = θ s := Subtype.ext (by rw [hKm _ hxB, F.bankMap_circle, hx])
    rw [← hxs, K.right_inv (hKt ▸ hxB)]
    exact ⟨K.map_target (hKt ▸ hxB), Circle.norm_coe x⟩
  -- the plane point inside the band
  set Ψ : ℂ → ℂ := fun y => c a + (‖y‖⁻¹ - 1 : ℝ) * (y / (‖y‖ : ℂ))
  set In : Set ℂ := bankBand ∩ ball 0 1
  have hIn : ∀ y ∈ In, ‖y‖ < 1 := fun y hy => mem_ball_zero_iff.1 hy.2
  have hΨ : ∀ y ∈ In, Ψ y ∉ spots ∧ (K.symm y : M) = F.chart (Ψ y) := fun y hy =>
    ⟨notMem_inside hQ hy.1 (hIn y hy), by rw [hKm _ hy.1, F.bankMap_inside (hIn y hy)]⟩
  have hΨc : ContinuousOn Ψ In := fun y hy => by
    have h0 : ‖y‖ ≠ 0 := by linarith [hy.1.1]
    have hy0 : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
    exact (continuousAt_const.add (((Complex.continuous_ofReal.continuousAt).comp
      ((continuous_norm.continuousAt.inv₀ h0).sub continuousAt_const)).mul
        (continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
          hy0))).continuousWithinAt
  have hconst : ∀ s : Set ℂ, IsPreconnected s → s ⊆ In →
      (∀ y ∈ s, K.symm y ∉ e '' Icc a b) →
      ∀ y ∈ s, ∀ y' ∈ s, (Ψ y ∈ S ↔ Ψ y' ∈ S) := fun s hs hsI hse y hy y' hy' => by
    rcases subset_side hSo hSo' (disjoint_left.2 fun z hz hz' => hz'.2 hz)
      (hs.image _ (hΨc.mono hsI)) (by
        rintro _ ⟨y, hy, rfl⟩
        by_cases hyS : Ψ y ∈ S
        · exact Or.inl hyS
        refine Or.inr ⟨fun hyG => ?_, hyS⟩
        obtain ⟨t, ht, hte⟩ := hG _ hyG (hΨ y (hsI hy)).1
        exact hse y hy ⟨t, Ioo_subset_Icc_self ht,
          Subtype.ext (by rw [(hΨ y (hsI hy)).2, hte])⟩) with h | h
    · exact iff_of_true (h (mem_image_of_mem Ψ hy)) (h (mem_image_of_mem Ψ hy'))
    · exact iff_of_false (h (mem_image_of_mem Ψ hy)).2 (h (mem_image_of_mem Ψ hy')).2
  -- at each end: near the bank the line side follows the side of `E`
  have hend : ∀ (s : ℝ) (dir : ℝ), (dir = 1 ∧ s = u ∨ dir = -1 ∧ s = w) →
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ ρ : ℝ in 𝓝[<] 1,
        (Ψ (ρ * K (θ (s + dir * d))) ∈ S ↔ (θ (s + dir * d) ∈ U ↔ P)) := by
    intro s dir hs
    have hdir : dir = 1 ∨ dir = -1 := hs.imp And.left And.left
    obtain ⟨tE, hts, htE⟩ : ∃ tE, θ s = e tE ∧ (tE = a ∨ tE = b) := by
      rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [⟨a, hu, Or.inl rfl⟩, ⟨b, hw, Or.inr rfl⟩]
    obtain ⟨k, hks, hk0, hkE, hkD⟩ := hcross s (hs.imp And.right And.right)
    rw [MarkedSurface.image_inter_source_eq_iff] at hkE hkD
    obtain ⟨τ, r₀, hτ, hr₀, hrt₀, hhalf⟩ :=
      exists_half_sides hU hV hd hunion hclU hclV k hks hk0 hkE
    have hy₀ : ‖K (θ s)‖ = 1 := (hKdir s).2
    have h0t : (0 : ℂ) ∈ k.target := hrt₀ (mem_ball_self hr₀)
    have hk0' : k.symm 0 = θ s := by rw [← hk0, k.left_inv hks]
    obtain ⟨r, hr, hrr, hrK⟩ : ∃ r > 0, r ≤ r₀ ∧ ∀ y ∈ ball (0 : ℂ) r, k.symm y ∈ K.source := by
      obtain ⟨r₁, hr₁, h⟩ := Metric.eventually_nhds_iff_ball.1
        (show ∀ᶠ y in 𝓝 (0 : ℂ), k.symm y ∈ K.source from
          (k.continuousAt_symm h0t).preimage_mem_nhds
            (K.open_source.mem_nhds (hk0'.symm ▸ (hKdir s).1)))
      exact ⟨min r₀ r₁, lt_min hr₀ hr₁, min_le_left _ _,
        fun y hy => h y (ball_subset_ball (min_le_right _ _) hy)⟩
    have hrt : ball (0 : ℂ) r ⊆ k.target := (ball_subset_ball hrr).trans hrt₀
    set d' := K.symm.trans k
    have hd's : K (θ s) ∈ d'.source := ⟨K.map_source (hKdir s).1,
      show K.symm (K (θ s)) ∈ k.source by rwa [K.left_inv (hKdir s).1]⟩
    have hd'0 : d' (K (θ s)) = 0 := (congrArg k (K.left_inv (hKdir s).1)).trans hk0
    obtain ⟨σ, hσ, hsign⟩ := exists_sign_of_circle_chart d' hd's hy₀ hd'0 fun x hx => by
      have h1 := hKD _ (K.map_target hx.1)
      rw [K.right_inv hx.1] at h1
      exact h1.symm.trans (hkD _ hx.2)
    -- a small box at the crossing, read in the band
    obtain ⟨r₂, hr₂, hr₂r, hbox⟩ : ∃ r₂ > 0, r₂ ≤ r ∧ ∀ y ∈ ball (0 : ℂ) r₂, y.re ≠ 0 →
        0 < σ * y.re * (1 - ‖K (k.symm y)‖) := by
      have hcont : ContinuousAt (fun y => K (k.symm y)) 0 :=
        ContinuousAt.comp (g := K) (by rw [hk0']; exact K.continuousAt (hKdir s).1)
          (k.continuousAt_symm h0t)
      obtain ⟨r₁, hr₁, h⟩ := Metric.eventually_nhds_iff_ball.1 (hcont.eventually
        (show ∀ᶠ x in 𝓝 (K (k.symm 0)), _ by rw [hk0']; exact hsign))
      refine ⟨min r r₁, lt_min hr hr₁, min_le_left _ _, fun y hy hy0 => ?_⟩
      have hyr := ball_subset_ball (min_le_left r r₁) hy
      have hd' : d' (K (k.symm y)) = y := by
        show k (K.symm (K (k.symm y))) = y
        rw [K.left_inv (hrK y hyr), k.right_inv (hrt hyr)]
      have hne : ‖K (k.symm y)‖ ≠ 1 := fun h1 => hy0 <| by
        have := (hkD _ (k.map_target (hrt hyr))).1 ((hKD _ (hrK y hyr)).2 h1)
        rwa [k.right_inv (hrt hyr)] at this
      have := h y (ball_subset_ball (min_le_right r r₁) hy) hne
      rwa [hd'] at this
    have hboxIn : ∀ y ∈ ball (0 : ℂ) r₂, 0 < σ * y.re → K (k.symm y) ∈ In := fun y hy hy0 => by
      have := hbox y hy (by rintro h0; simp [h0] at hy0)
      have hlt : ‖K (k.symm y)‖ < 1 := by
        by_contra hle
        nlinarith [mul_nonneg hy0.le (sub_nonneg.2 (not_lt.1 hle))]
      exact ⟨hKt ▸ K.map_source (hrK y (ball_subset_ball hr₂r hy)), mem_ball_zero_iff.2 hlt⟩
    -- the segment runs into the inner side
    obtain ⟨t, ht, htx, hct⟩ : ∃ t ∈ Ioo a b, (k (e t) ∈ ball (0 : ℂ) r₂ ∧ e t ∈ k.source ∧
        0 < σ * (k (e t)).re) ∧ ∃ n : ℤ, Ψ (K (e t)) = c t + (n : ℂ) * (p + q * I) := by
      have hev : ∀ᶠ t in 𝓝 tE, e t ∈ k.source ∧ k (e t) ∈ ball (0 : ℂ) r₂ ∧
          e t ∈ K.source ∧ K (e t) ∈ bankBand := by
        have hek : k (e tE) = 0 := by rw [← hts, hk0]
        filter_upwards [he.continuousAt.eventually (k.open_source.mem_nhds (hts ▸ hks)),
          ((k.continuousAt (hts ▸ hks)).comp he.continuousAt).eventually
            (show ∀ᶠ y in 𝓝 (k (e tE)), y ∈ ball (0 : ℂ) r₂ from
              hek.symm ▸ ball_mem_nhds _ hr₂),
          he.continuousAt.eventually (K.open_source.mem_nhds (hts ▸ (hKdir s).1))]
          with t h1 h2 h3
        exact ⟨h1, h2, h3, hKt ▸ K.map_source h3⟩
      set F' : Filter ℝ := 𝓝[Ioo a b] tE
      have : F'.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
        rw [closure_Ioo hret.lt.ne]
        rcases htE with rfl | rfl
        exacts [left_mem_Icc.2 hret.lt.le, right_mem_Icc.2 hret.lt.le])
      obtain ⟨n, hn⟩ : ∃ n : ℤ, c tE + (n : ℂ) * (p + q * I) = c a := by
        rcases htE with rfl | rfl
        exacts [⟨0, by simp⟩, ⟨-1, by rw [hv]; push_cast; ring⟩]
      have hnear : ∀ᶠ t in F', ‖c t + (n : ℂ) * (p + q * I) - c a‖ < 1 / 4 := by
        have h1 : Tendsto (fun t => ‖c t + (n : ℂ) * (p + q * I) - c a‖) F' (𝓝 0) := by
          have := (((hret.continuousOn tE (by
            rcases htE with rfl | rfl
            exacts [left_mem_Icc.2 hret.lt.le, right_mem_Icc.2 hret.lt.le])).mono
              Ioo_subset_Icc_self).tendsto.add_const ((n : ℂ) * (p + q * I))).sub_const (c a)
          rw [hn, sub_self] at this
          simpa using this.norm
        exact h1.eventually (gt_mem_nhds (by norm_num))
      obtain ⟨t, ⟨ht, h4⟩, h1, h2, h3, h5⟩ := ((eventually_mem_nhdsWithin.and hnear).and
        (hev.filter_mono nhdsWithin_le_nhds)).exists
      have hne1 : ‖K (e t)‖ ≠ 1 := fun h => hoff t ht ((hKD _ h3).2 h)
      have hmap : F.bankMap (c a) (K (e t)) = F.chart (c t + (n : ℂ) * (p + q * I)) := by
        rw [← hKm _ h5, K.left_inv h3, show c t + (n : ℂ) * (p + q * I) =
          c t + (((n * p : ℤ) : ℂ) + ((n * q : ℤ) : ℂ) * I) by push_cast; ring,
          F.chart_add_lattice (hret.lift t ht).1, (hret.lift t ht).2]
      have hnots : c t + (n : ℂ) * (p + q * I) ∉ spots := by
        intro h
        refine (hret.lift t ht).1 (mem_spots_of_class h
          (latticeClass_eq_iff.2 ⟨-(n * p), -(n * q), by push_cast; ring⟩))
      have hlt : ‖K (e t)‖ < 1 := by
        by_contra hle
        have hgt : 1 < ‖K (e t)‖ := lt_of_le_of_ne (not_lt.1 hle) (Ne.symm hne1)
        rw [F.bankMap_outside hgt] at hmap
        have hoffset := norm_outside (y := K (e t)) hgt
        have heq := F.eq_of_chart_eq (notMem_outside hQ h5 hgt) hnots hmap (by
          refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (c a) _) ?_
          rw [norm_sub_rev (c a)]
          have : ‖c a + (1 / 2 : ℝ) + (‖K (e t)‖ - 1 : ℝ) * -(starRingEnd ℂ)
              (K (e t) / (‖K (e t)‖ : ℂ)) - c a‖ ≤ 1 / 2 + 1 / 5 := by
            rw [add_assoc, add_sub_cancel_left]
            refine (norm_add_le _ _).trans ?_
            rw [hoffset, Complex.norm_real, Real.norm_eq_abs]
            norm_num
            linarith [h5.2]
          linarith)
        rw [← heq, add_assoc, add_sub_cancel_left] at h4
        have := norm_sub_norm_le (((1 / 2 : ℝ) : ℂ)) (-((‖K (e t)‖ - 1 : ℝ) *
          -(starRingEnd ℂ) (K (e t) / (‖K (e t)‖ : ℂ))))
        rw [sub_neg_eq_add, norm_neg, hoffset, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at this
        linarith [h5.2]
      rw [F.bankMap_inside hlt] at hmap
      have hre0 : (k (e t)).re ≠ 0 := fun h => hoff t ht ((hkD _ h1).2 h)
      refine ⟨t, ht, ⟨h2, h1, ?_⟩, n, F.eq_of_chart_eq (notMem_inside hQ h5 hlt) hnots hmap ?_⟩
      · have := hbox _ h2 hre0
        rw [k.left_inv h1] at this
        by_contra hle
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) (sub_pos.2 hlt).le]
      · refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (c a) _) ?_
        rw [norm_sub_rev (c a)]
        have : ‖Ψ (K (e t)) - c a‖ ≤ 1 / 4 := by
          rw [add_sub_cancel_left, norm_inside hlt (by linarith [h5.1])]
          have : ‖K (e t)‖⁻¹ ≤ (4 / 5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h5.1.le
          norm_num at this
          linarith
        linarith
    obtain ⟨n, hn⟩ := hct
    have hperN : ∀ (m : ℤ) (z : ℂ), z + (m : ℂ) * (p + q * I) ∈ S ↔ z ∈ S := fun m => by
      induction m using Int.induction_on with
      | zero => simp
      | succ i ih =>
        intro z
        rw [← ih z]
        conv_rhs => rw [← hper]
        push_cast
        ring_nf
      | pred i ih =>
        intro z
        rw [← ih z]
        conv_lhs => rw [← hper]
        push_cast
        ring_nf
    -- the rule on the two quarters at the inner side
    have hquarter : ∀ y ∈ ball (0 : ℂ) r₂, 0 < σ * y.re → y.im ≠ 0 →
        (Ψ (K (k.symm y)) ∈ S ↔ (k.symm y ∈ U ↔ P)) := by
      intro y hy hy1 hy2
      obtain ⟨m, hm, hmy⟩ : ∃ m : ℝ, (m = 1 ∨ m = -1) ∧ 0 < m * y.im := by
        rcases lt_or_gt_of_ne hy2 with h | h
        exacts [⟨-1, Or.inr rfl, by linarith⟩, ⟨1, Or.inl rfl, by linarith⟩]
      set Q : Set ℂ := ball (0 : ℂ) r₂ ∩ {x | 0 < σ * x.re ∧ 0 < m * x.im}
      have hQsub : ∀ x ∈ Q, x ∈ k.target ∧ k.symm x ∈ K.source := fun x hx =>
        ⟨hrt (ball_subset_ball hr₂r hx.1), hrK x (ball_subset_ball hr₂r hx.1)⟩
      have hQc : IsPreconnected Q := by
        refine Convex.isPreconnected ((convex_ball _ _).inter ?_)
        rcases hσ with rfl | rfl <;> rcases hm with rfl | rfl <;>
          simp only [one_mul, neg_mul, neg_pos, Set.ofPred_and]
        exacts [(convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0),
          (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0),
          (convex_halfSpace_re_lt 0).inter (convex_halfSpace_im_gt 0),
          (convex_halfSpace_re_lt 0).inter (convex_halfSpace_im_lt 0)]
      have hQE : ∀ x ∈ Q, k.symm x ∉ E := fun x hx hxE => by
        have := (hkE _ (k.map_target (hQsub x hx).1)).1 hxE
        rw [k.right_inv (hQsub x hx).1] at this
        simpa [show x.im = 0 from this] using hx.2.2
      have hQside : ∀ x ∈ Q, ∀ x' ∈ Q, (k.symm x ∈ U ↔ k.symm x' ∈ U) := fun x hx x' hx' => by
        rcases subset_side hU hV hd (hQc.image _ (k.continuousOn_symm.mono fun x hx =>
          (hQsub x hx).1)) (by rintro _ ⟨x, hx, rfl⟩; exact hunion.ge (hQE x hx)) with h | h
        · exact iff_of_true (h (mem_image_of_mem _ hx)) (h (mem_image_of_mem _ hx'))
        · exact iff_of_false (fun g => hd.le_bot ⟨g, h (mem_image_of_mem _ hx)⟩)
            fun g => hd.le_bot ⟨g, h (mem_image_of_mem _ hx')⟩
      have hQS : ∀ x ∈ Q, ∀ x' ∈ Q, (Ψ (K (k.symm x)) ∈ S ↔ Ψ (K (k.symm x')) ∈ S) :=
        fun x hx x' hx' => hconst ((fun x => K (k.symm x)) '' Q)
          (hQc.image _ (K.continuousOn.comp (k.continuousOn_symm.mono fun x hx => (hQsub x hx).1)
            fun x hx => (hQsub x hx).2))
          (by rintro _ ⟨x, hx, rfl⟩; exact hboxIn x hx.1 hx.2.1) (by
            rintro _ ⟨x, hx, rfl⟩ ⟨t', -, h⟩
            rw [K.left_inv (hQsub x hx).2] at h
            exact hQE x hx (h ▸ heE t')) _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hx')
      -- come near the segment
      set x₀ : ℂ := k (e t)
      have hx₀im : x₀.im = 0 := (hkE _ htx.2.1).1 (heE t)
      have hx₀r := hrt (ball_subset_ball hr₂r htx.1)
      have hsource : e t ∈ K.source := k.left_inv htx.2.1 ▸ hrK x₀ (ball_subset_ball hr₂r htx.1)
      set Z : ℂ → ℂ := fun x => Ψ (K (k.symm x)) + (-n : ℂ) * (p + q * I)
      have hx₀In : K (k.symm x₀) ∈ In := hboxIn x₀ htx.1 htx.2.2
      have hZ : ContinuousAt Z x₀ := by
        refine ContinuousAt.add ?_ continuousAt_const
        refine ContinuousAt.comp (g := Ψ) ((hΨc _ hx₀In).continuousAt ?_)
          (ContinuousAt.comp (g := K) (K.continuousAt ?_) (k.continuousAt_symm hx₀r))
        · exact (isOpen_bankBand.inter isOpen_ball).mem_nhds hx₀In
        · rwa [k.left_inv htx.2.1]
      have hZ0 : Z x₀ = c t := by
        simp only [Z, x₀, k.left_inv htx.2.1, hn]
        ring
      have hev : ∀ᶠ x in 𝓝 x₀, (∀ z : L, (z : M) = F.chart (Z x) → z ∉ E →
          (Z x ∈ S ↔ (z ∈ U ↔ P))) ∧ x ∈ ball (0 : ℂ) r₂ ∧ 0 < σ * x.re :=
        (hZ.eventually (show ∀ᶠ z in 𝓝 (Z x₀), _ by rw [hZ0]; exact hP t ht)).and
          (Filter.Eventually.and (isOpen_ball.mem_nhds htx.1) (IsOpen.mem_nhds
            (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)) htx.2.2))
      have hcl : x₀ ∈ closure {x : ℂ | 0 < m * x.im} := by
        have hm0 : Tendsto (fun h : ℝ => x₀ + (m * h : ℝ) * I) (𝓝[>] 0) (𝓝 x₀) := by
          refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
          exact (by fun_prop : Continuous fun h : ℝ => x₀ + (m * h : ℝ) * I).tendsto' 0 _ (by simp)
        refine mem_closure_of_tendsto hm0 (eventually_nhdsWithin_of_forall fun h hh => ?_)
        simp [hx₀im]
        rcases hm with rfl | rfl <;> simpa using hh
      obtain ⟨x, ⟨hx1, hx2, hx3⟩, hx4⟩ := mem_closure_iff_nhds.1 hcl _ hev
      have hxQ : x ∈ Q := ⟨hx2, hx3, hx4⟩
      have hxI := hboxIn x hx2 hx3
      have hrule := hx1 (k.symm x) (by
        rw [show Z x = Ψ (K (k.symm x)) + (((-n * p : ℤ) : ℂ) + ((-n * q : ℤ) : ℂ) * I) by
            simp only [Z]; push_cast; ring, F.chart_add_lattice (hΨ _ hxI).1, ← (hΨ _ hxI).2,
          K.left_inv (hQsub x hxQ).2]) (hQE x hxQ)
      rw [show Z x = Ψ (K (k.symm x)) + ((-n : ℤ) : ℂ) * (p + q * I) by simp [Z], hperN] at hrule
      rw [hQS y ⟨hy, hy1, hmy⟩ x hxQ, hQside y ⟨hy, hy1, hmy⟩ x hxQ]
      exact hrule
    -- the bottom circle just past the end, and just inside of it
    have hnear : ∀ᶠ d : ℝ in 𝓝[>] 0, θ (s + dir * d) ∈ k.source ∧
        k (θ (s + dir * d)) ∈ ball (0 : ℂ) r₂ ∧ s + dir * d ∈ Icc u w ∧ d ≠ 0 := by
      have ht0 : Tendsto (fun d : ℝ => s + dir * d) (𝓝[>] 0) (𝓝 s) :=
        ((by fun_prop : Continuous fun d : ℝ => s + dir * d).tendsto' 0 s (by simp)).mono_left
          nhdsWithin_le_nhds
      filter_upwards [(hθ.continuousAt.tendsto.comp ht0).eventually (k.open_source.mem_nhds hks),
        (((k.continuousAt hks).comp hθ.continuousAt).tendsto.comp ht0).eventually
          (show ∀ᶠ y in 𝓝 ((k ∘ θ) s), y ∈ ball (0 : ℂ) r₂ by
            rw [comp_apply, hk0]; exact ball_mem_nhds _ hr₂),
        self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.2 huw))] with d h1 h2 h3 h4
      refine ⟨h1, h2, ?_, (mem_Ioi.1 h3).ne'⟩
      have h3' : 0 < d := h3
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
    filter_upwards [hnear] with d ⟨h1, h2, h3, hd0⟩
    set y₀ := k (θ (s + dir * d))
    have hy0re : y₀.re = 0 := (hkD _ h1).1 (hθD _)
    have hy0im : y₀.im ≠ 0 := fun h => by
      have heq : θ (s + dir * d) = θ s := k.injOn h1 hks
        ((Complex.ext (z := y₀) (w := 0) (by simpa using hy0re) (by simpa using h)).trans hk0.symm)
      have := hθi h3 (by rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [huw.le]) heq
      rcases hdir with rfl | rfl <;> exact hd0 (by linarith)
    have hρ : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ * K (θ (s + dir * d)) ∈ In ∧
        K.symm (ρ * K (θ (s + dir * d))) ∈ k.source ∧
        k (K.symm (ρ * K (θ (s + dir * d)))) ∈ ball (0 : ℂ) r₂ ∧
        (k (K.symm (ρ * K (θ (s + dir * d))))).im * y₀.im > 0 := by
      obtain ⟨hKs, hK1⟩ := hKdir (s + dir * d)
      set y₁ := K (θ (s + dir * d))
      have ht1 : Tendsto (fun ρ : ℝ => (ρ : ℂ) * y₁) (𝓝[<] 1) (𝓝 y₁) :=
        ((by fun_prop : Continuous fun ρ : ℝ => (ρ : ℂ) * y₁).tendsto' 1 y₁ (by simp)).mono_left
          nhdsWithin_le_nhds
      have hy1t : y₁ ∈ K.target := K.map_source hKs
      have hK' : K.symm y₁ = θ (s + dir * d) := K.left_inv hKs
      have hcontk : ContinuousAt (fun y => k (K.symm y)) y₁ :=
        ContinuousAt.comp (g := k) (by rw [hK']; exact k.continuousAt h1) (K.continuousAt_symm hy1t)
      filter_upwards [ht1.eventually (isOpen_bankBand.mem_nhds (hKt ▸ hy1t)),
        ((K.continuousAt_symm hy1t).tendsto.comp ht1).eventually
          (show ∀ᶠ x in 𝓝 (K.symm y₁), x ∈ k.source by rw [hK']; exact k.open_source.mem_nhds h1),
        (hcontk.tendsto.comp ht1).eventually
          (show ∀ᶠ x in 𝓝 (k (K.symm y₁)), x ∈ ball (0 : ℂ) r₂ ∧ x.im * y₀.im > 0 by
            rw [hK']
            exact Filter.Eventually.and (isOpen_ball.mem_nhds h2) ((isOpen_lt continuous_const
              (Complex.continuous_im.mul continuous_const)).mem_nhds (mul_self_pos.2 hy0im))),
        self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds one_pos)] with ρ h4 h5 h6 h7 h8
      refine ⟨⟨h4, mem_ball_zero_iff.2 ?_⟩, h5, h6.1, h6.2⟩
      rw [norm_mul, hK1, mul_one, Complex.norm_real, Real.norm_of_nonneg h8.le]
      exact h7
    filter_upwards [hρ] with ρ ⟨hI, hks', hb, him⟩
    set y := k (K.symm (ρ * K (θ (s + dir * d))))
    have hKy : K (k.symm y) = ρ * K (θ (s + dir * d)) := by
      rw [k.left_inv hks', K.right_inv (hKt ▸ hI.1)]
    have hyre : y.re ≠ 0 := fun h => by
      have := (hKD _ (K.map_target (hKt ▸ hI.1))).1 ((hkD _ hks').2 h)
      rw [K.right_inv (hKt ▸ hI.1)] at this
      exact (hIn _ hI).ne this
    have hypos : 0 < σ * y.re := by
      have := hbox y hb hyre
      rw [hKy] at this
      by_contra hle
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) (sub_pos.2 (hIn _ hI)).le]
    have hyim : y.im ≠ 0 := fun h => by simp [h] at him
    have hq := hquarter y hb hypos hyim
    rw [hKy] at hq
    refine hq.trans (iff_congr ?_ Iff.rfl)
    have h2' := ball_subset_ball (hr₂r.trans hrr) h2
    have hb' := ball_subset_ball (hr₂r.trans hrr) hb
    rw [← k.left_inv h1]
    have hτ0 : 0 < τ * τ := by rcases hτ with rfl | rfl <;> norm_num
    have hcases : ∀ x ∈ ball (0 : ℂ) r₀, x.im ≠ 0 → (k.symm x ∈ U ↔ 0 < τ * x.im) := by
      intro x hx hx0
      refine ⟨fun hxU => ?_, (hhalf x hx).1⟩
      rcases lt_or_gt_of_ne (mul_ne_zero (show τ ≠ 0 by intro h; simp [h] at hτ0) hx0) with h | h
      · exact absurd ⟨hxU, (hhalf x hx).2 h⟩ fun g => hd.le_bot g
      · exact h
    rw [hcases y hb' hyim, hcases y₀ h2' hy0im]
    constructor <;> intro h <;> by_contra hle <;>
      nlinarith [mul_nonneg h.le (neg_nonneg.2 (not_lt.1 hle)), mul_pos hτ0 him]
  filter_upwards [hend u 1 (Or.inl ⟨rfl, rfl⟩), hend w (-1) (Or.inr ⟨rfl, rfl⟩),
    self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (half_pos (sub_pos.2 huw)))]
    with d hdu hdw hd0 hd1
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hdu hdw
  have hd0' : 0 < d := hd0
  -- a sector just inside the arc misses the segment
  have hsector : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ∀ s ∈ Icc (u + d) (w - d),
      ρ * K (θ s) ∈ In ∧ K.symm (ρ * K (θ s)) ∉ e '' Icc a b := by
    have hO : IsOpen (bankBand ∩ K.symm ⁻¹' (e '' Icc a b)ᶜ) := hKt ▸
      K.symm.isOpen_inter_preimage (isCompact_Icc.image he).isClosed.isOpen_compl
    suffices ∀ᶠ ρ : ℝ in 𝓝 1, ∀ s ∈ Icc (u + d) (w - d), ρ < 1 →
        ρ * K (θ s) ∈ In ∧ K.symm (ρ * K (θ s)) ∉ e '' Icc a b by
      filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with ρ h h1 s hs
      exact h s hs h1
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    obtain ⟨hKs, hK1⟩ := hKdir s
    have hmemO : K (θ s) ∈ bankBand ∩ K.symm ⁻¹' (e '' Icc a b)ᶜ := by
      refine ⟨hKt ▸ K.map_source hKs, ?_⟩
      show K.symm (K (θ s)) ∉ e '' Icc a b
      rw [K.left_inv hKs]
      rintro ⟨t, ht, hte⟩
      have : t = a ∨ t = b := by
        by_contra! h
        exact hoff t ⟨lt_of_le_of_ne ht.1 h.1.symm, lt_of_le_of_ne ht.2 h.2⟩
          (hte.symm ▸ hθD s)
      have hsI : s ∈ Icc u w := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rcases this with rfl | rfl
      · have := hθi hsI (left_mem_Icc.2 huw.le) (hte.symm.trans hu.symm)
        linarith [hs.1]
      · have := hθi hsI (right_mem_Icc.2 huw.le) (hte.symm.trans hw.symm)
        linarith [hs.2]
    have hcont : ContinuousAt (fun x : ℝ × ℝ => (x.1 : ℂ) * K (θ x.2)) (1, s) :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousAt.mul
        (ContinuousAt.comp (g := K) (K.continuousAt hKs)
          (hθ.continuousAt.comp continuous_snd.continuousAt))
    filter_upwards [hcont.preimage_mem_nhds
        (hO.mem_nhds (show ((1 : ℝ) : ℂ) * K (θ s) ∈ _ by simpa using hmemO)),
      continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))]
      with x hx hx0 hx1
    refine ⟨⟨hx.1, mem_ball_zero_iff.2 ?_⟩, hx.2⟩
    rw [norm_mul, (hKdir x.2).2, mul_one, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx0)]
    exact hx1
  obtain ⟨ρ, hρu, hρw, hρ⟩ := (hdu.and (hdw.and hsector)).exists
  have hle : u + d ≤ w - d := by linarith
  have h := hconst ((fun s : ℝ => (ρ : ℂ) * K (θ s)) '' Icc (u + d) (w - d))
    (isPreconnected_Icc.image _ (continuousOn_const.mul
      (K.continuousOn.comp hθ.continuousOn fun s _ => (hKdir s).1)))
    (image_subset_iff.2 fun s hs => (hρ s hs).1)
    (by rintro _ ⟨s, hs, rfl⟩; exact (hρ s hs).2)
    _ (mem_image_of_mem _ (left_mem_Icc.2 hle)) _ (mem_image_of_mem _ (right_mem_Icc.2 hle))
  tauto

omit hflat in
/-- **The crossings on the arc of a return are even.** -/
theorem even_ncard_arc {θ : ℝ → L} (hθ : Continuous θ) {u w : ℝ} (huw : u < w)
    (hθi : InjOn θ (Icc u w)) (hθD : ∀ s, (θ s : M) ∈ D)
    (hfin : {s ∈ Ioo u w | θ s ∈ E}.Finite)
    (hcross : ∀ s ∈ Icc u w, θ s ∈ E → ∃ k : OpenPartialHomeomorph L ℂ, θ s ∈ k.source ∧
      k (θ s) = 0 ∧ k '' (E ∩ k.source) = {z | z.im = 0} ∩ k.target ∧
      k '' ((Subtype.val ⁻¹' D) ∩ k.source) = {z | z.re = 0} ∩ k.target)
    (hside : ∀ᶠ d : ℝ in 𝓝[>] 0, (θ (u + d) ∈ U ↔ θ (w - d) ∈ U)) :
    Even {s ∈ Ioo u w | θ s ∈ E}.ncard := by
  classical
  set S : Set ℝ := {s ∈ Ioo u w | θ s ∈ E} with hSdef
  have hins : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ s ∈ S, u + d < s ∧ s < w - d :=
    (hfin.eventually_all).2 fun s hs => by
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.2 hs.1.1)),
        nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.2 hs.1.2))] with d h1 h2
      constructor <;> linarith
  obtain ⟨d, hdU, hdS, hd2, hd0⟩ := (hside.and (hins.and
    (Filter.Eventually.and (nhdsWithin_le_nhds (gt_mem_nhds (half_pos (sub_pos.2 huw))))
      self_mem_nhdsWithin))).exists
  have hd0' : 0 < d := hd0
  have hle : u + d ≤ w - d := by linarith
  have hmemS : ∀ {x}, x ∈ Icc (u + d) (w - d) → θ x ∈ E → x ∈ S := fun hx hxE =>
    ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hxE⟩
  have hendu : θ (u + d) ∉ E := fun h => lt_irrefl _ (hdS _ (hmemS (left_mem_Icc.2 hle) h)).1
  have hendw : θ (w - d) ∉ E := fun h => lt_irrefl _ (hdS _ (hmemS (right_mem_Icc.2 hle) h)).2
  set κ : ℝ → ℝ := fun t => max (u + d) (min t (w - d))
  have hκ : Continuous κ := by fun_prop
  have hκI : ∀ t, κ t ∈ Icc (u + d) (w - d) := fun t =>
    ⟨le_max_left _ _, max_le hle (min_le_right _ _)⟩
  set pr : ℝ → Bool := fun t => decide (θ (κ t) ∈ U) with hprdef
  have hconst : ∀ t ∉ S, ∀ᶠ x in 𝓝 t, pr x = pr t := fun t ht => by
    have hoff : θ (κ t) ∉ E := fun h => by
      have h' := hmemS (hκI t) h
      have := hdS _ h'
      refine ht (?_ : t ∈ S)
      have e : κ t = t := by
        simp only [κ] at this ⊢
        rcases le_or_gt t (u + d) with h1 | h1
        · rw [max_eq_left ((min_le_left _ _).trans h1)] at this
          exact absurd this.1 (lt_irrefl _)
        rcases le_or_gt (w - d) t with h2 | h2
        · rw [min_eq_right h2, max_eq_right hle] at this
          exact absurd this.2 (lt_irrefl _)
        rw [min_eq_left h2.le, max_eq_right h1.le]
      rwa [e] at h'
    rcases hunion.ge hoff with h | h
    · filter_upwards [(hθ.comp hκ).continuousAt.preimage_mem_nhds (hU.mem_nhds h)] with x hx
      simp only [pr, decide_eq_decide]
      exact iff_of_true hx h
    · filter_upwards [(hθ.comp hκ).continuousAt.preimage_mem_nhds (hV.mem_nhds h)] with x hx
      simp only [pr, decide_eq_decide]
      exact iff_of_false (fun g => hd.le_bot ⟨g, hx⟩) fun g => hd.le_bot ⟨g, h⟩
  have hflip : ∀ t ∈ S, ∃ c : Bool, (∀ᶠ x in 𝓝[<] t, pr x = c) ∧ ∀ᶠ x in 𝓝[>] t, pr x = !c := by
    intro t ht
    obtain ⟨k, hks, hk0, hkE, hkD⟩ := hcross t (Ioo_subset_Icc_self ht.1) ht.2
    have hkE' := (MarkedSurface.image_inter_source_eq_iff (e := k)).1 hkE
    obtain ⟨τ, r, hτ, hr, hrt, hhalf⟩ :=
      exists_half_sides hU hV hd hunion hclU hclV k hks hk0 hkE'
    have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
    set h : L → ℝ := fun y => τ * (k y).im
    have hh : ∀ᶠ y in 𝓝 (θ t), ContinuousAt h y ∧ (y ∈ E ↔ h y = 0) := by
      filter_upwards [k.open_source.mem_nhds hks] with y hy
      exact ⟨continuousAt_const.mul (Complex.continuous_im.continuousAt.comp (k.continuousAt hy)),
        (hkE' y hy).trans (by simp [h, hτ0])⟩
    have hfreq : ∀ m : ℝ, m ≠ 0 → ∃ᶠ y in 𝓝 (θ t), 0 < m * h y := fun m hm => by
      have h0 : (0 : ℂ) ∈ k.target := hk0 ▸ k.map_source hks
      have ht0 : Tendsto (fun x : ℝ => ((m * τ * x : ℝ) : ℂ) * I) (𝓝[>] 0) (𝓝 0) :=
        ((by fun_prop : Continuous fun x : ℝ => ((m * τ * x : ℝ) : ℂ) * I).tendsto' 0 0
          (by simp)).mono_left nhdsWithin_le_nhds
      have hts : Tendsto (fun x : ℝ => k.symm (((m * τ * x : ℝ) : ℂ) * I)) (𝓝[>] 0) (𝓝 (θ t)) :=
        (show Tendsto k.symm (𝓝 0) (𝓝 (θ t)) by
          rw [← k.left_inv hks, hk0]; exact (k.continuousAt_symm h0).tendsto).comp ht0
      refine hts.frequently (Eventually.frequently ?_)
      filter_upwards [ht0.eventually (k.open_target.mem_nhds h0), self_mem_nhdsWithin] with x hx hx0
      simp only [h, k.right_inv hx, Complex.mul_I_im, Complex.ofReal_re]
      nlinarith [mul_pos (mul_self_pos.2 (mul_ne_zero hm hτ0)) (show (0 : ℝ) < x from hx0)]
    obtain ⟨δ, hδ, hδI⟩ : ∃ δ > 0, Icc (t - δ) (t + δ) ⊆ Icc u w :=
      ⟨min (t - u) (w - t), lt_min (sub_pos.2 ht.1.1) (sub_pos.2 ht.1.2), fun x hx =>
        ⟨by linarith [hx.1, min_le_left (t - u) (w - t)],
          by linarith [hx.2, min_le_right (t - u) (w - t)]⟩⟩
    obtain ⟨σ, η, hσ, hη, hright, hleft⟩ := Surface.exists_sides_of_crossing
      (X := E) (K := Subtype.val ⁻¹' D) hθ hθD hδ (hθi.mono hδI) hh
      (by simpa using hfreq 1 one_ne_zero)
      ((hfreq (-1) (by norm_num)).mono fun y hy => by linarith) ⟨k, hks, hk0, hkE, hkD⟩
    have hnear : ∀ᶠ x in 𝓝 t, κ x = x ∧ (0 < h (θ x) → θ x ∈ U) ∧ (h (θ x) < 0 → θ x ∈ V) := by
      have ht' := hdS t ht
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2,
        hθ.continuousAt.preimage_mem_nhds (k.open_source.mem_nhds hks),
        ((k.continuousAt hks).comp hθ.continuousAt).preimage_mem_nhds
          (show ball (0 : ℂ) r ∈ 𝓝 ((k ∘ θ) t) by rw [comp_apply, hk0]; exact ball_mem_nhds _ hr)]
        with x hx hxs hxr
      refine ⟨?_, fun g => ?_, fun g => ?_⟩
      · simp only [κ, min_eq_left hx.2.le, max_eq_right hx.1.le]
      · simpa only [comp_apply, k.left_inv hxs] using (hhalf _ hxr).1 g
      · simpa only [comp_apply, k.left_inv hxs] using (hhalf _ hxr).2 g
    have hval : ∀ (F' : Filter ℝ) (m : ℝ), (m = 1 ∨ m = -1) → F' ≤ 𝓝 t →
        (∀ᶠ x in F', 0 < m * h (θ x)) → ∀ᶠ x in F', pr x = decide (m = 1) := by
      intro F' m hm hF' hmx
      filter_upwards [hnear.filter_mono hF', hmx] with x ⟨hx, hxU, hxV⟩ hx'
      simp only [pr, hx, decide_eq_decide]
      rcases hm with rfl | rfl
      · exact iff_of_true (hxU (by linarith)) rfl
      · exact iff_of_false (fun g => hd.le_bot ⟨g, hxV (by linarith)⟩) (by norm_num)
    refine ⟨decide (-σ = 1), hval _ (-σ) (by rcases hσ with rfl | rfl <;> norm_num)
      nhdsWithin_le_nhds ?_, ?_⟩
    · filter_upwards [Ico_mem_nhdsLT (show t - η < t by linarith)] with x hx
      linarith [hleft x hx]
    · have hne : decide (σ = 1) = !decide (-σ = 1) := by
        rcases hσ with rfl | rfl <;> norm_num
      rw [← hne]
      exact hval _ σ hσ nhdsWithin_le_nhds (by
        filter_upwards [Ioc_mem_nhdsGT (show t < t + η by linarith)] with x hx
        exact hright x hx)
  have hT : ∀ t, t ∈ hfin.toFinset ↔ t ∈ S ∧ t ∈ Ioo (u + d) (w - d) := fun t =>
    hfin.mem_toFinset.trans ⟨fun h => ⟨h, hdS t h⟩, And.left⟩
  have hpr : pr (u + d) = pr (w - d) := by
    simp only [pr, κ, min_eq_left hle, min_self, max_self, max_eq_right hle, decide_eq_decide]
    exact hdU
  rw [ncard_eq_toFinset_card _ hfin]
  exact (apply_eq_iff_even_card_of_flips hconst hflip _ hle
    (fun h => lt_irrefl _ (hdS _ h).1) (fun h => lt_irrefl _ (hdS _ h).2) hT).1 hpr

omit hflat in
/-- **A circle crosses a separating circle an even number of times.** -/
theorem even_ncard_circle {θ : ℝ → L} (hθ : Continuous θ) (hθp : Periodic θ 1)
    (hθi : InjOn θ (Ico 0 1)) (hθD : ∀ s, (θ s : M) ∈ D) (hE : IsClosed E)
    (hfin : (E ∩ range θ).Finite)
    (hcross : ∀ s, θ s ∈ E → ∃ k : OpenPartialHomeomorph L ℂ, θ s ∈ k.source ∧
      k (θ s) = 0 ∧ k '' (E ∩ k.source) = {z | z.im = 0} ∩ k.target ∧
      k '' ((Subtype.val ⁻¹' D) ∩ k.source) = {z | z.re = 0} ∩ k.target) :
    Even (E ∩ range θ).ncard := by
  have hT : {s ∈ Ico (0 : ℝ) 1 | θ s ∈ E}.Finite := Finite.of_finite_image
    (hfin.subset (by rintro _ ⟨s, hs, rfl⟩; exact ⟨hs.2, mem_range_self s⟩))
    (hθi.mono fun s hs => hs.1)
  obtain ⟨x, hx, hxE⟩ : ∃ x ∈ Ioo (0 : ℝ) 1, θ x ∉ E := by
    by_contra! h
    exact (Ioo_infinite zero_lt_one) (hT.subset fun s hs => ⟨Ioo_subset_Ico_self hs, h s hs⟩)
  have hO : θ ⁻¹' Eᶜ ∈ 𝓝 x := hθ.continuousAt.preimage_mem_nhds (hE.isOpen_compl.mem_nhds hxE)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨η, hη, hηε, hη1⟩ : ∃ η > 0, η < ε ∧ η < 1 :=
    ⟨min ε 1 / 2, by positivity, by linarith [min_le_left ε 1], by linarith [min_le_right ε 1]⟩
  have hnear : ∀ y ∈ Icc (x - η) x, θ y ∉ E := fun y hy => hball (by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  set w := x + 1 - η
  have hinj : InjOn θ (Ico x (x + 1)) := fun s hs t ht h => by
    have he : ∀ r, θ (Int.fract r) = θ r := fun r => by
      have := hθp.sub_int_mul_eq ⌊r⌋ (x := r)
      rwa [mul_one, Int.self_sub_floor] at this
    have := hθi ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
      (by rw [he, he, h])
    obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 this
    have hm1 : |(m : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast hm1 : |m| < 1), Int.cast_zero] at hm
    linarith
  have hset : θ '' {s ∈ Ioo x w | θ s ∈ E} = E ∩ range θ := by
    refine Subset.antisymm (by rintro _ ⟨s, hs, rfl⟩; exact ⟨hs.2, mem_range_self s⟩) ?_
    rintro _ ⟨hsE, s, rfl⟩
    obtain ⟨y, hy, hys⟩ : ∃ y ∈ Ico x (x + 1), θ y = θ s :=
      ⟨toIcoMod one_pos x s, toIcoMod_mem_Ico one_pos x s, hθp.sub_zsmul_eq _⟩
    refine ⟨y, ⟨⟨lt_of_le_of_ne hy.1 fun e => hxE (by rwa [e, hys]), ?_⟩, hys ▸ hsE⟩, hys⟩
    by_contra hyw
    refine hnear (y - 1) ⟨by simp only [w] at hyw; linarith, by linarith [hy.2]⟩ ?_
    rwa [hθp.sub_eq, hys]
  have hsub : Icc x w ⊆ Ico x (x + 1) := fun s hs => ⟨hs.1, by simp only [w] at hs; linarith [hs.2]⟩
  have hfinS : {s ∈ Ioo x w | θ s ∈ E}.Finite := Finite.of_finite_image (hset ▸ hfin)
    (hinj.mono fun s hs => hsub (Ioo_subset_Icc_self hs.1))
  rw [← hset, (hinj.mono fun s hs => hsub (Ioo_subset_Icc_self hs.1)).ncard_image]
  refine even_ncard_arc hU hV hd hunion hclU hclV hθ (by simp only [w]; linarith)
    (hinj.mono hsub) hθD hfinS (fun s _ => hcross s) ?_
  have hev : ∀ y ∈ Icc (x - η) x, ∀ᶠ z in 𝓝 y, (θ z ∈ U ↔ θ y ∈ U) := fun y hy => by
    rcases hunion.ge (hnear y hy) with h | h
    · filter_upwards [hθ.continuousAt.preimage_mem_nhds (hU.mem_nhds h)] with z hz
      exact iff_of_true hz h
    · filter_upwards [hθ.continuousAt.preimage_mem_nhds (hV.mem_nhds h)] with z hz
      exact iff_of_false (fun g => hd.le_bot ⟨g, hz⟩) fun g => hd.le_bot ⟨g, h⟩
  have hsame : θ (x - η) ∈ U ↔ θ x ∈ U := by
    have hcover : θ '' Icc (x - η) x ⊆ U ∪ V := by
      rintro _ ⟨y, hy, rfl⟩; exact hunion.ge (hnear y hy)
    have hm : ∀ y ∈ Icc (x - η) x, θ y ∈ θ '' Icc (x - η) x := fun y hy => mem_image_of_mem θ hy
    rcases subset_side hU hV hd (isPreconnected_Icc.image θ hθ.continuousOn) hcover with h | h
    · exact iff_of_true (h (hm _ ⟨le_rfl, by linarith⟩)) (h (hm _ ⟨by linarith, le_rfl⟩))
    · exact iff_of_false (fun g => hd.le_bot ⟨g, h (hm _ ⟨le_rfl, by linarith⟩)⟩)
        fun g => hd.le_bot ⟨g, h (hm _ ⟨by linarith, le_rfl⟩)⟩
  filter_upwards [((by fun_prop : Continuous fun d : ℝ => x + d).tendsto' 0 x (by simp)).mono_left
      nhdsWithin_le_nhds |>.eventually (hev x ⟨by linarith, le_rfl⟩),
    ((by fun_prop : Continuous fun d : ℝ => x - η - d).tendsto' 0 (x - η) (by simp)).mono_left
      nhdsWithin_le_nhds |>.eventually (hev (x - η) ⟨le_rfl, by linarith⟩)] with d h1 h2
  rw [h1, show w - d = x - η - d + 1 by simp only [w]; ring, hθp, h2, hsame]

omit hU hV hd hunion hclU hclV hflat in
/-- **The crossings on the arc of a return to a translate of its spot are even**, where the circle
of the return separates the level. -/
theorem even_ncard_arc_of_separates [T2Space M] [PreconnectedSpace L] (hS : Port.HasPlaneCharts L)
    (hE : Surface.IsSimpleClosedCurve E) (hsep : ¬IsPreconnected Eᶜ)
    (hret : F.IsReturn (fun t => (e t : M)) a b c) (he : Continuous e) (hinj : InjOn e (Ioo a b))
    (heE : ∀ t, e t ∈ E) (hoff : ∀ t ∈ Ioo a b, (e t : M) ∉ D)
    (hv : c b = c a + (p + q * I)) (hv0 : (p : ℂ) + q * I ≠ 0) {θ : ℝ → L} (hθ : Continuous θ)
    {u w : ℝ} (huw : u < w) (hθi : InjOn θ (Icc u w)) (hθD : ∀ s, (θ s : M) ∈ D)
    (hu : θ u = e a) (hw : θ w = e b) (hfin : {s ∈ Ioo u w | θ s ∈ E}.Finite)
    (hcross : ∀ s ∈ Icc u w, θ s ∈ E → ∃ k : OpenPartialHomeomorph L ℂ, θ s ∈ k.source ∧
      k (θ s) = 0 ∧ k '' (E ∩ k.source) = {z | z.im = 0} ∩ k.target ∧
      k '' ((Subtype.val ⁻¹' D) ∩ k.source) = {z | z.re = 0} ∩ k.target) :
    Even {s ∈ Ioo u w | θ s ∈ E}.ncard := by
  obtain ⟨U, V, hU, hV, hd, hunion, hclU, hclV, hflat⟩ :=
    Surface.exists_open_sides_of_not_isPreconnected hS hE hsep
  refine even_ncard_arc hU hV hd hunion hclU hclV hθ huw hθi hθD hfin hcross
    (mem_side_iff hU hV hd hunion hclU hclV hflat hS hret he hinj heE hoff hv hv0 hθ huw hθi hθD
      hu hw fun s hs => ?_)
  rcases hs with rfl | rfl
  · exact hcross _ (left_mem_Icc.2 huw.le) (hu ▸ heE a)
  · exact hcross _ (right_mem_Icc.2 huw.le) (hw ▸ heE b)

end IsReturn

end LevelFrame

end Manifold3.SeifertIsotopy
