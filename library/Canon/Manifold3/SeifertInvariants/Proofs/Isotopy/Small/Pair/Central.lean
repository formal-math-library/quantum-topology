/-
A pushed-off regular fibre that is a proper power on a side is central in the group off it.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopPower
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.RegularExterior
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Assembly
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.Commutative

/-!
# The copy of a curve off itself

In a small fibration let a curve be the image of a regular fibre, lie on a set with a band round
it in that set, be homotopic there to a proper power, and let the set push off the curve. The band
moves the curve to a loop off it, which is a proper power in the group of the complement and runs
once along the torus of a tube about the fibre. There a meridian part would give the image in the
free product of three cyclic groups a root in the centraliser of the meridian's image, so the loop
is the fibre: it is central and of infinite order.

## Main results

* `Manifold3.SeifertIsotopy.mem_center_and_not_isOfFinOrder_of_pushOff`
* `Manifold3.SeifertIsotopy.hasCentralPushoff_of_level`
-/

open Set Function Topology FundamentalGroup NormalSurfaces.SeifertClass
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {S : SeifertFibration M} {I : SeifertSymbol}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [CompactSpace M]
  [ConnectedSpace M] in
/-- **A band pushed off and near.** A band in a set that pushes off its middle: the push of a
proper power is a proper power off the middle, and the band's loop at any level but the middle is
homotopic off the middle to it and to the loops of the same side near the middle. -/
theorem exists_homotopic_power [T2Space M] {A γ : Set M} (P : C(unitInterval × A, A))
    (hP0 : ∀ x, P (0, x) = x) (hP : ∀ (t : unitInterval) x, 0 < (t : ℝ) → (P (t, x) : M) ∉ γ)
    (hpow : IsProperPowerCurve A γ) {b : Circle × ℝ → M}
    (hb : ContinuousOn b {p | |p.2| < 1}) (hinj : InjOn b {p | |p.2| < 1})
    (hA : MapsTo b {p | |p.2| < 1} A) (hmid : (range fun u => b (u, 0)) = γ) {s : ℝ}
    (hs : |s| < 1) (hs0 : s ≠ 0) {ℓ : C(Circle, ↥γᶜ)} (hℓ : ∀ u, (ℓ u : M) = b (u, s)) :
    ∃ (w : C(Circle, ↥γᶜ)) (m : ℕ), 2 ≤ m ∧
      ℓ.Homotopic (w.comp ⟨fun z => z ^ (m : ℤ), continuous_zpow _⟩) := by
  obtain ⟨g, u, m, hm, hg, hgr, hgu⟩ := hpow
  have hstrip : ∀ (r : unitInterval) (z : Circle), (z, r.1 * s) ∈ {p : Circle × ℝ | |p.2| < 1} :=
    fun r z => by
      show |r.1 * s| < 1
      rw [abs_mul, abs_of_nonneg r.2.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg s) r.2.2) hs
  let bA : C(unitInterval × Circle, A) :=
    ⟨fun a => ⟨b (a.2, a.1.1 * s), hA (hstrip a.1 a.2)⟩, (hb.comp_continuous
      (show Continuous fun a : unitInterval × Circle => (a.2, a.1.1 * s) by fun_prop)
      fun a => hstrip a.1 a.2).subtype_mk _⟩
  let at' : unitInterval → C(Circle, A) := fun r => bA.comp
    (⟨fun z => (r, z), by fun_prop⟩ : C(Circle, unitInterval × Circle))
  have hoff : ∀ z, b (z, s) ∉ γ := fun z hz => by
    rw [← hmid] at hz
    obtain ⟨z', hz'⟩ := hz
    exact hs0 (congrArg Prod.snd (hinj (show |(0 : ℝ)| < 1 by simp) hs hz')).symm
  let P₁ : C(A, ↥γᶜ) := ⟨fun x => ⟨P (1, x), hP 1 x (by simp)⟩,
    (continuous_subtype_val.comp (P.continuous.comp (by fun_prop))).subtype_mk _⟩
  have hP' : ∀ a : unitInterval × Circle, (P (a.1, at' 1 a.2) : M) ∈ γᶜ := fun a => by
    rcases a.1.2.1.eq_or_lt with h | h
    · rw [show a.1 = 0 from Subtype.ext h.symm, hP0]
      simpa [at', bA] using hoff a.2
    · exact hP _ _ h
  have h₁ : ℓ.Homotopic (P₁.comp (at' 1)) := by
    refine ⟨⟨⟨fun a => ⟨P (a.1, at' 1 a.2), hP' a⟩, (continuous_subtype_val.comp
      (P.continuous.comp (by fun_prop))).subtype_mk _⟩, fun z => Subtype.ext ?_, fun z => rfl⟩⟩
    show (P (0, at' 1 z) : M) = ℓ z
    rw [hP0, hℓ]
    simp [at', bA]
  have h₂ : (at' 1).Homotopic (at' 0) :=
    (ContinuousMap.Homotopic.symm ⟨⟨bA, fun _ => rfl, fun _ => rfl⟩⟩)
  -- the middle is the curve, run once
  have hb0 : ∀ z, (at' 0 z : M) ∈ range (Subtype.val ∘ g) := fun z => by
    rw [hgr, ← hmid]
    exact ⟨z, by simp [at', bA]⟩
  let E := (g.continuous.isClosedEmbedding hg).isEmbedding.toHomeomorph
  have hb0' : ∀ z, at' 0 z ∈ range g := fun z => by
    obtain ⟨v, hv⟩ := hb0 z
    exact ⟨v, Subtype.ext hv⟩
  let τ : C(Circle, Circle) := ⟨fun z => E.symm ⟨at' 0 z, hb0' z⟩,
    E.symm.continuous.comp ((at' 0).continuous.subtype_mk _)⟩
  have hgτ : g.comp τ = at' 0 := ContinuousMap.ext fun z =>
    congrArg Subtype.val (E.apply_symm_apply ⟨at' 0 z, hb0' z⟩)
  set d := Circle.degree τ
  have hτ : τ.Homotopic ⟨fun z => z ^ d, continuous_zpow d⟩ :=
    Circle.homotopic_of_degree_eq (by rw [Circle.degree_zpow])
  refine ⟨P₁.comp (u.comp ⟨fun z => z ^ d, continuous_zpow d⟩), m, hm, h₁.trans ?_⟩
  have h₃ : (at' 0).Homotopic
      ((u.comp ⟨fun z => z ^ m, by fun_prop⟩).comp ⟨fun z => z ^ d, continuous_zpow d⟩) :=
    hgτ ▸ hgu.comp hτ
  refine ((ContinuousMap.Homotopic.refl P₁).comp (h₂.trans h₃)).trans
    ⟨(ContinuousMap.Homotopy.refl _).cast rfl ?_⟩
  ext z
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, zpow_natCast]
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [CompactSpace M]
  [ConnectedSpace M] in
/-- **A band flow pushes the side below off the level.** -/
theorem exists_pushOff {h : M → ℝ} (hc : Continuous h) {Θ : ℝ → M → M} {t δ : ℝ}
    (hΘ : Thin.IsBandFlow h Θ t δ) :
    ∃ P : C(unitInterval × ↥(h ⁻¹' Iic t), ↥(h ⁻¹' Iic t)), (∀ x, P (0, x) = x) ∧
      ∀ (r : unitInterval) x, 0 < (r : ℝ) → h (P (r, x)) < t := by
  let σ : unitInterval → M → ℝ := fun r x => r * max 0 (δ - (t - h x)) / 2
  have hσ : ∀ (r : unitInterval) x, h x ≤ t →
      h (Θ (-σ r x) x) ≤ t ∧ (0 < (r : ℝ) → h (Θ (-σ r x) x) < t) := fun r x hx => by
    rcases lt_or_ge (h x) (t - δ) with h' | h'
    · have hz : σ r x = 0 := by simp [σ, max_eq_left (show δ - (t - h x) ≤ 0 by linarith)]
      rw [hz, neg_zero, hΘ.map_zero]
      exact ⟨hx, fun _ => by linarith [hΘ.pos]⟩
    · have hp : σ r x = r * (δ - (t - h x)) / 2 := by
        simp [σ, max_eq_right (show 0 ≤ δ - (t - h x) by linarith)]
      have h1 : 0 ≤ σ r x := by rw [hp]; nlinarith [r.2.1]
      have h2 : σ r x ≤ δ - (t - h x) := by rw [hp]; nlinarith [r.2.2]
      rw [hΘ.height _ _ (abs_le.2 ⟨by linarith, by linarith [hΘ.pos]⟩)
        (abs_le.2 ⟨by linarith, by linarith [hΘ.pos]⟩)]
      refine ⟨by linarith, fun hr => ?_⟩
      rw [hp]
      nlinarith [hΘ.pos]
  refine ⟨⟨fun a => ⟨Θ (-σ a.1 a.2) a.2, (hσ a.1 a.2 a.2.2).1⟩, Continuous.subtype_mk
    (hΘ.continuous.comp (Continuous.prodMk ?_ (by fun_prop))) _⟩, fun x => Subtype.ext ?_,
    fun r x hr => (hσ r x x.2).2 hr⟩
  · simp only [σ]
    fun_prop
  · simpa [σ] using hΘ.map_zero x

/-- **A pushed-off copy is central.** The loop of a band round the image of a regular fibre at a
level other than the middle is central and of infinite order off the curve. -/
theorem mem_center_and_not_isOfFinOrder_of_pushOff (hI : I.IsNormalised)
    (hS : S.HasInvariants o I) (hsmall : I.IsSmallBase) {V : S.FibredTube} (hV : V.α = 1)
    (g : M ≃ₜ M) {γ A : Set M} (hγ : γ = g '' V.core) (P : C(unitInterval × A, A))
    (hP0 : ∀ x, P (0, x) = x) (hP : ∀ (t : unitInterval) x, 0 < (t : ℝ) → (P (t, x) : M) ∉ γ)
    (hpow : IsProperPowerCurve A γ) {b : Circle × ℝ → M}
    (hb : ContinuousOn b {p | |p.2| < 1}) (hinj : InjOn b {p | |p.2| < 1})
    (hA : MapsTo b {p | |p.2| < 1} A) (hmid : (range fun u => b (u, 0)) = γ) {s : ℝ}
    (hs : |s| < 1) (hs0 : s ≠ 0) {ℓ : C(Circle, ↥γᶜ)} (hℓ : ∀ u, (ℓ u : M) = b (u, s))
    {x : ↥γᶜ} {z : FundamentalGroup ↥γᶜ x} (hz : RepresentsLoop z ℓ) :
    z ∈ Subgroup.center (FundamentalGroup ↥γᶜ x) ∧ ¬IsOfFinOrder z := by
  have := S.t2Space
  obtain ⟨T, hTb, n, F, hTα, hTcore, hpc, -, -, -, hhc, hhfin, hFh, hker, hFfin, hcent⟩ :=
    SeifertFibration.exists_regularTorus hI hS hsmall V hV
  let E : ↥V.coreᶜ ≃ₜ ↥γᶜ := g.subtype fun a => by
    rw [mem_compl_iff, mem_compl_iff, hγ, g.injective.mem_set_image]
  let E' : C(↥γᶜ, ↥V.coreᶜ) := E.symm
  -- near levels go into the tube
  set W := T.openPart with hW
  have hWo : IsOpen W := T.isOpen_openPart
  have hcoreW : V.core ⊆ W := by
    rw [← hTcore]
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, by simp [show (a.1 : ℂ) = 0 from ha], rfl⟩
  have hstrip0 : ∀ z : Circle, (z, (0 : ℝ)) ∈ {p : Circle × ℝ | |p.2| < 1} := fun _ => by simp
  have hso : IsOpen {p : Circle × ℝ | |p.2| < 1} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z ∈ (univ : Set Circle), |r| < 1 ∧ g.symm (b (z, r)) ∈ W := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ => ?_
    have h0 : g.symm (b (z, 0)) ∈ W := by
      obtain ⟨c, hc, hce⟩ : b (z, 0) ∈ g '' V.core := hγ ▸ hmid ▸ mem_range_self z
      rw [← hce, Homeomorph.symm_apply_apply]
      exact hcoreW hc
    have hsw : ContinuousAt (Prod.swap : ℝ × Circle → Circle × ℝ) (0, z) :=
      continuous_swap.continuousAt
    have hmem : {p : Circle × ℝ | |p.2| < 1} ∩ {p | g.symm (b p) ∈ W} ∈ 𝓝 (z, (0 : ℝ)) :=
      Filter.inter_mem (hso.mem_nhds (hstrip0 z))
        ((g.symm.continuous.continuousAt.comp
          (hb.continuousAt (hso.mem_nhds (hstrip0 z)))).preimage_mem_nhds (hWo.mem_nhds h0))
    exact hsw.preimage_mem_nhds hmem
  obtain ⟨ε, hε, hεW⟩ := Metric.eventually_nhds_iff.1 hev
  set q := min (1 / 2) (ε / 2) with hq
  have hq0 : 0 < q := lt_min (by norm_num) (by linarith)
  have hq1 : q ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hqs : ∀ r ∈ Icc (0 : ℝ) 1, |r * q * s| ≤ |s| ∧ |r * q * s| < ε := fun r hr => by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hr.1 hq0.le)]
    have : r * q ≤ q := mul_le_of_le_one_left hq0.le hr.2
    have h2 := min_le_right (1 / 2) (ε / 2)
    constructor <;> nlinarith [abs_nonneg s]
  -- coordinates in the closed tube
  let Ψ := T.isClosedEmbedding.isEmbedding.toHomeomorph
  have hin : ∀ (r : unitInterval) (z : Circle), g.symm (b (z, r.1 * q * s)) ∈ range T.toFun :=
    fun r z => by
      obtain ⟨a, -, ha⟩ := (hεW (y := r.1 * q * s)
        (by rw [Real.dist_eq, sub_zero]; exact (hqs r.1 r.2).2) z trivial).2
      exact ⟨a, ha⟩
  have hin' : ∀ (r : unitInterval) (z : Circle),
      (z, r.1 * q * s) ∈ {p : Circle × ℝ | |p.2| < 1} := fun r z =>
    lt_of_le_of_lt (hqs r.1 r.2).1 hs
  let co : C(unitInterval × Circle, Metric.closedBall (0 : ℂ) 1 × Circle) :=
    ⟨fun a => Ψ.symm ⟨g.symm (b (a.2, a.1.1 * q * s)), hin a.1 a.2⟩,
      Ψ.symm.continuous.comp ((g.symm.continuous.comp
        (hb.comp_continuous
          (show Continuous fun a : unitInterval × Circle => (a.2, a.1.1 * q * s) by fun_prop)
          fun a => hin' a.1 a.2)).subtype_mk _)⟩
  have hco : ∀ a, T.toFun (co a) = g.symm (b (a.2, a.1.1 * q * s)) := fun a =>
    congrArg Subtype.val (Ψ.apply_symm_apply _)
  have hco0 : ∀ z, ((co (0, z)).1 : ℂ) = 0 := fun z => by
    obtain ⟨a, ha, hae⟩ : T.toFun (co (0, z)) ∈ T.core := by
      obtain ⟨c, hc, hce⟩ : b (z, 0) ∈ g '' V.core := hγ ▸ hmid ▸ mem_range_self z
      rw [hco, hTcore]
      simpa [← hce] using hc
    rw [← T.isClosedEmbedding.injective hae]
    exact ha
  have hco1 : ∀ z, ((co (1, z)).1 : ℂ) ≠ 0 := fun z h0 => by
    have h1 : b (z, 1 * q * s) ∈ γ := by
      rw [hγ, ← hTcore]
      exact ⟨_, ⟨_, h0, hco (1, z)⟩, by simp⟩
    rw [← hmid] at h1
    obtain ⟨z', hz'⟩ := h1
    have := congrArg Prod.snd (hinj (hstrip0 z') (hin' 1 z) hz')
    simp only [Set.Icc.coe_one, one_mul] at this
    exact mul_ne_zero hq0.ne' hs0 this.symm
  let c : C(Circle, Circle × Circle) :=
    ⟨fun z => (⟨((co (1, z)).1 : ℂ) / ‖((co (1, z)).1 : ℂ)‖, by
      exact mem_sphere_zero_iff_norm.2 (by simp [norm_ne_zero_iff.2 (hco1 z)])⟩,
        (co (1, z)).2), by
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
      exact Continuous.div (by fun_prop) (by fun_prop) fun z => by simpa using hco1 z⟩
  -- the longitudinal part turns once
  have hd : Circle.degree (ContinuousMap.snd.comp c) = 1 ∨
      Circle.degree (ContinuousMap.snd.comp c) = -1 := by
    let c₀ : C(Circle, Circle) := ⟨fun z => (co (0, z)).2, by fun_prop⟩
    have hh : c₀.Homotopic (ContinuousMap.snd.comp c) :=
      ⟨⟨ContinuousMap.snd.comp co, fun _ => rfl, fun _ => rfl⟩⟩
    rw [← Circle.degree_eq_of_homotopic hh]
    refine Circle.degree_eq_one_or_neg_one_of_injective c₀ fun z z' h => ?_
    have h1 : co (0, z) = co (0, z') :=
      Prod.ext (Subtype.ext ((hco0 z).trans (hco0 z').symm)) h
    have h2 := congrArg T.toFun h1
    rw [hco, hco] at h2
    exact congrArg Prod.fst (hinj (hin' 0 z) (hin' 0 z') (g.symm.injective h2))
  -- the loop is homotopic to one on the torus
  have hℓT : (E'.comp ℓ).Homotopic ((boundaryMap T hTb).comp c) := by
    let σ : unitInterval → ℝ := fun r => (1 - r.1) * s + r.1 * (q * s)
    have hσ : ∀ r, |σ r| < 1 ∧ σ r ≠ 0 := fun r => by
      have h1 : σ r = ((1 - r.1) + r.1 * q) * s := by simp only [σ]; ring
      have h2 : 0 < (1 - r.1) + r.1 * q := by
        rcases r.2.2.eq_or_lt with h | h
        · rw [h]; linarith
        · nlinarith [r.2.1]
      have h3 : (1 - r.1) + r.1 * q ≤ 1 := by nlinarith [r.2.1]
      rw [h1, abs_mul, abs_of_pos h2]
      exact ⟨lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg s) h3) hs, mul_ne_zero h2.ne' hs0⟩
    have hout : ∀ a : unitInterval × Circle, g.symm (b (a.2, σ a.1)) ∈ V.coreᶜ := fun a h => by
      obtain ⟨z', hz'⟩ : b (a.2, σ a.1) ∈ range fun u => b (u, 0) := by
        rw [hmid, hγ]; exact ⟨_, h, g.apply_symm_apply _⟩
      exact (hσ a.1).2 (congrArg Prod.snd (hinj (hstrip0 z') (hσ a.1).1 hz')).symm
    let near : C(Circle, ↥V.coreᶜ) := ⟨fun z => ⟨_, hout (1, z)⟩, (g.symm.continuous.comp
      (hb.comp_continuous (by fun_prop) fun z => (hσ 1).1)).subtype_mk _⟩
    have h1 : (E'.comp ℓ).Homotopic near := by
      refine ⟨⟨⟨fun a => ⟨_, hout a⟩, (g.symm.continuous.comp (hb.comp_continuous
        (by simp only [σ]; fun_prop) fun a => (hσ a.1).1)).subtype_mk _⟩,
        fun z => Subtype.ext ?_, fun z => rfl⟩⟩
      show g.symm (b (z, σ 0)) = g.symm (ℓ z : M)
      rw [hℓ]
      simp [σ]
    refine h1.trans ?_
    have hn : ∀ a : unitInterval × Circle,
        ‖(((1 - a.1.1) + a.1.1 / ‖((co (1, a.2)).1 : ℂ)‖ : ℝ) : ℂ) * ((co (1, a.2)).1 : ℂ)‖ ≤ 1 ∧
        (((1 - a.1.1) + a.1.1 / ‖((co (1, a.2)).1 : ℂ)‖ : ℝ) : ℂ) * ((co (1, a.2)).1 : ℂ) ≠ 0 :=
      fun a => by
        have h0 := norm_pos_iff.2 (hco1 a.2)
        have h1 : ‖((co (1, a.2)).1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (co (1, a.2)).1.2
        have h2 : 0 < (1 - a.1.1) + a.1.1 / ‖((co (1, a.2)).1 : ℂ)‖ := by
          rcases a.1.2.2.eq_or_lt with h | h
          · rw [h]; simpa using hco1 a.2
          · have := div_nonneg a.1.2.1 h0.le
            linarith
        refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 h2.ne') (hco1 a.2)⟩
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2.le, add_mul,
          div_mul_cancel₀ _ h0.ne']
        nlinarith [a.1.2.2, a.1.2.1]
    have hn' : ∀ a : unitInterval × Circle,
        T.toFun (⟨_, mem_closedBall_zero_iff.2 (hn a).1⟩, (co (1, a.2)).2) ∈ V.coreᶜ := fun a => by
      rw [← hTcore]
      rintro ⟨e, he, hee⟩
      exact (hn a).2 ((congrArg (fun t : Metric.closedBall (0 : ℂ) 1 × Circle => (t.1 : ℂ))
        (T.isClosedEmbedding.injective hee)).symm.trans he)
    refine ⟨⟨⟨fun a => ⟨_, hn' a⟩, (T.isClosedEmbedding.continuous.comp (Continuous.prodMk
      (Continuous.subtype_mk ?_ _) (by fun_prop))).subtype_mk _⟩,
      fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
    · refine Continuous.mul (Complex.continuous_ofReal.comp ?_) (by fun_prop)
      exact Continuous.add (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
        fun a => by simpa using hco1 a.2)
    · show T.toFun _ = g.symm (b (z, σ 1))
      rw [show σ 1 = (1 : unitInterval).1 * q * s by simp [σ], ← hco (1, z)]
      exact congrArg T.toFun (Prod.ext (Subtype.ext (by simp)) rfl)
    · show T.toFun _ = T.boundaryPoint (c z)
      exact congrArg T.toFun (Prod.ext (Subtype.ext (by simp [c, div_eq_inv_mul])) rfl)
  -- the class on the torus
  set a := Circle.degree (ContinuousMap.fst.comp c)
  set d := Circle.degree (ContinuousMap.snd.comp c)
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  set Θ := FundamentalGroup.map (boundaryMap T hTb) (1, 1)
  have hG : RepresentsLoop (Θ (torusClass (1, 1) a d)) (E'.comp ℓ) := by
    refine (RepresentsLoop.map ?_ _).of_homotopic hℓT.symm
    rw [← mulEquivOfPath_torusClass (PathConnectedSpace.somePath (c 1) (1, 1)),
      representsLoop_mulEquivOfPath_iff]
    exact circleClass_eq_torusClass c ▸ representsLoop_circleClass c
  -- it is a proper power
  obtain ⟨w, m, hm, hw⟩ := exists_homotopic_power P hP0 hP hpow hb hinj hA hmid hs hs0 hℓ
  have := hpc
  obtain ⟨y₀, hy₀⟩ := exists_representsLoop (boundaryMap T hTb (1, 1)) (E'.comp w)
  have hy : RepresentsLoop (y₀ ^ (m : ℤ)) (E'.comp ℓ) :=
    (representsLoop_zpow hy₀ m).of_homotopic ((ContinuousMap.Homotopic.refl E').comp hw).symm
  obtain ⟨v, hv⟩ := isConj_iff.1 (hy.isConj hG)
  set y := v * y₀ * v⁻¹ with hydef
  have hym : y ^ m = Θ (torusClass (1, 1) a d) := by
    rw [← hv, hydef, conj_pow, zpow_natCast]
  -- so it has no meridian part
  set h := Θ (torusClass (1, 1) T.p T.α)
  set μ := Θ (torusClass (1, 1) 1 0)
  set i := a - d * T.p
  have hsplit : Θ (torusClass (1, 1) a d) = μ ^ i * h ^ d := by
    rw [← map_zpow, ← map_zpow, ← map_mul, torusClass_zpow, torusClass_zpow, torusClass_mul, hTα]
    congr 2 <;> push_cast <;> simp [i]
  have hi : i = 0 := by
    by_contra hi
    have hFy : F y ^ m = F μ ^ i := by
      rw [← map_pow, hym, hsplit, map_mul, map_zpow, map_zpow, hFh, one_zpow, mul_one]
    obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 (hcent (F y) i.natAbs (Int.natAbs_pos.2 hi) (by
      have hc : Commute (F y) (F μ ^ i) := hFy ▸ (Commute.refl _).pow_right m
      rcases Int.natAbs_eq i with e | e <;> rw [e] at hc
      · rwa [zpow_natCast] at hc
      · rwa [zpow_neg, zpow_natCast, Commute.inv_right_iff] at hc))
    have hlm : l * m = i := (injective_zpow_iff_not_isOfFinOrder.2 hFfin) (by
      simp only
      rw [zpow_mul, hl, zpow_natCast, hFy])
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hker
      (show y * (μ ^ l)⁻¹ ∈ F.ker by rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hl,
        mul_inv_cancel]))
    have hy2 : y = h ^ k * μ ^ l := by rw [hk, inv_mul_cancel_right]
    have hcomm : Commute (h ^ k) (μ ^ l) :=
      (Subgroup.mem_center_iff.1 (Subgroup.zpow_mem _ hhc k) (μ ^ l)).symm
    have h1 : h ^ (k * m) * μ ^ i = μ ^ i * h ^ d := by
      rw [← hsplit, ← hym, hy2, hcomm.mul_pow, ← hlm, zpow_mul, zpow_mul, zpow_natCast,
        zpow_natCast]
    rw [(Subgroup.mem_center_iff.1 (Subgroup.zpow_mem _ hhc d) (μ ^ i)), mul_left_inj] at h1
    have h2 : k * m = d := (injective_zpow_iff_not_isOfFinOrder.2 hhfin) h1
    have h3 : d.natAbs = 1 := by rcases hd with e | e <;> rw [e] <;> rfl
    rw [← h2, Int.natAbs_mul, Int.natAbs_natCast] at h3
    have h4 := Nat.eq_one_of_mul_eq_one_left h3
    omega
  have hgood : Θ (torusClass (1, 1) a d) ∈ Subgroup.center _ ∧
      ¬IsOfFinOrder (Θ (torusClass (1, 1) a d)) := by
    rw [hsplit, hi, zpow_zero, one_mul]
    refine ⟨Subgroup.zpow_mem _ hhc d, ?_⟩
    rcases hd with e | e <;> simpa [e] using hhfin
  -- at the given point
  let e := (MulEquiv.ofBijective (FundamentalGroup.map E' x)
    (map_homeomorph_bijective E.symm x)).trans
    (fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (E' x) (boundaryMap T hTb (1, 1))))
  have hez : e z = Θ (torusClass (1, 1) a d) := by
    have h1 : RepresentsLoop (e z) (E'.comp ℓ) :=
      (representsLoop_mulEquivOfPath_iff _).2 (hz.map E')
    obtain ⟨v, hv⟩ := isConj_iff.1 (hG.isConj h1)
    rw [← hv, Subgroup.mem_center_iff.1 hgood.1 v, mul_inv_cancel_right]
  refine ⟨Subgroup.mem_center_iff.2 fun w => e.injective ?_, fun hf => hgood.2 ?_⟩
  · rw [map_mul, map_mul, hez]
    exact Subgroup.mem_center_iff.1 hgood.1 _
  · exact hez ▸ e.toMonoidHom.isOfFinOrder hf

/-- **A copy on a middle level is central.** The image of a regular fibre on a middle level, a
proper power below it, has central pushoffs of infinite order. -/
theorem hasCentralPushoff_of_level {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {α β a b : Fin 3 → ℤ} {B : SeifertBlocks o α β a b} {hβ : ∀ i, 0 < β i} {I : SeifertSymbol}
    {ε t : ℝ} (hI : I.IsNormalised) (hB : (B.fibration hβ).HasInvariants o I)
    (hsmall : I.IsSmallBase) (hs : B.IsSweep ε) {W : (B.fibration hβ).FibredTube}
    (hW : W.α = 1) (g : M ≃ₜ M) {γ : Set M} (hγ : γ = g '' W.core)
    (ht : t ∈ Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε))
    (hsub : γ ⊆ B.height ε ⁻¹' {t}) (hpow : IsProperPowerCurve (B.height ε ⁻¹' Iic t) γ) :
    HasCentralPushoff (B.height ε ⁻¹' {t}) γ := by
  intro c hc y q hq
  obtain ⟨h1, -, h3⟩ := hs.values_ordered
  obtain ⟨δ, Θ, hΘ, -⟩ :=
    hs.exists_isBandFlow ⟨h1.trans ht.1, ht.2.trans h3⟩ ht.1.ne' ht.2.ne
  obtain ⟨P, hP0, hP⟩ := exists_pushOff (B.contMDiff_height ε).continuous hΘ
  have hlt : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hoff : ∀ z, c (z, 1 / 2) ∈ γᶜ := fun z hz => by
    rw [← hc.range_middle] at hz
    obtain ⟨z', hz'⟩ := hz
    exact absurd (congrArg Prod.snd (hc.injOn (show |(0 : ℝ)| < 1 by simp) hlt hz')) (by norm_num)
  obtain ⟨O, -, he⟩ := hc.isOpen_image _ subset_rfl
    (isOpen_lt (by fun_prop) continuous_const)
  let ℓ : C(Circle, ↥γᶜ) := ⟨fun z => ⟨c (z, 1 / 2), hoff z⟩,
    (hc.continuousOn.comp_continuous (by fun_prop) fun _ => hlt).subtype_mk _⟩
  exact mem_center_and_not_isOfFinOrder_of_pushOff hI hB hsmall hW g hγ P hP0
    (fun r x hr h => (hP r x hr).ne (hsub h)) hpow hc.continuousOn hc.injOn
    (fun p hp => (he ▸ mem_image_of_mem c hp).2.le) hc.range_middle hlt (by norm_num) (ℓ := ℓ)
    (fun _ => rfl) (representsLoop_fromPath q ℓ fun r => Subtype.ext (hq r).symm)

end Manifold3.SeifertIsotopy

end
