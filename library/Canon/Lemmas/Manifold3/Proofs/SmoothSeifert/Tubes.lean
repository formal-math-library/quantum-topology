import Canon.Lemmas.Links3.Proofs.Manifold3.FibredTube
import Canon.Lemmas.Manifold3.SeifertFibred.ExceptionalFibres
import Canon.Lemmas.Manifold3.SeifertFibred.SmoothTotalSpace
import Canon.Lemmas.Manifold3.SeifertFibred.TubeType
import Canon.Lemmas.Torus.Automorphism

/-!
# Fibred solid tori by homeomorphisms and by diffeomorphisms

A `Manifold3.SeifertFibration.FibredTube` is parametrised by a homeomorphism. In a Seifert fibration
all of whose fibres have neighbourhoods diffeomorphic to fibred solid tori, each of them can be
exchanged for one that is parametrised by a diffeomorphism, with the same core and the same type.

## Main definitions and results

* `Manifold3.IsSmoothTube`: a diffeomorphism of a fibred solid torus onto a union of fibres.
* `Manifold3.HasSmoothTorus.exists_isSmoothTube`: a fibre in the interior that has a neighbourhood
  diffeomorphic to a fibred solid torus is the core of one.
* `Manifold3.SeifertFibration.FibredTube.exists_contMDiffOn`: the exchange.
-/

open Set Function Filter Topology Manifold Metric
open scoped Manifold ContDiff ComplexConjugate

namespace Manifold3

variable {M E H : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {S : SeifertFibration M}
  {p : ℤ} {α : ℕ} {f : ℂ × Circle → M} {g : M → ℂ × Circle}

/-- The map `f` is a diffeomorphism, with inverse `g`, of the solid torus onto a part of the
manifold, and carries the fibres of the fibred solid torus of type `(p, α)` to fibres of `S`. -/
structure IsSmoothTube (I : ModelWithCorners ℝ E H) (S : SeifertFibration M) (p : ℤ) (α : ℕ)
    (f : ℂ × Circle → M) (g : M → ℂ × Circle) : Prop where
  /-- The two numbers are coprime. -/
  isCoprime : IsCoprime p (α : ℤ)
  /-- The multiplicity is not zero. -/
  ne_zero : α ≠ 0
  /-- The map is smooth. -/
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℂ).prod (𝓡 1)) I ∞ f (closedBall 0 1 ×ˢ univ)
  /-- The inverse is smooth. -/
  contMDiffOn_inv : ContMDiffOn I (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞ g (f '' closedBall 0 1 ×ˢ univ)
  /-- The inverse is an inverse. -/
  leftInvOn : LeftInvOn g f (closedBall 0 1 ×ˢ univ)
  /-- Fibres go to fibres. -/
  rel_iff : ∀ a ∈ closedBall (0 : ℂ) 1 ×ˢ univ, ∀ y, S.fibres.r (f a) y ↔
    ∃ θ, y = f (tubeAct p α θ a)

namespace IsSmoothTube

/-- The solid torus is kept by the action. -/
theorem tubeAct_mem {a : ℂ × Circle} (ha : a ∈ closedBall (0 : ℂ) 1 ×ˢ univ) (θ : Circle) :
    tubeAct p α θ a ∈ closedBall (0 : ℂ) 1 ×ˢ univ := by
  refine ⟨?_, mem_univ _⟩
  rw [mem_closedBall_zero_iff, norm_fst_tubeAct]
  exact mem_closedBall_zero_iff.1 ha.1

/-- Such a map parametrises a fibred solid torus of the same type. -/
theorem exists_fibredTube (h : IsSmoothTube I S p α f g) :
    ∃ W : S.FibredTube, W.p = p ∧ W.α = α ∧ ∀ a, W.toFun a = f (a.1, a.2) := by
  have := S.isOrientableManifold.t2Space
  have hm : ∀ a : closedBall (0 : ℂ) 1 × Circle,
      ((a.1 : ℂ), a.2) ∈ closedBall (0 : ℂ) 1 ×ˢ (univ : Set Circle) := fun a =>
    ⟨a.1.2, mem_univ _⟩
  have hc : Continuous fun a : closedBall (0 : ℂ) 1 × Circle => ((a.1 : ℂ), a.2) := by fun_prop
  have he : IsClosedEmbedding fun a : closedBall (0 : ℂ) 1 × Circle => f (a.1, a.2) :=
    (h.contMDiffOn.continuousOn.comp_continuous hc hm).isClosedEmbedding fun a b hab => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (h.leftInvOn.injOn (hm a) (hm b) hab)
      exact Prod.ext (Subtype.ext h1) h2
  have hr : ∀ a : closedBall (0 : ℂ) 1 × Circle, ∀ y, S.fibres.r (f (a.1, a.2)) y ↔
      ∃ θ, y = f ((solidTorusAct p α θ a).1, (solidTorusAct p α θ a).2) := fun a y =>
    (h.rel_iff _ (hm a) y).trans (exists_congr fun θ => by
      simp only [tubeAct, solidTorusAct_fst, solidTorusAct_snd, zpow_natCast])
  exact ⟨{
    toFun := fun a => f (a.1, a.2)
    p := p
    α := α
    isClosedEmbedding := he
    isCoprime := h.isCoprime
    α_pos := Nat.pos_of_ne_zero h.ne_zero
    comap_fibres := Setoid.ext fun a b => by
      refine (hr a _).trans ?_
      rw [fibredSolidTorus_rel_iff]
      exact exists_congr fun θ => he.injective.eq_iff (b := solidTorusAct p α θ a)
    mem_range_of_rel := by
      rintro _ y hy ⟨a, rfl⟩
      obtain ⟨θ, rfl⟩ := (hr a y).1 hy
      exact ⟨_, rfl⟩
    range_mem_nhdsSet := Published3.Links.FibredTube.range_mem_nhdsSet
      (Published3.Links.FibredTube.isTopologicalManifold S) he }, rfl, rfl, fun _ => rfl⟩

/-- Changing the solid torus by a diffeomorphism which carries fibres of one type to fibres of
another changes the type. -/
theorem comp (h : IsSmoothTube I S p α f g) {p' : ℤ} (hp' : IsCoprime p' (α : ℤ))
    {r s : ℂ × Circle → ℂ × Circle}
    (hr : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞ r)
    (hs : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞ s) (hsr : LeftInverse s r)
    (hn : ∀ a, ‖(r a).1‖ = ‖a.1‖) (hra : ∀ a θ, r (tubeAct p' α θ a) = tubeAct p α θ (r a)) :
    IsSmoothTube I S p' α (f ∘ r) (s ∘ g) := by
  have hm : MapsTo r (closedBall 0 1 ×ˢ univ) (closedBall 0 1 ×ˢ univ) := fun a ha =>
    ⟨by rw [mem_closedBall_zero_iff, hn]; exact mem_closedBall_zero_iff.1 ha.1, mem_univ _⟩
  refine ⟨hp', h.ne_zero, h.contMDiffOn.comp hr.contMDiffOn hm, ?_, fun a ha => ?_,
    fun a ha y => ?_⟩
  · refine hs.comp_contMDiffOn (h.contMDiffOn_inv.mono ?_)
    rw [image_comp]
    exact image_mono hm.image_subset
  · rw [comp_apply, comp_apply, h.leftInvOn (hm ha), hsr]
  · exact (h.rel_iff _ (hm ha) y).trans (exists_congr fun θ => by rw [comp_apply, hra])

/-- A tube of one type is one of each type that agrees with it modulo the multiplicity, up to the
sign, with the same core. -/
theorem exists_retype (h : IsSmoothTube I S p α f g) {p' : ℤ} (hp' : IsCoprime p' (α : ℤ))
    (hpp : p' ≡ p [ZMOD α] ∨ p' ≡ -p [ZMOD α]) :
    ∃ f' g', IsSmoothTube I S p' α f' g' ∧ ∀ w, f' (0, w) = f (0, w) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hmul : ∀ (k : ℤ) {u : ℂ × Circle → ℂ}, ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ u →
      ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun a => ((a.2 ^ k : Circle) : ℂ) * u a :=
    fun k _ hu => (contDiff_mul (𝔸 := ℂ) (𝕜 := ℝ)).contMDiff.comp
      (((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp
        ((Torus.contMDiff_circle_zpow k).comp contMDiff_snd)).prodMk_space hu)
  have key : ∀ (c : ℂ →L[ℝ] ℂ) (ε k : ℤ), p = α * k + ε * p' → (∀ z, c (c z) = z) →
      (∀ z, ‖c z‖ = ‖z‖) → (∀ (θ : Circle) z, c (θ * z) = (θ ^ ε : Circle) * c z) →
      ∃ f' g', IsSmoothTube I S p' α f' g' ∧ ∀ w, f' (0, w) = f (0, w) := by
    intro c ε k hp hcc hcn hcm
    refine ⟨_, _, h.comp hp' (r := fun a => ((a.2 ^ k : Circle) * c a.1, a.2))
      (s := fun a => (c ((a.2 ^ (-k) : Circle) * a.1), a.2))
      ((hmul k (c.contDiff.contMDiff.comp contMDiff_fst)).prodMk contMDiff_snd)
      ((c.contDiff.contMDiff.comp (hmul (-k) contMDiff_fst)).prodMk contMDiff_snd)
      (fun a => ?_) (fun a => ?_) fun a θ => ?_, fun w => ?_⟩
    · refine Prod.ext ?_ rfl
      simp only
      rw [← mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero, Circle.coe_one,
        one_mul, hcc]
    · rw [norm_mul, Circle.norm_coe, one_mul, hcn]
    · refine Prod.ext ?_ rfl
      simp only [tubeAct, hcm, hp]
      rw [← mul_assoc, ← mul_assoc, ← Circle.coe_mul, ← Circle.coe_mul]
      congr 2
      rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, zpow_add, mul_comm p']
      exact mul_right_comm _ _ _
    · simp
  rcases hpp with hpp | hpp <;> obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hpp
  · exact key (.id ℝ ℂ) 1 k (by linarith) (fun _ => rfl) (fun _ => rfl) fun θ z => by simp
  · exact key Complex.conjCLE (-1) (-k) (by linarith) Complex.conj_conj Complex.norm_conj
      fun θ z => by
        rw [zpow_neg_one, Circle.coe_inv_eq_conj]
        exact map_mul (starRingEnd ℂ) _ _

/-- Off the core of a tube there are tubes around the other fibres. -/
theorem exists_off_core (h : IsSmoothTube I S p α f g) {a : ℂ × Circle} (ha : ‖a.1‖ < 1)
    (ha0 : a.1 ≠ 0) : ∃ f' g' w, IsSmoothTube I S 0 1 f' g' ∧ f' (0, w) = f a := by
  obtain ⟨T, hTs, hTt, hTp⟩ := exists_tubeCoordinate h.isCoprime h.ne_zero
  have hnorm : ∀ {b : ℂ × Circle} {v : ℂ}, tubeProj p α b = v → ‖v‖ ≤ 1 → ‖b.1‖ ≤ 1 :=
    fun hb hv => by
      rw [← hb, norm_tubeProj] at hv
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) h.ne_zero).1 hv
  set v := tubeProj p α a with hv
  have hv0 : 0 < ‖v‖ := by
    rw [norm_tubeProj]
    exact pow_pos (norm_pos_iff.2 ha0) α
  have hv1 : ‖v‖ < 1 := by
    rw [norm_tubeProj]
    exact pow_lt_one₀ (norm_nonneg _) ha h.ne_zero
  obtain ⟨r, hr, hr0, hr1⟩ : ∃ r : ℝ, 0 < r ∧ r < ‖v‖ ∧ r ≤ 1 - ‖v‖ :=
    ⟨min (‖v‖ / 2) (1 - ‖v‖), lt_min (half_pos hv0) (sub_pos.2 hv1),
      (min_le_left _ _).trans_lt (half_lt_self hv0), min_le_right _ _⟩
  let m : ℂ × Circle → ℂ × Circle := fun b => (v + r * b.1, b.2)
  have hm : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞ m :=
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd
  have hrb : ∀ b ∈ closedBall (0 : ℂ) 1 ×ˢ (univ : Set Circle), ‖(r : ℂ) * b.1‖ ≤ r := by
    intro b hb
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hb.1)
  have hmt : ∀ b ∈ closedBall (0 : ℂ) 1 ×ˢ (univ : Set Circle), m b ∈ T.target := fun b hb => by
    refine hTt.superset fun (h0 : v + r * b.1 = 0) => ?_
    have := hrb b hb
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg] at this
    exact this.not_gt hr0
  have hTm : ∀ b ∈ closedBall (0 : ℂ) 1 ×ˢ (univ : Set Circle),
      T (T.toPartialEquiv.symm (m b)) = m b := fun b hb => T.right_inv (hmt b hb)
  have hpm : ∀ b ∈ closedBall (0 : ℂ) 1 ×ˢ (univ : Set Circle),
      tubeProj p α (T.toPartialEquiv.symm (m b)) = v + r * b.1 := fun b hb => by
    rw [← hTp, hTm b hb]
  have hmaps : MapsTo (fun b => T.toPartialEquiv.symm (m b)) (closedBall 0 1 ×ˢ univ)
      (closedBall 0 1 ×ˢ univ) := fun b hb =>
    ⟨mem_closedBall_zero_iff.2 (hnorm (hpm b hb) ((norm_add_le _ _).trans
      (by linarith [hrb b hb]))), mem_univ _⟩
  have hsrc : ∀ {b : ℂ × Circle} {c : ℂ}, tubeProj p α b = v + r * c →
      v + r * c ≠ 0 → b ∈ T.source := fun hb hc => hTs.superset fun h0 =>
    hc (hb.symm.trans ((tubeProj_eq_zero_iff h.ne_zero).2 h0))
  refine ⟨fun b => f (T.toPartialEquiv.symm (m b)),
    fun y => (((T (g y)).1 - v) / r, (T (g y)).2), (T a).2,
    ⟨isCoprime_zero_left.2 (by simp), one_ne_zero, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact h.contMDiffOn.comp (T.contMDiffOn_invFun.comp hm.contMDiffOn hmt) hmaps
  · have hn : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞
        fun b : ℂ × Circle => ((b.1 - v) / r, b.2) :=
      ((contDiff_id.sub contDiff_const).div_const (r : ℂ)).contMDiff.comp contMDiff_fst |>.prodMk
        contMDiff_snd
    refine hn.comp_contMDiffOn (T.contMDiffOn_toFun.comp (h.contMDiffOn_inv.mono ?_) ?_)
    · rintro _ ⟨b, hb, rfl⟩
      exact ⟨_, hmaps hb, rfl⟩
    · rintro _ ⟨b, hb, rfl⟩
      rw [mem_preimage, h.leftInvOn (hmaps hb)]
      exact T.map_target (hmt b hb)
  · intro b hb
    simp only [h.leftInvOn (hmaps hb), hTm b hb, m]
    exact Prod.ext (by simp [hr.ne']) rfl
  · intro b hb y
    refine (h.rel_iff _ (hmaps hb) y).trans ⟨?_, ?_⟩
    · rintro ⟨θ, rfl⟩
      set c := tubeAct p α θ (T.toPartialEquiv.symm (m b)) with hc
      have hcT : T c = (v + r * b.1, (T c).2) :=
        Prod.ext (by rw [hTp, hc, tubeProj_tubeAct, hpm b hb]) rfl
      have hcs : c ∈ T.source := hsrc (by rw [hc, tubeProj_tubeAct, hpm b hb])
        (hTt.subset (hmt b hb))
      refine ⟨(T c).2 / b.2, congrArg f ((T.left_inv hcs).symm.trans
        (congrArg T.toPartialEquiv.symm (hcT.trans ?_)))⟩
      simp [m, tubeAct]
    · rintro ⟨θ, rfl⟩
      have hb' : tubeAct 0 1 θ b ∈ closedBall (0 : ℂ) 1 ×ˢ (univ : Set Circle) := tubeAct_mem hb θ
      obtain ⟨η, hη⟩ := (tubeProj_eq_iff h.isCoprime h.ne_zero).1
        ((hpm b hb).trans (by rw [hpm _ hb']; simp [tubeAct]) : tubeProj p α _ = tubeProj p α
          (T.toPartialEquiv.symm (m (tubeAct 0 1 θ b))))
      exact ⟨η, congrArg f hη⟩
  · have h1 : m (0, (T a).2) = T a := Prod.ext (by simp [m, hTp, hv]) rfl
    simp only [h1]
    exact congrArg f (T.left_inv (hTs.superset ha0))

end IsSmoothTube

/-- If the fibre of an interior point has a neighbourhood diffeomorphic to a fibred solid torus,
then it is the core of one. -/
theorem HasSmoothTorus.exists_isSmoothTube {x : M} (hx : HasSmoothTorus I S.fibres x)
    (hb : x ∉ TopManifold.boundary 3 M) :
    ∃ p α f g w, IsSmoothTube I S p α f g ∧ f (0, w) = x := by
  obtain ⟨p, q, f, g, hpq, hq, hf, hg, hgf, hn, hr⟩ := hx
  obtain ⟨p, α, h⟩ : ∃ p α, IsSmoothTube I S p α f g := by
    obtain ⟨α, rfl | rfl⟩ := Int.eq_nat_or_neg q
    · exact ⟨p, α, hpq, by exact_mod_cast hq, hf, hg, hgf, fun a ha y =>
        (hr _ ha.1 _ y).trans (exists_congr fun θ => by rw [zpow_natCast]; rfl)⟩
    · refine ⟨-p, α, ((IsCoprime.neg_right_iff _ _).1 hpq).neg_left, fun h0 => hq (by simp [h0]),
        hf, hg, hgf, fun a ha y => (hr _ ha.1 _ y).trans ⟨?_, ?_⟩⟩
      · rintro ⟨θ, rfl⟩
        exact ⟨θ⁻¹, by simp [tubeAct]⟩
      · rintro ⟨θ, rfl⟩
        exact ⟨θ⁻¹, by simp [tubeAct]⟩
  obtain ⟨a, ha, rfl⟩ : x ∈ f '' closedBall 0 1 ×ˢ univ :=
    subset_of_mem_nhdsSet hn (S.fibres.refl x)
  have ha1 : ‖a.1‖ < 1 := by
    obtain ⟨W, -, -, hW⟩ := h.exists_fibredTube
    refine (mem_closedBall_zero_iff.1 ha.1).lt_of_ne fun h1 => hb ?_
    have hrange : interior (f '' closedBall 0 1 ×ˢ univ) ⊆ range W.toFun := by
      refine interior_subset.trans ?_
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨(⟨b.1, hb.1⟩, b.2), hW _⟩
    have hU : IsOpen (W.toFun ⁻¹' interior (f '' closedBall 0 1 ×ˢ univ)) :=
      isOpen_interior.preimage W.isClosedEmbedding.continuous
    have hι : IsOpenEmbedding fun b : W.toFun ⁻¹' interior (f '' closedBall 0 1 ×ˢ univ) =>
        W.toFun b := by
      refine ⟨W.isClosedEmbedding.isEmbedding.comp .subtypeVal, ?_⟩
      rw [range_comp' W.toFun, Subtype.range_coe, image_preimage_eq_of_subset hrange]
      exact isOpen_interior
    have hx : W.toFun (⟨a.1, ha.1⟩, a.2) ∈ interior (f '' closedBall 0 1 ×ˢ univ) := by
      rw [hW]
      exact mem_interior_iff_mem_nhds.2 (mem_nhdsSet_iff_forall.1 hn _ (S.fibres.refl _))
    rw [← hW (⟨a.1, ha.1⟩, a.2)]
    refine (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hι ⟨_, hx⟩).2
      ((TopManifold.mem_boundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal _).1 ?_)
    rw [TopManifold.boundary_solidTorus]
    exact h1
  by_cases ha0 : a.1 = 0
  · exact ⟨p, α, f, g, a.2, h, congrArg f (Prod.ext ha0.symm rfl)⟩
  · obtain ⟨f', g', w, h', hw⟩ := h.exists_off_core ha1 ha0
    exact ⟨0, 1, f', g', w, h', hw⟩

/-- **`Manifold3.SeifertFibration.FibredTube`: homeomorphisms or diffeomorphisms.** If every fibre
has a neighbourhood diffeomorphic to a fibred solid torus, then for every fibred solid torus `V`
there is one that is parametrised by a diffeomorphism and has the core and the type of `V`. -/
theorem SeifertFibration.FibredTube.exists_contMDiffOn (hS : ∀ x, HasSmoothTorus I S.fibres x)
    (V : S.FibredTube) :
    ∃ (W : S.FibredTube) (f : ℂ × Circle → M) (g : M → ℂ × Circle),
      W.core = V.core ∧ W.p = V.p ∧ W.α = V.α ∧ (∀ a, W.toFun a = f (a.1, a.2)) ∧
      LeftInvOn g f (closedBall 0 1 ×ˢ univ) ∧
      ContMDiffOn (𝓘(ℝ, ℂ).prod (𝓡 1)) I ∞ f (closedBall 0 1 ×ˢ univ) ∧
      ContMDiffOn I (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞ g (range W.toFun) := by
  have hb : V.centre ∉ TopManifold.boundary 3 M := by
    obtain ⟨j, hj, -⟩ := V.exists_isTubeChart_openTube
    rw [← V.openTube_zero_one, TopManifold.mem_boundary_iff_of_isOpenEmbedding
      hj.isTube.isOpenEmbedding, TopManifold.boundary_eq_empty_of_forall_exists_chart fun a =>
        TopManifold.exists_chart_prod (k := 2) (m := 1)
          ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, trivial⟩
          (TopManifold.exists_chart_circle a.2)]
    exact notMem_empty _
  obtain ⟨p, α, f, g, w, h, hw⟩ := (hS V.centre).exists_isSmoothTube hb
  have hcore : ∀ {W : S.FibredTube} {f : ℂ × Circle → M}, (∀ a, W.toFun a = f (a.1, a.2)) →
      f (0, w) = V.centre → V.core = W.core := fun {W f} hW hf =>
    FurtherNotions.core_eq_core V W (x := V.centre) ⟨_, rfl, rfl⟩
      ⟨(⟨0, mem_closedBall_self zero_le_one⟩, w), rfl, (hW _).trans hf⟩
  obtain ⟨W₀, rfl, rfl, hW₀⟩ := h.exists_fibredTube
  obtain ⟨hα, hp⟩ := V.α_eq_and_modEq W₀ (hcore hW₀ hw)
  obtain ⟨f', g', h', hf'⟩ := h.exists_retype (hα ▸ V.isCoprime) (hα ▸ hp)
  obtain ⟨W, hWp, hWα, hW⟩ := h'.exists_fibredTube
  refine ⟨W, f', g', (hcore hW ((hf' w).trans hw)).symm, hWp, hWα.trans hα.symm, hW, h'.leftInvOn,
    h'.contMDiffOn, h'.contMDiffOn_inv.mono ?_⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨(a.1, a.2), ⟨a.1.2, mem_univ _⟩, (hW a).symm⟩

end Manifold3
