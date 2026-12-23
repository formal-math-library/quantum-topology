/-
A homomorphism onto the integers from blocks with Euler number zero.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.SolidTori
import Canon.Lemmas.Manifold3.SeifertBlocks.Basic
import Canon.Lemmas.Surface.PlaneChartsDomain

/-!
# The Euler number of Seifert blocks

If the slopes `α i / β i` of Seifert blocks have sum zero, then a power of the fibre coordinate
times powers of the two directions at the inner ends is a map of the pants times the circle to
the circle which has degree zero on every meridian, so that its winding numbers extend to a
non-trivial homomorphism of the fundamental group to the integers.

## Main results

* `Manifold3.SeifertBlocks.sum_slope_ne_zero`: without such homomorphisms the sum is not zero.
-/

open Set Metric Function Topology FundamentalGroup
open scoped Manifold

noncomputable section

namespace Manifold3.SeifertBlocks

/-- The direction of a non-zero complex number. -/
def direction : C({z : ℂ // z ≠ 0}, Circle) where
  toFun z := ⟨‖z.1‖⁻¹ • z.1, by
    simp [Submonoid.unitSphere, inv_mul_cancel₀ (norm_ne_zero_iff.2 z.2)]⟩
  continuous_toFun := by
    exact Continuous.subtype_mk (((continuous_norm.comp continuous_subtype_val).inv₀
      fun z => norm_ne_zero_iff.2 z.2).smul continuous_subtype_val) _

/-- The direction of a positive multiple of a point of the circle times a point of positive real
part is given by the sum of the two angles. -/
theorem direction_eq_exp {w : {z : ℂ // z ≠ 0}} {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) {v : ℂ}
    (hv : 0 < v.re) (hw : w.1 = (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * v) :
    direction w = Circle.exp (θ + Complex.arg v) := by
  refine Circle.ext ?_
  show ‖w.1‖⁻¹ • w.1 = _
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  have hn : ‖w.1‖ = ρ * ‖v‖ := by
    rw [hw, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, mul_one]
  rw [hn, hw, Circle.coe_exp]
  conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I v]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.real_smul]
  push_cast
  field_simp
  rw [div_self]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne')
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv0))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A continuous map of `ℝ × D` which is injective up to the periods of the real coordinate has
open images. -/
theorem isOpen_image_of_periodic {g : ℝ × ℂ → M} {D : Set ℂ}
    (hg : ContinuousOn g (univ ×ˢ D))
    (heq : ∀ x ∈ (univ : Set ℝ) ×ˢ D, ∀ y ∈ (univ : Set ℝ) ×ˢ D, g x = g y →
      x.2 = y.2 ∧ ∃ k : ℤ, x.1 - y.1 = k * (2 * Real.pi))
    {V : Set (ℝ × ℂ)} (hV : IsOpen V) (hVD : V ⊆ univ ×ˢ D) : IsOpen (g '' V) := by
  have h : g '' V = ⋃ t : ℝ, g '' (V ∩ Ioo (t - Real.pi) (t + Real.pi) ×ˢ univ) := by
    refine Subset.antisymm ?_ (iUnion_subset fun t => image_mono inter_subset_left)
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion.2 ⟨x.1, x, ⟨hx, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      mem_univ _⟩, rfl⟩
  rw [h]
  refine isOpen_iUnion fun t => Brouwer.isOpen_image_of_injOn_of_charts
    (E := ℝ × ℂ) (F := EuclideanSpace ℝ (Fin 3)) (by simp [Complex.finrank_real_complex])
    (fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩)
    (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩)
    (hV.inter (isOpen_Ioo.prod isOpen_univ)) (hg.mono fun x hx => hVD hx.1) ?_
  intro x hx y hy hxy
  obtain ⟨h2, k, hk⟩ := heq x (hVD hx.1) y (hVD hy.1) hxy
  obtain ⟨hx1, hx2⟩ := hx.2.1
  obtain ⟨hy1, hy2⟩ := hy.2.1
  have hk1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hk2 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
  obtain rfl : k = 0 := by
    have hk1' : k < 1 := by exact_mod_cast hk1
    have hk2' : -1 < k := by exact_mod_cast hk2
    omega
  exact Prod.ext (by simpa [sub_eq_zero] using hk) h2

variable [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b : Fin 3 → ℤ}

/-- **The Euler number.**  If the fundamental group of a connected manifold with Seifert blocks
has no non-trivial homomorphism to the integers, the sum of the slopes is not zero. -/
theorem sum_slope_ne_zero [ConnectedSpace M] (B : SeifertBlocks o α β a b) (hβ : ∀ i, β i ≠ 0)
    {x : M} (hhom : ∀ f : FundamentalGroup M x →* Multiplicative ℤ, f = 1) :
    ∑ i, (α i : ℚ) / β i ≠ 0 := by
  intro hsum
  set N : ℤ := β 0 * β 1 * β 2 with hN
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero (hβ 0) (hβ 1)) (hβ 2)
  set k : ℤ := β 0 * β 2 * α 1 with hk
  set l : ℤ := β 0 * β 1 * α 2 with hl
  have hzero : α 0 * β 1 * β 2 + k + l = 0 := by
    have hq : ∀ i, (β i : ℚ) ≠ 0 := fun i => Int.cast_ne_zero.2 (hβ i)
    rw [Fin.sum_univ_three, div_add_div _ _ (hq 0) (hq 1),
      div_add_div _ _ (mul_ne_zero (hq 0) (hq 1)) (hq 2), div_eq_zero_iff] at hsum
    have h := hsum.resolve_right (mul_ne_zero (mul_ne_zero (hq 0) (hq 1)) (hq 2))
    have h' : ((α 0 * β 1 * β 2 + k + l : ℤ) : ℚ) = 0 := by
      rw [hk, hl]
      push_cast
      linear_combination h
    exact_mod_cast h'
  -- the pants times the circle
  have hne : ∀ {z : ℂ}, z ∈ domain → z ≠ 0 ∧ z - ((3 / 4 : ℝ) : ℂ) ≠ 0 := fun hz => by
    have h := hz.2
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
    exact ⟨h.1, sub_ne_zero.2 h.2⟩
  let U : Set M := B.pants '' (univ ×ˢ domain)
  have hper : ∀ x ∈ (univ : Set ℝ) ×ˢ domain, ∀ y ∈ (univ : Set ℝ) ×ˢ domain,
      B.pants x = B.pants y → x.2 = y.2 ∧ ∃ j : ℤ, x.1 - y.1 = j * (2 * Real.pi) :=
    fun x hx y hy h => (B.pants_eq_iff _ _ _ _ hx.2 hy.2).1 h
  have hUo : IsOpen U := isOpen_image_of_periodic B.contMDiffOn_pants.continuousOn
    hper (isOpen_univ.prod isOpen_domain) subset_rfl
  let π : ℝ × domain → U := fun y => ⟨B.pants (y.1, y.2.1), _, ⟨mem_univ _, y.2.2⟩, rfl⟩
  have hπs : Surjective π := by
    rintro ⟨_, ⟨φ, z⟩, ⟨-, hz⟩, rfl⟩
    exact ⟨(φ, ⟨z, hz⟩), rfl⟩
  have hπc : Continuous π := (continuous_iff_continuousAt.2 fun y =>
    (B.continuousAt_pants y.2.2).comp ((continuous_fst.prodMk (continuous_subtype_val.comp
      continuous_snd)).continuousAt)).subtype_mk _
  have hπo : IsOpenMap π := by
    intro V hV
    have hj : IsOpenEmbedding fun y : ℝ × domain => (y.1, y.2.1) :=
      IsOpenEmbedding.id.prodMap isOpen_domain.isOpenEmbedding_subtypeVal
    have h : π '' V = Subtype.val ⁻¹' (B.pants '' ((fun y : ℝ × domain => (y.1, y.2.1)) '' V)) := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨_, mem_image_of_mem _ hv, rfl⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, hy⟩
        exact ⟨v, hv, Subtype.ext hy⟩
    rw [h]
    refine (isOpen_image_of_periodic B.contMDiffOn_pants.continuousOn hper
      (hj.isOpenMap V hV) ?_).preimage continuous_subtype_val
    rintro _ ⟨v, -, rfl⟩
    exact ⟨mem_univ _, v.2.2⟩
  let F : ℝ × domain → Circle := fun y => Circle.exp y.1 ^ N *
    (direction ⟨y.2.1, (hne y.2.2).1⟩ ^ k * direction ⟨_, (hne y.2.2).2⟩ ^ l)
  have hFc : Continuous F := ((Circle.exp.continuous.comp continuous_fst).zpow N).mul
    (((direction.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).zpow k).mul
      ((direction.continuous.comp (((continuous_subtype_val.comp continuous_snd).sub
        continuous_const).subtype_mk _)).zpow l))
  let f : C(U, Circle) := ⟨fun y => F (surjInv hπs y), by
    refine (IsOpenQuotientMap.isQuotientMap ⟨hπs, hπc, hπo⟩).continuous_iff.2 ?_
    refine hFc.congr fun y => ?_
    obtain ⟨h2, j, hj⟩ := hper (y.1, y.2.1) ⟨mem_univ _, y.2.2⟩
      ((surjInv hπs (π y)).1, (surjInv hπs (π y)).2.1) ⟨mem_univ _, (surjInv hπs (π y)).2.2⟩
      (congrArg Subtype.val (surjInv_eq hπs (π y))).symm
    have e1 : Circle.exp y.1 = Circle.exp (surjInv hπs (π y)).1 :=
      Circle.exp_eq_exp.2 ⟨j, by linarith⟩
    show F y = F (surjInv hπs (π y))
    simp only [F, e1]
    congr 4 <;> exact Subtype.ext (by simp only [show y.2.1 = _ from h2])⟩
  have hfπ : ∀ y, f (π y) = F y := fun y => by
    obtain ⟨h2, j, hj⟩ := hper (y.1, y.2.1) ⟨mem_univ _, y.2.2⟩
      ((surjInv hπs (π y)).1, (surjInv hπs (π y)).2.1) ⟨mem_univ _, (surjInv hπs (π y)).2.2⟩
      (congrArg Subtype.val (surjInv_eq hπs (π y))).symm
    have e1 : Circle.exp y.1 = Circle.exp (surjInv hπs (π y)).1 :=
      Circle.exp_eq_exp.2 ⟨j, by linarith⟩
    show F (surjInv hπs (π y)) = F y
    simp only [F, e1]
    congr 4 <;> exact Subtype.ext (by simp only [show y.2.1 = _ from h2])
  have : PathConnectedSpace U := by
    have hd : IsPathConnected domain := by
      have h4 : (0 : ℝ) < 4 := by norm_num
      set e := OpenPartialHomeomorph.univBall (0 : ℂ) 4 with he
      have hs : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
      have ht : e.target = ball 0 4 := OpenPartialHomeomorph.univBall_target _ h4
      let Q : Set ℂ := e ⁻¹' {0, ((3 / 4 : ℝ) : ℂ)}
      have hQ : Q.Countable := ((finite_singleton _).insert _).countable.preimage_of_injOn
        (e.injOn.mono (by simp [hs]))
      have hd : domain = e '' Qᶜ := by
        ext z
        constructor
        · rintro ⟨hz, hz'⟩
          refine ⟨e.symm z, ?_, e.right_inv (ht ▸ hz)⟩
          simpa [Q, e.right_inv (ht ▸ hz)] using hz'
        · rintro ⟨w, hw, rfl⟩
          exact ⟨ht ▸ e.map_source (hs ▸ mem_univ w), hw⟩
      rw [hd]
      exact (hQ.isPathConnected_compl_of_one_lt_rank (by simp)).image' (e.continuousOn.mono
        (by simp [hs]))
    exact isPathConnected_iff_pathConnectedSpace.1
      ((isPathConnected_univ.prod hd).image' B.contMDiffOn_pants.continuousOn)
  -- the solid tori
  have hargt : ∀ t : ℝ, ∃ j : ℤ,
      Complex.arg (Circle.exp t : ℂ) - t = j * (2 * Real.pi) := fun t => by
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    exact ⟨j, by linarith⟩
  let φ : Fin 3 → ℂ × Circle → M := fun i y => B.torus i (Complex.arg (y.2 : ℂ), y.1)
  have hφexp : ∀ i (t : ℝ) (w : ℂ), φ i (w, Circle.exp t) = B.torus i (t, w) := fun i t w =>
    (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, rfl, hargt t⟩
  have hφ : ∀ i, IsOpenEmbedding (φ i) := by
    intro i
    have hq : IsOpenQuotientMap (Prod.map id Circle.exp : ℂ × ℝ → ℂ × Circle) :=
      IsOpenQuotientMap.id.prodMap
        ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
    have hcomp : φ i ∘ Prod.map id Circle.exp = B.torus i ∘ Prod.swap :=
      funext fun y => hφexp i y.2 y.1
    refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
    · rw [hq.isQuotientMap.continuous_iff, hcomp]
      exact (B.contMDiff_torus i).continuous.comp continuous_swap
    · rintro ⟨w, v⟩ ⟨w', v'⟩ h
      obtain ⟨-, h1, j, hj⟩ := (B.torus_eq_iff _ _ _ _ _ _).1 h
      refine Prod.ext h1 ?_
      show v = v'
      rw [← Circle.exp_arg v, ← Circle.exp_arg v']
      exact Circle.exp_eq_exp.2 ⟨j, by linarith⟩
    · refine IsOpenMap.of_comp hq.continuous hq.surjective ?_
      rw [hcomp]
      refine IsOpenMap.comp (fun V hV => ?_) (Homeomorph.prodComm ℂ ℝ).isOpenMap
      exact isOpen_image_of_periodic (B.contMDiff_torus i).continuous.continuousOn
        (fun x _ y _ h => ((B.torus_eq_iff i i x.1 y.1 x.2 y.2).1 h).2) hV
        (univ_prod_univ.symm ▸ subset_univ _)
  have hoff : ∀ i y, φ i y ∈ U ↔ y.1 ≠ 0 := by
    rintro i ⟨w, v⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective v
    constructor
    · rintro ⟨⟨s, z⟩, ⟨-, hz⟩, h⟩ (rfl : w = 0)
      rw [hφexp] at h
      exact B.torus_zero_ne i t s z hz h.symm
    · intro hw
      obtain ⟨u, θ, rfl⟩ : ∃ u θ : ℝ, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) = w :=
        ⟨Real.log ‖w‖, Complex.arg w, Complex.exp_log hw⟩
      rw [hφexp, B.torus_exp]
      exact ⟨_, ⟨mem_univ _, ring_mem_domain _ _ _⟩, rfl⟩
  have hdisj : Pairwise fun i j => range (φ i) ∩ range (φ j) ⊆ U := by
    rintro i j hij _ ⟨⟨y, rfl⟩, ⟨y', h⟩⟩
    exact absurd ((B.torus_eq_iff _ _ _ _ _ _).1 h).1 hij.symm
  have hcov : U ∪ ⋃ i, range (φ i) = univ := eq_univ_of_forall fun y => by
    rcases B.cover y with ⟨s, z, hz, rfl⟩ | ⟨i, t, rfl⟩
    · exact Or.inl ⟨(s, z), ⟨mem_univ _, hz⟩, rfl⟩
    · exact Or.inr (mem_iUnion.2 ⟨i, _, hφexp i t 0⟩)
  -- the degrees on the meridians
  let A : Fin 3 → ℝ → ℝ := ![
    fun χ => k * χ + l * (χ + Complex.arg (1 - ((3 / 8 : ℝ) : ℂ) * (Circle.exp (-χ) : ℂ))),
    fun χ => k * -χ + l * (Real.pi + Complex.arg (((3 / 4 : ℝ) : ℂ) -
      ((1 / 4 : ℝ) : ℂ) * (Circle.exp (-χ) : ℂ))),
    fun χ => k * Complex.arg (((3 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * (Circle.exp (-χ) : ℂ)) +
      l * -χ]
  have hre : ∀ χ : ℝ, 0 < (1 - ((3 / 8 : ℝ) : ℂ) * (Circle.exp (-χ) : ℂ)).re ∧
      0 < (((3 / 4 : ℝ) : ℂ) - ((1 / 4 : ℝ) : ℂ) * (Circle.exp (-χ) : ℂ)).re ∧
      0 < (((3 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * (Circle.exp (-χ) : ℂ)).re := by
    intro χ
    have h1 := Real.cos_le_one χ
    have h2 := Real.neg_one_le_cos χ
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  let m : Fin 3 → ℤ := ![k + l, -k, -l]
  have hA : ∀ i, Continuous (A i) ∧
      ∀ χ, direction ⟨ring i 0 χ, (hne (ring_mem_domain i 0 χ)).1⟩ ^ k *
        direction ⟨_, (hne (ring_mem_domain i 0 χ)).2⟩ ^ l = Circle.exp (A i χ) := by
    have hc : ∀ g : ℝ → ℂ, Continuous g → (∀ χ, 0 < (g χ).re) →
        Continuous fun χ => Complex.arg (g χ) := fun g hg h =>
      continuous_iff_continuousAt.2 fun χ => ContinuousAt.comp
        (Complex.continuousAt_arg (Or.inl (h χ))) hg.continuousAt
    have he : Continuous fun χ : ℝ => (Circle.exp (-χ) : ℂ) := by fun_prop
    have c0 := hc _ (continuous_const.sub (continuous_const.mul he)) fun χ => (hre χ).1
    have c1 := hc _ (continuous_const.sub (continuous_const.mul he)) fun χ => (hre χ).2.1
    have c2 := hc _ (continuous_const.add (continuous_const.mul he)) fun χ => (hre χ).2.2
    have hz : ∀ (j : ℤ) (θ : ℝ), Circle.exp θ ^ j = Circle.exp (j * θ) := fun j θ =>
      (Circle.exp_intCast_mul θ j).symm
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    refine ⟨⟨?_, fun χ => ?_⟩, ⟨?_, fun χ => ?_⟩, ?_, fun χ => ?_⟩
    · exact (continuous_const.mul continuous_id).add (continuous_const.mul (continuous_id.add c0))
    · rw [direction_eq_exp (ρ := 2) two_pos χ (v := 1) one_pos
          (by simp [ring, outerRadius_zero]),
        direction_eq_exp (ρ := 2) two_pos χ (hre χ).1 (by
          simp only [ring, Matrix.cons_val_zero, outerRadius_zero, Circle.coe_exp]
          have hEE : Complex.exp ((χ : ℂ) * Complex.I) *
              Complex.exp (((-χ : ℝ) : ℂ) * Complex.I) = 1 := by
            rw [← Complex.exp_add]
            simp
          push_cast at hEE ⊢
          linear_combination (3 / 4 : ℂ) * hEE),
        hz, hz, ← Circle.exp_add]
      simp [A]
    · exact (continuous_const.mul continuous_neg).add
        (continuous_const.mul (continuous_const.add c1))
    · rw [direction_eq_exp (ρ := 1 / 4) (by norm_num) (-χ) (v := 1) one_pos
          (by simp [ring, innerRadius_zero]),
        direction_eq_exp (ρ := 1) one_pos Real.pi (hre χ).2.1 (by
          simp only [ring, Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero,
            innerRadius_zero, Circle.coe_exp, Complex.exp_pi_mul_I]
          push_cast
          ring),
        hz, hz, ← Circle.exp_add]
      simp [A]
    · exact (continuous_const.mul c2).add (continuous_const.mul continuous_neg)
    · rw [direction_eq_exp (ρ := 1) one_pos 0 (hre χ).2.2 (by
          simp only [ring, innerRadius_zero,
            Circle.coe_exp]
          push_cast
          simp),
        direction_eq_exp (ρ := 1 / 4) (by norm_num) (-χ) (v := 1) one_pos
          (by simp [ring, innerRadius_zero]),
        hz, hz, ← Circle.exp_add]
      simp [A]
  have hAp : ∀ i, Periodic (fun χ => A i χ - m i * χ) (2 * Real.pi) := by
    intro i χ
    have hp : Circle.exp (-(χ + 2 * Real.pi)) = Circle.exp (-χ) := by
      rw [neg_add, Circle.exp_add, Circle.exp_neg (2 * Real.pi), Circle.exp_two_pi, inv_one,
        mul_one]
    fin_cases i <;> simp only [A, m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hp] <;> push_cast <;> ring
  let μ : ∀ i, C(Circle, U) := fun i => meridianIn (hφ i).continuous (hoff i)
  have hdeg : ∀ i, Circle.degree (f.comp (μ i)) = 0 := by
    intro i
    have hm : N * α i + β i * m i = 0 := by
      revert i
      rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
      simp only [m, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val]
      refine ⟨?_, ?_, ?_⟩
      · rw [hN]
        linear_combination β 0 * hzero
      · rw [hN, hk]
        ring
      · rw [hN, hl]
        ring
    have hper' : A i (0 + (β i : ℝ) * (2 * Real.pi)) = A i 0 + m i * (β i * (2 * Real.pi)) := by
      have h : Periodic (fun χ => A i χ - m i * χ) (2 * Real.pi) := hAp i
      have h' := h.int_mul (β i) 0
      simp only [zero_add, mul_zero, sub_zero] at h' ⊢
      linarith
    refine Circle.degree_eq_of_lift (t := 0) (F := fun θ => (N * α i : ℤ) * θ + A i ((β i : ℝ) * θ))
      ((continuous_const.mul continuous_id).add ((hA i).1.comp (continuous_const.mul
        continuous_id))) (fun θ => ?_) ?_
    · have h1 : μ i (Circle.exp θ) = π ((α i : ℝ) * θ, ⟨_, ring_mem_domain i 0 ((β i : ℝ) * θ)⟩) :=
        Subtype.ext (by
          show φ i ((Circle.exp θ : ℂ), 1) = _
          rw [← Circle.exp_zero, hφexp, Circle.coe_exp]
          simpa using B.torus_exp i 0 0 θ)
      show Circle.exp _ = f (μ i (Circle.exp θ))
      rw [h1, hfπ]
      simp only [F]
      rw [(hA i).2, ← Circle.exp_intCast_mul, ← Circle.exp_add]
      push_cast
      ring_nf
    · have h := hper'
      have hm' : (N : ℝ) * α i + (β i : ℝ) * m i = 0 := by exact_mod_cast hm
      push_cast
      rw [mul_zero, mul_zero, zero_add, zero_add]
      rw [zero_add] at h
      rw [h]
      linear_combination (2 * Real.pi) * hm'
  -- the fibre
  have hz0 : (2 : ℂ) ∈ domain := ⟨by simp; norm_num, by norm_num⟩
  let γ : C(Circle, U) := ⟨fun v => π (Complex.arg (v : ℂ), ⟨2, hz0⟩), by
    refine (IsOpenQuotientMap.isQuotientMap ⟨Circle.exp_surjective, Circle.exp.continuous,
      isLocalHomeomorph_circleExp.isOpenMap⟩).continuous_iff.2 ?_
    have h2 : Continuous fun t : ℝ => π (t, ⟨2, hz0⟩) := hπc.comp (by fun_prop)
    refine h2.congr fun t => ?_
    exact Subtype.ext ((B.pants_eq_iff _ _ _ _ hz0 hz0).2 ⟨rfl, by
      obtain ⟨j, hj⟩ := hargt t
      exact ⟨-j, by rw [Int.cast_neg]; linarith⟩⟩)⟩
  have hγ : Circle.degree (f.comp γ) = N := by
    refine Circle.degree_eq_of_lift (F := fun t => (N : ℝ) * t) (by fun_prop) (fun t => ?_)
      (by ring)
    show Circle.exp _ = f (γ (Circle.exp t))
    have h1 : γ (Circle.exp t) = π (t, ⟨2, hz0⟩) :=
      Subtype.ext ((B.pants_eq_iff _ _ _ _ hz0 hz0).2 ⟨rfl, hargt t⟩)
    rw [h1, hfπ]
    simp only [F]
    rw [direction_eq_exp (w := ⟨(2 : ℂ), (hne hz0).1⟩) (ρ := 2) two_pos 0 (v := 1) one_pos
        (by simp),
      direction_eq_exp (w := ⟨(2 : ℂ) - ((3 / 4 : ℝ) : ℂ), (hne hz0).2⟩) (ρ := 5 / 4)
        (by norm_num) 0 (v := 1) one_pos (by push_cast; norm_num),
      Circle.exp_intCast_mul]
    simp
  -- the homomorphism
  obtain ⟨-, hext⟩ := surjective_and_exists_monoidHom_of_solidTori hUo hφ hoff hdisj hcov (γ 1)
  let ψ : FundamentalGroup U (γ 1) →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv (f (γ 1))).toMonoidHom.comp (FundamentalGroup.map f (γ 1))
  obtain ⟨Ψ, hΨ⟩ := hext ψ (fun i => PathConnectedSpace.somePath (μ i 1) (γ 1)) fun i v => by
    simp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [map_fundamentalGroupMulEquivOfPath, Circle.fundamentalGroupEquiv_mulEquivOfPath]
    refine (congrArg _ (map_comp_apply f (μ i) 1 v).symm).trans ?_
    refine (Circle.fundamentalGroupEquiv_map (f.comp (μ i)) 1 v).trans ?_
    rw [hdeg, zpow_zero]
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have h1 := hΨ (circleClass γ)
  let e := fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x (γ 1).1)
  have h3 : ∀ v, Ψ v = 1 := fun v => by
    simpa using DFunLike.congr_fun (hhom (Ψ.comp e.toMonoidHom)) (e.symm v)
  rw [h3] at h1
  have h2 : ψ (circleClass γ) = Multiplicative.ofAdd (Circle.degree (f.comp γ)) :=
    Circle.fundamentalGroupEquiv_circleClass (f.comp γ)
  rw [h2, hγ] at h1
  exact hN0 (by simpa using h1.symm)

end Manifold3.SeifertBlocks
