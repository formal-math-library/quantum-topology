/-
Killing the circles of two discs leaves a commutative group of the level off the curve.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.AcrossBand
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.Commutative
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.CutChart

/-!
# The commutative group of a level off the curve

On a side of a level the circle `c` of a disc and a band round the curve give generators of the
group of the level off the curve as `IsSideGroup` asks: the circle dies, the two edges of the band
are the loops round the two holes of the level cut along `c`, and the path across the band
generates the side with them. With the theorem of van Kampen in kernel form and a central copy of
the curve of infinite order in its complement, killing the circles of two discs of the two sides
then leaves a commutative image.

## Main definitions

* `Manifold3.SeifertIsotopy.IsBandOf`: a band of a curve in a level.
* `Manifold3.SeifertIsotopy.HasCentralPushoff`: the edges of the bands are central, of infinite
  order, in the group of the complement of the curve.
* `Manifold3.SeifertIsotopy.IsFreeSide`: a side with free group of rank two, onto from the level.

## Main results

* `Manifold3.SeifertIsotopy.exists_isSideGroup`
* `Manifold3.SeifertIsotopy.isCommutativeOff_of_sides`
-/

open Set Function Topology
open scoped unitInterval Real commutatorElement

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M]

/-- An open band in `L` whose middle is `γ`. -/
structure IsBandOf (L γ : Set M) (b : Circle × ℝ → M) : Prop where
  /-- The band is continuous. -/
  continuousOn : ContinuousOn b {p | |p.2| < 1}
  /-- It is injective. -/
  injOn : InjOn b {p | |p.2| < 1}
  /-- It is open into the level. -/
  isOpen_image : ∀ U ⊆ {p : Circle × ℝ | |p.2| < 1}, IsOpen U → ∃ O, IsOpen O ∧ b '' U = O ∩ L
  /-- The middle is the curve. -/
  range_middle : (range fun u => b (u, 0)) = γ

theorem IsCuffBand.isBandOf {L γ : Set M} {g : GridData} {Ψ : ℝ × ℝ → M} {b : Circle × ℝ → M}
    (hb : IsCuffBand L γ g Ψ b) : IsBandOf L γ b :=
  ⟨hb.continuousOn, hb.injOn, hb.isOpen_image, hb.range_middle⟩

/-- A loop along an edge of a band of `γ` is central and of infinite order in the group of the
complement of `γ`. -/
def HasCentralPushoff (L γ : Set M) : Prop :=
  ∀ b, IsBandOf L γ b → ∀ (y : (γᶜ : Set M)) (q : Path y y),
    (∀ t : I, (q t : M) = b (Circle.exp (2 * π * t), 1 / 2)) →
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) ∈
          Subgroup.center (FundamentalGroup (γᶜ : Set M) y) ∧
        ¬IsOfFinOrder (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))

/-- A side of the level `L`: connected, with free group of rank two onto which the group of the
level maps, and in which a loop off `γ` is null only if it is null off `γ`. -/
structure IsFreeSide (L γ A : Set M) : Prop where
  /-- The level is in the side. -/
  subset : L ⊆ A
  /-- The side is path connected. -/
  isPathConnected : IsPathConnected A
  /-- Its group is free of rank two. -/
  free : ∀ a : A, Nonempty (FundamentalGroup A a ≃* FreeGroup (Fin 2))
  /-- The group of the level maps onto it. -/
  surjective : ∀ x : L, Surjective (FundamentalGroup.map (ContinuousMap.inclusion subset) x)
  /-- A loop off the curve that is null in the side is null off the curve. -/
  ker_le : ∀ x : ↥(L \ γ),
    (FundamentalGroup.map (ContinuousMap.inclusion (sdiff_subset.trans subset)) x).ker ≤
      (FundamentalGroup.map
        (ContinuousMap.inclusion (fun _ hy => hy.2 : L \ γ ⊆ γᶜ)) x).ker

/-- In a free group only the unit is conjugate to its inverse. -/
theorem eq_one_of_conj_eq_inv {G : Type*} [Group G] (e : G ≃* FreeGroup (Fin 2)) {x s : G}
    (h : x * s = s * x⁻¹) : x = 1 := by
  have tf : ∀ (g : G) (n : ℤ), n ≠ 0 → g ^ n = 1 → g = 1 := fun g n hn hg =>
    e.injective <| by
      rw [map_one]
      exact zpow_left_injective hn (show e g ^ n = 1 ^ n by rw [one_zpow, ← map_zpow, hg, map_one])
  by_cases hs : s * s = 1
  · have : s = 1 := tf s 2 two_ne_zero (by rw [zpow_two, hs])
    subst this
    refine tf x 2 two_ne_zero ?_
    rw [zpow_two]
    simpa [mul_eq_one_iff_eq_inv] using h
  have hc : Commute x (s * s) := by
    show x * (s * s) = s * s * x
    have h' : s * x = x⁻¹ * s := by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, h, inv_mul_cancel_right]
    rw [← mul_assoc, h, mul_assoc, mul_assoc, h']
  obtain ⟨z, hzx, hzs⟩ := IsFreeGroup.exists_mem_zpowers_of_commute (hc.map e.toMonoidHom)
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hzx
  obtain ⟨c, hc'⟩ := Subgroup.mem_zpowers_iff.1 hzs
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hs (e.injective (by simpa using hc'.symm))
  -- a power of `x` commutes with `s`
  have hp : x ^ c = (s * s) ^ i := e.injective (by
    rw [map_zpow, map_zpow]
    show (e.toMonoidHom x) ^ c = (e.toMonoidHom (s * s)) ^ i
    rw [← hi, ← hc', ← zpow_mul, ← zpow_mul, mul_comm])
  have hsx : Commute s (x ^ c) := hp ▸ ((Commute.refl s).mul_right (Commute.refl s)).zpow_right i
  have hinv : SemiconjBy s (x⁻¹ ^ c) (x ^ c) :=
    (show SemiconjBy s x⁻¹ x from h.symm).zpow_right c
  have : x⁻¹ ^ c = x ^ c := mul_left_cancel (hinv.eq.trans hsx.eq.symm)
  refine tf x (2 * c) (mul_ne_zero two_ne_zero hc0) ?_
  rw [two_mul, zpow_add]
  nth_rw 1 [← this]
  rw [inv_zpow, inv_mul_cancel]

theorem mem_gridStrips_iff_notMem_holes {z : ℝ × ℝ} : z ∈ gridStrips ↔ z ∉ cutData.holes := by
  rw [holes_cutData, ← not_not (a := z ∈ gridStrips), notMem_gridStrips_iff]
  rfl

open IsTorusUnrolling in
/-- **One side.** -/
theorem exists_isSideGroup [T2Space M] {L γ A c : Set M} {Ψ : ℝ × ℝ → M} {b : Circle × ℝ → M}
    (hA : IsFreeSide L γ A) (hΨ : UnrolledPosition L (L \ γ) c cutData Ψ)
    (hb : IsCuffBand L γ cutData Ψ b) (hcentral : HasCentralPushoff L γ)
    (hnull : ∀ (y : A) (q : Path y y), (∀ t, (q t : M) ∈ c) → q.Homotopic (Path.refl y))
    (x : ↥(L \ γ)) :
    ∃ α β p q, IsSideGroup
        (FundamentalGroup.map (ContinuousMap.inclusion (sdiff_subset.trans hA.subset)) x) α β p q ∧
      ¬IsOfFinOrder (FundamentalGroup.map
        (ContinuousMap.inclusion (fun _ hy => hy.2 : L \ γ ⊆ γᶜ)) x p) ∧
      FundamentalGroup.map (ContinuousMap.inclusion (fun _ hy => hy.2 : L \ γ ⊆ γᶜ)) x p ∈
        Subgroup.center _ ∧
      ∀ (G : Type) [Group G] (ρ : FundamentalGroup ↥(L \ γ) x →* G), KillsCurve ρ c → ρ β = 1 := by
  classical
  set ι : C(↥(L \ γ), A) := ContinuousMap.inclusion (sdiff_subset.trans hA.subset) with hι
  set jc : C(↥(L \ γ), (γᶜ : Set M)) :=
    ContinuousMap.inclusion (fun _ hy => hy.2 : L \ γ ⊆ γᶜ) with hjc
  set φ := FundamentalGroup.map ι x with hφ
  -- the unrolling into the subspace
  have hmem : ∀ z ∈ gridStrips, Ψ z ∈ L \ γ := fun z hz =>
    hΨ.image_eq ▸ mem_image_of_mem Ψ (mem_gridStrips_iff_notMem_holes.1 hz)
  let Ψx : ℝ × ℝ → ↥(L \ γ) := fun z => if h : Ψ z ∈ L \ γ then ⟨Ψ z, h⟩ else x
  have hΨx : ∀ z ∈ gridStrips, (Ψx z : M) = Ψ z := fun z hz => by simp only [Ψx, dif_pos (hmem z hz)]
  have hU : IsTorusUnrolling Ψx := by
    have hsub : gridStrips ⊆ cutData.holesᶜ := fun z hz => mem_gridStrips_iff_notMem_holes.1 hz
    refine ⟨?_, fun y => ?_, fun z w hz hw => ?_, fun V hV hVo => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
      exact (continuousOn_iff_continuous_domRestrict.1 (hΨ.continuousOn.mono hsub)).congr
        fun z => (hΨx z z.2).symm
    · obtain ⟨z, hz, hzy⟩ := hΨ.image_eq.symm.subset y.2
      refine ⟨z, mem_gridStrips_iff_notMem_holes.2 hz, Subtype.ext ?_⟩
      rw [hΨx z (mem_gridStrips_iff_notMem_holes.2 hz), hzy]
    · rw [Subtype.ext_iff, hΨx z hz, hΨx w hw, hΨ.apply_eq_iff z w (hsub hz) (hsub hw)]
      refine mem_lattice_cutData_iff.trans ?_
      simp [gridPoint]
    · obtain ⟨O, hO, he⟩ := hΨ.isOpen_image V (hV.trans hsub) hVo
      convert hO.preimage continuous_subtype_val using 1
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [mem_preimage, hΨx z (hV hz)]
        exact (he ▸ mem_image_of_mem Ψ hz).1
      · intro hy
        obtain ⟨z, hz, hzy⟩ := he.symm ▸ (show (y : M) ∈ O ∩ L from ⟨hy, y.2.1⟩)
        exact ⟨z, hz, Subtype.ext (by rw [hΨx z (hV hz), hzy])⟩
  -- the transports
  let o : ↥(L \ γ) := Ψx (gridPoint (0, 0))
  let τ : ∀ y, Path x y := fun y => ((hU.joined_origin x).symm.trans (hU.joined_origin y)).somePath
  let τA : ∀ w : A, Path (ι x) w := fun w =>
    if h : (w : M) ∈ L \ γ then ((τ ⟨w, h⟩).map ι.continuous).cast rfl (Subtype.ext rfl)
    else ((hA.isPathConnected.joinedIn _ (ι x).2 _ w.2).joined_subtype).somePath
  set holX := PathTransport.ofTethers τ with hholX
  set holA := PathTransport.ofTethers τA with hholA
  have hmap : ∀ {y z : ↥(L \ γ)} (p : Path y z),
      φ (holX.toFun p) = holA.toFun (p.map ι.continuous) := fun p => by
    refine PathTransport.map_ofTethers ι τ τA (fun y t => ?_) p
    simp only [τA]
    rw [dif_pos (show ((ι y : A) : M) ∈ L \ γ from y.2)]
    rfl
  let g : ℝ × ℝ → ℝ × ℝ → FundamentalGroup ↥(L \ γ) x := hU.segValue holX
  set a₀ := g (gridPoint (0, 0)) (gridPoint (0, 1)) with ha₀
  set b₀ := g (gridPoint (0, 0)) (gridPoint (2, 0)) with hb₀
  set h₁ := g (gridPoint (0, 0)) (gridPoint (1, 0)) with hh₁
  set d₀ := h₁ * g (gridPoint (1, 0)) (gridPoint (1, 1)) * h₁⁻¹ with hd₀
  set s₀ := hU.square holX (0, 0) with hs₀
  obtain ⟨hsq₀, hsq₁⟩ := segValue_square (h := hU) (hol := holX)
  have hsq₀' : s₀ = d₀ * a₀⁻¹ := hsq₀
  have hsq₁' : h₁ * hU.square holX (1, 0) * h₁⁻¹ = b₀ * a₀ * b₀⁻¹ * d₀⁻¹ := hsq₁
  -- the three segments generate
  have hgen : Subgroup.closure {a₀, b₀, d₀} = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨p, rfl⟩ := PathTransport.exists_ofTethers_eq τ o w
    exact toFun_mem_closure (h := hU) (hol := holX) p
  -- the meridian runs in `c`
  obtain ⟨qc, hqc, hbval⟩ : ∃ qc : Path o o, (∀ t, (qc t : M) ∈ c) ∧ holX.toFun qc = b₀ := by
    have hrow : ∀ t : I, (2 * (t : ℝ), (0 : ℝ)) ∈ {z : ℝ × ℝ | |z.2 - ((0 : ℤ) : ℝ)| < 1 / 2} :=
      fun t => by simp
    refine ⟨{ toFun := fun t => Ψx (2 * t, 0)
              continuous_toFun := hU.continuousOn.comp_continuous (by fun_prop)
                fun t => row_subset 0 (hrow t)
              source' := by simp [o, gridPoint]
              target' := by
                refine ((hU.apply_eq_iff _ _ (gridPoint_mem_gridStrips (0, 0))
                  (row_subset 0 (hrow 1))).2 ⟨1, 0, ?_⟩).symm
                simp [gridPoint] }, fun t => ?_, ?_⟩
    · show (Ψx _ : M) ∈ c
      rw [hΨx _ (row_subset 0 (hrow t))]
      exact (hΨ.preimage_level _
        (mem_gridStrips_iff_notMem_holes.1 (row_subset 0 (hrow t)))).2 ⟨0, by simp⟩
    · rw [toFun_eq_segValue (h := hU) (hol := holX) (convex_row 0) (row_subset 0) _
        (fun t : I => (2 * (t : ℝ), (0 : ℝ))) (by fun_prop) hrow fun t => rfl]
      simp [hb₀, g, gridPoint]
  have hφb : φ b₀ = 1 := by
    rw [← hbval, hmap, holA.map_homotopic (hnull _ (qc.map ι.continuous) hqc),
      PathTransport.map_refl]
  -- the circles round the two holes
  have hstrip : ∀ (k : ℤ × ℤ) (t : ℝ), circlePoint k (1 / 8) t ∈ gridStrips := by
    intro k t
    by_contra hn
    obtain ⟨i, l, he⟩ := notMem_gridStrips_iff.1 hn
    simp only [circlePoint, Prod.ext_iff] at he
    have hc := Real.abs_cos_le_one (2 * π * t)
    have hs := Real.abs_sin_le_one (2 * π * t)
    rw [abs_le] at hc hs
    have h1 : ((i : ℝ) < k.1 + 1 ∧ (k.1 : ℝ) < i + 1) := ⟨by linarith [he.1], by linarith [he.1]⟩
    have h2 : ((l : ℝ) < k.2 + 1 ∧ (k.2 : ℝ) < l + 1) := ⟨by linarith [he.2], by linarith [he.2]⟩
    norm_cast at h1 h2
    obtain rfl : i = k.1 := by omega
    obtain rfl : l = k.2 := by omega
    have := Real.sin_sq_add_cos_sq (2 * π * t)
    rw [show Real.cos (2 * π * t) = 0 by linarith [he.1],
      show Real.sin (2 * π * t) = 0 by linarith [he.2]] at this
    norm_num at this
  let circ : ∀ k : ℤ × ℤ, Path (Ψx (circlePoint k (1 / 8) 0)) (Ψx (circlePoint k (1 / 8) 0)) :=
    fun k =>
    { toFun := fun t => Ψx (circlePoint k (1 / 8) t)
      continuous_toFun := hU.continuousOn.comp_continuous
        (by unfold circlePoint; fun_prop) fun t => hstrip k t
      source' := by simp
      target' := by simp [circlePoint] }
  let v : ℤ × ℤ → FundamentalGroup ↥(L \ γ) x := fun k => g (gridPoint k) (gridPoint (k + (1, 0))) *
    g (gridPoint (k + (1, 0))) (circlePoint k (1 / 8) 0)
  have hcirc : ∀ k, holX.toFun (circ k) = (v k)⁻¹ * hU.square holX k * v k := fun k =>
    toFun_circle (h := hU) (hol := holX) k (by norm_num) (by norm_num) (circ k) fun t => rfl
  have hre : ∀ θ : ℝ, (Circle.exp θ : ℂ).re = Real.cos θ := fun θ => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ∀ θ : ℝ, (Circle.exp θ : ℂ).im = Real.sin θ := fun θ => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hpos : ∀ t : ℝ, b (Circle.exp (2 * π * t), 1 / 2) = Ψ (circlePoint (0, 0) (1 / 8) t) := by
    intro t
    rw [hb.apply_pos _ _ (by norm_num)]
    congr 1
    rw [hre, him]
    refine Prod.ext ?_ ?_ <;>
      simp [squareCentre, cutData, circlePoint] <;> norm_num
  obtain ⟨ε, hε, hneg'⟩ := hb.apply_neg
  have hneg : ∀ t : ℝ, b (Circle.exp (2 * π * t), -(1 / 2)) =
      Ψ (circlePoint (1, 0) (1 / 8) (ε * t)) := by
    intro t
    rw [hneg' _ _ (by norm_num)]
    congr 1
    rw [hre, him]
    rcases hε with rfl | rfl <;> refine Prod.ext ?_ ?_ <;>
      simp [squareCentre, cutData, circlePoint] <;> norm_num
  -- the band in the side
  have hbA : ∀ p : Circle × ℝ, |p.2| < 1 → b p ∈ L := fun p hp => by
    obtain ⟨O, -, he⟩ := hb.isOpen_image _ subset_rfl
      (isOpen_lt (by fun_prop) continuous_const)
    exact (he ▸ mem_image_of_mem b (show p ∈ {p : Circle × ℝ | |p.2| < 1} from hp)).2
  let bL : Circle × ℝ → L := fun p => if h : b p ∈ L then ⟨b p, h⟩ else ⟨x, x.2.1⟩
  have hbL : ∀ p : Circle × ℝ, |p.2| < 1 → (bL p : M) = b p := fun p hp => by simp [bL, hbA p hp]
  have hbLc : ContinuousOn bL {p | |p.2| < 1} := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
    exact (continuousOn_iff_continuous_domRestrict.1 hb.continuousOn).congr
      fun p => (hbL p p.2).symm
  set incA : C(L, A) := ContinuousMap.inclusion hA.subset with hincA
  have hδc : Continuous fun t : I => bL (1, (1 - (t : ℝ)) * (1 / 2) + t * (-(1 / 2))) :=
    hbLc.comp_continuous (by fun_prop) fun t => by
      show |(1 - (t : ℝ)) * (1 / 2) + t * (-(1 / 2))| < 1
      rw [abs_lt]
      constructor <;> linarith [t.2.1, t.2.2]
  let δ : Path (bL (1, 1 / 2)) (bL (1, -(1 / 2))) :=
    { toFun := fun t => bL (1, (1 - t) * (1 / 2) + t * (-(1 / 2)))
      continuous_toFun := hδc
      source' := by simp
      target' := by simp }
  set D := holA.toFun (δ.map incA.continuous) with hD
  set p₀ := φ s₀ with hp₀
  set S := φ (v (0, 0)) * D * (φ (h₁ * v (1, 0)))⁻¹ with hS
  -- across the band
  have hcross : p₀ * S = S * p₀⁻¹ ∨ p₀ * S = S * p₀ := by
    let bA : Circle × ℝ → A := fun p => incA (bL p)
    have hval : ∀ (s : ℝ), |s| < 1 → ∀ k (f : ℝ → ℝ),
        (∀ t : ℝ, b (Circle.exp (2 * π * t), s) = Ψ (circlePoint k (1 / 8) (f t))) →
        ∀ t : ℝ, bA (Circle.exp (2 * π * t), s) = ι (Ψx (circlePoint k (1 / 8) (f t))) := by
      intro s hs k f h t
      refine Subtype.ext ?_
      show (bL _ : M) = (Ψx _ : M)
      rw [hbL _ hs, hΨx _ (hstrip k _), h]
    have hh : (|(1 / 2 : ℝ)| < 1) ∧ |(-(1 / 2) : ℝ)| < 1 := by norm_num
    have e0 := hval (1 / 2) hh.1 (0, 0) id hpos
    have e1 := hval (-(1 / 2)) hh.2 (1, 0) (ε * ·) hneg
    have main : ∀ (γ₁ : Path (ι (Ψx (circlePoint (1, 0) (1 / 8) 0)))
        (ι (Ψx (circlePoint (1, 0) (1 / 8) 0)))),
        (∀ t : I, γ₁ t = ι (Ψx (circlePoint (1, 0) (1 / 8) (ε * t)))) →
        holA.toFun ((circ (0, 0)).map ι.continuous) * D = D * holA.toFun γ₁ := by
      intro γ₁ hγ₁
      have s1 : bA (1, 1 / 2) = ι (Ψx (circlePoint (0, 0) (1 / 8) 0)) := by
        simpa using e0 0
      have s2 : bA (1, -(1 / 2)) = ι (Ψx (circlePoint (1, 0) (1 / 8) 0)) := by
        simpa using e1 0
      have := toFun_band holA bA (incA.continuous.comp_continuousOn hbLc) hh.1 hh.2
        ((circ (0, 0)).map ι.continuous) γ₁ ((δ.map incA.continuous).cast s1.symm s2.symm)
        (fun t => e0 t) (fun t => (e1 t).trans (hγ₁ t).symm) fun t => rfl
      rwa [show holA.toFun ((δ.map incA.continuous).cast s1.symm s2.symm) = D from
        holA.toFun_congr _ _ fun t => rfl] at this
    have hT₁ : φ (h₁ * hU.square holX (1, 0) * h₁⁻¹) = p₀⁻¹ := by
      have key : ∀ d a u, φ u = 1 → φ (u * a * u⁻¹ * d⁻¹) = (φ (d * a⁻¹))⁻¹ := fun d a u hu => by
        simp only [map_mul, map_inv, hu]
        group
      rw [hsq₁', hp₀, hsq₀']
      exact key _ _ _ hφb
    have hsq : φ (hU.square holX (1, 0)) = (φ h₁)⁻¹ * p₀⁻¹ * φ h₁ := by
      rw [← hT₁, map_mul, map_mul, map_inv]
      group
    rcases hε with rfl | rfl
    · left
      have := main ((circ (1, 0)).map ι.continuous) fun t => by simp [circ]
      rw [← hmap, ← hmap, hcirc, hcirc] at this
      simp only [map_mul, map_inv, hsq] at this
      rw [hS, map_mul φ h₁]
      calc p₀ * (φ (v (0, 0)) * D * (φ h₁ * φ (v (1, 0)))⁻¹)
          = φ (v (0, 0)) * ((φ (v (0, 0)))⁻¹ * φ s₀ * φ (v (0, 0)) * D) *
              (φ h₁ * φ (v (1, 0)))⁻¹ := by rw [hp₀]; group
        _ = _ := by rw [hs₀] at *; rw [this]; group
    · right
      have := main ((circ (1, 0)).symm.map ι.continuous) fun t => by
        simp only [Path.map_coe, comp_apply, Path.symm_apply, circ]
        show ι (Ψx (circlePoint (1, 0) (1 / 8) (σ t))) = _
        congr 2
        simp only [circlePoint, unitInterval.coe_symm_eq]
        rw [show 2 * π * (1 - (t : ℝ)) = -(2 * π * t) + 2 * π by ring, Real.cos_add_two_pi,
          Real.sin_add_two_pi]
        ring_nf
      rw [← hmap, ← hmap, hcirc, PathTransport.toFun_symm, hcirc] at this
      simp only [map_mul, map_inv, hsq] at this
      rw [hS, map_mul φ h₁]
      calc p₀ * (φ (v (0, 0)) * D * (φ h₁ * φ (v (1, 0)))⁻¹)
          = φ (v (0, 0)) * ((φ (v (0, 0)))⁻¹ * φ s₀ * φ (v (0, 0)) * D) *
              (φ h₁ * φ (v (1, 0)))⁻¹ := by rw [hp₀]; group
        _ = _ := by rw [hs₀] at *; rw [this]; group
  -- the new generators
  set β := b₀⁻¹ with hβ
  set P := b₀⁻¹ * s₀⁻¹ * b₀ with hP
  have hφP : φ P = p₀⁻¹ := by
    rw [hP, hp₀, map_mul, map_mul, map_inv, map_inv, hφb]
    group
  -- the pushoff
  have hcen : FundamentalGroup.map jc x P ∈ Subgroup.center _ ∧
      ¬IsOfFinOrder (FundamentalGroup.map jc x P) := by
    set y := Ψx (circlePoint (0, 0) (1 / 8) 0) with hy
    obtain ⟨hc, hfin⟩ := hcentral b hb.isBandOf (jc y) ((circ (0, 0)).map jc.continuous) fun t => by
      show (Ψx _ : M) = _
      rw [hΨx _ (hstrip _ _), hpos]
    set z := FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((circ (0, 0)).map jc.continuous))
    set e := FundamentalGroup.fundamentalGroupMulEquivOfPath ((τ y).map jc.continuous).symm
    have hcirc' : FundamentalGroup.map jc x (holX.toFun (circ (0, 0))) = (e z)⁻¹ := by
      rw [hholX, PathTransport.ofTethers_apply, map_inv,
        FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, Path.symm_symm]
      congr 1
      show Path.Homotopic.Quotient.mk ((((τ y).trans (circ (0, 0))).trans (τ y).symm).map
        jc.continuous) = _
      simp only [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.trans_assoc]
      rfl
    have hez : e z ∈ Subgroup.center _ := by
      rw [Subgroup.mem_center_iff] at hc ⊢
      intro w
      obtain ⟨w, rfl⟩ := e.surjective w
      rw [← map_mul, hc, map_mul]
    have hPz : ∃ w, FundamentalGroup.map jc x P = w * e z * w⁻¹ := by
      refine ⟨FundamentalGroup.map jc x (b₀⁻¹ * v (0, 0)), ?_⟩
      have : s₀ = v (0, 0) * holX.toFun (circ (0, 0)) * (v (0, 0))⁻¹ := by rw [hcirc, hs₀]; group
      rw [hP, this]
      simp only [map_mul, map_inv, hcirc']
      group
    obtain ⟨w, hw⟩ := hPz
    rw [hw, Subgroup.mem_center_iff.1 hez w, mul_inv_cancel_right]
    exact ⟨hez, fun hf => hfin ((isOfFinOrder_iff_pow_eq_one.2 <| by
      obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
      exact ⟨n, hn, e.injective (by rw [map_pow, h1, map_one])⟩))⟩
  have hp₀1 : p₀ ≠ 1 := fun h1 => hcen.2 (by
    rw [show FundamentalGroup.map jc x P = 1 from hA.ker_le x (show φ P = 1 by rw [hφP, h1, inv_one])]
    exact IsOfFinOrder.one)
  have hcommS : Commute S (φ P) := by
    obtain ⟨e⟩ := hA.free (ι x)
    rcases hcross with h | h
    · exact absurd (eq_one_of_conj_eq_inv e h) hp₀1
    · rw [hφP]
      exact (show Commute S p₀ from h.symm).inv_right
  -- the side is generated
  have hgenA : Subgroup.closure {φ a₀, φ P, S} = ⊤ := by
    set H := Subgroup.closure ({φ a₀, φ P, S} : Set (FundamentalGroup A (ι x))) with hH
    have hpH : p₀ ∈ H := by
      have : φ P ∈ H := Subgroup.subset_closure (by simp)
      rw [hφP] at this
      simpa using inv_mem this
    have hφH : ∀ w, φ w ∈ H := fun w => by
      have : Subgroup.closure {a₀, b₀, d₀} ≤ H.comap φ := (Subgroup.closure_le _).2 (by
        rintro u (rfl | rfl | rfl)
        · exact Subgroup.subset_closure (by simp)
        · show φ b₀ ∈ H
          rw [hφb]
          exact one_mem H
        · show φ d₀ ∈ H
          rw [show d₀ = s₀ * a₀ by rw [hsq₀']; group, map_mul]
          exact mul_mem hpH (Subgroup.subset_closure (by simp)))
      exact this (hgen ▸ Subgroup.mem_top w)
    have hDH : D ∈ H := by
      have : D = (φ (v (0, 0)))⁻¹ * S * φ (h₁ * v (1, 0)) := by rw [hS]; group
      rw [this]
      exact mul_mem (mul_mem (inv_mem (hφH _)) (Subgroup.subset_closure (by simp))) (hφH _)
    rw [eq_top_iff]
    intro w _
    let xL : L := ⟨x, x.2.1⟩
    obtain ⟨w', rfl⟩ := hA.surjective xL w
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective w'
    have hmid : (range fun u => bL (u, (0 : ℝ))) = {y : L | (y : M) ∈ γ} := by
      ext y
      constructor
      · rintro ⟨u, rfl⟩
        show (bL _ : M) ∈ γ
        rw [hbL _ (by norm_num), ← hb.range_middle]
        exact mem_range_self u
      · intro hy
        obtain ⟨u, hu⟩ := hb.range_middle.symm ▸ (hy : (y : M) ∈ γ)
        exact ⟨u, Subtype.ext (by rw [hbL _ (by norm_num)]; exact hu)⟩
    have hγc : IsClosed γ := by
      rw [← hb.range_middle]
      exact (isCompact_range (hb.continuousOn.comp_continuous (by fun_prop)
        fun u => by simp)).isClosed
    have hoff : ∀ (y z : L) (r : Path y z), (∀ t, r t ∉ range fun u => bL (u, (0 : ℝ))) →
        (holA.comap incA).toFun r ∈ H := by
      intro y z r hr
      rw [hmid] at hr
      let r' : Path (⟨y, y.2, r.source ▸ hr 0⟩ : ↥(L \ γ)) ⟨z, z.2, r.target ▸ hr 1⟩ :=
        { toFun := fun t => ⟨r t, (r t).2, hr t⟩
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp }
      have := hφH (holX.toFun r')
      rw [hmap] at this
      show holA.toFun (r.map incA.continuous) ∈ H
      exact (holA.toFun_congr (r'.map ι.continuous) (r.map incA.continuous)
        fun t => rfl) ▸ this
    have key : holA.toFun (p.map incA.continuous) ∈ H := by
      refine toFun_mem_of_band (holA.comap incA) H bL hbLc ?_ ?_
        (hmid ▸ hγc.preimage continuous_subtype_val) hoff δ (fun t => rfl) hDH ?_ ?_ p
      · intro u hu u' hu' huu
        refine hb.injOn hu hu' ?_
        rw [← hbL u hu, ← hbL u' hu', huu]
      · intro U hU hUo
        obtain ⟨O, hO, he⟩ := hb.isOpen_image U hU hUo
        convert hO.preimage continuous_subtype_val using 1
        ext y
        constructor
        · rintro ⟨u, hu, rfl⟩
          rw [mem_preimage, hbL u (hU hu)]
          exact (he ▸ mem_image_of_mem b hu).1
        · intro hy
          obtain ⟨u, hu, huy⟩ := he.symm ▸ (show (y : M) ∈ O ∩ L from ⟨hy, y.2⟩)
          exact ⟨u, hu, Subtype.ext (by rw [hbL u (hU hu), huy])⟩
      · rw [hmid]; exact x.2.2
      · rw [hmid]; exact x.2.2
    set T := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (τA (ι x))) with hT
    have hTH : T ∈ H := by
      have := hφH (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (τ x)))
      convert this using 1
      show Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
      congr 1
      refine Path.ext (funext fun t => ?_)
      simp only [τA]
      rw [dif_pos (show ((ι x : A) : M) ∈ L \ γ from x.2)]
      rfl
    have hfin : FundamentalGroup.map incA xL (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk p)) = T * (holA.toFun (p.map incA.continuous))⁻¹ * T⁻¹ := by
      rw [hholA, PathTransport.ofTethers_apply, inv_inv]
      have : ∀ P' : FundamentalGroup A (ι x), FundamentalGroup.fromPath
          (((Path.Homotopic.Quotient.mk (τA (ι x))).trans P').trans
            (Path.Homotopic.Quotient.mk (τA (ι x))).symm) = T⁻¹ * (P' * T) := fun P' => rfl
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm]
      erw [this]
      show _ = T * (T⁻¹ * ((show FundamentalGroup A (ι x) from
        FundamentalGroup.map incA xL
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) * T)) * T⁻¹
      rw [mul_inv_cancel_left, mul_inv_cancel_right]
    show FundamentalGroup.map incA xL _ ∈ H
    rw [hfin]
    exact mul_mem (mul_mem hTH (inv_mem key)) (inv_mem hTH)
  refine ⟨a₀, β, P, b₀⁻¹ * (h₁ * hU.square holX (1, 0) * h₁⁻¹) * b₀,
    ⟨?_, ?_, by rw [hβ, map_inv, hφb, inv_one], S, hcommS, hgenA⟩, hcen.2, hcen.1, fun G _ ρ hρ => ?_⟩
  · rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro u (rfl | rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · simpa [hβ] using inv_mem (Subgroup.subset_closure
        (show β ∈ ({a₀, β, P, b₀⁻¹ * (h₁ * hU.square holX (1, 0) * h₁⁻¹) * b₀} : Set _) by simp))
    · rw [show d₀ = β⁻¹ * P⁻¹ * β * a₀ by rw [hβ, hP, hsq₀']; group]
      refine mul_mem (mul_mem (mul_mem (inv_mem ?_) (inv_mem ?_)) ?_) ?_ <;>
        exact Subgroup.subset_closure (by simp)
  · rw [hsq₁', hP, hsq₀', hβ, commutatorElement_def]
    group
  · rw [hβ, map_inv, inv_eq_one, ← hbval, hholX, PathTransport.ofTethers_apply, map_inv,
      inv_eq_one, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
    exact hρ o (τ o) qc hqc

/-- **Killing the circles of two discs leaves a commutative group.** -/
theorem isCommutativeOff_of_sides [T2Space M] {L γ A A' c c' : Set M}
    (hA : IsFreeSide L γ A) (hA' : IsFreeSide L γ A') (hcentral : HasCentralPushoff L γ)
    (hcut : ∃ Ψ b, UnrolledPosition L (L \ γ) c cutData Ψ ∧ IsCuffBand L γ cutData Ψ b)
    (hcut' : ∃ Ψ b, UnrolledPosition L (L \ γ) c' cutData Ψ ∧ IsCuffBand L γ cutData Ψ b)
    (hnull : ∀ (y : A) (q : Path y y), (∀ t, (q t : M) ∈ c) → q.Homotopic (Path.refl y))
    (hnull' : ∀ (y : A') (q : Path y y), (∀ t, (q t : M) ∈ c') → q.Homotopic (Path.refl y))
    (hkampen : ∀ (x : ↥(L \ γ)) (G : Type) [Group G]
      (ψ : FundamentalGroup A (ContinuousMap.inclusion (sdiff_subset.trans hA.subset) x) →* G)
      (ψ' : FundamentalGroup A' (ContinuousMap.inclusion (sdiff_subset.trans hA'.subset) x) →* G),
      ψ.comp (FundamentalGroup.map (ContinuousMap.inclusion (sdiff_subset.trans hA.subset)) x) =
        ψ'.comp
          (FundamentalGroup.map (ContinuousMap.inclusion (sdiff_subset.trans hA'.subset)) x) →
      (FundamentalGroup.map (ContinuousMap.inclusion (fun _ hy => hy.2 : L \ γ ⊆ γᶜ)) x).ker ≤
        (ψ.comp
          (FundamentalGroup.map (ContinuousMap.inclusion (sdiff_subset.trans hA.subset)) x)).ker) :
    IsCommutativeOff (L \ γ) c c' := by
  intro x G _ ρ hρ hρ' g g'
  obtain ⟨Ψ, b, hΨ, hb⟩ := hcut
  obtain ⟨Ψ', b', hΨ', hb'⟩ := hcut'
  obtain ⟨α, β, p, q, h, hfin, -, hk⟩ := exists_isSideGroup hA hΨ hb hcentral hnull x
  obtain ⟨α', β', p', q', h', hfin', hc', hk'⟩ :=
    exists_isSideGroup hA' hΨ' hb' hcentral hnull' x
  obtain ⟨e⟩ := hA.free (ContinuousMap.inclusion (sdiff_subset.trans hA.subset) x)
  obtain ⟨e'⟩ := hA'.free (ContinuousMap.inclusion (sdiff_subset.trans hA'.subset) x)
  exact commute_of_sides h e h' e' _ (hA.ker_le x) (hA'.ker_le x) hfin hfin' hc'
    (hkampen x) ρ (hk G ρ hρ) (hk' G ρ hρ') g g'

end Manifold3.SeifertIsotopy

end
