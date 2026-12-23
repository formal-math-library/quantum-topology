import Canon.Lemmas.Manifold3.SeifertFibred.Index
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred
import Canon.Lemmas.Topology.AnnulusCore

/-!
# Sections outside tubes and sections off the centres

Let `V₀, …, V_r` be positive, disjoint fibred solid tori of a Seifert fibration of a closed
oriented 3-manifold, with centres over the points `b₀, …, b_r` of the space of fibres.  A section
outside the open tubes is carried radially into each tube and becomes a section off the `b_i`;
conversely the image of a section off the `b_i` over the outside is a section outside the tubes.
The integer read on the `i`-th boundary torus is minus the index at `b_i`.

* `Manifold3.SeifertFibration.exists_isSectionOn_of_isSectionOff`: from outside the tubes to off
  the centres.
* `Manifold3.SeifertFibration.exists_isSectionOff_of_isSectionOn`: the converse.
-/

open Set Filter Topology Metric
open scoped Manifold
open Jordan (dir)

namespace Manifold3

/-- A map out of the image of a compact space is continuous when its pullback is. -/
theorem continuousOn_range_of_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [T2Space Y] {π : X → Y} {f : Y → Z} (hπ : Continuous π)
    (h : Continuous (f ∘ π)) : ContinuousOn f (range π) := by
  have hc : Continuous (rangeFactorization π) := hπ.subtype_mk _
  rw [continuousOn_iff_continuous_domRestrict]
  exact (hc.isClosedMap.isQuotientMap hc rangeFactorization_surjective).continuous_iff.2 h

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

namespace SeifertFibration.FibredTube

variable (V : S.FibredTube)

/-- Two points of a fibred solid torus lie on one fibre when they have one projection. -/
theorem rel_toFun_iff_tubeProj (x y : closedBall (0 : ℂ) 1 × Circle) :
    S.fibres (V.toFun x) (V.toFun y) ↔
      tubeProj V.p V.α ((x.1 : ℂ), x.2) = tubeProj V.p V.α ((y.1 : ℂ), y.2) := by
  rw [V.rel_toFun_iff, tubeProj_eq_iff V.isCoprime V.α_pos.ne']
  refine exists_congr fun θ => ?_
  simp [Prod.ext_iff, Subtype.ext_iff, tubeAct, solidTorusAct_fst, solidTorusAct_snd]

/-- The centre lies over the origin. -/
theorem tubeProj_centre : tubeProj V.p V.α ((0 : ℂ), (1 : Circle)) = 0 :=
  (tubeProj_eq_zero_iff V.α_pos.ne').2 rfl

/-- A point of a fibred solid torus off the fibre of the centre has nonzero projection. -/
theorem tubeProj_ne_zero_of_fibreMk_ne {x : closedBall (0 : ℂ) 1 × Circle}
    (h : S.fibreMk (V.toFun x) ≠ S.fibreMk V.centre) :
    tubeProj V.p V.α ((x.1 : ℂ), x.2) ≠ 0 := fun h0 =>
  h (S.fibreMk_eq_iff.2 ((V.rel_toFun_iff_tubeProj x _).2 (h0.trans V.tubeProj_centre.symm)))

/-- A point of a fibred solid torus is in its open part when it is in the open disc. -/
theorem toFun_mem_openPart_iff {x : closedBall (0 : ℂ) 1 × Circle} :
    V.toFun x ∈ V.openPart ↔ ‖(x.1 : ℂ)‖ < 1 :=
  V.isClosedEmbedding.injective.mem_set_image

/-- The open part is a union of fibres. -/
theorem mem_openPart_of_rel {x y : M} (hx : x ∈ V.openPart) (h : S.fibres x y) :
    y ∈ V.openPart := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := V.mem_range_of_rel _ y h (mem_range_self _)
  obtain ⟨θ, rfl⟩ := (V.rel_toFun_iff _ _).1 h
  refine V.toFun_mem_openPart_iff.2 ?_
  rw [solidTorusAct_fst, norm_mul, Circle.norm_coe, one_mul]
  exact ha

/-- A continuous extension of the parametrisation to the open solid torus. -/
theorem exists_extension :
    ∃ ψ : ℂ × Circle → M, Continuous ψ ∧ ∀ x, ψ ((x.1 : ℂ), x.2) = V.toFun x := by
  have hpos : ∀ z : ℂ, 0 < max 1 ‖z‖ := fun z => zero_lt_one.trans_le (le_max_left _ _)
  have hmem : ∀ z : ℂ, (((max 1 ‖z‖)⁻¹ : ℝ) : ℂ) * z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (hpos z)), inv_mul_le_iff₀ (hpos z), mul_one]
    exact le_max_right _ _
  refine ⟨fun a => V.toFun (⟨_, hmem a.1⟩, a.2), V.isClosedEmbedding.continuous.comp
    ((Continuous.subtype_mk ((Complex.continuous_ofReal.comp ?_).mul continuous_fst) _).prodMk
      continuous_snd), fun x => congrArg V.toFun (Prod.ext (Subtype.ext ?_) rfl)⟩
  · exact (continuous_const.max continuous_fst.norm).inv₀ fun a => (hpos a.1).ne'
  · simp [max_eq_left (mem_closedBall_zero_iff.1 x.1.2)]

/-- The coordinate of the space of fibres on the image of a fibred solid torus. -/
theorem exists_proj : ∃ P : Quotient S.fibres → ℂ,
    ContinuousOn P (range fun x => S.fibreMk (V.toFun x)) ∧
      ∀ x, P (S.fibreMk (V.toFun x)) = tubeProj V.p V.α ((x.1 : ℂ), x.2) := by
  classical
  have := S.t2Space_fibreSpace
  let P : Quotient S.fibres → ℂ := fun b =>
    if h : ∃ x, S.fibreMk (V.toFun x) = b then tubeProj V.p V.α ((h.choose.1 : ℂ), h.choose.2)
    else 0
  have hP : ∀ x, P (S.fibreMk (V.toFun x)) = tubeProj V.p V.α ((x.1 : ℂ), x.2) := fun x => by
    have h : ∃ y, S.fibreMk (V.toFun y) = S.fibreMk (V.toFun x) := ⟨x, rfl⟩
    simp only [P, dif_pos h]
    exact (V.rel_toFun_iff_tubeProj _ _).1 (S.fibreMk_eq_iff.1 h.choose_spec)
  refine ⟨P, continuousOn_range_of_comp (S.continuous_fibreMk.comp V.isClosedEmbedding.continuous)
    ((continuous_tubeProj (p := V.p) (q := V.α)).comp ((continuous_subtype_val.comp
      continuous_fst).prodMk continuous_snd) |>.congr fun x => (hP x).symm), hP⟩

/-- A curve in a fibred solid torus over the identity of the punctured disc, followed by a
section, gives its index at the centre. -/
theorem hasIndex_of_curve [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} (hV : V.IsPositive o) {ψ : ℂ × Circle → M}
    (hψ : ∀ x, ψ ((x.1 : ℂ), x.2) = V.toFun x) {s : Quotient S.fibres → M}
    {G : ℂ → ℂ × Circle} (hG : ContinuousOn G (closedBall 0 1 \ {0}))
    (hGv : ∀ v ∈ closedBall (0 : ℂ) 1 \ {0}, tubeProj V.p V.α (G v) = v)
    (hs : ∀ v ∈ closedBall (0 : ℂ) 1 \ {0}, s (S.fibreMk (ψ (G v))) = ψ (G v)) :
    S.HasIndex o s (S.fibreMk V.centre) (Circle.winding (fun v => (G v).2) 0 1) := by
  obtain ⟨j, hj, hjφ, -⟩ := V.isTube_openTube.exists_chart
  have hj0 : j 0 = S.fibreMk V.centre := by
    rw [← V.openTube_zero_one, ← hjφ, V.tubeProj_centre]
  have hq := V.α_pos.ne'
  let ρ : ℂ → ℝ := fun u => ‖u‖ ^ (V.α : ℝ)⁻¹
  let τ : ℂ → ℝ := fun u => √(1 + ρ u ^ 2)
  let T : ℂ → ℂ := fun u => (((τ u)⁻¹ ^ V.α : ℝ) : ℂ) * u
  have hρ : Continuous ρ := continuous_norm.rpow_const fun _ => Or.inr (by positivity)
  have hτ : Continuous τ := (continuous_const.add (hρ.pow 2)).sqrt
  have hτ1 : ∀ u, 1 ≤ τ u := fun u => Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
  have hτ0 : ∀ u, 0 < τ u := fun u => zero_lt_one.trans_le (hτ1 u)
  have hT : Continuous T :=
    (Complex.continuous_ofReal.comp ((hτ.inv₀ fun u => (hτ0 u).ne').pow _)).mul continuous_id
  have hTn : ∀ u, ‖T u‖ = (τ u)⁻¹ ^ V.α * ‖u‖ := fun u => by
    simp only [T, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pow_pos (inv_pos.2 (hτ0 u)) V.α)]
  have hTD : ∀ u ∈ closedBall (0 : ℂ) 1 \ {0}, T u ∈ closedBall (0 : ℂ) 1 \ {0} := fun u hu => by
    refine ⟨mem_closedBall_zero_iff.2 ?_,
      mul_ne_zero (Complex.ofReal_ne_zero.2 (pow_ne_zero _ (inv_ne_zero (hτ0 u).ne'))) hu.2⟩
    rw [hTn]
    exact mul_le_one₀ (pow_le_one₀ (inv_pos.2 (hτ0 u)).le (inv_le_one_of_one_le₀ (hτ1 u)))
      (norm_nonneg _) (mem_closedBall_zero_iff.1 hu.1)
  let c : ℂ → ℂ × Circle := fun u => ((τ u : ℂ) * (G (T u)).1, (G (T u)).2)
  have hG' : ContinuousOn (fun u => G (T u)) (closedBall 0 1 \ {0}) :=
    hG.comp hT.continuousOn hTD
  refine ⟨V.p, V.α, V.openTube, j, 1, c, ⟨V.isTube_openTube, hj, hjφ⟩,
    V.isPositiveAt_openTube_iff.2 hV, hj0, one_pos,
    (((Complex.continuous_ofReal.comp hτ).continuousOn.mul hG'.fst).prodMk hG'.snd),
    fun u hu => ?_, ?_⟩
  · have hproj : tubeProj V.p V.α (c u) = u := by
      have e := hGv _ (hTD u hu)
      simp only [tubeProj, c, mul_pow] at e ⊢
      rw [mul_assoc, e, ← Complex.ofReal_pow, ← mul_assoc, ← Complex.ofReal_mul, ← mul_pow,
        mul_inv_cancel₀ (hτ0 u).ne', one_pow, Complex.ofReal_one, one_mul]
    have hn : ‖(c u).1‖ = ρ u := by
      refine (pow_left_inj₀ (norm_nonneg _) (by positivity) hq).1 ?_
      rw [← norm_tubeProj (p := V.p), hproj, Real.rpow_inv_natCast_pow (norm_nonneg _) hq]
    have hd : discMap 0 1 (c u).1 = (G (T u)).1 := by
      simp only [discMap, hn, zero_add, one_mul]
      simp only [c]
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hτ0 u).ne', Complex.ofReal_one,
        one_mul]
    have hopen : V.openTube (c u) = ψ (G (T u)) := by
      rw [openTube, ← hψ]
      exact congrArg ψ (Prod.ext hd rfl)
    refine ⟨hproj, ?_⟩
    conv_rhs => rw [← hproj]
    rw [hjφ, hopen, hs _ (hTD u hu)]
  · have hr : ∀ z : Circle, T ((z : Circle) : ℂ) = (((√2)⁻¹ ^ V.α : ℝ) : ℂ) * z := fun z => by
      simp only [T, τ, ρ, Circle.norm_coe, Real.one_rpow, one_pow, one_add_one_eq_two]
    have hr0 : 0 < (√2)⁻¹ ^ V.α := by positivity
    have hr1 : (√2)⁻¹ ^ V.α ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two))
    have hsph : ∀ {t : ℝ}, 0 < t → t ≤ 1 → sphere (0 : ℂ) t ⊆ closedBall 0 1 \ {0} :=
      fun ht ht1 v hv => ⟨closedBall_subset_closedBall ht1 (sphere_subset_closedBall hv),
        ne_of_mem_sphere hv ht.ne'⟩
    rw [← Circle.winding_eq_of_continuousOn_annulus hr0.le hr1 (hG.snd.mono fun v hv =>
        ⟨hv.1, fun h0 => hv.2 (mem_singleton_iff.1 h0 ▸ mem_ball_self hr0)⟩),
      Circle.winding_eq_degree hr0.le (hG.snd.mono (hsph hr0 hr1)),
      Circle.winding_eq_degree zero_le_one (g := fun u => (c u).2)
        (hG'.snd.mono (hsph one_pos le_rfl))]
    congr 1
    ext1 z
    simp [c, hr]

/-- A boundary curve gives a curve over the identity whose circle coordinate has minus the integer
as degree. -/
theorem exists_curve_of_hasBoundaryPair {σ : Set M} {β : ℤ} (h : V.HasBoundaryPair σ β)
    (hσ : ∀ x : Circle × Circle, ∃! y, y ∈ σ ∧ S.fibres (V.boundaryPoint x) y) :
    ∃ γ : C(Circle, Circle × Circle), Circle.degree (ContinuousMap.snd.comp γ) = -β ∧
      (∀ u, (γ u).1 ^ (V.α : ℤ) * (γ u).2 ^ (-V.p) = u) ∧ ∀ u, V.boundaryPoint (γ u) ∈ σ := by
  obtain ⟨c, a, d, hinj, hrange, hhom, hdet, -, h3⟩ := h
  have hc : ∀ t, V.boundaryPoint (c t) ∈ σ := fun t => (hrange.subset ⟨t, rfl⟩).1
  have hdβ : d = -β := mul_left_cancel₀ (Int.natCast_ne_zero.2 V.α_pos.ne') (by linarith)
  have e1 := Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl ContinuousMap.fst).comp
    hhom)
  have e2 := Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl ContinuousMap.snd).comp
    hhom)
  have e3 := Circle.degree_zpow_mul_zpow (ContinuousMap.fst.comp c) (ContinuousMap.snd.comp c)
    (V.α : ℤ) (-V.p)
  rw [e1, e2] at e3
  have ea : Circle.degree (ContinuousMap.fst.comp
      (⟨fun t => (t ^ a, t ^ d), by fun_prop⟩ : C(Circle, Circle × Circle))) = a :=
    Circle.degree_zpow a
  have ed : Circle.degree (ContinuousMap.snd.comp
      (⟨fun t => (t ^ a, t ^ d), by fun_prop⟩ : C(Circle, Circle × Circle))) = d :=
    Circle.degree_zpow d
  rw [ea, ed] at e3
  let g : C(Circle, Circle) := ⟨fun t => (c t).1 ^ (V.α : ℤ) * (c t).2 ^ (-V.p),
    ((continuous_zpow _).comp (continuous_fst.comp c.continuous)).mul
      ((continuous_zpow _).comp (continuous_snd.comp c.continuous))⟩
  have hg : Circle.degree g = 1 := e3.trans (by linear_combination hdet)
  have hcoe : ∀ x : Circle × Circle, tubeProj V.p V.α ((x.1 : ℂ), x.2) =
      ((x.1 ^ (V.α : ℤ) * x.2 ^ (-V.p) : Circle) : ℂ) := fun x => by
    simp [tubeProj, zpow_natCast]
  have hinjg : Function.Injective g := fun t t' htt => by
    refine hinj ?_
    have hrel : S.fibres (V.boundaryPoint (c t)) (V.boundaryPoint (c t')) :=
      (V.rel_toFun_iff_tubeProj _ _).2 ((hcoe _).trans
        ((congrArg (fun u : Circle => (u : ℂ)) htt).trans (hcoe _).symm))
    have e := (hσ (c t)).unique ⟨hc t, S.fibres.refl _⟩ ⟨hc t', hrel⟩
    obtain ⟨e', e''⟩ := Prod.ext_iff.1 (V.isClosedEmbedding.injective e)
    exact Prod.ext (Circle.coe_injective (congrArg Subtype.val e' :)) e''
  have hsurj : Function.Surjective g := fun u => by
    obtain ⟨x, y, hxy⟩ := id V.isCoprime
    obtain ⟨z, ⟨hz, hrel⟩, -⟩ := hσ (u ^ y, u ^ (-x))
    obtain ⟨b, rfl⟩ := V.mem_range_of_rel _ z hrel (mem_range_self _)
    have hp := (V.rel_toFun_iff_tubeProj _ b).1 hrel
    have hb : ‖(b.1 : ℂ)‖ = 1 := by
      refine (pow_left_inj₀ (norm_nonneg _) zero_le_one V.α_pos.ne').1 ?_
      rw [← norm_tubeProj (p := V.p) (q := V.α) ((b.1 : ℂ), b.2), ← hp, hcoe, Circle.norm_coe,
        one_pow]
    obtain ⟨t, ht⟩ := hrange.superset ⟨hz, (⟨(b.1 : ℂ), mem_sphere_zero_iff_norm.2 hb⟩, b.2), rfl⟩
    refine ⟨t, Circle.coe_injective ?_⟩
    rw [← V.isClosedEmbedding.injective ht] at hp
    rw [hcoe, hcoe] at hp
    change (((c t).1 ^ (V.α : ℤ) * (c t).2 ^ (-V.p) : Circle) : ℂ) = u
    rw [← hp, ← zpow_mul, ← zpow_mul, ← zpow_add,
      show y * (V.α : ℤ) + -x * -V.p = 1 by linear_combination hxy, zpow_one]
  let e := g.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinjg, hsurj⟩)
  refine ⟨c.comp ⟨e.symm, e.symm.continuous⟩, ?_, fun u => e.apply_symm_apply u, fun u => hc _⟩
  have hcomp : ((ContinuousMap.snd.comp (c.comp ⟨e.symm, e.symm.continuous⟩)).comp g) =
      ContinuousMap.snd.comp c := by
    ext1 t
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    exact congrArg (fun z => (c z).2) (e.symm_apply_apply t)
  have hdeg := congrArg Circle.degree hcomp
  rwa [Circle.degree_comp, hg, mul_one, e2, ed, hdβ] at hdeg

end SeifertFibration.FibredTube

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- A section outside positive disjoint tubes gives a section off their centres, whose index at
each centre is minus the integer read on the boundary torus. -/
theorem SeifertFibration.exists_isSectionOn_of_isSectionOff [CompactSpace M] {r : ℕ}
    {V : Fin (r + 1) → S.FibredTube}
    (hdisj : Pairwise fun i j => Disjoint (range (V i).toFun) (range (V j).toFun))
    (hpos : ∀ i, (V i).IsPositive o) {σ : Set M} {β : Fin (r + 1) → ℤ}
    (hσ : S.IsSectionOff V σ) (hβ : ∀ i, (V i).HasBoundaryPair σ (β i)) :
    ∃ s, S.IsSectionOn univ (range fun i => S.fibreMk (V i).centre) s ∧
      ∀ i, S.HasIndex o s (S.fibreMk (V i).centre) (-β i) := by
  classical
  have := S.t2Space_fibreSpace
  obtain ⟨hcl, hout, huniq⟩ := hσ
  have hone : ∀ {i k} {x}, x ∈ range (V i).toFun → x ∈ range (V k).toFun → i = k :=
    fun hi hk => by_contra fun hne => disjoint_left.1 (hdisj hne) hi hk
  have hbd : ∀ i x, (V i).boundaryPoint x ∈ (⋃ k, (V k).openPart)ᶜ := fun i x hx => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain rfl := hone (mem_range_self _) (image_subset_range _ _ hk)
    exact ((V i).toFun_mem_openPart_iff.1 hk).ne (Circle.norm_coe x.1)
  choose γ hγβ hγid hγσ using fun i =>
    (V i).exists_curve_of_hasBoundaryPair (hβ i) fun x => huniq _ (hbd i x)
  choose ψ hψc hψ using fun i => (V i).exists_extension
  choose P hPc hP using fun i => (V i).exists_proj
  let G : Fin (r + 1) → ℂ → ℂ × Circle := fun i v =>
    (((‖v‖ ^ ((V i).α : ℝ)⁻¹ : ℝ) : ℂ) * (γ i (dir v)).1, (γ i (dir v)).2)
  have hGc : ∀ i, ContinuousOn (G i) {0}ᶜ := fun i =>
    (((Complex.continuous_ofReal.comp (continuous_norm.rpow_const fun _ =>
      Or.inr (by positivity))).continuousOn).mul ((continuous_subtype_val.comp
        (continuous_fst.comp (γ i).continuous)).comp_continuousOn Jordan.continuousOn_dir)).prodMk
      ((continuous_snd.comp (γ i).continuous).comp_continuousOn Jordan.continuousOn_dir)
  have hGv : ∀ i {v : ℂ}, v ≠ 0 → tubeProj (V i).p (V i).α (G i v) = v := fun i v hv => by
    rw [tubeProj, mul_pow, ← Complex.ofReal_pow,
      Real.rpow_inv_natCast_pow (norm_nonneg _) (V i).α_pos.ne', ← Circle.coe_pow, mul_assoc,
      ← Circle.coe_mul, ← zpow_natCast, hγid, Jordan.norm_mul_dir hv]
  have hGn : ∀ i {v : ℂ}, ‖v‖ ≤ 1 → ‖(G i v).1‖ ≤ 1 := fun i v hv => by
    simp only [G, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    exact Real.rpow_le_one (norm_nonneg _) hv (by positivity)
  let s : Quotient S.fibres → M := fun b =>
    if h : ∃ y ∈ σ, S.fibreMk y = b then h.choose
    else if h' : ∃ i, b ∈ range (fun x => S.fibreMk ((V i).toFun x))
      then ψ h'.choose (G h'.choose (P h'.choose b))
      else b.out
  have hsσ : ∀ y ∈ σ, s (S.fibreMk y) = y := fun y hy => by
    have h : ∃ z ∈ σ, S.fibreMk z = S.fibreMk y := ⟨y, hy, rfl⟩
    simp only [s, dif_pos h]
    exact (huniq y (hout hy)).unique
      ⟨h.choose_spec.1, S.fibreMk_eq_iff.1 h.choose_spec.2.symm⟩ ⟨hy, S.fibres.refl y⟩
  have hsV : ∀ i x, tubeProj (V i).p (V i).α ((x.1 : ℂ), x.2) ≠ 0 →
      s (S.fibreMk ((V i).toFun x)) = ψ i (G i (tubeProj (V i).p (V i).α ((x.1 : ℂ), x.2))) := by
    intro i x hx
    by_cases h : ∃ y ∈ σ, S.fibreMk y = S.fibreMk ((V i).toFun x)
    · obtain ⟨y, hy, hyx⟩ := h
      rw [← hyx, hsσ y hy]
      have hrel := S.fibreMk_eq_iff.1 hyx
      obtain ⟨z, hz⟩ := (V i).mem_range_of_rel _ y (S.fibres.symm hrel) (mem_range_self _)
      subst hz
      have hz1 : ‖(z.1 : ℂ)‖ = 1 := (mem_closedBall_zero_iff.1 z.1.2).antisymm
        (not_lt.1 fun hlt => hout hy (mem_iUnion.2 ⟨i, (V i).toFun_mem_openPart_iff.2 hlt⟩))
      rw [← ((V i).rel_toFun_iff_tubeProj z x).1 hrel]
      set v := tubeProj (V i).p (V i).α ((z.1 : ℂ), z.2) with hv
      have hv1 : ‖v‖ = 1 := by rw [hv, norm_tubeProj, hz1, one_pow]
      have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv1]; exact one_ne_zero)
      have hG1 : G i v = (((γ i (dir v)).1 : ℂ), (γ i (dir v)).2) := by
        simp [G, hv1]
      rw [hG1]
      refine ((huniq _ (hout hy)).unique ⟨hy, S.fibres.refl _⟩ ⟨hγσ i (dir v), ?_⟩).trans
        ((hψ i _).symm.trans rfl)
      refine ((V i).rel_toFun_iff_tubeProj z _).2 ?_
      rw [← hv]
      conv_lhs => rw [← hGv i hv0, hG1]
    · have h' : ∃ k, S.fibreMk ((V i).toFun x) ∈ range fun x => S.fibreMk ((V k).toFun x) :=
        ⟨i, x, rfl⟩
      have hk : h'.choose = i := by
        obtain ⟨z, hz⟩ := h'.choose_spec
        exact hone ((V _).mem_range_of_rel _ _ (S.fibreMk_eq_iff.1 hz) (mem_range_self _))
          (mem_range_self x)
      simp only [s, dif_neg h, dif_pos h']
      rw [hk, hP]
  -- the two kinds of closed pieces
  let A : Option (Fin (r + 1)) → Set (Quotient S.fibres) := fun k =>
    k.elim (range fun y : σ => S.fibreMk y) fun i => range fun x => S.fibreMk ((V i).toFun x)
  have hcover : ∀ b, ∃ k, b ∈ A k := fun b => by
    obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
    by_cases hx : x ∈ ⋃ k, (V k).openPart
    · obtain ⟨k, z, -, rfl⟩ := mem_iUnion.1 hx
      exact ⟨some k, z, rfl⟩
    · obtain ⟨y, ⟨hy, hxy⟩, -⟩ := huniq x hx
      exact ⟨none, ⟨y, hy⟩, (S.fibreMk_eq_iff.2 hxy).symm⟩
  have hcσ : CompactSpace σ := isCompact_iff_compactSpace.1 hcl.isCompact
  have hAc : ∀ k, IsClosed (A k) := by
    rintro (_ | i)
    · exact (isCompact_range (S.continuous_fibreMk.comp continuous_subtype_val)).isClosed
    · exact (isCompact_range (S.continuous_fibreMk.comp
        (V i).isClosedEmbedding.continuous)).isClosed
  set B := range fun i => S.fibreMk (V i).centre
  have hproj : ∀ i x, S.fibreMk ((V i).toFun x) ∉ B →
      tubeProj (V i).p (V i).α ((x.1 : ℂ), x.2) ≠ 0 := fun i x hx =>
    (V i).tubeProj_ne_zero_of_fibreMk_ne fun h => hx ⟨i, h.symm⟩
  refine ⟨s, ⟨finite_range _, fun b hb => ?_, fun b hb => ?_⟩, fun i => ?_⟩
  · have hA : ∀ k, ContinuousOn s (A k \ B) := by
      rintro (_ | i)
      · exact (continuousOn_range_of_comp (f := s)
          (S.continuous_fibreMk.comp continuous_subtype_val)
          (continuous_subtype_val.congr fun y : σ => (hsσ y y.2).symm)).mono sdiff_subset
      · refine ((hψc i).comp_continuousOn ((hGc i).comp ((hPc i).mono sdiff_subset) ?_)).congr ?_
        · rintro _ ⟨⟨x, rfl⟩, hx⟩
          exact fun h0 => hproj i x hx ((hP i x).symm.trans h0)
        · rintro _ ⟨⟨x, rfl⟩, hx⟩
          exact (hsV i x (hproj i x hx)).trans (by simp only [Function.comp_apply, hP])
    have hU : univ \ B = ⋃ k, A k \ B := by
      ext b'
      simpa using fun _ => hcover b'
    rw [hU, ContinuousWithinAt, nhdsWithin_iUnion, tendsto_iSup]
    intro k
    by_cases hk : b ∈ A k
    · exact hA k b ⟨hk, hb.2⟩
    · have hbot : 𝓝[A k \ B] b = ⊥ := notMem_closure_iff_nhdsWithin_eq_bot.1 fun hmem =>
        hk ((hAc k).closure_subset (closure_mono sdiff_subset hmem))
      rw [hbot]
      exact tendsto_bot
  · obtain ⟨_ | i, hk⟩ := hcover b
    · obtain ⟨y, rfl⟩ := hk
      rw [hsσ _ y.2]
    · obtain ⟨x, rfl⟩ := hk
      have hx := hproj i x hb.2
      rw [hsV i x hx]
      have hn : ‖(G i (tubeProj (V i).p (V i).α ((x.1 : ℂ), x.2))).1‖ ≤ 1 := hGn i (by
        rw [norm_tubeProj]
        exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 x.1.2))
      rw [hψ i (⟨_, mem_closedBall_zero_iff.2 hn⟩, _)]
      exact S.fibreMk_eq_iff.2 (((V i).rel_toFun_iff_tubeProj _ x).2 (hGv i hx))
  · have hwind : Circle.winding (fun v => (G i v).2) 0 1 = -β i := by
      rw [Circle.winding_eq_degree zero_le_one ((hGc i).snd.mono fun v hv =>
        ne_of_mem_sphere hv one_ne_zero), ← hγβ i]
      congr 1
      ext1 z
      simp [G, Circle.dir_coe]
    refine hwind ▸ (V i).hasIndex_of_curve (hpos i) (hψ i)
      ((hGc i).mono fun v hv => hv.2) (fun v hv => hGv i hv.2) fun v hv => ?_
    have hn := mem_closedBall_zero_iff.2 (hGn i (mem_closedBall_zero_iff.1 hv.1))
    have e := hψ i (⟨_, hn⟩, (G i v).2)
    rw [e, hsV i _ ((hGv i hv.2).trans_ne hv.2), hGv i hv.2]
    exact e

/-- A section off the centres of positive disjoint tubes gives a section outside them, whose
integer on each boundary torus is minus the index at the centre. -/
theorem SeifertFibration.exists_isSectionOff_of_isSectionOn [CompactSpace M] {r : ℕ}
    {V : Fin (r + 1) → S.FibredTube}
    (hdisj : Pairwise fun i j => Disjoint (range (V i).toFun) (range (V j).toFun))
    (hpos : ∀ i, (V i).IsPositive o) {F : Set (Quotient S.fibres)}
    {s : Quotient S.fibres → M} (hs : S.IsSectionOn univ F s)
    (hF : F ⊆ range fun i => S.fibreMk (V i).centre) :
    ∃ (σ : Set M) (β : Fin (r + 1) → ℤ), S.IsSectionOff V σ ∧
      (∀ i, (V i).HasBoundaryPair σ (β i)) ∧
      ∀ i, S.HasIndex o s (S.fibreMk (V i).centre) (-β i) := by
  have := S.t2Space
  have hone : ∀ {i k} {x}, x ∈ range (V i).toFun → x ∈ range (V k).toFun → i = k :=
    fun hi hk => by_contra fun hne => disjoint_left.1 (hdisj hne) hi hk
  set X := (⋃ k, (V k).openPart)ᶜ
  have hsat : ∀ x ∈ X, ∀ y, S.fibres x y → y ∈ X := fun x hx y hxy hy => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    exact hx (mem_iUnion.2 ⟨k, (V k).mem_openPart_of_rel hk (S.fibres.symm hxy)⟩)
  have hbd : ∀ i (x : closedBall (0 : ℂ) 1 × Circle), ‖(x.1 : ℂ)‖ = 1 → (V i).toFun x ∈ X :=
    fun i x hx hmem => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
      obtain rfl := hone (mem_range_self _) (image_subset_range _ _ hk)
      exact ((V i).toFun_mem_openPart_iff.1 hk).ne hx
  -- over the outside the section has no singular points
  have hKF : S.fibreMk '' X ⊆ univ \ F := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨trivial, fun hxF => ?_⟩
    obtain ⟨k, hk⟩ := hF hxF
    refine hsat x hx _ (S.fibreMk_eq_iff.1 hk.symm) (mem_iUnion.2 ⟨k, ?_⟩)
    exact (V k).toFun_mem_openPart_iff.2 (by simp)
  have hXc : IsCompact X :=
    (isOpen_iUnion fun k => (V k).isOpen_openPart).isClosed_compl.isCompact
  have hmem : ∀ x ∈ X, s (S.fibreMk x) ∈ X := fun x hx =>
    hsat x hx _ (S.fibreMk_eq_iff.1 (hs.fibreMk_eq _ (hKF ⟨x, hx, rfl⟩)).symm)
  set σ := s '' (S.fibreMk '' X)
  have hoff : S.IsSectionOff V σ := by
    refine ⟨((hXc.image S.continuous_fibreMk).image_of_continuousOn
      (hs.continuousOn.mono hKF)).isClosed, ?_, fun x hx => ⟨s (S.fibreMk x),
        ⟨mem_image_of_mem s (mem_image_of_mem _ hx),
          S.fibreMk_eq_iff.1 (hs.fibreMk_eq _ (hKF ⟨x, hx, rfl⟩)).symm⟩, ?_⟩⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact hmem x hx
    · rintro _ ⟨⟨k, hk, rfl⟩, hrel⟩
      rw [← hs.fibreMk_eq k (hKF hk), ← S.fibreMk_eq_iff.2 hrel]
  suffices H : ∀ i, ∃ β, (V i).HasBoundaryPair σ β ∧
      S.HasIndex o s (S.fibreMk (V i).centre) (-β) by
    choose β hβ hind using H
    exact ⟨σ, β, hoff, hβ, hind⟩
  intro i
  have hne : Nonempty (closedBall (0 : ℂ) 1 × Circle) := ⟨(⟨0, by simp⟩, 1)⟩
  obtain ⟨ψ, hψc, hψ⟩ := (V i).exists_extension
  obtain ⟨x, y, hxy⟩ := id (V i).isCoprime
  have hdet : y * ((V i).α : ℤ) - -x * (V i).p = 1 := by linear_combination hxy
  let J : ℂ → Quotient S.fibres := fun v => S.fibreMk (ψ (tubeSectionPoint (V i).α y (-x) v))
  -- a point of the tube over `v`
  have hpt : ∀ v ∈ closedBall (0 : ℂ) 1 \ {0}, ∃ z : closedBall (0 : ℂ) 1 × Circle,
      J v = S.fibreMk ((V i).toFun z) ∧ tubeProj (V i).p (V i).α ((z.1 : ℂ), z.2) = v := by
    intro v hv
    have e := tubeProj_tubeSectionPoint (p := (V i).p) (V i).α_pos.ne' hdet hv.2
    have hn : ‖(tubeSectionPoint (V i).α y (-x) v).1‖ ≤ 1 := by
      refine le_of_pow_le_pow_left₀ (V i).α_pos.ne' zero_le_one ?_
      rw [one_pow, ← norm_tubeProj (p := (V i).p), e]
      exact mem_closedBall_zero_iff.1 hv.1
    exact ⟨(⟨_, mem_closedBall_zero_iff.2 hn⟩, _),
      congrArg S.fibreMk (hψ (⟨_, mem_closedBall_zero_iff.2 hn⟩, _)), e⟩
  have hJF : MapsTo J (closedBall (0 : ℂ) 1 \ {0}) (univ \ F) := fun v hv => by
    obtain ⟨z, hz, hzv⟩ := hpt v hv
    refine ⟨trivial, fun hJ => ?_⟩
    obtain ⟨k, hk⟩ := hF hJ
    have hrel := S.fibreMk_eq_iff.1 (hk.trans hz)
    obtain rfl := hone ((V k).mem_range_of_rel _ _ hrel (mem_range_self _)) (mem_range_self _)
    exact hv.2 (hzv.symm.trans
      ((((V k).rel_toFun_iff_tubeProj _ _).1 hrel).symm.trans (V k).tubeProj_centre))
  -- the section in the coordinates of the tube
  let L : ℂ → closedBall (0 : ℂ) 1 × Circle := fun v => Function.invFun (V i).toFun (s (J v))
  have hL : ∀ v ∈ closedBall (0 : ℂ) 1 \ {0}, (V i).toFun (L v) = s (J v) ∧
      tubeProj (V i).p (V i).α (((L v).1 : ℂ), (L v).2) = v := fun v hv => by
    obtain ⟨z, hz, hzv⟩ := hpt v hv
    have hrel : S.fibres ((V i).toFun z) (s (J v)) :=
      S.fibreMk_eq_iff.1 (hz.symm.trans (hs.fibreMk_eq _ (hJF hv)).symm)
    have e : (V i).toFun (L v) = s (J v) :=
      Function.invFun_eq ((V i).mem_range_of_rel _ _ hrel (mem_range_self _))
    rw [← e] at hrel
    exact ⟨e, (((V i).rel_toFun_iff_tubeProj _ _).1 hrel).symm.trans hzv⟩
  have hLc : ContinuousOn L (closedBall 0 1 \ {0}) := by
    rw [(V i).isClosedEmbedding.isInducing.continuousOn_iff]
    refine (hs.continuousOn.comp ((S.continuous_fibreMk.comp hψc).comp_continuousOn
      (continuousOn_tubeSectionPoint.mono fun v hv => hv.2)) hJF).congr fun v hv => (hL v hv).1
  let G : ℂ → ℂ × Circle := fun v => (((L v).1 : ℂ), (L v).2)
  have hGc : ContinuousOn G (closedBall 0 1 \ {0}) :=
    (continuous_subtype_val.comp_continuousOn hLc.fst).prodMk hLc.snd
  have hsph : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 \ {0} := fun u =>
    ⟨mem_closedBall_zero_iff.2 (Circle.norm_coe u).le, Circle.coe_ne_zero u⟩
  have hG1 : ∀ u : Circle, ‖(G u).1‖ = 1 := fun u => by
    refine (pow_left_inj₀ (norm_nonneg _) zero_le_one (V i).α_pos.ne').1 ?_
    rw [← norm_tubeProj (p := (V i).p), (hL u (hsph u)).2, Circle.norm_coe, one_pow]
  have hne0 : ∀ u : Circle, (G u).1 ≠ 0 := fun u => norm_ne_zero_iff.1 (by simp [hG1 u])
  have hGu : Continuous fun u : Circle => G u :=
    hGc.comp_continuous continuous_subtype_val hsph
  let γ₁ : C(Circle, Circle) :=
    ⟨fun u => dir (G u).1, Jordan.continuousOn_dir.comp_continuous hGu.fst hne0⟩
  let γ₂ : C(Circle, Circle) := ⟨fun u => (G u).2, hGu.snd⟩
  have hdir : ∀ u : Circle, ((γ₁ u : Circle) : ℂ) = (G u).1 := fun u => by
    have h := Jordan.norm_mul_dir (hne0 u)
    rwa [hG1, Complex.ofReal_one, one_mul] at h
  have hbp : ∀ u : Circle, (V i).boundaryPoint (γ₁ u, γ₂ u) = s (J u) := fun u => by
    rw [← (hL u (hsph u)).1]
    exact congrArg (V i).toFun (Prod.ext (Subtype.ext (hdir u)) rfl)
  have hid : ∀ u : Circle, γ₁ u ^ ((V i).α : ℤ) * γ₂ u ^ (-(V i).p) = u := fun u => by
    refine Circle.coe_injective ?_
    rw [Circle.coe_mul, zpow_natCast, Circle.coe_pow, hdir]
    exact (hL u (hsph u)).2
  have hdeg : ((V i).α : ℤ) * Circle.degree γ₁ + -(V i).p * Circle.degree γ₂ = 1 := by
    rw [← Circle.degree_zpow_mul_zpow, ← Circle.degree_id]
    congr 1
    ext1 u
    exact hid u
  have hwind : Circle.winding (fun v => (G v).2) 0 1 = Circle.degree γ₂ := by
    rw [Circle.winding_eq_degree zero_le_one (hGc.snd.mono fun v hv =>
      ⟨sphere_subset_closedBall hv, ne_of_mem_sphere hv one_ne_zero⟩)]
    congr 1
    ext1 z
    simp [γ₂]
  refine ⟨-Circle.degree γ₂, ⟨γ₁.prodMk γ₂, Circle.degree γ₁, Circle.degree γ₂,
    fun u u' h => ?_, ?_, ?_, ?_, ?_, ?_⟩, by
    rw [neg_neg, ← hwind]
    refine (V i).hasIndex_of_curve (hpos i) hψ hGc (fun v hv => (hL v hv).2) fun v hv => ?_
    have e : ψ (G v) = s (J v) := (hψ (L v)).trans (hL v hv).1
    rw [e, hs.fibreMk_eq _ (hJF hv)]⟩
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 h
    simp only [ContinuousMap.prod_eval] at e₁ e₂
    rw [← hid u, e₁, e₂, hid u']
  · refine subset_antisymm (range_subset_iff.2 fun u => ⟨?_, mem_range_self _⟩) ?_
    · obtain ⟨z, hz, hzv⟩ := hpt _ (hsph u)
      rw [ContinuousMap.prod_eval, hbp, hz]
      refine mem_image_of_mem s (mem_image_of_mem _ (hbd i z ?_))
      refine (pow_left_inj₀ (norm_nonneg _) zero_le_one (V i).α_pos.ne').1 ?_
      rw [← norm_tubeProj (p := (V i).p) (q := (V i).α) ((z.1 : ℂ), z.2), hzv, Circle.norm_coe,
        one_pow]
    · rintro _ ⟨⟨k, hk, hky⟩, b, rfl⟩
      refine ⟨b.1 ^ ((V i).α : ℤ) * b.2 ^ (-(V i).p), ?_⟩
      obtain ⟨z, hz, hzv⟩ := hpt _ (hsph (b.1 ^ ((V i).α : ℤ) * b.2 ^ (-(V i).p)))
      simp only [ContinuousMap.prod_eval]
      rw [hbp, hz, ← hky, ← hs.fibreMk_eq k (hKF hk), hky]
      refine congrArg s (S.fibreMk_eq_iff.2 (((V i).rel_toFun_iff_tubeProj z _).2 ?_))
      rw [hzv, Circle.coe_mul, zpow_natCast, Circle.coe_pow]
      rfl
  · exact (Circle.homotopic_of_degree_eq (g := ⟨fun t => t ^ Circle.degree γ₁, continuous_zpow _⟩)
      (Circle.degree_zpow _).symm).prodMk (Circle.homotopic_of_degree_eq
        (g := ⟨fun t => t ^ Circle.degree γ₂, continuous_zpow _⟩) (Circle.degree_zpow _).symm)
  · linear_combination hdeg
  · linear_combination hdeg
  · ring

end Manifold3
