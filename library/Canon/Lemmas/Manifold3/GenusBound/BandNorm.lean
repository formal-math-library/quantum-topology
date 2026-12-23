/-
The norm of a cylinder over the two-sphere.
-/
import Canon.Lemmas.Manifold3.GenusBound.SphereCut
import Canon.Lemmas.Manifold3.GenusBound.SpunDomainSlice

/-!
# The norm of a cylinder over the sphere

In the spun disc, which is the three-sphere, the caps `x ≤ 0`, `x ≥ 0` and the band between two
levels are regions.  If the space of the two-sphere is one-dimensional and the number of the
spun disc is not zero, cutting at `0`, at `± 1/2` and at `0, 1/2` shows that the band has norm
`1`.  So every image of a cylinder `[a, b] × S²` has norm `1`.

## Main results

* `Manifold3.GenusBound.hasRegionNorm_cylinder`: cylinders have norm `1`.
-/

open scoped Manifold ContDiff Topology
open Set Function Module BordismB Manifold Manifold.SpunDomain

noncomputable section

namespace Manifold3.GenusBound

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
/-- The points of the unit sphere. -/
private abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
/-- The model of a product of the line and a surface. -/
private abbrev IB := ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)
/-- The oriented two-sphere. -/
private abbrev S2o : ClosedOrientedManifold 2 where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  orientation := Manifold.sphereOrientation 2

/-- The spun disc, a three-sphere. -/
abbrev spunDisc (g : ℕ) : ClosedOrientedManifold 3 :=
  (isDefining_profileFun g ∅).closedManifold

/-- The first coordinate on the spun disc. -/
abbrev discX (g : ℕ) (w : (isDefining_profileFun g ∅).Carrier) : ℝ :=
  ((isDefining_profileFun g ∅).val w).1 0

/-- The first coordinate on a spun domain is continuous. -/
theorem continuous_fstCoord {f : E2 → ℝ} (h : IsDefining f) :
    Continuous fun w => (h.val w).1 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
    (continuous_fst.comp h.isEmbedding_val.continuous)

/-- The band chart respects the first coordinate. -/
theorem discX_bandChart {g : ℕ} {q : ℝ × S2} (hq : q ∈ (bandChart g).source) :
    discX g (bandChart g q) = q.1 := by
  simp [discX, val_bandChart hq, bandMap]

/-- The band chart moved to start at the level `c`. -/
theorem bandChart_collar (g : ℕ) {c δ : ℝ} (h1 : -1 ≤ c - δ) (h2 : c + δ ≤ 1) :
    let f : ℝ × S2 → (spunDisc g).carrier := fun p => bandChart g (1 * p.1 + c, p.2)
    (∀ p, |p.1| < δ → IsLocalDiffeomorphAt IB (𝓡 3) ∞ f p) ∧
    (∀ p, |p.1| < δ →
      (lineOrientation.prod (sphereOrientation 2)).PreservesAt (spunDisc g).orientation f p) ∧
    InjOn f {p | |p.1| < δ} ∧ ∀ p, |p.1| < δ → discX g (f p) = p.1 + c := by
  intro f
  have hsrc : ∀ p : ℝ × S2, |p.1| < δ → (1 * p.1 + c, p.2) ∈ (bandChart g).source := fun p hp =>
    ⟨⟨by linarith [(abs_lt.1 hp).1], by linarith [(abs_lt.1 hp).2]⟩, mem_univ _⟩
  have hd : ∀ p : ℝ × S2, |p.1| < δ →
      IsLocalDiffeomorphAt IB (𝓡 3) ∞ (bandChart g) (1 * p.1 + c, p.2) := fun p hp =>
    ⟨bandChart g, hsrc p hp, eqOn_refl _ _⟩
  refine ⟨fun p hp => isLocalDiffeomorphAt_comp_affine (M := spunDisc g) (L := S2o) one_ne_zero (hd p hp),
    fun p hp => (preservesAt_comp_affine (M := spunDisc g) (L := S2o) (hd p hp)
      (preservesAt_bandChart g (hsrc p hp))).1 one_pos, fun p hp q hq hpq => ?_, fun p hp => ?_⟩
  · have h := (bandChart g).toPartialEquiv.injOn (hsrc p hp) (hsrc q hq) hpq
    exact Prod.ext (by linarith [(Prod.mk.inj h).1]) (Prod.mk.inj h).2
  · exact (discX_bandChart (hsrc p hp)).trans (by ring)

/-- A point at a level inside the band is the image of the slice at this level. -/
theorem exists_bandChart_eq (g : ℕ) {w : (spunDisc g).carrier} (hw : discX g w ∈ Ioo (-1 : ℝ) 1) :
    ∃ z : S2, bandChart g (discX g w, z) = w := by
  refine ⟨((bandChart g).toPartialEquiv.symm w).2, ?_⟩
  have h : ((bandChart g).toPartialEquiv.symm w).1 = discX g w := by
    change (bandInvFun g w).1 = discX g w
    rw [bandInvFun_of_mem w hw]
  rw [← h]
  exact (bandChart g).toPartialEquiv.right_inv hw

/-- The two caps at a level have norms whose product is the number of the spun disc. -/
theorem exists_hasRegionNorm_level (Z : ClosedGluingTheory) (hS2 : finrank ℂ (Z.H S2o) = 1)
    (g : ℕ) {c : ℝ} (hc : |c| ≤ 1 / 2) :
    ∃ a b : ℝ, Z.HasRegionNorm (spunDisc g) {w | discX g w ≤ c} a ∧
      Z.HasRegionNorm (spunDisc g) {w | c ≤ discX g w} b ∧ ‖Z.closedValue (spunDisc g)‖ = a * b := by
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  obtain ⟨hd, ho, hi, hx⟩ := bandChart_collar g (c := c) (δ := 1 / 2) (by linarith) (by linarith)
  have hX := continuous_fstCoord (isDefining_profileFun g ∅)
  refine exists_hasRegionNorm_sphere Z hS2 _ (by norm_num) hd hi ho
    (isClosed_le hX continuous_const) (isClosed_le continuous_const hX)
    (eq_univ_of_forall fun w => le_total (discX g w) c)
    (fun p hp => by
      change discX g _ ≤ c ↔ p.1 ≤ 0
      rw [hx p hp]
      exact add_le_iff_nonpos_left)
    (fun p hp => by
      change c ≤ discX g _ ↔ 0 ≤ p.1
      rw [hx p hp]
      exact le_add_iff_nonneg_left c)
    fun w hw => ?_
  have hwc : discX g w = c := le_antisymm hw.1 hw.2
  obtain ⟨z, hz⟩ := exists_bandChart_eq g (w := w) (by
    rw [hwc]
    constructor <;> linarith)
  refine ⟨(0, z), rfl, ?_⟩
  rw [hwc] at hz
  change bandChart g (1 * 0 + c, z) = w
  rw [mul_zero, zero_add]
  exact hz

/-- The band between two levels and the two caps outside it. -/
theorem exists_hasRegionNorm_band (Z : ClosedGluingTheory) (hS2 : finrank ℂ (Z.H S2o) = 1)
    (g : ℕ) {a b : ℝ} (ha : -(1 / 2) ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) :
    ∃ C E : ℝ, Z.HasRegionNorm (spunDisc g) {w | a ≤ discX g w ∧ discX g w ≤ b} C ∧
      Z.HasRegionNorm (spunDisc g) ({w | discX g w ≤ a} ∪ {w | b ≤ discX g w}) E ∧
      ‖Z.closedValue (spunDisc g)‖ = C * E := by
  set δ := (b - a) / 2 with hδdef
  have hδ : 0 < δ := half_pos (sub_pos.2 hab)
  obtain ⟨hdb, hob, hib, hxb⟩ :=
    bandChart_collar g (c := b) (δ := δ) (by linarith) (by linarith)
  obtain ⟨hda, hoa, hia, hxa⟩ :=
    bandChart_collar g (c := a) (δ := δ) (by linarith) (by linarith)
  have hX := continuous_fstCoord (isDefining_profileFun g ∅)
  have hlev : ∀ w : (spunDisc g).carrier, ∀ c : ℝ, discX g w = c → |c| ≤ 1 / 2 →
      ∃ z : S2, bandChart g (1 * 0 + c, z) = w := fun w c hwc hc => by
    obtain ⟨hc1, hc2⟩ := abs_le.1 hc
    obtain ⟨z, hz⟩ := exists_bandChart_eq g (w := w) (by
      rw [hwc]
      constructor <;> linarith)
    rw [hwc] at hz
    exact ⟨z, by rw [mul_zero, zero_add]; exact hz⟩
  refine exists_hasRegionNorm_two_spheres Z hS2 _ _ hδ hdb hda hob hoa hib hia ?_
    ((isClosed_le continuous_const hX).inter (isClosed_le hX continuous_const))
    ((isClosed_le hX continuous_const).union (isClosed_le continuous_const hX))
    (eq_univ_of_forall fun w => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
    (fun p hp => ?_) fun w hw => ?_
  · intro p q hp hq h
    have h' := congrArg (discX g) h
    rw [hxb p hp, hxa q hq] at h'
    linarith [(abs_lt.1 hp).1, (abs_lt.1 hq).2]
  · rcases le_total (discX g w) a with h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total b (discX g w) with h' | h'
      · exact Or.inr (Or.inr h')
      · exact Or.inl ⟨h, h'⟩
  · change a ≤ discX g _ ∧ discX g _ ≤ b ↔ p.1 ≤ 0
    simp only [hxb p hp]
    exact ⟨fun h => by linarith [h.2],
      fun h => ⟨by linarith [(abs_lt.1 hp).1], by linarith⟩⟩
  · change discX g _ ≤ a ∨ b ≤ discX g _ ↔ 0 ≤ p.1
    simp only [hxb p hp]
    refine ⟨fun h => h.elim (fun h => ?_) fun h => by linarith, fun h => Or.inr (by linarith)⟩
    linarith [(abs_lt.1 hp).1]
  · change a ≤ discX g _ ∧ discX g _ ≤ b ↔ 0 ≤ p.1
    simp only [hxa p hp]
    exact ⟨fun h => by linarith [h.1],
      fun h => ⟨by linarith, by linarith [(abs_lt.1 hp).2]⟩⟩
  · change discX g _ ≤ a ∨ b ≤ discX g _ ↔ p.1 ≤ 0
    simp only [hxa p hp]
    refine ⟨fun h => h.elim (fun h => by linarith) fun h => ?_, fun h => Or.inl (by linarith)⟩
    linarith [(abs_lt.1 hp).2]
  · obtain ⟨⟨h1, h2⟩, h3 | h3⟩ := hw
    · obtain ⟨z, hz⟩ := hlev w a (le_antisymm h3 h1)
        (abs_le.2 ⟨by linarith, by linarith⟩)
      exact Or.inr ⟨(0, z), rfl, hz⟩
    · obtain ⟨z, hz⟩ := hlev w b (le_antisymm h2 h3)
        (abs_le.2 ⟨by linarith, by linarith⟩)
      exact Or.inl ⟨(0, z), rfl, hz⟩

variable {M : ClosedOrientedManifold 3}

/-- An image of a cylinder has the norm of every band of the spun disc. -/
theorem hasRegionNorm_image_of_band (Z : ClosedGluingTheory) (g : ℕ) {C a b a' b' : ℝ}
    (ha : -1 < a') (hab' : a' < b') (hb : b' < 1) (hab : a < b)
    (hC : Z.HasRegionNorm (spunDisc g) {w | a' ≤ discX g w ∧ discX g w ≤ b'} C)
    (f : ℝ × S2 → M.carrier) (hf : ∀ p, p.1 ∈ Icc a b → IsLocalDiffeomorphAt IB (𝓡 3) ∞ f p)
    (ho : ∀ p, p.1 ∈ Icc a b →
      (lineOrientation.prod (sphereOrientation 2)).PreservesAt M.orientation f p)
    (hinj : InjOn f (Icc a b ×ˢ univ)) :
    Z.HasRegionNorm M (f '' (Icc a b ×ˢ univ)) C := by
  set k := (b - a) / (b' - a') with hkdef
  have hk : 0 < k := div_pos (sub_pos.2 hab) (sub_pos.2 hab')
  set e := a - k * a' with hedef
  have hmem : ∀ t : ℝ, t ∈ Icc a' b' ↔ k * t + e ∈ Icc a b := fun t => by
    have hb' : k * b' + e = b := by
      rw [hedef, hkdef]
      field_simp [(sub_pos.2 hab').ne']
      ring
    simp only [mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
  let φ : (spunDisc g).carrier → M.carrier := fun w =>
    f (k * ((bandChart g).toPartialEquiv.symm w).1 + e, ((bandChart g).toPartialEquiv.symm w).2)
  set S := {w : (spunDisc g).carrier | a' ≤ discX g w ∧ discX g w ≤ b'} with hS
  have hin : ∀ w ∈ S, w ∈ (bandChart g).target ∧
      ((bandChart g).toPartialEquiv.symm w).1 = discX g w := fun w hw => by
    have h1 : w ∈ (bandChart g).target := ⟨lt_of_lt_of_le ha hw.1, lt_of_le_of_lt hw.2 hb⟩
    refine ⟨h1, ?_⟩
    change (bandInvFun g w).1 = discX g w
    rw [bandInvFun_of_mem w h1]
  have hpt : ∀ w ∈ S,
      (k * ((bandChart g).toPartialEquiv.symm w).1 + e) ∈ Icc a b := fun w hw => by
    rw [(hin w hw).2]
    exact (hmem _).1 hw
  have himg : φ '' S = f '' (Icc a b ×ˢ univ) := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, ⟨hpt w hw, mem_univ _⟩, rfl⟩
    · rintro ⟨⟨u, z⟩, ⟨hu, -⟩, rfl⟩
      have ht : (u - e) / k ∈ Icc a' b' := by
        rw [hmem, mul_div_cancel₀ _ hk.ne', sub_add_cancel]
        exact hu
      have hsrc : ((u - e) / k, z) ∈ (bandChart g).source :=
        ⟨⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩, mem_univ _⟩
      refine ⟨bandChart g ((u - e) / k, z), ?_, ?_⟩
      · change a' ≤ discX g _ ∧ discX g _ ≤ b'
        rw [discX_bandChart hsrc]
        exact ht
      · have hinv : (bandChart g).toPartialEquiv.symm (bandChart g ((u - e) / k, z)) =
            ((u - e) / k, z) := (bandChart g).toPartialEquiv.left_inv hsrc
        change f (k * ((bandChart g).toPartialEquiv.symm (bandChart g ((u - e) / k, z))).1 + e,
          ((bandChart g).toPartialEquiv.symm (bandChart g ((u - e) / k, z))).2) = f (u, z)
        rw [hinv, mul_div_cancel₀ _ hk.ne', sub_add_cancel]
  rw [← himg]
  refine hC.map (fun w hw => ?_) (Or.inl fun w hw => ?_) fun w hw w' hw' h => ?_
  · refine IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier
      (⟨(bandChart g).symm, (hin w hw).1, eqOn_refl _ _⟩ :
        IsLocalDiffeomorphAt (𝓡 3) IB ∞ (bandChart g).toPartialEquiv.symm w)
      (isLocalDiffeomorphAt_comp_affine (L := S2o) hk.ne' (hf _ ?_))
    exact hpt w hw
  · set q := (bandChart g).toPartialEquiv.symm w
    have hq : q ∈ (bandChart g).source := (bandChart g).toPartialEquiv.map_target (hin w hw).1
    have hqw : bandChart g q = w := (bandChart g).toPartialEquiv.right_inv (hin w hw).1
    have hqI : k * q.1 + e ∈ Icc a b := hpt w hw
    have h1 : (lineOrientation.prod (sphereOrientation 2)).PreservesAt M.orientation
        (φ ∘ bandChart g) q := by
      refine ((preservesAt_comp_affine (L := S2o) (hf (k * q.1 + e, q.2) hqI)
        (ho (k * q.1 + e, q.2) hqI)).1 hk).congr_of_eventuallyEq ?_
      filter_upwards [(bandChart g).open_source.mem_nhds hq] with r hr
      have hr' : (bandChart g).toPartialEquiv.symm (bandChart g r) = r :=
        (bandChart g).toPartialEquiv.left_inv hr
      change f (k * r.1 + e, r.2) =
        f (k * ((bandChart g).toPartialEquiv.symm (bandChart g r)).1 + e,
          ((bandChart g).toPartialEquiv.symm (bandChart g r)).2)
      rw [hr']
    have hφd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ w :=
      IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier
        (⟨(bandChart g).symm, (hin w hw).1, eqOn_refl _ _⟩ :
          IsLocalDiffeomorphAt (𝓡 3) IB ∞ (bandChart g).toPartialEquiv.symm w)
        (isLocalDiffeomorphAt_comp_affine (L := S2o) hk.ne' (hf _ hqI))
    rw [← hqw] at hφd ⊢
    exact Manifold.Orientation.PreservesAt.of_comp_right (preservesAt_bandChart g hq) h1
      (hφd.mdifferentiableAt (by simp)) ((bandChart g).mdifferentiableAt (by simp) hq)
  · have h1 := hinj (x₁ := (_, _)) ⟨hpt w hw, mem_univ _⟩ (x₂ := (_, _))
      ⟨hpt w' hw', mem_univ _⟩ h
    refine (bandChart g).toPartialEquiv.symm.injOn (hin w hw).1 (hin w' hw').1
      (Prod.ext ?_ (Prod.mk.inj h1).2)
    exact mul_left_cancel₀ hk.ne' (add_right_cancel (Prod.mk.inj h1).1)

/-- The half turn `(p, v) ↦ (-p, v)` carries the left cap onto the right cap. -/
theorem hasRegionNorm_halfTurn (Z : ClosedGluingTheory) (g : ℕ) {c r : ℝ}
    (h : Z.HasRegionNorm (spunDisc g) {w | discX g w ≤ c} r) :
    Z.HasRegionNorm (spunDisc g) {w | -c ≤ discX g w} r := by
  let φ : OpenPartialHomeomorph E2 E2 := (Homeomorph.neg E2).toOpenPartialHomeomorph
  have hφ : ∀ p, φ p = -p := fun _ => rfl
  obtain ⟨Ψ, s, hsrc, htgt, -, -, hval, hor⟩ :=
    exists_partialDiffeomorph (isDefining_profileFun g ∅) (isDefining_profileFun g ∅) φ
      contDiff_neg.contDiffOn contDiff_neg.contDiffOn
      (fun p _ => by
        rw [show (φ : E2 → E2) = fun q => -q from rfl, fderiv_fun_neg, fderiv_fun_id]
        change 0 < LinearMap.det (-(LinearMap.id : E2 →ₗ[ℝ] E2))
        rw [← neg_one_smul ℝ (LinearMap.id : E2 →ₗ[ℝ] E2), LinearMap.det_smul,
          finrank_euclideanSpace_fin]
        simp)
      (fun p _ => by simp [hφ, profileFun_empty])
  have hall : ∀ w, w ∈ Ψ.source := fun w => by rw [hsrc]; exact mem_univ _
  have hX : ∀ w, discX g (Ψ w) = -discX g w := fun w => by
    change ((isDefining_profileFun g ∅).val (Ψ w)).1 0 = -((isDefining_profileFun g ∅).val w).1 0
    rw [hval w (hall w)]
    simp [liftMap, hφ]
  have himg : Ψ '' {w | discX g w ≤ c} = {w | -c ≤ discX g w} := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨w, hw, rfl⟩
      change -c ≤ discX g (Ψ w)
      rw [hX]
      exact neg_le_neg hw
    · have hy' : y ∈ Ψ.target := by
        rw [htgt]
        exact mem_univ _
      refine ⟨Ψ.toPartialEquiv.symm y, ?_, Ψ.toPartialEquiv.right_inv hy'⟩
      have h1 := hX (Ψ.toPartialEquiv.symm y)
      rw [show Ψ (Ψ.toPartialEquiv.symm y) = y from Ψ.toPartialEquiv.right_inv hy'] at h1
      have h2 : -c ≤ discX g y := hy
      change discX g _ ≤ c
      linarith
  refine himg ▸ ?_
  exact h.map (fun w _ => ⟨Ψ, hall w, eqOn_refl _ _⟩) (Or.inl fun w _ => hor w (hall w))
    fun w _ w' _ hww => Ψ.toPartialEquiv.injOn (hall w) (hall w') hww

/-- **Cylinders have norm `1`.** -/
theorem hasRegionNorm_cylinder (Z : ClosedGluingTheory) (hS2 : finrank ℂ (Z.H S2o) = 1)
    {g : ℕ} (hD : Z.closedValue (spunDisc g) ≠ 0) {a b : ℝ} (hab : a < b) (f : ℝ × S2 → M.carrier)
    (hf : ∀ p, p.1 ∈ Icc a b → IsLocalDiffeomorphAt IB (𝓡 3) ∞ f p)
    (ho : ∀ p, p.1 ∈ Icc a b →
      (lineOrientation.prod (sphereOrientation 2)).PreservesAt M.orientation f p)
    (hinj : InjOn f (Icc a b ×ˢ univ)) :
    Z.HasRegionNorm M (f '' (Icc a b ×ˢ univ)) 1 := by
  set s := ‖Z.closedValue (spunDisc g)‖
  have hs : s ≠ 0 := norm_ne_zero_iff.2 hD
  obtain ⟨L₀, R₀, hL₀, hR₀, e₀⟩ := exists_hasRegionNorm_level Z hS2 g (c := 0) (by norm_num)
  obtain ⟨L₁, R₁, hL₁, hR₁, -⟩ := exists_hasRegionNorm_level Z hS2 g (c := 1 / 2)
    (abs_le.2 ⟨by norm_num, le_rfl⟩)
  obtain ⟨L₂, R₂, hL₂, -, -⟩ := exists_hasRegionNorm_level Z hS2 g (c := -(1 / 2))
    (abs_le.2 ⟨le_rfl, by norm_num⟩)
  obtain ⟨C, E, hC, hE, eC⟩ := exists_hasRegionNorm_band Z hS2 g (a := -(1 / 2)) (b := 1 / 2)
    le_rfl (by norm_num) le_rfl
  obtain ⟨C', E', hC', hE', eC'⟩ := exists_hasRegionNorm_band Z hS2 g (a := 0) (b := 1 / 2)
    (by norm_num) (by norm_num) le_rfl
  have hLR₀ : L₀ = R₀ := by
    have h := hasRegionNorm_halfTurn Z g hL₀
    rw [neg_zero] at h
    exact h.unique hR₀
  have hLR₁ : L₂ = R₁ := by
    have h := hasRegionNorm_halfTurn Z g hL₂
    rw [neg_neg] at h
    exact h.unique hR₁
  have hdisj : ∀ u : ℝ, u < 1 / 2 →
      Disjoint {w : (spunDisc g).carrier | discX g w ≤ u} {w | 1 / 2 ≤ discX g w} :=
    fun u hu => disjoint_left.2 fun w (h1 : discX g w ≤ u) (h2 : 1 / 2 ≤ discX g w) => by linarith
  have hE1 : E = L₂ * R₁ := hE.unique (hL₂.union hR₁ (hdisj _ (by norm_num)))
  have hE1' : E' = L₀ * R₁ := hE'.unique (hL₀.union hR₁ (hdisj _ (by norm_num)))
  obtain ⟨hd, hb, hi, hx⟩ := bandChart_collar g (c := 0) (δ := 1) (by norm_num) (by norm_num)
  have hCC : Z.HasRegionNorm (spunDisc g) {w | -(1 / 2) ≤ discX g w ∧ discX g w ≤ 1 / 2} C' := by
    have key : (fun p : ℝ × S2 => bandChart g (1 * p.1 + 0, p.2)) ''
        (Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ univ) =
        {w | -(1 / 2) ≤ discX g w ∧ discX g w ≤ 1 / 2} := by
      ext w
      constructor
      · rintro ⟨p, ⟨hp, -⟩, rfl⟩
        change _ ≤ discX g _ ∧ discX g _ ≤ _
        rw [hx p (abs_lt.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩), add_zero]
        exact hp
      · intro hw
        obtain ⟨z, hz⟩ := exists_bandChart_eq g (w := w)
          ⟨by linarith [hw.1], by linarith [hw.2]⟩
        refine ⟨(discX g w, z), ⟨hw, mem_univ _⟩, ?_⟩
        change bandChart g (1 * discX g w + 0, z) = w
        rw [one_mul, add_zero]
        exact hz
    refine key ▸ ?_
    have hin : ∀ p : ℝ × S2, p.1 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) → |p.1| < 1 := fun p hp =>
      abs_lt.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩
    exact hasRegionNorm_image_of_band Z g (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hC' _ (fun p hp => hd p (hin p hp)) (fun p hp => hb p (hin p hp))
      (hi.mono fun p hp => hin p hp.1)
  have hC1 : C = C' := hC.unique hCC
  have key1 : s = C * (R₁ * R₁) := eC.trans (by rw [hE1, hLR₁])
  have key2 : s = C * (R₀ * R₁) := by
    rw [hC1]
    exact eC'.trans (by rw [hE1', hLR₀])
  have hne : C * R₁ ≠ 0 := fun h0 => hs (by rw [key1, ← mul_assoc, h0, zero_mul])
  have hR : R₁ = R₀ := mul_left_cancel₀ hne (by linear_combination key1.symm.trans key2)
  have e₀' : s = R₀ * R₀ := e₀.trans (by rw [hLR₀])
  have hCone : C = 1 := mul_right_cancel₀ hs (by
    rw [one_mul]
    conv_lhs => rw [e₀']
    rw [key1, hR])
  exact hCone ▸ hasRegionNorm_image_of_band Z g (by norm_num) (by norm_num) (by norm_num) hab hC f hf ho
    hinj

end Manifold3.GenusBound
