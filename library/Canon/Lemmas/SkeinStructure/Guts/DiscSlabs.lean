/-
Slabs of discs from product maps.
-/
import Canon.TopManifold.Boundary
import Canon.Lemmas.Topology.ChordRescaling
import Canon.Lemmas.Topology.CircleOrderIso
import Canon.Lemmas.Topology.SphereCone

/-!
# Slabs of discs from product maps

A product map of a disc and the line that meets a set of the boundary in a product of disjoint
arcs of the rim becomes, after moving the rim, a slab whose edges are the standard ones.

## Main results

* `SkeinStructure.Guts.exists_periodic_orderIso`: increasing knots are matched periodically.
* `SkeinStructure.Guts.exists_disc_homeomorph_arcs`: the disc moved to carry the standard edges
  onto given arcs.
* `SkeinStructure.Guts.exists_slab_of_product`.
-/

open Set Topology Metric Real

noncomputable section

namespace SkeinStructure.Guts

/-- Increasing values at increasing knots over one period extend to an increasing bijection of the
line that commutes with the period. -/
theorem exists_periodic_orderIso {m : ℕ} {P Q : Fin (m + 1) → ℝ} (hP : StrictMono P)
    (hQ : StrictMono Q) {T : ℝ} (hT : 0 < T) (hPT : P (Fin.last m) = P 0 + T)
    (hQT : Q (Fin.last m) = Q 0 + T) :
    ∃ φ : ℝ ≃o ℝ, (∀ x, φ (x + T) = φ x + T) ∧ ∀ j, φ (P j) = Q j := by
  have : Fact (0 < T) := ⟨hT⟩
  let d : ℝ → ℝ := fun x => Knots.interpolate P Q x - x
  have hd : d (P 0) = d (P 0 + T) := by
    simp only [d, ← hPT, Knots.interpolate_apply hP, hQT]
    rw [hPT]
    ring
  let g : AddCircle T → ℝ := AddCircle.liftIco T (P 0) d
  have hg : Continuous g :=
    AddCircle.liftIco_continuous hd ((Knots.continuous_interpolate P Q).sub continuous_id).continuousOn
  let f : ℝ → ℝ := fun x => x + g (x : AddCircle T)
  have hfc : Continuous f := continuous_id.add (hg.comp (AddCircle.continuous_mk' T))
  have hshift : ∀ x, f (x + T) = f x + T := fun x => by
    simp only [f, AddCircle.coe_add_period]
    ring
  have hshiftn : ∀ x (k : ℤ), f (x + k * T) = f x + k * T :=
    Circle.map_add_intCast_mul hshift
  have hIco : ∀ x ∈ Icc (P 0) (P 0 + T), f x = Knots.interpolate P Q x := by
    intro x hx
    rcases hx.2.lt_or_eq with h | h
    · simp only [f, g, AddCircle.liftIco_coe_apply (f := d) ⟨hx.1, h⟩, d]
      ring
    · have h0 : g (P 0 : AddCircle T) = d (P 0) :=
        AddCircle.liftIco_coe_apply (f := d) ⟨le_rfl, by linarith⟩
      rw [h, hshift]
      simp only [f, h0, d, Knots.interpolate_apply hP]
      rw [← hPT, Knots.interpolate_apply hP, hQT]
      ring
  have hmonoIcc : StrictMonoOn f (Icc (P 0) (P 0 + T)) := fun x hx y hy hxy => by
    rw [hIco x hx, hIco y hy]
    exact Knots.strictMonoOn_interpolate hP hQ (hPT ▸ hx) (hPT ▸ hy) hxy
  have hred : ∀ x, ∃ k : ℤ, x - k * T ∈ Ico (P 0) (P 0 + T) := fun x =>
    ⟨⌊(x - P 0) / T⌋, by
      have h1 := Int.floor_le ((x - P 0) / T)
      have h2 := Int.lt_floor_add_one ((x - P 0) / T)
      rw [le_div_iff₀ hT] at h1
      rw [div_lt_iff₀ hT] at h2
      constructor <;> linarith⟩
  have hmono : StrictMono f := by
    intro x y hxy
    obtain ⟨i, hi⟩ := hred x
    obtain ⟨j, hj⟩ := hred y
    have hx : f x = f (x - i * T) + i * T := by rw [← hshiftn]; ring_nf
    have hy : f y = f (y - j * T) + j * T := by rw [← hshiftn]; ring_nf
    have hbd : ∀ z ∈ Ico (P 0) (P 0 + T), f (P 0) ≤ f z ∧ f z < f (P 0) + T := fun z hz =>
      ⟨hmonoIcc.monotoneOn (left_mem_Icc.2 (by linarith)) (Ico_subset_Icc_self hz) hz.1,
        hshift (P 0) ▸ hmonoIcc (Ico_subset_Icc_self hz) (right_mem_Icc.2 (by linarith)) hz.2⟩
    rcases lt_trichotomy i j with h | h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      have h' : ((i : ℝ) + 1) * T ≤ j * T := mul_le_mul_of_nonneg_right this hT.le
      linarith [(hbd _ hi).2, (hbd _ hj).1]
    · subst h
      linarith [hmonoIcc (Ico_subset_Icc_self hi) (Ico_subset_Icc_self hj) (by linarith)]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      have h' : ((j : ℝ) + 1) * T ≤ i * T := mul_le_mul_of_nonneg_right this hT.le
      linarith [hi.1, hj.2]
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨k, hk⟩ := hred (y - f (P 0) + P 0)
    have h1 : y - k * T ∈ Icc (f (P 0)) (f (P 0 + T)) := by
      rw [hshift]
      exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith) hfc.continuousOn h1
    exact ⟨x + k * T, by rw [hshiftn, hx]; ring⟩
  refine ⟨StrictMono.orderIsoOfSurjective f hmono hsurj, hshift, fun j => ?_⟩
  show f (P j) = Q j
  rw [hIco (P j) ⟨hP.monotone (Fin.zero_le j), hPT ▸ hP.monotone (Fin.le_last j)⟩,
    Knots.interpolate_apply hP]

/-- The arcs of the circle between the ends with even and the following index. -/
def arcsBetween {k : ℕ} (θ : Fin (2 * k + 1) → ℝ) : Set ℂ :=
  ⋃ j : Fin k, (fun a : ℝ => (Circle.exp a : ℂ)) ''
    Icc (θ ⟨2 * j, by omega⟩) (θ ⟨2 * j + 1, by omega⟩)

/-- The edges of a standard disc with `k` edges are the arcs between the equally spaced ends. -/
theorem edges_eq_arcsBetween {k : ℕ} (hk : 0 < k) :
    {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ (z ^ k).im} =
      arcsBetween fun i : Fin (2 * k + 1) => (i : ℕ) * π / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have him : ∀ a : ℝ, ((Circle.exp a : ℂ) ^ k).im = sin (k * a) := fun a => by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul, show (k : ℂ) * (a * Complex.I) =
      ((k * a : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]
  ext z
  simp only [arcsBetween, mem_iUnion, mem_image, mem_Icc]
  constructor
  · rintro ⟨hz, hzk⟩
    obtain ⟨a₀, ha₀⟩ := Circle.exp_surjective ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
    obtain ⟨a, ha, hexp⟩ : ∃ a ∈ Ico 0 (2 * π), Circle.exp a = Circle.exp a₀ :=
      ⟨toIcoMod two_pi_pos 0 a₀, by simpa using toIcoMod_mem_Ico two_pi_pos 0 a₀, by
        refine Circle.exp_eq_exp.2 ⟨-toIcoDiv two_pi_pos 0 a₀, ?_⟩
        have := self_sub_toIcoDiv_zsmul two_pi_pos 0 a₀
        rw [zsmul_eq_mul] at this
        push_cast
        linarith⟩
    have hz' : (Circle.exp a : ℂ) = z := by rw [hexp, ha₀]
    rw [← hz', him] at hzk
    set y := (k : ℝ) * a
    obtain ⟨j, hj⟩ : ∃ j : ℕ, ⌊y / (2 * π)⌋ = j := by
      refine Int.eq_ofNat_of_zero_le (Int.floor_nonneg.2 ?_)
      exact div_nonneg (mul_nonneg hk'.le ha.1) two_pi_pos.le
    have h1 := Int.floor_le (y / (2 * π))
    have h2 := Int.lt_floor_add_one (y / (2 * π))
    rw [hj, le_div_iff₀ two_pi_pos] at h1
    rw [hj, div_lt_iff₀ two_pi_pos] at h2
    push_cast at h1 h2
    have hle : y ≤ (2 * j + 1) * π := by
      by_contra! h
      have hpos : 0 < sin (y - (2 * j + 1) * π) :=
        sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [show y - (2 * (j : ℝ) + 1) * π = (y - π) - (j : ℕ) * (2 * π) by ring,
        sin_sub_nat_mul_two_pi, sin_sub_pi] at hpos
      linarith
    have hjk : j < k := by
      by_contra! h
      have : (k : ℝ) ≤ j := by exact_mod_cast h
      have hlt : k * a < k * (2 * π) := mul_lt_mul_of_pos_left ha.2 hk'
      nlinarith [pi_pos]
    refine ⟨⟨j, hjk⟩, a, ⟨?_, ?_⟩, hz'⟩
    · show ((2 * j : ℕ) : ℝ) * π / k ≤ a
      rw [div_le_iff₀ hk']
      push_cast
      linarith
    · show a ≤ ((2 * j + 1 : ℕ) : ℝ) * π / k
      rw [le_div_iff₀ hk']
      push_cast
      linarith
  · rintro ⟨j, a, ⟨ha1, ha2⟩, rfl⟩
    refine ⟨Circle.norm_coe _, ?_⟩
    rw [him]
    simp only [div_le_iff₀ hk', le_div_iff₀ hk'] at ha1 ha2
    push_cast at ha1 ha2
    rw [← sin_sub_nat_mul_two_pi ((k : ℝ) * a) (j : ℕ)]
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

/-- The disc moved so that the standard edges go onto given arcs of the rim. -/
theorem exists_disc_homeomorph_arcs {k : ℕ} (hk : 0 < k) {θ : Fin (2 * k + 1) → ℝ}
    (hθ : StrictMono θ) (hθT : θ (Fin.last _) = θ 0 + 2 * π) :
    ∃ g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1, (∀ z, ‖(g z : ℂ)‖ = ‖(z : ℂ)‖) ∧
      ∀ z : closedBall (0 : ℂ) 1,
        (‖(z : ℂ)‖ = 1 ∧ 0 ≤ ((z : ℂ) ^ k).im) ↔ (g z : ℂ) ∈ arcsBetween θ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set P : Fin (2 * k + 1) → ℝ := fun i => (i : ℕ) * π / k with hPdef
  have hP : StrictMono P := fun i j h =>
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast h) pi_pos) hk'
  obtain ⟨φ, hφ, hφP⟩ := exists_periodic_orderIso hP hθ two_pi_pos (by
    simp only [P, Fin.val_last, Fin.val_zero]
    push_cast
    field_simp
    ring) hθT
  let c : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    { toFun := fun u => Circle.homeomorphOfOrderIso φ hφ u
      invFun := fun u => (Circle.homeomorphOfOrderIso φ hφ).symm u
      left_inv := (Circle.homeomorphOfOrderIso φ hφ).left_inv
      right_inv := (Circle.homeomorphOfOrderIso φ hφ).right_inv
      continuous_toFun := (Circle.homeomorphOfOrderIso φ hφ).continuous
      continuous_invFun := (Circle.homeomorphOfOrderIso φ hφ).symm.continuous }
  have hexp : ∀ a : ℝ, Homeomorph.SphereCone.cone c (Circle.exp a : ℂ) = Circle.exp (φ a) :=
    fun a => by
      rw [Homeomorph.SphereCone.cone_of_norm_eq_one _ (Circle.norm_coe _)]
      exact congrArg Subtype.val (Circle.homeomorphOfOrderIso_exp φ hφ a)
  refine ⟨Homeomorph.SphereCone.coneHomeomorph c, fun z => ?_, fun z => ?_⟩
  · rw [Homeomorph.SphereCone.coneHomeomorph_apply, Homeomorph.SphereCone.norm_cone]
  rw [Homeomorph.SphereCone.coneHomeomorph_apply,
    show (‖(z : ℂ)‖ = 1 ∧ 0 ≤ ((z : ℂ) ^ k).im) ↔ (z : ℂ) ∈ arcsBetween P from
      Set.ext_iff.1 (edges_eq_arcsBetween hk) z]
  simp only [arcsBetween, mem_iUnion, mem_image, mem_Icc]
  constructor
  · rintro ⟨j, a, ⟨ha1, ha2⟩, hz⟩
    refine ⟨j, φ a, ⟨?_, ?_⟩, by rw [← hz, hexp]⟩
    · rw [← hφP]
      exact φ.monotone ha1
    · rw [← hφP]
      exact φ.monotone ha2
  · rintro ⟨j, b, ⟨hb1, hb2⟩, hz⟩
    refine ⟨j, φ.symm b, ⟨?_, ?_⟩, ?_⟩
    · exact φ.le_symm_apply.2 (by rwa [hφP])
    · exact φ.symm_apply_le.2 (by rwa [hφP])
    · have hnorm : ‖(z : ℂ)‖ = 1 := by
        rw [← Homeomorph.SphereCone.norm_cone c, ← hz, Circle.norm_coe]
      obtain ⟨a, ha⟩ := Circle.exp_surjective ⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hnorm⟩
      have hza : (Circle.exp a : ℂ) = z := congrArg Subtype.val ha
      rw [← hza, hexp] at hz
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.ext hz)
      rw [← hza]
      refine congrArg Subtype.val (Circle.exp_eq_exp.2 ⟨n, ?_⟩)
      rw [hn, ← Circle.map_add_intCast_mul hφ, φ.symm_apply_apply]

/-- A product map of the disc and the line, open and meeting the boundary exactly over the rim,
that meets `P` in arcs of the rim times the line gives, after moving the rim, a slab with the
standard edges on the same levels. -/
theorem exists_slab_of_product {X : Type*} [TopologicalSpace X] {P : Set X}
    {b : closedBall (0 : ℂ) 1 × ℝ → X} (hb : IsOpenEmbedding b)
    (hbd : ∀ p, b p ∈ TopManifold.boundary 3 X ↔ ‖(p.1 : ℂ)‖ = 1) {k : ℕ} (hk : 0 < k)
    {θ : Fin (2 * k + 1) → ℝ} (hθ : StrictMono θ) (hθT : θ (Fin.last _) = θ 0 + 2 * π)
    (hP : ∀ p, b p ∈ P ↔ (p.1 : ℂ) ∈ arcsBetween θ) :
    ∃ (g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) (s : closedBall (0 : ℂ) 1 × ℝ → X),
      IsOpenEmbedding s ∧ range s = range b ∧ (∀ z t, s (z, t) = b (g z, t)) ∧
      (∀ p, s p ∈ TopManifold.boundary 3 X ↔ ‖(p.1 : ℂ)‖ = 1) ∧
      ∀ p, s p ∈ P ↔ ‖(p.1 : ℂ)‖ = 1 ∧ 0 ≤ ((p.1 : ℂ) ^ k).im := by
  obtain ⟨g, hgn, hge⟩ := exists_disc_homeomorph_arcs hk hθ hθT
  refine ⟨g, b ∘ g.prodCongr (Homeomorph.refl ℝ), hb.comp (Homeomorph.isOpenEmbedding _),
    ?_, fun z t => rfl, fun p => ?_, fun p => ?_⟩
  · rw [range_comp, (g.prodCongr (Homeomorph.refl ℝ)).surjective.range_eq, image_univ]
  · rw [Function.comp_apply, hbd]
    exact (hgn p.1).congr_left
  · rw [Function.comp_apply, hP]
    exact (hge p.1).symm

end SkeinStructure.Guts

end
