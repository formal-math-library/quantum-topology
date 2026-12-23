import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.EdgeLevels
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.InnerSide
import Canon.Other.Proofs.Lemmas.Topology.ClosedUnionConnected

/-!
# A disc in a level of a body

A disc component of a level in a body gives a map to the circle that is `1` only on the disc, with
a lift on what is off it. If the map has a lift on the edge it has one on the body, whose sign
tells the two sides of the disc apart; then each side is lowered, as the edge on the other side
has no positive Euler characteristic and the disc has one.

## Main results

* `Canon.Sutured.isLowered_of_levelDisc`
-/

noncomputable section

open Set Metric Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {k v w : SphereThree → ℝ} {D X : Set SphereThree}

/-- The side `0 ≤ w` of a disc that is all of the level `w = 0` in the body is lowered. -/
private theorem isLowered_of_discLevel (hk : Chartwise.IsCompactSide k)
    (hkc : IsConnected {x | 0 ≤ k x}) (hE : IsConnected {x | k x = 0})
    (hns : IsEmpty ({x | k x = 0} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w)
    (hDw : {x | 0 ≤ k x ∧ w x = 0} = D)
    (hreg : ∀ x ∈ D, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w x ≠ 0)
    (htr : ∀ x ∈ D, k x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, w y)) x))
    (hD : IsConnected D) (hmeet : (D ∩ {x | k x = 0}).Nonempty) (hχ : HasEulerChar D 1)
    (hess : ∀ f : ℂ → SphereThree, ContinuousOn f (closedBall 0 1) →
      MapsTo f (closedBall 0 1) {y | k y = 0} → InjOn f (sphere 0 1) →
      ¬ MapsTo f (sphere 0 1) D)
    (hX : X ⊆ {x | 0 ≤ k x ∧ 0 ≤ w x}) : IsLowered k X := by
  have hN : IsOrientableManifold 3 SphereThree := isOrientableManifold_sphere
  have hmem : ∀ {x}, k x = 0 → w x = 0 → x ∈ D := fun h h' => hDw.subset ⟨h.ge, h'⟩
  have hkd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x := fun x =>
    hk.contMDiff.mdifferentiableAt (by simp)
  have htr' : ∀ x, k x = 0 → w x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, w y)) x) :=
    fun x h h' => htr x (hmem h h') h
  obtain ⟨a, b, ha, hb, he⟩ := exists_hasEulerChar_edgeSplit hN hk hw htr'
  obtain ⟨a', ha', ha0⟩ := (eulerNonpos_edgeSide (v := fun x => -w x) hN hk hE hns hw.neg
    (fun x h h' => surjective_mfderiv_pair_neg (hkd x) (hw.mdifferentiableAt (by simp))
      (htr' x h (neg_eq_zero.1 h')))
    fun f hf hfE hfi hfs => hess f hf hfE hfi fun z hz =>
      hmem (hfE (sphere_subset_closedBall hz)) (neg_eq_zero.1 (hfs hz))).exists_hasEulerChar
      ((isClosed_eq hk.contMDiff.continuous continuous_const).inter
        (isClosed_le continuous_const hw.continuous.neg))
  have haa : a' = a := (ha'.of_homeomorph (Homeomorph.setCongr (Set.ext fun x =>
    and_congr_right fun _ => show 0 ≤ -w x ↔ w x ≤ 0 from neg_nonneg))).unique ha
  have hA : IsConnected {x | 0 ≤ k x ∧ 0 ≤ w x} := by
    obtain ⟨z, hz⟩ := hD.nonempty
    have hz' := hDw.superset hz
    refine ⟨⟨z, hz'.1, hz'.2.ge⟩, ?_⟩
    have hkcl : IsClosed {x : SphereThree | 0 ≤ k x} :=
      isClosed_le continuous_const hk.contMDiff.continuous
    refine isPreconnected_of_union_of_inter (B := {x | 0 ≤ k x ∧ w x ≤ 0})
      (hkcl.inter (isClosed_le continuous_const hw.continuous))
      (hkcl.inter (isClosed_le hw.continuous continuous_const)) ?_ ?_
    · convert hkc.isPreconnected using 1
      ext x
      exact ⟨fun h => h.elim And.left And.left,
        fun h => (le_total 0 (w x)).imp (And.intro h) (And.intro h)⟩
    · convert hD.isPreconnected using 1
      rw [← hDw]
      ext x
      exact ⟨fun h => ⟨h.1.1, le_antisymm h.2.2 h.1.2⟩,
        fun h => ⟨⟨h.1, h.2.ge⟩, h.1, h.2.le⟩⟩
  have hmeet' : ∀ x, 0 ≤ k x → w x = 0 →
      (connectedComponentIn ({y | 0 ≤ k y} ∩ {y | w y = 0}) x ∩ {y | k y = 0}).Nonempty :=
    fun x h h' => hmeet.imp fun z hz => ⟨hD.isPreconnected.subset_connectedComponentIn
      (hDw.subset ⟨h, h'⟩) (fun y hy => hDw.superset hy) hz.1, hz.2⟩
  obtain ⟨g, hg, ⟨θ, hθ, hθg⟩, hno⟩ := isLowered_of_euler_lt hk hkc hE hw
    (fun x h h' => hreg x (hDw.subset ⟨h, h'⟩)) htr' hA hmeet' he hb
    (hDw.symm ▸ hχ) (by omega)
  exact ⟨g, hg, ⟨θ, hθ.mono hX, fun x hx => hθg x (hX hx)⟩, hno⟩

/-- A connected part of a body off a disc component of a level in it is lowered. -/
theorem isLowered_of_levelDisc (hk : Chartwise.IsCompactSide k)
    (hkc : IsConnected {x | 0 ≤ k x}) (hE : IsConnected {x | k x = 0})
    (hns : IsEmpty ({x | k x = 0} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v)
    (hreg : ∀ x, 0 ≤ k x → v x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x ≠ 0)
    (htr : ∀ x, k x = 0 → v x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, v y)) x))
    (hess : ∀ f : ℂ → SphereThree, ContinuousOn f (closedBall 0 1) →
      MapsTo f (closedBall 0 1) {y | k y = 0} → InjOn f (sphere 0 1) →
      ¬ MapsTo f (sphere 0 1) {y | v y = 0})
    {V : Set SphereThree} (hV : IsOpen V) (hDV : D = ({x | 0 ≤ k x} ∩ {x | v x = 0}) ∩ V)
    (hDc : IsCompact D) (hD : IsConnected D) (hmeet : (D ∩ {x | k x = 0}).Nonempty)
    (hχ : HasEulerChar D 1) (hX : IsPreconnected X) (hXk : X ⊆ {x | 0 ≤ k x})
    (hXD : Disjoint X D) : IsLowered k X := by
  classical
  set K := {x : SphereThree | 0 ≤ k x}
  set L := K ∩ {x | v x = 0}
  have hkcont := hk.contMDiff.continuous
  have hK : IsClosed K := isClosed_le continuous_const hkcont
  have hDL : D ⊆ L := hDV ▸ inter_subset_left
  obtain ⟨β, hβ0, hβ1, hβI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    (s := L ∩ Vᶜ) ((hK.inter (isClosed_eq hv.continuous continuous_const)).inter hV.isClosed_compl)
    hDc.isClosed (disjoint_left.2 fun x hx hxD => hx.2 (hDV.subset hxD).2)
  have hβL : ∀ x ∈ L, x ∉ D → β x = 0 := fun x hx hxD =>
    hβ0.self_of_nhdsSet x ⟨hx, fun h => hxD (hDV.superset ⟨hx, h⟩)⟩
  have hβD : ∀ x ∈ D, β x = 1 := fun x hx => hβ1.self_of_nhdsSet x hx
  -- the map to the circle that is one only on the disc
  set ζ : SphereThree → ℂ := fun x => ⟨2 * β x - 1, β x * v x⟩
  have hζ : Continuous ζ := Complex.equivRealProdCLM.symm.continuous.comp
    (((continuous_const.mul β.contMDiff.continuous).sub continuous_const).prodMk
      (β.contMDiff.continuous.mul hv.continuous))
  have honly : ∀ x ∈ K, 0 ≤ (ζ x).re → (ζ x).im = 0 → x ∈ D := by
    intro x hx hre him
    have hre' : (0 : ℝ) ≤ 2 * β x - 1 := hre
    have hv0 : v x = 0 := (mul_eq_zero.1 (show β x * v x = 0 from him)).resolve_left (by linarith)
    by_contra hxD
    linarith [hβL x ⟨hx, hv0⟩ hxD]
  have hζ0 : ∀ x ∈ K, ζ x ≠ 0 := fun x hx h0 => by
    have h1 := honly x hx (by rw [h0]; rfl) (by rw [h0]; rfl)
    have h2 : 2 * β x - 1 = 0 := congrArg Complex.re h0
    linarith [hβD x h1]
  set g : SphereThree → Circle := fun x => Circle.exp (Complex.arg (ζ x))
  have hg : ContinuousOn g K := fun x hx =>
    ((AddCircle.homeomorphCircle'.continuous.continuousAt.comp
      (Complex.continuousAt_arg_coe_angle (hζ0 x hx))).comp
        hζ.continuousAt).continuousWithinAt
  have hgone : ∀ x ∈ K, g x = 1 → x ∈ D := fun x hx h1 => by
    have h2 : Complex.arg (ζ x) = 0 := by
      rw [← Circle.arg_exp (Complex.neg_pi_lt_arg (ζ x)) (Complex.arg_le_pi _)]
      show Complex.arg ((g x : Circle) : ℂ) = 0
      rw [h1, Circle.coe_one, Complex.arg_one]
    exact honly x hx (Complex.arg_eq_zero_iff.1 h2).1 (Complex.arg_eq_zero_iff.1 h2).2
  have hlX : HasLiftOn g X := by
    refine ⟨fun x => Complex.arg (-ζ x) + π, fun x hx => ?_, fun x hx => ?_⟩
    · have hs : -ζ x ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        by_contra! h
        exact disjoint_left.1 hXD hx (honly x (hXk hx) (by simpa using h.1) (by simpa using h.2))
      exact ((ContinuousAt.comp (g := Complex.arg) (f := fun y => -ζ y)
        (Complex.continuousAt_arg hs) hζ.neg.continuousAt).add
        continuousAt_const).continuousWithinAt
    · have h1 := Complex.arg_mul_coe_angle (neg_ne_zero.2 (hζ0 x (hXk hx)))
        (neg_ne_zero.2 (one_ne_zero (α := ℂ)))
      rw [neg_mul_neg, mul_one, Complex.arg_neg_one, ← Real.Angle.coe_add] at h1
      show Circle.exp _ = Circle.exp _
      rw [← Real.Angle.toCircle_coe, ← h1, Real.Angle.toCircle_coe]
  by_cases hlE : HasLiftOn g {x | k x = 0}
  swap
  · exact ⟨g, hg, hlX, hlE⟩
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  obtain ⟨ψ₀, hψ₀, hψg₀⟩ := hlE.side_of_edge hkcont hg
  have hgD : ∀ x ∈ D, g x = 1 := fun x hx => by
    have h1 : ζ x = 1 := Complex.ext (show 2 * β x - 1 = 1 by rw [hβD x hx]; ring)
      (show β x * v x = 0 by rw [show v x = 0 from (hDL hx).2, mul_zero])
    simp [g, h1]
  obtain ⟨d, hd⟩ := hD.nonempty
  set ψ : SphereThree → ℝ := fun x => ψ₀ x - ψ₀ d
  have hψ : ContinuousOn ψ K := hψ₀.sub continuousOn_const
  have hψg : ∀ x ∈ K, Circle.exp (ψ x) = g x := fun x hx => by
    rw [show ψ x = ψ₀ x - ψ₀ d from rfl, Circle.exp_sub, hψg₀ x hx, hψg₀ d (hDL hd).1, hgD d hd,
      div_one]
  have hψd : ψ d = 0 := sub_self _
  have hψD : ∀ x ∈ D, ψ x = 0 := by
    intro x hx
    by_contra hne
    have hDK : D ⊆ K := fun y hy => (hDL hy).1
    obtain ⟨n, hn⟩ : ∃ n : ℤ, ψ x = n * (2 * π) :=
      Circle.exp_eq_one.1 ((hψg x (hDK hx)).trans (hgD x hx))
    have hn0 : n ≠ 0 := fun h => hne (by simp [hn, h])
    have hpi := Real.pi_pos
    -- a value between is no multiple of a full turn
    obtain ⟨c, hc, hc'⟩ : ∃ c, c ∈ uIcc (ψ d) (ψ x) ∧ Circle.exp c ≠ 1 := by
      have hne1 : ∀ r : ℝ, -π < r → r ≤ π → r ≠ 0 → Circle.exp r ≠ 1 := fun r h1 h2 h3 he => by
        have := Circle.arg_exp h1 h2
        rw [he, Circle.coe_one, Complex.arg_one] at this
        exact h3 this.symm
      rcases hn0.lt_or_gt with hlt | hlt
      · refine ⟨-(π / 2), ?_, hne1 _ (by linarith) (by linarith) (by linarith)⟩
        have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        rw [hψd, hn]
        exact mem_uIcc.2 (.inr ⟨by nlinarith, by linarith⟩)
      · refine ⟨π / 2, ?_, hne1 _ (by linarith) (by linarith) (by linarith)⟩
        have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        rw [hψd, hn]
        exact mem_uIcc.2 (.inl ⟨by linarith, by nlinarith⟩)
    obtain ⟨z, hz, rfl⟩ := (hD.isPreconnected.image ψ (hψ.mono hDK)).ordConnected.uIcc_subset
      (mem_image_of_mem ψ hd) (mem_image_of_mem ψ hx) hc
    exact hc' ((hψg z (hDK hz)).trans (hgD z hz))
  -- near the disc the lift has the sign of the function
  obtain ⟨W, hW, hWeq⟩ := continuousOn_iff'.1 hψ (Ioo (-π) π) isOpen_Ioo
  obtain ⟨W', hW', hDW', hW'β⟩ := mem_nhdsSet_iff_exists.1 hβ1
  set O := W ∩ W'
  have hO : IsOpen O := hW.inter hW'
  have hDO : D ⊆ O := fun x hx => ⟨(hWeq.subset
    ⟨show ψ x ∈ Ioo (-π) π by rw [hψD x hx]; constructor <;> linarith [Real.pi_pos],
      (hDL hx).1⟩).1, hDW' hx⟩
  have hnear : ∀ x ∈ O, x ∈ K →
      (0 ≤ ψ x ↔ 0 ≤ v x) ∧ (ψ x ≤ 0 ↔ v x ≤ 0) ∧ (v x = 0 → x ∈ D) := by
    intro x hx hxK
    have h1 : β x = 1 := hW'β hx.2
    have h2 : ψ x ∈ Ioo (-π) π := (hWeq.symm.subset ⟨hx.1, hxK⟩).1
    have h3 : ψ x = Complex.arg (ζ x) := by
      rw [← Circle.arg_exp h2.1 h2.2.le, hψg x hxK,
        Circle.arg_exp (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)]
    have him : (ζ x).im = v x := by show β x * v x = v x; rw [h1, one_mul]
    have hre : (ζ x).re = 1 := by show 2 * β x - 1 = 1; rw [h1]; ring
    refine ⟨by rw [h3, Complex.arg_nonneg_iff, him], ?_, fun h0 => by_contra fun hxD => ?_⟩
    · rw [h3, le_iff_lt_or_eq, Complex.arg_neg_iff, Complex.arg_eq_zero_iff, hre, him,
        le_iff_lt_or_eq (b := (0 : ℝ)) (a := v x)]
      simp
    · linarith [hβL x ⟨hxK, h0⟩ hxD]
  have hψ0 : ∀ x ∈ K, ψ x = 0 → x ∈ D := fun x hx h0 =>
    hgone x hx (by rw [← hψg x hx, h0, Circle.exp_zero])
  obtain ⟨b, hb0, hb1, hbI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    (s := Oᶜ) hO.isClosed_compl hDc.isClosed (disjoint_left.2 fun x hx hxD => hx (hDO hxD))
  obtain ⟨O', hO', hDO', hO'b⟩ := mem_nhdsSet_iff_exists.1 hb1
  have hsigns : ∀ {T : Set ℝ}, IsClosed T → IsClosed ((K ∩ ψ ⁻¹' T) ∩ O'ᶜ) := fun hT =>
    (hψ.preimage_isClosed_of_isClosed hK hT).inter hO'.isClosed_compl
  obtain ⟨σ, hσB, hσA, hσI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    (hsigns isClosed_Iic (T := Iic 0)) (hsigns isClosed_Ici (T := Ici 0))
    (disjoint_left.2 fun x hx hx' => hx.2 (hDO' (hψ0 x hx.1.1
      (le_antisymm hx.1.2 hx'.1.2))))
  set w : SphereThree → ℝ := fun x => b x * v x + (1 - b x) * (2 * σ x - 1)
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w := (b.contMDiff.mul hv).add
    ((contMDiff_const.sub b.contMDiff).mul ((contMDiff_const.mul σ.contMDiff).sub contMDiff_const))
  have hwD : ∀ x ∈ D, w =ᶠ[𝓝 x] v := fun x hx =>
    eventually_of_mem (hO'.mem_nhds (hDO' hx)) fun y hy => by
      show b y * v y + (1 - b y) * (2 * σ y - 1) = v y
      rw [show b y = 1 from hO'b hy]
      ring
  have hbO : ∀ x, x ∉ O → b x = 0 := fun x hx => hb0.self_of_nhdsSet x hx
  have hwA : ∀ x ∈ K, 0 ≤ ψ x → 0 ≤ w x ∧ (w x = 0 → x ∈ D) := by
    intro x hx hpos
    by_cases hxO' : x ∈ O'
    · have hxb : b x = 1 := hO'b hxO'
      have hwv : w x = v x := by
        show b x * v x + (1 - b x) * (2 * σ x - 1) = v x
        rw [hxb]; ring
      have hxO : x ∈ O := by_contra fun h => one_ne_zero (hxb.symm.trans (hbO x h))
      obtain ⟨h1, -, h3⟩ := hnear x hxO hx
      exact ⟨hwv ▸ h1.1 hpos, fun h => h3 (hwv ▸ h)⟩
    · have hσx : σ x = 1 := hσA.self_of_nhdsSet x ⟨⟨hx, hpos⟩, hxO'⟩
      have hxD : x ∉ D := fun h => hxO' (hDO' h)
      have hbv : b x = 0 ∨ 0 < v x := by
        by_cases hxO : x ∈ O
        · obtain ⟨h1, -, h3⟩ := hnear x hxO hx
          exact .inr ((h1.1 hpos).lt_of_ne fun h => hxD (h3 h.symm))
        · exact .inl (hbO x hxO)
      have hwpos : 0 < w x := by
        show 0 < b x * v x + (1 - b x) * (2 * σ x - 1)
        rw [hσx]
        rcases hbv with h | h
        · rw [h]; norm_num
        · rcases (hbI x).2.lt_or_eq with hlt | heq
          · nlinarith [(hbI x).1]
          · rw [heq]; simpa using h
      exact ⟨hwpos.le, fun h => absurd h hwpos.ne'⟩
  have hwB : ∀ x ∈ K, ψ x ≤ 0 → w x ≤ 0 ∧ (w x = 0 → x ∈ D) := by
    intro x hx hneg
    by_cases hxO' : x ∈ O'
    · have hxb : b x = 1 := hO'b hxO'
      have hwv : w x = v x := by
        show b x * v x + (1 - b x) * (2 * σ x - 1) = v x
        rw [hxb]; ring
      have hxO : x ∈ O := by_contra fun h => one_ne_zero (hxb.symm.trans (hbO x h))
      obtain ⟨-, h2, h3⟩ := hnear x hxO hx
      exact ⟨hwv ▸ h2.1 hneg, fun h => h3 (hwv ▸ h)⟩
    · have hσx : σ x = 0 := hσB.self_of_nhdsSet x ⟨⟨hx, hneg⟩, hxO'⟩
      have hxD : x ∉ D := fun h => hxO' (hDO' h)
      have hbv : b x = 0 ∨ v x < 0 := by
        by_cases hxO : x ∈ O
        · obtain ⟨-, h2, h3⟩ := hnear x hxO hx
          exact .inr ((h2.1 hneg).lt_of_ne fun h => hxD (h3 h))
        · exact .inl (hbO x hxO)
      have hwneg : w x < 0 := by
        show b x * v x + (1 - b x) * (2 * σ x - 1) < 0
        rw [hσx]
        rcases hbv with h | h
        · rw [h]; norm_num
        · rcases (hbI x).2.lt_or_eq with hlt | heq
          · nlinarith [(hbI x).1]
          · rw [heq]; simpa using h
      exact ⟨hwneg.le, fun h => absurd h hwneg.ne⟩
  have hDw : {x | 0 ≤ k x ∧ w x = 0} = D := by
    ext x
    refine ⟨fun h => ?_, fun h => ⟨(hDL h).1, (hwD x h).eq_of_nhds.trans (hDL h).2⟩⟩
    exact (le_total 0 (ψ x)).elim (fun h' => (hwA x h.1 h').2 h.2) fun h' => (hwB x h.1 h').2 h.2
  have hwreg : ∀ x ∈ D, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w x ≠ 0 := fun x hx => by
    rw [(hwD x hx).mfderiv_eq]
    exact hreg x (hDL hx).1 (hDL hx).2
  have hwtr : ∀ x ∈ D, k x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, w y)) x) := fun x hx hx0 => by
    have he : (fun y => (k y, w y)) =ᶠ[𝓝 x] fun y => (k y, v y) :=
      (hwD x hx).mono fun y hy => Prod.ext rfl hy
    rw [he.mfderiv_eq]
    exact htr x hx0 (hDL hx).2
  have hessD : ∀ f : ℂ → SphereThree, ContinuousOn f (closedBall 0 1) →
      MapsTo f (closedBall 0 1) {y | k y = 0} → InjOn f (sphere 0 1) →
      ¬ MapsTo f (sphere 0 1) D :=
    fun f hf hfE hfi hfs => hess f hf hfE hfi fun z hz => (hDL (hfs hz)).2
  -- the connected part lies on one side
  have hside : (∀ x ∈ X, 0 ≤ ψ x) ∨ ∀ x ∈ X, ψ x ≤ 0 := by
    by_contra! h
    obtain ⟨⟨a, ha, ha'⟩, c, hc, hc'⟩ := h
    obtain ⟨z, hz, hz0⟩ := hX.intermediate_value ha hc (hψ.mono hXk) ⟨ha'.le, hc'.le⟩
    exact disjoint_left.1 hXD hz (hψ0 z (hXk hz) hz0)
  rcases hside with hpos | hneg
  · exact isLowered_of_discLevel hk hkc hE hns hw hDw hwreg hwtr hD hmeet hχ hessD
      fun x hx => ⟨hXk hx, (hwA x (hXk hx) (hpos x hx)).1⟩
  · refine isLowered_of_discLevel (w := fun x => -w x) hk hkc hE hns hw.neg ?_ ?_ ?_ hD hmeet hχ
      hessD fun x hx => ⟨hXk hx, neg_nonneg.2 (hwB x (hXk hx) (hneg x hx)).1⟩
    · rw [← hDw]
      simp only [neg_eq_zero]
    · intro x hx
      rw [show (fun y => -w y) = -w from rfl, mfderiv_neg]
      exact neg_ne_zero.2 (hwreg x hx)
    · exact fun x hx hx0 => surjective_mfderiv_pair_neg (hk.contMDiff.mdifferentiableAt (by simp))
        (hw.mdifferentiableAt (by simp)) (hwtr x hx hx0)

end Canon.Sutured

end
