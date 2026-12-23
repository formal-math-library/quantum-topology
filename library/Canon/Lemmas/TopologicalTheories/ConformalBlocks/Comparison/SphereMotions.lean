/-
The moves of standard spheres as ends of motions from the identity.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereRelations

/-!
# The moves as ends of motions

Scaling the angles by a time `τ` turns the twist at a point, the full twist of a pair and the half
twist into smooth families of orientation preserving diffeomorphisms of the sphere which start at
the identity.  Along the motion of a half twist the two points run round the middle between them
and the other points stay fixed.  A family of diffeomorphisms which carry meridians to meridians is
an isotopy of diffeomorphisms of the standard marked sphere, so the moves do not depend on the
profile of their angles.

## Main definitions and results

* `Manifold.contMDiff_sphereEquatorTurn_family`: turns with angles smooth in a parameter.
* `BordismB.MarkedSurface.halfMotion n j τ`: the motion of the half twist, with its ends and the
  paths of the points; `BordismB.MarkedSurface.pointCap_zero`,
  `BordismB.MarkedSurface.contMDiff_pointCap_family`: the motion of the twist at a point.
* `BordismB.MarkedSurface.isotopic_of_meridians`: isotopies from families carrying meridians.
* `BordismB.MarkedSurface.isotopic_pointTurn`: another profile gives an isotopic twist.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Filter Metric

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace Surface

/-- Turns with angles smooth in a parameter are smooth in the parameter and the point. -/
theorem contDiff_equatorTurn_family (α : ℝ) {θ : ℝ × ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      equatorTurn α (fun t => θ (q.1, t)) q.2 := by
  have hA : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      axisTwist (fun t => θ (q.1, t)) (equatorFrame α q.2) := by
    have hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => equatorFrame α q.2 i :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
        ((equatorFrame α).contDiff.comp contDiff_snd)
    have hang : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
        θ (q.1, equatorFrame α q.2 0) := hθ.comp (contDiff_fst.prodMk (hF 0))
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa [axisTwist_apply] using hF 0
    · simpa [axisTwist_apply] using
        ((Real.contDiff_cos.comp hang).mul (hF 1)).sub ((Real.contDiff_sin.comp hang).mul (hF 2))
    · simpa [axisTwist_apply] using
        ((Real.contDiff_sin.comp hang).mul (hF 1)).add ((Real.contDiff_cos.comp hang).mul (hF 2))
  exact (equatorFrame α).symm.contDiff.comp hA

end Surface

namespace Manifold

/-- Turns of the sphere with angles smooth in a parameter are smooth in the parameter and the
point. -/
theorem contMDiff_sphereEquatorTurn_family (α : ℝ) (θ : ℝ × ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hθ' : ∀ τ, ContDiff ℝ ∞ fun t => θ (τ, t)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 =>
        sphereEquatorTurn α (fun t => θ (q.1, t)) (hθ' q.1) q.2 := by
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (2 + 1))) ∞
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 => (q.1, q.2.1) :=
    contMDiff_fst.prodMk_space
      ((contMDiff_coe_sphere (n := 2) (m := ∞)).comp contMDiff_snd)
  have h1 := Surface.contDiff_equatorTurn_family α hθ
  have h := h1.comp_contMDiff h2
  exact h.codRestrict_sphere fun q => (sphereEquatorTurn α _ (hθ' q.1) q.2).2

end Manifold

namespace BordismB

namespace MarkedSurface

/-- The angle of a cap is smooth in the angle and the height together. -/
theorem contDiff_capAngle_family (A B c : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => capAngle A B (c * q.1) q.2 :=
  (contDiff_const.mul contDiff_fst).mul (Real.smoothTransition.contDiff.comp
    ((contDiff_snd.sub contDiff_const).div_const _))

/-- The rotation of a small cap by the angle zero is the identity. -/
theorem pointCap_zero (n : ℕ) (j : Fin n) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    pointCap n j 0 x = x := by
  refine Subtype.ext ((pointCap_val n j _ x).trans (Surface.equatorTurn_of_cos_eq_one ?_))
  simp [capAngle]

/-- The rotation of the cap of a pair by the angle zero is the identity. -/
theorem pairCap_zero (n : ℕ) (j : Fin n) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    pairCap n j 0 x = x := by
  refine Subtype.ext ((pairCap_val n j _ x).trans (Surface.equatorTurn_of_cos_eq_one ?_))
  simp [capAngle]

/-- The rotations of a small cap are smooth in the time and the point. -/
theorem contMDiff_pointCap_family (n : ℕ) (j : Fin n) (c : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => pointCap n j (c * q.1) q.2 :=
  Manifold.contMDiff_sphereEquatorTurn_family _
    (fun q => capAngle (Real.pi / (4 * n)) (Real.pi / (2 * n)) (c * q.1) q.2)
    (contDiff_capAngle_family _ _ _) fun τ => contDiff_capAngle _ _ (c * τ)

/-- The rotations of the cap of a pair are smooth in the time and the point. -/
theorem contMDiff_pairCap_family (n : ℕ) (j : Fin n) (c : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => pairCap n j (c * q.1) q.2 :=
  Manifold.contMDiff_sphereEquatorTurn_family _
    (fun q => capAngle (3 * Real.pi / (2 * n)) (7 * Real.pi / (4 * n)) (c * q.1) q.2)
    (contDiff_capAngle_family _ _ _) fun τ => contDiff_capAngle _ _ (c * τ)

/-- **The motion of a half twist**: the three rotations with their angles scaled by the time. -/
def halfMotion (n : ℕ) [NeZero n] (j : Fin n) (τ : ℝ) :
    (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier :=
  ((pointCap n j (-Real.pi * τ)).trans (pointCap n (j + 1) (-Real.pi * τ))).trans
    (pairCap n j (Real.pi * τ))

/-- The motion of a half twist as the composite of its pieces. -/
theorem halfMotion_apply (n : ℕ) [NeZero n] (j : Fin n) (τ : ℝ)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    halfMotion n j τ x = pairCap n j (Real.pi * τ)
      (pointCap n (j + 1) (-Real.pi * τ) (pointCap n j (-Real.pi * τ) x)) :=
  rfl

/-- The motion starts at the identity. -/
theorem halfMotion_zero (n : ℕ) [NeZero n] (j : Fin n)
    (x : (ClosedOrientedManifold.sphere 2).carrier) : halfMotion n j 0 x = x := by
  rw [halfMotion_apply, mul_zero, mul_zero, pointCap_zero, pointCap_zero, pairCap_zero]

/-- The motion ends at the half twist. -/
theorem halfMotion_one (n : ℕ) [NeZero n] (j : Fin n) : halfMotion n j 1 = halfTurnMap n j := by
  rw [halfMotion, halfTurnMap, mul_one, mul_one]

/-- Every stage of the motion preserves the orientation. -/
theorem preserves_halfMotion {n : ℕ} [NeZero n] (hn : 2 ≤ n) (j : Fin n) (τ : ℝ) :
    (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) (halfMotion n j τ) :=
  ((preserves_pointCap n j _).diffeomorph_trans (preserves_pointCap n (j + 1) _)).diffeomorph_trans
    (preserves_pairCap hn j _)

/-- The motion is smooth in the time and the point. -/
theorem contMDiff_halfMotion (n : ℕ) [NeZero n] (j : Fin n) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => halfMotion n j q.1 q.2 := by
  have hA := (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) (n := ∞) (M := ℝ)
    (N := (ClosedOrientedManifold.sphere 2).carrier)).prodMk
      (contMDiff_pointCap_family n j (-Real.pi))
  have hB := (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) (n := ∞) (M := ℝ)
    (N := (ClosedOrientedManifold.sphere 2).carrier)).prodMk
      ((contMDiff_pointCap_family n (j + 1) (-Real.pi)).comp hA)
  have hC := (contMDiff_pairCap_family n j Real.pi).comp hB
  simp only [Function.comp_def] at hC
  simp only [halfMotion_apply]
  exact hC

/-- During the motion the other points stay fixed. -/
theorem halfMotion_standardPoint {n : ℕ} [NeZero n] (hn : 2 ≤ n) {j k : Fin n} (h₁ : k ≠ j)
    (h₂ : k ≠ j + 1) (τ : ℝ) : halfMotion n j τ (standardPoint n k) = standardPoint n k := by
  have e : ∀ i, i ≠ k → ∀ c, pointCap n i c (standardPoint n k) = standardPoint n k := fun i hi c =>
    Subtype.ext ((pointCap_val n i c _).trans
      (eventually_pointCap_of_ne hi c).self_of_nhds)
  rw [halfMotion_apply, e j h₁.symm, e (j + 1) h₂.symm]
  have hn3 : (3 : ℝ) ≤ n := by
    refine Nat.ofNat_le_cast.2 ?_
    by_contra! h
    obtain rfl : n = 2 := Nat.eq_of_le_of_lt_succ hn h
    fin_cases j <;> fin_cases k <;> simp_all
  have hπ := Real.pi_pos
  refine Subtype.ext ((pairCap_val n j _ _).trans (Surface.equatorTurn_of_cos_eq_one ?_))
  rw [capAngle_of_ge (cos_pairRadius hn), Real.cos_zero]
  rw [standardPoint_val, Surface.inner_equatorPoint]
  refine (cos_middle_sub_le h₁ h₂).trans
    (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_)
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- During the motion each of the two points runs round the middle between them. -/
theorem halfMotion_val_point {n : ℕ} [NeZero n] (hn : 2 ≤ n) {j k : Fin n}
    (h : k = j ∨ k = j + 1) (τ : ℝ) :
    (halfMotion n j τ (standardPoint n k)).1 =
      Surface.equatorTurn (standardAngle n j + Real.pi / n) (fun _ => Real.pi * τ)
        (standardPoint n k).1 := by
  have e : ∀ i c, pointCap n i c (standardPoint n k) = standardPoint n k := fun i c => by
    refine Subtype.ext ((pointCap_val n i c _).trans ?_)
    by_cases hi : i = k
    · subst hi
      rw [standardPoint_val, Surface.equatorTurn_equatorPoint]
    · exact (eventually_pointCap_of_ne hi c).self_of_nhds
  rw [halfMotion_apply, e, e, pairCap_val]
  have hlt : capAngle (3 * Real.pi / (2 * n)) (7 * Real.pi / (4 * n)) (Real.pi * τ)
      ⟪Surface.equatorPoint (standardAngle n j + Real.pi / n), (standardPoint n k).1⟫ =
      Real.pi * τ := by
    refine capAngle_of_le (cos_pairRadius hn) ?_
    rw [standardPoint_val]
    refine le_inner_middle hn h (Surface.norm_equatorPoint _) ?_
    rw [Surface.inner_equatorPoint, sub_self]
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    refine Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  exact Surface.equatorTurn_congr (by rw [hlt]) (by rw [hlt])

/-- **A family of diffeomorphisms carrying meridians to meridians is an isotopy** of
diffeomorphisms of the standard marked sphere. -/
theorem isotopic_of_meridians {n : ℕ}
    (F : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => F q.1 q.2)
    (ho : ∀ τ, (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) (F τ))
    (σ : _root_.Equiv.Perm (Fin n))
    (h : ∀ τ j, (fun t => F τ (standardMeridian n j t)) =ᶠ[𝓝 (0 : ℝ)] standardMeridian n (σ j))
    {φ ψ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n)} (h₀ : φ.1 = F 0)
    (h₁ : ψ.1 = F 1) : Morphism.Isotopic φ ψ :=
  ⟨fun τ => markedDiffeoOfMeridians (F τ) (ho τ) σ (h τ), hF, Subtype.ext h₀.symm,
    Subtype.ext h₁.symm⟩

/-- **The twist at a point does not depend on its profile**: a turn about the point with angle
`2πk` on the small inner cap and `0` off the outer one is isotopic to it. -/
theorem isotopic_pointTurn {n : ℕ} [NeZero n] (j : Fin n) (k : ℤ) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ)
    (h₁ : ∀ t, Real.cos (Real.pi / (4 * n)) ≤ t → θ t = 2 * Real.pi * k)
    (h₀ : ∀ t ≤ Real.cos (Real.pi / (2 * n)), θ t = 0)
    (φ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n))
    (hφ : φ.1 = Manifold.sphereEquatorTurn (standardAngle n j) θ hθ) :
    Morphism.Isotopic (pointTurn n j k) φ := by
  set f : ℝ → ℝ → ℝ := fun τ t =>
    (1 - τ) * capAngle (Real.pi / (4 * n)) (Real.pi / (2 * n)) (2 * Real.pi * k) t + τ * θ t
  have hf : ∀ τ, ContDiff ℝ ∞ (f τ) := fun τ =>
    (contDiff_const.mul (contDiff_capAngle _ _ _)).add (contDiff_const.mul hθ)
  have hf₁ : ∀ τ t, Real.cos (Real.pi / (4 * n)) ≤ t → f τ t = 2 * Real.pi * k := fun τ t ht => by
    simp only [f, h₁ t ht, capAngle_of_le (cos_pointRadius n) ht]
    ring
  have hf₀ : ∀ τ, ∀ t ≤ Real.cos (Real.pi / (2 * n)), f τ t = 0 := fun τ t ht => by
    simp only [f, h₀ t ht, capAngle_of_ge (cos_pointRadius n) ht]
    ring
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hπ := Real.pi_pos
  refine isotopic_of_meridians
    (fun τ => Manifold.sphereEquatorTurn (standardAngle n j) (f τ) (hf τ))
    (Manifold.contMDiff_sphereEquatorTurn_family _ (fun q => f q.1 q.2)
      (((contDiff_const.sub contDiff_fst).mul ((contDiff_capAngle _ _ _).comp contDiff_snd)).add
        (contDiff_fst.mul (hθ.comp contDiff_snd))) fun τ => hf τ)
    (fun τ => Manifold.preserves_sphereEquatorTurn (hf τ) ?_) (_root_.Equiv.refl (Fin n))
    (fun τ l => ?_) ?_ ?_
  · have h : -1 < Real.cos (Real.pi / (2 * n)) := by
      rw [← Real.cos_pi]
      refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl ?_
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    filter_upwards [ge_mem_nhds h] with t ht
    rw [hf₀ τ t ht, Real.cos_zero]
  · have hev : ∀ᶠ t in 𝓝 (0 : ℝ), Real.cos (f τ
        ⟪Surface.equatorPoint (standardAngle n j), meridian (standardAngle n l) t⟫) = 1 := by
      by_cases hl : j = l
      · subst hl
        filter_upwards [eventually_le_pointCap j] with t ht
        rw [hf₁ τ _ ht]
        simpa [mul_comm] using Real.cos_int_mul_two_pi k
      · have hlt : Real.cos (standardAngle n j - standardAngle n l) <
            Real.cos (Real.pi / (2 * n)) := by
          have hn2 : (2 : ℝ) ≤ n := by
            exact_mod_cast (by have := Fin.val_ne_of_ne hl; omega : 2 ≤ n)
          refine (cos_standardAngle_sub_le hl).trans_lt
            (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_)
          · rw [div_le_iff₀ (by positivity)]
            nlinarith
          · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith
        filter_upwards [eventually_inner_meridian_le hlt] with t ht
        rw [hf₀ τ _ ht, Real.cos_zero]
    filter_upwards [hev] with t ht
    refine Subtype.ext ((Manifold.sphereEquatorTurn_val _ _ _ _).trans ?_)
    rw [standardMeridian_val, Surface.equatorTurn_of_cos_eq_one ht]
    rfl
  · refine Diffeomorph.ext fun (x : (ClosedOrientedManifold.sphere 2).carrier) => Subtype.ext ?_
    refine (pointCap_val n j _ x).trans ?_
    refine (congrFun (congrArg (Surface.equatorTurn _) (funext fun t => ?_)) _).trans
      (Manifold.sphereEquatorTurn_val _ _ _ x).symm
    simp [f]
  · rw [hφ]
    congr 1
    funext t
    simp [f]

end MarkedSurface

end BordismB
