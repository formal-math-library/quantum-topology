/-
Orientations of the quotients of the three-sphere by finite groups of unit quaternions.
-/
import Canon.Lemmas.Manifold3.SphereQuotient
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation.Pullback

/-!
# Orientations of the quotients of the three-sphere by groups of unit quaternions

The unit sphere of the quaternions is connected, and every unit quaternion is a square.  Left
multiplication by a unit quaternion `g = h * h` is therefore the composition of left
multiplication by `h` with itself; that map preserves a given orientation of the sphere at every
point or reverses it at every point, and in both cases its square preserves it.  So every
orientation of the sphere is invariant under left multiplication, and descends to the orbit
space of a finite group of unit quaternions.

## Main definitions

* `Quaternion.sphereOrientation`: the orientation of the unit sphere of the quaternions that
  corresponds to the standard orientation of the unit sphere of Euclidean four-space.

## Main results

* `Quaternion.exists_mul_self_eq_of_mem_sphere`: every unit quaternion is the square of a unit
  quaternion.
* `Quaternion.preserves_mul_left`: left multiplication by a unit quaternion preserves every
  orientation of the unit sphere.
* `Manifold3.SphereQuotient.existsUnique_preserves_mk`: for a finite subgroup `G`, every
  orientation of the sphere is carried by the orbit projection to exactly one orientation of the
  orbit space.
* `Manifold3.SphereQuotient.isOrientable`: the orbit space of a finite subgroup is orientable.
-/

open Metric Set
open scoped Quaternion Manifold ContDiff

noncomputable section

namespace Quaternion

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.connectedSpace_sphere

/-- Every unit quaternion is the square of a unit quaternion. -/
theorem exists_mul_self_eq_of_mem_sphere (g : sphere (0 : ℍ[ℝ]) 1) :
    ∃ h : sphere (0 : ℍ[ℝ]) 1, h * h = g := by
  have hg : ‖(g : ℍ[ℝ])‖ = 1 := by simp
  have hgsq : (g : ℍ[ℝ]).re ^ 2 + (g : ℍ[ℝ]).imI ^ 2 + (g : ℍ[ℝ]).imJ ^ 2 +
      (g : ℍ[ℝ]).imK ^ 2 = 1 := by
    have h1 : Quaternion.normSq (g : ℍ[ℝ]) = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hg, mul_one]
    rw [Quaternion.normSq_def'] at h1
    exact h1
  have key : ∀ q : ℍ[ℝ], q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 →
      q ∈ sphere (0 : ℍ[ℝ]) 1 := by
    intro q hq
    rw [mem_sphere_zero_iff_norm]
    have h1 : ‖q‖ * ‖q‖ = 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      exact hq
    nlinarith [norm_nonneg q]
  by_cases hre : (g : ℍ[ℝ]).re = -1
  · have h2 : (g : ℍ[ℝ]).imI = 0 ∧ (g : ℍ[ℝ]).imJ = 0 ∧ (g : ℍ[ℝ]).imK = 0 := by
      rw [hre] at hgsq
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (g : ℍ[ℝ]).imI, sq_nonneg (g : ℍ[ℝ]).imJ,
        sq_nonneg (g : ℍ[ℝ]).imK]
    refine ⟨⟨((Complex.I : ℂ) : ℍ[ℝ]), key _ (by simp)⟩, Subtype.ext ?_⟩
    rw [Metric.unitSphere.coe_mul]
    ext <;> simp [hre, h2.1, h2.2.1, h2.2.2]
  · have hpos : 0 < 2 + 2 * (g : ℍ[ℝ]).re := by
      have h3 : -1 ≤ (g : ℍ[ℝ]).re := by
        nlinarith [sq_nonneg (g : ℍ[ℝ]).imI, sq_nonneg (g : ℍ[ℝ]).imJ, sq_nonneg (g : ℍ[ℝ]).imK,
          sq_nonneg ((g : ℍ[ℝ]).re + 1)]
      have h5 : -1 < (g : ℍ[ℝ]).re := lt_of_le_of_ne h3 (Ne.symm hre)
      linarith
    set r : ℝ := Real.sqrt (2 + 2 * (g : ℍ[ℝ]).re)⁻¹ with hr
    have hr2 : r ^ 2 = (2 + 2 * (g : ℍ[ℝ]).re)⁻¹ := Real.sq_sqrt (inv_nonneg.2 hpos.le)
    have hr3 : r ^ 2 * (2 + 2 * (g : ℍ[ℝ]).re) = 1 := by
      rw [hr2, inv_mul_cancel₀ hpos.ne']
    refine ⟨⟨r • (1 + (g : ℍ[ℝ])), key _ ?_⟩, Subtype.ext ?_⟩
    · simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
        Quaternion.imK_smul, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
        Quaternion.imK_add, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
        Quaternion.imK_one, smul_eq_mul, zero_add]
      linear_combination (r ^ 2) * hgsq + hr3
    · rw [Metric.unitSphere.coe_mul]
      ext
      · simp only [Quaternion.re_mul, Quaternion.re_smul, Quaternion.imI_smul,
          Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_add, Quaternion.imI_add,
          Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_one, Quaternion.imI_one,
          Quaternion.imJ_one, Quaternion.imK_one, smul_eq_mul, zero_add]
        linear_combination (-(r ^ 2)) * hgsq + ((g : ℍ[ℝ]).re) * hr3
      · simp only [Quaternion.imI_mul, Quaternion.re_smul, Quaternion.imI_smul,
          Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_add, Quaternion.imI_add,
          Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_one, Quaternion.imI_one,
          Quaternion.imJ_one, Quaternion.imK_one, smul_eq_mul, zero_add]
        linear_combination ((g : ℍ[ℝ]).imI) * hr3
      · simp only [Quaternion.imJ_mul, Quaternion.re_smul, Quaternion.imI_smul,
          Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_add, Quaternion.imI_add,
          Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_one, Quaternion.imI_one,
          Quaternion.imJ_one, Quaternion.imK_one, smul_eq_mul, zero_add]
        linear_combination ((g : ℍ[ℝ]).imJ) * hr3
      · simp only [Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
          Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_add, Quaternion.imI_add,
          Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_one, Quaternion.imI_one,
          Quaternion.imJ_one, Quaternion.imK_one, smul_eq_mul, zero_add]
        linear_combination ((g : ℍ[ℝ]).imK) * hr3

/-- Left multiplication by a unit quaternion is an analytic self-map of the unit sphere. -/
theorem contMDiff_mul_left (g : sphere (0 : ℍ[ℝ]) 1) :
    ContMDiff (𝓡 3) (𝓡 3) ω (fun x : sphere (0 : ℍ[ℝ]) 1 => g * x) :=
  Manifold3.SphereQuotient.contMDiff_smul ⊤ ⟨g, Subgroup.mem_top g⟩

/-- The differential of left multiplication by a unit quaternion is bijective at every point of
the unit sphere. -/
theorem bijective_mfderiv_mul_left (g x : sphere (0 : ℍ[ℝ]) 1) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (fun y : sphere (0 : ℍ[ℝ]) 1 => g * y) x) := by
  have h : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ω (fun y : sphere (0 : ℍ[ℝ]) 1 => g * y) x :=
    (Diffeomorph.isLocalDiffeomorph
      { toEquiv := Equiv.mulLeft g
        contMDiff_toFun := contMDiff_mul_left g
        contMDiff_invFun := contMDiff_mul_left g⁻¹ }) x
  exact h.bijective_mfderiv (by simp)

/-- Left multiplication by a unit quaternion preserves a given orientation of the unit sphere at
every point, or reverses it at every point. -/
theorem forall_preservesAt_mul_left_or (o : Manifold.Orientation (𝓡 3) (sphere (0 : ℍ[ℝ]) 1))
    (g : sphere (0 : ℍ[ℝ]) 1) :
    (∀ x, o.PreservesAt o (fun y : sphere (0 : ℍ[ℝ]) 1 => g * y) x) ∨
      ∀ x, o.PreservesAt (-o) (fun y : sphere (0 : ℍ[ℝ]) 1 => g * y) x := by
  rcases Manifold.Orientation.preservesAt_or_neg o o (bijective_mfderiv_mul_left g 1) with h | h
  · exact Or.inl fun x => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
      isOpen_univ isPreconnected_univ ((contMDiff_mul_left g).of_le (by simp)).contMDiffOn
      (fun y _ => bijective_mfderiv_mul_left g y) (mem_univ 1) h (mem_univ x)
  · exact Or.inr fun x => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
      isOpen_univ isPreconnected_univ ((contMDiff_mul_left g).of_le (by simp)).contMDiffOn
      (fun y _ => bijective_mfderiv_mul_left g y) (mem_univ 1) h (mem_univ x)

/-- Left multiplication by a unit quaternion preserves every orientation of the unit sphere of
the quaternions. -/
theorem preserves_mul_left (o : Manifold.Orientation (𝓡 3) (sphere (0 : ℍ[ℝ]) 1))
    (g : sphere (0 : ℍ[ℝ]) 1) : o.Preserves o (fun x : sphere (0 : ℍ[ℝ]) 1 => g * x) := by
  obtain ⟨h, rfl⟩ := Quaternion.exists_mul_self_eq_of_mem_sphere g
  have hcomp : (fun x : sphere (0 : ℍ[ℝ]) 1 => h * h * x) =
      (fun x : sphere (0 : ℍ[ℝ]) 1 => h * x) ∘ fun x : sphere (0 : ℍ[ℝ]) 1 => h * x := by
    funext x
    simp [mul_assoc]
  rw [hcomp]
  intro x
  have hd : ∀ y, MDifferentiableAt (𝓡 3) (𝓡 3) (fun x : sphere (0 : ℍ[ℝ]) 1 => h * x) y :=
    fun y => ((contMDiff_mul_left h) y).mdifferentiableAt (by simp)
  rcases forall_preservesAt_mul_left_or o h with hp | hr
  · exact (hp _).comp (hp x) (hd _) (hd x)
  · exact (Manifold.Orientation.PreservesAt.of_neg_right (hr _)).comp (hr x) (hd _) (hd x)

/-- Euclidean four-space has dimension `3 + 1`. -/
theorem fact_finrank_euclideanSpace_four :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_euclideanSpace_four

/-- The coordinates of a unit quaternion depend analytically on it. -/
theorem contMDiff_unitSphereHomeomorph :
    ContMDiff (𝓡 3) (𝓡 3) ω
      (unitSphereHomeomorph : sphere (0 : ℍ[ℝ]) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have h : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ω
      (fun x : sphere (0 : ℍ[ℝ]) 1 => Quaternion.linearIsometryEquivTuple (x : ℍ[ℝ])) :=
    Quaternion.linearIsometryEquivTuple.contDiff.contMDiff.comp contMDiff_coe_sphere
  exact h.codRestrict_sphere fun x => (unitSphereHomeomorph x).2

/-- A unit quaternion depends analytically on its coordinates. -/
theorem contMDiff_unitSphereHomeomorph_symm :
    ContMDiff (𝓡 3) (𝓡 3) ω
      (unitSphereHomeomorph.symm :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : ℍ[ℝ]) 1) := by
  have h : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ω
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        Quaternion.linearIsometryEquivTuple.symm (x : EuclideanSpace ℝ (Fin 4))) :=
    Quaternion.linearIsometryEquivTuple.symm.contDiff.contMDiff.comp contMDiff_coe_sphere
  exact h.codRestrict_sphere fun x => (unitSphereHomeomorph.symm x).2

/-- The unit sphere of the quaternions has an orientation: the standard orientation of the unit
sphere of Euclidean four-space, read through the coordinates of a quaternion. -/
def sphereOrientation : Manifold.Orientation (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) :=
  (Manifold.sphereOrientation 3).comap unitSphereHomeomorph
    (contMDiff_unitSphereHomeomorph.of_le (by simp))
    (fun x => by
      have h : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ω
          (unitSphereHomeomorph : sphere (0 : ℍ[ℝ]) 1 →
            sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x :=
        (Diffeomorph.isLocalDiffeomorph
          { toEquiv := unitSphereHomeomorph.toEquiv
            contMDiff_toFun := contMDiff_unitSphereHomeomorph
            contMDiff_invFun := contMDiff_unitSphereHomeomorph_symm }) x
      exact h.bijective_mfderiv (by simp))

end Quaternion

namespace Manifold3.SphereQuotient

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.connectedSpace_sphere

variable (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) [Finite G]

/-- Every orientation of the unit sphere of the quaternions descends to the orbit space of a
finite subgroup of the unit quaternions: there is exactly one orientation of the orbit space to
which the orbit projection carries it. -/
theorem existsUnique_preserves_mk (o : Manifold.Orientation (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)) :
    ∃! o' : Manifold.Orientation (𝓡 3) (SphereQuotient G), o.Preserves o' (mk G) := by
  refine Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ω) (by simp) o
    (isLocalDiffeomorph_mk G) (mk_surjective G) fun x y hxy => ?_
  obtain ⟨g, hg, rfl⟩ := (mk_eq_mk_iff G).1 hxy
  refine ⟨fun z => g * z, rfl, Filter.Eventually.of_forall fun z => ?_,
    ((Quaternion.contMDiff_mul_left g) x).mdifferentiableAt (by simp),
    Quaternion.preserves_mul_left o g x⟩
  exact ((mk_eq_mk_iff G).2 ⟨g, hg, rfl⟩).symm

/-- The orbit space of a finite group of unit quaternions is orientable. -/
theorem isOrientable : Manifold.IsOrientableB (𝓡 3) (SphereQuotient G) :=
  ⟨(existsUnique_preserves_mk G Quaternion.sphereOrientation).exists.choose⟩

end Manifold3.SphereQuotient

end
