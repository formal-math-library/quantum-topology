/-
Prolonging an arm of a stage of the resolution by one sphere: the new manifold and its maps.
-/
import Canon.Lemmas.Manifold3.EightResolution.Stage
import Canon.Lemmas.Manifold.OpenGluingDesc

/-!
# Prolonging an arm

An arm of a stage of the resolution is prolonged by gluing a new plane to the plane `(A, B)` at
its free end along `A = b a²`, `B = 1 / a`.  The old end and the new plane make up the
neighbourhood of the new sphere, a copy of the total space of `O(-2)`, and the new plane is the
new free end.

## Main definitions and results

* `Manifold3.EightResolution.Stage.Extended`: the prolonged manifold, with its inclusions
  `Stage.old`, `Stage.newPlane` and the neighbourhood `Stage.newSphere` of the new sphere.
* `Manifold3.EightResolution.Stage.newFlow`, `Stage.newVal`: its flow and its map to `ℂ³`.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace EightResolution

/-- The coordinate `τ` is unchanged by the change of coordinates. -/
theorem transverse_blowup (m : ℕ) {p : ℂ × ℂ} (h : p.1 ≠ 0) :
    transverse m (blowup p) = transverse (m + 1) p := by
  simp only [transverse, blowup, mul_pow, inv_pow, ← pow_mul]
  field_simp
  ring

namespace Stage

variable (S : Stage) (i : Fin 3)

/-- The new plane is glued to the free end of the arm. -/
theorem exists_gluing : ∃ D : Manifold.OpenGluing Plane S.carrier,
    D.U = ⟨blowupDiffeomorph.source, blowupDiffeomorph.open_source⟩ ∧
      D.σ = (fun x => S.arm i (blowup (Plane.coe x))) ∧ D.IsSmooth (𝓡∂ 4) ∞ := by
  obtain ⟨D, h1, -, h2, h3⟩ := Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt
    (I := 𝓡∂ 4) (n := ∞) ⟨blowupDiffeomorph.source, blowupDiffeomorph.open_source⟩
    (fun x => S.arm i (blowup (Plane.coe x)))
    (fun x hx y hy h => blowupDiffeomorph.injOn hx hy (congrArg Plane.mk (S.injective_arm i h)))
    (fun x hx => IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_blowup hx)
      (S.isLocalDiffeomorph_arm i (Plane.mk (blowup (Plane.coe x)))))
  exact ⟨D, h1, h2, h3⟩

/-- The gluing data of the prolongation. -/
def gluing : Manifold.OpenGluing Plane S.carrier := Classical.choose (S.exists_gluing i)

/-- The glued part of the new plane. -/
theorem mem_gluing_U {x : Plane} : x ∈ (S.gluing i).U ↔ (Plane.coe x).1 ≠ 0 := by
  rw [gluing, (Classical.choose_spec (S.exists_gluing i)).1]
  rfl

/-- The gluing map. -/
theorem gluing_σ (x : Plane) : (S.gluing i).σ x = S.arm i (blowup (Plane.coe x)) :=
  congrFun (Classical.choose_spec (S.exists_gluing i)).2.1 x

/-- The gluing map is smooth with smooth inverse. -/
theorem isSmooth_gluing : (S.gluing i).IsSmooth (𝓡∂ 4) ∞ :=
  (Classical.choose_spec (S.exists_gluing i)).2.2

/-- The gluing map is `C¹` with `C¹` inverse. -/
theorem isSmooth_gluing_one : (S.gluing i).IsSmooth (𝓡∂ 4) 1 :=
  ⟨fun x h => ((S.isSmooth_gluing i).1 x h).of_le (by simp),
    fun y h => ((S.isSmooth_gluing i).2 y h).of_le (by simp)⟩

/-- The gluing map preserves orientation. -/
theorem preservesAt_gluing (x : Plane) (hx : x ∈ (S.gluing i).U) :
    Plane.orientation.PreservesAt S.orientation (S.gluing i).σ x := by
  rw [mem_gluing_U] at hx
  rw [funext (S.gluing_σ i)]
  exact Manifold.Orientation.PreservesAt.comp (g := fun p => S.arm i (Plane.coe p))
    (S.preserves_arm i _) (preservesAt_blowup hx)
    ((S.isLocalDiffeomorph_arm i _).contMDiffAt.mdifferentiableAt (by simp))
    ((isLocalDiffeomorphAt_blowup hx).contMDiffAt.mdifferentiableAt (by simp))

/-- The prolonged manifold. -/
abbrev Extended : Type := (S.gluing i).Space

/-- The inclusion of the new plane. -/
def newPlane (p : ℂ × ℂ) : S.Extended i := (S.gluing i).inl (Plane.mk p)

/-- The inclusion of the old manifold. -/
def old (x : S.carrier) : S.Extended i := (S.gluing i).inr x

/-- The inclusion of the old manifold is injective. -/
theorem old_injective : Function.Injective (S.old i) := (S.gluing i).inr_injective

/-- The inclusion of the old manifold is an open embedding. -/
theorem isOpenEmbedding_old : IsOpenEmbedding (S.old i) := (S.gluing i).isOpenEmbedding_inr

/-- The inclusion of the new plane is injective. -/
theorem newPlane_injective : Function.Injective (S.newPlane i) :=
  (S.gluing i).inl_injective.comp Plane.coe.symm.injective

/-- The inclusion of the new plane is an open embedding. -/
theorem isOpenEmbedding_newPlane : IsOpenEmbedding (S.newPlane i) :=
  (S.gluing i).isOpenEmbedding_inl.comp (Homeomorph.mk Plane.coe.symm Plane.continuous_mk
    Plane.continuous_coe).isOpenEmbedding

/-- When a new point is an old one. -/
theorem newPlane_eq_old_iff {p : ℂ × ℂ} {x : S.carrier} :
    S.newPlane i p = S.old i x ↔ p.1 ≠ 0 ∧ S.arm i (blowup p) = x := by
  rw [newPlane, old, Manifold.OpenGluing.inl_eq_inr_iff, mem_gluing_U, gluing_σ]
  rfl

/-- A new point with `a ≠ 0` is an old one. -/
theorem newPlane_of_ne {p : ℂ × ℂ} (h : p.1 ≠ 0) :
    S.newPlane i p = S.old i (S.arm i (blowup p)) :=
  (S.newPlane_eq_old_iff i).2 ⟨h, rfl⟩

/-- A new point with `a = 0` is not an old one. -/
theorem newPlane_zero_ne_old (b : ℂ) (x : S.carrier) : S.newPlane i (0, b) ≠ S.old i x :=
  fun h => ((S.newPlane_eq_old_iff i).1 h).1 rfl

/-- Every point is old or new. -/
theorem exists_eq_newPlane_or_old (x : S.Extended i) :
    (∃ p, x = S.newPlane i p) ∨ ∃ y, x = S.old i y := by
  obtain ⟨a | b, rfl⟩ := (S.gluing i).surjective_proj x
  · exact Or.inl ⟨Plane.coe a, rfl⟩
  · exact Or.inr ⟨b, rfl⟩

/-- The prolonged manifold is Hausdorff. -/
instance : T2Space (S.Extended i) := by
  refine (S.gluing i).t2Space fun x y hx _ => ?_
  rw [mem_gluing_U, not_not] at hx
  obtain ⟨N, hN, R, hR⟩ := S.escape i y
  refine ⟨{z | ‖(Plane.coe z).1‖ < (|R| + 1)⁻¹} ∩
      {z | ‖transverse (S.m i + 1) (Plane.coe z)‖ < 1 / 4}, interior N,
    (isOpen_lt (continuous_fst.comp Plane.continuous_coe).norm continuous_const).inter
      (isOpen_lt ?_ continuous_const), isOpen_interior, ⟨?_, ?_⟩, mem_interior_iff_mem_nhds.2 hN,
    fun z hz hzU hz' => ?_⟩
  · have h := Plane.continuous_coe
    unfold transverse
    fun_prop
  · simp only [mem_ofPred_eq, hx, norm_zero]
    positivity
  · simp [transverse, hx]
  · rw [mem_gluing_U] at hzU
    rw [gluing_σ] at hz'
    refine hR _ ?_ ?_ (interior_subset hz')
    · rw [transverse_blowup _ hzU]
      exact le_of_lt hz.2
    · have h1 : |R| + 1 < ‖(Plane.coe z).1‖⁻¹ := by
        rw [lt_inv_comm₀ (by positivity) (norm_pos_iff.2 hzU)]
        exact hz.1
      simp only [blowup, norm_inv]
      linarith [le_abs_self R]

/-- The prolonged manifold has a countable basis. -/
instance : SecondCountableTopology (S.Extended i) := (S.gluing i).secondCountableTopology

/-- The prolonged manifold is connected. -/
instance : PreconnectedSpace (S.Extended i) :=
  (S.gluing i).preconnectedSpace (x := Plane.mk (1, 0)) (by simp [mem_gluing_U])

/-- The prolonged manifold is smooth. -/
instance : IsManifold (𝓡∂ 4) ∞ (S.Extended i) :=
  Manifold.OpenGluing.isManifold (S.isSmooth_gluing i)

/-- The inclusion of the old manifold is a local diffeomorphism. -/
theorem isLocalDiffeomorph_old : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ (S.old i) :=
  fun x => Manifold.OpenGluing.isLocalDiffeomorphAt_inr (S.isSmooth_gluing i) x

/-- The inclusion of the new plane is a local diffeomorphism. -/
theorem isLocalDiffeomorph_newPlane :
    IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ (fun p => S.newPlane i (Plane.coe p)) :=
  fun x => Manifold.OpenGluing.isLocalDiffeomorphAt_inl (S.isSmooth_gluing i) x

/-- The prolonged manifold carries the complex orientation. -/
theorem exists_extended_orientation :
    ∃ o : Manifold.Orientation (𝓡∂ 4) (S.Extended i),
      Plane.orientation.Preserves o (fun p => S.newPlane i (Plane.coe p)) ∧
        S.orientation.Preserves o (S.old i) :=
  Manifold.OpenGluing.exists_orientation (S.isSmooth_gluing_one i) Plane.orientation S.orientation
    (S.preservesAt_gluing i)

/-- The complex orientation of the prolonged manifold. -/
def newOrientation : Manifold.Orientation (𝓡∂ 4) (S.Extended i) :=
  Classical.choose (S.exists_extended_orientation i)

/-- The inclusion of the new plane preserves orientation. -/
theorem preserves_newPlane :
    Plane.orientation.Preserves (S.newOrientation i) (fun p => S.newPlane i (Plane.coe p)) :=
  (Classical.choose_spec (S.exists_extended_orientation i)).1

/-- The inclusion of the old manifold preserves orientation. -/
theorem preserves_old : S.orientation.Preserves (S.newOrientation i) (S.old i) :=
  (Classical.choose_spec (S.exists_extended_orientation i)).2

/-- A composite with the inclusion of the old manifold preserves orientation. -/
theorem preserves_old_comp {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {o : Manifold.Orientation (𝓡∂ 4) M} {f : M → S.carrier}
    (hf : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ f) (ho : o.Preserves S.orientation f) :
    o.Preserves (S.newOrientation i) (S.old i ∘ f) := fun x =>
  Manifold.Orientation.PreservesAt.comp (S.preserves_old i (f x)) (ho x)
    ((S.isLocalDiffeomorph_old i _).contMDiffAt.mdifferentiableAt (by simp))
    ((hf x).contMDiffAt.mdifferentiableAt (by simp))

/-- The neighbourhood of the new sphere. -/
def newSphere : Ruled → S.Extended i :=
  ruledGluing.desc (fun x => S.newPlane i (Plane.coe x))
    (fun x => S.old i (S.arm i (Plane.coe x)))

/-- The two descriptions of the neighbourhood agree. -/
theorem newSphere_compat (x : Plane) (hx : x ∈ ruledGluing.U) :
    S.newPlane i (Plane.coe x) = S.old i (S.arm i (Plane.coe (ruledGluing.σ x))) :=
  S.newPlane_of_ne i hx

/-- The neighbourhood of the new sphere on the plane at infinity. -/
theorem newSphere_inl (p : ℂ × ℂ) : S.newSphere i (Ruled.inl p) = S.newPlane i p := rfl

/-- The neighbourhood of the new sphere on the plane at zero. -/
theorem newSphere_inr (p : ℂ × ℂ) : S.newSphere i (Ruled.inr p) = S.old i (S.arm i p) :=
  ruledGluing.desc_inr (S.newSphere_compat i) _

/-- The neighbourhood of the new sphere is an injective image of the total space. -/
theorem newSphere_injective : Function.Injective (S.newSphere i) :=
  ruledGluing.injective_desc (S.newSphere_compat i)
    ((S.newPlane_injective i).comp Plane.coe.injective)
    ((S.old_injective i).comp ((S.injective_arm i).comp Plane.coe.injective))
    fun x y h => by
      obtain ⟨h1, h2⟩ := (S.newPlane_eq_old_iff i).1 h
      exact ⟨h1, congrArg Plane.mk (S.injective_arm i h2)⟩

/-- The neighbourhood of the new sphere is a local diffeomorphism. -/
theorem isLocalDiffeomorph_newSphere :
    IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ (S.newSphere i) :=
  Manifold.OpenGluing.isLocalDiffeomorph_desc isSmooth_ruledGluing (S.newSphere_compat i)
    (S.isLocalDiffeomorph_newPlane i) fun x =>
      IsLocalDiffeomorphAt.comp _ _ (S.isLocalDiffeomorph_arm i x) (S.isLocalDiffeomorph_old i _)

/-- The neighbourhood of the new sphere preserves orientation. -/
theorem preserves_newSphere : Ruled.orientation.Preserves (S.newOrientation i) (S.newSphere i) :=
  Manifold.OpenGluing.preserves_desc isSmooth_ruledGluing_one Ruled.preserves_inl
    Ruled.preserves_inr (S.newSphere_compat i)
    ((S.isLocalDiffeomorph_newPlane i).contMDiff.of_le (by simp))
    (((S.isLocalDiffeomorph_old i).contMDiff.comp (S.isLocalDiffeomorph_arm i).contMDiff).of_le
      (by simp))
    (S.preserves_newPlane i)
    (S.preserves_old_comp i (S.isLocalDiffeomorph_arm i) (S.preserves_arm i))

/-- A point of the new sphere is the new point at `0` or lies on the old axis. -/
theorem newSphere_mem_zeroSection {x : Ruled} (hx : x ∈ Ruled.zeroSection) :
    S.newSphere i x = S.newPlane i (0, 0) ∨
      ∃ B, x = Ruled.inr (0, B) ∧ S.newSphere i x = S.old i (S.arm i (0, B)) := by
  rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · by_cases ha : a = 0
    · exact Or.inl (by rw [ha]; rfl)
    · refine Or.inr ⟨a⁻¹, Ruled.inl_eq_inr_iff.2 ⟨ha, by simp [blowup]⟩, ?_⟩
      rw [newSphere_inl, newPlane_of_ne _ _ (p := (a, (0 : ℂ))) ha]
      simp [blowup]
  · exact Or.inr ⟨b, rfl, S.newSphere_inr i _⟩

/-- The flow of the prolonged manifold. -/
def newFlow (u : ℝ) : S.Extended i → S.Extended i :=
  (S.gluing i).desc
    (fun x => S.newPlane i (scale (-(S.m i + 1 : ℕ)) ((S.m i + 1 : ℕ) + 1) u (Plane.coe x)))
    (fun x => S.old i (S.flow u x))

/-- The two descriptions of the flow agree. -/
theorem newFlow_compat (u : ℝ) (x : Plane) (hx : x ∈ (S.gluing i).U) :
    S.newPlane i (scale (-(S.m i + 1 : ℕ)) ((S.m i + 1 : ℕ) + 1) u (Plane.coe x)) =
      S.old i (S.flow u ((S.gluing i).σ x)) := by
  rw [mem_gluing_U] at hx
  rw [gluing_σ, S.flow_arm, newPlane_of_ne _ _ (by simpa [scale] using hx)]
  refine congrArg (S.old i) (congrArg (S.arm i) ?_)
  set m := S.m i
  have h1 : Real.exp (((m + 1 : ℕ) + 1 : ℤ) * u) * Real.exp ((-(m + 1 : ℕ) : ℤ) * u) ^ 2 =
      Real.exp ((-(m : ℤ) : ℤ) * u) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    push_cast
    ring_nf
  have h2 : (Real.exp ((-(m + 1 : ℕ) : ℤ) * u))⁻¹ = Real.exp (((m : ℤ) + 1 : ℤ) * u) := by
    rw [← Real.exp_neg]
    push_cast
    ring_nf
  simp only [blowup, scale, Prod.mk.injEq]
  rw [← h1, ← h2]
  push_cast
  constructor
  · ring
  · rw [mul_inv]

/-- The flow on the new plane. -/
theorem newFlow_newPlane (u : ℝ) (p : ℂ × ℂ) :
    S.newFlow i u (S.newPlane i p) =
      S.newPlane i (scale (-(S.m i + 1 : ℕ)) ((S.m i + 1 : ℕ) + 1) u p) :=
  rfl

/-- The flow on old points. -/
theorem newFlow_old (u : ℝ) (x : S.carrier) :
    S.newFlow i u (S.old i x) = S.old i (S.flow u x) :=
  (S.gluing i).desc_inr (S.newFlow_compat i u) x

/-- The flow is smooth. -/
theorem contMDiff_newFlow : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞
    (fun p : ℝ × S.Extended i => S.newFlow i p.1 p.2) := by
  refine Manifold.OpenGluing.contMDiff_uncurry (S.isSmooth_gluing i) ?_ ?_
  · have h : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℂ =>
        scale (-(S.m i + 1 : ℕ)) ((S.m i + 1 : ℕ) + 1) q.1 q.2 := by
      have he : ∀ r : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℂ × ℂ => ((Real.exp (r * q.1) : ℝ) : ℂ) :=
        fun r => Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst).exp
      exact ((he _).mul contDiff_snd.fst).prodMk ((he _).mul contDiff_snd.snd)
    exact (S.isLocalDiffeomorph_newPlane i).contMDiff.comp (Plane.contMDiff_mk.comp
      (h.contMDiff.comp (contMDiff_fst.prodMk_space (Plane.contMDiff_coe.comp contMDiff_snd))))
  · exact ((S.isLocalDiffeomorph_old i).contMDiff.comp S.contMDiff_flow).congr
      fun q => S.newFlow_old i q.1 q.2

/-- The map of the prolonged manifold to `ℂ³`. -/
def newVal (x : S.Extended i) (j : Fin 3) : ℂ :=
  (S.gluing i).desc
    (fun y => (Plane.coe y).1 ^ fstExp i (S.m i + 1) j * (Plane.coe y).2 ^ sndExp i (S.m i + 1) j *
      unit i j (transverse (S.m i + 1) (Plane.coe y)))
    (fun y => S.val y j) x

variable {i}

/-- The two descriptions of the map to `ℂ³` agree. -/
theorem newVal_compat (hi : S.m i < bound i) (j : Fin 3) (x : Plane)
    (hx : x ∈ (S.gluing i).U) :
    (Plane.coe x).1 ^ fstExp i (S.m i + 1) j * (Plane.coe x).2 ^ sndExp i (S.m i + 1) j *
        unit i j (transverse (S.m i + 1) (Plane.coe x)) = S.val ((S.gluing i).σ x) j := by
  rw [mem_gluing_U] at hx
  rw [gluing_σ, S.val_arm, transverse_blowup _ hx]
  obtain ⟨-, h1, h2⟩ := fstExp_succ hi j
  rw [h1]
  simp only [blowup, mul_pow, ← pow_mul, inv_pow]
  rw [← h2, pow_add]
  field_simp

/-- The map to `ℂ³` on the new plane. -/
theorem newVal_newPlane (p : ℂ × ℂ) (j : Fin 3) :
    S.newVal i (S.newPlane i p) j =
      p.1 ^ fstExp i (S.m i + 1) j * p.2 ^ sndExp i (S.m i + 1) j *
        unit i j (transverse (S.m i + 1) p) :=
  rfl

/-- The map to `ℂ³` on old points. -/
theorem newVal_old (hi : S.m i < bound i) (x : S.carrier) (j : Fin 3) :
    S.newVal i (S.old i x) j = S.val x j :=
  (S.gluing i).desc_inr (S.newVal_compat hi j) x

/-- The map to `ℂ³` is smooth. -/
theorem contMDiff_newVal (hi : S.m i < bound i) (j : Fin 3) :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℂ) ∞ (fun x => S.newVal i x j) := by
  refine Manifold.OpenGluing.contMDiff_desc (S.isSmooth_gluing i) (S.newVal_compat hi j) ?_
    (S.contMDiff_val j)
  refine ContDiff.contMDiff (f := fun p : ℂ × ℂ =>
    p.1 ^ fstExp i (S.m i + 1) j * p.2 ^ sndExp i (S.m i + 1) j *
      unit i j (transverse (S.m i + 1) p)) ?_ |>.comp Plane.contMDiff_coe
  have hu : ContDiff ℝ ∞ (fun τ : ℂ => unit i j τ) := by
    fin_cases i
    · exact (contDiff_id.sub contDiff_const).pow _
    · exact (contDiff_id.add contDiff_const).pow _
    · exact (contDiff_const.sub contDiff_id).pow _
  exact ((contDiff_fst.pow _).mul (contDiff_snd.pow _)).mul
    (hu.comp ((contDiff_fst.pow _).mul (contDiff_snd.pow _)))

end Stage

end EightResolution

end Manifold3
