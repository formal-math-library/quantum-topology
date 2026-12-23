/-
Manifolds covered by three-space with the translations along the core as deck group.
-/
import Canon.Lemmas.SeibergWitten.SpinorConjugation
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Manifolds covered like the solid torus

The open solid torus of core length `ℓ` is three-space divided by the translations by multiples
of `ℓ` along the first axis.  Let `Φ` be a local diffeomorphism of three-space onto a manifold
`M` whose fibres are the orbits of these translations.  A periodic function or field of
three-space descends to `M`, and `Φ` carries a periodic frame to the frame it descends to, so
derivatives along the frames, structure functions, directions and the pointwise equations go
over.

## Main definitions

* `SeibergWitten.SolidTorus.IsSolidTorusCover`: the covering maps.
* `SeibergWitten.SolidTorus.coverMap`, `SeibergWitten.SolidTorus.coverField`: descended functions
  and fields.

## Main results

* `SeibergWitten.SolidTorus.IsSolidTorusCover.structureFunction_cover`: the structure functions.
* `SeibergWitten.SolidTorus.IsSolidTorusCover.isLocalFrameOn_coverField`: the descended frame.
* `SeibergWitten.SolidTorus.IsSolidTorusCover.seibergWittenAt_cover`: the equations.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Function Manifold

noncomputable section

namespace SeibergWitten.SolidTorus

variable {ℓ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A local diffeomorphism of three-space onto a manifold whose fibres are the orbits of the
translations by multiples of `ℓ` along the first axis. -/
structure IsSolidTorusCover (I : ModelWithCorners ℝ E H) (ℓ : ℝ) (Φ : (Fin 3 → ℝ) → M) :
    Prop where
  /-- The core has positive length. -/
  period_pos : 0 < ℓ
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ
  /-- It is onto. -/
  surjective : Surjective Φ
  /-- Its fibres are the orbits. -/
  eq_iff : ∀ y z, Φ y = Φ z ↔ ∃ m : ℤ, z = y + Pi.single 0 ((m : ℝ) * ℓ)

/-- A periodic function of three-space on the manifold. -/
def coverMap {W : Type*} (Φ : (Fin 3 → ℝ) → M) (f : (Fin 3 → ℝ) → W) (x : M) : W :=
  f (invFun Φ x)

variable (I) in
/-- A periodic field of three-space on the manifold. -/
def coverField (Φ : (Fin 3 → ℝ) → M)
    (X : (y : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) (x : M) : TangentSpace I x :=
  (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ (invFun Φ x) (X (invFun Φ x)) : E)

/-- A periodic function takes one value on each orbit. -/
theorem periodic_apply_add_single {W : Type*} {f : (Fin 3 → ℝ) → W}
    (hf : Periodic f (Pi.single 0 ℓ)) (y : Fin 3 → ℝ) (m : ℤ) :
    f (y + Pi.single 0 ((m : ℝ) * ℓ)) = f y := by
  have h : (Pi.single 0 ((m : ℝ) * ℓ) : Fin 3 → ℝ) = m • Pi.single 0 ℓ := by
    rw [← Pi.single_smul, zsmul_eq_mul]
  rw [h]
  exact hf.zsmul m y

namespace IsSolidTorusCover

variable {Φ : (Fin 3 → ℝ) → M} (hΦ : IsSolidTorusCover I ℓ Φ)
include hΦ

theorem contMDiff : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ :=
  hΦ.isLocalDiffeomorph.contMDiff

theorem mdifferentiableAt (y : Fin 3 → ℝ) : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) I Φ y :=
  hΦ.contMDiff.mdifferentiableAt (by simp)

theorem add_single (y : Fin 3 → ℝ) (m : ℤ) : Φ (y + Pi.single 0 ((m : ℝ) * ℓ)) = Φ y :=
  ((hΦ.eq_iff y _).2 ⟨m, rfl⟩).symm

/-- The chosen point of a fibre. -/
theorem exists_invFun_eq (y : Fin 3 → ℝ) :
    ∃ m : ℤ, invFun Φ (Φ y) = y + Pi.single 0 ((m : ℝ) * ℓ) :=
  (hΦ.eq_iff y _).1 (invFun_eq ⟨y, rfl⟩).symm

theorem coverMap_apply {W : Type*} {f : (Fin 3 → ℝ) → W} (hf : Periodic f (Pi.single 0 ℓ))
    (y : Fin 3 → ℝ) : coverMap Φ f (Φ y) = f y := by
  obtain ⟨m, hm⟩ := hΦ.exists_invFun_eq y
  rw [coverMap, hm, periodic_apply_add_single hf]

/-- Tubes about the core have compact image. -/
theorem exists_compact_forall_mem (B : ℝ) : ∃ K : Set M, IsCompact K ∧
    ∀ y : Fin 3 → ℝ, y 1 ^ 2 + y 2 ^ 2 ≤ B → Φ y ∈ K := by
  set C : Set (Fin 3 → ℝ) := Icc ![0, -(|B| + 1), -(|B| + 1)] ![ℓ, |B| + 1, |B| + 1]
  refine ⟨Φ '' C, isCompact_Icc.image hΦ.contMDiff.continuous, fun y hy => ?_⟩
  refine ⟨y + Pi.single 0 (((-⌊y 0 / ℓ⌋ : ℤ) : ℝ) * ℓ), ?_, hΦ.add_single y _⟩
  have hB0 := abs_nonneg B
  have hB1 := le_abs_self B
  have h0 : 0 ≤ y 0 - ⌊y 0 / ℓ⌋ * ℓ ∧ y 0 - ⌊y 0 / ℓ⌋ * ℓ ≤ ℓ :=
    ⟨sub_nonneg.2 ((le_div_iff₀ hΦ.period_pos).1 (Int.floor_le _)), by
      linarith [((div_lt_iff₀ hΦ.period_pos).1 (Int.lt_floor_add_one (y 0 / ℓ))).le]⟩
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;>
    nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), h0.1, h0.2]

/-- The differential is periodic. -/
theorem mfderiv_add_single (y : Fin 3 → ℝ) (m : ℤ) (v : Fin 3 → ℝ) :
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ (y + Pi.single 0 ((m : ℝ) * ℓ)) v : E) =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y v := by
  set c : Fin 3 → ℝ := Pi.single 0 ((m : ℝ) * ℓ)
  have hT : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun z => z + c) y
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id y).add_const c)
  have h := ((hΦ.mdifferentiableAt (y + c)).hasMFDerivAt.comp y hT).mfderiv
  rw [show Φ ∘ (fun z => z + c) = Φ from funext fun z => hΦ.add_single z m] at h
  rw [h]
  rfl

theorem coverField_apply {X : (y : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y}
    (hX : Periodic (fun y => (X y : Fin 3 → ℝ)) (Pi.single 0 ℓ)) (y : Fin 3 → ℝ) :
    (coverField I Φ X (Φ y) : E) = mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (X y) := by
  obtain ⟨m, hm⟩ := hΦ.exists_invFun_eq y
  have h1 := periodic_apply_add_single hX y m
  refine (congrArg (fun z => (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ z (X z) : E)) hm).trans ?_
  refine (hΦ.mfderiv_add_single y m _).trans ?_
  exact congrArg (fun v : Fin 3 → ℝ => (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y v : E)) h1

/-- The differential is bijective. -/
theorem bijective_mfderiv (y : Fin 3 → ℝ) :
    Bijective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y) :=
  ((hΦ.isLocalDiffeomorph y).mfderivToContinuousLinearEquiv (by simp)).bijective

/-- Near a point the cover has a smooth inverse. -/
theorem exists_localInverse (y : Fin 3 → ℝ) :
    ∃ j : OpenPartialHomeomorph (Fin 3 → ℝ) M, y ∈ j.source ∧ EqOn j Φ j.source ∧
      ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ j j.source ∧
      ContMDiffOn I 𝓘(ℝ, Fin 3 → ℝ) ∞ j.symm j.target := by
  obtain ⟨Ψ, hy, hΨ⟩ := hΦ.isLocalDiffeomorph y
  exact ⟨Ψ.toOpenPartialHomeomorph, hy, fun z hz => (hΨ hz).symm, Ψ.contMDiffOn,
    Ψ.contMDiffOn_invFun⟩

/-- A descended function is smooth. -/
theorem contMDiff_coverMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin 3 → ℝ) → V} (hf : Periodic f (Pi.single 0 ℓ)) (hfs : ContDiff ℝ ∞ f) :
    ContMDiff I 𝓘(ℝ, V) ∞ (coverMap Φ f) := fun x => by
  obtain ⟨y, rfl⟩ := hΦ.surjective x
  obtain ⟨j, hy, hj, -, hjs⟩ := hΦ.exists_localInverse y
  have hjy : Φ y ∈ j.target := hj hy ▸ j.map_source hy
  refine (hfs.contMDiff.contMDiffAt.comp _
    (hjs.contMDiffAt (j.open_target.mem_nhds hjy))).congr_of_eventuallyEq ?_
  filter_upwards [j.open_target.mem_nhds hjy] with z hz
  conv_lhs => rw [← j.right_inv hz, hj (j.map_target hz), hΦ.coverMap_apply hf]
  rfl

variable [IsManifold I ∞ M]

/-- A descended field is smooth. -/
theorem contMDiff_coverField {X : (y : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y}
    (hX : Periodic (fun y => (X y : Fin 3 → ℝ)) (Pi.single 0 ℓ))
    (hXs : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent ∞
      fun y => (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ))) :
    ContMDiff I I.tangent ∞ fun x => (⟨x, coverField I Φ X x⟩ : TangentBundle I M) := fun x => by
  obtain ⟨y, rfl⟩ := hΦ.surjective x
  obtain ⟨j, hy, hj, -, hjs⟩ := hΦ.exists_localInverse y
  have hjy : Φ y ∈ j.target := hj hy ▸ j.map_source hy
  refine (((hΦ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hXs).contMDiffAt.comp _
    (hjs.contMDiffAt (j.open_target.mem_nhds hjy))).congr_of_eventuallyEq ?_
  filter_upwards [j.open_target.mem_nhds hjy] with z hz
  have hz' : Φ (j.symm z) = z := (hj (j.map_target hz)).symm.trans (j.right_inv hz)
  show (⟨z, coverField I Φ X z⟩ : TangentBundle I M) =
    ⟨Φ (j.symm z), mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ (j.symm z) (X (j.symm z))⟩
  conv_lhs => rw [← hz']
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (hΦ.coverField_apply hX (j.symm z)))

section Frame

variable {ι : Type*} {X : ι → (y : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y}

omit [IsManifold I ∞ M] in
/-- Derivatives along the descended frame, read on three-space. -/
theorem frameDeriv_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hX : ∀ i, Periodic (fun y => (X i y : Fin 3 → ℝ)) (Pi.single 0 ℓ))
    {g : M → V} {y : Fin 3 → ℝ} (hg : MDifferentiableAt I 𝓘(ℝ, V) g (Φ y)) (i : ι) :
    frameDeriv X i (g ∘ Φ) y = frameDeriv (fun i => coverField I Φ (X i)) i g (Φ y) := by
  unfold frameDeriv
  rw [mfderiv_comp y hg (hΦ.mdifferentiableAt y)]
  exact congrArg (mfderiv I 𝓘(ℝ, V) g (Φ y)) (hΦ.coverField_apply (hX i) y).symm

omit [IsManifold I ∞ M] in
/-- Derivatives of a descended function along the descended frame. -/
theorem frameDeriv_coverMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hX : ∀ i, Periodic (fun y => (X i y : Fin 3 → ℝ)) (Pi.single 0 ℓ))
    {f : (Fin 3 → ℝ) → V} (hf : Periodic f (Pi.single 0 ℓ)) (hfs : ContDiff ℝ ∞ f)
    (i : ι) (y : Fin 3 → ℝ) :
    frameDeriv (fun i => coverField I Φ (X i)) i (coverMap Φ f) (Φ y) = frameDeriv X i f y := by
  rw [← hΦ.frameDeriv_comp hX ((hΦ.contMDiff_coverMap hf hfs).mdifferentiableAt (by simp)) i,
    show coverMap Φ f ∘ Φ = f from funext (hΦ.coverMap_apply hf)]

/-- **The descended frame.** -/
theorem isLocalFrameOn_coverField
    (hX : ∀ i, Periodic (fun y => (X i y : Fin 3 → ℝ)) (Pi.single 0 ℓ))
    (h : IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ X univ) :
    IsLocalFrameOn I E ∞ (fun i => coverField I Φ (X i)) univ where
  linearIndependent {x} _ := by
    obtain ⟨y, rfl⟩ := hΦ.surjective x
    have h' := (h.linearIndependent (mem_univ y)).map'
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y).toLinearMap
      (LinearMap.ker_eq_bot.2 (hΦ.bijective_mfderiv y).injective)
    rwa [show (fun i => coverField I Φ (X i) (Φ y)) =
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y).toLinearMap ∘ fun i => X i y from
        funext fun i => hΦ.coverField_apply (hX i) y]
  generating {x} _ := by
    obtain ⟨y, rfl⟩ := hΦ.surjective x
    intro v _
    obtain ⟨w, rfl⟩ := (hΦ.bijective_mfderiv y).surjective v
    have h' := Submodule.mem_map_of_mem
      (f := (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y).toLinearMap)
      (h.generating (mem_univ y) (Submodule.mem_top (x := w)))
    rw [Submodule.map_span, ← range_comp] at h'
    rwa [show (fun i => coverField I Φ (X i) (Φ y)) =
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y).toLinearMap ∘ fun i => X i y from
        funext fun i => hΦ.coverField_apply (hX i) y]
  contMDiffOn i := (hΦ.contMDiff_coverField (hX i)
    (contMDiffOn_univ.1 (h.contMDiffOn i))).contMDiffOn

end Frame

section Equations

variable {X : Fin 3 → (y : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y}
  (hX : ∀ i, Periodic (fun y => (X i y : Fin 3 → ℝ)) (Pi.single 0 ℓ))
  {u : (y : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y}
  {hXf : IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ X univ}
  {he : IsLocalFrameOn I E ∞ (fun i => coverField I Φ (X i)) univ}
include hX

/-- The cover keeps the coordinates in the frames. -/
theorem coeff_mfderiv (y : Fin 3 → ℝ) (k : Fin 3) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) :
    he.coeff k (Φ y) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y v) = hXf.coeff k y v := by
  set D := mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y
  set b' := hXf.toBasisAt (mem_univ y)
  set b := he.toBasisAt (mem_univ (Φ y))
  have h : b.coord k ∘ₗ D.toLinearMap = b'.coord k := b'.ext fun i => by
    have h1 : D (b' i) = b i := by
      rw [IsLocalFrameOn.toBasisAt_coe, IsLocalFrameOn.toBasisAt_coe]
      exact (hΦ.coverField_apply (hX i) y).symm
    simp [LinearMap.comp_apply, h1, Finsupp.single_apply]
  have h2 := LinearMap.congr_fun h v
  simpa [IsLocalFrameOn.coeff, b, b'] using h2

/-- A field has the coordinates of any lift. -/
theorem direction_eq (w : (x : M) → TangentSpace I x) (y : Fin 3 → ℝ)
    (hw : (w (Φ y) : E) = mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (u y)) :
    direction he w (Φ y) = direction hXf u y := by
  have h : ∀ k, he.coeff k (Φ y) (w (Φ y)) = hXf.coeff k y (u y) := fun k => by
    rw [← hΦ.coeff_mfderiv hX y k]
    exact congrArg (he.coeff k (Φ y)) hw
  simp only [direction, h]

/-- **Structure functions agree.** -/
theorem structureFunction_cover [FiniteDimensional ℝ E] (y : Fin 3 → ℝ) (i k l : Fin 3) :
    structureFunction he i k l (Φ y) = structureFunction hXf i k l y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hinv : ∀ z, (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ z).IsInvertible := fun z =>
    ⟨(hΦ.isLocalDiffeomorph z).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have hpull : ∀ m, VectorField.mpullback 𝓘(ℝ, Fin 3 → ℝ) I Φ (coverField I Φ (X m)) = X m :=
    fun m => funext fun z => by
      rw [VectorField.mpullback_apply]
      exact (congrArg (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ z).inverse
        (hΦ.coverField_apply (hX m) z)).trans ((hinv z).inverse_apply_self _)
  have hd : ∀ m, MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun x => (⟨x, coverField I Φ (X m) x⟩ : TangentBundle I M)) (Φ y) := fun m =>
    ((he.contMDiffAt isOpen_univ (mem_univ _) m).mdifferentiableAt (by simp))
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have h := VectorField.mpullback_mlieBracket (hd i) (hd k) hΦ.contMDiff.contMDiffAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  rw [hpull i, hpull k, VectorField.mpullback_apply] at h
  unfold structureFunction
  rw [← hΦ.coeff_mfderiv hX (he := he) (hXf := hXf) y l, ← h, (hinv y).self_apply_inverse]

/-- The divergences agree. -/
theorem frameDivergence_cover [FiniteDimensional ℝ E] (y : Fin 3 → ℝ) (i : Fin 3) :
    frameDivergence he i (Φ y) = frameDivergence hXf i y := by
  simp only [frameDivergence, hΦ.structureFunction_cover hX (hXf := hXf)]

/-- **The equations at a point** of the manifold are those at any lift. -/
theorem seibergWittenAt_cover [FiniteDimensional ℝ E] {w : (x : M) → TangentSpace I x}
    (hw : ContMDiff I I.tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle I M)) ∧ ∀ x, w x ≠ 0)
    (hdir : ∀ z, direction he w (Φ z) = direction hXf u z)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {η' : (y : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y [⋀^Fin 2]→L[ℝ] ℝ}
    (y : Fin 3 → ℝ)
    (hη : ∀ k, η (Φ y) ![coverField I Φ (X (k + 1)) (Φ y), coverField I Φ (X (k + 2)) (Φ y)] =
      η' y ![X (k + 1) y, X (k + 2) y])
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    seibergWittenAt he w η (Φ y) J = seibergWittenAt hXf u η' y J := by
  have hS := hΦ.structureFunction_cover hX (hXf := hXf) (he := he) y
  have hspin : ∀ i, spinCoeff he i (Φ y) = spinCoeff hXf i y := fun i => by
    simp only [spinCoeff, frameLeviCivitaCoeff, hS]
    rfl
  have hw' := contMDiff_direction he w hw.1 hw.2
  have hd : ∀ i, frameDeriv (fun i => coverField I Φ (X i)) i (direction he w) (Φ y) =
      frameDeriv X i (direction hXf u) y := fun i => by
    rw [← hΦ.frameDeriv_comp hX (hw'.mdifferentiableAt (by simp)) i]
    exact congrArg (frameDeriv X i · y) (funext hdir)
  have hdI : ∀ i, frameDeriv (fun i => coverField I Φ (X i)) i
      (fun x => imQ (direction he w x)) (Φ y) =
      frameDeriv X i (fun z => imQ (direction hXf u z)) y := fun i => by
    have hg : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun x => imQ (direction he w x)) (Φ y) :=
      (imQCLM.contMDiff.comp hw').mdifferentiableAt (by simp)
    rw [← hΦ.frameDeriv_comp hX hg i]
    exact congrArg (frameDeriv X i · y) (funext fun z => congrArg imQ (hdir z))
  refine Prod.ext ?_ (funext fun k => ?_) <;>
    simp only [seibergWittenAt, dirac, spinorDeriv, curvature, hS, hspin, hd, hdI, hdir, hη]

end Equations

end IsSolidTorusCover

end SeibergWitten.SolidTorus

end
