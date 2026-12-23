import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Slice
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SmoothTuple.Differential
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TupleDegree.Cone
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.WordDegree.Squash

/-!
# The degree of a map of tuples in `SU(2)` on an open set over a target

A map `φ` of tuples in `SU(2)` extends radially to tuples of non-zero quaternions, and its degree
on an open set over a target is the degree at zero of the extension. It counts regular solutions
with the signs of `Canon.CassonHeegaard.differentialMatrix`, is additive and local, and is kept by
smooth homotopies of the map, the target and the set with compact set of solutions.

## Main definitions

* `Canon.CassonHeegaard.direction`, `Canon.CassonHeegaard.tupleDegree`

## Main results

* `Canon.CassonHeegaard.tupleDegree_eq_finsum`
* `Canon.CassonHeegaard.tupleDegree_eq_of_homotopy`
* `Canon.CassonHeegaard.exists_regular_near`, `Canon.CassonHeegaard.eventually_tupleDegree_eq`
-/

noncomputable section

open Set Quaternion Filter Topology
open scoped ContDiff Quaternion

namespace Canon.CassonHeegaard

variable {ι : Type*}

/-- A tuple in `SU(2)` as a tuple of quaternions. -/
def quaternionTuple (u : SUTwoTuple ι) : ι → ℍ[ℝ] := fun j => toQuaternion (u j)

theorem quaternionTuple_ne_zero (u : SUTwoTuple ι) (j : ι) : quaternionTuple u j ≠ 0 :=
  toQuaternion_ne_zero _

theorem norm_quaternionTuple (u : SUTwoTuple ι) (j : ι) : ‖quaternionTuple u j‖ = 1 :=
  norm_toQuaternion _

theorem continuous_toQuaternion : Continuous toQuaternion :=
  (LinearMap.continuous_of_finiteDimensional rowQuaternion).comp
    ((continuous_subtype_val.matrix_elem 0 0).prodMk (continuous_subtype_val.matrix_elem 0 1))

theorem continuous_quaternionTuple : Continuous (quaternionTuple (ι := ι)) :=
  continuous_pi fun j => continuous_toQuaternion.comp (continuous_apply j)

theorem injective_quaternionTuple : Function.Injective (quaternionTuple (ι := ι)) := fun _ _ h =>
  funext fun j => toQuaternion_injective (congrFun h j)

/-- The tuple in `SU(2)` of the directions of a tuple of quaternions. -/
def direction (x : ι → ℍ[ℝ]) : SUTwoTuple ι :=
  fun j => Function.invFun toQuaternion (unitize (x j))

theorem quaternionTuple_direction {x : ι → ℍ[ℝ]} (hx : ∀ j, x j ≠ 0) :
    quaternionTuple (direction x) = fun j => unitize (x j) :=
  funext fun j => Function.invFun_eq (exists_toQuaternion_eq (norm_unitize (hx j)))

theorem direction_quaternionTuple (u : SUTwoTuple ι) : direction (quaternionTuple u) = u :=
  funext fun j => by
    rw [direction, quaternionTuple, unitize_of_norm_eq_one (norm_toQuaternion _),
      Function.leftInverse_invFun toQuaternion_injective]

theorem quaternionTuple_direction_of_norm {x : ι → ℍ[ℝ]} (hx : ∀ j, ‖x j‖ = 1) :
    quaternionTuple (direction x) = x := by
  rw [quaternionTuple_direction fun j e => by simpa [e] using hx j]
  exact funext fun j => unitize_of_norm_eq_one (hx j)

theorem entries_direction {x : ι → ℍ[ℝ]} (hx : ∀ j, x j ≠ 0) :
    entries (direction x) = fun j => quaternionEntries (unitize (x j)) := by
  funext j r s
  rw [← show quaternionTuple (direction x) j = unitize (x j) from
    congrFun (quaternionTuple_direction hx) j]
  exact (quaternionEntries_toQuaternion _ r s).symm

/-- The extension of a map of tuples to tuples of quaternions through the directions. -/
def quaternionExtension (φ : SUTwoTuple ι → SUTwoTuple ι) (x : ι → ℍ[ℝ]) : ι → ℍ[ℝ] :=
  quaternionTuple (φ (direction x))

variable [Fintype ι]

theorem isOpen_nonzero : IsOpen {x : ι → ℍ[ℝ] | ∀ j, x j ≠ 0} := by
  simp only [ne_eq, ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_ne_fun (continuous_apply j) continuous_const

theorem continuousAt_direction {x : ι → ℍ[ℝ]} (hx : ∀ j, x j ≠ 0) :
    ContinuousAt direction x := by
  have he : Topology.IsInducing (entries (ι := ι)) :=
    Topology.IsInducing.piMap fun _ => Topology.IsInducing.subtypeVal
  refine he.continuousAt_iff.2 ?_
  refine ContinuousAt.congr ?_
    (eventually_of_mem (isOpen_nonzero.mem_nhds hx) fun y hy => (entries_direction hy).symm)
  exact continuousAt_pi.2 fun j =>
    (LinearMap.continuous_of_finiteDimensional quaternionEntries).continuousAt.comp
      (((contDiffAt_unitize (hx j)).continuousAt).comp (f := fun y : ι → ℍ[ℝ] => y j)
        (continuous_apply j).continuousAt)

/-- A smooth map of tuples is continuous. -/
theorem IsSmoothFamily.continuous {φ : SUTwoTuple ι → SUTwoTuple ι}
    (hφ : IsSmoothFamily fun _ => φ) : Continuous φ :=
  hφ.continuous_uncurry.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)

/-- The tuples of non-zero quaternions whose directions lie in a set. -/
def coneOver (W : Set (SUTwoTuple ι)) : Set (ι → ℍ[ℝ]) :=
  {x | (∀ j, x j ≠ 0) ∧ direction x ∈ W}

theorem isOpen_coneOver {W : Set (SUTwoTuple ι)} (hW : IsOpen W) : IsOpen (coneOver W) :=
  (ContinuousOn.isOpen_inter_preimage (fun _ hx => (continuousAt_direction hx).continuousWithinAt)
    isOpen_nonzero hW)

theorem contDiffAt_quaternionExtension {φ : ℝ → SUTwoTuple ι → SUTwoTuple ι}
    (hφ : IsSmoothFamily φ) {p : ℝ × (ι → ℍ[ℝ])} (hp : ∀ j, p.2 j ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (ι → ℍ[ℝ]) => quaternionExtension (φ q.1) q.2) p := by
  obtain ⟨F, hF, hFφ⟩ := isSmoothFamily_iff.1 hφ
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × (ι → ℍ[ℝ]) =>
      (q.1, fun j => quaternionEntries (unitize (q.2 j)))) p :=
    contDiffAt_fst.prodMk (contDiffAt_pi.2 fun j =>
      (quaternionEntries.toContinuousLinearMap.contDiff.contDiffAt.comp p
        ((contDiffAt_unitize (hp j)).comp p
          ((contDiff_apply ℝ ℍ[ℝ] j).contDiffAt.comp p contDiffAt_snd))))
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × (ι → ℍ[ℝ]) => fun i => rowQuaternion
      (F q.1 (fun j => quaternionEntries (unitize (q.2 j))) i 0 0,
        F q.1 (fun j => quaternionEntries (unitize (q.2 j))) i 0 1)) p := by
    refine contDiffAt_pi.2 fun i => rowQuaternion.toContinuousLinearMap.contDiff.contDiffAt.comp p ?_
    have h := contDiffAt_pi.1 (contDiffAt_pi.1 (contDiffAt_pi.1 (hF.contDiffAt.comp p h1) i) 0)
    exact (h 0).prodMk (h 1)
  refine h2.congr_of_eventuallyEq
    (eventually_of_mem ((isOpen_nonzero.preimage continuous_snd).mem_nhds hp) fun q hq =>
      funext fun i => ?_)
  simp only []
  rw [← entries_direction hq, hFφ]
  rfl

variable {φ ψ : SUTwoTuple ι → SUTwoTuple ι} {W V : Set (SUTwoTuple ι)} {c : SUTwoTuple ι}

/-- The degree of `φ` on `W` over `c`. -/
def tupleDegree (φ : SUTwoTuple ι → SUTwoTuple ι) (W : Set (SUTwoTuple ι)) (c : SUTwoTuple ι) : ℤ :=
  zeroDegree (coneInCoords (quaternionExtension φ) (quaternionTuple c))
    (realCoords.symm ⁻¹' coneOver W)

theorem contDiffAt_quaternionExtension_const (hφ : IsSmoothFamily fun _ => φ) {x : ι → ℍ[ℝ]}
    (hx : ∀ j, x j ≠ 0) : ContDiffAt ℝ ∞ (quaternionExtension φ) x :=
  (contDiffAt_quaternionExtension hφ (p := ((0 : ℝ), x)) hx).comp x
    (contDiffAt_const.prodMk contDiffAt_id)

omit [Fintype ι] in
theorem unitSolutions_eq (φ : SUTwoTuple ι → SUTwoTuple ι) (W : Set (SUTwoTuple ι))
    (c : SUTwoTuple ι) :
    {x | x ∈ coneOver W ∧ (∀ j, ‖x j‖ = 1) ∧ quaternionExtension φ x = quaternionTuple c} =
      quaternionTuple '' (W ∩ φ ⁻¹' {c}) := by
  ext x
  constructor
  · rintro ⟨⟨-, hW⟩, hx, he⟩
    exact ⟨direction x, ⟨hW, injective_quaternionTuple he⟩, quaternionTuple_direction_of_norm hx⟩
  · rintro ⟨u, ⟨hu, hφu⟩, rfl⟩
    exact ⟨⟨quaternionTuple_ne_zero u, by rwa [direction_quaternionTuple]⟩,
      norm_quaternionTuple u, by rw [quaternionExtension, direction_quaternionTuple, hφu]⟩

omit [Fintype ι] in
theorem isCompact_unitSolutions (hc : IsCompact (W ∩ φ ⁻¹' {c})) :
    IsCompact {x | x ∈ coneOver W ∧ (∀ j, ‖x j‖ = 1) ∧
      quaternionExtension φ x = quaternionTuple c} := by
  rw [unitSolutions_eq]
  exact hc.image continuous_quaternionTuple

variable [DecidableEq ι]

/-- The sign of the extension at a tuple is that of the differential. -/
theorem sign_det_fderiv_quaternionExtension (hφ : IsSmoothFamily fun _ => φ) (u : SUTwoTuple ι)
    (b : ι → ℍ[ℝ]) :
    SignType.sign (fderiv ℝ (coneMap (quaternionExtension φ) b) (quaternionTuple u)).det =
      SignType.sign (differentialMatrix φ u).det := by
  refine sign_det_fderiv_coneMap (norm_quaternionTuple u) (norm_quaternionTuple _)
    ((contDiffAt_quaternionExtension_const hφ (quaternionTuple_ne_zero u)).differentiableAt (by simp))
    (fun j r hr => ?_) _ fun j l i => ?_
  · refine congrArg (fun y => quaternionTuple (φ y)) (funext fun k => ?_)
    rcases eq_or_ne k j with rfl | hk <;> simp [direction, unitize_smul hr, *]
  set c := fun s => φ (Function.update u j (u j * oneParameter l s)) with hc
  have e : ∀ s, Function.update (quaternionTuple u) j (unitCurve (quaternionTuple u j) l s) =
      quaternionTuple (Function.update u j (u j * oneParameter l s)) := fun s => funext fun k => by
    rcases eq_or_ne k j with rfl | hk
    · simp [quaternionTuple, unitCurve, toQuaternion_oneParameter]
    · simp [quaternionTuple, hk]
  have ht : ∀ k, ∃ D, HasTangent (fun s => c s k) D :=
    hφ.hasTangents_comp 0 (hasTangents_update u j l)
  choose D hD using ht
  have h0 : c 0 = φ u := by simp [hc, oneParameter_zero]
  have ev : (fun n => differentialMatrix φ u (i, n) (j, l)) =
      CharacterVariety.toCoords (star (c 0 i : Matrix (Fin 2) (Fin 2) ℂ) * D i) :=
    funext fun n => velocity_eq hD i n
  rw [ev, show quaternionExtension φ (quaternionTuple u) i = toQuaternion (c 0 i) by
    rw [quaternionExtension, direction_quaternionTuple, h0]; rfl]
  refine (hD i).hasDerivAt_toQuaternion.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [e, quaternionExtension, direction_quaternionTuple]
  rfl

/-- Regular solutions are finitely many, and the degree is the sum of their signs. -/
theorem tupleDegree_eq_finsum (hW : IsOpen W) (hφ : IsSmoothFamily fun _ => φ)
    (hc : IsCompact (W ∩ φ ⁻¹' {c}))
    (hreg : ∀ u ∈ W, φ u = c → (differentialMatrix φ u).det ≠ 0) :
    (W ∩ φ ⁻¹' {c}).Finite ∧ tupleDegree φ W c =
      ∑ᶠ u ∈ W ∩ φ ⁻¹' {c}, (SignType.sign (differentialMatrix φ u).det : ℤ) := by
  obtain ⟨hfin, hdeg⟩ := zeroDegree_coneInCoords_eq_finsum (isOpen_coneOver hW)
    (fun x hx => hx.1) (fun x hx => contDiffAt_quaternionExtension_const hφ hx.1)
    (fun x _ i => norm_quaternionTuple (φ (direction x)) i) (norm_quaternionTuple c)
    (isCompact_unitSolutions hc) fun x hxD hx he hdet => by
      obtain ⟨u, ⟨hu, hφu⟩, rfl⟩ : x ∈ quaternionTuple '' (W ∩ φ ⁻¹' {c}) :=
        unitSolutions_eq φ W c ▸ ⟨hxD, hx, he⟩
      exact hreg u hu hφu (sign_eq_zero_iff.1 (by
        rw [← sign_det_fderiv_quaternionExtension hφ u (quaternionTuple c), hdet, sign_zero]))
  rw [unitSolutions_eq] at hfin hdeg
  refine ⟨hfin.of_finite_image injective_quaternionTuple.injOn, ?_⟩
  rw [tupleDegree, hdeg, finsum_mem_image injective_quaternionTuple.injOn]
  simp only [sign_det_fderiv_quaternionExtension hφ]

omit [DecidableEq ι]

/-- The degree depends only on the values on the set. -/
theorem tupleDegree_congr (hW : IsOpen W) (h : EqOn φ ψ W) :
    tupleDegree φ W c = tupleDegree ψ W c :=
  zeroDegree_congr (isOpen_realCoords_preimage (isOpen_coneOver hW)) fun z hz => by
    simp only [coneInCoords]
    congr 1
    funext i
    simp only [coneMap, quaternionExtension, h hz.2]

theorem inter_extension_subset (hVW : W ∩ φ ⁻¹' {c} ⊆ V) :
    realCoords.symm ⁻¹' coneOver W ∩
      coneInCoords (quaternionExtension φ) (quaternionTuple c) ⁻¹' {0} ⊆
        realCoords.symm ⁻¹' coneOver V := by
  rw [inter_coneInCoords_preimage (f := quaternionExtension φ) (D := coneOver W) (fun x _ i => norm_quaternionTuple (φ (direction x)) i)
    (norm_quaternionTuple c), unitSolutions_eq]
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨by simpa using quaternionTuple_ne_zero u,
    by simpa [direction_quaternionTuple] using hVW hu⟩

theorem contDiffOn_extension (hφ : IsSmoothFamily fun _ => φ) (W : Set (SUTwoTuple ι)) :
    ContDiffOn ℝ 2 (coneInCoords (quaternionExtension φ) (quaternionTuple c))
      (realCoords.symm ⁻¹' coneOver W) :=
  contDiffOn_coneInCoords_const (fun _ hx => hx.1)
    fun _ hx => contDiffAt_quaternionExtension_const hφ hx.1

theorem isCompact_inter_extension (hc : IsCompact (W ∩ φ ⁻¹' {c})) :
    IsCompact (realCoords.symm ⁻¹' coneOver W ∩
      coneInCoords (quaternionExtension φ) (quaternionTuple c) ⁻¹' {0}) :=
  isCompact_inter_coneInCoords (fun x _ i => norm_quaternionTuple (φ (direction x)) i)
    (norm_quaternionTuple c) (isCompact_unitSolutions hc)

/-- The degree depends only on an open set holding the solutions. -/
theorem tupleDegree_mono (hW : IsOpen W) (hV : IsOpen V) (hVW : V ⊆ W)
    (hφ : IsSmoothFamily fun _ => φ) (hc : IsCompact (W ∩ φ ⁻¹' {c}))
    (hz : W ∩ φ ⁻¹' {c} ⊆ V) : tupleDegree φ W c = tupleDegree φ V c :=
  zeroDegree_mono (isOpen_realCoords_preimage (isOpen_coneOver hW)) (contDiffOn_extension hφ W)
    (isCompact_inter_extension hc) (isOpen_realCoords_preimage (isOpen_coneOver hV))
    (preimage_mono fun _ hx => ⟨hx.1, hVW hx.2⟩) (inter_extension_subset hz)

/-- The degree is additive. -/
theorem tupleDegree_union (hW : IsOpen W) (hV : IsOpen V) (hd : Disjoint W V)
    (hφ : IsSmoothFamily fun _ => φ) (hc : IsCompact ((W ∪ V) ∩ φ ⁻¹' {c})) :
    tupleDegree φ (W ∪ V) c = tupleDegree φ W c + tupleDegree φ V c := by
  have e : realCoords.symm ⁻¹' coneOver (W ∪ V) =
      realCoords.symm ⁻¹' coneOver W ∪ (realCoords (ι := ι)).symm ⁻¹' coneOver V := by
    ext z; exact and_or_left
  have h := contDiffOn_extension (c := c) hφ (W ∪ V)
  have hK := isCompact_inter_extension hc
  rw [tupleDegree, e]
  rw [e] at h hK
  exact zeroDegree_union (isOpen_realCoords_preimage (isOpen_coneOver hW))
    (isOpen_realCoords_preimage (isOpen_coneOver hV))
    (Disjoint.preimage _ (disjoint_left.2 fun x hx hy => disjoint_left.1 hd hx.2 hy.2)) h hK

theorem contDiff_quaternionTuple_of_isSmoothFamily {γ : ℝ → SUTwoTuple ι}
    (hγ : IsSmoothFamily fun t (_ : SUTwoTuple ι) => γ t) :
    ContDiff ℝ ∞ fun t => quaternionTuple (γ t) := by
  obtain ⟨F, hF, hFγ⟩ := isSmoothFamily_iff.1 hγ
  refine contDiff_pi.2 fun i => rowQuaternion.toContinuousLinearMap.contDiff.comp ?_
  have h1 : ∀ r s, ContDiff ℝ ∞ fun t => (γ t i : Matrix (Fin 2) (Fin 2) ℂ) r s := fun r s => by
    have e : (fun t => (γ t i : Matrix (Fin 2) (Fin 2) ℂ) r s) =
        fun t => Function.uncurry F (t, entries fun _ : ι => (1 : SUTwoGroup)) i r s :=
      funext fun t =>
          (congrFun (congrFun (congrFun (hFγ t fun _ : ι => (1 : SUTwoGroup)) i) r) s).symm
    rw [e]
    exact contDiff_pi.1 (contDiff_pi.1 (contDiff_pi.1
      (hF.comp (contDiff_id.prodMk contDiff_const)) i) r) s
  exact (h1 0 0).prodMk (h1 0 1)

/-- A homotopy of the map, the target and the set with compact solutions keeps the degree. -/
theorem tupleDegree_eq_of_homotopy {Φ : ℝ → SUTwoTuple ι → SUTwoTuple ι}
    {γ : ℝ → SUTwoTuple ι} {𝒲 : Set (ℝ × SUTwoTuple ι)} (hΦ : IsSmoothFamily Φ)
    (hγ : ContDiff ℝ ∞ fun t => quaternionTuple (γ t)) (h𝒲 : IsOpen 𝒲)
    (hc : IsCompact {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p ∈ 𝒲 ∧ Φ p.1 p.2 = γ p.1}) :
    tupleDegree (Φ 0) (Prod.mk 0 ⁻¹' 𝒲) (γ 0) = tupleDegree (Φ 1) (Prod.mk 1 ⁻¹' 𝒲) (γ 1) := by
  set P : Set (ℝ × (ι → ℍ[ℝ])) := {p | (∀ j, p.2 j ≠ 0) ∧ (p.1, direction p.2) ∈ 𝒲} with hP
  have hPo : IsOpen P := ContinuousOn.isOpen_inter_preimage (fun p hp =>
    (continuous_fst.continuousAt.prodMk
      ((continuousAt_direction hp).comp continuous_snd.continuousAt)).continuousWithinAt)
    (isOpen_nonzero.preimage continuous_snd) h𝒲
  refine zeroDegree_coneInCoords_eq_of_homotopy (G := fun t => quaternionExtension (Φ t))
    (γ := fun t => quaternionTuple (γ t)) hPo (fun p hp => hp.1)
    (fun p hp => contDiffAt_quaternionExtension hΦ hp.1) (fun p _ i => norm_quaternionTuple _ i) hγ
    (fun t i => norm_quaternionTuple _ i) ?_
  convert hc.image (continuous_fst.prodMk (continuous_quaternionTuple.comp continuous_snd))
    using 1
  ext ⟨t, x⟩
  constructor
  · rintro ⟨⟨-, hW⟩, ht, hx, he⟩
    exact ⟨(t, direction x), ⟨ht, hW, injective_quaternionTuple he⟩,
      Prod.ext rfl (quaternionTuple_direction_of_norm hx)⟩
  · rintro ⟨⟨t', u⟩, ⟨ht, hW, he⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨⟨quaternionTuple_ne_zero u, by simpa [direction_quaternionTuple] using hW⟩, ht,
      norm_quaternionTuple _, by
        simp only [Function.comp_apply, quaternionExtension, direction_quaternionTuple]
        exact congrArg quaternionTuple he⟩

/-- Multiplication of each member by a number. -/
def scaleEach (r : ι → ℝ) : (ι → ℍ[ℝ]) →L[ℝ] (ι → ℍ[ℝ]) :=
  ContinuousLinearMap.pi fun j => r j • ContinuousLinearMap.proj j

omit [Fintype ι] in
theorem det_comp (f g : (ι → ℍ[ℝ]) →L[ℝ] (ι → ℍ[ℝ])) : (f ∘L g).det = f.det * g.det :=
  LinearMap.det_comp _ _

omit [Fintype ι] in
theorem det_scaleEach_ne_zero {r : ι → ℝ} (hr : ∀ j, r j ≠ 0) : (scaleEach r).det ≠ 0 := by
  intro h
  have h1 : scaleEach r ∘L scaleEach (fun j => (r j)⁻¹) = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun x => funext fun j => by simp [scaleEach, hr j]
  have := congrArg (fun f : (ι → ℍ[ℝ]) →L[ℝ] (ι → ℍ[ℝ]) => f.det) h1
  simp only [det_comp, h, zero_mul] at this
  exact zero_ne_one (this.trans LinearMap.det_id)

/-- Regular values are dense. -/
theorem exists_regular_near [DecidableEq ι] (hW : IsOpen W) (hφ : IsSmoothFamily fun _ => φ)
    {O : Set (SUTwoTuple ι)} (hO : O ∈ 𝓝 c) :
    ∃ c' ∈ O, ∀ u ∈ W, φ u = c' → (differentialMatrix φ u).det ≠ 0 := by
  set G := coneMap (quaternionExtension φ) 0 with hG
  have hGd : ∀ x ∈ coneOver W, DifferentiableAt ℝ G x := fun x hx => by
    have h := contDiffAt_coneMap (E := ℝ) (f := fun _ => quaternionExtension φ)
      (c := fun _ => (0 : ι → ℍ[ℝ])) (p := ((0 : ℝ), x)) hx.1
      (contDiffAt_quaternionExtension hφ (p := ((0 : ℝ), x)) hx.1) contDiff_const
    exact (h.comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hU := isOpen_realCoords_preimage (isOpen_coneOver hW)
  have hF : ContDiffOn ℝ 2 (coneInCoords (quaternionExtension φ) 0)
      (realCoords.symm ⁻¹' coneOver W) :=
    contDiffOn_coneInCoords_const (fun _ hx => hx.1)
      fun _ hx => contDiffAt_quaternionExtension_const hφ hx.1
  obtain ⟨O', hO'O, hO'o, hcO'⟩ := mem_nhds_iff.1 hO
  obtain ⟨y, hy, hreg⟩ := exists_regular_mem hU hF
    (isOpen_realCoords_preimage (isOpen_coneOver hO'o))
    ⟨realCoords (quaternionTuple c), by
      simpa [coneOver, quaternionTuple_ne_zero, direction_quaternionTuple] using hcO'⟩
  set z := realCoords.symm y with hzdef
  have hz : ∀ j, z j ≠ 0 := hy.1
  refine ⟨direction z, hO'O hy.2, fun u hu hφu hdet => ?_⟩
  set x := quaternionTuple u with hxdef
  set r := fun j => ‖z j‖ with hr
  have hrpos : ∀ j, 0 < r j := fun j => norm_pos_iff.2 (hz j)
  set S := scaleEach r with hS
  have hSx : ∀ (y : ι → ℍ[ℝ]), S y = fun j => r j • y j := fun y => rfl
  have hxD : x ∈ coneOver W := ⟨quaternionTuple_ne_zero u, by
    rwa [hxdef, direction_quaternionTuple]⟩
  have hcomm : ∀ y, G (S y) = S (G y) := fun y => by
    have e : direction (S y) = direction y := funext fun j => by
      simp [direction, hSx, unitize_smul (hrpos j)]
    funext i
    simp only [hG, coneMap, quaternionExtension, e]
    simp only [hSx, coneMap, quaternionExtension, Pi.zero_apply, sub_zero, smul_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos (hrpos i)]
  have hSxD : S x ∈ coneOver W := ⟨fun j => by
      simpa [hSx] using ⟨(hrpos j).ne', hxD.1 j⟩,
    by
      rw [show direction (S x) = direction x from funext fun j => by
        simp [direction, hSx, unitize_smul (hrpos j)]]
      exact hxD.2⟩
  have hval : G (S x) = z := funext fun i => by
    rw [hcomm, hSx]
    simp only [hG, coneMap, quaternionExtension, hxdef, direction_quaternionTuple, hφu,
      Pi.zero_apply, sub_zero]
    rw [show quaternionTuple (direction z) i = unitize (z i) from
      congrFun (quaternionTuple_direction hz) i]
    simp [unitize, hr, norm_toQuaternion, quaternionTuple, hz i]
  have hne := hreg (realCoords (S x)) (by simpa using hSxD) (by
    simp [coneInCoords, ← hG, hval, hzdef])
  rw [show (fderiv ℝ (coneInCoords (quaternionExtension φ) 0) (realCoords (S x))).det =
    (fderiv ℝ G (S x)).det from det_fderiv_conj realCoords (hGd _ hSxD)] at hne
  have hchain := ((hGd _ hSxD).hasFDerivAt.comp x S.hasFDerivAt).unique
    ((S.hasFDerivAt.comp x (hGd _ hxD).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun y => hcomm y))
  have hd := congrArg (fun f : (ι → ℍ[ℝ]) →L[ℝ] (ι → ℍ[ℝ]) => f.det) hchain
  simp only [det_comp] at hd
  have hx0 : (fderiv ℝ G x).det = 0 := sign_eq_zero_iff.1 (by
    rw [hG, sign_det_fderiv_quaternionExtension hφ, hdet, sign_zero])
  refine hne (mul_left_injective₀ (det_scaleEach_ne_zero fun j => (hrpos j).ne') ?_)
  show _ * _ = _ * _
  rw [zero_mul, hd, hx0, mul_zero]

/-- A path between nearby tuples that stays nearby. -/
theorem exists_near_path (c c' : SUTwoTuple ι) :
    ∃ γ : ℝ → SUTwoTuple ι, ContDiff ℝ ∞ (fun t => quaternionTuple (γ t)) ∧ γ 0 = c ∧ γ 1 = c' ∧
      ∀ t ∈ Icc (0 : ℝ) 1, dist (quaternionTuple (γ t)) (quaternionTuple c) ≤
        dist (quaternionTuple c') (quaternionTuple c) := by
  have hh : ∀ j, ‖toQuaternion ((c j)⁻¹ * c' j)‖ = 1 := fun j => norm_toQuaternion _
  choose θ n hθ h0 hn he using fun j => exists_axis (hh j)
  let q : ℝ → ι → ℍ[ℝ] := fun t j =>
    toQuaternion (c j) * (Real.cos (t * θ j) • (1 : ℍ[ℝ]) + Real.sin (t * θ j) • n j)
  have hsum : ∀ t j, Real.cos (t * θ j) • (1 : ℍ[ℝ]) + Real.sin (t * θ j) • n j =
      (Real.cos (t * θ j) : ℍ[ℝ]) + Real.sin (t * θ j) • n j := fun t j => by ext <;> simp
  have hq : ∀ t j, ‖q t j‖ = 1 := fun t j => by
    simp only [q, hsum, norm_mul, norm_toQuaternion, norm_cos_add_sin (h0 j) (hn j), one_mul]
  have hqt : ∀ t, quaternionTuple (direction (q t)) = q t := fun t =>
    quaternionTuple_direction_of_norm (hq t)
  refine ⟨fun t => direction (q t), ?_, injective_quaternionTuple ?_, injective_quaternionTuple ?_,
    fun t ht => ?_⟩
  · simp only [hqt]
    exact contDiff_pi.2 fun j => by simp only [q]; fun_prop
  · rw [hqt]; funext j; simp [q, quaternionTuple]
  · rw [hqt]; funext j
    simp only [q, one_mul, hsum, ← he, ← map_mul, mul_inv_cancel_left, quaternionTuple]
  · rw [hqt, dist_pi_le_iff dist_nonneg]
    intro j
    refine le_trans ?_ (dist_le_pi_dist _ _ j)
    have key : ∀ {φ : ℝ}, ‖(Real.cos φ : ℍ[ℝ]) + Real.sin φ • n j - 1‖ ^ 2 = 2 - 2 * Real.cos φ :=
      fun {φ} => by
        rw [norm_sub_sq_real, norm_cos_add_sin (h0 j) (hn j), norm_one, Quaternion.inner_def,
          star_one, mul_one]
        simp [h0 j]; ring
    have hc' : quaternionTuple c' j = toQuaternion (c j) *
        ((Real.cos (θ j) : ℍ[ℝ]) + Real.sin (θ j) • n j) := by
      rw [← he, ← map_mul, mul_inv_cancel_left]; rfl
    rw [dist_eq_norm, dist_eq_norm, hc']
    simp only [q, hsum, quaternionTuple]
    rw [← mul_sub_one, ← mul_sub_one, norm_mul, norm_mul, norm_toQuaternion, one_mul, one_mul]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [key, key]
    have h1 : t * θ j ≤ θ j := mul_le_of_le_one_left (hθ j).1 ht.2
    linarith [Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg ht.1 (hθ j).1) (hθ j).2 h1]

/-- The degree is locally constant in the target while the solutions stay in a compact set. -/
theorem eventually_tupleDegree_eq (hW : IsOpen W) (hφ : IsSmoothFamily fun _ => φ)
    {K : Set (SUTwoTuple ι)} (hK : IsCompact K) (hKW : K ⊆ W)
    (hnear : ∀ᶠ c' in 𝓝 c, W ∩ φ ⁻¹' {c'} ⊆ K) :
    ∀ᶠ c' in 𝓝 c, tupleDegree φ W c' = tupleDegree φ W c := by
  have := CharacterVariety.compactSpace_suTwo
  have hind : Topology.IsInducing (quaternionTuple (ι := ι)) :=
    (continuous_quaternionTuple.isClosedEmbedding injective_quaternionTuple).isInducing
  rw [hind.nhds_eq_comap, (Metric.nhds_basis_ball.comap _).eventually_iff] at hnear ⊢
  obtain ⟨ε, hε, hball⟩ := hnear
  refine ⟨ε, hε, fun c' hc' => ?_⟩
  obtain ⟨γ, hγs, hγ0, hγ1, hγd⟩ := exists_near_path c c'
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, W ∩ φ ⁻¹' {γ t} ⊆ K := fun t ht =>
    hball ((hγd t ht).trans_lt hc')
  have hφc : Continuous φ := hφ.continuous
  have hγc : Continuous γ := hind.continuous_iff.2 hγs.continuous
  have h := tupleDegree_eq_of_homotopy (Φ := fun _ => φ) (γ := γ) (𝒲 := Prod.snd ⁻¹' W) hφ hγs
    (hW.preimage continuous_snd) ?_
  · rw [hγ0, hγ1] at h
    exact h.symm
  · refine (isCompact_Icc.prod hK).of_isClosed_subset ?_ fun p hp =>
      ⟨hp.1, hin p.1 hp.1 ⟨hp.2.1, hp.2.2⟩⟩
    have e : {p : ℝ × SUTwoTuple ι | p.1 ∈ Icc (0 : ℝ) 1 ∧ p ∈ Prod.snd ⁻¹' W ∧ φ p.2 = γ p.1} =
        Icc (0 : ℝ) 1 ×ˢ K ∩ {p | φ p.2 = γ p.1} :=
      Set.ext fun p => ⟨fun hp => ⟨⟨hp.1, hin p.1 hp.1 ⟨hp.2.1, hp.2.2⟩⟩, hp.2.2⟩,
        fun hp => ⟨hp.1.1, hKW hp.1.2, hp.2⟩⟩
    rw [e]
    exact ((isCompact_Icc.prod hK).isClosed).inter
      (isClosed_eq (hφc.comp continuous_snd) (hγc.comp continuous_fst))

end Canon.CassonHeegaard

end
