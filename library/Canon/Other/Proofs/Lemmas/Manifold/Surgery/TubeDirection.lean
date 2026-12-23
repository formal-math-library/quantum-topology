import Canon.Other.Proofs.Lemmas.Knot.Linking.LocalMeridianTurns
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeFrame
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.FieldTransfer
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.LocallyFinite

/-!
# Fields directed along tubes

As space punctured at the origin is simply connected, a family of non-zero vectors along a solid
torus is homotopic to a constant one. So a nonsingular field on a three-manifold is homotopic
through nonsingular fields to one with any given non-zero constant direction in each of finitely
many disjoint tubes.

## Main results

* `Canon.IsTubeSystem.exists_field_extension`
* `Canon.IsTubeSystem.exists_section_direction`
* `Canon.IsTubeSystem.exists_areHomotopicOn_direction`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace Canon

/-- A periodic family of non-zero vectors of space over the cover of a solid torus is deformed to a
constant one through periodic families of non-zero vectors. -/
theorem exists_periodic_homotopy_const {g : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hg : Continuous g)
    (hg0 : ∀ p, g p ≠ 0) (hper : ∀ t z, g (t + 1, z) = g (t, z))
    {c : EuclideanSpace ℝ (Fin 3)} (hc : c ≠ 0) :
    ∃ K : unitInterval × ℝ × ℂ → EuclideanSpace ℝ (Fin 3), Continuous K ∧ (∀ q, K q ≠ 0) ∧
      (∀ s t z, K (s, t + 1, z) = K (s, t, z)) ∧ (∀ p, K (0, p) = g p) ∧ ∀ p, K (1, p) = c := by
  let X := {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0}
  have : SimplyConnectedSpace X := simplyConnectedSpace_punctured
  let P : C(ℝ × ℂ, X) → Prop := fun f => ∀ t z, f (t + 1, z) = f (t, z)
  let G : C(ℝ × ℂ, X) := ⟨fun p => ⟨g p, hg0 p⟩, hg.subtype_mk _⟩
  let G₀ : C(ℝ × ℂ, X) :=
    ⟨fun p => ⟨g (p.1, 0), hg0 _⟩, (hg.comp (by fun_prop)).subtype_mk _⟩
  let a : X := ⟨g (0, 0), hg0 _⟩
  -- shrink the discs to the core
  have h₁ : ContinuousMap.HomotopicWith G G₀ P := ⟨
    { toFun := fun q => ⟨g (q.2.1, (1 - (q.1 : ℝ)) • q.2.2), hg0 _⟩
      continuous_toFun := (hg.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun p => Subtype.ext (by simp [G])
      map_one_left := fun p => Subtype.ext (by simp [G₀])
      prop' := fun s t z => Subtype.ext (hper t _) }⟩
  -- the loop on the core bounds
  let γ : Path a a :=
    { toFun := fun t => ⟨g ((t : ℝ), 0), hg0 _⟩
      continuous_toFun := (hg.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp [a])
      target' := Subtype.ext (by simpa [a] using hper 0 0) }
  obtain ⟨F⟩ : Path.Homotopic γ (Path.refl a) := SimplyConnectedSpace.paths_homotopic _ _
  let f : unitInterval → ℝ → X := fun s t => F (s, projIcc 0 1 zero_le_one t)
  have hf : Continuous (uncurry f) :=
    F.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
  have hf01 : ∀ s, f s 0 = f s 1 := fun s => by simp [f]
  have hF : Continuous fun q : unitInterval × ℝ × ℂ => f q.1 (Int.fract q.2.1) :=
    ((hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).continuousOn.comp_fract
      (s := fun q : unitInterval × ℝ × ℂ => q.2.1) (f := fun q : unitInterval × ℝ × ℂ => f q.1)
      (by fun_prop) fun q => hf01 q.1)
  have hfract : ∀ t, g (Int.fract t, 0) = g (t, 0) := by
    intro t
    have hP : Function.Periodic (fun t => g (t, 0)) 1 := fun t => hper t 0
    have := hP.sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one] at this
  have h₂ : ContinuousMap.HomotopicWith G₀ (ContinuousMap.const _ a) P := ⟨
    { toFun := fun q => f q.1 (Int.fract q.2.1)
      continuous_toFun := hF
      map_zero_left := fun p => Subtype.ext (by
        simp [f, G₀, γ, projIcc_of_mem _ ⟨Int.fract_nonneg p.1, (Int.fract_lt_one p.1).le⟩,
          hfract])
      map_one_left := fun p => by simp [f]
      prop' := fun s t z => by simp }⟩
  -- and is constant
  have h₃ : ContinuousMap.HomotopicWith (ContinuousMap.const _ a)
      (ContinuousMap.const (ℝ × ℂ) (⟨c, hc⟩ : X)) P := ⟨
    { toFun := fun q => PathConnectedSpace.somePath a (⟨c, hc⟩ : X) q.1
      continuous_toFun := (Path.continuous _).comp continuous_fst
      map_zero_left := fun p => by simp
      map_one_left := fun p => by simp
      prop' := fun s t z => rfl }⟩
  obtain ⟨H⟩ := (h₁.trans h₂).trans h₃
  exact ⟨fun q => (H q).1, continuous_subtype_val.comp H.continuous, fun q => (H q).2,
    fun s t z => congrArg Subtype.val (H.prop s t z), fun p => by simp [G], fun p => by simp⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {σ : Fin n → ℝ × ℂ → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of a tube has period one along it. -/
theorem IsTubeSystem.differential_add_one (h : IsTubeSystem σ) (i : Fin n) (t : ℝ) (z : ℂ) :
    differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (t + 1, z) =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (t, z) := by
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun p : ℝ × ℂ => p + ((1 : ℝ), (0 : ℂ))) (t, z)
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) := ((hasFDerivAt_id _).add_const _).hasMFDerivAt
  have hc := (((h.isLocalDiffeomorph i).contMDiff.mdifferentiableAt (by simp)
    (x := (t, z) + ((1 : ℝ), (0 : ℂ)))).hasMFDerivAt).comp (t, z) hd
  rw [show σ i ∘ (fun p : ℝ × ℂ => p + ((1 : ℝ), (0 : ℂ))) = σ i from funext fun p =>
    (congrArg (σ i) (Prod.ext rfl (add_zero p.2) : p + ((1 : ℝ), (0 : ℂ)) = (p.1 + 1, p.2))).trans
      (h.periodic i p.1 p.2),
    show (t, z) + ((1 : ℝ), (0 : ℂ)) = (t + 1, z) by simp] at hc
  exact hc.mfderiv.symm

open Classical in
/-- Families of vectors over the tubes that agree with a field where the radius is at least two
extend it to a family of fields. -/
theorem IsTubeSystem.exists_field_extension [T2Space M] {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (h : IsTubeSystem σ) {u : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : Continuous fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
    (w : Fin n → X × ℝ × ℂ → ℝ × ℂ) (hw : ∀ i, Continuous (w i))
    (hwper : ∀ i s t z, w i (s, t + 1, z) = w i (s, t, z))
    (hwu : ∀ i s (p : ℝ × ℂ), 2 ≤ ‖p.2‖ → differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (w i (s, p)) =
      (u (σ i p) : EuclideanSpace ℝ (Fin 3))) :
    ∃ H : X → M → EuclideanSpace ℝ (Fin 3),
      (Continuous fun q : X × M => (⟨q.2, H q.1 q.2⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ i s (p : ℝ × ℂ), ‖p.2‖ ≤ 2 → H s (σ i p) =
        differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (w i (s, p))) ∧
      ∀ s x, (∀ i (p : ℝ × ℂ), ‖p.2‖ < 2 → σ i p ≠ x) → H s x = u x := by
  let uu : M → EuclideanSpace ℝ (Fin 3) := fun x => u x
  let W : Fin n → X → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun i s p =>
    differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (w i (s, p))
  have hWper : ∀ i s t (k : ℤ) z, W i s (t + k, z) = W i s (t, z) := fun i s t k z => by
    have hP : Function.Periodic (fun t => W i s (t, z)) 1 := fun t => by
      simp only [W, h.differential_add_one, hwper]
    simpa using hP.int_mul k t
  have hW : ∀ i j s p q, σ i p = σ j q → W i s p = W j s q := fun i j s p q hpq => by
    obtain ⟨rfl, hz, k, hk⟩ := h.eq_imp _ _ _ _ hpq
    rw [show q = (p.1 + k, p.2) from Prod.ext hk hz.symm]
    exact (hWper i s p.1 k p.2).symm
  let H : X → M → EuclideanSpace ℝ (Fin 3) := fun s x =>
    if hx : ∃ q : Fin n × ℝ × ℂ, ‖q.2.2‖ < 2 ∧ σ q.1 q.2 = x then W hx.choose.1 s hx.choose.2
    else uu x
  have hH : ∀ i s p, ‖p.2‖ ≤ 2 → H s (σ i p) = W i s p := fun i s p hp => by
    by_cases hx : ∃ q : Fin n × ℝ × ℂ, ‖q.2.2‖ < 2 ∧ σ q.1 q.2 = σ i p
    · refine (dif_pos hx).trans ?_
      exact hW _ _ _ _ _ hx.choose_spec.2
    · exact (dif_neg hx).trans
        (hwu i s p (le_of_not_gt fun hlt => hx ⟨(i, p), hlt, rfl⟩)).symm
  have hHu : ∀ s x, (∀ i p, ‖p.2‖ < 2 → σ i p ≠ x) → H s x = uu x := fun s x hx =>
    dif_neg (fun ⟨q, hq, e⟩ => hx q.1 q.2 hq e)
  refine ⟨H, ?_, hH, hHu⟩
  have hσ : ∀ i, Continuous (σ i) := fun i => (h.isLocalDiffeomorph i).contMDiff.continuous
  -- continuity on each tube and outside them
  have hWc : ∀ i, Continuous fun q : X × ℝ × ℂ =>
      (⟨σ i q.2, W i q.1 q.2⟩ : TangentBundle (𝓡 3) M) := fun i =>
    ((h.isLocalDiffeomorph i).contMDiff.continuous_tangentMap (by simp)).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).symm.continuous.comp
        (continuous_snd.prodMk (hw i)))
  let A : Option (Fin n) → Set M := fun o => o.elim
    (⋃ i, σ i '' {p | ‖p.2‖ < 2})ᶜ fun i => σ i '' (Icc 0 1 ×ˢ closedBall 0 2)
  have hA : ∀ o, IsClosed (A o) := by
    rintro (_ | i)
    · exact (isOpen_iUnion fun i => (h.isLocalDiffeomorph i).isLocalHomeomorph.isOpenMap _
        (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl
    · exact ((isCompact_Icc.prod (isCompact_closedBall 0 2)).image (hσ i)).isClosed
  have hrep : ∀ i (p : ℝ × ℂ), σ i p = σ i (Int.fract p.1, p.2) := fun i p => by
    have hP : Function.Periodic (fun t => σ i (t, p.2)) 1 := fun t => h.periodic i t p.2
    have := hP.sub_int_mul_eq ⌊p.1⌋ (x := p.1)
    rw [mul_one] at this
    exact this.symm
  have hcov : ∀ x, ∃ o, x ∈ A o := fun x => by
    by_cases hx : x ∈ ⋃ i, σ i '' {p : ℝ × ℂ | ‖p.2‖ < 2}
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
      exact ⟨some i, (Int.fract p.1, p.2), ⟨⟨Int.fract_nonneg p.1, (Int.fract_lt_one p.1).le⟩,
        mem_closedBall_zero_iff.2 (le_of_lt hp)⟩, (hrep i p).symm⟩
    · exact ⟨none, hx⟩
  refine (locallyFinite_of_finite fun o => (univ ×ˢ A o : Set (X × M))).continuous
    (eq_univ_of_forall fun q => mem_iUnion.2 ?_)
    (fun o => isClosed_univ.prod (hA o)) fun o => ?_
  · obtain ⟨o, ho⟩ := hcov q.2
    exact ⟨o, mem_univ _, ho⟩
  · rcases o with _ | i
    · refine (hu.comp continuous_snd).continuousOn.congr fun q hq => ?_
      simp only [comp_apply]
      rw [hHu q.1 q.2 fun i p hp hpq => hq.2 (mem_iUnion.2 ⟨i, p, hp, hpq⟩)]
    · let S : Set (ℝ × ℂ) := Icc 0 1 ×ˢ closedBall 0 2
      have : CompactSpace S :=
        isCompact_iff_compactSpace.1 (isCompact_Icc.prod (isCompact_closedBall 0 2))
      let π : X × S → (univ ×ˢ A (some i) : Set (X × M)) := fun q =>
        ⟨(q.1, σ i q.2), mem_univ _, mem_image_of_mem _ q.2.2⟩
      have hπc : Continuous π := (continuous_fst.prodMk
        ((hσ i).comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      have hπs : Surjective π := by
        rintro ⟨⟨s, x⟩, hx⟩
        obtain ⟨p, hp, hpx⟩ := hx.2
        exact ⟨(s, ⟨p, hp⟩), Subtype.ext (Prod.ext rfl hpx)⟩
      refine continuousOn_iff_continuous_domRestrict.2
        ((hπc.isClosedMap.isQuotientMap hπc hπs).continuous_iff.2
          (((hWc i).comp (continuous_fst.prodMk
            (continuous_subtype_val.comp continuous_snd))).congr fun q => ?_))
      simp only [comp_apply, π, Set.domRestrict_apply]
      rw [hH i q.1 q.2 (mem_closedBall_zero_iff.1 q.2.2.2)]

/-- A section without zeros on the tubes up to radius two is changed inside them, without a change
of zeros and homotopically off them, to one which, up to radius one, is the given non-zero vector
carried by the differential. -/
theorem IsTubeSystem.exists_section_direction [T2Space M] (h : IsTubeSystem σ)
    {u : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : Continuous fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
    (hu0 : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 2 → u (σ i p) ≠ 0) (c : Fin n → ℝ × ℂ)
    (hc : ∀ i, c i ≠ 0) :
    ∃ v : ∀ x : M, TangentSpace (𝓡 3) x,
      (Continuous fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, v x = 0 ↔ u x = 0) ∧ AreHomotopicOn {x | u x ≠ 0} u v ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → (v (σ i p) : EuclideanSpace ℝ (Fin 3)) =
        differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (c i)) ∧
      ∀ x, (∀ i (p : ℝ × ℂ), ‖p.2‖ < 2 → σ i p ≠ x) → v x = u x := by
  classical
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod, Complex.finrank_real_complex])
  let f : Fin n → EuclideanSpace ℝ (Fin 3) → M := fun i => σ i ∘ e
  have hf : ∀ i x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (f i) x := fun i x =>
    IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := M) (e.toDiffeomorph.isLocalDiffeomorph x)
      (h.isLocalDiffeomorph i (e x))
  have hdf : ∀ i x w, differential (𝓡 3) (𝓡 3) (f i) x w =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (e x) (e w) := fun i x w => by
    have := (((h.isLocalDiffeomorph i).contMDiff.mdifferentiableAt (by simp)
      (x := e x)).hasMFDerivAt).comp x
      (e.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt)
    exact congrArg (fun T => T w) this.mfderiv
  let D : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun i p w =>
    differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (e w)
  have hD0 : ∀ i p w, w ≠ 0 → D i p w ≠ 0 := fun i p w hw hD =>
    hw (e.injective ((bijective_differential (h.isLocalDiffeomorph i p) (by simp)).1
      (hD.trans (map_zero _).symm) |>.trans (map_zero e).symm))
  let uu : M → EuclideanSpace ℝ (Fin 3) := fun x => u x
  let g : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun i p => pullVector (f i) u (e.symm p)
  have hgD : ∀ i p, D i p (g i p) = uu (σ i p) := fun i p => by
    have := differential_pullVector (s := u) (hf i (e.symm p))
    rw [hdf, e.apply_symm_apply] at this
    exact this.trans (congrArg uu (congrArg (σ i) (e.apply_symm_apply p)))
  have hgc : ∀ i, Continuous (g i) := fun i => continuous_iff_continuousAt.2 fun p =>
    (continuousAt_pullVector (hf i _) hu).comp e.symm.continuous.continuousAt
  have hg0 : ∀ i p, ‖p.2‖ ≤ 2 → g i p ≠ 0 := fun i p hp hq => hu0 i p hp (by
    show uu (σ i p) = 0
    rw [← hgD, hq]; simp [D])
  have hgper : ∀ i t z, g i (t + 1, z) = g i (t, z) := fun i t z => by
    have h1 := hgD i (t + 1, z)
    rw [congrArg uu (h.periodic i t z)] at h1
    simp only [D, h.differential_add_one] at h1
    exact e.injective ((bijective_differential (h.isLocalDiffeomorph i (t, z)) (by simp)).1
      (h1.trans (hgD i (t, z)).symm))
  -- the family beyond radius two plays no part
  let G : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun i p =>
    g i (p.1, (2 / max 2 ‖p.2‖) • p.2)
  have hmax : ∀ z : ℂ, max 2 ‖z‖ ≠ 0 := fun z => (two_pos.trans_le (le_max_left _ _)).ne'
  have hGg : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 2 → G i p = g i p := fun i p hp => by
    simp [G, max_eq_left hp]
  have hG0 : ∀ i p, G i p ≠ 0 := fun i p => hg0 i _ (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ (two_pos.trans_le (le_max_left _ _))]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) two_pos.le)
  have hGc : ∀ i, Continuous (G i) := fun i => (hgc i).comp (continuous_fst.prodMk
    ((continuous_const.div (continuous_const.max continuous_snd.norm) fun p => hmax p.2).smul
      continuous_snd))
  choose K hKc hK0 hKper hKG hKone using fun i => exists_periodic_homotopy_const (hGc i) (hG0 i)
    (fun t z => hgper i t _) (c := e.symm (c i)) (by simpa using hc i)
  -- the strength of the deformation
  let χ : ℂ → unitInterval := fun z => projIcc 0 1 zero_le_one (2 - ‖z‖)
  have hχ : Continuous χ := continuous_projIcc.comp (by fun_prop)
  obtain ⟨H, hHc, hH, hHu⟩ := h.exists_field_extension hu
    (fun i (q : unitInterval × ℝ × ℂ) => e (K i (q.1 * χ q.2.2, q.2) + (g i q.2 - G i q.2)))
    (fun i => e.continuous.comp (((hKc i).comp
      ((continuous_fst.mul (hχ.comp (by fun_prop))).prodMk continuous_snd)).add
      (((hgc i).comp continuous_snd).sub ((hGc i).comp continuous_snd))))
    (fun i s t z => by simp only [hKper, hgper, G]) fun i s p hp => by
      have hz : χ p.2 = 0 := projIcc_of_le_left _ (by linarith)
      simp only [hz, mul_zero, hKG]
      rw [show G i p + (g i p - G i p) = g i p from add_sub_cancel _ _]
      exact hgD i p
  have hHK : ∀ i s (p : ℝ × ℂ), ‖p.2‖ ≤ 2 → H s (σ i p) =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (e (K i (s * χ p.2, p))) := fun i s p hp => by
    rw [hH i s p hp, hGg i p hp, sub_self, add_zero]
  have hH0 : ∀ s x, H s x = 0 ↔ uu x = 0 := fun s x => by
    by_cases hx : ∃ i p, ‖p.2‖ < 2 ∧ σ i p = x
    · obtain ⟨i, p, hp, rfl⟩ := hx
      rw [hHK i s p hp.le]
      exact iff_of_false (hD0 i p _ (hK0 i _)) (hu0 i p hp.le)
    · push Not at hx
      rw [hHu s x hx]
  refine ⟨fun x => H 1 x, hHc.comp (continuous_const.prodMk continuous_id), hH0 1,
    ⟨fun s x => H s x,
      hHc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)),
      fun s x e0 => x.2 ((hH0 s x).1 e0), fun x => ?_, fun x => rfl⟩, fun i p hp => ?_,
    fun x hx => hHu 1 x hx⟩
  · show H 0 x = uu x
    by_cases hx : ∃ i p, ‖p.2‖ < 2 ∧ σ i p = x.1
    · obtain ⟨i, p, hp, hpx⟩ := hx
      rw [← hpx, hHK i 0 p hp.le]
      simp only [zero_mul, hKG]
      exact (congrArg (D i p) (hGg i p hp.le)).trans (hgD i p)
    · push Not at hx
      exact hHu 0 x hx
  · show H 1 (σ i p) = _
    have hz : χ p.2 = 1 := projIcc_of_right_le _ (by linarith)
    rw [hHK i 1 p (by linarith)]
    simp [hz, hKone]

/-- A nonsingular field is homotopic through nonsingular fields to one which, in every tube of a
tube system, is the given non-zero vector carried by the differential. -/
theorem IsTubeSystem.exists_areHomotopicOn_direction [T2Space M] (h : IsTubeSystem σ)
    (u : NonsingularVectorField 3 M) (c : Fin n → ℝ × ℂ) (hc : ∀ i, c i ≠ 0) :
    ∃ v : NonsingularVectorField 3 M, AreHomotopicOn univ u v ∧
      ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → (v (σ i p) : EuclideanSpace ℝ (Fin 3)) =
        differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (c i) := by
  obtain ⟨v, hv, hv0, hh, hdir, -⟩ :=
    h.exists_section_direction u.continuous_toFun (fun i p _ => u.ne_zero _) c hc
  exact ⟨⟨v, hv, fun x => mt (hv0 x).1 (u.ne_zero x)⟩,
    hh.mono fun x _ => u.ne_zero x, hdir⟩

end Canon

end
