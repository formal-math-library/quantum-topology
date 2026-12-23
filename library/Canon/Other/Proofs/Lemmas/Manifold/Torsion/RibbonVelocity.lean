import Canon.Other.Proofs.Lemmas.Analysis.SecantCovector
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.LogTubeVectors
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonCurve
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.OppositeSides

/-!
# The velocity of a ribbon cycle in logarithmic coordinates

A lift of a loop of a ribbon cycle to the coordinates of a shifted tube has everywhere a right
derivative. Locally one covector kills the scaling field and is positive on the share field and on
these derivatives, on both sides of a junction as the two simplices there lie on opposite sides of
their triangle. So one periodic family of covectors is positive on all short secants.

## Main definitions

* `Canon.SmoothTriangulation.RibbonCycle.coordField`.

## Main results

* `Canon.SmoothTriangulation.RibbonCycle.exists_covector`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

/-- The coordinates of vectors are unchanged by the translations of the lattice. -/
theorem ShiftedTube.coordRead_add_lattice {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (S : ShiftedTube M) (p : ℝ × ℝ × ℝ) (n m : ℤ) :
    S.coordRead (p + ((n : ℝ), 2 * Real.pi * m, 0)) = S.coordRead p := by
  set v : ℝ × ℝ × ℝ := ((n : ℝ), 2 * Real.pi * m, 0)
  have htr : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q + v) (ContinuousLinearMap.id ℝ _) p :=
    (hasFDerivAt_id (𝕜 := ℝ) p).add_const v
  have he : S.logTube ∘ (fun q => q + v) = S.logTube :=
    funext fun q => S.logTube_add_lattice q n m
  have hcomp := (((S.isLocalDiffeomorphAt_logTube (p + v)).contMDiffAt.mdifferentiableAt
    (by simp)).hasMFDerivAt).comp p htr.hasMFDerivAt
  rw [he] at hcomp
  refine ContinuousLinearMap.ext fun x => ?_
  conv_rhs => rw [← S.mfderiv_coordRead (p + v) x]
  have e : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) S.logTube (p + v) (S.coordRead (p + v) x) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) S.logTube p (S.coordRead (p + v) x) :=
    (DFunLike.congr_fun hcomp.mfderiv _).symm
  rw [e]
  exact (S.coordRead_mfderiv p _).symm

/-- A covector that kills two vectors, is one on the first of two others and positive on a third
extends, with a multiple, to one positive on all three. -/
theorem exists_covector_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ ν : V →L[ℝ] ℝ) {G m v v' : V} (hμG : μ G = 0) (hμm : μ m = 1) (hνG : ν G = 0)
    (hνm : ν m = 0) (hv : 0 < ν v) (hv' : 0 < ν v') :
    ∃ ψ : V →L[ℝ] ℝ, ψ G = 0 ∧ 0 < ψ m ∧ 0 < ψ v ∧ 0 < ψ v' := by
  refine ⟨μ + ((|μ v| + 1) / ν v + (|μ v'| + 1) / ν v') • ν, by simp [hμG, hνG],
    by simp [hμm, hνm], ?_, ?_⟩ <;>
    simp only [add_apply, smul_apply, smul_eq_mul, add_mul]
  · have h₁ : (|μ v| + 1) / ν v * ν v = |μ v| + 1 := div_mul_cancel₀ _ hv.ne'
    have h₂ : 0 ≤ (|μ v'| + 1) / ν v' * ν v := by positivity
    linarith [neg_abs_le (μ v)]
  · have h₁ : (|μ v'| + 1) / ν v' * ν v' = |μ v'| + 1 := div_mul_cancel₀ _ hv'.ne'
    have h₂ : 0 ≤ (|μ v| + 1) / ν v * ν v' := by positivity
    linarith [neg_abs_le (μ v')]

namespace SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [Nonempty M]
  {T T' : SmoothTriangulation 3 M} {F : Fin T'.numVertices → Finset (Fin T.numVertices)}
  {C : Finset (Fin T.numVertices)} {δ : ℝ}

namespace RibbonCycle

variable (R : RibbonCycle F C δ) (S : ShiftedTube M) (l : ℝ) (Γ : ℝ → ℝ × ℝ × ℝ)

/-- A field given in barycentric coordinates, read along a lift of a loop of the cycle. -/
def coordField (W : (Fin T'.numVertices → ℝ) → Fin T'.numVertices → ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  S.coordRead (Γ t) (T'.pushField W (R.loop l t))

/-- The velocity of a piece, read along a lift. -/
def pieceVelocity (k : Fin R.numPieces) (t : ℝ) : ℝ × ℝ × ℝ :=
  S.coordRead (Γ t) (mfderivWithin 𝓘(ℝ, Fin T'.numVertices → ℝ) (𝓡 3) T'.extend
    (closedSimplex (R.piece k)) (R.curve l t) (R.velocity l k))

variable {S l Γ}

theorem coordField_eq {W : (Fin T'.numVertices → ℝ) → Fin T'.numVertices → ℝ}
    (hW : T'.IsParallel W) (hl : l ∈ Icc (0 : ℝ) 1) {s : Finset (Fin T'.numVertices)}
    (hs : s ∈ T'.complex.faces) {t : ℝ} (hy : R.curve l t ∈ closedSimplex s) :
    R.coordField S l Γ W t = S.coordRead (Γ t)
      (mfderivWithin 𝓘(ℝ, Fin T'.numVertices → ℝ) (𝓡 3) T'.extend (closedSimplex s)
        (R.curve l t) (W (R.curve l t))) := by
  rw [coordField, loop, T'.toTriangulation.extend_apply ⟨R.curve l t, R.curve_mem hl t⟩,
    pushField_homeo hW hs _ hy]
  rfl

omit [Nonempty M] in
theorem mem_Icc_breaks (k : Fin (R.numPieces + 1)) : R.breaks k ∈ Icc (0 : ℝ) 1 :=
  ⟨R.breaks_zero ▸ R.strictMono_breaks.monotone (Fin.zero_le k),
    R.breaks_last ▸ R.strictMono_breaks.monotone (Fin.le_last k)⟩

omit [Nonempty M] in
theorem curve_eq_on_translate (k : Fin R.numPieces) (n : ℤ) {t : ℝ}
    (ht : t ∈ Icc (R.breaks k.castSucc + n) (R.breaks k.succ + n)) :
    R.curve l t = R.curve l (R.breaks k.castSucc) +
        (t - (R.breaks k.castSucc + n)) • R.velocity l k ∧
      (R.coreWeight t ∈ closedSimplex (R.piece k) ∧
        R.outerWeight t ∈ closedSimplex (R.piece k)) := by
  have hmem : t - n ∈ Icc (R.breaks k.castSucc) (R.breaks k.succ) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e : R.curve l (t - n) = R.curve l t := by
    simpa using (R.curve_periodic l).sub_int_mul_eq (x := t) n
  have e₁ : R.coreWeight (t - n) = R.coreWeight t := by
    simpa using R.periodic_coreWeight.sub_int_mul_eq (x := t) n
  have e₂ : R.outerWeight (t - n) = R.outerWeight t := by
    simpa using R.periodic_outerWeight.sub_int_mul_eq (x := t) n
  refine ⟨?_, ?_⟩
  · rw [← e, R.curve_eq_add_velocity l k hmem, sub_sub, add_comm (n : ℝ)]
  · rw [← e₁, ← e₂]; exact R.mapsTo_piece k _ hmem

theorem continuousOn_pieceVelocity (hl : l ∈ Icc (0 : ℝ) 1) (hΓ : Continuous Γ)
    (hlift : ∀ t, S.logTube (Γ t) = R.loop l t) (k : Fin R.numPieces) (n : ℤ) :
    ContinuousOn (R.pieceVelocity S l Γ k)
      (Icc (R.breaks k.castSucc + n) (R.breaks k.succ + n)) := by
  refine S.continuousOn_coordRead hΓ.continuousOn ((?_ : ContinuousOn (fun t =>
    (⟨T'.extend (R.curve l t), _⟩ : TangentBundle (𝓡 3) M)) _).congr
      fun t _ => Bundle.TotalSpace.ext (hlift t) (heq_of_eq rfl))
  exact continuousOn_mfderivWithin_closedSimplex_apply (T'.contMDiffOn _ (R.piece_mem k).1)
    (g := R.curve l) (W := fun _ => R.velocity l k) (R.continuous_curve l).continuousOn
    (fun t ht => R.curve_mem_closedSimplex (R.curve_eq_on_translate (l := l) k n ht).2.1
      (R.curve_eq_on_translate (l := l) k n ht).2.2 hl)
    continuousOn_const (fun t _ => (R.velocity_parallel hl k).1)
    fun t _ => (R.velocity_parallel hl k).2

theorem hasDerivWithinAt_pieceVelocity (hl : l ∈ Icc (0 : ℝ) 1)
    (hΓ : Continuous Γ) (hlift : ∀ t, S.logTube (Γ t) = R.loop l t) (k : Fin R.numPieces) (n : ℤ)
    {t : ℝ} (ht : t ∈ Icc (R.breaks k.castSucc + n) (R.breaks k.succ + n)) :
    HasDerivWithinAt Γ (R.pieceVelocity S l Γ k t)
      (Icc (R.breaks k.castSucc + n) (R.breaks k.succ + n)) t := by
  refine S.hasDerivWithinAt_lift ht hΓ.continuousWithinAt (fun u _ => hlift u) ?_
    (fun u hu => R.curve_mem_closedSimplex (R.curve_eq_on_translate (l := l) k n hu).2.1
      (R.curve_eq_on_translate (l := l) k n hu).2.2 hl)
    ((T'.contMDiffOn _ (R.piece_mem k).1 _ (R.curve_mem_closedSimplex
      (R.curve_eq_on_translate (l := l) k n ht).2.1
      (R.curve_eq_on_translate (l := l) k n ht).2.2 hl)
      ).mdifferentiableWithinAt one_ne_zero)
  have hd : HasDerivWithinAt (fun u => R.curve l (R.breaks k.castSucc) +
      (u - (R.breaks k.castSucc + n)) • R.velocity l k) (R.velocity l k)
      (Icc (R.breaks k.castSucc + n) (R.breaks k.succ + n)) t := by
    simpa using ((((hasDerivAt_id t).sub_const (R.breaks k.castSucc + n)).smul_const
      (R.velocity l k)).const_add (R.curve l (R.breaks k.castSucc))).hasDerivWithinAt
  exact hd.congr (fun u hu => (R.curve_eq_on_translate (l := l) k n hu).1)
    (R.curve_eq_on_translate (l := l) k n ht).1

/-- Locally a covector kills the scaling field and is positive on the share field and on the
velocities of the pieces at hand. -/
theorem exists_local_covector (h : T.IsFlagSubdivision T' F) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 3))
    (hl : l ∈ Ioo (0 : ℝ) 1) {k k' : Fin R.numPieces} {n n' : ℤ} {t : ℝ}
    (ht : t ∈ Icc (R.breaks k.castSucc + n) (R.breaks k.succ + n))
    (ht' : t ∈ Icc (R.breaks k'.castSucc + n') (R.breaks k'.succ + n'))
    (hj : k = k' ∨ t = R.breaks k.castSucc + n ∧ t = R.breaks k'.succ + n') :
    ∃ ψ : ℝ × ℝ × ℝ →L[ℝ] ℝ,
      ψ (R.coordField S l Γ (scaleOff (Finset.univ.filter fun v => ¬F v ⊆ C)) t) = 0 ∧
        0 < ψ (R.coordField S l Γ (shareField R.lower R.side) t) ∧
        0 < ψ (R.pieceVelocity S l Γ k t) ∧ 0 < ψ (R.pieceVelocity S l Γ k' t) := by
  classical
  set D := Finset.univ.filter fun v => ¬F v ⊆ C
  have hl' : l ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hl
  obtain ⟨hek, hk⟩ := R.curve_eq_on_translate (l := l) k n ht
  have hy := R.curve_mem_closedSimplex hk.1 hk.2 hl'
  set G := R.coordField S l Γ (scaleOff D) t
  set m := R.coordField S l Γ (shareField R.lower R.side) t
  set v := R.pieceVelocity S l Γ k t
  have hind : ∀ a b c : ℝ, a • G + b • m + c • v = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c he
    refine R.eq_zero_of_combination h hδ hl k t ?_
    simp only [G, m, v, pieceVelocity, R.coordField_eq (isParallel_scaleOff D) hl' (R.piece_mem k).1
        hy, R.coordField_eq (isParallel_shareField R.disjoint_lower_side) hl' (R.piece_mem k).1 hy]
      at he
    let d : (Fin T'.numVertices → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
      mfderivWithin 𝓘(ℝ, Fin T'.numVertices → ℝ) (𝓡 3) T'.extend (closedSimplex (R.piece k))
          (R.curve l t)
    have hL : ((S.coordRead (Γ t)).comp d) (a • scaleOff D (R.curve l t) +
        b • shareField R.lower R.side (R.curve l t) + c • R.velocity l k) = 0 := by
      rw [map_add, map_add, map_smul, map_smul, map_smul]
      exact he
    have h0 : d _ = 0 := S.coordRead_injective (Γ t) (hL.trans (map_zero _).symm)
    have hs := (isParallel_scaleOff (T' := T') D) _ (R.piece_mem k).1 _ hy
    have hm := (isParallel_shareField (T' := T') R.disjoint_lower_side) _ (R.piece_mem k).1 _ hy
    have hv := R.velocity_parallel hl' k
    refine T'.injective_mfderivWithin _ (R.piece_mem k).1 _ hy _ ?_ (fun u hu => ?_) h0
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hs.1, hm.1, hv.1]
      simp
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hs.2 u (hy.2 u hu), hm.2 u (hy.2 u hu), hv.2 u hu]
      simp
  have hm0 : m ∉ Submodule.span ℝ ({G} : Set (ℝ × ℝ × ℝ)) := fun hm => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hm
    exact one_ne_zero (neg_eq_zero.1 (hind a (-1) 0 (by rw [← ha]; module)).2.1)
  have hv0 : v ∉ Submodule.span ℝ ({G, m} : Set (ℝ × ℝ × ℝ)) := fun hv => by
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hv
    exact one_ne_zero (neg_eq_zero.1 (hind a b (-1) (by rw [← hab]; module)).2.2)
  obtain ⟨μ₀, hμm₀, hμ₀⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hm0 inferInstance
  obtain ⟨ν₀, hνv₀, hν₀⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv0 inferInstance
  have hker : ∀ {W : Submodule ℝ (ℝ × ℝ × ℝ)} {f : Module.Dual ℝ (ℝ × ℝ × ℝ)}, W.map f = ⊥ →
      ∀ {x}, x ∈ W → f x = 0 := fun hW x hx =>
    (Submodule.mem_bot ℝ).1 (hW ▸ Submodule.mem_map_of_mem hx)
  let μ : ℝ × ℝ × ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((μ₀ m)⁻¹ • μ₀)
  let ν : ℝ × ℝ × ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((ν₀ v)⁻¹ • ν₀)
  have hνG : ν G = 0 := by simp [ν, hker hν₀ (Submodule.subset_span (mem_insert G {m}))]
  have hνm : ν m = 0 := by
    simp [ν, hker hν₀ (Submodule.subset_span (mem_insert_of_mem G (mem_singleton m)))]
  have hνv : ν v = 1 := by simp [ν, hνv₀]
  refine exists_covector_pos μ ν (G := G) (m := m)
    (by simp [μ, hker hμ₀ (Submodule.mem_span_singleton_self G)]) (by simp [μ, hμm₀]) hνG hνm
    (by rw [hνv]; exact one_pos) ?_
  by_cases hkk : k = k'
  · subst hkk
    change 0 < ν v
    rw [hνv]; exact one_pos
  obtain ⟨htk, htk'⟩ := hj.resolve_left hkk
  obtain ⟨hek', hk'⟩ := R.curve_eq_on_translate (l := l) k' n' ht'
  obtain ⟨τ, hτ, hτ3, hxτ, a, b, ha, hb, hab, hpk, hpk', hspan⟩ :=
    R.exists_triangle h hδ hl hkk hk hk'
  let y : geometricRealization T'.complex := ⟨R.curve l t, R.curve_mem hl' t⟩
  let ν' : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ := ν.comp (S.coordRead (Γ t))
  have hv₀ := R.velocity_parallel hl' k
  have hv₁ := R.velocity_parallel hl' k'
  -- a velocity leaving the triangle has a nonzero coordinate at the new vertex
  have hne : ∀ j : Fin R.numPieces, ∀ e : Fin T'.numVertices, R.piece j = insert e τ →
      R.velocity l j e ≠ 0 := fun j e hje h0 => by
    obtain ⟨x, z, hxz⟩ := hspan (R.velocity l j) (R.velocity_parallel hl' j).1 fun u hu => by
      by_cases hue : u = e
      · rw [hue, h0]
      · exact (R.velocity_parallel hl' j).2 u (by simp [hje, hu, hue])
    exact one_ne_zero (neg_eq_zero.1 (R.eq_zero_of_combination h hδ hl j t (a := x) (b := z)
      (c := -1) (by rw [hxz]; module)).2.2)
  have hwa : 0 < R.velocity l k a := by
    refine lt_of_le_of_ne ?_ (hne k a hpk).symm
    have hr := R.curve_eq_on_translate (l := l) k n
      (right_mem_Icc.2 (show R.breaks k.castSucc + n ≤ R.breaks k.succ + n by
        linarith [R.breaks_lt k]))
    have h1 := (R.curve_mem_closedSimplex hr.2.1 hr.2.2 hl').1.1 a
    rw [hr.1] at h1
    have h2 : R.curve l t a = 0 := hxτ.1.2 a ha
    rw [htk, sub_self, zero_smul, add_zero] at hek
    rw [← htk] at hek
    have h3 : R.curve l (R.breaks k.castSucc) a = 0 := by rw [← hek]; exact h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h3, zero_add] at h1
    exact (mul_nonneg_iff_of_pos_left (by linarith [R.breaks_lt k])).1 h1
  have hwb : 0 < (-R.velocity l k') b := by
    refine lt_of_le_of_ne ?_ (fun e => hne k' b hpk' (by simpa using e.symm))
    have hstart := R.curve_eq_on_translate (l := l) k' n'
      (left_mem_Icc.2 (show R.breaks k'.castSucc + n' ≤ R.breaks k'.succ + n' by
        linarith [R.breaks_lt k']))
    have h1 := (R.curve_mem_closedSimplex hstart.2.1 hstart.2.2 hl').1.1 b
    rw [hstart.1, sub_self, zero_smul, add_zero] at h1
    have h2 : R.curve l t b = 0 := hxτ.1.2 b hb
    rw [hek'] at h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
    simp only [Pi.neg_apply, neg_nonneg]
    have h4 : 0 < t - (R.breaks k'.castSucc + n') := by linarith [R.breaks_lt k', htk']
    nlinarith
  have key := mfderivWithin_coface_neg (T := T') hτ hτ3 (by norm_num) ha hb hab
    (hpk ▸ (R.piece_mem k).1) (hpk' ▸ (R.piece_mem k').1) (x := y) hxτ ν' (fun w hw hws => ?_)
    hv₀.1 (hpk ▸ hv₀.2) hwa (w' := -R.velocity l k') (by simp [hv₁.1])
    (fun u hu => by simp [hv₁.2 u (by rw [hpk']; exact hu)]) hwb (by
      show 0 < ν (S.coordRead (Γ t) _)
      rw [← hpk]
      exact hνv.symm ▸ one_pos)
  · rw [← hpk'] at key
    let d' : (Fin T'.numVertices → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
      mfderivWithin 𝓘(ℝ, Fin T'.numVertices → ℝ) (𝓡 3) T'.extend (closedSimplex (R.piece k'))
          (R.curve l t)
    have key' : (ν'.comp d') (-R.velocity l k') < 0 := key
    rw [map_neg, neg_lt_zero] at key'
    exact key'
  · obtain ⟨x, z, rfl⟩ := hspan w hw hws
    let dτ : (Fin T'.numVertices → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
      mfderivWithin 𝓘(ℝ, Fin T'.numVertices → ℝ) (𝓡 3) T'.extend (closedSimplex τ) (R.curve l t)
    have e₁ : (ν'.comp dτ) (scaleOff D (R.curve l t)) = 0 :=
      (congrArg ν (R.coordField_eq (S := S) (Γ := Γ) (isParallel_scaleOff D) hl' hτ hxτ.1).symm
        ).trans hνG
    have e₂ : (ν'.comp dτ) (shareField R.lower R.side (R.curve l t)) = 0 :=
      (congrArg ν (R.coordField_eq (S := S) (Γ := Γ) (isParallel_shareField R.disjoint_lower_side)
        hl' hτ hxτ.1).symm).trans hνm
    show (ν'.comp dτ) (x • scaleOff D (R.curve l t) +
      z • shareField R.lower R.side (R.curve l t)) = 0
    rw [map_add, map_smul, map_smul, e₁, e₂]
    simp

/-- Along a lift one periodic family of covectors kills the scaling field, is positive on the share
field and bounds the short secants below. -/
theorem exists_covector (h : T.IsFlagSubdivision T' F) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 3))
    (hl : l ∈ Ioo (0 : ℝ) 1) (hΓ : Continuous Γ) (hlift : ∀ t, S.logTube (Γ t) = R.loop l t)
    {n₀ m₀ : ℤ} (hper : ∀ t, Γ (t + 1) = Γ t + ((n₀ : ℝ), 2 * Real.pi * m₀, 0))
    (hscale : Continuous (R.coordField S l Γ (scaleOff (Finset.univ.filter fun v => ¬F v ⊆ C))))
    (hshare : Continuous (R.coordField S l Γ (shareField R.lower R.side))) :
    ∃ φ : ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ, ∃ B : ℝ, Continuous φ ∧ (∀ t, φ (t + 1) = φ t) ∧
      (∀ t, φ t (R.coordField S l Γ (scaleOff (Finset.univ.filter fun v => ¬F v ⊆ C)) t) = 0) ∧
      (∀ t, 0 < φ t (R.coordField S l Γ (shareField R.lower R.side) t)) ∧
      ∃ c > 0, ∃ h₀ > 0, ∀ t, ∀ e ∈ Ioc 0 h₀,
        c * e ≤ φ t (Γ (t + e) - Γ t) ∧ ‖Γ (t + e) - Γ t‖ ≤ B * e := by
  classical
  have hl' : l ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hl
  have hloop : ∀ t, R.loop l (t + 1) = R.loop l t := fun t =>
    congrArg T'.extend (R.curve_periodic l t)
  have hcoord : ∀ W t, R.coordField S l Γ W (t + 1) = R.coordField S l Γ W t := fun W t => by
    rw [coordField, coordField, hloop, hper, S.coordRead_add_lattice]
  have hidx : ∀ t : ℝ, ∃ k : Fin R.numPieces,
      t ∈ Ico (R.breaks k.castSucc + ⌊t⌋) (R.breaks k.succ + ⌊t⌋) := fun t => by
    have h0 := Int.fract_nonneg t
    have h1 := Int.fract_lt_one t
    obtain ⟨j, hj, hjmax⟩ := (Finset.univ.filter fun j => R.breaks j ≤ Int.fract t).exists_max_image
      id ⟨0, by simp [R.breaks_zero, h0]⟩
    have hjl : j ≠ Fin.last R.numPieces := fun e => by
      simp [e, R.breaks_last] at hj
      linarith
    have hj' := (Finset.mem_filter.1 hj).2
    refine ⟨j.castPred hjl, ?_, ?_⟩ <;> simp only [Int.fract] at hj' ⊢
    · rw [Fin.castSucc_castPred]
      linarith
    · by_contra hc
      have hmem : (j.castPred hjl).succ ∈ Finset.univ.filter fun j => R.breaks j ≤ Int.fract t := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        simp only [Int.fract]
        linarith
      have hle : (j.castPred hjl).succ ≤ j := hjmax _ hmem
      exact absurd hle (not_le.2 (by simp [Fin.lt_def]))
  choose idx hidx using hidx
  let Dv : ℝ → ℝ × ℝ × ℝ := fun t => R.pieceVelocity S l Γ (idx t) t
  have hDv : ∀ (k : Fin R.numPieces) (n : ℤ), ∀ s ∈ Ico (R.breaks k.castSucc + n)
      (R.breaks k.succ + n), Dv s = R.pieceVelocity S l Γ k s := by
    intro k n s hs
    have hn : ⌊s⌋ = n := Int.floor_eq_iff.2
      ⟨by linarith [hs.1, (R.mem_Icc_breaks k.castSucc).1],
        by linarith [hs.2, (R.mem_Icc_breaks k.succ).2]⟩
    have h := hidx s
    rw [hn] at h
    have e : idx s = k := by
      rcases lt_trichotomy (idx s) k with hlt | heq | hgt
      · have := R.strictMono_breaks.monotone
          (show (idx s).succ ≤ k.castSucc from Fin.le_castSucc_iff.2 (by simpa using hlt))
        linarith [h.2, hs.1]
      · exact heq
      · have := R.strictMono_breaks.monotone
          (show k.succ ≤ (idx s).castSucc from Fin.le_castSucc_iff.2 (by simpa using hgt))
        linarith [h.1, hs.2]
    simp only [Dv, e]
  have hderiv : ∀ s, HasDerivWithinAt Γ (Dv s) (Ici s) s := fun s =>
    (R.hasDerivWithinAt_pieceVelocity hl' hΓ hlift (idx s) ⌊s⌋ (Ico_subset_Icc_self (hidx s))
      ).mono_of_mem_nhdsWithin (mem_of_superset (Ico_mem_nhdsGE (hidx s).2)
        ((Ico_subset_Icc_self).trans (Icc_subset_Icc_left (hidx s).1)))
  have hDp : ∀ s, Dv (s + 1) = Dv s := fun s => by
    have h1 : HasDerivWithinAt (fun u => Γ (u + 1)) (Dv (s + 1)) (Ici s) s := by
      simpa [Function.comp_def] using (hderiv (s + 1)).scomp s
        ((hasDerivWithinAt_id s (Ici s)).add_const 1) fun u (hu : u ∈ Ici s) =>
          (show s + 1 ≤ id u + 1 from add_le_add_left hu 1)
    rw [show (fun u => Γ (u + 1)) = fun u => Γ u + _ from funext hper] at h1
    exact (uniqueDiffWithinAt_Ici s).eq_deriv _ h1 ((hderiv s).add_const _)
  have hbound : ∀ k, ∃ B, ∀ s ∈ Icc (R.breaks k.castSucc + (0 : ℤ)) (R.breaks k.succ + (0 : ℤ)),
      ‖R.pieceVelocity S l Γ k s‖ ≤ B := fun k =>
    isCompact_Icc.exists_bound_of_continuousOn (R.continuousOn_pieceVelocity hl' hΓ hlift k 0)
  choose Bk hBk using hbound
  let B := ∑ k, |Bk k|
  have hB : ∀ s, ‖Dv s‖ ≤ B := fun s => by
    have e : Dv (Int.fract s) = Dv s := by
      have h' := (show Function.Periodic Dv 1 from hDp).sub_int_mul_eq (x := s) ⌊s⌋
      rwa [mul_one] at h'
    have hm := hidx (Int.fract s)
    rw [Int.floor_fract] at hm
    rw [← e]
    exact (hBk _ _ (Ico_subset_Icc_self hm)).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun k _ => abs_nonneg (Bk k)) (Finset.mem_univ _)))
  have hG0 : ∀ t, R.coordField S l Γ (scaleOff (Finset.univ.filter fun v => ¬F v ⊆ C)) t ≠ 0 :=
    fun t h0 => by
    have hq := T'.eq_zero_of_pushField_eq_zero (isParallel_scaleOff _)
      (S.coordRead_injective (Γ t) (h0.trans (map_zero _).symm))
    rw [R.homeo_symm_loop hl'] at hq
    have := congrArg (fun W => ∑ v ∈ Finset.univ.filter fun v => ¬F v ⊆ C, W v) hq
    simp only [sum_scaleOff, R.sum_off_curve, Pi.zero_apply, Finset.sum_const_zero] at this
    nlinarith [hl.1, hl.2]
  obtain ⟨φ, hφ₁, hφ₂, hφ₃, hφ₄, hφ₅⟩ := exists_periodic_covector hΓ hderiv hDp hB hscale
    (hcoord _) hG0 hshare (hcoord _) (fun t => by
    have hk := hidx t
    set k := idx t
    set n := ⌊t⌋
    have hright : ∀ᶠ s in 𝓝[≥] t, Dv s = R.pieceVelocity S l Γ k s :=
      eventually_of_mem (Ico_mem_nhdsGE hk.2) fun s hs => hDv k n s ⟨hk.1.trans hs.1, hs.2⟩
    obtain ⟨k', n', ht', hj, hleft⟩ : ∃ k' : Fin R.numPieces, ∃ n' : ℤ,
        t ∈ Icc (R.breaks k'.castSucc + n') (R.breaks k'.succ + n') ∧
        (k = k' ∨ t = R.breaks k.castSucc + n ∧ t = R.breaks k'.succ + n') ∧
        R.breaks k'.castSucc + n' < t := by
      rcases hk.1.eq_or_lt with heq | hlt
      · by_cases h0 : k.1 = 0
        · have hN : R.numPieces - 1 < R.numPieces := by have := R.three_le; omega
          have e : (⟨R.numPieces - 1, hN⟩ : Fin R.numPieces).succ = Fin.last _ :=
            Fin.ext (by simp; omega)
          have hk0 : R.breaks k.castSucc = 0 := by
            rw [show k.castSucc = 0 from Fin.ext (by simpa using h0), R.breaks_zero]
          have hlast := R.breaks_lt ⟨R.numPieces - 1, hN⟩
          rw [e, R.breaks_last] at hlast
          refine ⟨⟨R.numPieces - 1, hN⟩, n - 1, ⟨?_, ?_⟩, .inr ⟨heq.symm, ?_⟩, ?_⟩ <;>
            push_cast <;> (try simp only [e, R.breaks_last]) <;> linarith
        · have hN : k.1 - 1 < R.numPieces := by omega
          have e : (⟨k.1 - 1, hN⟩ : Fin R.numPieces).succ = k.castSucc :=
            Fin.ext (by simp; omega)
          have hlast := R.breaks_lt ⟨k.1 - 1, hN⟩
          rw [e] at hlast
          refine ⟨⟨k.1 - 1, hN⟩, n, ⟨?_, ?_⟩, .inr ⟨heq.symm, ?_⟩, ?_⟩ <;>
            (try simp only [e]) <;> linarith
      · exact ⟨k, n, Ico_subset_Icc_self hk, .inl rfl, hlt⟩
    obtain ⟨ψ, hψ₁, hψ₂, hψ₃, hψ₄⟩ := R.exists_local_covector (S := S) (Γ := Γ) h hδ hl
      (Ico_subset_Icc_self hk) ht' hj
    refine ⟨ψ, hψ₁, hψ₂, _, half_pos (lt_min hψ₃ hψ₄), ?_⟩
    rw [← nhdsLT_sup_nhdsGE, eventually_sup]
    have hlim : ∀ {j : Fin R.numPieces} {i : ℤ},
        t ∈ Icc (R.breaks j.castSucc + i) (R.breaks j.succ + i) →
        0 < ψ (R.pieceVelocity S l Γ j t) →
        min (ψ (R.pieceVelocity S l Γ k t)) (ψ (R.pieceVelocity S l Γ k' t)) ≤
          ψ (R.pieceVelocity S l Γ j t) →
        ∀ᶠ s in 𝓝[Icc (R.breaks j.castSucc + i) (R.breaks j.succ + i)] t,
          min (ψ (R.pieceVelocity S l Γ k t)) (ψ (R.pieceVelocity S l Γ k' t)) / 2 ≤
            ψ (R.pieceVelocity S l Γ j s) := fun hmem hpos hle =>
      ((ψ.continuous.continuousAt.comp_continuousWithinAt
        (R.continuousOn_pieceVelocity hl' hΓ hlift _ _ t hmem)).eventually
          (Ioi_mem_nhds (lt_of_lt_of_le (half_lt_self (lt_min hψ₃ hψ₄)) hle))).mono
        fun _ => le_of_lt
    have hleft' : Icc (R.breaks k'.castSucc + n') (R.breaks k'.succ + n') ∈ 𝓝[<] t :=
      mem_of_superset (Ioo_mem_nhdsLT hleft) fun s hs => ⟨hs.1.le, hs.2.le.trans ht'.2⟩
    have hright' : Icc (R.breaks k.castSucc + n) (R.breaks k.succ + n) ∈ 𝓝[≥] t :=
      mem_of_superset (Ico_mem_nhdsGE hk.2) fun s hs => ⟨hk.1.trans hs.1, hs.2.le⟩
    constructor
    · filter_upwards [(hlim ht' hψ₄ (min_le_right _ _)).filter_mono (nhdsWithin_le_of_mem hleft'),
        Ioo_mem_nhdsLT hleft] with s hs hs'
      rwa [hDv k' n' s ⟨hs'.1.le, hs'.2.trans_le ht'.2⟩]
    · filter_upwards [(hlim (Ico_subset_Icc_self hk) hψ₃ (min_le_left _ _)).filter_mono
        (nhdsWithin_le_of_mem hright'), hright] with s hs hs'
      rwa [hs'])
  exact ⟨φ, B, hφ₁, hφ₂, hφ₃, hφ₄, hφ₅⟩

end RibbonCycle

end SmoothTriangulation

end Canon

end
