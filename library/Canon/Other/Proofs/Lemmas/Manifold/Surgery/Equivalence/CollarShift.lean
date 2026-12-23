import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Absorption
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.OffFinite
import Canon.Other.Proofs.Lemmas.Manifold.ShearOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CollarGluing
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Shifts along collars

A collar of a piece may be sheared along its line away from the negative end. So two glued
manifolds are homeomorphic, smoothly off finitely many points, as soon as their pieces are
identified by maps which are translations along the collars over matching surface maps: the two
translations are interpolated across the collar.

## Main results

* `IsCollar.exists_shift`;
* `IsGluedAlong.isHomeomorphicOffPoints`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {A : Type} [TopologicalSpace A]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A] [IsManifold (𝓡 3) ∞ A]
  {oA : ManifoldOrientation (𝓡 3) A} {C : F × ℝ → A}

omit [IsManifold (𝓡 2) ∞ F] [IsManifold (𝓡 3) ∞ A] in
/-- The collar as a partial diffeomorphism inverts smoothly at the points of the collar. -/
theorem IsCollar.contMDiffAt_invFun [Nonempty F] (hC : IsCollar C) {a : A} (ha : a ∈ range C) :
    ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ (invFun C) a :=
  ((hC.isLocalDiffeomorph.toPartialDiffeomorphOfInjective hC.injective).contMDiffOn_invFun)
    |>.contMDiffAt (hC.isOpenEmbedding.isOpen_range.mem_nhds ha)

omit [IsManifold (𝓡 2) ∞ F] [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
  [IsManifold (𝓡 3) ∞ A] in
/-- The speed of a function along the line is its differential on the unit vector of the line. -/
theorem differential_apply_line {w : F × ℝ → ℝ} {z : F × ℝ}
    (hw : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) w z) :
    (differential ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) w z (0, 1) : ℝ) = deriv (fun s => w (z.1, s)) z.2 := by
  have hι : HasMFDerivAt 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) (fun s : ℝ => (z.1, s)) z.2 _ :=
    (hasMFDerivAt_const z.1 z.2).prodMk (hasMFDerivAt_id z.2)
  have h := (HasMFDerivAt.comp (g := w) (f := fun s : ℝ => (z.1, s)) z.2 hw.hasMFDerivAt hι)
  have hd : HasFDerivAt (fun s : ℝ => w (z.1, s))
      ((differential ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) w z).comp
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ))) z.2 :=
    hasMFDerivAt_iff_hasFDerivAt.1 h
  rw [hd.hasDerivAt.deriv]
  rfl

/-- A collar may be sheared by any bounded smooth function vanishing towards the negative end, as
long as no point of the line is turned back. -/
theorem IsCollar.exists_shift [Nonempty F] (hC : IsCollar C) {oF : ManifoldOrientation (𝓡 2) F}
    (hCo : ∀ z, PreservesOrientationAt (oF.prod ManifoldOrientation.real) oA C z)
    {w : F × ℝ → ℝ} (hw : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ w) {T : ℝ}
    (hT : ∀ p t, t ≤ T → w (p, t) = 0) {b : ℝ} (hb : ∀ z, |w z| ≤ b)
    (hspeed : ∀ p t, 0 < 1 + deriv (fun s => w (p, s)) t) :
    ∃ R : A ≃ₘ⟮𝓡 3, 𝓡 3⟯ A, (∀ p t, R (C (p, t)) = C (p, t + w (p, t))) ∧
      (∀ a ∉ range C, R a = a) ∧ IsOrientationPreserving oA oA R := by
  classical
  have hds : ∀ p, Differentiable ℝ fun s => w (p, s) := fun p =>
    (contMDiff_iff_contDiff.1 (hw.comp (contMDiff_const.prodMk contMDiff_id))).differentiable
      (by simp)
  have hderiv : ∀ p t, deriv (fun s => s + w (p, s)) t = 1 + deriv (fun s => w (p, s)) t :=
    fun p t => by rw [deriv_fun_add differentiableAt_fun_id (hds p t), deriv_id'']
  have hmono : ∀ p, StrictMono fun s => s + w (p, s) := fun p =>
    strictMono_of_deriv_pos fun t => by rw [hderiv]; exact hspeed p t
  set K : F × ℝ → F × ℝ := fun z => (z.1, z.2 + w z)
  have hKs : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ K :=
    contMDiff_fst.prodMk (contMDiff_snd.add hw)
  have hKb : Bijective K := by
    refine ⟨fun z z' h => ?_, fun z => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      obtain ⟨p, t⟩ := z
      obtain ⟨p', t'⟩ := z'
      obtain rfl : p = p' := h1
      exact Prod.ext rfl ((hmono p).injective h2)
    · have hcont : Continuous fun s => s + w (z.1, s) := continuous_id.add (hds z.1).continuous
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc (f := fun s => s + w (z.1, s))
        (a := z.2 - b) (b := z.2 + b)
        (by linarith [(abs_nonneg (w z)).trans (hb z)]) hcont.continuousOn
        (show z.2 ∈ Icc _ _ from ⟨by linarith [(abs_le.1 (hb (z.1, z.2 - b))).2],
          by linarith [(abs_le.1 (hb (z.1, z.2 + b))).1]⟩)
      exact ⟨(z.1, s), Prod.ext rfl hs⟩
  have hspeedK : ∀ z : F × ℝ, 0 <
      (differential ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) (fun y => y.2 + w y) z (0, 1) : ℝ) := fun z => by
    rw [differential_apply_line (w := fun y => y.2 + w y)
      ((contMDiff_snd.add hw).mdifferentiable (by simp) z), hderiv]
    exact hspeed _ _
  have hKo : ∀ z, PreservesOrientationAt (oF.prod ManifoldOrientation.real)
      (oF.prod ManifoldOrientation.real) K z := fun z =>
    (preservesOrientationAt_shear_iff (ψ := fun p => p) (w := fun y => y.2 + w y)
      mdifferentiableAt_id
      (by rw [differential, show (fun p : F => p) = id from rfl, mfderiv_id]; exact bijective_id)
      ((contMDiff_snd.add hw).mdifferentiable (by simp) z) (hspeedK z)).2
      (preservesOrientationAt_id _)
  have hKl : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ K := fun z =>
    isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint univ_mem hKs.contMDiffOn (hKo z).bijective
  set K' := Manifold.diffeomorphOfBijectiveLocal K hKl hKb
  have hKT : ∀ p t, t ≤ T → K' (p, t) = (p, t) := fun p t ht => by simp [K', K, hT p t ht]
  -- Where the collar is at times below `T` nothing moves.
  set O := (C '' (univ ×ˢ Ici T))ᶜ
  have hO : IsOpen O := (hC.isClosed_ends T).isOpen_compl
  let G : ((F × ℝ) → (F × ℝ)) → A → A := fun k a => if a ∈ range C then C (k (invFun C a)) else a
  have hGC : ∀ k z, G k (C z) = C (k z) := fun k z => by
    simp [G, leftInverse_invFun hC.injective z]
  have hGout : ∀ k, ∀ a ∉ range C, G k a = a := fun k a ha => if_neg ha
  have hGO : ∀ k : (F × ℝ) → (F × ℝ), (∀ p t, t ≤ T → k (p, t) = (p, t)) → EqOn (G k) id O := by
    intro k hk a ha
    by_cases h : a ∈ range C
    · obtain ⟨⟨p, t⟩, rfl⟩ := h
      rw [hGC, hk p t (le_of_lt (not_le.1 fun h => ha ⟨(p, t), ⟨mem_univ _, h⟩, rfl⟩))]
      rfl
    · exact hGout k a h
  have hOr : ∀ a ∉ range C, a ∈ O := fun a ha ⟨z, _, e⟩ => ha ⟨z, e⟩
  have hGs : ∀ k : (F × ℝ) → (F × ℝ), ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ k →
      (∀ p t, t ≤ T → k (p, t) = (p, t)) → ContMDiff (𝓡 3) (𝓡 3) ∞ (G k) := by
    intro k hk hkT a
    by_cases ha : a ∈ range C
    · refine ((hC.isLocalDiffeomorph.contMDiff.comp hk).contMDiffAt.comp a
        (hC.contMDiffAt_invFun ha)).congr_of_eventuallyEq ?_
      exact eventually_of_mem (hC.isOpenEmbedding.isOpen_range.mem_nhds ha) fun x hx => if_pos hx
    · exact contMDiffAt_id.congr_of_eventuallyEq
        (eventually_of_mem (hO.mem_nhds (hOr a ha)) (hGO k hkT))
  have hKT' : ∀ p t, t ≤ T → K'.symm (p, t) = (p, t) := fun p t ht =>
    K'.injective ((K'.apply_symm_apply _).trans (hKT p t ht).symm)
  have hinv : ∀ k l : (F × ℝ) → (F × ℝ), (∀ z, k (l z) = z) → ∀ a, G k (G l a) = a := by
    intro k l hkl a
    by_cases ha : a ∈ range C
    · obtain ⟨z, rfl⟩ := ha
      rw [hGC, hGC, hkl]
    · rw [hGout l a ha, hGout k a ha]
  refine ⟨{ toFun := G K'
            invFun := G K'.symm
            left_inv := hinv _ _ K'.symm_apply_apply
            right_inv := hinv _ _ K'.apply_symm_apply
            contMDiff_toFun := hGs _ K'.contMDiff hKT
            contMDiff_invFun := hGs _ K'.symm.contMDiff hKT' }, fun p t => ?_, hGout K',
            fun a => ?_⟩
  · exact (hGC _ _).trans (by simp [K', K])
  change PreservesOrientationAt oA oA (G K') a
  by_cases ha : a ∈ range C
  · obtain ⟨z, rfl⟩ := ha
    have hCd := hC.isLocalDiffeomorph.mdifferentiable (n := ∞) (by simp)
    have hcomp : PreservesOrientationAt (oF.prod ManifoldOrientation.real) oA (G K' ∘ C) z := by
      rw [show G K' ∘ C = C ∘ K from funext fun y => (hGC _ y).trans (by simp [K'])]
      exact (hCo (K z)).comp (hKo z) (hCd _) (hKs.mdifferentiable (by simp) z)
    exact (hCo z).of_comp_right hcomp ((hGs _ K'.contMDiff hKT).mdifferentiable (by simp) _) (hCd _)
  · exact (preservesOrientationAt_id a).congr
      (eventually_of_mem (hO.mem_nhds (hOr a ha)) (hGO _ hKT))

section Gluing

variable {F' : Type}
  {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B]
  [IsManifold (𝓡 3) ∞ B] {oB : ManifoldOrientation (𝓡 3) B}
  {A' : Type} [TopologicalSpace A'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A']
  [IsManifold (𝓡 3) ∞ A'] {oA' : ManifoldOrientation (𝓡 3) A'}
  {B' : Type} [TopologicalSpace B'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B']
  [IsManifold (𝓡 3) ∞ B'] {oB' : ManifoldOrientation (𝓡 3) B'}
  {CA : F × ℝ → A} {CB : F × ℝ → B} {CA' : F' × ℝ → A'} {CB' : F' × ℝ → B'}

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] in
/-- A pair of maps of the pieces which agree on glued points is one map of the glued manifold. -/
theorem IsGlueData.exists_map {φ : F → F} {M : ClosedOrientedManifold 3} {jA : A → M.carrier}
    {jB : B → M.carrier} (g : IsGlueData oA oB CA CB φ jA jB) {X : Type*} {fA : A → X}
    {fB : B → X} (h : ∀ a b, jA a = jB b → fA a = fB b) :
    ∃ f : M.carrier → X, (∀ a, f (jA a) = fA a) ∧ ∀ b, f (jB b) = fB b := by
  classical
  have hx : ∀ x, (∃ a, jA a = x) ∨ ∃ b, jB b = x := fun x => eq_univ_iff_forall.1 g.cover x
  refine ⟨fun x => if hA : ∃ a, jA a = x then fA hA.choose else
    fB ((hx x).resolve_left hA).choose, fun a => ?_, fun b => ?_⟩
  · have hA : ∃ a', jA a' = jA a := ⟨a, rfl⟩
    simp only [dif_pos hA]
    exact congrArg fA (g.injective_left hA.choose_spec)
  · by_cases hA : ∃ a, jA a = jB b
    · simp only [dif_pos hA]
      exact h _ _ hA.choose_spec
    · simp only [dif_neg hA]
      exact congrArg fB (g.injective_right ((hx (jB b)).resolve_left hA).choose_spec)

/-- Two glued manifolds are homeomorphic, smoothly off finitely many points, if their pieces are
identified by homeomorphisms, smooth off finitely many points, which are translations along the
collars over surface maps commuting with the gluing maps. -/
theorem IsGluedAlong.isHomeomorphicOffPoints [CompactSpace F] [Nonempty F]
    {M M' : ClosedOrientedManifold 3} {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} {φ' : F' → F'}
    (g : IsGluedAlong M oA oB CA CB φ) (g' : IsGluedAlong M' oA' oB' CA' CB' φ')
    (hA : IsCollar CA) (hB : IsCollar CB) {oFA oFB : ManifoldOrientation (𝓡 2) F}
    (hAo : ∀ z, PreservesOrientationAt (oFA.prod ManifoldOrientation.real) oA CA z)
    (hBo : ∀ z, PreservesOrientationAt (oFB.prod ManifoldOrientation.real) oB CB z)
    (ea : A ≃ₜ A') (eb : B ≃ₜ B') {Pa : Set A} {Pb : Set B} (hPa : Pa.Finite) (hPb : Pb.Finite)
    (hea : ∀ a ∉ Pa, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ea a ∧
      PreservesOrientationAt oA oA' ea a)
    (heb : ∀ b ∉ Pb, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ eb b ∧
      PreservesOrientationAt oB oB' eb b)
    {ψa ψb : F → F'} {δa δb : F → ℝ} (hψb : Surjective ψb)
    (hδa : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ δa) (hδb : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ δb)
    (hca : ∀ p t, ea (CA (p, t)) = CA' (ψa p, t + δa p))
    (hcb : ∀ p t, eb (CB (p, t)) = CB' (ψb p, t + δb p))
    (hφ : ∀ p, φ' (ψb p) = ψa (φ p)) : IsHomeomorphicOffPoints M M' := by
  obtain ⟨jA, jB, g⟩ := g
  obtain ⟨jA', jB', g'⟩ := g'
  obtain ⟨K, hK0, hK⟩ := exists_bound_deriv_smoothTransition
  set s : F → ℝ := fun p => δb p + δa (φ p)
  have hs : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ s := hδb.add (hδa.comp φ.contMDiff)
  obtain ⟨S, hS⟩ := (isCompact_range hs.continuous.abs).bddAbove
  replace hS : ∀ p, |s p| ≤ max S 0 := fun p => (hS ⟨p, rfl⟩).trans (le_max_left _ _)
  set L := K * max S 0 + 1
  have hL : 0 < L := by positivity
  set u : ℝ → ℝ := fun t => Real.smoothTransition (t / L)
  have hu : ContDiff ℝ ∞ u := Real.smoothTransition.contDiff.comp (contDiff_id.div_const L)
  have hu' : ∀ p t, |deriv u t * s p| < 1 := fun p t => by
    have : deriv u t = deriv Real.smoothTransition (t / L) / L := by
      have := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        (t / L)).hasDerivAt.comp t ((hasDerivAt_id t).div_const L)
      rw [div_eq_mul_one_div]
      exact this.deriv
    rw [this, abs_mul, abs_div, abs_of_pos hL, div_mul_eq_mul_div, div_lt_one hL]
    exact lt_of_le_of_lt (mul_le_mul (hK _) (hS p) (abs_nonneg _) hK0) (lt_add_one _)
  have hu1 : ∀ t, |u t| ≤ 1 := fun t =>
    abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg (t / L)], Real.smoothTransition.le_one _⟩
  set wB : F × ℝ → ℝ := fun z => -(u z.2 * s z.1)
  set wA : F × ℝ → ℝ := fun z => (u (-z.2) - 1) * s (φ.symm z.1)
  have hwB : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ wB :=
    ((hu.contMDiff.comp contMDiff_snd).mul (hs.comp contMDiff_fst)).neg
  have hwA : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ wA :=
    ((hu.contMDiff.comp contMDiff_snd.neg).sub contMDiff_const).mul
      (hs.comp (φ.symm.contMDiff.comp contMDiff_fst))
  have hud : Differentiable ℝ u := hu.differentiable (by simp)
  obtain ⟨RA, hRA, -, hRAo⟩ := hA.exists_shift hAo hwA (T := -L)
    (fun p t ht => by
      simp [wA, u, Real.smoothTransition.one_of_one_le ((one_le_div hL).2 (by linarith : L ≤ -t))])
    (b := 2 * max S 0) (fun z => by
      rw [abs_mul]
      refine mul_le_mul ((abs_sub _ _).trans ?_) (hS _) (abs_nonneg _) (by norm_num)
      linarith [hu1 (-z.2), abs_one (α := ℝ)])
    (fun p t => by
      have : deriv (fun x => wA (p, x)) t = -deriv u (-t) * s (φ.symm p) := by
        refine HasDerivAt.deriv ?_
        have := (((hud (-t)).hasDerivAt.comp t ((hasDerivAt_id t).neg)).sub_const 1).mul_const
          (s (φ.symm p))
        simpa [wA] using this
      rw [this, neg_mul]
      linarith [(abs_lt.1 (hu' (φ.symm p) (-t))).2])
  obtain ⟨RB, hRB, hRBout, hRBo⟩ := hB.exists_shift hBo hwB (T := 0)
    (fun p t ht => by
      simp [wB, u, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hL.le)])
    (b := max S 0) (fun z => by
      rw [abs_neg, abs_mul]
      exact (mul_le_mul (hu1 _) (hS _) (abs_nonneg _) zero_le_one).trans (one_mul _).le)
    (fun p t => by
      have : deriv (fun x => wB (p, x)) t = -(deriv u t * s p) :=
        (((hud t).hasDerivAt.mul_const (s p)).neg).deriv
      rw [this]
      linarith [(abs_lt.1 (hu' p t)).2])
  set fA : A → M'.carrier := fun a => jA' (ea (RA a))
  set fB : B → M'.carrier := fun b => jB' (eb (RB b))
  -- On the overlap the two maps agree.
  have hov : ∀ p t, ∃ p' t', eb (RB (CB (p, t))) = CB' (p', t') ∧
      ea (RA (CA (φ p, -t))) = CA' (φ' p', -t') := fun p t => by
    refine ⟨ψb p, t + wB (p, t) + δb p, by rw [hRB, hcb], ?_⟩
    rw [hRA, hca, hφ]
    congr 2
    simp only [wA, wB, s, neg_neg, Diffeomorph.symm_apply_apply]
    ring
  have hagree : ∀ a b, jA a = jB b → fA a = fB b := fun a b hab => by
    obtain ⟨p, t, rfl, rfl⟩ := (g.eq_iff a b).1 hab
    obtain ⟨p', t', hb', ha'⟩ := hov p t
    exact (g'.eq_iff _ _).2 ⟨p', t', hb', ha'⟩
  obtain ⟨f, hfA, hfB⟩ := g.exists_map hagree
  have hback : ∀ a b, fA a = fB b → jA a = jB b := fun a b hab => by
    obtain ⟨p', t', hb', ha'⟩ := (g'.eq_iff _ _).1 hab
    obtain ⟨q, rfl⟩ := hψb p'
    have hq : RB b = CB (q, t' - δb q) := eb.injective (by rw [hb', hcb, sub_add_cancel])
    obtain ⟨⟨p, t⟩, rfl⟩ : b ∈ range CB := by
      by_contra hne
      exact hne ⟨_, ((hRBout b hne).symm.trans hq).symm⟩
    obtain ⟨p'', t'', hb'', ha''⟩ := hov p t
    have ha : ea (RA a) = ea (RA (CA (φ p, -t))) := by
      have h1 : fA (CA (φ p, -t)) = fB (CB (p, t)) :=
        hagree _ _ ((g.eq_iff _ _).2 ⟨p, t, rfl, rfl⟩)
      exact g'.injective_left (hab.trans h1.symm)
    exact (g.eq_iff _ _).2 ⟨p, t, rfl, RA.injective (ea.injective ha)⟩
  have hcover := eq_univ_iff_forall.1 g.cover
  have hbij : Bijective f := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · rcases hcover x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hcover y with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;>
        simp only [hfA, hfB] at hxy
      · exact congrArg jA (RA.injective (ea.injective (g'.injective_left hxy)))
      · exact hback _ _ hxy
      · exact (hback _ _ hxy.symm).symm
      · exact congrArg jB (RB.injective (eb.injective (g'.injective_right hxy)))
    · rcases eq_univ_iff_forall.1 g'.cover y with ⟨a', rfl⟩ | ⟨b', rfl⟩
      · exact ⟨jA (RA.symm (ea.symm a')), by simp [hfA, fA]⟩
      · exact ⟨jB (RB.symm (eb.symm b')), by simp [hfB, fB]⟩
  have hcA : Continuous fA :=
    g'.isLocalDiffeomorph_left.contMDiff.continuous.comp (ea.continuous.comp RA.continuous)
  have hcB : Continuous fB :=
    g'.isLocalDiffeomorph_right.contMDiff.continuous.comp (eb.continuous.comp RB.continuous)
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x => by
    rcases hcover x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have : Tendsto f (map jA (𝓝 a)) (𝓝 (f (jA a))) := by
        rw [tendsto_map'_iff, hfA, show f ∘ jA = fA from funext hfA]
        exact hcA.continuousAt
      rwa [g.isLocalDiffeomorph_left.isLocalHomeomorph.map_nhds_eq] at this
    · have : Tendsto f (map jB (𝓝 b)) (𝓝 (f (jB b))) := by
        rw [tendsto_map'_iff, hfB, show f ∘ jB = fB from funext hfB]
        exact hcB.continuousAt
      rwa [g.isLocalDiffeomorph_right.isLocalHomeomorph.map_nhds_eq] at this
  set h : M.carrier ≃ₜ M'.carrier := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f hbij) hcont
  set P : Set M.carrier := jA '' (RA ⁻¹' Pa) ∪ jB '' (RB ⁻¹' Pb)
  have hP : P.Finite := ((hPa.preimage RA.injective.injOn).image jA).union
    ((hPb.preimage RB.injective.injOn).image jB)
  have key : ∀ x ∉ P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h x ∧
      PreservesOrientationAt M.orientation M'.orientation h x := fun x hx => by
    rcases hcover x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨hd, ho⟩ := hea (RA a) fun ha => hx (.inl ⟨a, ha, rfl⟩)
      have hd' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ fA a :=
        (((RA.isLocalDiffeomorph a).comp (𝓡 3) A' hd).comp (𝓡 3) M'.carrier
          (g'.isLocalDiffeomorph_left _))
      have he : h ∘ jA = fA := funext hfA
      have hjA := g.isLocalDiffeomorph_left a
      have hh : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h (jA a) := hjA.of_comp_right (he ▸ hd')
      refine ⟨hh, (show PreservesOrientationAt oA M.orientation jA a from
        g.preservesOrientation_left a).of_comp_right ?_ (hh.mdifferentiableAt (by simp))
        (hjA.mdifferentiableAt (by simp))⟩
      rw [he]
      exact PreservesOrientationAt.comp (g := jA') (f := ea ∘ RA) (g'.preservesOrientation_left _)
        (PreservesOrientationAt.comp (g := ea) (f := RA) ho (hRAo a)
          (hd.mdifferentiableAt (by simp)) (RA.mdifferentiable (by simp) a))
        ((g'.isLocalDiffeomorph_left _).mdifferentiableAt (by simp))
        (((RA.isLocalDiffeomorph a).comp (𝓡 3) A' hd).mdifferentiableAt (by simp))
    · obtain ⟨hd, ho⟩ := heb (RB b) fun hb => hx (.inr ⟨b, hb, rfl⟩)
      have hd' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ fB b :=
        (((RB.isLocalDiffeomorph b).comp (𝓡 3) B' hd).comp (𝓡 3) M'.carrier
          (g'.isLocalDiffeomorph_right _))
      have he : h ∘ jB = fB := funext hfB
      have hjB := g.isLocalDiffeomorph_right b
      have hh : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h (jB b) := hjB.of_comp_right (he ▸ hd')
      refine ⟨hh, (show PreservesOrientationAt oB M.orientation jB b from
        g.preservesOrientation_right b).of_comp_right ?_ (hh.mdifferentiableAt (by simp))
        (hjB.mdifferentiableAt (by simp))⟩
      rw [he]
      exact PreservesOrientationAt.comp (g := jB') (f := eb ∘ RB) (g'.preservesOrientation_right _)
        (PreservesOrientationAt.comp (g := eb) (f := RB) ho (hRBo b)
          (hd.mdifferentiableAt (by simp)) (RB.mdifferentiable (by simp) b))
        ((g'.isLocalDiffeomorph_right _).mdifferentiableAt (by simp))
        (((RB.isLocalDiffeomorph b).comp (𝓡 3) B' hd).mdifferentiableAt (by simp))
  exact ⟨h, P, hP, isTopologicallyOrientationPreserving_of_finite h hP (fun x hx => (key x hx).1)
    fun x hx => (key x hx).2, key⟩

end Gluing

end Canon
