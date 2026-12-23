import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonCollar
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonSquare
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The two shifted fields along a ribbon

Along a ribbon cycle on the core of a shifted tube the singular field of the subdivision, shifted
to the backward field at the core, and the opposite mixture, shifted and turned there, are joined
without zeros on the strip, rel the inner end and by the straight segment at the outer one.

## Main results

* `Canon.SmoothTriangulation.RibbonCycle.exists_stripHomotopy`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

namespace ShiftedTube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  (S : ShiftedTube M)

/-- The images of a continuous family of vectors of the coordinates are continuous. -/
theorem continuous_mfderiv_logTube {α : Type*} [TopologicalSpace α] {Γ K : α → ℝ × ℝ × ℝ}
    (hΓ : Continuous Γ) (hK : Continuous K) :
    Continuous fun a => (⟨S.logTube (Γ a), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) S.logTube (Γ a) (K a)⟩ :
      TangentBundle (𝓡 3) M) :=
  (ContMDiff.continuous_tangentMap (fun p => (S.isLocalDiffeomorphAt_logTube p).contMDiffAt)
    (by simp)).comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ × ℝ)).symm.continuous.comp
      (hΓ.prodMk hK))

/-- A field continuous on the collar is read continuously along a lift. -/
theorem continuous_coordRead_section {α : Type*} [TopologicalSpace α] {Γ : α → ℝ × ℝ × ℝ}
    {q : α → M} (hΓ : Continuous Γ) (hlift : ∀ a, Γ a ∈ logDomain ∧ S.logTube (Γ a) = q a)
    {W : ∀ x : M, TangentSpace (𝓡 3) x}
    (hW : ContinuousOn (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) M)) S.collar) :
    Continuous fun a => S.coordRead (Γ a) (W (q a)) := by
  rw [← continuousOn_univ]
  refine S.continuousOn_coordRead hΓ.continuousOn (Continuous.continuousOn ?_)
  have hq : Continuous q := by
    rw [show q = fun a => S.logTube (Γ a) from funext fun a => (hlift a).2.symm]
    exact S.continuous_logTube.comp hΓ
  exact (hW.comp_continuous hq fun a => ⟨Γ a, hlift a⟩).congr fun a =>
    Bundle.TotalSpace.ext (hlift a).2.symm (heq_of_eq rfl)

end ShiftedTube

namespace SmoothTriangulation

theorem continuous_simplexField {ι : Type*} [Fintype ι] :
    Continuous (simplexField : (ι → ℝ) → ι → ℝ) := by
  refine continuous_pi fun v => ?_
  unfold simplexField
  fun_prop

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] [Nonempty M]
  {T' : SmoothTriangulation 3 M}

/-- A linear image of a shifted field is the broken line through the images. -/
theorem map_coreShift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] V)
    (D : Finset (Fin T'.numVertices)) (e : ℝ) (b R X : ∀ q : M, TangentSpace (𝓡 3) q) (q : M) :
    L (T'.coreShift D e b R X q) = stagedSum (T'.offWeight D q / e - 1) (L (b q)) (L (R q))
      (L (T'.pushField (scaleOff D) q)) (L (X q)) := by
  have e₁ : ∀ k : ℕ, T'.offWeight D q / e - 1 - k = T'.offWeight D q / e - (k + 1 : ℕ) := fun k =>
    by push_cast; ring
  have aux : ∀ (a₁ a₂ a₃ : ℝ) (v₁ v₂ v₃ v₄ : (EuclideanSpace ℝ (Fin 3))),
      L ((1 - a₃) • ((1 - a₂) • ((1 - a₁) • v₁ + a₁ • v₂) + a₂ • v₃) + a₃ • v₄) =
        (1 - a₃) • ((1 - a₂) • ((1 - a₁) • L v₁ + a₁ • L v₂) + a₂ • L v₃) + a₃ • L v₄ :=
    fun a₁ a₂ a₃ v₁ v₂ v₃ v₄ => by simp only [map_add, map_smul]
  refine (aux _ _ _ _ _ _ _).trans ?_
  simp only [stagedSum, e₁]

end SmoothTriangulation

end Canon

namespace Canon.SmoothTriangulation.RibbonCycle

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  [Nonempty M] {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)} {C : Finset (Fin T.numVertices)} {δ : ℝ}

variable (T T' F C) in
/-- The field of the forward side of a ribbon, shifted to `b` through `V` at the core. -/
def forwardRibbonField (e : ℝ) (b V : ∀ q : M, TangentSpace (𝓡 3) q) (q : M) :
    TangentSpace (𝓡 3) q :=
  T'.coreShift (Finset.univ.filter fun v => ¬F v ⊆ C) e b V T'.stiefelField q

variable (T T' F C) in
/-- The field of the backward side of a ribbon, shifted to `-b` and turned through `V` by the
weight `ρ`. -/
def backwardRibbonField (e : ℝ) (χ ρ : M → ℝ) (b V : ∀ q : M, TangentSpace (𝓡 3) q) (q : M) :
    TangentSpace (𝓡 3) q :=
  Real.cos (π * ρ q) • -(T'.coreShift (Finset.univ.filter fun v => ¬F v ⊆ C) e b V
    (fun q => -T.mixField T' (fun v => simplexBarycentre (F v)) (-1) (χ q) q) q) +
    Real.sin (π * ρ q) • V q

variable (R : RibbonCycle F C δ) (S : ShiftedTube M)

variable {R S}

omit [T2Space M] in
/-- At the points of a cycle no combination of the scaling field with the forward field, the
backward one and the share field with weights of one sign vanishes. -/
theorem combination_ne_zero_at_loop (h : T.IsFlagSubdivision T' F)
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 3)) {l : ℝ} (hl : l ∈ Ioc (0 : ℝ) 1) {χ : ℝ}
    (hχ : χ ∈ Icc (0 : ℝ) 1) (t : ℝ) {a b c d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hpos : 0 < b + c + d) :
    a • T'.pushField (scaleOff (Finset.univ.filter fun v => ¬F v ⊆ C)) (R.loop l t) +
      b • T'.stiefelField (R.loop l t) +
      c • T.mixField T' (fun v => simplexBarycentre (F v)) (-1) χ (R.loop l t) +
      d • T'.pushField (shareField R.lower R.side) (R.loop l t) ≠ 0 := by
  set D := Finset.univ.filter fun v => ¬F v ⊆ C
  rw [h.mixField_eq, ← pushField_simplexField]
  intro h0
  rw [← pushField_combination, add_assoc, ← pushField_combination] at h0
  set Wc := fun y => ((1 - χ) * -1) • flagField F y + χ • simplexField y
  have hW := ((isParallel_scaleOff D).combination isParallel_simplexField a b).combination
    ((h.isParallel_flagField.combination isParallel_simplexField ((1 - χ) * -1) χ).combination
      (isParallel_shareField R.disjoint_lower_side) c d) 1 1
  have h0' : T'.pushField (fun y => (1 : ℝ) • (a • scaleOff D y + b • simplexField y) +
      (1 : ℝ) • (c • Wc y + d • shareField R.lower R.side y)) (R.loop l t) = 0 := by
    rw [pushField_combination, one_smul, one_smul]
    exact h0
  have he := eq_zero_of_pushField_eq_zero hW h0'
  rw [R.homeo_symm_loop ⟨hl.1.le, hl.2⟩] at he
  have hy := R.isRibbonPoint h hδ hl t
  have hS : shareRate R.lower R.side (R.curve l t) (simplexField (R.curve l t)) > 0 := by
    simpa using hy.shareRate_pos (a := 1) ⟨zero_le_one, le_rfl⟩
  have hC : shareRate R.lower R.side (R.curve l t) (Wc (R.curve l t)) > 0 := hy.shareRate_pos hχ
  have hM := hy.shareRate_shareField_pos R.disjoint_lower_side
  have hsum := congrArg (shareRate R.lower R.side (R.curve l t)) he
  rw [shareRate_combination, shareRate_combination, shareRate_combination,
    shareRate_scaleOff R.lower_subset R.side_subset_off] at hsum
  rw [show shareRate R.lower R.side (R.curve l t) 0 = 0 by simp [shareRate]] at hsum
  rcases hb.eq_or_lt with hb' | hb'
  · rcases hc.eq_or_lt with hc' | hc'
    · nlinarith [mul_pos (by linarith : 0 < d) hM]
    · nlinarith [mul_nonneg hd hM.le, mul_pos hc' hC]
  · nlinarith [mul_nonneg hc hC.le, mul_nonneg hd hM.le, mul_pos hb' hS]

omit [T2Space M] in
/-- The straight homotopy of the unshifted fields along a strip is continuous. -/
theorem continuousOn_mixSegment (h : T.IsFlagSubdivision T' F) {χ : M → ℝ} (hχ : Continuous χ)
    {A : Set (ℝ × ℝ × ℝ)} (hA : ∀ a ∈ A, a.2.1 ∈ Icc (0 : ℝ) 1) {σ : ℝ × ℝ × ℝ → ℝ}
    (hσ : Continuous σ) :
    ContinuousOn (fun a : ℝ × ℝ × ℝ => (⟨R.loop a.2.1 a.2.2,
      (1 - σ a) • T'.stiefelField (R.loop a.2.1 a.2.2) +
        σ a • T.mixField T' (fun v => simplexBarycentre (F v)) (-1) (χ (R.loop a.2.1 a.2.2))
          (R.loop a.2.1 a.2.2)⟩ : TangentBundle (𝓡 3) M)) A := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hq : Continuous fun a : A => R.loop (a : ℝ × ℝ × ℝ).2.1 (a : ℝ × ℝ × ℝ).2.2 :=
    R.continuous_loop_uncurry (by fun_prop) (fun a => hA a a.2) (by fun_prop)
  have hy : Continuous fun a : A =>
      (T'.homeo.symm (R.loop (a : ℝ × ℝ × ℝ).2.1 (a : ℝ × ℝ × ℝ).2.2)).1 :=
    continuous_subtype_val.comp (T'.homeo.symm.continuous.comp hq)
  have hM : Continuous fun a : A => (⟨R.loop (a : ℝ × ℝ × ℝ).2.1 (a : ℝ × ℝ × ℝ).2.2,
      T.mixField T' (fun v => simplexBarycentre (F v)) (-1)
        (χ (R.loop (a : ℝ × ℝ × ℝ).2.1 (a : ℝ × ℝ × ℝ).2.2))
          (R.loop (a : ℝ × ℝ × ℝ).2.1 (a : ℝ × ℝ × ℝ).2.2)⟩ : TangentBundle (𝓡 3) M) := by
    simp only [h.mixField_eq]
    exact T'.continuous_pushField hq
      (fun _ => h.isParallel_flagField.combination isParallel_simplexField _ _)
      ((((continuous_const.sub (hχ.comp hq)).mul continuous_const).smul
        ((continuous_flagField F).comp hy)).add
        ((hχ.comp hq).smul (continuous_simplexField.comp hy)))
  have hS : Continuous fun a : A => (⟨R.loop (a : ℝ × ℝ × ℝ).2.1 (a : ℝ × ℝ × ℝ).2.2,
      T'.stiefelField (R.loop (a : ℝ × ℝ × ℝ).2.1 (a : ℝ × ℝ × ℝ).2.2)⟩ :
        TangentBundle (𝓡 3) M) :=
    T'.continuous_pushField hq (W := fun _ => simplexField) (fun _ => isParallel_simplexField)
      (continuous_simplexField.comp hy)
  exact continuous_tangentFamily_add
    (NonsingularVectorField.continuous_smul_family hS
      (continuous_const.sub (hσ.comp continuous_subtype_val)))
    (NonsingularVectorField.continuous_smul_family hM (hσ.comp continuous_subtype_val))

omit [T2Space M] in
/-- The square of a ribbon in the coordinates of a lift of a deep strip. -/
theorem exists_coordSquare (h : T.IsFlagSubdivision T' F) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 3))
    (hcore : ∀ t, T'.extend (R.coreWeight t) ∈ S.core)
    {b V : ∀ q : M, TangentSpace (𝓡 3) q}
    (hb : ∀ p ∈ ShiftedTube.logDomain, ∃ β : ℝ, β ≠ 0 ∧ b (S.logTube p) =
      mfderiv 𝓘(ℝ, (ℝ × ℝ × ℝ)) (𝓡 3) S.logTube p ((β, 0, 0) : (ℝ × ℝ × ℝ)))
    (hV : ∀ p ∈ ShiftedTube.logDomain, ∃ ν : ℝ, 0 < ν ∧ V (S.logTube p) =
      mfderiv 𝓘(ℝ, (ℝ × ℝ × ℝ)) (𝓡 3) S.logTube p ((0, 0, ν) : (ℝ × ℝ × ℝ)))
    (hbc : ContinuousOn (fun q => (⟨q, b q⟩ : TangentBundle (𝓡 3) M)) S.collar)
    (hVc : ContinuousOn (fun q => (⟨q, V q⟩ : TangentBundle (𝓡 3) M)) S.collar)
    {χ ρ : M → ℝ} (hρc : Continuous ρ) (hρI : ∀ q, ρ q ∈ Icc (0 : ℝ) 1) {e ld l₀ : ℝ}
    (he : 0 < e ∧ 4 * e < 1) (hld : 0 < ld ∧ ld ≤ l₀) (hl₀ : l₀ ≤ e)
    (hρe : ∀ q, e ≤ T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q → ρ q = 0)
    (hρ₀ : ∀ t, ρ (R.loop l₀ t) = 1) (hχ0 : ∀ l ∈ Ioc 0 (4 * e), ∀ t, χ (R.loop l t) = 0)
    (hrise : ∀ s ∈ T'.complex.faces, ∀ κ ∈ closedSimplex s, T'.extend κ ∈ S.core →
      (∀ v ∈ Finset.univ.filter (fun v => ¬F v ⊆ C), κ v = 0) → ∀ o ∈ closedSimplex s,
      (∀ v ∉ Finset.univ.filter (fun v => ¬F v ⊆ C), o v = 0) →
        ∀ l ∈ Ioc 0 (4 * e), S.RisesAlong T' s κ o l)
    (hseg : ∀ q, 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q →
      T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q ≤ 4 * e →
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) • T'.pushField (scaleOff (Finset.univ.filter fun v => ¬F v ⊆ C)) q +
          s • T.mixField T' (fun v => simplexBarycentre (F v)) 1 a q ≠ 0)
    {Γ : ℝ × ℝ → (ℝ × ℝ × ℝ)} (hΓ : Continuous Γ)
    (hlift : ∀ a, Γ a ∈ ShiftedTube.logDomain ∧
      S.logTube (Γ a) = R.loop (stripHeight ld (4 * e) a.1) a.2)
    {n₀ m₀ : ℤ} (hper : ∀ r t, Γ (r, t + 1) = Γ (r, t) + ((n₀ : ℝ), 2 * π * m₀, 0))
    (hk : n₀ ≠ 0 ∨ m₀ ≠ 0) (hdepth : ∀ t t', (Γ (0, t')).2.2 < (Γ (1, t)).2.2) :
    ∃ K : ℝ → ℝ → ℝ → (ℝ × ℝ × ℝ), Continuous (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2) ∧
      (∀ s a t, K s a (t + 1) = K s a t) ∧ (∀ s a t, K s a t ≠ 0) ∧
      (∀ l ∈ Icc l₀ (4 * e), ∀ t,
        K 0 ((l - l₀) / (4 * e - l₀)) t = S.coordRead (Γ ((l - ld) / (4 * e - ld), t))
          (forwardRibbonField T T' F C e b V (R.loop l t)) ∧
        K 1 ((l - l₀) / (4 * e - l₀)) t = S.coordRead (Γ ((l - ld) / (4 * e - ld), t))
          (backwardRibbonField T T' F C e χ ρ b V (R.loop l t))) ∧
      (∀ s t, K s 0 t = S.coordRead (Γ ((l₀ - ld) / (4 * e - ld), t)) (b (R.loop l₀ t))) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, K s 1 t =
        (1 - min 1 (2 * s)) • S.coordRead (Γ (1, t))
            (forwardRibbonField T T' F C e b V (R.loop (4 * e) t)) +
          min 1 (2 * s) • S.coordRead (Γ (1, t))
            (backwardRibbonField T T' F C e χ ρ b V (R.loop (4 * e) t)) := by
  set D := Finset.univ.filter fun v => ¬F v ⊆ C with hDdef
  set W₂ := fun y => ((1 - (0 : ℝ)) * -1) • flagField F y + (0 : ℝ) • simplexField y with hW₂def
  have h4 : (0 : ℝ) < 4 * e := by linarith [he.1]
  have hld' : 0 < ld ∧ ld < 4 * e ∧ 4 * e < 1 := ⟨hld.1, by linarith [hld.2], he.2⟩
  have hH := stripHeight_mem_Ioo hld'
  have hHle : ∀ a, stripHeight ld (4 * e) a ∈ Ioc 0 (4 * e) := fun a =>
    ⟨(hH a).1, (stripHeight_mem hld'.2.1.le a).2⟩
  let q : ℝ × ℝ → M := fun p => R.loop (stripHeight ld (4 * e) p.1) p.2
  have hlift' : ∀ p, Γ p ∈ ShiftedTube.logDomain ∧ S.logTube (Γ p) = q p := hlift
  have hqc : Continuous q := R.continuous_loop_uncurry
    ((continuous_stripHeight _ _).comp continuous_fst) (fun a => Ioo_subset_Icc_self (hH _))
    continuous_snd
  have hO : ∀ p, T'.offWeight D (q p) = stripHeight ld (4 * e) p.1 := fun p =>
    R.offWeight_loop (Ioo_subset_Icc_self (hH _)) p.2
  -- the coordinates of the fields
  have hcr : ∀ W : ∀ x : M, TangentSpace (𝓡 3) x, ∀ r t,
      S.coordRead (Γ (r, t + 1)) (W (q (r, t + 1))) = S.coordRead (Γ (r, t)) (W (q (r, t))) := by
    intro W r t
    simp only [q]
    rw [R.loop_add_one, hper, S.coordRead_add_lattice]
  have hcf : ∀ (W : (Fin T'.numVertices → ℝ) → Fin T'.numVertices → ℝ), T'.IsParallel W →
      Continuous W → Continuous fun p : ℝ × ℝ => S.coordRead (Γ p) (T'.pushField W (q p)) :=
    fun W hW hWc => R.continuous_coordField S ((continuous_stripHeight _ _).comp continuous_fst)
      (fun a => Ioo_subset_Icc_self (hH _)) continuous_snd hΓ (fun a => (hlift a).2) hW hWc
  let β : ℝ × ℝ → ℝ := fun p => (S.coordRead (Γ p) (b (q p))).1
  let ν : ℝ × ℝ → ℝ := fun p => (S.coordRead (Γ p) (V (q p))).2.2
  have hβeq : ∀ p, S.coordRead (Γ p) (b (q p)) = (β p, 0, 0) ∧ β p ≠ 0 := fun p => by
    obtain ⟨β', hβ', hbq⟩ := hb (Γ p) (hlift' p).1
    rw [(hlift' p).2] at hbq
    have hr : S.coordRead (Γ p) (b (q p)) = (β', 0, 0) := by
      rw [hbq]; exact S.coordRead_mfderiv _ _
    simp only [β, hr]
    exact ⟨trivial, hβ'⟩
  have hνeq : ∀ p, S.coordRead (Γ p) (V (q p)) = (0, 0, ν p) ∧ 0 < ν p := fun p => by
    obtain ⟨ν', hν', hVq⟩ := hV (Γ p) (hlift' p).1
    rw [(hlift' p).2] at hVq
    have hr : S.coordRead (Γ p) (V (q p)) = (0, 0, ν') := by
      rw [hVq]; exact S.coordRead_mfderiv _ _
    simp only [ν, hr]
    exact ⟨trivial, hν'⟩
  let sc : ℝ × ℝ → (ℝ × ℝ × ℝ) := fun p => S.coordRead (Γ p) (T'.pushField (scaleOff D) (q p))
  let W : ℝ × ℝ → (ℝ × ℝ × ℝ) := fun p => S.coordRead (Γ p) (T'.stiefelField (q p))
  let W' : ℝ × ℝ → (ℝ × ℝ × ℝ) := fun p =>
    S.coordRead (Γ p) (T.mixField T' (fun v => simplexBarycentre (F v)) (-1) 0 (q p))
  -- segments
  have hsc0 : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • ((0, 0, 1) : (ℝ × ℝ × ℝ)) + s • sc p ≠ 0 := by
    intro p v hv h0
    obtain ⟨s, hs, hκ, ho⟩ := R.exists_face p.2
    have hl := hHle p.1
    set w : (ℝ × ℝ × ℝ) := S.coordRead (Γ p) (mfderivWithin 𝓘(ℝ, Fin T'.numVertices → ℝ) (𝓡 3)
        T'.extend
      (closedSimplex s) (R.curve (stripHeight ld (4 * e) p.1) p.2)
      (R.outerWeight p.2 - R.coreWeight p.2))
    have hsc : sc p = (stripHeight ld (4 * e) p.1 * (1 - stripHeight ld (4 * e) p.1)) • w :=
      R.coordRead_scaleOff (Ioo_subset_Icc_self (hH _)) hs hκ ho (Γ p)
    rw [hsc] at h0
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_zero, Prod.snd_zero, smul_eq_mul, mul_zero, zero_add, mul_one] at h0
    rcases hv.1.eq_or_lt with rfl | hv0
    · norm_num at h0
    have hc := mul_pos hv0 (mul_pos (hH p.1).1 (sub_pos.2 (hH p.1).2))
    have hrp := (hrise s hs _ hκ (hcore _)
      (fun u hu => R.coreWeight_off _ u (by simpa [D] using hu))
      _ ho (fun u hu => R.outerWeight_core _ u (by simpa [D] using hu)) _ hl).2 (Γ p) (hlift p).1 w
      (hlift p).2 (S.mfderiv_coordRead _ _)
      (by simpa [hv0.ne', (hH p.1).1.ne', (sub_pos.2 (hH p.1).2).ne'] using h0.1)
      (by simpa [hv0.ne', (hH p.1).1.ne', (sub_pos.2 (hH p.1).2).ne'] using h0.2.1)
    nlinarith [h0.2.2, hv.2, mul_pos hc hrp]
  have hmix : ∀ (a : ℝ) p, a ∈ Icc (0 : ℝ) 1 → ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • sc p +
      s • S.coordRead (Γ p) (T.mixField T' (fun v => simplexBarycentre (F v)) 1 a (q p)) ≠ 0 := by
    intro a p ha s hs h0
    refine hseg (q p) (by rw [hO]; exact (hH _).1) (by rw [hO]; exact (hHle _).2) a ha s hs
      (S.coordRead_injective (Γ p) ?_)
    refine Eq.trans ?_ (map_zero _).symm
    rw [← h0]
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))
  have hneg : ∀ x, -T.mixField T' (fun v => simplexBarycentre (F v)) (-1) 0 x =
      T.mixField T' (fun v => simplexBarycentre (F v)) 1 0 x := fun x => by
    rw [h.mixField_eq, h.mixField_eq, pushField_combination, pushField_combination]
    module
  have hscW : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • sc p + s • W p ≠ 0 := fun p s hs => by
    have e1 : T'.stiefelField (q p) =
        T.mixField T' (fun v => simplexBarycentre (F v)) 1 1 (q p) := by
      rw [h.mixField_eq, pushField_combination, ← pushField_simplexField]
      module
    simp only [W, e1]
    exact hmix 1 p ⟨zero_le_one, le_rfl⟩ s hs
  have hscW' : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • sc p + s • -W' p ≠ 0 := fun p s hs => by
    have e1 : -W' p =
        S.coordRead (Γ p) (T.mixField T' (fun v => simplexBarycentre (F v)) 1 0 (q p)) := by
      rw [← hneg]; exact (map_neg _ _).symm
    rw [e1]
    exact hmix 0 p ⟨le_rfl, zero_le_one⟩ s hs
  have hW'c : Continuous W' := by
    have e1 : W' = fun p => S.coordRead (Γ p) (T'.pushField W₂ (q p)) :=
      funext fun p => by simp only [W', h.mixField_eq, hW₂def]
    rw [e1]
    exact hcf W₂ (h.isParallel_flagField.combination isParallel_simplexField _ _)
      (((continuous_flagField F).const_smul ((1 - (0 : ℝ)) * -1)).add
        (continuous_simplexField.const_smul (0 : ℝ)))
  obtain ⟨c, hc, G, G', m, hG, hG', hm, hturn⟩ :=
    R.exists_halfTurn h hδ hcore hld' hrise Γ hΓ hlift hper hk hdepth
  have hq1 : ∀ t, q (1, t) = R.loop (4 * e) t := fun t => by simp [q, stripHeight]
  -- the parameters
  let r : ℝ → ℝ := fun a => (l₀ + a * (4 * e - l₀) - ld) / (4 * e - ld)
  have hd : 0 < 4 * e - ld := sub_pos.2 hld'.2.1
  have hd₀ : 0 < 4 * e - l₀ := by linarith [hl₀, he.1]
  have hr1 : r 1 = 1 := by simp [r, hd.ne']
  have hrH : ∀ a ∈ Icc (0 : ℝ) 1, stripHeight ld (4 * e) (r a) = l₀ + a * (4 * e - l₀) := by
    intro a ha
    have hI : r a ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by nlinarith [ha.1, hld.2]) hd.le,
      (div_le_one hd).2 (by nlinarith [ha.2])⟩
    simp only [stripHeight, projIcc_of_mem _ hI]
    simp only [r]
    rw [div_mul_cancel₀ _ hd.ne']
    ring
  let st : ℝ → ℝ := fun a => max 0 ((l₀ + a * (4 * e - l₀)) / e - 1)
  let u : ℝ → ℝ → ℝ := fun a t => st a - ρ (q (r a, t))
  have hst0 : st 0 = 0 := by
    simp only [st, zero_mul, add_zero]
    exact max_eq_left (sub_nonpos.2 ((div_le_one he.1).2 hl₀))
  have hst1 : st 1 = 3 := by
    simp only [st, one_mul, add_sub_cancel]
    rw [mul_div_cancel_right₀ _ he.1.ne']
    norm_num
  have hqr0 : ∀ t, q (r 0, t) = R.loop l₀ t := fun t => by
    simp [q, hrH 0 (left_mem_Icc.2 zero_le_one)]
  obtain ⟨K, hKc, hKp, hK0, hKγ, hKx, hKy⟩ := LoopOffZero.exists_ribbonSquare (β := β) (ν := ν)
    (sc := sc) (W := W) (W' := W') ((S.continuous_coordRead_section hΓ hlift' hbc).fst)
    ((S.continuous_coordRead_section hΓ hlift' hVc).snd.snd)
    (hcf _ (isParallel_scaleOff D) (continuous_scaleOff D))
    (hcf _ isParallel_simplexField continuous_simplexField) hW'c
    (fun r t => ⟨by simp only [β, hcr b], by simp only [ν, hcr V], hcr _ r t, hcr _ r t, hcr _ r t⟩)
    (fun p => (hβeq p).2) (fun p => (hνeq p).2) hsc0 hscW hscW' hc (G := G) (G' := G') (m := m)
    (fun t => by
      rw [hG, coordField]
      show _ = c • S.coordRead (Γ (1, t)) (T'.pushField (scaleOff D) (q (1, t)))
      rw [hq1]) hG'
    (fun t a b' c' d hb' hc' hd' hp h0 => by
      refine combination_ne_zero_at_loop (R := R) h hδ ⟨h4, he.2.le⟩ (χ := 0)
        ⟨le_rfl, zero_le_one⟩ t (a := a) hb' hc' hd' hp (S.coordRead_injective (Γ (1, t)) ?_)
      refine Eq.trans ?_ (map_zero _).symm
      rw [← h0, hm]
      show _ = a • S.coordRead (Γ (1, t)) (T'.pushField (scaleOff D) (q (1, t))) +
        b' • S.coordRead (Γ (1, t)) (T'.stiefelField (q (1, t))) + c' • S.coordRead (Γ (1, t))
          (T.mixField T' (fun v => simplexBarycentre (F v)) (-1) 0 (q (1, t))) +
        d • R.coordField S (4 * e) (fun u => Γ (1, u)) (shareField R.lower R.side) t
      rw [hq1, coordField]
      have L : ∀ v₁ v₂ v₃ v₄ : (EuclideanSpace ℝ (Fin 3)),
          S.coordRead (Γ (1, t)) (a • v₁ + b' • v₂ + c' • v₃ + d • v₄) =
            a • S.coordRead (Γ (1, t)) v₁ + b' • S.coordRead (Γ (1, t)) v₂ +
              c' • S.coordRead (Γ (1, t)) v₃ + d • S.coordRead (Γ (1, t)) v₄ :=
        fun v₁ v₂ v₃ v₄ => by simp only [map_add, map_smul]
      exact L _ _ _ _)
    hturn (r := r) (st := st) (r₀ := r 0) (by fun_prop) rfl hr1 (by fun_prop) hst0 hst1
    (u := u) ((((by fun_prop : Continuous st)).comp continuous_fst).sub
      (hρc.comp (hqc.comp (((by fun_prop : Continuous r).comp continuous_fst).prodMk
        continuous_snd))))
    (fun a t => by simp only [u, q]; rw [R.loop_add_one])
    (fun t => by simp only [u, hst0, hqr0, hρ₀]; norm_num)
    (fun t => by
      simp only [u, hst1, hr1]
      rw [hρe _ (by rw [hO]; simp [stripHeight]; linarith [he.1])]
      norm_num)
  refine ⟨K, hKc, hKp, hK0, fun l hl t => ?_, fun s t => ?_, fun s hs t => ?_⟩
  · set a := (l - l₀) / (4 * e - l₀)
    have ha : a ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hl.1) hd₀.le, (div_le_one hd₀).2 (by linarith [hl.2])⟩
    have hla : l₀ + a * (4 * e - l₀) = l := by
      simp only [a, div_mul_cancel₀ _ hd₀.ne']; ring
    have hra : r a = (l - ld) / (4 * e - ld) := by simp only [r, hla]
    have hqa : q (r a, t) = R.loop l t := by simp only [q, hrH a ha, hla]
    have hOa : T'.offWeight D (q (r a, t)) = l := by rw [hO, hrH a ha, hla]
    obtain ⟨e₀, e₁⟩ := hKγ ⟨a, ha⟩ t
    rw [← hra, ← hqa]
    refine ⟨e₀.trans ?_, e₁.trans ?_⟩
    · rw [forwardRibbonField, map_coreShift, (hβeq _).1, (hνeq _).1, hOa]
      simp only [st, hla]
      rcases le_total l e with hle | hle
      · rw [max_eq_left (sub_nonpos.2 ((div_le_one he.1).2 hle)), stagedSum_of_le_zero le_rfl,
          stagedSum_of_le_zero (sub_nonpos.2 ((div_le_one he.1).2 hle))]
      · rw [max_eq_right (sub_nonneg.2 ((one_le_div he.1).2 hle))]
    · have L : ∀ (a' b' : ℝ) (v w : (EuclideanSpace ℝ (Fin 3))), S.coordRead (Γ (r a, t))
        (a' • -v + b' • w) =
          a' • -S.coordRead (Γ (r a, t)) v + b' • S.coordRead (Γ (r a, t)) w :=
        fun a' b' v w => by simp only [map_add, map_smul, map_neg]
      show _ = S.coordRead (Γ (r a, t)) (backwardRibbonField T T' F C e χ ρ b V (q (r a, t)))
      rw [backwardRibbonField]
      refine Eq.trans ?_ (L _ _ _ _).symm
      rw [map_coreShift, (hβeq _).1, (hνeq _).1, hOa,
        show χ (q (r a, t)) = 0 by
          rw [hqa]; exact hχ0 l ⟨lt_of_lt_of_le (hld.1.trans_le hld.2) hl.1, hl.2⟩ t]
      have eW : S.coordRead (Γ (r a, t))
          (-T.mixField T' (fun v => simplexBarycentre (F v)) (-1) 0 (q (r a, t))) =
            -W' (r a, t) := map_neg _ _
      rw [eW]
      simp only [u, st, hla]
      rcases le_total l e with hle | hle
      · rw [max_eq_left (sub_nonpos.2 ((div_le_one he.1).2 hle)), zero_sub, neg_neg,
          max_eq_left (neg_nonpos.2 (hρI _).1), projIcc_of_mem _ (hρI _),
          stagedSum_of_le_zero le_rfl,
          stagedSum_of_le_zero (sub_nonpos.2 ((div_le_one he.1).2 hle))]
      · rw [hρe _ (hle.trans_eq hOa.symm), sub_zero,
          max_eq_right (sub_nonneg.2 ((one_le_div he.1).2 hle)),
          max_eq_right (sub_nonneg.2 ((one_le_div he.1).2 hle)),
          projIcc_of_le_left _ (neg_nonpos.2 (sub_nonneg.2 ((one_le_div he.1).2 hle)))]
  · have e0 : r 0 = (l₀ - ld) / (4 * e - ld) := by simp [r]
    rw [hKx, ← (hβeq _).1, hqr0, e0]
  · rw [hKy s hs]
    have h3 : 4 * e ≤ T'.offWeight D (R.loop (4 * e) t) := by
      rw [R.offWeight_loop ⟨h4.le, he.2.le⟩]
    have eρ : ρ (R.loop (4 * e) t) = 0 := hρe _ (le_trans (by linarith [he.1]) h3)
    show _ • S.coordRead (Γ (1, t)) (T'.stiefelField (q (1, t))) +
      _ • S.coordRead (Γ (1, t))
        (T.mixField T' (fun v => simplexBarycentre (F v)) (-1) 0 (q (1, t))) = _
    rw [hq1, forwardRibbonField, coreShift_of_ge he.1 h3, backwardRibbonField,
      coreShift_of_ge he.1 h3, eρ, hχ0 _ ⟨h4, le_rfl⟩ t]
    simp

variable (R S) in
/-- **The ribbon**: near the core either every loop of the cycle lifts to a closed curve of the
coordinates, or the two shifted fields are homotopic on every strip without zeros, rel the inner
end and along the segment at the outer one. -/
theorem exists_stripHomotopy (h : T.IsFlagSubdivision T' F) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 3))
    (hcore : ∀ t, T'.extend (R.coreWeight t) ∈ S.core)
    (hzero : ∀ q ∈ S.core, T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q = 0) :
    ∃ e₀ > 0, (∀ l ∈ Ioc 0 (4 * e₀), ∀ t, R.loop l t ∈ S.collar) ∧
      ((∀ l ∈ Ioc 0 (4 * e₀), ∃ Γ : ℝ → (ℝ × ℝ × ℝ), Continuous Γ ∧ Γ 1 = Γ 0 ∧
          ∀ t, Γ t ∈ ShiftedTube.logDomain ∧ S.logTube (Γ t) = R.loop l t) ∨
        ∀ b V : ∀ q : M, TangentSpace (𝓡 3) q,
          (∀ p ∈ ShiftedTube.logDomain, ∃ β : ℝ, β ≠ 0 ∧ b (S.logTube p) =
            mfderiv 𝓘(ℝ, (ℝ × ℝ × ℝ)) (𝓡 3) S.logTube p ((β, 0, 0) : (ℝ × ℝ × ℝ))) →
          (∀ p ∈ ShiftedTube.logDomain, ∃ ν : ℝ, 0 < ν ∧ V (S.logTube p) =
            mfderiv 𝓘(ℝ, (ℝ × ℝ × ℝ)) (𝓡 3) S.logTube p ((0, 0, ν) : (ℝ × ℝ × ℝ))) →
          ContinuousOn (fun q => (⟨q, b q⟩ : TangentBundle (𝓡 3) M)) S.collar →
          ContinuousOn (fun q => (⟨q, V q⟩ : TangentBundle (𝓡 3) M)) S.collar →
          ∀ χ : M → ℝ, Continuous χ → (∀ q, χ q ∈ Icc (0 : ℝ) 1) → ∀ e ∈ Ioo 0 e₀,
          (∀ q, T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q < 4 * e → χ q = 0) →
          ∀ ρ : M → ℝ, Continuous ρ → (∀ q, ρ q ∈ Icc (0 : ℝ) 1) →
          (∀ q, e ≤ T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q → ρ q = 0) →
          ∀ l₀ ∈ Ioc 0 e, (∀ t, ρ (R.loop l₀ t) = 1) → ∀ l₂ ∈ Ioc (4 * e) 1,
            ∃ H : ∀ (_ : ℝ) (l t : ℝ), TangentSpace (𝓡 3) (R.loop l t),
              ContinuousOn (fun a : ℝ × ℝ × ℝ => (⟨R.loop a.2.1 a.2.2, H a.1 a.2.1 a.2.2⟩ :
                TangentBundle (𝓡 3) M)) (Icc 0 1 ×ˢ (Icc l₀ l₂ ×ˢ univ)) ∧
              (∀ s l t, H s l (t + 1) = H s l t) ∧
              (∀ s ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc l₀ l₂, ∀ t, H s l t ≠ 0) ∧
              (∀ l ∈ Icc l₀ l₂, ∀ t, H 0 l t = forwardRibbonField T T' F C e b V (R.loop l t) ∧
                H 1 l t = backwardRibbonField T T' F C e χ ρ b V (R.loop l t)) ∧
              (∀ s ∈ Icc (0 : ℝ) 1, ∀ t, H s l₀ t = b (R.loop l₀ t)) ∧
              ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, H s l₂ t =
                (1 - s) • forwardRibbonField T T' F C e b V (R.loop l₂ t) +
                  s • backwardRibbonField T T' F C e χ ρ b V (R.loop l₂ t)) := by
  classical
  set D := Finset.univ.filter fun v => ¬F v ⊆ C
  obtain ⟨lc, hlc, hcollar⟩ := R.exists_loop_mem_collar S hcore hzero
  obtain ⟨lr, hlr, hrise⟩ := S.exists_segments_rise T' D
  obtain ⟨ε, hε, hseg⟩ := h.exists_segment_scale_mixField_ne_zero C
  set μ := min (min lc lr) ε
  have hμ : 0 < μ := lt_min (lt_min hlc.1 hlr) hε
  have hμc : μ ≤ lc := (min_le_left _ _).trans (min_le_left _ _)
  have hμr : μ ≤ lr := (min_le_left _ _).trans (min_le_right _ _)
  have hμe : μ ≤ ε := min_le_right _ _
  refine ⟨μ / 8, by positivity, fun l hl => hcollar l ⟨hl.1, by linarith [hl.2]⟩, ?_⟩
  by_cases hnull : ∀ l ∈ Ioc 0 (4 * (μ / 8)), ∃ Γ : ℝ → (ℝ × ℝ × ℝ), Continuous Γ ∧ Γ 1 = Γ 0 ∧
      ∀ t, Γ t ∈ ShiftedTube.logDomain ∧ S.logTube (Γ t) = R.loop l t
  · exact .inl hnull
  refine .inr fun b V hb hV hbc hVc χ hχ hχI e he hχ0 ρ hρc hρI hρe l₀ hl₀ hρ₀ l₂ hl₂ => ?_
  push Not at hnull
  obtain ⟨l', hl', hno⟩ := hnull
  have h4μ : 4 * e < μ := by linarith [he.2]
  have he1 : 4 * e < 1 := h4μ.trans_le (hμc.trans hlc.2.le)
  -- the depth
  obtain ⟨Γ₁, hΓ₁, hlift₁⟩ := S.exists_lift (γ := fun a : ℝ × ℝ => R.loop (4 * e) a.2)
    (R.continuous_loop_uncurry continuous_const (fun _ => ⟨by linarith [he.1], he1.le⟩)
      continuous_snd) fun a => hcollar _ ⟨by linarith [he.1], h4μ.le.trans hμc⟩ _
  obtain ⟨tm, -, htm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    (hΓ₁.snd.snd.comp (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t))).continuousOn
  obtain ⟨ld₁, hld₁, hdeep⟩ := R.exists_depth S hcore (Γ₁ (0, tm)).2.2
  set ld := min ld₁ l₀
  have hld : 0 < ld ∧ ld ≤ l₀ := ⟨lt_min hld₁ hl₀.1, min_le_right _ _⟩
  -- the lift of a strip that holds the deep one and the level without closed lifts
  set lo := min ld l'
  set hi := max (4 * e) l'
  have hlo : 0 < lo := lt_min hld.1 hl'.1
  have hlohi : lo < hi :=
    (min_le_left _ _).trans_lt (lt_max_of_lt_left (by linarith [hld.2, hl₀.2, he.1]))
  have hhi : hi ≤ μ := max_le h4μ.le (by linarith [hl'.2])
  have hhi1 : hi < 1 := hhi.trans_lt (hμc.trans_lt hlc.2)
  obtain ⟨Γh, hΓh, hlifth⟩ := S.exists_lift (γ := fun a : ℝ × ℝ =>
      R.loop (stripHeight lo hi a.1) a.2)
    (R.continuous_loop_uncurry ((continuous_stripHeight _ _).comp continuous_fst)
      (fun a => Ioo_subset_Icc_self (stripHeight_mem_Ioo ⟨hlo, hlohi, hhi1⟩ _)) continuous_snd)
    fun a => hcollar _ ⟨(stripHeight_mem_Ioo ⟨hlo, hlohi, hhi1⟩ _).1,
      ((stripHeight_mem hlohi.le _).2.trans hhi).trans hμc⟩ _
  obtain ⟨n₀, m₀, hperh⟩ := S.exists_translation hΓh (fun a => (hlifth a).1) fun r t => by
    rw [(hlifth _).2, (hlifth _).2, R.loop_add_one]
  have hlev : ∀ l ∈ Icc lo hi, stripHeight lo hi ((l - lo) / (hi - lo)) = l := fun l hl => by
    simp only [stripHeight]
    rw [projIcc_of_mem _ ⟨div_nonneg (sub_nonneg.2 hl.1) (sub_pos.2 hlohi).le,
      (div_le_one (sub_pos.2 hlohi)).2 (by linarith [hl.2])⟩]
    simp only
    rw [div_mul_cancel₀ _ (sub_pos.2 hlohi).ne']
    ring
  have hk : n₀ ≠ 0 ∨ m₀ ≠ 0 := by
    by_contra hk
    push Not at hk
    obtain ⟨t, ht⟩ := hno (fun t => Γh ((l' - lo) / (hi - lo), t))
      (hΓh.comp (by fun_prop)) (by
        have := hperh ((l' - lo) / (hi - lo)) 0
        rw [zero_add, hk.1, hk.2] at this
        simpa [Prod.ext_iff] using this)
    exact ht (hlifth _).1 (by
      rw [(hlifth _).2]
      simp only [hlev l' ⟨min_le_right _ _, le_max_right _ _⟩])
  have hde : ld < 4 * e := by linarith [hld.2, hl₀.2, he.1]
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ : ℝ × ℝ → (ℝ × ℝ × ℝ),
      ∀ a, Γ a = Γh ((stripHeight ld (4 * e) a.1 - lo) / (hi - lo), a.2) := ⟨_, fun _ => rfl⟩
  have hΓ : Continuous Γ := by
    rw [funext hΓdef]
    exact hΓh.comp ((((continuous_stripHeight _ _).comp continuous_fst).sub
      continuous_const).div_const _ |>.prodMk continuous_snd)
  have hlift : ∀ a, Γ a ∈ ShiftedTube.logDomain ∧
      S.logTube (Γ a) = R.loop (stripHeight ld (4 * e) a.1) a.2 := fun a => by
    rw [hΓdef]
    refine ⟨(hlifth _).1, (hlifth _).2.trans ?_⟩
    simp only
    rw [hlev _ ⟨(min_le_left _ _).trans (stripHeight_mem hde.le _).1,
      (stripHeight_mem hde.le _).2.trans (le_max_left _ _)⟩]
  have hper : ∀ r t, Γ (r, t + 1) = Γ (r, t) + ((n₀ : ℝ), 2 * π * m₀, 0) := fun r t => by
    rw [hΓdef, hΓdef]; exact hperh _ _
  have hdepth : ∀ t t', (Γ (0, t')).2.2 < (Γ (1, t)).2.2 := by
    intro t t'
    have h0 : stripHeight ld (4 * e) 0 = ld := by simp [stripHeight]
    have h1 : stripHeight ld (4 * e) 1 = 4 * e := by simp [stripHeight]
    have hlow := hdeep ld ⟨hld.1, min_le_left _ _⟩ t' (Γ (0, t')) (hlift _).1
      (by rw [(hlift _).2, h0])
    obtain ⟨n, m, hnm⟩ := S.logTube_eq_imp (hlift₁ (0, Int.fract t)).1 (hlift (1, t)).1 (by
      rw [(hlift _).2, (hlift₁ _).2, h1]
      have := (show Function.Periodic (R.loop (4 * e)) 1 from R.loop_add_one _).sub_int_mul_eq
        (x := t) ⌊t⌋
      simpa [Int.self_sub_floor] using this)
    have hmin : (Γ₁ (0, tm)).2.2 ≤ (Γ₁ (0, Int.fract t)).2.2 :=
      htm ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have e3 : (Γ (1, t)).2.2 = (Γ₁ (0, Int.fract t)).2.2 := by simp [hnm]
    linarith
  obtain ⟨K, hKc, hKp, hK0, hKγ, hKx, hKy⟩ := exists_coordSquare (R := R) (S := S) h hδ hcore
    hb hV hbc hVc (χ := χ) hρc hρI (e := e) (ld := ld) (l₀ := l₀) ⟨he.1, he1⟩ hld hl₀.2 hρe hρ₀
    (fun l hl t => by
      have hsub : Ioo 0 (4 * e) ⊆
          (fun x => χ (R.loop (projIcc (0 : ℝ) 1 zero_le_one x) t)) ⁻¹' {0} := fun x hx => hχ0 _ (by
        rw [R.offWeight_loop (projIcc (0 : ℝ) 1 zero_le_one x).2,
          projIcc_of_mem _ ⟨hx.1.le, (hx.2.trans he1).le⟩]
        exact hx.2)
      have hcl := closure_minimal hsub (isClosed_singleton.preimage (hχ.comp
        (R.continuous_loop_uncurry (continuous_subtype_val.comp continuous_projIcc)
          (fun x => (projIcc (0 : ℝ) 1 zero_le_one x).2) continuous_const)))
      rw [closure_Ioo (by linarith [he.1] : (0 : ℝ) ≠ 4 * e)] at hcl
      simpa [projIcc_of_mem _ ⟨hl.1.le, hl.2.trans he1.le⟩] using hcl ⟨hl.1.le, hl.2⟩)
    (fun s hs κ hκ hK hD o ho hoD l hl =>
      hrise s hs κ hκ hK hD o ho hoD l ⟨hl.1, hl.2.trans (h4μ.le.trans hμr)⟩)
    (fun q h0 h4 => hseg q h0 (by linarith)) hΓ hlift hper hk hdepth
  -- the homotopy
  set X₁ := fun l t => forwardRibbonField T T' F C e b V (R.loop l t)
  set X₂ := fun l t => backwardRibbonField T T' F C e χ ρ b V (R.loop l t)
  have hd : 0 < 4 * e - ld := sub_pos.2 hde
  have hd₀ : 0 < 4 * e - l₀ := by linarith [hl₀.2, he.1]
  have hd₂ : 0 < l₂ - 4 * e := sub_pos.2 hl₂.1
  have hlev' : ∀ l ∈ Icc l₀ (4 * e), ∀ t,
      S.logTube (Γ ((l - ld) / (4 * e - ld), t)) = R.loop l t := fun l hl t => by
    rw [(hlift _).2]
    simp only [stripHeight]
    rw [projIcc_of_mem _ ⟨div_nonneg (by linarith [hld.2, hl.1]) hd.le,
      (div_le_one hd).2 (by linarith [hl.2])⟩]
    simp only
    rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel]
  have hXfar : ∀ l ∈ Icc (4 * e) l₂, ∀ t, X₁ l t = T'.stiefelField (R.loop l t) ∧
      X₂ l t = T.mixField T' (fun v => simplexBarycentre (F v)) (-1) (χ (R.loop l t))
        (R.loop l t) := fun l hl t => by
    have h4 : 4 * e ≤ T'.offWeight D (R.loop l t) := by
      rw [R.offWeight_loop ⟨by linarith [hl.1, he.1], hl.2.trans hl₂.2⟩]; exact hl.1
    refine ⟨coreShift_of_ge he.1 h4, ?_⟩
    simp only [X₂, backwardRibbonField]
    rw [coreShift_of_ge he.1 h4, hρe _ (le_trans (by linarith [he.1]) h4)]
    simp
  have hinj : ∀ (p : (ℝ × ℝ × ℝ)) (v w : (EuclideanSpace ℝ (Fin 3))), S.coordRead p v = S.coordRead
      p w → v = w :=
    fun p v w hvw => S.coordRead_injective p hvw
  have hDK : ∀ (p : (ℝ × ℝ × ℝ)) (v : (EuclideanSpace ℝ (Fin 3))), mfderiv 𝓘(ℝ, (ℝ × ℝ × ℝ)) (𝓡 3)
      S.logTube p (S.coordRead p v) = v :=
    S.mfderiv_coordRead
  set σ : ℝ × ℝ × ℝ → ℝ := fun a =>
    (1 - (a.2.1 - 4 * e) / (l₂ - 4 * e)) * min 1 (2 * a.1) + (a.2.1 - 4 * e) / (l₂ - 4 * e) * a.1
  have hσI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (4 * e) l₂, ∀ t, σ (s, l, t) ∈ Icc (0 : ℝ) 1 :=
    fun s hs l hl t => by
      have hθ0 : 0 ≤ (l - 4 * e) / (l₂ - 4 * e) := div_nonneg (sub_nonneg.2 hl.1) hd₂.le
      have hθ1 : (l - 4 * e) / (l₂ - 4 * e) ≤ 1 := (div_le_one hd₂).2 (by linarith [hl.2])
      exact (convex_Icc (0 : ℝ) 1) ⟨le_min zero_le_one (by linarith [hs.1]), min_le_left _ _⟩ hs
        (sub_nonneg.2 hθ1) hθ0 (by ring)
  let H : ∀ (_ : ℝ) (l t : ℝ), TangentSpace (𝓡 3) (R.loop l t) := fun s l t =>
    if l ≤ 4 * e then (mfderiv 𝓘(ℝ, (ℝ × ℝ × ℝ)) (𝓡 3) S.logTube (Γ ((l - ld) / (4 * e - ld), t))
      (K s ((l - l₀) / (4 * e - l₀)) t) : (EuclideanSpace ℝ (Fin 3)))
    else (1 - σ (s, l, t)) • X₁ l t + σ (s, l, t) • X₂ l t
  have hHle : ∀ s l t, l ≤ 4 * e → H s l t =
      (mfderiv 𝓘(ℝ, (ℝ × ℝ × ℝ)) (𝓡 3) S.logTube (Γ ((l - ld) / (4 * e - ld), t))
        (K s ((l - l₀) / (4 * e - l₀)) t) : (EuclideanSpace ℝ (Fin 3))) := fun s l t hc => if_pos hc
  have hHgt : ∀ s l t, ¬l ≤ 4 * e → H s l t =
      (1 - σ (s, l, t)) • X₁ l t + σ (s, l, t) • X₂ l t := fun s l t hc => if_neg hc
  have hfar : ∀ s ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (4 * e) l₂, ∀ t, H s l t =
      (1 - σ (s, l, t)) • X₁ l t + σ (s, l, t) • X₂ l t := fun s hs l hl t => by
    rcases hl.1.eq_or_lt with rfl | hlt
    · have e1 : H s (4 * e) t =
          (mfderiv 𝓘(ℝ, (ℝ × ℝ × ℝ)) (𝓡 3) S.logTube (Γ (1, t)) (K s 1 t) :
              (EuclideanSpace ℝ (Fin 3))) :=
        (hHle _ _ _ le_rfl).trans (congrArg₂
          (fun p v => (mfderiv 𝓘(ℝ, (ℝ × ℝ × ℝ)) (𝓡 3) S.logTube p v : (EuclideanSpace ℝ (Fin 3))))
          (congrArg (fun x => Γ (x, t)) (div_self hd.ne'))
          (congrArg (fun x => K s x t) (div_self hd₀.ne')))
      rw [e1, hKy s hs]
      simp only [σ, sub_self, zero_div, sub_zero, one_mul, zero_mul, add_zero]
      have L : ∀ (a b : ℝ) (v w : (ℝ × ℝ × ℝ)), (mfderiv 𝓘(ℝ, (ℝ × ℝ × ℝ)) (𝓡 3) S.logTube
          (Γ (1, t))
          (a • v + b • w) : (EuclideanSpace ℝ (Fin 3))) = a •
              (mfderiv 𝓘(ℝ, (ℝ × ℝ × ℝ)) (𝓡 3) S.logTube (Γ (1, t)) v :
                (EuclideanSpace ℝ (Fin 3))) +
            b • (mfderiv 𝓘(ℝ, (ℝ × ℝ × ℝ)) (𝓡 3) S.logTube (Γ (1, t)) w :
                (EuclideanSpace ℝ (Fin 3))) := fun a b v w => by
        exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))
      exact (L _ _ _ _).trans (congrArg₂
        (fun v w : (EuclideanSpace ℝ (Fin 3)) => (1 - min 1 (2 * s)) • v + min 1 (2 * s) • w)
            (hDK _ _) (hDK _ _))
    · exact hHgt _ _ _ (not_le.2 hlt)
  refine ⟨H, ?_, fun s l t => ?_, fun s hs l hl t => ?_, fun l hl t => ?_, fun s hs t => ?_,
    fun s hs t => ?_⟩
  · have hsplit : Icc (0 : ℝ) 1 ×ˢ (Icc l₀ l₂ ×ˢ (univ : Set ℝ)) =
        (Icc (0 : ℝ) 1 ×ˢ (Icc l₀ (4 * e) ×ˢ (univ : Set ℝ))) ∪
          (Icc (0 : ℝ) 1 ×ˢ (Icc (4 * e) l₂ ×ˢ (univ : Set ℝ))) := by
      rw [← prod_union, ← union_prod, Icc_union_Icc_eq_Icc (by linarith) hl₂.1.le]
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_Icc.prod (isClosed_Icc.prod isClosed_univ))
      (isClosed_Icc.prod (isClosed_Icc.prod isClosed_univ))
    · refine (S.continuous_mfderiv_logTube
        (Γ := fun a : ℝ × ℝ × ℝ => Γ ((a.2.1 - ld) / (4 * e - ld), a.2.2))
        (K := fun a : ℝ × ℝ × ℝ => K a.1 ((a.2.1 - l₀) / (4 * e - l₀)) a.2.2)
        (hΓ.comp (by fun_prop)) (hKc.comp (by fun_prop :
          Continuous fun a : ℝ × ℝ × ℝ => (a.1, (a.2.1 - l₀) / (4 * e - l₀), a.2.2)))
        ).continuousOn.congr fun a ha => ?_
      exact Bundle.TotalSpace.ext (hlev' _ ha.2.1 _).symm (heq_of_eq (hHle _ _ _ ha.2.1.2))
    · refine (continuousOn_mixSegment (R := R) h hχ (σ := σ)
        (fun a ha => ⟨by linarith [ha.2.1.1, he.1], ha.2.1.2.trans hl₂.2⟩) (by fun_prop)).congr
        fun a ha => ?_
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show H a.1 a.2.1 a.2.2 = _
      rw [hfar _ ha.1 _ ha.2.1, (hXfar _ ha.2.1 _).1, (hXfar _ ha.2.1 _).2]
  · by_cases hc : l ≤ 4 * e
    · rw [hHle _ _ _ hc, hHle _ _ _ hc]
      refine hinj (Γ ((l - ld) / (4 * e - ld), t)) _ _ ?_
      rw [S.coordRead_mfderiv]
      conv_lhs => rw [← S.coordRead_add_lattice _ n₀ m₀, ← hper]
      rw [S.coordRead_mfderiv, hKp]
    · rw [hHgt _ _ _ hc, hHgt _ _ _ hc]
      exact congrArg₂ (fun v w : (EuclideanSpace ℝ (Fin 3)) => (1 - σ (s, l, t)) • v + σ (s, l, t)
          • w)
        (congrArg (fun x => (forwardRibbonField T T' F C e b V x : (EuclideanSpace ℝ (Fin 3))))
            (R.loop_add_one l t))
        (congrArg (fun x => (backwardRibbonField T T' F C e χ ρ b V x :
            (EuclideanSpace ℝ (Fin 3)))) (R.loop_add_one l t))
  · by_cases hc : l ≤ 4 * e
    · rw [hHle _ _ _ hc]
      intro h0
      refine hK0 s ((l - l₀) / (4 * e - l₀)) t ?_
      have := congrArg (S.coordRead (Γ ((l - ld) / (4 * e - ld), t))) h0
      rw [S.coordRead_mfderiv] at this
      exact this.trans (map_zero _)
    · have hl' : l ∈ Icc (4 * e) l₂ := ⟨(not_le.1 hc).le, hl.2⟩
      rw [hfar s hs l hl' t, (hXfar l hl' t).1, (hXfar l hl' t).2]
      intro h0
      have hI := hσI s hs l hl' t
      refine combination_ne_zero_at_loop (R := R) h hδ
        ⟨by linarith [hl'.1, he.1], hl.2.trans hl₂.2⟩ (hχI (R.loop l t)) t (a := 0) (d := 0)
        (sub_nonneg.2 hI.2) hI.1 le_rfl (by simp) ?_
      refine Eq.trans ?_ h0
      module
  · by_cases hc : l ≤ 4 * e
    · obtain ⟨e₀, e₁⟩ := hKγ l ⟨hl.1, hc⟩ t
      rw [hHle _ _ _ hc, hHle _ _ _ hc, e₀, e₁]
      exact ⟨hDK _ _, hDK _ _⟩
    · have hl' : l ∈ Icc (4 * e) l₂ := ⟨(not_le.1 hc).le, hl.2⟩
      rw [hfar 0 ⟨le_rfl, zero_le_one⟩ l hl' t, hfar 1 ⟨zero_le_one, le_rfl⟩ l hl' t]
      norm_num [σ]
      exact ⟨rfl, rfl⟩
  · have hle : l₀ ≤ 4 * e := by linarith
    rw [hHle _ _ _ hle, sub_self, zero_div, hKx]
    exact hDK _ _
  · rw [hfar s hs l₂ (right_mem_Icc.2 hl₂.1.le) t]
    simp [σ, div_self hd₂.ne', X₁, X₂]

end Canon.SmoothTriangulation.RibbonCycle

end
