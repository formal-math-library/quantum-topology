/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CrossingPair
import Canon.Lemmas.OblomkovRozansky.LocusPresentations

/-!
# Relative presentations on fibre products

A point of `𝒳_3` is, up to `GL_n`, a point of `𝒳_2` for the first two copies, `Y₂` forgotten, and
one for the last two, `X` forgotten, and the invariant functions are sums of products of functions
of the two. So a presentation of a subset on one side gives one of the fibre products with a fixed
subset on the other side. This gives the stage of the left factor of a product with a generator
and the presentation of the zeros of the dual factor on the fibre of a crossing.

## Main definitions

* `OblomkovRozansky.glueMiddle`: the point of `𝒳_3` of two points of `𝒳_2`.
* `OblomkovRozansky.dualParabolic`: the zeros of the dual factor in the parabolic locus.

## Main results

* `MatrixFactorization.IsRelativePresentation.product`.
* `OblomkovRozansky.isRelativePresentation_leftFactor`,
  `OblomkovRozansky.isRelativePresentation_fibreDual`.
-/

noncomputable section

open Matrix MatrixFactorization

namespace MatrixFactorization.IsRelativePresentation

variable {n ℓ ℓ' : ℕ} {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
  {R₀' : Subalgebra ℂ (G' → ℂ)} {S : BorelSpace G R₀ n ℓ} {S' : BorelSpace G' R₀' n ℓ'}
  {Z₁ Z₂ : SubMulAction (EquivGroup G' n ℓ') S'.Point}
  {T₁ T₂ : SubMulAction (EquivGroup G n ℓ) S.Point} {ι : Type} [Fintype ι] [LinearOrder ι]
  {row : ι → S'.leftInvariants} {row' : ι → S.leftInvariants}

/-- **The product with a fixed set keeps presentations.** If the functions on `T₁` are sums of
products of functions on `Z₁` and on a fixed set `B`, the rows of a presentation of `Z₂` in `Z₁`
present the part `T₂` over `Z₂`. -/
theorem product (hP : IsRelativePresentation S' Z₁ Z₂ row) {β : Type*} (π : S.Point → S'.Point)
    (σ : S.Point → β) (glue : S'.Point → β → S.Point) (B : Set β)
    (hπ : ∀ a : S'.leftInvariants, (fun z => (a : S'.Point → ℂ) (π z)) ∈ S.leftInvariants)
    (h₁ : ∀ z ∈ T₁, π z ∈ Z₁ ∧ σ z ∈ B) (h₂ : ∀ z ∈ T₂, z ∈ T₁ ∧ π z ∈ Z₂)
    (hg₁ : ∀ w ∈ Z₁, ∀ f ∈ B, glue w f ∈ T₁) (hg₂ : ∀ w ∈ Z₂, ∀ f ∈ B, glue w f ∈ T₂)
    (hz : ∀ (a : S.leftInvariants), ∀ z ∈ T₁,
      (a : S.Point → ℂ) (glue (π z) (σ z)) = (a : S.Point → ℂ) z)
    (hrow : ∀ a z, (row' a : S.Point → ℂ) z = (row a : S'.Point → ℂ) (π z))
    (hrowg : ∀ a, ∀ w ∈ Z₁, ∀ f ∈ B,
      (row' a : S.Point → ℂ) (glue w f) = (row a : S'.Point → ℂ) w)
    (hsplit : ∀ c : S.leftInvariants, ∃ (m : ℕ) (a : Fin m → S'.leftInvariants)
      (b : Fin m → β → ℂ), (∀ k, (fun z => b k (σ z)) ∈ S.leftInvariants) ∧
        ∀ w f, (c : S.Point → ℂ) (glue w f) = ∑ k, (a k : S'.Point → ℂ) w * b k f) :
    IsRelativePresentation S T₁ T₂ row' where
  le z hz₂ := (h₂ z hz₂).1
  vanishes a z hz₂ := (hrow a z).trans (hP.vanishes a _ (h₂ z hz₂).2)
  exact j c hc hzero hcyc := by
    classical
    choose m a b hb hsum using fun A => hsplit (c A)
    let W : Submodule ℂ ((Σ A, Fin (m A)) → ℂ) :=
      Submodule.span ℂ (Set.range fun f : B => fun k => b k.1 k.2 f.1)
    obtain ⟨P, hP'⟩ := (LinearMap.id : W →ₗ[ℂ] W).exists_extend
    have hPb : ∀ {f}, f ∈ B → (P fun k => b k.1 k.2 f : (Σ A, Fin (m A)) → ℂ) =
        fun k => b k.1 k.2 f := fun {f} hf => congrArg Subtype.val
      (LinearMap.congr_fun hP' ⟨_, Submodule.subset_span ⟨⟨f, hf⟩, rfl⟩⟩)
    let r : (Σ A, Fin (m A)) → (Σ A, Fin (m A)) → ℂ := fun q k => (P (Pi.single q 1)).1 k
    -- the coefficients of `c A` on the given products, and their projections
    let a₁ : Finset ι → (Σ A, Fin (m A)) → S'.leftInvariants := fun A k =>
      if A.card = j ∧ k.1 = A then a k.1 k.2 else 0
    let a₂ : (Σ A, Fin (m A)) → Finset ι → S'.leftInvariants := fun q A => ∑ k, r q k • a₁ A k
    have hc₁ : ∀ A w f, ∑ k, (a₁ A k : S'.Point → ℂ) w * b k.1 k.2 f =
        (c A : S.Point → ℂ) (glue w f) := fun A w f => by
      by_cases hA : A.card = j
      · rw [hsum A w f, ← Finset.univ_sigma_univ, Finset.sum_sigma,
          Finset.sum_eq_single_of_mem A (Finset.mem_univ _) fun A' _ hA' => ?_]
        · exact Finset.sum_congr rfl fun k _ => by simp [a₁, hA]
        · exact Finset.sum_eq_zero fun k _ => by simp [a₁, hA']
      · simp [a₁, hA, hc A hA]
    have hP₁ : ∀ (u : (Σ A, Fin (m A)) → ℂ) {f}, f ∈ B →
        ∑ q, (∑ k, r q k * u k) * b q.1 q.2 f = ∑ k, u k * b k.1 k.2 f := fun u {f} hf => by
      have h : (P fun k => b k.1 k.2 f : (Σ A, Fin (m A)) → ℂ) =
          fun k => ∑ q, b q.1 q.2 f * r q k := by
        rw [LinearMap.pi_apply_eq_sum_univ P]
        funext k
        simp [Finset.sum_apply, r]
        congr! with q
        simp [Pi.single_apply, eq_comm]
      calc _ = ∑ k, u k * ∑ q, b q.1 q.2 f * r q k := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := Finset.sum_congr rfl fun k _ => by rw [← congrFun h k, hPb hf]
    have hkill : ∀ (u : (Σ A, Fin (m A)) → ℂ), (∀ f ∈ B, ∑ k, u k * b k.1 k.2 f = 0) →
        ∀ q, ∑ k, r q k * u k = 0 := fun u hu q => by
      let φ : ((Σ A, Fin (m A)) → ℂ) →ₗ[ℂ] ℂ := ∑ k, u k • LinearMap.proj k
      have hφ : W ≤ LinearMap.ker φ := Submodule.span_le.2 (by
        rintro _ ⟨f, rfl⟩
        simpa [φ] using hu f.1 f.2)
      have h := hφ (P (Pi.single q 1)).2
      rw [LinearMap.mem_ker] at h
      simpa [φ, r, mul_comm] using h
    have hcon : ∀ w A' (s : Finset ι → (Σ A, Fin (m A)) → ℂ) (v : (Σ A, Fin (m A)) → ℂ),
        KoszulForms.contraction (fun i => (row i : S'.Point → ℂ) w) Finset.univ
            (fun A => ∑ k, v k * s A k) A' =
          ∑ k, v k * KoszulForms.contraction (fun i => (row i : S'.Point → ℂ) w) Finset.univ
            (fun A => s A k) A' := fun w A' s v => by
      rw [show (fun A => ∑ k, v k * s A k) = ∑ k, v k • fun A => s A k by
          funext A; simp [Finset.sum_apply],
        map_sum, Finset.sum_apply]
      simp [map_smul]
    have ha₂ : ∀ q A w, (a₂ q A : S'.Point → ℂ) w = ∑ k, r q k * (a₁ A k : S'.Point → ℂ) w :=
      fun q A w => by simp [a₂, Finset.sum_apply]
    have hy : ∀ q, ∃ y : Finset ι → S'.leftInvariants, (∀ A, A.card ≠ j + 1 → y A = 0) ∧
        ∀ w ∈ Z₁, ∀ A', A'.card = j → KoszulForms.contraction
          (fun i => (row i : S'.Point → ℂ) w) Finset.univ
          (fun A => (y A : S'.Point → ℂ) w) A' = (a₂ q A' : S'.Point → ℂ) w := fun q => by
      refine hP.exact j (a₂ q) (fun A hA => by simp [a₂, a₁, hA]) (fun hj w hw => ?_)
        fun hj w hw A' hA' => ?_
      · rw [ha₂]
        refine hkill _ (fun f hf => ?_) q
        rw [hc₁ ∅ w f]
        exact hzero hj _ (hg₂ w hw f hf)
      · simp only [ha₂]
        rw [hcon w A' (fun A k => (a₁ A k : S'.Point → ℂ) w) (r q)]
        refine hkill _ (fun f hf => ?_) q
        have h := hcyc hj _ (hg₁ w hw f hf) A' hA'
        simp only [hrowg _ w hw f hf, ← hc₁ _ w f] at h
        simp only [mul_comm _ (b _ _ f)] at h ⊢
        rwa [hcon w A' (fun A k => (a₁ A k : S'.Point → ℂ) w) fun k => b k.1 k.2 f] at h
    choose y hy₀ hy₁ using hy
    refine ⟨fun A => ∑ q, ⟨_, hb q.1 q.2⟩ * ⟨_, hπ (y q A)⟩, fun A hA => ?_, fun z hzT A' hA' => ?_⟩
    · exact Finset.sum_eq_zero fun q _ => Subtype.ext (funext fun z => by simp [hy₀ q A hA])
    · obtain ⟨hw, hf⟩ := h₁ z hzT
      have e : (fun A => ((∑ q, (⟨_, hb q.1 q.2⟩ * ⟨_, hπ (y q A)⟩ : S.leftInvariants) :
          S.leftInvariants) : S.Point → ℂ) z) =
          fun A => ∑ q, b q.1 q.2 (σ z) * (y q A : S'.Point → ℂ) (π z) := funext fun A => by
        rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
        rfl
      rw [e, funext fun i => hrow i z,
        hcon (π z) A' (fun A q => (y q A : S'.Point → ℂ) (π z)) fun q => b q.1 q.2 (σ z),
        ← hz (c A') z hzT, ← hc₁ A' (π z) (σ z), ← hP₁ _ hf]
      exact Finset.sum_congr rfl fun q _ => by rw [hy₁ q _ hw A' hA', ha₂, mul_comm]

end MatrixFactorization.IsRelativePresentation

namespace OblomkovRozansky

variable {n : ℕ}

/-- The point of `𝒳_3`, in the frame of the middle copy, with the first two copies of `w` and the
last two of `f`, the middle `Y` and the `X` taken from `f` and from `w`. -/
def glueMiddle (w f : (configurationSpace n 2).Point) : (configurationSpace n 3).Point :=
  (⟨(framePoint 1 w).X, ![(framePoint 1 w).g 0, 1, (framePoint 0 f).g 1],
    ![(framePoint 1 w).Y 0, (framePoint 0 f).Y 0, (framePoint 0 f).Y 1], fun k p q h => by
      fin_cases k
      · exact (framePoint 1 w).Y_strict 0 p q h
      · exact (framePoint 0 f).Y_strict 0 p q h
      · exact (framePoint 0 f).Y_strict 1 p q h⟩ : ConfigPoint n 3)

/-- A point is glued from its two projections, up to its frame. -/
theorem glueMiddle_proj (z : (configurationSpace n 3).Point) :
    glueMiddle ((proj12 n).toFun z) ((proj23 n).toFun z) = framePoint 1 z := by
  refine ConfigPoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_)
  · show (framePoint 1 ((proj12 n).toFun z)).X = (framePoint 1 z).X
    rw [framePoint_X, framePoint_X]
    rfl
  · fin_cases k
    · show (framePoint 1 ((proj12 n).toFun z)).g 0 = (framePoint 1 z).g 0
      rw [framePoint_g, framePoint_g]
      rfl
    · show (1 : GL (Fin n) ℂ) = (framePoint 1 z).g 1
      rw [framePoint_g, inv_mul_cancel]
    · show (framePoint 0 ((proj23 n).toFun z)).g 1 = (framePoint 1 z).g 2
      rw [framePoint_g, framePoint_g]
      rfl
  · fin_cases k
    · show (framePoint 1 ((proj12 n).toFun z)).Y 0 = (framePoint 1 z).Y 0
      rw [framePoint_Y, framePoint_Y]
      rfl
    · show (framePoint 0 ((proj23 n).toFun z)).Y 0 = (framePoint 1 z).Y 1
      rw [framePoint_Y, framePoint_Y]
      rfl
    · show (framePoint 0 ((proj23 n).toFun z)).Y 1 = (framePoint 1 z).Y 2
      rw [framePoint_Y, framePoint_Y]
      rfl

/-- Invariant functions do not see the frame. -/
theorem eval_framePoint {ℓ : ℕ} (c : Fin ℓ) (a : (configurationSpace n ℓ).leftInvariants)
    (z : (configurationSpace n ℓ).Point) : a.1 (framePoint c z) = a.1 z :=
  (BorelSpace.mem_leftInvariants.1 a.2).2 _ z

/-- The functions of a pair of points glued are sums of products. -/
theorem exists_glueMiddle_eq_sum (c : (configurationSpace n 3).leftInvariants) :
    ∃ (m : ℕ) (a b : Fin m → (configurationSpace n 2).leftInvariants),
      ∀ w f, c.1 (glueMiddle w f) = ∑ k, (a k).1 w * (b k).1 f := by
  let P := (configurationSpace n 2).Point
  let M : Submonoid (P × P → ℂ) :=
    { carrier := {h | ∃ a b : (configurationSpace n 2).leftInvariants,
        h = fun p => a.1 p.1 * b.1 p.2}
      one_mem' := ⟨1, 1, by funext p; simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
        exact ⟨a * a', b * b', funext fun p => by simp; ring⟩ }
  let e : (ConfigPoint n 3 → ℂ) →ₐ[ℂ] (P × P → ℂ) :=
    AlgHom.pi fun p => Pi.evalAlgHom ℂ _ (glueMiddle p.1 p.2)
  have hl : ∀ q : configRing n 2, (fun p : P × P => q.1 (framePoint 1 p.1)) ∈
      Algebra.adjoin ℂ (M : Set (P × P → ℂ)) := fun q => Algebra.subset_adjoin
    ⟨(coordinateSection 1).retraction q, 1, funext fun p => by simp; rfl⟩
  have hr : ∀ q : configRing n 2, (fun p : P × P => q.1 (framePoint 0 p.2)) ∈
      Algebra.adjoin ℂ (M : Set (P × P → ℂ)) := fun q => Algebra.subset_adjoin
    ⟨1, (coordinateSection 0).retraction q, funext fun p => by simp; rfl⟩
  have h : configRing n 3 ≤ (Algebra.adjoin ℂ (M : Set (P × P → ℂ))).comap e := by
    refine Algebra.adjoin_le ?_
    rintro _ (((⟨⟨i, j⟩, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨⟨k, i, j⟩, rfl⟩)
    · exact hl ⟨_, X_mem_configRing i j⟩
    all_goals fin_cases k
    · exact hl ⟨_, g_mem_configRing 0 i j⟩
    · show e (fun z : ConfigPoint n 3 => (z.g 1).val i j) ∈ Algebra.adjoin ℂ _
      rw [show e (fun z : ConfigPoint n 3 => (z.g 1).val i j) =
        algebraMap ℂ (P × P → ℂ) ((1 : Matrix (Fin n) (Fin n) ℂ) i j) from rfl]
      exact Subalgebra.algebraMap_mem _ _
    · exact hr ⟨_, g_mem_configRing 1 i j⟩
    · exact hl ⟨_, detInv_mem_configRing 0⟩
    · show e (fun z : ConfigPoint n 3 => ((z.g 1).val.det)⁻¹) ∈ Algebra.adjoin ℂ _
      rw [show e (fun z : ConfigPoint n 3 => ((z.g 1).val.det)⁻¹) = 1 from
        funext fun p => show (((1 : GL (Fin n) ℂ).val.det)⁻¹ : ℂ) = 1 by simp]
      exact one_mem _
    · exact hr ⟨_, detInv_mem_configRing 1⟩
    · exact hl ⟨_, Y_mem_configRing 0 i j⟩
    · exact hr ⟨_, Y_mem_configRing 0 i j⟩
    · exact hr ⟨_, Y_mem_configRing 1 i j⟩
  have hc : e c.1 ∈ Subalgebra.toSubmodule (Algebra.adjoin ℂ (M : Set (P × P → ℂ))) := h c.2.1
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq, Submodule.mem_span_set'] at hc
  obtain ⟨m, t, g, hg⟩ := hc
  choose a b hab using fun k => (g k).2
  refine ⟨m, fun k => t k • a k, b, fun w f => ?_⟩
  refine (congrFun hg (w, f)).symm.trans ?_
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by simp [hab k, mul_assoc]

section Products

variable {Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
  {F : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}

/-- A subset that does not see the `Y`'s sees only the first point of a glued pair. -/
theorem proj12_glueMiddle_mem
    (hZY : ∀ ⦃w w' : (configurationSpace n 2).Point⦄, w.X = w'.X → w.g = w'.g → w ∈ Z → w' ∈ Z)
    {w f : (configurationSpace n 2).Point} (hw : w ∈ Z) :
    (proj12 n).toFun (glueMiddle w f) ∈ Z := by
  refine hZY (w := framePoint 1 w) rfl ?_ (Z.smul_mem _ hw)
  funext k
  fin_cases k
  · rfl
  · exact (framePoint_g 1 1 w).trans (inv_mul_cancel _)

/-- A subset that does not see `X` sees only the second point of a glued pair. -/
theorem proj23_glueMiddle_mem
    (hFX : ∀ ⦃w w' : (configurationSpace n 2).Point⦄, w.g = w'.g → w.Y = w'.Y → w ∈ F → w' ∈ F)
    {w f : (configurationSpace n 2).Point} (hf : f ∈ F) :
    (proj23 n).toFun (glueMiddle w f) ∈ F := by
  refine hFX (w := framePoint 0 f) ?_ ?_ (F.smul_mem _ hf) <;> funext k <;> fin_cases k
  · exact (framePoint_g 0 0 f).trans (inv_mul_cancel _)
  all_goals rfl

/-- **The stage of the left factor**: rows free of the `Y`'s presenting `Z` in `𝒳_2` present, on
the points over a subset `F` free of `X` of the last two copies, those over `Z` of the first. -/
theorem isRelativePresentation_leftFactor {ι : Type} [Fintype ι] [LinearOrder ι]
    {row : ι → (configurationSpace n 2).leftInvariants}
    (hP : IsRelativePresentation (configurationSpace n 2) ⊤ Z row)
    (hrowY : ∀ a, ∀ ⦃w w' : (configurationSpace n 2).Point⦄, w.X = w'.X → w.g = w'.g →
      (row a).1 w = (row a).1 w')
    (hZY : ∀ ⦃w w' : (configurationSpace n 2).Point⦄, w.X = w'.X → w.g = w'.g → w ∈ Z → w' ∈ Z)
    (hFX : ∀ ⦃w w' : (configurationSpace n 2).Point⦄, w.g = w'.g → w.Y = w'.Y → w ∈ F → w' ∈ F) :
    IsRelativePresentation (configurationSpace n 3) ((proj23 n).preimageLocus F)
      ((proj12 n).preimageLocus Z ⊓ (proj23 n).preimageLocus F)
      fun a => pullInvariant (proj12 n) (row a).2 := by
  refine hP.product (proj12 n).toFun (proj23 n).toFun glueMiddle F
    (fun a => (proj12 n).comp_mem_leftInvariants a.2) (fun z hz => ⟨trivial, hz⟩)
    (fun z hz => ⟨hz.2, hz.1⟩) (fun w _ f hf => proj23_glueMiddle_mem hFX hf)
    (fun w hw f hf => ⟨proj12_glueMiddle_mem hZY hw, proj23_glueMiddle_mem hFX hf⟩)
    (fun a z _ => by rw [glueMiddle_proj, eval_framePoint]) (fun a z => rfl)
    (fun a w _ f _ => ?_) fun c => ?_
  · refine Eq.trans ?_ (eval_framePoint 1 (row a) w)
    show (row a).1 ((proj12 n).toFun (glueMiddle w f)) = _
    refine hrowY a rfl ?_
    funext k
    fin_cases k
    · rfl
    · exact ((framePoint_g 1 1 w).trans (inv_mul_cancel _)).symm
  · obtain ⟨m, a, b, h⟩ := exists_glueMiddle_eq_sum c
    exact ⟨m, a, fun k => (b k).1, fun k => (proj23 n).comp_mem_leftInvariants (b k).2, h⟩

/-- The parabolic graph does not see `X`. -/
theorem parabolicGraph_free {j : Fin (n - 1)} ⦃w w' : (configurationSpace n 2).Point⦄
    (hg : w.g = w'.g) (hY : w.Y = w'.Y) (hw : w ∈ parabolicGraph j) : w' ∈ parabolicGraph j := by
  rw [mem_parabolicGraph, mem_parabolicLocus] at hw ⊢
  simp only [transition, adjointY, ← hg, ← hY]
  exact hw

/-- The zeros of the dual factor of a crossing in its parabolic locus. -/
def dualParabolic (j : Fin (n - 1)) :
    SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point where
  carrier := {w | w ∈ parabolicLocus j ∧ crossingDual j w = 0}
  smul_mem' s w hw := ⟨(parabolicLocus j).smul_mem s hw.1, by
    rw [crossingDual_smul hw.1, hw.2, mul_zero]⟩

/-- The dual factor presents its zeros in the parabolic locus of the last two copies. -/
theorem isRelativePresentation_dualParabolic (j : Fin (n - 1)) :
    IsRelativePresentation (configurationSpace n 3) ((proj23 n).preimageLocus (parabolicLocus j))
      ((proj23 n).preimageLocus (dualParabolic j)) fun _ : Fin 1 => fibreDual j := by
  have hφ := isPairProjection_proj23 n
  have hP := framedRoots_subset_crossingRoots j
  refine (isInvariantCoordinates_frameHom n (1 : Fin 3)).isRelativePresentation_of_cutsOutRegularly
    (hφ.cutsOutRegularly_rowVars hP) (l := [(0 : Fin 1)]) (List.nodup_singleton _)
    (fun a => List.mem_singleton.2 (Subsingleton.elim a 0)) (E := fun _ => crossingPoly 1 2 j)
    hφ.cutsOutRegularly_crossingPoly (fun _ => hφ.associated_crossingPoly) (fun z => ?_) fun z => ?_
  · rw [BorelSpace.Morphism.mem_preimageLocus, mem_parabolicLocus_iff, hφ.forall_rowVars_iff hP]
  · exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 0⟩⟩

/-- **The dual factor on the fibre of a crossing** presents its zeros there. -/
theorem isRelativePresentation_fibreDual {j : Fin (n - 1)}
    (hZY : ∀ ⦃w w' : (configurationSpace n 2).Point⦄, w.X = w'.X → w.g = w'.g → w ∈ Z → w' ∈ Z) :
    IsRelativePresentation (configurationSpace n 3) (fibreLocus Z j) (dualLocus Z j)
      fun _ : Fin 1 => fibreDual j := by
  have herase : ∀ (x : (configurationSpace n 3).Point), ConfigPoint.Y x 1 = 0 →
      (eraseMiddle n).toFun x = x := fun x hx => by
    refine ConfigPoint.ext rfl rfl (funext fun m => ?_)
    show Function.update (ConfigPoint.Y x) 1 0 m = _
    rw [← hx, Function.update_eq_self]
  have hdual : ∀ ⦃v v' : (configurationSpace n 2).Point⦄, v.g = v'.g → v.Y 1 = v'.Y 1 →
      v ∈ dualParabolic j → v' ∈ dualParabolic j := fun v v' hg hY hv => by
    refine ⟨fun k l h h' => ?_, ?_⟩
    · simpa [transition, hg] using hv.1 k l h h'
    · simpa [crossingDual, hg, hY] using hv.2
  have hpar : ∀ ⦃v v' : (configurationSpace n 2).Point⦄, v.g = v'.g →
      v ∈ parabolicLocus j → v' ∈ parabolicLocus j := fun v v' hg hv k l h h' => by
    simpa [transition, hg] using hv k l h h'
  have hmem : ∀ (v : (configurationSpace n 3).Point) w, w ∈ Z →
      (proj23 n).toFun v ∈ parabolicLocus j →
      (eraseMiddle n).toFun (glueMiddle w ((proj23 n).toFun v)) ∈ fibreLocus Z j :=
    fun v w hw hv => ⟨hZY (w := (proj12 n).toFun (glueMiddle w ((proj23 n).toFun v))) rfl rfl
      (proj12_glueMiddle_mem hZY hw), hpar (v := (proj23 n).toFun (glueMiddle w _)) rfl
        (proj23_glueMiddle_mem (fun _ _ hg _ => hpar hg) hv),
        show Function.update (ConfigPoint.Y (glueMiddle w ((proj23 n).toFun v))) 1 0 1 = 0 from
          Function.update_self _ _ _⟩
  refine (isRelativePresentation_dualParabolic j).product id (proj12 n).toFun
    (fun v w => (eraseMiddle n).toFun (glueMiddle w ((proj23 n).toFun v))) Z
    (fun a => a.2) (fun z hz => ⟨hz.2.1, hz.1⟩) (fun z hz => ⟨hz.1, hz.1.2.1, hz.2⟩)
    (fun v hv w hw => hmem v w hw hv)
    (fun v hv w hw => ⟨hmem v w hw hv.1, ?_⟩) (fun a z hz => ?_) (fun _ _ => rfl)
    (fun _ v _ w _ => ?_) fun c => ?_
  · exact (proj23_glueMiddle_mem (w := w) (fun _ _ hg hY => hdual hg (congrFun hY 1)) hv).2
  · show a.1 ((eraseMiddle n).toFun (glueMiddle _ _)) = _
    rw [id_eq, glueMiddle_proj, herase _ ((framePoint_Y 1 1 z).trans hz.2.2), eval_framePoint]
  · show crossingDual j ((proj23 n).toFun (glueMiddle w ((proj23 n).toFun v))) =
      crossingDual j ((proj23 n).toFun v)
    refine Eq.trans ?_ (eval_framePoint 0 ⟨_, crossingDual_mem j⟩ ((proj23 n).toFun v))
    refine congrArg (fun x : GL (Fin n) ℂ =>
      -((ConfigPoint.Y (framePoint 0 ((proj23 n).toFun v)) 1 * (x⁻¹).val)
        (leftStrand j) (leftStrand j))) ?_
    exact congrArg (·⁻¹ * _) (((framePoint_g 0 0 _).trans (inv_mul_cancel _)).symm)
  · obtain ⟨m, a, b, h⟩ := exists_glueMiddle_eq_sum
      ⟨_, (eraseMiddle n).comp_mem_leftInvariants c.2⟩
    exact ⟨m, fun k => ⟨_, (proj23 n).comp_mem_leftInvariants (b k).2⟩, fun k => (a k).1,
      fun k => (proj12 n).comp_mem_leftInvariants (a k).2,
      fun v w => (h w _).trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)⟩

end Products

end OblomkovRozansky
