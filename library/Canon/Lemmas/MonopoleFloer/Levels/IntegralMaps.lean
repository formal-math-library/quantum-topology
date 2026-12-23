/-
Maps between complexes with levels that come from maps between integral chains.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Cancel
import Canon.Lemmas.MonopoleFloer.Levels.Chains
import Canon.Lemmas.MonopoleFloer.Levels.InvertibleMaps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FiniteClasses

/-!
# Close complexes from maps between integral chains

If there are maps and homotopies between the chains of two regular data that satisfy the relations
of chain maps in low degrees, and whose entries hardly raise the values of the functional, then the
complexes with levels are close in low degrees.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsComplex.isClose`
-/

open Finsupp MonopoleFloer FurtherProofs.AdmissibleFloer FurtherProofs.MonopoleKnot Set

noncomputable section

namespace MonopoleFloer.LevelComplex

variable {n : ℕ} {K K' : LevelComplex n ℤ} {S : Set ℤ} {c η : ℝ}

/-- The entries of the map `T` raise the degree by `j`, and the level by at most `η`. -/
private def Raises (K K' : LevelComplex n ℤ) (S : Set ℤ) (j : ℤ) (η : ℝ)
    (T : (K.Generator →₀ ℤ) →ₗ[ℤ] (K'.Generator →₀ ℤ)) : Prop :=
  ∀ a b, T (single a 1) b ≠ 0 → K'.degree b = K.degree a + j ∧
    ∀ k ∈ S, K.degree a = k → K'.level b (k + j) ≤ K.level a k + η

private theorem Raises.mem_chains {j : ℤ} {T} (h : Raises K K' S j η T) {k : ℤ} {x}
    (hx : x ∈ K.chains k) : T x ∈ K'.chains (k + j) := by
  suffices K.chains k ≤ (K'.chains (k + j)).comap T from this hx
  rw [chains, supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩ b hb
  have h1 := (h a b (mem_support_iff.1 hb)).1
  rw [(ha : K.degree a = k)] at h1
  exact h1.trans (Int.cast_add k j).symm

private theorem Raises.mem_chainsBelow {j : ℤ} {T} (h : Raises K K' S j η T) {k : ℤ} (hk : k ∈ S)
    {r : ℝ} {x} (hx : x ∈ K.chainsBelow k r) : T x ∈ K'.chainsBelow (k + j) (r + η) := by
  suffices K.chainsBelow k r ≤ (K'.chainsBelow (k + j) (r + η)).comap T from this hx
  rw [chainsBelow, supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩ b hb
  obtain ⟨h1, h2⟩ := h a b (mem_support_iff.1 hb)
  rw [ha.1] at h1
  exact ⟨h1.trans (Int.cast_add k j).symm, (h2 k hk ha.1).trans (add_le_add_left ha.2 η)⟩

variable {N N' : CountedDatum} {p : N.Slice} {p' : N'.Slice}
  {σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ}}
  {σ' : {σ // IsGenericSection N'.isLocalFrameOn N'.field N'.perturbation p' σ}} {κ κ' c₀ c₀' : ℝ}
  {i : K.Generator ≃ N.CriticalClass} {i' : K'.Generator ≃ N'.CriticalClass}
  (h : N.IsComplex N.orientation σ κ c₀ K i) (h' : N'.IsComplex N'.orientation σ' κ' c₀' K' i')

/-- The change of names of the generators. -/
private abbrev rename {A B : Type*} (i : A ≃ B) : (A →₀ ℤ) ≃ₗ[ℤ] (B →₀ ℤ) := Finsupp.domLCongr i

/-- The map `F` between chains, after a change of names. -/
private def renameMap (i : K.Generator ≃ N.CriticalClass) (i' : K'.Generator ≃ N'.CriticalClass)
    (F : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ)) :
    (K.Generator →₀ ℤ) →ₗ[ℤ] (K'.Generator →₀ ℤ) :=
  (rename i').symm.toLinearMap ∘ₗ F ∘ₗ (rename i).toLinearMap

private theorem rename_renameMap (F : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ)) (x) :
    rename i' (renameMap i i' F x) = F (rename i x) :=
  (rename i').apply_symm_apply _

include h in
private theorem rename_differential (x) :
    rename i (K.differential x) = N.differential (rename i x) := by
  have := N.isRegular.finite_criticalClass
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single a r =>
    refine Finsupp.ext fun b => ?_
    rw [← smul_single_one a, map_smul, map_smul, map_smul, map_smul, Finsupp.smul_apply,
      Finsupp.smul_apply, domLCongr_single, domLCongr_apply, Finsupp.domCongr_apply,
      equivMapDomain_apply, h.differential_apply, Equiv.apply_symm_apply, CountedDatum.differential,
      SliceDatum.differential, matrixEndomorphism_single_apply (toFinite _), Int.cast_id]

include h in
private theorem rename_action (x) : rename i (K.action x) =
    mapOfMatrix (fun a b : N.CriticalClass => integralCut N.orientation σ a b)
      (rename i x) := by
  have := N.isRegular.finite_criticalClass
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single a r =>
    refine Finsupp.ext fun b => ?_
    rw [← smul_single_one a, map_smul, map_smul, map_smul, map_smul, Finsupp.smul_apply,
      Finsupp.smul_apply, domLCongr_single, domLCongr_apply, Finsupp.domCongr_apply,
      equivMapDomain_apply, h.action_apply, Equiv.apply_symm_apply, mapOfMatrix_single_apply,
      one_mul, Int.cast_id]

private theorem rename_mem {X : Submodule ℤ (N.CriticalClass →₀ ℤ)} {k : ℤ}
    (hX : ∀ a, K.degree a = k → single (i a) 1 ∈ X) {x} (hx : x ∈ K.chains k) :
    rename i x ∈ X := by
  suffices K.chains k ≤ X.comap (rename i).toLinearMap from this hx
  rw [chains, supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  simpa using hX a ha

private theorem raises_renameMap {C η₀ : ℝ} (h : N.IsComplex N.orientation σ κ c₀ K i)
    (h' : N'.IsComplex N'.orientation σ' κ' c₀' K' i') (hκ' : 0 ≤ κ')
    (hC : ∀ x k, IsStationary N.isLocalFrameOn N.field N.perturbation x → N.HasDegree x k →
      ∀ l ∈ S, |N.value x (k - l)| ≤ C) (hη : |κ' - κ| * C + |c₀' - c₀| + κ' * η₀ ≤ η) {j : ℤ}
    {F : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ)}
    (hF : ∀ {a b}, F (single a 1) b ≠ 0 → N.IsNext N'.toSliceDatum j η₀ a b) :
    Raises K K' S j η (renameMap i i' F) := by
  intro a b hab
  have h0 : F (single (i a) 1) (i' b) ≠ 0 := by
    have h1 := DFunLike.congr_fun (rename_renameMap (i := i) (i' := i') F (single a 1)) (i' b)
    rw [domLCongr_single] at h1
    rw [← h1]
    simpa using hab
  obtain ⟨x, y, k, hxa, hyb, hx, hy, hxy⟩ := hF h0
  have hxa' : (i a).IsRepresentedBy x := hxa ▸ x.isRepresentedBy
  have hyb' : (i' b).IsRepresentedBy y := hyb ▸ y.isRepresentedBy
  refine ⟨?_, fun l hl _ => ?_⟩
  · rw [h.degree_eq hxa' hx, h'.degree_eq hyb' hy, Int.cast_add]
  · rw [h.level_eq hxa' hx, h'.level_eq hyb' hy, add_sub_add_right_eq_sub]
    have h1 := hC x k x.2.toIsStationary hx l hl
    have h2 : N'.value y (k - l) ≤ N.value x (k - l) + η₀ := by
      simp only [SliceDatum.value, Int.cast_zero, mul_zero, add_zero] at hxy ⊢
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hκ'
    have h4 : (κ' - κ) * N.value x (k - l) ≤ |κ' - κ| * C := (le_abs_self _).trans <| by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    linarith [le_abs_self (c₀' - c₀)]

section Relations

variable {X : Submodule ℤ (N.CriticalClass →₀ ℤ)}
  (hX : ∀ k ∈ S, ∀ a, K.degree a = k → single (i a) 1 ∈ X)
  {R : ∀ D D' : SliceDatum, ℤ → ℝ → D.CriticalClass → D'.CriticalClass → Prop} {η₀ : ℝ}
  {F : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ)}
  {G : (N'.CriticalClass →₀ ℤ) →ₗ[ℤ] (N.CriticalClass →₀ ℤ)}
  {H : Module.End ℤ (N.CriticalClass →₀ ℤ)} (hF : N.IsInvertibleOn N' R η₀ X F G H)

include h hX hF

include h' in
private theorem isChainMap_renameMap (hT : Raises K K' S 0 η (renameMap i i' F)) :
    IsChainMap K K' S c η (renameMap i i' F) where
  mem_chains _ _ hx := by simpa using hT.mem_chains hx
  map_differential hk _ x hx := (rename i').injective <| by
    rw [rename_renameMap, rename_differential h, rename_differential h', rename_renameMap,
      hF.map_differential (rename_mem (hX _ hk) hx)]
  map_action {k} hk _ _ x hx := by
    obtain ⟨y, hy⟩ := hF.map_action σ σ' (rename_mem (hX _ hk) hx.2) (by
      rw [← rename_differential h, LinearMap.mem_ker.1 hx.1, map_zero])
    have hF' {k : ℤ} {x} (hx : x ∈ K.chains k) : renameMap i i' F x ∈ K'.chains k := by
      simpa using hT.mem_chains hx
    obtain ⟨z, hz, h2⟩ := exists_mem_chains_of_mem_range
      (sub_mem (hF' (action_mem_chains hx.2)) (action_mem_chains (hF' hx.2)))
      ⟨(rename i').symm y, (rename i').injective <| by
        rw [rename_differential h', LinearEquiv.apply_symm_apply, hy, map_sub, rename_renameMap,
          rename_action h, rename_action h', rename_renameMap]⟩
    exact ⟨z, (by ring : k - 2 + 1 = k - 1) ▸ hz, h2.symm⟩
  mem_chainsBelow hk _ _ _ hx := by simpa using hT.mem_chainsBelow hk hx

private theorem isHomotopy_renameMap (hη : 0 ≤ η) (hT : Raises K K S 1 η (renameMap i i H)) :
    IsHomotopy K S c (2 * η) (renameMap i' i G ∘ₗ renameMap i i' F) (renameMap i i H) where
  mem_chains _ _ _ hx := hT.mem_chains hx
  sub_eq hk _ _ x hx := (rename i).injective <| by
    rw [map_sub, map_add, LinearMap.comp_apply, rename_renameMap, rename_renameMap,
      rename_differential h, rename_renameMap, rename_renameMap, rename_differential h,
      hF.comp_sub (rename_mem (hX _ hk) hx)]
  mem_chainsBelow hk _ _ _ _ hx :=
    K.chainsBelow_mono _ (by linarith) (hT.mem_chainsBelow hk hx)

end Relations

/-- **Complexes are close** in low degrees if there are maps between the integral chains that are
inverse to each other up to homotopy and hardly raise the values. -/
theorem _root_.FurtherProofs.MonopoleKnot.SliceDatum.IsComplex.isClose
    (h : N.IsComplex N.orientation σ κ c₀ K i) (h' : N'.IsComplex N'.orientation σ' κ' c₀' K' i')
    {C η₀ : ℝ} (hη : 0 ≤ η) (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ')
    (hC : ∀ x k, IsStationary N.isLocalFrameOn N.field N.perturbation x → N.HasDegree x k →
      ∀ l ∈ S, |N.value x (k - l)| ≤ C)
    (hC' : ∀ x k, IsStationary N'.isLocalFrameOn N'.field N'.perturbation x → N'.HasDegree x k →
      ∀ l ∈ S, |N'.value x (k - l)| ≤ C)
    (hC0 : 0 ≤ C) (hη₀ : |κ' - κ| * C + |c₀' - c₀| + max κ κ' * η₀ ≤ η) (hη₀' : 0 ≤ η₀)
    {X : Submodule ℤ (N.CriticalClass →₀ ℤ)} {X' : Submodule ℤ (N'.CriticalClass →₀ ℤ)}
    (hX : ∀ k ∈ S, ∀ a, K.degree a = k → single (i a) 1 ∈ X)
    (hX' : ∀ k ∈ S, ∀ a, K'.degree a = k → single (i' a) 1 ∈ X') {F G H H'}
    (hF : N.IsInvertibleOn N' SliceDatum.IsNext η₀ X F G H)
    (hG : N'.IsInvertibleOn N SliceDatum.IsNext η₀ X' G F H') : IsClose S c η K K' := by
  have h0 : 0 ≤ |κ' - κ| * C := by positivity
  have h0' := abs_nonneg (c₀' - c₀)
  have h1 := mul_le_mul_of_nonneg_right (le_max_left κ κ') hη₀'
  have h2 := mul_le_mul_of_nonneg_right (le_max_right κ κ') hη₀'
  refine ⟨_, _, _, _, isChainMap_renameMap h h' hX hF (raises_renameMap h h' hκ' hC ?_ hF.relation),
    isChainMap_renameMap h' h hX' hG (raises_renameMap h' h hκ hC' ?_ hG.relation),
    isHomotopy_renameMap h hX hF hη (raises_renameMap h h hκ hC ?_ hF.relation_homotopy),
    isHomotopy_renameMap h' hX' hG hη (raises_renameMap h' h' hκ' hC' ?_ hG.relation_homotopy)⟩
  · linarith
  · rw [abs_sub_comm, abs_sub_comm c₀]
    linarith
  · rw [sub_self, sub_self, abs_zero, zero_mul]
    linarith
  · rw [sub_self, sub_self, abs_zero, zero_mul]
    linarith

end MonopoleFloer.LevelComplex
