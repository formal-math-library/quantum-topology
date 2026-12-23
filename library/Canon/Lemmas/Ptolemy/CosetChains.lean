/-
The truncated complex of chains of SL(n, ℂ) relative to the left cosets of N.
-/
import Canon.Lemmas.Ptolemy.CosetCycles
import Mathlib.Data.Finsupp.SMul

/-!
# Chains relative to cosets

Chains of `SL(n, ℂ)` relative to the simplices in left cosets of the unitriangular group `N`, with
the cosets themselves in degree zero, form an exact augmented complex with an action by left
translations once it is cut off above degree three by the cycles of that degree: `SL(n, ℂ)` is
connected and has no homology in degrees one and two, and cycles in cosets bound in cosets. The
cocycle of Cheeger, Chern and Simons descends to degree three and vanishes on the cycles there.

Route: the source works with the homology of the pair; the cut-off stands in for its degree three.

## Main definitions and results

* `Ptolemy.CosetChains`, `Ptolemy.CosetChains.boundary`, `Ptolemy.CosetChains.ofChain`,
  `Ptolemy.CosetChains.value`.
* `Ptolemy.CosetChains.exists_boundary_eq`,
  `Ptolemy.CosetChains.exists_boundary_eq_of_augmentation`: exactness.
* `Ptolemy.CosetChains.value_boundary`: the value vanishes on cycles.
-/

open Finsupp SingularSubdivision
open scoped Real

noncomputable section

namespace Ptolemy

attribute [local instance] Finsupp.comapSMul Finsupp.comapMulAction Finsupp.comapDistribMulAction

variable (n : ℕ) {k : ℕ}

/-- The simplices in no coset. -/
abbrev RelativeSimplex (k : ℕ) :=
  {σ : C(Splx k, Matrix.SpecialLinearGroup (Fin n) ℂ) // ¬ IsInCoset σ}

/-- Left translations permute the simplices in no coset. -/
instance instMulActionRelativeSimplex :
    MulAction (Matrix.SpecialLinearGroup (Fin n) ℂ) (RelativeSimplex n k) where
  smul g σ := ⟨g • σ.1, fun h => σ.2 ((isInCoset_smul_iff g σ.1).1 h)⟩
  one_smul σ := Subtype.ext (one_smul _ σ.1)
  mul_smul g h σ := Subtype.ext (mul_smul g h σ.1)

/-- The free group on the simplices in no coset. -/
abbrev RelativeChains (k : ℕ) := RelativeSimplex n k →₀ ℤ

open Classical in
/-- The class of a chain relative to cosets. -/
def relativeClass (k : ℕ) :
    SChain (Matrix.SpecialLinearGroup (Fin n) ℂ) k →+ RelativeChains n k :=
  subtypeDomainAddMonoidHom

/-- The chain without simplices in cosets of a class. -/
def relativeLift (k : ℕ) :
    RelativeChains n k →+ SChain (Matrix.SpecialLinearGroup (Fin n) ℂ) k :=
  mapDomain.addMonoidHom Subtype.val

theorem relativeClass_relativeLift (r : RelativeChains n k) :
    relativeClass n k (relativeLift n k r) = r :=
  Finsupp.ext fun σ => mapDomain_apply Subtype.val_injective r σ

theorem relativeClass_eq_zero {c : SChain (Matrix.SpecialLinearGroup (Fin n) ℂ) k}
    (h : c ∈ cosetSimplices n k) : relativeClass n k c = 0 :=
  Finsupp.ext fun σ => (Finsupp.mem_supported' ℤ c).1 h σ.1 σ.2

theorem mem_cosetSimplices_of_relativeClass_eq_zero
    {c : SChain (Matrix.SpecialLinearGroup (Fin n) ℂ) k} (h : relativeClass n k c = 0) :
    c ∈ cosetSimplices n k :=
  (Finsupp.mem_supported' ℤ c).2 fun σ hσ => DFunLike.congr_fun h ⟨σ, hσ⟩

theorem sub_relativeLift_mem (c : SChain (Matrix.SpecialLinearGroup (Fin n) ℂ) k) :
    c - relativeLift n k (relativeClass n k c) ∈ cosetSimplices n k :=
  mem_cosetSimplices_of_relativeClass_eq_zero n
    (by rw [map_sub, relativeClass_relativeLift, sub_self])

/-- Left translation of chains. -/
def translateChain (g : Matrix.SpecialLinearGroup (Fin n) ℂ) (k : ℕ) :
    SChain (Matrix.SpecialLinearGroup (Fin n) ℂ) k →ₗ[ℤ]
      SChain (Matrix.SpecialLinearGroup (Fin n) ℂ) k :=
  push ⟨fun b => g * b, continuous_const_mul g⟩ k

theorem translateChain_single (g : Matrix.SpecialLinearGroup (Fin n) ℂ)
    (σ : C(Splx k, Matrix.SpecialLinearGroup (Fin n) ℂ)) (a : ℤ) :
    translateChain n g k (single σ a) = single (g • σ) a :=
  push_single _ σ a

theorem relativeClass_translateChain (g : Matrix.SpecialLinearGroup (Fin n) ℂ)
    (c : SChain (Matrix.SpecialLinearGroup (Fin n) ℂ) k) :
    relativeClass n k (translateChain n g k c) = g • relativeClass n k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, smul_add]
  | single σ a =>
    rw [translateChain_single]
    by_cases h : IsInCoset σ
    · rw [relativeClass_eq_zero n (single_mem_supported ℤ a ((isInCoset_smul_iff g σ).2 h)),
        relativeClass_eq_zero n (single_mem_supported ℤ a h), smul_zero]
    · have e : ∀ τ : RelativeSimplex n k, single τ.1 a = relativeLift n k (single τ a) :=
        fun τ => (mapDomain_single (f := Subtype.val)).symm
      rw [e ⟨σ, h⟩, relativeClass_relativeLift, comapSMul_single,
        show g • σ = (g • (⟨σ, h⟩ : RelativeSimplex n k)).1 from rfl, e,
        relativeClass_relativeLift]

theorem relativeLift_smul (g : Matrix.SpecialLinearGroup (Fin n) ℂ) (r : RelativeChains n k) :
    relativeLift n k (g • r) = translateChain n g k (relativeLift n k r) := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, smul_add]
  | single σ a =>
    rw [comapSMul_single]
    exact mapDomain_single.trans (((congrArg (translateChain n g k) mapDomain_single).trans
      (translateChain_single n g σ.1 a)).symm)

theorem sbdry_translateChain (g : Matrix.SpecialLinearGroup (Fin n) ℂ)
    (c : SChain (Matrix.SpecialLinearGroup (Fin n) ℂ) (k + 1)) :
    sbdry _ k (translateChain n g (k + 1) c) = translateChain n g k (sbdry _ k c) :=
  (push_sbdry _ c).symm

/-- The boundary of the relative chains. -/
def relativeBoundary (k : ℕ) : RelativeChains n (k + 1) →+ RelativeChains n k :=
  (relativeClass n k).comp ((sbdry _ k).toAddMonoidHom.comp (relativeLift n (k + 1)))

theorem relativeBoundary_relativeClass
    (c : SChain (Matrix.SpecialLinearGroup (Fin n) ℂ) (k + 1)) :
    relativeBoundary n k (relativeClass n (k + 1) c) = relativeClass n k (sbdry _ k c) := by
  have h := relativeClass_eq_zero n (sbdry_mem_cosetSimplices (sub_relativeLift_mem n c))
  rw [map_sub, map_sub, sub_eq_zero] at h
  exact h.symm

theorem relativeBoundary_smul (g : Matrix.SpecialLinearGroup (Fin n) ℂ)
    (r : RelativeChains n (k + 1)) :
    relativeBoundary n k (g • r) = g • relativeBoundary n k r := by
  show relativeClass n k (sbdry _ k (relativeLift n (k + 1) (g • r))) = _
  rw [relativeLift_smul, sbdry_translateChain, relativeClass_translateChain]
  rfl

/-- The cosets of the vertices, additively. -/
def pointClass : SChain (Matrix.SpecialLinearGroup (Fin n) ℂ) 0 →+
    (Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n →₀ ℤ) :=
  (vertexCosets n 0).toAddMonoidHom

theorem pointClass_single (σ : C(Splx 0, Matrix.SpecialLinearGroup (Fin n) ℂ)) (a : ℤ) :
    pointClass n (single σ a) = single ↑(σ (vertices 0 0)) a :=
  mapDomain_single

theorem pointClass_translateChain (g : Matrix.SpecialLinearGroup (Fin n) ℂ)
    (c : SChain (Matrix.SpecialLinearGroup (Fin n) ℂ) 0) :
    pointClass n (translateChain n g 0 c) = g • pointClass n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, smul_add]
  | single σ a =>
    rw [translateChain_single, pointClass_single, pointClass_single, comapSMul_single]
    rfl

theorem pointClass_sbdry_eq_zero {c : SChain (Matrix.SpecialLinearGroup (Fin n) ℂ) 1}
    (hc : c ∈ cosetSimplices n 1) : pointClass n (sbdry _ 0 c) = 0 := by
  refine (Submodule.mem_bot ℤ).1 (map_mem_of_mem_cosetSimplices
    (f := vertexCosets n 0 ∘ₗ sbdry _ 0) (P := ⊥) (fun σ hσ => ?_) hc)
  rw [Submodule.mem_bot, LinearMap.comp_apply, sbdry_single, map_sum]
  simp only [map_smul, vertexCosets, lmapDomain_apply, mapDomain_single,
    ContinuousMap.comp_apply, hσ (face 0 _ _)]
  simp [Fin.sum_univ_two]

/-- The boundary to the cosets. -/
def pointBoundary : RelativeChains n 1 →+
    (Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n →₀ ℤ) :=
  (pointClass n).comp ((sbdry _ 0).toAddMonoidHom.comp (relativeLift n 1))

theorem pointBoundary_relativeClass (c : SChain (Matrix.SpecialLinearGroup (Fin n) ℂ) 1) :
    pointBoundary n (relativeClass n 1 c) = pointClass n (sbdry _ 0 c) := by
  have h := pointClass_sbdry_eq_zero n (sub_relativeLift_mem n c)
  rw [map_sub, map_sub, sub_eq_zero] at h
  exact h.symm

theorem pointBoundary_smul (g : Matrix.SpecialLinearGroup (Fin n) ℂ) (r : RelativeChains n 1) :
    pointBoundary n (g • r) = g • pointBoundary n r := by
  show pointClass n (sbdry _ 0 (relativeLift n 1 (g • r))) = _
  rw [relativeLift_smul, sbdry_translateChain, pointClass_translateChain]
  rfl

/-- The cycles of degree three, and nothing above. -/
def truncation : ℕ → AddSubgroup (RelativeChains n 3)
  | 0 => (relativeBoundary n 2).ker
  | _ + 1 => ⊥

theorem smul_mem_truncation (g : Matrix.SpecialLinearGroup (Fin n) ℂ) :
    ∀ {k}, ∀ {r : RelativeChains n 3}, r ∈ truncation n k → g • r ∈ truncation n k
  | 0, r, h => by
    show relativeBoundary n 2 (g • r) = 0
    rw [relativeBoundary_smul, show relativeBoundary n 2 r = 0 from h, smul_zero]
  | _ + 1, r, h => by
    show g • r = 0
    rw [show r = 0 from h, smul_zero]

instance instSMulTruncation (k : ℕ) :
    SMul (Matrix.SpecialLinearGroup (Fin n) ℂ) (truncation n k) :=
  ⟨fun g r => ⟨g • r.1, smul_mem_truncation n g r.2⟩⟩

instance instDistribMulActionTruncation (k : ℕ) :
    DistribMulAction (Matrix.SpecialLinearGroup (Fin n) ℂ) (truncation n k) :=
  Function.Injective.distribMulAction (truncation n k).subtype Subtype.val_injective
    fun _ _ => rfl

/-- The chains of `SL(n, ℂ)` relative to cosets, cut off above degree three. -/
def CosetChains : ℕ → Type
  | 0 => Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n →₀ ℤ
  | 1 => RelativeChains n 1
  | 2 => RelativeChains n 2
  | 3 => RelativeChains n 3
  | k + 4 => truncation n k

namespace CosetChains

instance instAddCommGroup : ∀ k, AddCommGroup (CosetChains n k)
  | 0 => inferInstanceAs
      (AddCommGroup (Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n →₀ ℤ))
  | 1 => inferInstanceAs (AddCommGroup (RelativeChains n 1))
  | 2 => inferInstanceAs (AddCommGroup (RelativeChains n 2))
  | 3 => inferInstanceAs (AddCommGroup (RelativeChains n 3))
  | k + 4 => inferInstanceAs (AddCommGroup (truncation n k))

instance instDistribMulAction :
    ∀ k, DistribMulAction (Matrix.SpecialLinearGroup (Fin n) ℂ) (CosetChains n k)
  | 0 => inferInstanceAs (DistribMulAction (Matrix.SpecialLinearGroup (Fin n) ℂ)
      (Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n →₀ ℤ))
  | 1 => inferInstanceAs (DistribMulAction _ (RelativeChains n 1))
  | 2 => inferInstanceAs (DistribMulAction _ (RelativeChains n 2))
  | 3 => inferInstanceAs (DistribMulAction _ (RelativeChains n 3))
  | k + 4 => inferInstanceAs (DistribMulAction _ (truncation n k))

/-- The boundary. -/
def boundary : ∀ k, CosetChains n (k + 1) →+ CosetChains n k
  | 0 => pointBoundary n
  | 1 => relativeBoundary n 1
  | 2 => relativeBoundary n 2
  | 3 => (truncation n 0).subtype
  | _ + 4 => 0

/-- The augmentation. -/
def augmentation : CosetChains n 0 →+ ℤ :=
  (linearCombination ℤ fun _ : Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n =>
    (1 : ℤ)).toAddMonoidHom

/-- A coset as a point. -/
def point (x : Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) : CosetChains n 0 :=
  (single x (1 : ℤ) : Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n →₀ ℤ)

/-- A singular chain as a relative chain. -/
def ofChain : ∀ k, SChain (Matrix.SpecialLinearGroup (Fin n) ℂ) k →+ CosetChains n k
  | 0 => pointClass n
  | 1 => relativeClass n 1
  | 2 => relativeClass n 2
  | 3 => relativeClass n 3
  | 4 => ((relativeClass n 3).comp (sbdry _ 3).toAddMonoidHom).codRestrict (truncation n 0)
      fun c => by
        show relativeBoundary n 2 (relativeClass n 3 (sbdry _ 3 c)) = 0
        rw [relativeBoundary_relativeClass, sbdry_sbdry, map_zero]
  | _ + 5 => 0

/-- The value of the cocycle in degree three. -/
def value : CosetChains n 3 →+ ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ) :=
  (Gauge.chainCocycle n).comp (relativeLift n 3)

/-- The boundary is equivariant. -/
theorem boundary_smul : ∀ k (g : Matrix.SpecialLinearGroup (Fin n) ℂ) (t : CosetChains n (k + 1)),
    boundary n k (g • t) = g • boundary n k t
  | 0, g, t => pointBoundary_smul n g t
  | 1, g, t => relativeBoundary_smul n g t
  | 2, g, t => relativeBoundary_smul n g t
  | 3, _, _ => rfl
  | _ + 4, g, _ => (smul_zero g).symm

/-- The augmentation of a point is one. -/
theorem augmentation_point (x : Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) :
    augmentation n (point n x) = 1 :=
  (linearCombination_single ℤ _ _).trans (one_smul ℤ 1)

/-- The points are equivariant. -/
theorem point_smul (g : Matrix.SpecialLinearGroup (Fin n) ℂ)
    (x : Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) :
    point n (g • x) = g • point n x :=
  (comapSMul_single g x (1 : ℤ)).symm

/-- A singular point goes to its coset. -/
theorem ofChain_zero_single (σ : C(Splx 0, Matrix.SpecialLinearGroup (Fin n) ℂ)) :
    ofChain n 0 (single σ 1) =
      point n (QuotientGroup.mk (σ (stdSimplex.vertex 0))) :=
  pointClass_single n σ 1

/-- A simplex with values in one coset goes to zero in positive degree. -/
theorem ofChain_succ_single_eq_zero :
    ∀ k (σ : C(Splx (k + 1), Matrix.SpecialLinearGroup (Fin n) ℂ)),
    (∀ s t, (σ s : Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = σ t) →
      ofChain n (k + 1) (single σ 1) = 0
  | 0, _, h => relativeClass_eq_zero n (single_mem_supported ℤ 1 (isInCoset_of_forall_eq h))
  | 1, _, h => relativeClass_eq_zero n (single_mem_supported ℤ 1 (isInCoset_of_forall_eq h))
  | 2, _, h => relativeClass_eq_zero n (single_mem_supported ℤ 1 (isInCoset_of_forall_eq h))
  | 3, _, h => Subtype.ext (relativeClass_eq_zero n
      (sbdry_mem_cosetSimplices (single_mem_supported ℤ 1 (isInCoset_of_forall_eq h))))
  | _ + 4, _, _ => rfl

/-- The map from singular chains commutes with the boundaries on all chains. -/
theorem boundary_ofChain_apply :
    ∀ k (c : SChain (Matrix.SpecialLinearGroup (Fin n) ℂ) (k + 1)),
      boundary n k (ofChain n (k + 1) c) = ofChain n k (sbdry _ k c)
  | 0, c => pointBoundary_relativeClass n c
  | 1, c => relativeBoundary_relativeClass n c
  | 2, c => relativeBoundary_relativeClass n c
  | 3, _ => rfl
  | 4, c => Subtype.ext <| by
      show (0 : RelativeChains n 3) = relativeClass n 3 (sbdry _ 3 (sbdry _ 4 c))
      rw [sbdry_sbdry, map_zero]
  | _ + 5, _ => rfl

/-- The map from singular chains commutes with the boundaries. -/
theorem boundary_ofChain (k : ℕ) (σ : C(Splx (k + 1), Matrix.SpecialLinearGroup (Fin n) ℂ)) :
    boundary n k (ofChain n (k + 1) (single σ 1)) = ofChain n k (sbdry _ k (single σ 1)) :=
  boundary_ofChain_apply n k _

/-- The map from singular chains is equivariant. -/
theorem ofChain_smul : ∀ k (g : Matrix.SpecialLinearGroup (Fin n) ℂ)
    (σ : C(Splx k, Matrix.SpecialLinearGroup (Fin n) ℂ)),
    ofChain n k (single (g • σ) 1) = g • ofChain n k (single σ 1)
  | 0, g, σ => (congrArg (pointClass n) (translateChain_single n g σ 1)).symm.trans
      (pointClass_translateChain n g _)
  | 1, g, σ => (congrArg (relativeClass n 1) (translateChain_single n g σ 1)).symm.trans
      (relativeClass_translateChain n g _)
  | 2, g, σ => (congrArg (relativeClass n 2) (translateChain_single n g σ 1)).symm.trans
      (relativeClass_translateChain n g _)
  | 3, g, σ => (congrArg (relativeClass n 3) (translateChain_single n g σ 1)).symm.trans
      (relativeClass_translateChain n g _)
  | 4, g, σ => Subtype.ext <| by
      show relativeClass n 3 (sbdry _ 3 (single (g • σ) 1)) =
        g • relativeClass n 3 (sbdry _ 3 (single σ 1))
      rw [← relativeClass_translateChain, ← sbdry_translateChain, translateChain_single]
  | _ + 5, g, _ => (smul_zero g).symm

/-- The differences of points are boundaries. -/
theorem exists_boundary_eq_point_sub_point
    (x y : Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) :
    ∃ u, boundary n 0 u = point n y - point n x := by
  obtain ⟨σ, h₀, h₁⟩ := exists_edge x.out y.out
  refine ⟨ofChain n 1 (single σ 1), ?_⟩
  rw [boundary_ofChain, sbdry_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul,
    ofChain_zero_single, ofChain_zero_single]
  have hv : ∀ i : Fin 2, (face 0 i) (stdSimplex.vertex 0) = vertices 1 (i.succAbove 0) :=
    fun i => by rw [face_eq_affine]; exact affine_vertex _ _
  simp only [ContinuousMap.comp_apply, hv, Fin.zero_succAbove,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, ← sub_eq_add_neg]
  simp [h₀, h₁]

/-- **Exactness at the cosets.** -/
theorem exists_boundary_eq_of_augmentation (t : CosetChains n 0) (ht : augmentation n t = 0) :
    ∃ u, boundary n 0 u = t := by
  let x₀ : Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n :=
    QuotientGroup.mk (1 : Matrix.SpecialLinearGroup (Fin n) ℂ)
  suffices h : ∀ s : CosetChains n 0,
      s - augmentation n s • point n x₀ ∈ (boundary n 0).range by
    obtain ⟨u, hu⟩ := h t
    exact ⟨u, hu.trans (by rw [ht, zero_smul, sub_zero])⟩
  intro s
  refine Finsupp.induction_linear (motive := fun r : CosetChains n 0 =>
    r - augmentation n r • point n x₀ ∈ (boundary n 0).range) s ?_ (fun a b ha hb => ?_)
    fun x a => ?_
  · show (0 : CosetChains n 0) - augmentation n (0 : CosetChains n 0) • point n x₀ ∈ _
    simp only [map_zero, zero_smul, sub_zero, zero_mem]
  · have e : ∀ u v : CosetChains n 0, (u + v) - augmentation n (u + v) • point n x₀ =
        (u - augmentation n u • point n x₀) + (v - augmentation n v • point n x₀) := fun u v => by
      rw [map_add, add_smul, add_sub_add_comm]
    exact (e a b).symm ▸ add_mem ha hb
  · obtain ⟨u, hu⟩ := exists_boundary_eq_point_sub_point n x₀ x
    have e : ∀ r : CosetChains n 0, r = a • point n x →
        r - augmentation n r • point n x₀ ∈ (boundary n 0).range := fun r hr => by
      refine ⟨a • u, ?_⟩
      rw [hr, map_zsmul, hu, map_zsmul, augmentation_point, smul_eq_mul, mul_one, smul_sub]
    exact e _ (smul_single_one x a).symm

/-- Exactness in degree one. -/
theorem exists_relativeBoundary_eq_one (t : RelativeChains n 1) (ht : pointBoundary n t = 0) :
    ∃ u, relativeBoundary n 1 u = t := by
  obtain ⟨c, hc, hc'⟩ := exists_sbdry_eq_of_vertexCosets_eq_zero
    (z := sbdry _ 0 (relativeLift n 1 t)) ht
  obtain ⟨w, hw⟩ := Gauge.exists_sbdry_eq_of_sbdry_eq_zero (q := 0) (by omega)
    (z := relativeLift n 1 t - c) (by rw [map_sub, hc', sub_self])
  refine ⟨relativeClass n 2 w, ?_⟩
  rw [relativeBoundary_relativeClass, hw, map_sub, relativeClass_relativeLift,
    relativeClass_eq_zero n hc, sub_zero]

/-- Exactness in degree two. -/
theorem exists_relativeBoundary_eq_two (t : RelativeChains n 2)
    (ht : relativeBoundary n 1 t = 0) : ∃ u, relativeBoundary n 2 u = t := by
  obtain ⟨c, hc, hc'⟩ := exists_sbdry_eq_of_mem_cosetSimplices (q := 0) (by omega)
    (mem_cosetSimplices_of_relativeClass_eq_zero n ht) (sbdry_sbdry _)
  obtain ⟨w, hw⟩ := Gauge.exists_sbdry_eq_of_sbdry_eq_zero (q := 1) (by omega)
    (z := relativeLift n 2 t - c) (by rw [map_sub, hc']; exact sub_self _)
  refine ⟨relativeClass n 3 w, ?_⟩
  rw [relativeBoundary_relativeClass, hw, map_sub, relativeClass_relativeLift,
    relativeClass_eq_zero n hc, sub_zero]

/-- **Exactness in positive degrees.** -/
theorem exists_boundary_eq : ∀ k (t : CosetChains n (k + 1)), boundary n k t = 0 →
    ∃ u, boundary n (k + 1) u = t
  | 0, t, h => exists_relativeBoundary_eq_one n t h
  | 1, t, h => exists_relativeBoundary_eq_two n t h
  | 2, t, h => ⟨⟨t, h⟩, rfl⟩
  | 3, _, h => ⟨0, (map_zero (boundary n 4)).trans (Subtype.ext h.symm)⟩
  | k + 4, t, _ => ⟨0, (map_zero (boundary n (k + 5))).trans (Subtype.ext t.2.symm)⟩

/-- The cocycle vanishes on chains in cosets. -/
theorem chainCocycle_eq_zero_of_mem {c : SChain (Matrix.SpecialLinearGroup (Fin n) ℂ) 3}
    (hc : c ∈ cosetSimplices n 3) : Gauge.chainCocycle n c = 0 :=
  (Submodule.mem_bot ℤ).1 <| map_mem_of_mem_cosetSimplices
    (f := (Gauge.chainCocycle n).toIntLinearMap) (P := ⊥) (fun σ hσ => (Submodule.mem_bot ℤ).2 <|
      Gauge.chainCocycle_single_eq_zero (σ (vertices 3 0)) fun t =>
        QuotientGroup.eq.1 (hσ t).symm) hc

/-- The value of the image of a chain is the cocycle of the chain. -/
theorem value_ofChain (c : SChain (Matrix.SpecialLinearGroup (Fin n) ℂ) 3) :
    value n (ofChain n 3 c) = Gauge.chainCocycle n c := by
  have h := chainCocycle_eq_zero_of_mem n (sub_relativeLift_mem n c)
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

/-- The value is invariant. -/
theorem value_smul (g : Matrix.SpecialLinearGroup (Fin n) ℂ) (t : CosetChains n 3) :
    value n (g • t) = value n t := by
  show Gauge.chainCocycle n (relativeLift n 3 (g • show RelativeChains n 3 from t)) = _
  rw [relativeLift_smul]
  exact Gauge.chainCocycle_push_mulLeft g _

/-- **The value vanishes on the relative cycles.** -/
theorem value_boundary (t : CosetChains n 4) : value n (boundary n 3 t) = 0 := by
  obtain ⟨r, hr⟩ : ↥(truncation n 0) := t
  show Gauge.chainCocycle n (relativeLift n 3 r) = 0
  obtain ⟨c, hc, hc'⟩ := exists_sbdry_eq_of_mem_cosetSimplices (q := 1) (by omega)
    (mem_cosetSimplices_of_relativeClass_eq_zero n
      (show relativeClass n 2 (sbdry _ 2 (relativeLift n 3 r)) = 0 from hr))
    (sbdry_sbdry _)
  rw [← sub_add_cancel (relativeLift n 3 r) c, map_add, chainCocycle_eq_zero_of_mem n hc,
    add_zero]
  exact Gauge.chainCocycle_eq_zero_of_cycle (by rw [map_sub, hc', sub_self])

end CosetChains

end Ptolemy

end
