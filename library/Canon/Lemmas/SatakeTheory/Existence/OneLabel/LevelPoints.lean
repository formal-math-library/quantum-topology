import Canon.Lemmas.LanglandsSatake.Level.InclusionNatural
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.JetWindows

/-!
# The points of a loop in the levels

A loop of level `N` has a point in the lattice ambient of level `N` and one in that of level
`N + 1`; the inclusion of the levels takes the first to the second.

## Main results

* `SatakeTheory.OneLabel.loopPointOver_ambientInclusion`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement Grassmannian Opposite
open scoped LaurentSeries Matrix

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N : ℕ}

section Submodule

variable {R : Type u} [CommRing R] {j : Fin ρ.count}

theorem mem_range_slotInclusion_iff {q : ρ.Slots j (N + 1)} :
    q ∈ Set.range (ρ.slotInclusion j N) ↔ q.down.2.1 ≠ 0 := by
  refine ⟨by rintro ⟨p | a, rfl⟩ <;> simp [MatrixRealisation.slotInclusion], fun h => ?_⟩
  obtain ⟨a, s, hs⟩ := q
  change s ≠ 0 at h
  rcases Nat.lt_or_ge s (2 * N + 1) with h2 | h2
  · exact ⟨Sum.inl ⟨a, ⟨s - 1, by omega⟩⟩, by
      simp only [MatrixRealisation.slotInclusion, Sum.elim_inl]; congr; omega⟩
  · exact ⟨Sum.inr a, by simp [MatrixRealisation.slotInclusion]; omega⟩

/-- The vectors of the next level without top terms whose other terms but the bottom ones lie in a
submodule. -/
def nextSubmodule (W : Submodule R (ρ.Slots j N → R)) : Submodule R (ρ.Slots j (N + 1) → R) :=
  W.comap (LinearMap.funLeft R R fun p => ρ.slotInclusion j N (.inl p)) ⊓
    LinearMap.ker (LinearMap.funLeft R R fun a => ρ.slotInclusion j N (.inr a))

theorem mem_nextSubmodule {W : Submodule R (ρ.Slots j N → R)} {v : ρ.Slots j (N + 1) → R} :
    v ∈ nextSubmodule W ↔ (fun p => v (ρ.slotInclusion j N (.inl p))) ∈ W ∧
      ∀ a, v (ρ.slotInclusion j N (.inr a)) = 0 :=
  and_congr Iff.rfl (funext_iff (f := fun a => v (ρ.slotInclusion j N (.inr a))) (g := 0))

theorem extendSubmodule_nextSubmodule (W : Submodule R (ρ.Slots j N → R)) (S : Type u) [CommRing S]
    [Algebra R S] : extendSubmodule S (nextSubmodule W) = nextSubmodule (extendSubmodule S W) := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨h, h'⟩ := mem_nextSubmodule.1 hv
    exact mem_nextSubmodule.2 ⟨vectorMap_mem_extendSubmodule h, fun a => by
      rw [vectorMap_apply, h', map_zero]⟩
  obtain ⟨h, h'⟩ := mem_nextSubmodule.1 hy
  have hinj : Function.Injective fun p => ρ.slotInclusion j N (.inl p) :=
    (ρ.slotInclusion_injective j N).comp Sum.inl_injective
  let E (T : Type u) [CommRing T] : (ρ.Slots j N → T) →ₗ[T] (ρ.Slots j (N + 1) → T) :=
    Function.ExtendByZero.linearMap T fun p => ρ.slotInclusion j N (.inl p)
  have hE (T : Type u) [CommRing T] (w : ρ.Slots j N → T) (p) :
      E T w (ρ.slotInclusion j N (.inl p)) = w p := hinj.extend_apply w 0 p
  have hE' (T : Type u) [CommRing T] (w : ρ.Slots j N → T) {q}
      (hq : ∀ p, ρ.slotInclusion j N (.inl p) ≠ q) : E T w q = 0 :=
    Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hq p hp
  have hbot (a : Fin (ρ.size j)) (p) :
      ρ.slotInclusion j N (.inl p) ≠ ρ.slotInclusion j N (.inr a) :=
    fun e => Sum.inl_ne_inr (ρ.slotInclusion_injective j N e)
  have h1 : extendSubmodule S W ≤ (extendSubmodule S (nextSubmodule W)).comap (E S) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    have e : E S (vectorMap S w) = vectorMap S (E R w) := by
      funext q
      by_cases hq : ∃ p, ρ.slotInclusion j N (.inl p) = q
      · obtain ⟨p, rfl⟩ := hq
        rw [hE, vectorMap_apply, vectorMap_apply, hE]
      · rw [hE' S _ fun p hp => hq ⟨p, hp⟩, vectorMap_apply, hE' R _ fun p hp => hq ⟨p, hp⟩,
          map_zero]
    rw [SetLike.mem_coe, Submodule.mem_comap, e]
    refine vectorMap_mem_extendSubmodule (mem_nextSubmodule.2 ⟨?_, fun a => hE' R _ (hbot a)⟩)
    simp only [hE]
    exact hw
  have h2 : y - E S (fun p => y (ρ.slotInclusion j N (.inl p))) ∈
      extendSubmodule S (nextSubmodule W) := by
    set z := y - E S (fun p => y (ρ.slotInclusion j N (.inl p))) with hz
    have hz' (x) : z (ρ.slotInclusion j N x) = 0 := by
      obtain p | a := x
      · rw [hz, Pi.sub_apply, hE, sub_self]
      · rw [hz, Pi.sub_apply, hE' S _ (hbot a), h', sub_zero]
    rw [pi_eq_sum_univ' z]
    refine sum_mem fun q _ => ?_
    by_cases hq : q ∈ Set.range (ρ.slotInclusion j N)
    · obtain ⟨x, rfl⟩ := hq
      rw [hz', zero_smul]
      exact zero_mem _
    · refine Submodule.smul_mem _ _ ?_
      have e : (Pi.single q 1 : ρ.Slots j (N + 1) → S) = vectorMap S (Pi.single q (1 : R)) :=
        funext fun i => by simp [Pi.single_apply, apply_ite (algebraMap R S)]
      have hx (x) : (Pi.single q 1 : ρ.Slots j (N + 1) → R) (ρ.slotInclusion j N x) = 0 :=
        Pi.single_eq_of_ne (fun h => hq ⟨x, h⟩) 1
      rw [e]
      refine vectorMap_mem_extendSubmodule (mem_nextSubmodule.2 ⟨?_, fun a => hx _⟩)
      simp only [hx]
      exact zero_mem _
  rw [← add_sub_cancel (E S fun p => y (ρ.slotInclusion j N (.inl p))) y]
  exact add_mem (h1 h) h2

/-- The equations of a subspace with the new top slots added. -/
theorem ker_blockMatrix_mul_slotMatrix {d : ℕ} (M : Matrix (Fin d) (ρ.Slots j N) R) :
    LinearMap.ker (blockMatrix M (ρ.size j) * ρ.slotMatrix j N R).mulVecLin =
      nextSubmodule (LinearMap.ker M.mulVecLin) := by
  ext v
  have e : ρ.slotMatrix j N R *ᵥ v = v ∘ ρ.slotInclusion j N := funext fun x => by
    simp [MatrixRealisation.slotMatrix, Matrix.mulVec, dotProduct]
  have e' : blockMatrix M (ρ.size j) *ᵥ (v ∘ ρ.slotInclusion j N) =
      Sum.elim (M *ᵥ fun p => v (ρ.slotInclusion j N (.inl p)))
        (fun a => v (ρ.slotInclusion j N (.inr a))) ∘ finSumFinEquiv.symm := by
    change (Matrix.fromBlocks M 0 0 1 *ᵥ _) ∘ _ = _
    rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
      add_zero, zero_add]
    rfl
  rw [mem_nextSubmodule, LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, e, e', show (0 : Fin (d + ρ.size j) → R) =
      (0 : Fin d ⊕ Fin (ρ.size j) → R) ∘ finSumFinEquiv.symm from rfl,
    finSumFinEquiv.symm.surjective.injective_comp_right.eq_iff, funext_iff, funext_iff, Sum.forall]
  rfl

theorem isUnit_det_blockMatrix_mul_slotMatrix {d : ℕ} {M : Matrix (Fin d) (ρ.Slots j N) R}
    {J : Fin d → ρ.Slots j N} (h : IsUnit (M.submatrix id J).det) :
    IsUnit ((blockMatrix M (ρ.size j) * ρ.slotMatrix j N R).submatrix id
      (ρ.slotInclusion j N ∘ Sum.map J id ∘ finSumFinEquiv.symm)).det := by
  rw [show (blockMatrix M (ρ.size j) * ρ.slotMatrix j N R).submatrix id
      (ρ.slotInclusion j N ∘ Sum.map J id ∘ finSumFinEquiv.symm) =
      (blockMatrix M (ρ.size j)).submatrix id (Sum.map J id ∘ finSumFinEquiv.symm) from
    Matrix.ext fun i l => ρ.mul_slotMatrix_slotInclusion N R j _ i _, det_blockMatrix_submatrix]
  exact h

end Submodule

section Inclusion

variable {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
  {W : ∀ j, Submodule R (ρ.Slots j N → R)} {x : Spec (.of R) ⟶ (ρ.latticeAmbient N K).left}

theorem IsFramedPoint.ambientInclusion (hx : IsFramedPoint W x) :
    IsFramedPoint (fun j => nextSubmodule (W j)) (x ≫ (ρ.ambientInclusion N K).left) := by
  obtain ⟨d, M, J, h, hM, rfl⟩ := hx
  refine ⟨fun j => ⟨(d j).1 + ρ.size j, ρ.add_size_lt N j (d j)⟩, _, _,
    fun j => isUnit_det_blockMatrix_mul_slotMatrix (h j), fun j => ?_, ?_⟩
  · exact (congrArg nextSubmodule (hM j)).trans (ker_blockMatrix_mul_slotMatrix (M j)).symm
  · refine ρ.ambient_hom_ext (N + 1) ?_ fun j => ?_
    · rw [Category.assoc, Over.w, ρ.ambientPoint_hom, ρ.ambientPoint_hom]
    · rw [Category.assoc, ρ.ambientInclusion_factor, ← Category.assoc, ρ.ambientPoint_factor,
        ρ.ambientPoint_factor]
      exact LanglandsSatake.chartPoint_factorInclusion ρ N j (d j) (M j) (J j) (h j) _ _

/-- **The inclusion of the levels on the points of families.** -/
theorem IsLatticePoint.ambientInclusion
    (hW : ∀ j, Module.Projective R ((ρ.Slots j N → R) ⧸ W j)) (hx : IsLatticePoint W x) :
    IsLatticePoint (fun j => nextSubmodule (W j)) (x ≫ (ρ.ambientInclusion N K).left) := by
  refine isLatticePoint_of_forall fun p => ?_
  obtain ⟨g, hg, z, hz⟩ := exists_isFramedPoint K hW p
  refine ⟨g, hg, ?_⟩
  rw [← Category.assoc, hx _ _ hz]
  simp only [extendSubmodule_nextSubmodule]
  exact hz.ambientInclusion

end Inclusion

section Window

variable {R : Type u} [CommRing R] [Algebra k R] {g : LoopGroup k H R} {j : Fin ρ.count}

/-- The window of a loop pairs to zero with its kernel. -/
theorem HasPoleOrder.mem_windowKernel_iff (hg : HasPoleOrder ρ N g) {v : ρ.Slots j N → R} :
    v ∈ windowKernel ρ N g j ↔ ∀ f ∈ orderGE R (ρ.size j) 0,
      band (2 * N) (-N) (ρ.matrix g j *ᵥ f) ⬝ᵥ v = 0 := by
  refine ⟨fun hv f hf => ?_, fun h => funext fun p => h _ (bandVec_mem 0 p)⟩
  rw [(hg.isFiltered j).band_apply (zero_add _).symm hf, ← Matrix.dotProduct_mulVec]
  exact (congrArg (_ ⬝ᵥ ·) hv).trans (dotProduct_zero _)

omit [Algebra k R] in
theorem band_succ_dotProduct {y : Fin (ρ.size j) → R⸨X⸩} (hy : y ∈ orderGE R (ρ.size j) (-N))
    (v : ρ.Slots j (N + 1) → R) : band (2 * (N + 1)) (-(N + 1 : ℕ)) y ⬝ᵥ v =
      band (2 * N) (-N) y ⬝ᵥ (fun p => v (ρ.slotInclusion j N (.inl p))) +
        ∑ a, (y a).coeff N * v (ρ.slotInclusion j N (.inr a)) := by
  refine Eq.trans ?_ (Fintype.sum_sum_type fun x => band (2 * (N + 1)) (-(N + 1 : ℕ)) y
    (ρ.slotInclusion j N x) * v (ρ.slotInclusion j N x)) |>.trans ?_
  · refine (Fintype.sum_of_injective _ (ρ.slotInclusion_injective j N) _ _ (fun q hq => ?_)
      fun _ => rfl).symm
    have h0 : q.down.2.1 = 0 := not_not.1 fun h => hq (mem_range_slotInclusion_iff.2 h)
    exact mul_eq_zero_of_left (hy _ _ (by omega)) _
  · congr 1 <;> refine Finset.sum_congr rfl fun p _ => congrArg (· * _) ?_
    · refine congrArg (y p.down.1).coeff ?_
      change ((p.down.2.1 + 1 : ℕ) : ℤ) + _ = p.down.2.1 + _
      push_cast
      ring
    · refine congrArg (y p).coeff ?_
      change ((2 * N + 1 : ℕ) : ℤ) + _ = _
      push_cast
      ring

theorem HasLevel.succ (hg : HasLevel ρ N g) : HasLevel ρ (N + 1) g :=
  ⟨fun j a b i hi => hg.1 j a b i (by omega), fun j a b i hi => hg.2 j a b i (by omega)⟩

/-- The windows of a loop in two levels. -/
theorem HasLevel.windowKernel_succ (hg : HasLevel ρ N g) :
    windowKernel ρ (N + 1) g j = nextSubmodule (windowKernel ρ N g j) := by
  have hord {f} (hf : f ∈ orderGE R (ρ.size j) 0) : ρ.matrix g j *ᵥ f ∈ orderGE R _ (-N) := by
    have := (hg.1.isFiltered j).map_mem hf
    rwa [zero_add] at this
  ext v
  rw [hg.succ.1.mem_windowKernel_iff, mem_nextSubmodule, hg.1.mem_windowKernel_iff]
  refine ⟨fun h => ?_, fun h f hf => ?_⟩
  · have htop (a) : v (ρ.slotInclusion j N (.inr a)) = 0 := by
      let e : Fin (ρ.size j) → R⸨X⸩ := Pi.single a (HahnSeries.single (N : ℤ) 1)
      have he : e ∈ orderGE R _ N := fun b i hi => by
        by_cases hb : b = a
        · rw [hb, show e a = _ from Pi.single_eq_same _ _]
          exact HahnSeries.coeff_single_of_ne hi.ne
        · rw [show e b = _ from Pi.single_eq_of_ne hb _, HahnSeries.coeff_zero]
      have hf := (hg.2.isFiltered j).map_mem he
      rw [add_neg_cancel] at hf
      have h0 := h _ hf
      rw [Matrix.mulVec_mulVec, matrix_mul_inv, Matrix.one_mulVec,
        band_succ_dotProduct (orderGE_anti (by omega) he), band_eq_zero (by push_cast; omega) he,
        zero_dotProduct, zero_add, Finset.sum_eq_single a (fun b _ hb => by
          rw [show e b = _ from Pi.single_eq_of_ne hb _, HahnSeries.coeff_zero, zero_mul])
          fun ha => (ha (Finset.mem_univ a)).elim, show e a = _ from Pi.single_eq_same _ _,
        HahnSeries.coeff_single_same, one_mul] at h0
      exact h0
    refine ⟨fun f hf => ?_, htop⟩
    have := h f hf
    rwa [band_succ_dotProduct (hord hf), Finset.sum_eq_zero fun a _ => by rw [htop, mul_zero],
      add_zero] at this
  · rw [band_succ_dotProduct (hord hf), h.1 f hf, Finset.sum_eq_zero fun a _ => by
      rw [h.2, mul_zero], add_zero]

end Window

/-- **The inclusion of the levels takes the points of loops to their points.** -/
theorem loopPointOver_ambientInclusion {R : CommAlgCat.{u} k} {g : LoopGroup k H R}
    (hg : HasLevel ρ N g) :
    loopPointOver hg ≫ ρ.ambientInclusion N k = loopPointOver hg.succ := by
  refine Over.OverMorphism.ext (IsLatticePoint.unique hg.succ.projective ?_
    (isLatticePoint_windowPoint hg.succ))
  have h := (isLatticePoint_windowPoint hg).ambientInclusion hg.projective
  simp only [← hg.windowKernel_succ] at h
  exact h

end SatakeTheory.OneLabel

end
