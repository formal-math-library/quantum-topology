import Canon.Lemmas.Soergel.Cartan.CellBridge

/-!
# The base complex of a system of cells

If the ideals of finitely many cells are homogeneous, the sum of their cyclic modules, each
generated in internal degree minus its depth, is a complex of bimodules in homological degree
zero. Every vertex is an anchor of level zero, and there are no higher ones when the maps between
the cyclic modules that are not negligible have enough degree.

* `Soergel.cellBase`: the base complex.
* `Soergel.anchor_cellBase`, `Soergel.anchor_cellBase_le`: its anchors.
-/

open MvPolynomial CellAction

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [Field k] {n : ℕ}

/-- The components of the elements of an ideal lie in it. -/
def IsHomogeneousIdeal (I : Ideal (MvPolynomial (Fin n) k)) : Prop :=
  ∀ a q, q ∈ I → Internal.proj (polyPiece k n) (isInternal_polyPiece k n) a q ∈ I

theorem polyPiece_of_isHomogeneous {g : MvPolynomial (Fin n) k} {e : ℕ} (h : g.IsHomogeneous e) :
    g ∈ polyPiece k n (2 * e) := by
  rw [polyPiece, mem_weightedHomogeneousSubmodule]
  intro d hd
  have hd' := h hd
  simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at hd' ⊢
  rw [← hd', Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp [mul_comm]

/-- An ideal spanned by homogeneous polynomials is homogeneous. -/
theorem isHomogeneousIdeal_span {G : Set (MvPolynomial (Fin n) k)}
    (hG : ∀ g ∈ G, ∃ e, g.IsHomogeneous e) : IsHomogeneousIdeal (Ideal.span G) := by
  intro a q hq
  induction hq using Submodule.span_induction generalizing a with
  | mem g hg =>
    obtain ⟨e, he⟩ := hG g hg
    by_cases h : a = 2 * e
    · subst h
      rw [Internal.proj_of_mem _ _ (polyPiece_of_isHomogeneous he)]
      exact Ideal.subset_span hg
    · rw [Internal.proj_of_mem_ne _ _ h (polyPiece_of_isHomogeneous he)]
      exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [map_add]; exact add_mem (hp a) (hq a)
  | smul r p _ hp =>
    rw [smul_eq_mul]
    induction r using MvPolynomial.induction_on generalizing a with
    | C c => rw [← smul_eq_C_mul, map_smul]; exact Submodule.smul_of_tower_mem _ c (hp a)
    | add r r' hr hr' => rw [add_mul, map_add]; exact add_mem (hr a) (hr' a)
    | mul_X r j hr =>
      have hcomm : Internal.proj (polyPiece k n) (isInternal_polyPiece k n) a
          (X j * (r * p)) = X j * Internal.proj (polyPiece k n) (isInternal_polyPiece k n)
            (a - 2) (r * p) := by
        refine LinearMap.congr_fun (Internal.ext_of_isInternal (polyPiece k n)
          (isInternal_polyPiece k n)
          (f := (Internal.proj (polyPiece k n) (isInternal_polyPiece k n) a).comp
            (LinearMap.mulLeft k (X j)))
          (g := (LinearMap.mulLeft k (X j)).comp
            (Internal.proj (polyPiece k n) (isInternal_polyPiece k n) (a - 2))) ?_) (r * p)
        intro b x hx
        have hx' := X_mul_mem_polyPiece k n j b x hx
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
        by_cases h : a = b + 2
        · subst h
          rw [Internal.proj_of_mem _ _ hx', add_sub_cancel_right, Internal.proj_of_mem _ _ hx]
        · rw [Internal.proj_of_mem_ne _ _ h hx',
            Internal.proj_of_mem_ne _ _ (fun h' => h (by omega)) hx, mul_zero]
      rw [show r * X j * p = X j * (r * p) by ring, hcomm]
      exact Ideal.mul_mem_left _ _ (hr _)

variable [CharZero k] {C : QuantumGroup.CartanDatum (Fin n)} {V : Type} [Fintype V] [DecidableEq V]
  (𝒞 : Cells (cartanWeights k C) V)

/-- The part of degree `a` of the ring of a vertex. -/
def cellPiece (v : V) (a : ℤ) : Submodule k (𝒞.CellRing v) :=
  (polyPiece k n a).map ((Ideal.Quotient.mkₐ k (𝒞.ideal v)).toLinearMap)

omit [Fintype V] [DecidableEq V] in
theorem isInternal_cellPiece {v : V} (h : IsHomogeneousIdeal (𝒞.ideal v)) :
    DirectSum.IsInternal (cellPiece 𝒞 v) := by
  refine Internal.isInternal_map _ (isInternal_polyPiece k n)
    ((Ideal.Quotient.mkₐ k (𝒞.ideal v)).toLinearMap) (Ideal.Quotient.mk_surjective)
    fun a q hq => ?_
  rw [LinearMap.mem_ker] at hq ⊢
  exact Ideal.Quotient.eq_zero_iff_mem.2 (h a q (Ideal.Quotient.eq_zero_iff_mem.1 hq))

/-- The part of internal degree `a` of the base complex. -/
def basePiece (a : ℤ) : Submodule k (∀ v, 𝒞.CellRing v) :=
  Submodule.pi Set.univ fun v => cellPiece 𝒞 v (a + 𝒞.depth v)

theorem isInternal_basePiece (h : ∀ v, IsHomogeneousIdeal (𝒞.ideal v)) :
    DirectSum.IsInternal (basePiece 𝒞) := by
  refine Internal.isInternal_of_proj _ ?_
    (fun a => LinearMap.pi fun v => (Internal.proj (cellPiece 𝒞 v)
      (isInternal_cellPiece 𝒞 (h v)) (a + 𝒞.depth v)).comp (LinearMap.proj v))
    (fun a f hf => funext fun v => Internal.proj_of_mem _ _ (hf v trivial))
    (fun a b hab f hf => funext fun v =>
      Internal.proj_of_mem_ne _ _ (fun e => hab (by omega)) (hf v trivial))
  rw [eq_top_iff]
  intro f _
  rw [← Finset.univ_sum_single f]
  refine Submodule.sum_mem _ fun v _ => ?_
  have hv : f v ∈ (⊤ : Submodule k (𝒞.CellRing v)) := trivial
  rw [← (isInternal_cellPiece 𝒞 (h v)).submodule_iSup_eq_top] at hv
  generalize f v = x at hv ⊢
  induction hv using Submodule.iSup_induction' with
  | mem c x hx =>
    refine Submodule.mem_iSup_of_mem (c - 𝒞.depth v) fun w _ => ?_
    by_cases hw : w = v
    · subst hw
      simpa using hx
    · rw [Pi.single_eq_of_ne hw]; exact zero_mem _
  | zero => rw [Pi.single_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [Pi.single_add]; exact add_mem hx hy

/-- Multiplication by a root on the base complex. -/
def baseMul (l : Fin n) : (∀ v, 𝒞.CellRing v) →ₗ[k] (∀ v, 𝒞.CellRing v) :=
  (DistribSMul.toLinearMap k (∀ v, 𝒞.CellRing v) ((cartanWeights k C).root l))

omit [Fintype V] [DecidableEq V] in
theorem baseMul_mem (l : Fin n) (a : ℤ) {f : ∀ v, 𝒞.CellRing v} (hf : f ∈ basePiece 𝒞 a) :
    baseMul 𝒞 l f ∈ basePiece 𝒞 (a + 2) := fun v _ => by
  obtain ⟨q, hq, he⟩ := hf v trivial
  refine ⟨(cartanWeights k C).root l * q, ?_, ?_⟩
  · have hr := polyPiece_of_isHomogeneous ((cartanWeights k C).isHomogeneous_root l)
    have hm := mul_mem_polyPiece k n _ _ _ _ hr hq
    rw [show (2 : ℤ) * (1 : ℕ) + (a + 𝒞.depth v) = a + 2 + 𝒞.depth v by push_cast; ring] at hm
    exact hm
  · show Ideal.Quotient.mk (𝒞.ideal v) (_ * q) = _
    rw [map_mul]
    show _ = (cartanWeights k C).root l • f v
    rw [← he]
    rfl

/-- The base complex: the sum of the cyclic modules of the vertices, in homological degree zero,
with both actions equal. -/
def cellBase (h : ∀ v, IsHomogeneousIdeal (𝒞.ideal v)) : BimoduleComplex k n where
  carrier := ∀ v, 𝒞.CellRing v
  xl := baseMul 𝒞
  xr := baseMul 𝒞
  xl_comm i j := LinearMap.ext fun f =>
    smul_comm ((cartanWeights k C).root i) ((cartanWeights k C).root j) f
  xr_comm i j := LinearMap.ext fun f =>
    smul_comm ((cartanWeights k C).root i) ((cartanWeights k C).root j) f
  xl_xr_comm i j := LinearMap.ext fun f =>
    smul_comm ((cartanWeights k C).root i) ((cartanWeights k C).root j) f
  piece a b := if b = 0 then basePiece 𝒞 a else ⊥
  isInternal := Internal.isInternal_slice (basePiece 𝒞) (isInternal_basePiece 𝒞 h) 0
  xl_mem i a b f hf := by
    by_cases hb : b = 0
    · simp only [hb, if_true] at hf ⊢
      exact baseMul_mem 𝒞 i a hf
    · simp only [hb, if_false, Submodule.mem_bot] at hf ⊢
      simp [hf]
  xr_mem i a b f hf := by
    by_cases hb : b = 0
    · simp only [hb, if_true] at hf ⊢
      exact baseMul_mem 𝒞 i a hf
    · simp only [hb, if_false, Submodule.mem_bot] at hf ⊢
      simp [hf]
  d := 0
  d_xl i := by simp
  d_xr i := by simp
  d_mem a b m hm := by simp
  d_comp_d := by simp

variable (h : ∀ v, IsHomogeneousIdeal (𝒞.ideal v))

/-- The components of an element of the base complex. -/
def baseVal : (cellBase 𝒞 h).carrier ≃ₗ[k] (∀ v, 𝒞.CellRing v) :=
  LinearEquiv.refl k (∀ v, 𝒞.CellRing v)

theorem weightAct_cellBase (hdet : (rootMatrix k C).det ≠ 0) (r : MvPolynomial (Fin n) k)
    (f : (cellBase 𝒞 h).carrier) :
    baseVal 𝒞 h (weightAct C (cellBase 𝒞 h) r f) = r • baseVal 𝒞 h f := by
  induction r using MvPolynomial.induction_on generalizing f with
  | C c =>
    rw [← algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
    exact (algebraMap_smul (MvPolynomial (Fin n) k) c (baseVal 𝒞 h f)).symm
  | add p q hp hq => rw [map_add, LinearMap.add_apply, map_add, hp, hq]; exact (add_smul p q _).symm
  | mul_X p a hp =>
    rw [weightAct, polyAct_mul_X, ← weightAct, hp, weightOp_apply, map_sum]
    simp only [map_smul, show ∀ l, baseVal 𝒞 h ((cellBase 𝒞 h).xl l f) =
      (cartanWeights k C).root l • baseVal 𝒞 h f from fun _ => rfl]
    simp only [← smul_assoc, ← Finset.sum_smul, smul_eq_mul]
    congr 2
    simp only [Weights.root, Finset.smul_sum, smul_eq_C_mul, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum]
    have e : ∀ b, ∑ l, (rootMatrix k C)⁻¹ l a * (cartanWeights k C).entry b l =
        if b = a then 1 else 0 := fun b => by
      rw [← Matrix.one_apply, ← Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
        Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    simp [e]

/-- The projection of the base complex onto the ring of a vertex. -/
def baseProj (hdet : (rootMatrix k C).det ≠ 0) (v : V) :
    Weighted C (cellBase 𝒞 h) →ₗ[MvPolynomial (Fin n) k] 𝒞.CellRing v where
  toFun m := baseVal 𝒞 h ((Weighted.of C (cellBase 𝒞 h)).symm m) v
  map_add' m m' := by rw [map_add, map_add]; rfl
  map_smul' r m := congrFun (weightAct_cellBase 𝒞 h hdet r _) v

/-- The inclusion of the ring of a vertex in the base complex. -/
def baseIncl (hdet : (rootMatrix k C).det ≠ 0) (v : V) :
    𝒞.CellRing v →ₗ[MvPolynomial (Fin n) k] Weighted C (cellBase 𝒞 h) where
  toFun x := Weighted.of C (cellBase 𝒞 h) ((baseVal 𝒞 h).symm (Pi.single v x))
  map_add' x y := by rw [Pi.single_add, map_add, map_add]
  map_smul' r x := by
    rw [RingHom.id_apply, Weighted.smul_of]
    refine congrArg _ ((LinearEquiv.symm_apply_eq _).2 ?_)
    rw [weightAct_cellBase 𝒞 h hdet, LinearEquiv.apply_symm_apply]
    funext w
    by_cases hw : w = v
    · subst hw; simp
    · simp [hw]

theorem baseProj_of (hdet : (rootMatrix k C).det ≠ 0) (v : V) (f : (cellBase 𝒞 h).carrier) :
    baseProj 𝒞 h hdet v (Weighted.of C (cellBase 𝒞 h) f) = baseVal 𝒞 h f v := rfl

theorem mem_cellBase_piece {a b : ℤ} {f : (cellBase 𝒞 h).carrier}
    (hf : Weighted.of C _ f ∈ (cellComplex C (cellBase 𝒞 h)).piece a b) :
    f = 0 ∨ b = 0 ∧ ∀ v, baseVal 𝒞 h f v ∈ cellPiece 𝒞 v (a + 𝒞.depth v) := by
  rw [mem_cellComplex_piece] at hf
  change (f : ∀ v, 𝒞.CellRing v) ∈ (if b = 0 then basePiece 𝒞 a else ⊥) at hf
  by_cases hb : b = 0
  · rw [if_pos hb] at hf
    exact Or.inr ⟨hb, fun v => hf v trivial⟩
  · rw [if_neg hb] at hf
    exact Or.inl hf

include h in
/-- Every vertex is an anchor of level zero of the base complex. -/
theorem anchor_cellBase (hdet : (rootMatrix k C).det ≠ 0) (v : V) :
    CellComplex.Anchor 𝒞 (cellComplex C (cellBase 𝒞 h)) v 0 := by
  refine ⟨-𝒞.depth v, 0, baseIncl 𝒞 h hdet v (𝒞.cellMk v 1), by ring, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← Weighted.of C (cellBase 𝒞 h) |>.apply_symm_apply (baseIncl 𝒞 h hdet v _),
      mem_cellComplex_piece]
    show (Pi.single v (𝒞.cellMk v 1) : ∀ v, 𝒞.CellRing v) ∈
      (if (0 : ℤ) = 0 then basePiece 𝒞 (-𝒞.depth v) else ⊥)
    rw [if_pos rfl]
    intro w _
    by_cases hw : w = v
    · subst hw
      rw [Pi.single_eq_same]
      show _ ∈ cellPiece 𝒞 w (-𝒞.depth w + 𝒞.depth w)
      rw [neg_add_cancel]
      exact ⟨1, one_mem_polyPiece k n, rfl⟩
    · rw [Pi.single_eq_of_ne hw]; exact zero_mem _
  · refine Cells.IsSolution.map (fun p hp => ?_) _
    rw [Cells.smul_cellMk, mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hp
  · exact Cells.Negligible.zero
  · rintro ⟨z, hz, hzs, hzn⟩
    have h1 := hzn (((LinearMap.lsmul (MvPolynomial (Fin n) k) (𝒞.CellRing v))
      (X (𝒞.π v))).comp (baseProj 𝒞 h hdet v))
    have hd : (cellComplex C (cellBase 𝒞 h)).d z = 0 := rfl
    rw [hd, sub_zero] at h1
    have h2 : baseProj 𝒞 h hdet v (baseIncl 𝒞 h hdet v (𝒞.cellMk v 1)) = 𝒞.cellMk v 1 :=
      (baseProj_of 𝒞 h hdet v _).trans
        ((congrFun ((baseVal 𝒞 h).apply_symm_apply _) v).trans (Pi.single_eq_same v _))
    simp only [LinearMap.comp_apply, h2, LinearMap.lsmul_apply, Cells.smul_cellMk, mul_one,
      Cells.cellLin_mk, linCoeff_X, if_true] at h1
    exact one_ne_zero h1

include h in
/-- If the maps that are not negligible between the rings of the vertices have degree at least
the difference of the depths, the base complex has no anchor above level zero. -/
theorem anchor_cellBase_le (hdet : (rootMatrix k C).det ≠ 0)
    (hpos : ∀ v w c (x : 𝒞.CellRing w), x ∈ cellPiece 𝒞 w c → 𝒞.IsSolution v x →
      c + 𝒞.depth v < 𝒞.depth w → 𝒞.Negligible v x) {v : V} {l : ℤ}
    (hA : CellComplex.Anchor 𝒞 (cellComplex C (cellBase 𝒞 h)) v l) : l ≤ 0 := by
  by_contra hl
  obtain ⟨a, b, m, hlev, ⟨hm, hs, -⟩, hnb⟩ := hA
  obtain ⟨f, rfl⟩ := (Weighted.of C _).surjective m
  refine hnb (CellComplex.IsBoundary.of_negligible ?_)
  rcases mem_cellBase_piece 𝒞 h hm with rfl | ⟨rfl, hf⟩
  · rw [map_zero]; exact Cells.Negligible.zero
  have hneg : ∀ w, 𝒞.Negligible v (baseIncl 𝒞 h hdet w (baseVal 𝒞 h f w)) := fun w =>
    Cells.Negligible.map (hpos v w _ _ (hf w) (hs.map (baseProj 𝒞 h hdet w)) (by omega)) _
  have hsum : Weighted.of C _ f =
      ∑ w, baseIncl 𝒞 h hdet w (baseVal 𝒞 h f w) := by
    show _ = ∑ w, Weighted.of C (cellBase 𝒞 h)
      ((baseVal 𝒞 h).symm (Pi.single w (baseVal 𝒞 h f w)))
    rw [← map_sum, ← map_sum, Finset.univ_sum_single, LinearEquiv.symm_apply_apply]
  rw [hsum]
  exact Finset.sum_induction _ _ (fun _ _ => Cells.Negligible.add) Cells.Negligible.zero
    fun w _ => hneg w

end Soergel
