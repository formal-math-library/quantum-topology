/-
The torsion of the spine complex and the gluing Jacobian.
-/
import Canon.Lemmas.SpineCalculus.OneLoop.SpineCells

/-!
# The torsion of the spine complex

For chains chosen with the loops and the cusps, the three determinants of the spine complex are
one, the determinant of the gluing Jacobian times the first pair products, and the product of the
squared brackets of the edges times the incidence determinant of the edges given up, all up to
sign.  So the torsion is the one-loop invariant up to sign when the Jacobian is invertible, and
the Jacobian is invertible when the loops span the homology in degree one.

## Main results

* `SpineCalculus.OneLoop.VertexLift.exists_spine_torsion`: the torsion is the one-loop invariant.
* `SpineCalculus.OneLoop.VertexLift.det_gluingJacobian_ne_zero_of_spanning`: the Jacobian when the
  loops span.
-/

noncomputable section

open Finset Equiv Matrix TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {n : ℕ}

/-- The rows that are kept. -/
abbrev KeptRow (r : Fin n ↪ T.Tet) : Type :=
  {t : T.Tet // t ∉ Set.range r}

open Classical in
/-- The rows given up and those kept. -/
def rowSplit (r : Fin n ↪ T.Tet) : Fin n ⊕ KeptRow r ≃ T.Tet :=
  (Equiv.sumCongr (Equiv.ofInjective r r.injective) (Equiv.refl _)).trans (Equiv.sumCompl _)

open Classical in
/-- A product over the rows by the parts. -/
theorem prod_rowSplit {A : Type*} [CommMonoid A] (r : Fin n ↪ T.Tet) (F : T.Tet → A) :
    ∏ t, F t = (∏ i, F (r i)) * ∏ t : KeptRow r, F t.1 := by
  rw [← (rowSplit r).prod_comp F, Fintype.prod_sum_type]
  rfl

open Classical in
/-- The determinant of a matrix whose kept rows are those of the identity. -/
theorem det_of_kept_rows (r : Fin n ↪ T.Tet) (B : Matrix T.Tet T.Tet ℂ)
    (hB : ∀ t, t ∉ Set.range r → ∀ u, B t u = if u = t then 1 else 0) :
    B.det = (Matrix.of fun i j => B (r i) (r j)).det := by
  rw [← det_submatrix_equiv_self (rowSplit r) B]
  have h : B.submatrix (rowSplit r) (rowSplit r) = fromBlocks
      (Matrix.of fun i j => B (r i) (r j))
      (Matrix.of fun i (t : KeptRow r) => B (r i) t.1) 0 1 := by
    ext i j
    rcases i with i | t <;> rcases j with j | u
    · rfl
    · rfl
    · simp [rowSplit, hB t.1 t.2, show r j ≠ t.1 from fun e => t.2 ⟨j, e⟩]
    · simp [rowSplit, hB t.1 t.2, one_apply, Subtype.ext_iff, eq_comm]
  rw [h, det_fromBlocks_zero₂₁, det_one, mul_one]

/-- The vectors in the degrees two: discs at the other ends and the axes. -/
abbrev TopIndex (v₀ : T.Cusp → T.CuspVertex) : Type :=
  OtherVertex v₀ ⊕ T.Tet

open Classical in
/-- The chosen ends and the others. -/
theorem bijective_endSplit {v₀ : T.Cusp → T.CuspVertex}
    (hv₀ : ∀ k, CuspVertex.cusp T (v₀ k) = k) (c : Fin n ≃ T.Cusp) :
    Function.Bijective (Sum.elim (fun i => v₀ (c i)) Subtype.val :
      Fin n ⊕ OtherVertex v₀ → T.CuspVertex) := by
  constructor
  · refine Function.Injective.sumElim (fun i j e => c.injective ?_) Subtype.val_injective
      fun i v e => v.2 ?_
    · simpa [hv₀] using congrArg (CuspVertex.cusp T) e
    · rw [← e, hv₀]
  · intro v
    by_cases hv : v = v₀ (CuspVertex.cusp T v)
    · exact ⟨Sum.inl (c.symm (CuspVertex.cusp T v)), by simpa using hv.symm⟩
    · exact ⟨Sum.inr ⟨v, hv⟩, rfl⟩

namespace VertexLift

variable (V : VertexLift T)

open Classical in
/-- The cycles and the other chains in degree two. -/
def topCycles (c : Fin n ≃ T.Cusp) (i : Fin n) : T.Edge × Fin 3 → ℂ :=
  V.vertexVec fun v => if CuspVertex.cusp T v = c i then 1 else 0

open Classical in
/-- The chains with boundaries in degree two. -/
def topChains (e : T.Tet ≃ T.Edge) (c : Fin n ≃ T.Cusp) (r : Fin n ↪ T.Tet)
    (v₀ : T.Cusp → T.CuspVertex) : TopIndex v₀ → T.Edge × Fin 3 → ℂ :=
  Sum.elim (fun v => V.vertexVec (Pi.single v.1 1)) (V.axisFamily e c r)

variable {V}

open Classical in
/-- **The determinant in degree two.** -/
theorem frameDet_top_sq (h : T.IsOrientedIdeal) (e : T.Tet ≃ T.Edge) (c : Fin n ≃ T.Cusp)
    (r : Fin n ↪ T.Tet) {v₀ : T.Cusp → T.CuspVertex}
    (hv₀ : ∀ k, CuspVertex.cusp T (v₀ k) = k) (σ : T.Edge × Fin 3 ≃ Fin n ⊕ TopIndex v₀) :
    frameDet σ (Sum.elim (V.topCycles c) (V.topChains e c r v₀)) ^ 2 =
      (Matrix.of fun i j => (T.cuspIncidence (c j) (e (r i)) : ℂ)).det ^ 2 *
        (∏ d, V.edgeBracket d ^ 2) ^ 2 := by
  let U : Matrix T.CuspVertex T.CuspVertex ℂ := Matrix.of fun w v =>
    if v = v₀ (CuspVertex.cusp T v) then if CuspVertex.cusp T w = CuspVertex.cusp T v then 1 else 0
    else if w = v then 1 else 0
  let Bc : Matrix T.Tet T.Tet ℂ := Matrix.of fun u t =>
    Function.extend r (fun i => (T.cuspIncidence (c i) (e u) : ℂ))
      (fun t => if u = t then 1 else 0) t
  let A : Matrix (T.CuspVertex ⊕ T.Tet) (T.CuspVertex ⊕ T.Tet) ℂ := fromBlocks U 0 0 Bc
  let ψ : Fin n ⊕ OtherVertex v₀ ≃ T.CuspVertex := Equiv.ofBijective _ (bijective_endSplit hv₀ c)
  let φ : Fin n ⊕ TopIndex v₀ ≃ T.CuspVertex ⊕ T.Tet :=
    (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr ψ (Equiv.refl _))
  have hU : U.det = 1 := by
    rw [← det_submatrix_equiv_self ψ U]
    have hb : U.submatrix ψ ψ = fromBlocks 1 0
        (Matrix.of fun (w : OtherVertex v₀) i =>
          if CuspVertex.cusp T w.1 = c i then 1 else 0) 1 := by
      ext x y
      rcases x with i | w <;> rcases y with j | v
      · simp [U, ψ, hv₀, one_apply, c.injective.eq_iff]
      · have hne : v₀ (c i) ≠ v.1 := fun e => v.2 (by rw [← e, hv₀])
        simp [U, ψ, v.2, hne]
      · simp [U, ψ, hv₀]
      · simp [U, ψ, v.2, one_apply, Subtype.ext_iff]
    rw [hb, det_fromBlocks_zero₁₂, det_one, det_one, one_mul]
  have hB : Bc.det = (Matrix.of fun i j => (T.cuspIncidence (c j) (e (r i)) : ℂ)).det := by
    rw [← det_transpose Bc, det_of_kept_rows r _ fun t ht u => by
      simp [Bc, Function.extend_apply' _ _ _ ht, eq_comm], ← det_transpose]
    congr 1
    ext i j
    simp [Bc, r.injective.extend_apply]
  have hfam : Sum.elim (V.topCycles c) (V.topChains e c r v₀) =
      fun x => (fun y => ∑ w, A w y • V.edgeFrames e w) (φ x) := by
    funext x
    rcases x with i | v | t
    · simp [A, φ, ψ, U, topCycles, edgeFrames, Fintype.sum_sum_type, hv₀, ite_smul,
        indicator_cusp_eq_sum, map_sum, sum_filter, apply_ite V.vertexVec]
    · simp [A, φ, ψ, U, topChains, edgeFrames, Fintype.sum_sum_type, v.2, ite_smul]
    · by_cases ht : t ∈ Set.range r
      · obtain ⟨i, rfl⟩ := ht
        simp only [φ, topChains, axisFamily, Sum.elim_inr, r.injective.extend_apply]
        rw [← e.sum_comp fun d => (T.cuspIncidence (c i) d : ℂ) • V.axisChain d]
        simp [A, Bc, edgeFrames, Fintype.sum_sum_type, r.injective.extend_apply]
      · simp [A, φ, Bc, topChains, axisFamily, edgeFrames, Fintype.sum_sum_type,
          Function.extend_apply' _ _ _ ht, ite_smul]
  rw [hfam, frameDet_comp_sq (frameListing h e) σ φ fun y => ∑ w, A w y • V.edgeFrames e w,
    frameDet_combination (frameListing h e) (V.edgeFrames e) A, V.frameDet_edgeFrames,
    det_fromBlocks_zero₁₂, hU, hB, one_mul, mul_pow, mul_comm]

variable {z : T.Tet → ℂ} {e : T.Tet ≃ T.Edge} {c : Fin n ≃ T.Cusp} {r : Fin n ↪ T.Tet}
  {L : Fin n → T.CuspLoop}

variable (V) (e c r L) in
/-- The chains of segments in the middle degree. -/
def middleChains (v₀ : T.Cusp → T.CuspVertex) (x : T.Tet × Fin 3 → FaceCorner T → ℂ) :
    (TopIndex v₀ ⊕ Fin n) ⊕ T.Tet × Fin 3 → FaceCorner T → ℂ :=
  Sum.elim (Sum.elim (Sum.elim (fun v => cuspCircle T ℂ v.1) (V.axisBounds e c r))
    fun i => loopCrossings T ℂ (L i)) x

open Classical in
/-- **The determinant of the boundaries.** -/
theorem frameDet_boundaries_sq (h : T.IsOrientedIdeal) (hV : V.HasShape z)
    (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    (hL : ∀ i, T.cuspAt ((L i).step 0).1 (((L i).step 0).2 0) = c i)
    (hτ : ∀ i, V.translation (L i) ≠ 0) {p : T.Cusp → T.Tet × Fin 4}
    (hp : ∀ k, T.cuspAt (p k).1 (p k).2 = k) (x : T.Tet × Fin 3 → FaceCorner T → ℂ)
    (hx : ∀ q, cornerBoundary T ℂ (x q) = V.pointLift e c r L z q)
    (σ : T.Tet × Fin 4 ≃ (KeptRow r ⊕ T.Tet × Fin 3) ⊕ T.Cusp) :
    frameDet σ (boundaryFamily p
        (Sum.elim (fun t : KeptRow r => -V.edgeChain (edgeVertex (e t.1))) x)) ^ 2 =
      (∏ t, ((V.pairProd t 1 * V.pairProd t 2) ^ 2)⁻¹) *
        ((∏ i, (V.translation (L i))⁻¹ ^ 2) * (gluingJacobian T e r L z).det ^ 2) := by
  let ε : (T.Tet × Fin 4 → ℂ) →ₗ[ℂ] T.Cusp → ℂ := LinearMap.pi fun k => cuspTotal k
  let w : KeptRow r ⊕ T.Tet × Fin 3 → T.Tet × Fin 4 → ℂ := fun y =>
    cornerBoundary T ℂ (Sum.elim (fun t : KeptRow r => -V.edgeChain (edgeVertex (e t.1))) x y)
  let d : T.Tet → ℂ := Function.extend r (fun i => (V.translation (L i))⁻¹) fun _ => -1
  let J' : Matrix T.Tet T.Tet ℂ := diagonal d * gluingJacobian T e r L z
  let P' : T.Cusp → T.Tet × Fin 4 → ℂ := fun k =>
    ∑ u, J' (r (c.symm k)) u • place u (V.relation u)
  have hw : ∀ y, ε (w y) = 0 := fun y => funext fun k => cuspTotal_cornerBoundary k _
  have hP : ∀ k, ε (Pi.single (p k) 1) = Pi.single k 1 := fun k => funext fun l => by
    simp [ε, cuspTotal_single, hp, Pi.single_apply, eq_comm]
  have hP' : ∀ k, ε (P' k) = Pi.single k 1 := fun k => funext fun l => by
    obtain ⟨i, rfl⟩ := c.surjective k
    obtain ⟨j, rfl⟩ := c.surjective l
    simp only [ε, P', J', LinearMap.pi_apply, map_sum, map_smul, smul_eq_mul, diagonal_mul,
      Equiv.symm_apply_apply, mul_assoc, ← mul_sum,
      sum_gluingJacobian_mul_cuspTotal h hV hz e r hL, r.injective.eq_iff]
    by_cases hij : i = j
    · subst hij
      simp [d, r.injective.extend_apply, hτ i]
    · simp [hij, c.injective.eq_iff, Ne.symm hij]
  have hwt : ∀ t : KeptRow r, w (Sum.inl t) = ∑ u, J' t.1 u • place u (V.relation u) := fun t => by
    simp only [w, Sum.elim_inl, map_neg, cornerBoundary_edgeChain h hV hz, edge_edgeVertex, J',
      diagonal_mul, d, Function.extend_apply' _ _ _ t.2, ← sum_neg_distrib,
      gluingJacobian_apply_of_notMem e L z t.2]
    exact sum_congr rfl fun u _ => by rw [neg_one_mul, neg_smul]
  let A : Matrix (T.Tet ⊕ T.Tet × Fin 3) (T.Tet ⊕ T.Tet × Fin 3) ℂ :=
    fromBlocks J'ᵀ (Matrix.of fun u q => -V.correction e c r L z q u) 0 1
  let φ : (KeptRow r ⊕ T.Tet × Fin 3) ⊕ T.Cusp ≃ T.Tet ⊕ T.Tet × Fin 3 :=
    ((Equiv.sumCongr (Equiv.sumComm _ _) c.symm).trans (Equiv.sumAssoc _ _ _)).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCongr ((Equiv.sumComm _ _).trans (rowSplit r))
        (Equiv.refl _)))
  have hfam : Sum.elim w P' = fun y => (fun y' => ∑ m, A m y' • V.pointBasis m) (φ y) := by
    funext y
    rcases y with (t | q) | k
    · simp [A, φ, rowSplit, hwt t, pointBasis, Fintype.sum_sum_type]
    · simp [A, φ, w, hx, pointLift, pointBasis, Fintype.sum_sum_type, one_apply, ite_smul,
        sub_eq_add_neg, add_comm]
    · simp [A, φ, rowSplit, P', pointBasis, Fintype.sum_sum_type]
  have hd : (∏ t, d t) ^ 2 = ∏ i, (V.translation (L i))⁻¹ ^ 2 := by
    rw [prod_rowSplit r, mul_pow, ← prod_pow, ← prod_pow]
    simp only [d, r.injective.extend_apply]
    rw [prod_eq_one (f := fun t : KeptRow r => _ ^ 2) fun t _ => by
      rw [Function.extend_apply' _ _ _ t.2]; norm_num, mul_one]
  rw [show boundaryFamily p (Sum.elim (fun t : KeptRow r => -V.edgeChain (edgeVertex (e t.1))) x) =
      Sum.elim w fun k => Pi.single (p k) 1 by funext y; rcases y with y | k <;> rfl,
    ← frameDet_sum_elim_congr hw hP hP', hfam,
    frameDet_comp_sq (σ.trans φ) σ φ fun y' => ∑ m, A m y' • V.pointBasis m,
    frameDet_combination, mul_pow, V.frameDet_relations, det_fromBlocks_zero₂₁, det_transpose,
    det_one, mul_one, det_mul, det_diagonal, mul_pow, hd]

open Classical in
/-- **The determinant in degree one.** -/
theorem frameDet_middleChains_sq (hT : T.IsTorusCusped) (hV : V.HasShape z)
    (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    (hL : ∀ i, T.cuspAt ((L i).step 0).1 (((L i).step 0).2 0) = c i)
    (hτ : ∀ i, V.translation (L i) ≠ 0) {v₀ : T.Cusp → T.CuspVertex}
    (hv₀ : ∀ k, CuspVertex.cusp T (v₀ k) = k) (x : T.Tet × Fin 3 → FaceCorner T → ℂ)
    (hx : ∀ q, cornerBoundary T ℂ (x q) = V.pointLift e c r L z q)
    (σ : FaceCorner T ≃ (TopIndex v₀ ⊕ Fin n) ⊕ T.Tet × Fin 3) :
    frameDet σ (V.middleChains e c r L v₀ x) ^ 2 =
      (∏ t, ((V.pairProd t 1 * V.pairProd t 2) ^ 2)⁻¹) * (gluingJacobian T e r L z).det ^ 2 := by
  choose p hp using fun k : T.Cusp => Quot.exists_rep k
  let x' : KeptRow r ⊕ T.Tet × Fin 3 → FaceCorner T → ℂ :=
    Sum.elim (fun t : KeptRow r => -V.edgeChain (edgeVertex (e t.1))) x
  let ψ : (OtherVertex v₀ ⊕ (T.Cusp ⊕ T.Cusp)) ⊕ (KeptRow r ⊕ T.Tet × Fin 3) →
      (TopIndex v₀ ⊕ Fin n) ⊕ T.Tet × Fin 3 :=
    Sum.elim
      (Sum.elim (fun v => Sum.inl (Sum.inl (Sum.inl v)))
        (Sum.elim (fun k => Sum.inl (Sum.inr (c.symm k)))
          fun k => Sum.inl (Sum.inl (Sum.inr (r (c.symm k))))))
      (Sum.elim (fun t => Sum.inl (Sum.inl (Sum.inr t.1))) Sum.inr)
  have hψ : Function.Bijective ψ := by
    constructor
    · have hne : ∀ k (t : KeptRow r), r (c.symm k) ≠ t.1 := fun k t e => t.2 ⟨_, e⟩
      rintro ((v | k | k) | t | q) ((v' | k' | k') | t' | q') <;>
        simp [ψ, hne, fun k t => (hne k t).symm, Subtype.ext_iff]
    · rintro (((v | t) | i) | q)
      · exact ⟨Sum.inl (Sum.inl v), rfl⟩
      · by_cases ht : t ∈ Set.range r
        · obtain ⟨i, rfl⟩ := ht
          exact ⟨Sum.inl (Sum.inr (Sum.inr (c i))), by simp [ψ]⟩
        · exact ⟨Sum.inr (Sum.inl ⟨t, ht⟩), rfl⟩
      · exact ⟨Sum.inl (Sum.inr (Sum.inl (c i))), by simp [ψ]⟩
      · exact ⟨Sum.inr (Sum.inr q), rfl⟩
  let Ψ := Equiv.ofBijective ψ hψ
  let c₁ : T.Cusp → FaceCorner T → ℂ := fun k => loopCrossings T ℂ (L (c.symm k))
  have hfam : chainFamily v₀ c₁ (fun k => V.translationChain k) x' =
      fun y => V.middleChains e c r L v₀ x (Ψ y) := by
    funext y
    rcases y with (v | k | k) | t | q <;>
      simp [Ψ, ψ, chainFamily, middleChains, axisBounds, x', c₁, r.injective.extend_apply]
    rw [Function.extend_apply' _ _ _ t.2]
  let e₁ : (OtherVertex v₀ ⊕ (T.Cusp ⊕ T.Cusp)) ⊕ (KeptRow r ⊕ T.Tet × Fin 3) ≃ FaceCorner T :=
    Ψ.trans σ.symm
  let e₀ : (KeptRow r ⊕ T.Tet × Fin 3) ⊕ T.Cusp ≃ T.Tet × Fin 4 :=
    (((Equiv.sumCongr (Equiv.sumComm _ _) c.symm).trans (Equiv.sumAssoc _ _ _)).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCongr ((Equiv.sumComm _ _).trans (rowSplit r))
        (Equiv.refl _)))).trans
      { toFun := Sum.elim (fun t => (t, 0)) fun q => (q.1, q.2.succ)
        invFun := fun q => Fin.cases (Sum.inl q.1) (fun j => Sum.inr (q.1, j)) q.2
        left_inv := fun y => by rcases y with t | q <;> simp
        right_inv := fun q => by
          obtain ⟨t, a⟩ := q
          cases a using Fin.cases <;> simp }
  obtain ⟨ε, hε, hdet⟩ := exists_sign_det_chainFamily hT hv₀ hp e₁ e₀
  have hsupp : ∀ k y, cornerCusp y ≠ k → c₁ k y = 0 := fun k y hy => by
    simp only [c₁, loopCrossings, Finset.sum_apply]
    refine sum_eq_zero fun i _ => ?_
    have hk := (cuspAt_step (L (c.symm k)) i).trans
      ((hL (c.symm k)).trans (c.apply_symm_apply k))
    rw [crossOut_apply, sideDelta]
    simp only [Prod.mk.injEq]
    rw [if_neg fun e => hy (by rw [← hk, e.1, e.2.1]; rfl),
      if_neg fun e => hy (by rw [← hk, e.1, e.2.1]; exact (cuspAt_perm y.2).symm)]
    simp
  have hd := hdet c₁ (fun k => V.translationChain k) x'
    (fun k => ⟨cornerBoundary_loopCrossings _, hsupp k⟩)
    fun k => ⟨V.cornerBoundary_translationChain hT.1 k,
      fun y hy => V.translationChain_eq_zero_of_cusp hy⟩
  have hprod : ∏ k, chainPairing (c₁ k) (V.translationChain k) / 2 =
      ∏ i, V.translation (L i) := by
    rw [← c.symm.prod_comp fun i => V.translation (L i)]
    refine prod_congr rfl fun k _ => ?_
    rw [V.chainPairing_loopCrossings_translationChain hT.1, hL, c.apply_symm_apply, if_pos rfl]
    ring
  have hsq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hT' : ∀ {κ : Type _} {ι : Type _} [Fintype ι] [DecidableEq ι] (g : ι ≃ κ) (w : κ → ι → ℂ),
      (Matrix.of fun i => w (g i)).det = frameDet g w := fun g w => (det_transpose _).symm
  rw [← frameDet_comp_sq σ e₁.symm Ψ (V.middleChains e c r L v₀ x), ← hfam, ← hT', hd, hT',
    hprod, mul_pow, mul_pow, hsq, one_mul,
    frameDet_boundaries_sq hT.1 hV hz hL hτ hp x hx, ← prod_pow]
  rw [show ∏ i, (V.translation (L i))⁻¹ ^ 2 = (∏ i, V.translation (L i) ^ 2)⁻¹ by
    simp [inv_pow]]
  have hne : ∏ i, V.translation (L i) ^ 2 ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => pow_ne_zero 2 (hτ i)
  field_simp

open Classical in
/-- The square of the one-loop invariant by the pair products. -/
theorem oneLoopInvariant_sq (hV : V.HasShape z) (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    {f : T.Tet → Fin 3 → ℤ} (hf : ∀ t, ∑ j, f t j = 1) :
    T.oneLoopInvariant e r L z f ^ 2 = (gluingJacobian T e r L z).det ^ 2 / 4 *
      ∏ t, V.pairProd t 0 ^ 2 / ∏ j, (V.pairProd t j ^ 2) ^ f t j := by
  rw [oneLoopInvariant_eq_det_gluingJacobian T e r L hz f, div_pow, mul_pow, mul_pow,
    flatteningMonomial, ← prod_pow, ← prod_pow, mul_assoc, ← prod_mul_distrib]
  have hfac : ∀ t, (1 - 1 / z t) ^ 2 * (z t ^ f t 2 * (1 - 1 / z t) ^ (-f t 0)) ^ 2 =
      V.pairProd t 0 ^ 2 / ∏ j, (V.pairProd t j ^ 2) ^ f t j := fun t => by
    have h1 : (1 : ℂ) - z t ≠ 0 := sub_ne_zero.2 (hz t).2.symm
    have h0 := (hz t).1
    have hp := V.pairProd_ne_zero t 0
    set K := ((1 - z t) / V.pairProd t 0) ^ 2 with hK
    have hK0 : K ≠ 0 := pow_ne_zero 2 (div_ne_zero h1 hp)
    have hside : ∀ j, sideVector (z t) j ^ 2 = V.pairProd t j ^ 2 * K := fun j => by
      rw [hK, ← mul_pow]
      congr 1
      field_simp
      linear_combination -hV t j
    rw [monomial_sq_eq_prod (hz t), hf, zpow_one]
    simp only [hside, mul_zpow, prod_mul_distrib, zpow_neg, prod_inv_distrib]
    rw [← zpow_sum_eq_prod hK0, hf, zpow_one, hK]
    have hq : ∏ j, (V.pairProd t j ^ 2) ^ f t j ≠ 0 := prod_ne_zero_iff.2 fun j _ =>
      zpow_ne_zero _ (pow_ne_zero 2 (V.pairProd_ne_zero t j))
    field_simp
    ring
  rw [prod_congr rfl fun t _ => hfac t]
  ring

open Classical in
/-- The three determinants of the chosen chains. -/
theorem exists_spine_chains (hT : T.IsTorusCusped) (hV : V.HasShape z)
    (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    (hL : ∀ i, T.cuspAt ((L i).step 0).1 (((L i).step 0).2 0) = c i)
    (hτ : ∀ i, V.translation (L i) ≠ 0) (hδ : (Matrix.of fun i j =>
        (T.cuspIncidence (c j) (e (r i)) : ℤ)).det = 2 ∨
      (Matrix.of fun i j => (T.cuspIncidence (c j) (e (r i)) : ℤ)).det = -2) :
    ∃ (P : Type) (_ : Fintype P) (σ₂ : SpineIndex T 2 ≃ Fin n ⊕ P)
      (σ₁ : SpineIndex T 1 ≃ (P ⊕ Fin n) ⊕ SpineIndex T 0) (b₂ : P → SpineIndex T 2 → ℂ)
      (b₁ : SpineIndex T 0 → SpineIndex T 1 → ℂ),
      (∀ i, V.spineMatrix 1 *ᵥ V.topCycles c i = 0) ∧
      (∀ i, V.spineMatrix 0 *ᵥ V.faceVec (loopCrossings T ℂ (L i)) = 0) ∧
      frameDet (Equiv.refl (SpineIndex T 0)) (fun q => V.spineMatrix 0 *ᵥ b₁ q) = 1 ∧
      frameDet σ₂ (Sum.elim (V.topCycles c) b₂) ^ 2 = 4 * (∏ d, V.edgeBracket d ^ 2) ^ 2 ∧
      frameDet σ₁ (middleFamily V.spineMatrix b₂
          (fun i => V.faceVec (loopCrossings T ℂ (L i))) b₁) ^ 2 =
        (∏ t, V.pairProd t 0 ^ 2) * (gluingJacobian T e r L z).det ^ 2 := by
  have hsurj : ∀ k : T.Cusp, ∃ v, CuspVertex.cusp T v = k := fun k => by
    obtain ⟨⟨t, a⟩, rfl⟩ := Quot.exists_rep k
    obtain ⟨b, hb⟩ := exists_ne a
    exact ⟨T.vertexAt ⟨(t, a, b), hb.symm⟩, rfl⟩
  choose v₀ hv₀ using hsurj
  choose p hp using fun k : T.Cusp => Quot.exists_rep k
  have hx : ∀ q, ∃ x, cornerBoundary T ℂ x = V.pointLift e c r L z q := fun q => by
    obtain ⟨x, a, hxa⟩ := exists_eq_cornerBoundary_add hp (V.pointLift e c r L z q)
    have ha : a = 0 := funext fun k => by
      have := cuspTotal_pointLift (V := V) hT.1 hV hz e r hL hτ q k
      rw [hxa, map_add, cuspTotal_cornerBoundary, map_sum] at this
      simpa [map_smul, cuspTotal_single, show ∀ l, T.cuspAt (p l).1 (p l).2 = l from hp] using this
    exact ⟨x, by rw [hxa, ha]; simp⟩
  choose x hx using hx
  let σ₂ : T.Edge × Fin 3 ≃ Fin n ⊕ TopIndex v₀ := (frameListing hT.1 e).trans
    ((Equiv.sumCongr (Equiv.ofBijective _ (bijective_endSplit hv₀ c)).symm (Equiv.refl _)).trans
      (Equiv.sumAssoc _ _ _))
  have hcard : Fintype.card (FaceCorner T) =
      Fintype.card ((TopIndex v₀ ⊕ Fin n) ⊕ T.Tet × Fin 3) := by
    have h1 := card_segmentFamily hT hv₀ (n := 4 * Fintype.card T.Tet - n) (by
      have := Fintype.card_congr (rowSplit r)
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod] at this ⊢
      rw [← Fintype.card_congr c, Fintype.card_fin]
      omega)
    have h2 := Fintype.card_congr (rowSplit r)
    rw [← h1]
    simp only [TopIndex, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod] at h2 ⊢
    rw [← Fintype.card_congr c, Fintype.card_fin]
    omega
  let σ := Fintype.equivOfCardEq hcard
  refine ⟨TopIndex v₀, inferInstance, σ₂, cornerListing.trans σ, V.topChains e c r v₀,
    fun q => V.faceVec (x q), fun i => edgeBoundary_mulVec_vertexVec_cusp hT.1 (c i),
    fun i => ?_, ?_, ?_, ?_⟩
  · show V.faceBoundary *ᵥ _ = 0
    rw [faceBoundary_mulVec_faceVec, cornerBoundary_loopCrossings, map_zero]
  · rw [frameDet]
    refine (congrArg Matrix.det ?_).trans det_one
    ext i j
    show (V.faceBoundary *ᵥ V.faceVec (x j)) i = _
    rw [faceBoundary_mulVec_faceVec]
    erw [hx, cornerVec_pointLift]
    rw [one_apply]
    refine (Pi.single_apply (M := ℂ) _ _ _).trans ?_
    congr
  · have h4 : (Matrix.of fun i j => (T.cuspIncidence (c j) (e (r i)) : ℂ)).det ^ 2 = 4 := by
      have : (Matrix.of fun i j => (T.cuspIncidence (c j) (e (r i)) : ℂ)).det =
          (((Matrix.of fun i j => (T.cuspIncidence (c j) (e (r i)) : ℤ)).det : ℤ) : ℂ) := by
        rw [Int.cast_det]
        congr 1
      rw [this]
      rcases hδ with h | h <;> rw [h] <;> norm_num
    rw [← h4]
    convert frameDet_top_sq (V := V) hT.1 e c r hv₀ σ₂ using 3
    congr 1
  · have hmid : middleFamily V.spineMatrix (V.topChains e c r v₀)
        (fun i => V.faceVec (loopCrossings T ℂ (L i))) (fun q => V.faceVec (x q)) =
        fun y => V.faceVec (V.middleChains e c r L v₀ x y) := by
      funext y
      rcases y with ((v | t) | i) | q
      · exact edgeBoundary_mulVec_vertexVec_single hT.1 v.1
      · exact edgeBoundary_mulVec_axisFamily hT.1 e c r t
      · rfl
      · rfl
    have hP : ∀ t, V.pairTriple t ^ 2 * ((V.pairProd t 1 * V.pairProd t 2) ^ 2)⁻¹ =
        V.pairProd t 0 ^ 2 := fun t => by
      have := V.pairProd_ne_zero t 1
      have := V.pairProd_ne_zero t 2
      simp only [pairTriple, Fin.prod_univ_three]
      field_simp
    refine Eq.trans (congrArg (fun w => frameDet _ w ^ 2) hmid) ?_
    have hmap :
        frameDet (cornerListing.trans σ) (fun y => V.faceVec (V.middleChains e c r L v₀ x y))
        = frameDet cornerListing (fun i => V.faceVec (Pi.single i 1)) *
          frameDet σ (V.middleChains e c r L v₀ x) := frameDet_map V.faceVec cornerListing σ _
    have : _ ^ 2 = _ ^ 2 := congrArg (· ^ 2) hmap
    rw [mul_pow, V.frameDet_faceVec_sq hT.1, frameDet_middleChains_sq hT hV hz hL hτ hv₀ x hx,
      ← mul_assoc, ← prod_mul_distrib, prod_congr rfl fun t _ => hP t] at this
    convert this using 3
    congr 1

open Classical in
/-- **The torsion of the spine complex**: if the gluing Jacobian is invertible, the discs of the
cusps and the loops give bases of the homology, in which the torsion is the one-loop invariant up
to sign. -/
theorem exists_spine_torsion (hT : T.IsTorusCusped) (hV : V.HasShape z)
    (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    (hL : ∀ i, T.cuspAt ((L i).step 0).1 (((L i).step 0).2 0) = c i)
    (hτ : ∀ i, V.translation (L i) ≠ 0) (hδ : (Matrix.of fun i j =>
        (T.cuspIncidence (c j) (e (r i)) : ℤ)).det = 2 ∨
      (Matrix.of fun i j => (T.cuspIncidence (c j) (e (r i)) : ℤ)).det = -2)
    {f : T.Tet → Fin 3 → ℤ} (hf : ∀ t, ∑ j, f t j = 1)
    (hfe : ∀ d, ∑ t, ∑ j, (T.edgeCount d t j : ℤ) * f t j = 2)
    (hJ : (gluingJacobian T e r L z).det ≠ 0) {N : ℕ → ℕ}
    (E : ∀ k, SpineIndex T k ≃ Fin (N k)) :
    ∃ (h : ∀ k, Module.Basis (Fin (if k = 1 ∨ k = 2 then n else 0)) ℂ
        ((V.spineComplex hT.1).homology k))
      (y₁ : Fin n → (V.spineComplex hT.1).cycles 1) (y₂ : Fin n → (V.spineComplex hT.1).cycles 2),
      (∀ i, ((V.spineComplex hT.1).iCycles 1).hom (y₁ i) = V.faceVec (loopCrossings T ℂ (L i)) ∧
        ((V.spineComplex hT.1).homologyπ 1).hom (y₁ i) = h 1 (Fin.cast (by simp) i) ∧
        ((V.spineComplex hT.1).iCycles 2).hom (y₂ i) = V.topCycles c i ∧
        ((V.spineComplex hT.1).homologyπ 2).hom (y₂ i) = h 2 (Fin.cast (by simp) i)) ∧
      (Torsion.torsion (V.spineComplex hT.1)
          (Torsion.matrixBasis V.spineMatrix (V.spineMatrix_mul hT.1) E) h =
          T.oneLoopInvariant e r L z f ∨
        Torsion.torsion (V.spineComplex hT.1)
          (Torsion.matrixBasis V.spineMatrix (V.spineMatrix_mul hT.1) E) h =
          -T.oneLoopInvariant e r L z f) := by
  obtain ⟨P, _, σ₂, σ₁, b₂, b₁, hz₂, hz₁, hd₀, hd₂, hd₁⟩ := exists_spine_chains hT hV hz hL hτ hδ
  have hD : ∏ d, V.edgeBracket d ^ 2 ≠ 0 :=
    prod_ne_zero_iff.2 fun d _ => pow_ne_zero 2 (V.edgeBracket_ne_zero d)
  have hC : ∏ t, V.pairProd t 0 ^ 2 ≠ 0 :=
    prod_ne_zero_iff.2 fun t _ => pow_ne_zero 2 (V.pairProd_ne_zero t 0)
  have n₂ : frameDet σ₂ (Sum.elim (V.topCycles c) b₂) ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero, eq_comm] at hd₂
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hD) hd₂
  have n₁ : frameDet σ₁ (middleFamily V.spineMatrix b₂
      (fun i => V.faceVec (loopCrossings T ℂ (L i))) b₁) ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero, eq_comm] at hd₁
    exact mul_ne_zero hC (pow_ne_zero 2 hJ) hd₁
  obtain ⟨h, y₁, y₂, hy, htor⟩ := exists_homology_basis_and_torsion V.spineMatrix
    (V.spineMatrix_mul hT.1) E σ₂ σ₁ (Equiv.refl _) (V.topCycles c) b₂
    (fun i => V.faceVec (loopCrossings T ℂ (L i))) b₁
    (fun i => inferInstanceAs (IsEmpty Empty)) hz₂ hz₁ n₂ n₁ (by rw [hd₀]; exact one_ne_zero)
  refine ⟨h, y₁, y₂, hy, sq_eq_sq_iff_eq_or_eq_neg.1 ?_⟩
  have hsq : ∀ {τ a : ℂ}, (τ = a ∨ τ = -a) → τ ^ 2 = a ^ 2 := fun h => by
    rcases h with rfl | rfl <;> simp
  refine (hsq htor).trans ?_
  rw [hd₀, one_mul, div_pow, hd₁, hd₂, oneLoopInvariant_sq hV hz hf,
    V.prod_edgeBracket_sq f hfe, prod_div_distrib]
  ring

open Classical in
/-- **The Jacobian when the loops span**: if every cycle of degree one is a combination of the
loops up to a boundary, the gluing Jacobian is invertible and the one-loop invariant of every
choice of integers does not vanish. -/
theorem det_gluingJacobian_ne_zero_of_spanning (hT : T.IsTorusCusped) (hV : V.HasShape z)
    (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    (hL : ∀ i, T.cuspAt ((L i).step 0).1 (((L i).step 0).2 0) = c i)
    (hτ : ∀ i, V.translation (L i) ≠ 0) (hδ : (Matrix.of fun i j =>
        (T.cuspIncidence (c j) (e (r i)) : ℤ)).det = 2 ∨
      (Matrix.of fun i j => (T.cuspIncidence (c j) (e (r i)) : ℤ)).det = -2)
    (hspan : ∀ v, V.faceBoundary *ᵥ v = 0 → ∃ (g : Fin n → ℂ) (w : T.Edge × Fin 3 → ℂ),
      v = ∑ i, g i • V.faceVec (loopCrossings T ℂ (L i)) + V.edgeBoundary *ᵥ w) :
    (gluingJacobian T e r L z).det ≠ 0 ∧ ∀ f, T.oneLoopInvariant e r L z f ≠ 0 := by
  obtain ⟨P, _, σ₂, σ₁, b₂, b₁, hz₂, -, hd₀, hd₂, hd₁⟩ := exists_spine_chains hT hV hz hL hτ hδ
  have hD : ∏ d, V.edgeBracket d ^ 2 ≠ 0 :=
    prod_ne_zero_iff.2 fun d _ => pow_ne_zero 2 (V.edgeBracket_ne_zero d)
  have n₂ : frameDet σ₂ (Sum.elim (V.topCycles c) b₂) ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero, eq_comm] at hd₂
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hD) hd₂
  have n₁ := det_ne_zero_of_spanning V.spineMatrix σ₂ σ₁ (Equiv.refl _) (V.topCycles c) b₂
    (fun i => V.faceVec (loopCrossings T ℂ (L i))) b₁ hz₂ n₂ (by rw [hd₀]; exact one_ne_zero) hspan
  have hJ : (gluingJacobian T e r L z).det ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero, mul_zero] at hd₁
    exact n₁ (pow_eq_zero_iff two_ne_zero |>.1 hd₁)
  exact ⟨hJ, oneLoopInvariant_ne_zero_of_det_gluingJacobian T hz hJ⟩

end VertexLift

end SpineCalculus.OneLoop

end
