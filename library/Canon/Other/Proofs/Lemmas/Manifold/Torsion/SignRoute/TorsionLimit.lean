import Canon.Other.Proofs.Lemmas.Manifold.Torsion.BlockSwap
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FaceComplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LeadingTerm
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.WeightedFaces
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The torsion of a family of complexes near a parameter

A based complex over the functions that are continuous at a point is a family of complexes. Its
torsion near the point has the leading term that lifts of an adapted basis at the point give: if
the complex there is acyclic the torsion is continuous, and if the classes there are paired by
first derivatives its sign is that of the sign-refined torsion times the derivatives.

## Main definitions

* `Canon.continuousAtSubring`: the functions continuous at a point.
* `Canon.BasedChainComplex.expTwist`: the boundary twisted by the exponential of a weight.
* `Canon.BasedChainComplex.weightedMap`: its derivative at zero as a map of chains.

## Main results

* `Canon.BasedChainComplex.eventually_isAcyclic_and_tendsto_torsion`
* `Canon.BasedChainComplex.eventually_torsion_mul_neg_prod_pos`
-/

noncomputable section

open Filter Topology Matrix Finset Module

namespace Canon

variable {X F : Type*} [TopologicalSpace X] [NormedField F]

/-- The functions continuous at a point. -/
def continuousAtSubring (x₀ : X) (F : Type*) [NormedField F] : Subring (X → F) where
  carrier := {f | ContinuousAt f x₀}
  mul_mem' := ContinuousAt.mul
  one_mem' := continuousAt_const
  add_mem' := ContinuousAt.add
  zero_mem' := continuousAt_const
  neg_mem' := ContinuousAt.neg

namespace continuousAtSubring

/-- The value at a point. -/
def eval (x₀ x : X) : continuousAtSubring x₀ F →+* F :=
  (Pi.evalRingHom (fun _ => F) x).comp (continuousAtSubring x₀ F).subtype

/-- A constant function. -/
def const (x₀ : X) (v : F) : continuousAtSubring x₀ F :=
  ⟨fun _ => v, continuousAt_const⟩

end continuousAtSubring

namespace BasedChainComplex

open continuousAtSubring

variable {x₀ : X} {D : BasedChainComplex (continuousAtSubring x₀ F)}
  {T : continuousAtSubring x₀ F} {hb : (D.baseChange (eval x₀ x₀)).HomologyBasis}

/-- Near the point and where `T` does not vanish a family with paired classes is acyclic, and its
torsion is the power of `T` times a function continuous at the point. -/
theorem BocksteinLifts.eventually_torsion (S : BocksteinLifts D (eval x₀ x₀) T hb) :
    ∃ G : X → F, ContinuousAt G x₀ ∧
      G x₀ = (D.baseChange (eval x₀ x₀)).signRefinedTorsion hb ∧
      ∀ᶠ x in 𝓝 x₀, T.1 x ≠ 0 → ∃ h : (D.baseChange (eval x₀ x)).IsAcyclic,
        h.torsion = (-1) ^ (∑ i ∈ range (D.length + 1), S.count i) *
          ((∏ i ∈ range (D.length + 1), (T.1 x ^ S.count i) ^ ((-1 : ℤ) ^ (i + 1))) * G x) := by
  let W i : X → F := (S.domainMatrix i).det.1
  have hW₀ : ∀ i, W i x₀ ≠ 0 := fun i => by
    have h := S.value.det_matrix_ne_zero i
    rwa [← S.map_det_domainMatrix i] at h
  refine ⟨fun x => (-1) ^ (D.baseChange (eval x₀ x₀)).signExponent *
      ∏ i ∈ range (D.length + 1), W i x ^ ((-1 : ℤ) ^ (i + 1)),
    continuousAt_const.mul (tendsto_finsetProd _ fun i _ =>
      ((S.domainMatrix i).det.2 : ContinuousAt (W i) x₀).zpow₀ _ (.inl (hW₀ i))),
    S.signRefinedTorsion_eq.symm, ?_⟩
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ i ∈ range (D.length + 1), W i x ≠ 0 :=
    (eventually_all_finset _).2 fun i _ =>
      ((S.domainMatrix i).det.2 : ContinuousAt (W i) x₀).eventually_ne (hW₀ i)
  filter_upwards [hev] with x hx hT
  have hW : ∀ i, eval x₀ x (S.domainMatrix i).det ≠ 0 := fun i => by
    rcases le_or_gt i D.length with hi | hi
    · exact hx i (mem_range.2 (by omega))
    · have : IsEmpty (Fin (D.rank i)) := by rw [D.rank_eq_zero i hi]; infer_instance
      rw [Matrix.det_isEmpty, map_one]
      exact one_ne_zero
  exact ⟨S.isAcyclic_baseChange hW hT,
    S.torsion_eq_leadingTerm hW (S.isAcyclic_baseChange hW hT) hT⟩

/-- A family of real complexes of length three whose homology at the point consists of arcs,
surfaces and one class of top degree, paired by dividing boundaries by `T`: the class of top
degree goes to the last surface and the surface `a` to `c a` times the arc `a`. Near the point,
where `T` is positive, its torsion times the sign-refined one at the point has the sign of
`-∏ c`. -/
theorem eventually_torsion_mul_neg_prod_pos_of_pairs {x₀ : X}
    {D : BasedChainComplex (continuousAtSubring x₀ ℝ)} {T : continuousAtSubring x₀ ℝ}
    (hL : D.length ≤ 3) (hb : (D.baseChange (eval x₀ x₀)).HomologyBasis) {n : ℕ}
    (b₀ : (D.baseChange (eval x₀ x₀)).betti 0 = 0)
    (b₁ : (D.baseChange (eval x₀ x₀)).betti 1 = n)
    (b₂ : (D.baseChange (eval x₀ x₀)).betti 2 = n + 1)
    (b₃ : (D.baseChange (eval x₀ x₀)).betti 3 = 1)
    (low : Fin n → D.Chains 1) (sur : Fin n → D.Chains 2) (top : D.Chains 2) (μ : D.Chains 3)
    (c : Fin n → ℝ) (hc : ∀ a, c a ≠ 0)
    (dsur : ∀ a, D.d 1 (sur a) = T • low a) (dμ : D.d 2 μ = T • top)
    (hlow : ∀ a, ∃ z : (D.baseChange (eval x₀ x₀)).cycles 1,
      (z : (D.baseChange (eval x₀ x₀)).Chains 1) = eval x₀ x₀ ∘ low a ∧
        (D.baseChange (eval x₀ x₀)).homologyMk 1 z = c a • hb 1 (a.cast b₁.symm))
    (hsur : ∀ a : Fin n, ∃ z : (D.baseChange (eval x₀ x₀)).cycles 2,
      (z : (D.baseChange (eval x₀ x₀)).Chains 2) = eval x₀ x₀ ∘ sur a ∧
        (D.baseChange (eval x₀ x₀)).homologyMk 2 z = hb 2 (a.castSucc.cast b₂.symm))
    (htop : ∃ z : (D.baseChange (eval x₀ x₀)).cycles 2,
      (z : (D.baseChange (eval x₀ x₀)).Chains 2) = eval x₀ x₀ ∘ top ∧
        (D.baseChange (eval x₀ x₀)).homologyMk 2 z = hb 2 ((Fin.last n).cast b₂.symm))
    (hμ : ∃ z : (D.baseChange (eval x₀ x₀)).cycles 3,
      (z : (D.baseChange (eval x₀ x₀)).Chains 3) = eval x₀ x₀ ∘ μ ∧
        ∀ j, (D.baseChange (eval x₀ x₀)).homologyMk 3 z = hb 3 j) :
    ∀ᶠ x in 𝓝 x₀, 0 < T.1 x → ∃ h : (D.baseChange (eval x₀ x)).IsAcyclic,
      0 < -(∏ a, c a) * (D.baseChange (eval x₀ x₀)).signRefinedTorsion hb * h.torsion := by
  let C := D.baseChange (eval x₀ x₀)
  have hL' : D.length = 3 := by
    by_contra h
    have h₃ : C.rank 3 = C.boundaryRank 3 + C.betti 3 + C.prevRank 3 := C.rank_eq 3
    rw [C.rank_eq_zero 3 (show D.length < 3 by omega), show C.betti 3 = 1 from b₃] at h₃
    omega
  have hhigh : ∀ i, C.betti (i + 4) = 0 := fun i => by
    have h := C.rank_eq (i + 4)
    rw [C.rank_eq_zero (i + 4) (show D.length < i + 4 by omega)] at h
    omega
  choose zlow hzlow hzlow' using hlow
  choose zsur hzsur hzsur' using hsur
  obtain ⟨ztop, hztop, hztop'⟩ := htop
  obtain ⟨zμ, hzμ, hzμ'⟩ := hμ
  let cnt : ℕ → ℕ := fun i => match i with
    | 1 => n
    | 2 => 1
    | _ => 0
  have hbe : ∀ i, C.betti i = cnt i + pairTops cnt i
    | 0 => b₀
    | 1 => b₁
    | 2 => b₂.trans (Nat.add_comm n 1)
    | 3 => b₃
    | i + 4 => hhigh i
  let rot : Equiv.Perm (Fin (C.betti 2)) :=
    (finCongr (b₂.trans (Nat.add_comm n 1))).trans
      ((finAddFlip (m := 1) (n := n)).trans (finCongr b₂.symm))
  let hb' : C.HomologyBasis := fun i => match i with
    | 0 => hb 0
    | 1 => (hb 1).unitsSMul fun j => Units.mk0 (c (j.cast b₁)) (hc _)
    | 2 => (hb 2).reindex rot.symm
    | i + 3 => hb (i + 3)
  let zs : ∀ i, Fin (C.betti i) → C.cycles i := fun i => match i with
    | 0 => fun j => (j.cast b₀).elim0
    | 1 => fun j => zlow (j.cast b₁)
    | 2 => fun j => Fin.append (fun _ : Fin 1 => ztop) zsur (j.cast (hbe 2))
    | 3 => fun _ => zμ
    | i + 4 => fun j => (j.cast (hhigh i)).elim0
  have hzs : ∀ i j, C.homologyMk i (zs i j) = hb' i j
    | 0, j => (j.cast b₀).elim0
    | 1, j => by
      refine (hzlow' (j.cast b₁)).trans ?_
      simp [hb', Basis.unitsSMul_apply]
    | 2, j => by
      show C.homologyMk 2 (Fin.append (fun _ : Fin 1 => ztop) zsur (j.cast (hbe 2))) =
        (hb 2).reindex rot.symm j
      rw [Basis.reindex_apply, Equiv.symm_symm]
      obtain ⟨k, rfl⟩ := (finCongr (hbe 2)).symm.surjective j
      induction k using Fin.addCases with
      | left k =>
        simp only [finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
        erw [Fin.append_left]
        rw [hztop']
        congr 1
        apply Fin.ext
        simp [rot]
        erw [finAddFlip_apply_castAdd]
        simp
      | right k =>
        simp only [finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
        erw [Fin.append_right]
        rw [hzsur']
        congr 1
        apply Fin.ext
        simp [rot]
        erw [finAddFlip_apply_natAdd]
        simp
    | 3, j => hzμ' j
    | i + 4, j => (j.cast (hhigh i)).elim0
  obtain ⟨A'⟩ := C.nonempty_adaptedLifts hb'
  let A : C.AdaptedLifts hb' := { A' with cycle := zs, homologyMk_cycle := hzs }
  let S : BocksteinLifts D (eval x₀ x₀) T hb' :=
    { count := cnt
      betti_eq := hbe
      value := A
      lift := fun i j k => const x₀ (A.lift i j k)
      lift_value := fun i j => rfl
      upper := fun i => match i with
        | 0 => Fin.elim0
        | 1 => sur
        | 2 => fun _ => μ
        | _ + 3 => Fin.elim0
      lower := fun i => match i with
        | 0 => Fin.elim0
        | 1 => low
        | 2 => fun _ => top
        | _ + 3 => Fin.elim0
      d_upper := fun i => match i with
        | 0 => fun j => j.elim0
        | 1 => dsur
        | 2 => fun _ => dμ
        | _ + 3 => fun j => j.elim0
      lower_value := fun i => match i with
        | 0 => fun j => j.elim0
        | 1 => fun j => hzlow j
        | 2 => fun j => by
          show ((Fin.append (fun _ : Fin 1 => ztop) zsur (Fin.castAdd n j) : C.cycles 2) :
            C.Chains 2) = _
          rw [Fin.append_left]
          exact hztop
        | _ + 3 => fun j => j.elim0
      upper_value := fun i => match i with
        | 0 => fun j => j.elim0
        | 1 => fun j => by
          show ((Fin.append (fun _ : Fin 1 => ztop) zsur (Fin.natAdd 1 j) : C.cycles 2) :
            C.Chains 2) = _
          erw [Fin.append_right]
          exact hzsur j
        | 2 => fun _ => hzμ
        | _ + 3 => fun j => j.elim0 }
  obtain ⟨G, hG, hG₀, hev⟩ := S.eventually_torsion
  have hsum : ∑ i ∈ range (D.length + 1), cnt i = n + 1 := by
    simp [hL', sum_range_succ, cnt]
  have hrot : Equiv.Perm.sign rot = (-1) ^ n := by
    rw [← one_mul n, ← sign_finAddFlip 1 n,
      ← Equiv.Perm.sign_permCongr (finCongr (b₂.trans (Nat.add_comm n 1)).symm)
        ((finAddFlip (m := 1) (n := n)).trans (finCongr (Nat.add_comm n 1)))]
    congr 1
  have ht : C.signRefinedTorsion hb' = (∏ a, c a) * (-1) ^ n * C.signRefinedTorsion hb := by
    rw [signRefinedTorsion, signRefinedTorsion, torsion_eq_prod_det_mul hb hb',
      show C.length = 3 from hL']
    simp only [prod_range_succ, prod_range_zero, one_mul]
    rw [show hb' 0 = hb 0 from rfl, show hb' 3 = hb 3 from rfl, Basis.det_self, Basis.det_self,
      show ⇑(hb' 1) = fun j => c (j.cast b₁) • hb 1 j from
        funext fun j => by simp [hb', Basis.unitsSMul_apply],
      show ⇑(hb' 2) = hb 2 ∘ rot from funext fun j => by simp [hb'],
      AlternatingMap.map_smul_univ, AlternatingMap.map_perm, Basis.det_self, Basis.det_self, hrot,
      Fintype.prod_equiv (finCongr b₁) (fun j => c (j.cast b₁)) c fun _ => rfl]
    simp only [smul_eq_mul, Units.smul_def, zsmul_eq_mul, Units.val_pow_eq_pow_val, C]
    push_cast
    norm_num
    rcases neg_one_pow_eq_or ℝ n with h | h <;> simp [h] <;> ring
  have hne : C.signRefinedTorsion hb' ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (torsion_ne_zero _)
  have hpos : ∀ᶠ x in 𝓝 x₀, 0 < C.signRefinedTorsion hb' * G x :=
    (hG.const_mul _).eventually_const_lt ((mul_self_pos.2 hne).trans_eq (congrArg _ hG₀.symm))
  filter_upwards [hev, hpos] with x hx hGx hTx
  obtain ⟨h, hτ⟩ := hx hTx.ne'
  refine ⟨h, ?_⟩
  have hP : 0 < ∏ i ∈ range (D.length + 1), (T.1 x ^ cnt i) ^ ((-1 : ℤ) ^ (i + 1)) :=
    prod_pos fun i _ => zpow_pos (pow_pos hTx _) _
  rw [hτ]
  show 0 < _ * ((-1) ^ (∑ i ∈ range (D.length + 1), cnt i) * _)
  rw [hsum]
  refine lt_of_lt_of_eq (mul_pos hP hGx) ?_
  rw [ht, pow_succ]
  ring

/-! ### Families of complexes of faces -/

variable {σ : Type*} [Fintype σ] {deg : σ → ℕ}

/-- Coefficients continuous at a point as coefficients in the functions continuous there. -/
def familyCoeff (a : X → σ → σ → F) (hc : ∀ r s, ContinuousAt (fun x => a x r s) x₀) (r s : σ) :
    continuousAtSubring x₀ F :=
  ⟨fun x => a x r s, hc r s⟩

theorem isSquareZero_familyCoeff (a : X → σ → σ → F)
    (hc : ∀ r s, ContinuousAt (fun x => a x r s) x₀) (ha : ∀ x, IsSquareZero deg (a x)) :
    IsSquareZero deg (familyCoeff a hc) := fun r s h => by
  refine Subtype.ext (funext fun x => ?_)
  simpa [familyCoeff] using ha x r s h

/-- Near parameters at which a family is acyclic it stays so and the torsion is continuous. -/
theorem eventually_isAcyclic_and_tendsto_torsion (x₀ : X)
    (a : X → σ → σ → F) (hc : ∀ r s, ContinuousAt (fun x => a x r s) x₀)
    (ha : ∀ x, IsSquareZero deg (a x)) (h₀ : (ofFaces deg _ (ha x₀)).IsAcyclic) :
    (∀ᶠ x in 𝓝 x₀, (ofFaces deg _ (ha x)).IsAcyclic) ∧ ∃ T : X → F, ContinuousAt T x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ h : (ofFaces deg _ (ha x)).IsAcyclic, h.torsion = T x := by
  let D := ofFaces deg _ (isSquareZero_familyCoeff a hc ha)
  let C := D.baseChange (continuousAtSubring.eval x₀ x₀)
  have h₀' : C.IsAcyclic := h₀
  obtain ⟨A⟩ := C.nonempty_adaptedLifts h₀'.homologyBasis
  let S : BocksteinLifts D (continuousAtSubring.eval x₀ x₀) 1 h₀'.homologyBasis :=
    { count := fun _ => 0
      betti_eq := fun i => by
        have : pairTops (fun _ : ℕ => 0) i = 0 := by cases i <;> rfl
        rw [betti_eq_zero h₀' i, this]
      value := A
      lift := fun i j k => const x₀ (A.lift i j k)
      lift_value := fun i j => rfl
      upper := fun i => Fin.elim0
      lower := fun i => Fin.elim0
      d_upper := fun i j => j.elim0
      lower_value := fun i j => j.elim0
      upper_value := fun i j => j.elim0 }
  obtain ⟨G, hG, -, hev⟩ := S.eventually_torsion
  refine ⟨hev.mono fun x hx => (hx one_ne_zero).choose, G, hG, hev.mono fun x hx h => ?_⟩
  obtain ⟨h', hτ⟩ := hx one_ne_zero
  rw [show h.torsion = h'.torsion from rfl, hτ]
  simp [S]

variable {d : σ → σ → ℤ}

/-- The incidence numbers twisted by the exponential of `x` times the weight. -/
def expTwist {R : Type*} [CommRing R] (d : σ → σ → ℤ) (g : σ → σ → ℝ) (E : ℝ → R) (x : ℝ)
    (r s : σ) : R :=
  (d r s : R) * E (x * g r s)

variable (deg d) in
/-- The derivative at zero of the twisted differential as a map of chains. -/
def weightedMap {a : σ → σ → ℝ} (ha : IsSquareZero deg a) (g : σ → σ → ℝ) (i : ℕ) :
    (ofFaces deg a ha).Chains (i + 1) →ₗ[ℝ] (ofFaces deg a ha).Chains i :=
  (Matrix.of fun k j => weighted d g (faceEquiv deg i k) (faceEquiv deg (i + 1) j)).mulVecLin

/-- The homology has bases of arcs, surfaces and `μ`, to first order `μ` goes to the last surface
and the surface `a` to `c a` times the arc `a`: for small positive parameters the twisted complex
is acyclic and its torsion times the sign-refined real one has the sign of `-∏ c`. -/
theorem eventually_torsion_mul_neg_prod_pos (hdeg : ∀ s, deg s ≤ 3)
    (hd : IsSquareZero deg fun r s => (d r s : ℝ)) (g : σ → σ → ℝ)
    (hx : ∀ x, IsSquareZero deg (expTwist d g Real.exp x))
    (hb : (ofFaces deg _ hd).HomologyBasis) {n : ℕ} (arc : Fin n → (ofFaces deg _ hd).cycles 1)
    (surface : Fin (n + 1) → (ofFaces deg _ hd).cycles 2) (μ : (ofFaces deg _ hd).cycles 3)
    (b₀ : (ofFaces deg _ hd).betti 0 = 0) (b₁ : (ofFaces deg _ hd).betti 1 = n)
    (b₂ : (ofFaces deg _ hd).betti 2 = n + 1) (b₃ : (ofFaces deg _ hd).betti 3 = 1)
    (harc : ∀ j, (ofFaces deg _ hd).homologyMk 1 (arc (j.cast b₁)) = hb 1 j)
    (hsurface : ∀ j, (ofFaces deg _ hd).homologyMk 2 (surface (j.cast b₂)) = hb 2 j)
    (hμ : ∀ j, (ofFaces deg _ hd).homologyMk 3 μ = hb 3 j) (c : Fin n → ℝ) (hc : ∀ a, c a ≠ 0)
    (dμ : weightedMap deg d hd g 2 μ - (surface (Fin.last n) : (ofFaces deg _ hd).Chains 2) ∈
      (ofFaces deg _ hd).boundaries 2)
    (dsurface : ∀ a : Fin n, weightedMap deg d hd g 1 (surface a.castSucc) -
      c a • (arc a : (ofFaces deg _ hd).Chains 1) ∈ (ofFaces deg _ hd).boundaries 1) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ h : (ofFaces deg _ (hx x)).IsAcyclic,
      0 < -(∏ a, c a) * (ofFaces deg _ hd).signRefinedTorsion hb * h.torsion := by
  have hcont : ∀ r s, ContinuousAt (fun x => expTwist d g Real.exp x r s) (0 : ℝ) := fun r s => by
    unfold expTwist; fun_prop
  let D := ofFaces deg _ (isSquareZero_familyCoeff _ hcont hx)
  let T : continuousAtSubring (0 : ℝ) ℝ := ⟨id, continuousAt_id⟩
  let q (r s : σ) : continuousAtSubring (0 : ℝ) ℝ :=
    ⟨dslope (fun x => expTwist d g Real.exp x r s) 0,
      continuousAt_dslope_same.2 (by unfold expTwist; fun_prop)⟩
  have hq₀ : ∀ r s, (q r s).1 0 = weighted d g r s := fun r s => by
    show dslope _ 0 0 = _
    rw [dslope_same]
    have h : HasDerivAt (fun x => expTwist d g Real.exp x r s) (weighted d g r s) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).mul_const (g r s)).exp).const_mul (d r s : ℝ)
      simpa [expTwist, weighted] using h
    exact h.deriv
  -- the division by the parameter of the boundary of a chain that is a cycle at zero
  let quot (i : ℕ) (v : (ofFaces deg _ hd).Chains (i + 1)) : D.Chains i := fun k =>
    ∑ j, q (faceEquiv deg i k) (faceEquiv deg (i + 1) j) * continuousAtSubring.const 0 (v j)
  have hquot₀ : ∀ i v,
      continuousAtSubring.eval (0 : ℝ) 0 ∘ quot i v = weightedMap deg d hd g i v :=
    fun i v => funext fun k => by
      show continuousAtSubring.eval (0 : ℝ) 0 (quot i v k) = _
      simp only [quot, map_sum, map_mul, weightedMap]
      exact sum_congr rfl fun j _ => congrArg (· * v j) (hq₀ _ _)
  have hquot : ∀ i v, (ofFaces deg _ hd).d i v = 0 →
      D.d i (fun k => continuousAtSubring.const 0 (v k)) = T • quot i v := fun i v hv => by
    refine funext fun k => Subtype.ext (funext fun x => ?_)
    have hk : ∑ j, (d (faceEquiv deg i k) (faceEquiv deg (i + 1) j) : ℝ) * v j = 0 :=
      congrFun hv k
    have hD : (D.d i (fun k => continuousAtSubring.const 0 (v k)) k).1 x =
        ∑ j, expTwist d g Real.exp x (faceEquiv deg i k) (faceEquiv deg (i + 1) j) * v j := by
      show (∑ j, D.differential i k j * continuousAtSubring.const 0 (v j)).1 x = _
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      rfl
    rw [hD, show ((T • quot i v) k).1 x = x * ∑ j,
      dslope (fun y => expTwist d g Real.exp y (faceEquiv deg i k) (faceEquiv deg (i + 1) j)) 0 x *
        v j by
      show x * (quot i v k).1 x = _
      simp only [quot, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      rfl, mul_sum]
    refine (sub_zero _).symm.trans ((congrArg (_ - ·) hk.symm).trans ?_)
    erw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have h := sub_smul_dslope
      (fun y => expTwist d g Real.exp y (faceEquiv deg i k) (faceEquiv deg (i + 1) j)) 0 x
    simp only [sub_zero, smul_eq_mul] at h
    rw [← mul_assoc, h]
    simp [expTwist]
    ring
  have key : ∀ (a : σ → σ → ℝ) (ha : IsSquareZero deg a), a = (fun r s => (d r s : ℝ)) →
      ∃ (hb' : (ofFaces deg a ha).HomologyBasis) (b₀' : (ofFaces deg a ha).betti 0 = 0)
        (b₁' : (ofFaces deg a ha).betti 1 = n) (b₂' : (ofFaces deg a ha).betti 2 = n + 1)
        (b₃' : (ofFaces deg a ha).betti 3 = 1),
        (ofFaces deg a ha).signRefinedTorsion hb' = (ofFaces deg _ hd).signRefinedTorsion hb ∧
        (∀ a' : Fin n, ∃ z : (ofFaces deg a ha).cycles 1,
          (z : (ofFaces deg a ha).Chains 1) = weightedMap deg d hd g 1 (surface a'.castSucc) ∧
            (ofFaces deg a ha).homologyMk 1 z = c a' • hb' 1 (a'.cast b₁'.symm)) ∧
        (∀ a' : Fin n, ∃ z : (ofFaces deg a ha).cycles 2,
          (z : (ofFaces deg a ha).Chains 2) = (surface a'.castSucc).1 ∧
            (ofFaces deg a ha).homologyMk 2 z = hb' 2 (a'.castSucc.cast b₂'.symm)) ∧
        (∃ z : (ofFaces deg a ha).cycles 2,
          (z : (ofFaces deg a ha).Chains 2) = weightedMap deg d hd g 2 μ ∧
            (ofFaces deg a ha).homologyMk 2 z = hb' 2 ((Fin.last n).cast b₂'.symm)) ∧
        ∃ z : (ofFaces deg a ha).cycles 3,
          (z : (ofFaces deg a ha).Chains 3) = μ.1 ∧ ∀ j,
            (ofFaces deg a ha).homologyMk 3 z = hb' 3 j := by
    rintro a ha rfl
    let C := ofFaces deg (fun r s => (d r s : ℝ)) hd
    refine ⟨hb, b₀, b₁, b₂, b₃, rfl, fun a' => ?_,
      fun a' => ⟨surface a'.castSucc, rfl, by simpa using hsurface (a'.castSucc.cast b₂.symm)⟩,
      ?_, ⟨μ, rfl, hμ⟩⟩
    · have hmem : weightedMap deg d hd g 1 (surface a'.castSucc) ∈ C.cycles 1 := by
        simpa using add_mem (C.boundaries_le_cycles 1 (dsurface a'))
          (Submodule.smul_mem _ (c a') (arc a').2)
      refine ⟨⟨_, hmem⟩, rfl, ?_⟩
      have h := harc (a'.cast b₁.symm)
      simp only [Fin.cast_cast, Fin.cast_eq_self] at h
      rw [← h, ← map_smul]
      exact (Submodule.Quotient.eq _).2 (dsurface a')
    · have hmem : weightedMap deg d hd g 2 μ ∈ C.cycles 2 := by
        simpa using add_mem (C.boundaries_le_cycles 2 dμ) (surface (Fin.last n)).2
      refine ⟨⟨_, hmem⟩, rfl, ?_⟩
      have h := hsurface ((Fin.last n).cast b₂.symm)
      simp only [Fin.cast_cast, Fin.cast_eq_self] at h
      rw [← h]
      exact (Submodule.Quotient.eq _).2 dμ
  have h0 : (fun r s => continuousAtSubring.eval (0 : ℝ) 0 (familyCoeff _ hcont r s)) =
      fun r s => (d r s : ℝ) := funext fun r => funext fun s => by
    show expTwist d g Real.exp 0 r s = _
    simp [expTwist]
  obtain ⟨hb', b₀', b₁', b₂', b₃', ht, hlow, hsur, htop, hμ'⟩ :=
    key _ ((isSquareZero_familyCoeff _ hcont hx).map (continuousAtSubring.eval (0 : ℝ) 0)) h0
  have hev := eventually_torsion_mul_neg_prod_pos_of_pairs (D := D) (T := T)
    (Finset.sup_le fun s _ => hdeg s) hb' b₀' b₁' b₂' b₃'
    (fun a => quot 1 (surface a.castSucc).1)
    (fun a k => continuousAtSubring.const 0 ((surface a.castSucc).1 k))
    (quot 2 μ.1) (fun k => continuousAtSubring.const 0 (μ.1 k)) c hc
    (fun a => hquot 1 _ (surface a.castSucc).2) (hquot 2 _ μ.2)
    (fun a => by
      obtain ⟨z, hz, hz'⟩ := hlow a
      exact ⟨z, hz.trans (hquot₀ 1 _).symm, hz'⟩)
    hsur
    (by
      obtain ⟨z, hz, hz'⟩ := htop
      exact ⟨z, hz.trans (hquot₀ 2 _).symm, hz'⟩)
    hμ'
  rw [← ht]
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx' hpos
  exact hx' hpos

end BasedChainComplex

end Canon

end
