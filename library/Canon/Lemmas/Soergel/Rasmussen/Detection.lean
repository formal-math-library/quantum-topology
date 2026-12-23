import Canon.Lemmas.Soergel.Rasmussen.RowImage
import Canon.Lemmas.Soergel.Rasmussen.TowerRetract

/-!
# Detection of the top row by maps into the polynomials

A complex of bimodules `M` on `n` strands is *detected* for the exponent `N + 1` when every
element that all the operators `θ_i` kill, and that every map of bimodules into the polynomial
ring sends to a polynomial whose coefficient at `∏ x_i ^ (N - 1)` vanishes, is one of the sums
`∑ π_i z_i` of `Soergel.rowImage`. For a Bott–Samelson bimodule this says that the top row of
the cohomology of matrix factorizations of its closed web is its trace quotient. The property
passes to retracts, to sums and, as concentration does, to the term with all wide edges of the
model of a braid word out of a homotopy equivalence.

## Main definitions and results

* `Soergel.BimoduleComplex.topCoefficient`, `Soergel.BimoduleComplex.IsDetected`.
* `Soergel.BimoduleComplex.IsDetected.of_retract`, `IsDetected.of_grSum`.
* `Soergel.BimoduleComplex.isDetected_bsOn_of_htpyEquiv`.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The coefficient of a polynomial at the product of all the variables to the power `N - 1`. -/
def topCoefficient (k : Type) [CommRing k] (n N : ℕ) : (regular k n).carrier →ₗ[k] k :=
  MvPolynomial.lcoeff k (Finsupp.equivFunOnFinite.symm fun _ : Fin n => N - 1)

/-- The element `v` is sent to zero top coefficient by every map of bimodules into the
polynomials. -/
def IsUndetected (M : BimoduleComplex k n) (N : ℕ) (v : M.carrier) : Prop :=
  ∀ φ : M.carrier →ₗ[k] (regular k n).carrier, IsBimodLinear M (regular k n) φ →
    topCoefficient k n N (φ v) = 0

/-- Every element killed by all `θ_i` that no map into the polynomials detects lies in the image
`rowImage` of the exterior multiplication by the `π_i`. -/
def IsDetected (M : BimoduleComplex k n) (N : ℕ) : Prop :=
  ∀ v : M.carrier, (∀ i, M.theta i v = 0) → M.IsUndetected N v →
    v ∈ rowImage M.theta (M.arcOp N)

variable {M M' : BimoduleComplex k n} {N : ℕ}

/-- A map of bimodules carries undetected elements to undetected elements. -/
theorem IsUndetected.map {v : M.carrier} (h : M.IsUndetected N v)
    {f : M.carrier →ₗ[k] M'.carrier} (hf : IsBimodLinear M M' f) : M'.IsUndetected N (f v) :=
  fun φ hφ => h (φ ∘ₗ f) (hφ.comp hf)

/-- A map of bimodules carries the elements killed by all `θ_i` to such elements. -/
theorem IsBimodLinear.theta_eq_zero {f : M.carrier →ₗ[k] M'.carrier} (hf : IsBimodLinear M M' f)
    {v : M.carrier} (h : ∀ i, M.theta i v = 0) (i : Fin n) : M'.theta i (f v) = 0 := by
  rw [← hf.theta, h i, map_zero]

/-- A map of bimodules carries the image `rowImage` into the image `rowImage`. -/
theorem IsBimodLinear.map_mem_rowImage {f : M.carrier →ₗ[k] M'.carrier}
    (hf : IsBimodLinear M M' f) {v : M.carrier} (hv : v ∈ rowImage M.theta (M.arcOp N)) :
    f v ∈ rowImage M'.theta (M'.arcOp N) :=
  Soergel.map_mem_rowImage f hf.theta (hf.arcOp N) hv

/-- The sums `∑ π_i z_i` have top coefficient zero under every map into the polynomials. -/
theorem isUndetected_of_mem_rowImage (hN : 0 < N) {v : M.carrier}
    (hv : v ∈ rowImage M.theta (M.arcOp N)) : M.IsUndetected N v := by
  intro φ hφ
  obtain ⟨z, -, hz⟩ := hφ.map_mem_rowImage hv
  rw [← hz, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have key : ∀ g : MvPolynomial (Fin n) k,
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin n => N - 1)
        ((LinearMap.mulLeft k (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ N) g) = 0 := fun g => by
    rw [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial_mul', if_neg]
    intro hle
    have := Finsupp.single_le_iff.1 hle
    simp at this
    omega
  rw [arcOp, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [show (regular k n).xr i = (regular k n).xl i from rfl, ← pow_add,
    Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  exact key (z i)

/-- A retract of a detected complex by maps of bimodules is detected. -/
theorem IsDetected.of_retract (h : M'.IsDetected N) {ι : M.carrier →ₗ[k] M'.carrier}
    {ρ : M'.carrier →ₗ[k] M.carrier} (hρι : ∀ x, ρ (ι x) = x) (hι : IsBimodLinear M M' ι)
    (hρ : IsBimodLinear M' M ρ) : M.IsDetected N := fun v hv hu => by
  rw [← hρι v]
  exact hρ.map_mem_rowImage (h _ (hι.theta_eq_zero hv) (hu.map hι))

/-- An isomorphism of modules that commutes with the multiplications by the variables has an
inverse that commutes with them. -/
theorem IsBimodLinear.symm {e : M.carrier ≃ₗ[k] M'.carrier}
    (he : IsBimodLinear M M' e.toLinearMap) : IsBimodLinear M' M e.symm.toLinearMap :=
  ⟨fun i x => e.symm_apply_eq.mpr ((congrArg (M'.xl i) (e.apply_symm_apply x).symm).trans
      (he.1 i (e.symm x)).symm),
    fun i x => e.symm_apply_eq.mpr ((congrArg (M'.xr i) (e.apply_symm_apply x).symm).trans
      (he.2 i (e.symm x)).symm)⟩

/-- A sum of two detected complexes is detected. -/
theorem IsDetected.of_grSum {X A B : BimoduleComplex k n} {a b a' b' : ℤ}
    (S : GrSum X A B a b a' b') (hA : A.IsDetected N) (hB : B.IsDetected N) :
    X.IsDetected N := by
  have hf : IsBimodLinear X A S.fstₗ := ⟨S.fstₗ_xl, S.fstₗ_xr⟩
  have hs : IsBimodLinear X B S.sndₗ := ⟨S.sndₗ_xl, S.sndₗ_xr⟩
  have hl : IsBimodLinear A X (S.e.symm.toLinearMap ∘ₗ LinearMap.inl k A.carrier B.carrier) := by
    constructor <;> intro i x <;> refine S.e.injective ?_ <;>
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, S.e.apply_symm_apply] <;> symm <;>
      refine Prod.ext ?_ ?_
    · exact (S.fstₗ_xl i _).trans (congrArg (A.xl i) (congrArg Prod.fst (S.e.apply_symm_apply _)))
    · exact (S.sndₗ_xl i _).trans ((congrArg (B.xl i)
        (congrArg Prod.snd (S.e.apply_symm_apply _))).trans (map_zero (B.xl i)))
    · exact (S.fstₗ_xr i _).trans (congrArg (A.xr i) (congrArg Prod.fst (S.e.apply_symm_apply _)))
    · exact (S.sndₗ_xr i _).trans ((congrArg (B.xr i)
        (congrArg Prod.snd (S.e.apply_symm_apply _))).trans (map_zero (B.xr i)))
  have hr : IsBimodLinear B X (S.e.symm.toLinearMap ∘ₗ LinearMap.inr k A.carrier B.carrier) := by
    constructor <;> intro i x <;> refine S.e.injective ?_ <;>
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, S.e.apply_symm_apply] <;> symm <;>
      refine Prod.ext ?_ ?_
    · exact (S.fstₗ_xl i _).trans ((congrArg (A.xl i)
        (congrArg Prod.fst (S.e.apply_symm_apply _))).trans (map_zero (A.xl i)))
    · exact (S.sndₗ_xl i _).trans (congrArg (B.xl i) (congrArg Prod.snd (S.e.apply_symm_apply _)))
    · exact (S.fstₗ_xr i _).trans ((congrArg (A.xr i)
        (congrArg Prod.fst (S.e.apply_symm_apply _))).trans (map_zero (A.xr i)))
    · exact (S.sndₗ_xr i _).trans (congrArg (B.xr i) (congrArg Prod.snd (S.e.apply_symm_apply _)))
  intro v hv hu
  have e : (S.e.symm.toLinearMap ∘ₗ LinearMap.inl k A.carrier B.carrier) (S.fstₗ v) +
      (S.e.symm.toLinearMap ∘ₗ LinearMap.inr k A.carrier B.carrier) (S.sndₗ v) = v := by
    refine S.e.injective ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_add, S.e.apply_symm_apply]
    exact Prod.ext (add_zero _) (zero_add _)
  rw [← e]
  exact add_mem (hl.map_mem_rowImage (hA _ (hf.theta_eq_zero hv) (hu.map hf)))
    (hr.map_mem_rowImage (hB _ (hs.theta_eq_zero hv) (hu.map hs)))

/-- The towers over the model of the Rouquier complex of a braid word are detected when the
towers of the sublists of the word are. -/
theorem isDetected_bsOn_modelOn (N : ℕ) (Z : BimoduleComplex k n)
    (w : List (Fin (n - 1) × Bool)) (u : List (Fin (n - 1)))
    (h : ∀ v : List (Fin (n - 1)), v.Sublist (w.map Prod.fst) → (bsOn (u ++ v) Z).IsDetected N) :
    (bsOn u (modelOn w Z)).IsDetected N := by
  induction w generalizing u with
  | nil =>
    have h0 := h [] (List.Sublist.refl _)
    rwa [List.append_nil] at h0
  | cons l w ih =>
    obtain ⟨i, ε⟩ := l
    have hB : (bsOn u (Bfun (lo n i) (hi n i) (modelOn w Z))).IsDetected N := by
      have h1 := ih (u ++ [i]) fun v hv => by
        rw [List.append_assoc]
        exact h ([i] ++ v) (hv.cons_cons i)
      rwa [bsOn_append] at h1
    have hZ : (bsOn u (modelOn w Z)).IsDetected N := ih u fun v hv => h v (hv.cons i)
    cases ε with
    | true =>
      exact IsDetected.of_grSum ((GrSum.ofFp (lo n i) (hi n i) (modelOn w Z)).bsOn u) hB hZ
    | false =>
      exact IsDetected.of_grSum ((GrSum.ofFm (lo n i) (hi n i) (modelOn w Z)).bsOn u) hZ hB

/-! ### Retracts out of a homotopy equivalence -/

/-- The complex `T` is a summand of `X` by maps of bimodules, the differential of `X` has no
component from `T` to itself, and the complement of `T` is detected. -/
def IsDetectedSummand (N : ℕ) (T X : BimoduleComplex k n) : Prop :=
  ∃ (i : T.carrier →ₗ[k] X.carrier) (p : X.carrier →ₗ[k] T.carrier),
    IsBimodLinear T X i ∧ IsBimodLinear X T p ∧ (∀ t, p (i t) = t) ∧ (∀ t, p (X.d (i t)) = 0) ∧
      ∀ y : X.carrier, p y = 0 → (∀ r, X.theta r y = 0) → X.IsUndetected N y →
        y ∈ rowImage X.theta (X.arcOp N)

/-- If `X` is the sum of `A` and `B` by maps of bimodules, the differential of `X` has that of
`A` as its component from `A` to itself and `B` is detected, a detected summand of `A` is one
of `X`. -/
theorem IsDetectedSummand.of_sum {T A B X : BimoduleComplex k n}
    {jA : A.carrier →ₗ[k] X.carrier} {qA : X.carrier →ₗ[k] A.carrier}
    {jB : B.carrier →ₗ[k] X.carrier} {qB : X.carrier →ₗ[k] B.carrier}
    (hjA : IsBimodLinear A X jA) (hqA : IsBimodLinear X A qA) (hjB : IsBimodLinear B X jB)
    (hqB : IsBimodLinear X B qB) (hqj : ∀ a, qA (jA a) = a)
    (hsum : ∀ x, jA (qA x) + jB (qB x) = x) (hd : ∀ a, qA (X.d (jA a)) = A.d a)
    (hT : IsDetectedSummand N T A) (hB : B.IsDetected N) : IsDetectedSummand N T X := by
  obtain ⟨i, p, hi, hp, hpi, hpd, hker⟩ := hT
  refine ⟨jA ∘ₗ i, p ∘ₗ qA, hjA.comp hi, hp.comp hqA, fun t => ?_, fun t => ?_,
    fun y hpy hy hu => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hqj, hpi]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hd, hpd]
  · rw [← hsum y]
    exact add_mem (hjA.map_mem_rowImage (hker _ hpy (hqA.theta_eq_zero hy) (hu.map hqA)))
      (hjB.map_mem_rowImage (hB _ (hqB.theta_eq_zero hy) (hu.map hqB)))

/-- The towers of a sum: a detected summand of the tower of the first summand is one of the
tower of the sum when the tower of the second summand is detected. -/
theorem IsDetectedSummand.bsOn_of_sum {T A B X : BimoduleComplex k n} (v : List (Fin (n - 1)))
    {jA : A.carrier →ₗ[k] X.carrier} {qA : X.carrier →ₗ[k] A.carrier}
    {jB : B.carrier →ₗ[k] X.carrier} {qB : X.carrier →ₗ[k] B.carrier}
    (hjA : IsBimodLinear A X jA) (hqA : IsBimodLinear X A qA) (hjB : IsBimodLinear B X jB)
    (hqB : IsBimodLinear X B qB) (hqj : qA ∘ₗ jA = LinearMap.id)
    (hsum : jA ∘ₗ qA + jB ∘ₗ qB = LinearMap.id) (hd : qA ∘ₗ X.d ∘ₗ jA = A.d)
    (hT : IsDetectedSummand N T (bsOn v A)) (hB : (bsOn v B).IsDetected N) :
    IsDetectedSummand N T (bsOn v X) := by
  refine IsDetectedSummand.of_sum (hjA.bsOnMap v) (hqA.bsOnMap v) (hjB.bsOnMap v) (hqB.bsOnMap v)
    (fun a => ?_) (fun x => ?_) (fun a => ?_) hT hB
  · rw [← LinearMap.comp_apply, ← bsOnMap_comp, hqj, bsOnMap_id]
    rfl
  · rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.add_apply, ← bsOnMap_comp,
      ← bsOnMap_comp, ← bsOnMap_add, hsum, bsOnMap_id]
    rfl
  · rw [bsOn_d_eq_bsOnMap, bsOn_d_eq_bsOnMap, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← bsOnMap_comp, ← bsOnMap_comp, LinearMap.comp_assoc, hd]

/-- The term of a word in which every letter is a wide edge is a detected summand of the model
of the word, over any tower, when the towers of the proper sublists of the word are detected. -/
theorem isDetectedSummand_bsOn_modelOn (N : ℕ) (Z : BimoduleComplex k n) (hZ : Z.d = 0)
    (x : List (Fin (n - 1) × Bool)) :
    ∀ v : List (Fin (n - 1)),
      (∀ u : List (Fin (n - 1)), u.Sublist (x.map Prod.fst) → u ≠ x.map Prod.fst →
        (bsOn (v ++ u) Z).IsDetected N) →
      IsDetectedSummand N (bsOn (v ++ x.map Prod.fst) Z) (bsOn v (modelOn x Z)) := by
  induction x with
  | nil =>
    intro v _
    rw [List.map_nil, List.append_nil]
    refine ⟨LinearMap.id, LinearMap.id, IsBimodLinear.id _, IsBimodLinear.id _, fun _ => rfl,
      fun t => ?_, fun y hy _ _ => ?_⟩
    · rw [show (bsOn v (modelOn ([] : List (Fin (n - 1) × Bool)) Z)).d = 0 from
        bsOn_d_eq_zero hZ v]
      rfl
    · rw [show y = 0 from hy]
      exact zero_mem _
  | cons l w ih =>
    intro v h
    obtain ⟨i, ε⟩ := l
    have hB : (bsOn v (modelOn w Z)).IsDetected N :=
      isDetected_bsOn_modelOn N Z w v fun u hu => h u (hu.cons i) fun heq => by
        have hlen := hu.length_le
        rw [heq] at hlen
        simp at hlen
    have hT : IsDetectedSummand N (bsOn (v ++ i :: w.map Prod.fst) Z)
        (bsOn v (Bfun (lo n i) (hi n i) (modelOn w Z))) := by
      have key := ih (v ++ [i]) fun u hu hne => by
        rw [List.append_assoc, List.singleton_append]
        exact h (i :: u) (hu.cons_cons i) (by simpa using hne)
      rw [List.append_assoc, List.singleton_append, bsOn_append v [i]] at key
      exact key
    cases ε
    · exact IsDetectedSummand.bsOn_of_sum v
        (A := Bfun (lo n i) (hi n i) (modelOn w Z)) (B := modelOn w Z)
        (X := Fm (lo n i) (hi n i) (modelOn w Z))
        (jA := twist.inr) (qA := twist.snd)
        (jB := twist.inl ∘ₗ shiftIn 1 (-1) (modelOn w Z))
        (qB := shiftOut 1 (-1) (modelOn w Z) ∘ₗ twist.fst)
        ⟨fun r a => Prod.ext (map_zero ((shift 1 (-1) (modelOn w Z)).xl r)).symm rfl,
          fun r a => Prod.ext (map_zero ((shift 1 (-1) (modelOn w Z)).xr r)).symm rfl⟩
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩
        ⟨fun r a => Prod.ext rfl (map_zero ((Bfun (lo n i) (hi n i) (modelOn w Z)).xl r)).symm,
          fun r a => Prod.ext rfl (map_zero ((Bfun (lo n i) (hi n i) (modelOn w Z)).xr r)).symm⟩
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩
        (LinearMap.ext fun _ => rfl)
        (LinearMap.ext fun u => Prod.ext (zero_add _) (add_zero _))
        (LinearMap.ext fun a => by
          show (fmMap (lo n i) (hi n i) (modelOn w Z)).toFun 0 +
            (Bfun (lo n i) (hi n i) (modelOn w Z)).d a = _
          rw [map_zero, zero_add])
        hT hB
    · exact IsDetectedSummand.bsOn_of_sum v
        (A := Bfun (lo n i) (hi n i) (modelOn w Z)) (B := modelOn w Z)
        (X := Fp (lo n i) (hi n i) (modelOn w Z))
        (jA := twist.inl) (qA := twist.fst)
        (jB := twist.inr ∘ₗ shiftIn (-1) 1 (modelOn w Z))
        (qB := shiftOut (-1) 1 (modelOn w Z) ∘ₗ twist.snd)
        ⟨fun r a => Prod.ext rfl (map_zero ((shift (-1) 1 (modelOn w Z)).xl r)).symm,
          fun r a => Prod.ext rfl (map_zero ((shift (-1) 1 (modelOn w Z)).xr r)).symm⟩
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩
        ⟨fun r a => Prod.ext (map_zero ((Bfun (lo n i) (hi n i) (modelOn w Z)).xl r)).symm rfl,
          fun r a => Prod.ext (map_zero ((Bfun (lo n i) (hi n i) (modelOn w Z)).xr r)).symm rfl⟩
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩
        (LinearMap.ext fun _ => rfl)
        (LinearMap.ext fun u => Prod.ext (add_zero _) (zero_add _))
        (LinearMap.ext fun _ => rfl)
        hT hB

/-- A detected summand, with detected complement, of a complex that is homotopy equivalent to a
detected complex is detected. -/
theorem IsDetectedSummand.isDetected_of_htpyData {T X X' : BimoduleComplex k n}
    (hT : IsDetectedSummand N T X) (e : HtpyData X X') (hX' : X'.IsDetected N) :
    T.IsDetected N := by
  obtain ⟨i, p, hi, hp, hpi, hpd, hker⟩ := hT
  have hf := IsBimodLinear.of_isBimodHom e.hf
  have hg := IsBimodLinear.of_isBimodHom e.hg
  have hh := IsBimodLinear.of_isBimodHom e.hh
  have hd := IsBimodLinear.d X
  have hq : IsBimodLinear X X (LinearMap.id - i ∘ₗ p) := (IsBimodLinear.id X).sub (hi.comp hp)
  have hpq : ∀ m : X.carrier, p ((LinearMap.id - i ∘ₗ p : X.carrier →ₗ[k] X.carrier) m) = 0 := by
    intro m
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub, hpi, sub_self]
  intro t ht hu
  have k1 := (hp.comp hg).map_mem_rowImage
    (hX' _ ((hf.comp hi).theta_eq_zero ht) (hu.map (hf.comp hi)))
  have k2 := (hp.comp hd).map_mem_rowImage (hker _ (hpq _)
    ((hq.comp (hh.comp hi)).theta_eq_zero ht) (hu.map (hq.comp (hh.comp hi))))
  have k3 := (hp.comp hh).map_mem_rowImage (hker _ (hpq _)
    ((hq.comp (hd.comp hi)).theta_eq_zero ht) (hu.map (hq.comp (hd.comp hi))))
  have key := sub_mem (sub_mem k1 k2) k3
  have e0 : (p ∘ₗ e.g) ((e.f ∘ₗ i) t) -
      (p ∘ₗ X.d) ((LinearMap.id - i ∘ₗ p : X.carrier →ₗ[k] X.carrier) ((e.h ∘ₗ i) t)) -
      (p ∘ₗ e.h) ((LinearMap.id - i ∘ₗ p : X.carrier →ₗ[k] X.carrier) ((X.d ∘ₗ i) t)) = t := by
    have hgf := congrArg p (e.gf (i t))
    rw [map_sub, hpi, map_add] at hgf
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hpd,
      map_zero, sub_zero]
    rw [sub_sub, ← hgf]
    abel
  rwa [e0] at key

/-- Retracts from a homotopy equivalence: if the models of the Rouquier complexes of two words
are homotopy equivalent, the towers of all sublists of the second word are detected and so are
the towers of the proper sublists of the first word, then the tower of the first word is
detected. -/
theorem isDetected_bsOn_of_htpyEquiv (N : ℕ) (x x' : List (Fin (n - 1) × Bool))
    (e : HtpyEquiv (rouquierModel k n x) (rouquierModel k n x'))
    (h' : ∀ u : List (Fin (n - 1)), u.Sublist (x'.map Prod.fst) →
      (bsOn u (regular k n)).IsDetected N)
    (h : ∀ u : List (Fin (n - 1)), u.Sublist (x.map Prod.fst) → u ≠ x.map Prod.fst →
      (bsOn u (regular k n)).IsDetected N) :
    (bsOn (x.map Prod.fst) (regular k n)).IsDetected N := by
  obtain ⟨e⟩ := e
  have hT : IsDetectedSummand N (bsOn (x.map Prod.fst) (regular k n)) (rouquierModel k n x) :=
    isDetectedSummand_bsOn_modelOn N (regular k n) rfl x [] h
  exact hT.isDetected_of_htpyData e (isDetected_bsOn_modelOn N (regular k n) x' [] h')

end BimoduleComplex

end Soergel
