/-
The acyclic complement of a smaller space of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Existence

/-!
# The splitting given by a reduction

For a reduction of `W` to `W'` the coefficient vectors of `W` are those of `W'` and an acyclic
complex, the vectors killed by the dual matrix of the reduction.  The latter has a homogeneous
basis made of vectors `u` and their differentials.

## Main definitions

* `QuantisationTheory.BVBFV.Splitting`: such a basis of the coefficient vectors.

## Main results

* `QuantisationTheory.BVBFV.exists_splitting`: every reduction has one.
* `QuantisationTheory.BVBFV.Splitting.coord_eq_zero`: the dual basis is homogeneous.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ}

/-- The coordinates in the smaller space of a vector of coefficients. -/
def projection (M : Bool → W'.Res → W.Res → ℝ) : (W.Res → ℝ) →ₗ[ℝ] W'.Res → ℝ :=
  LinearMap.pi fun t => ∑ r, M false t r • LinearMap.proj r

theorem projection_apply (a : W.Res → ℝ) (t : W'.Res) :
    projection M a t = ∑ r, a r * M false t r := by
  simp [projection, mul_comm]

/-- The image in the larger space of a vector of coefficients. -/
def embedding (M : Bool → W'.Res → W.Res → ℝ) : (W'.Res → ℝ) →ₗ[ℝ] W.Res → ℝ :=
  LinearMap.pi fun r => ∑ t, M true t r • LinearMap.proj t

theorem embedding_apply (a : W'.Res → ℝ) (r : W.Res) :
    embedding M a r = ∑ t, a t * M true t r := by
  simp [embedding, mul_comm]

/-- The part of a vector of one degree. -/
def degreePart (W : ResidualSpace P) (p : ℕ) : (W.Res → ℝ) →ₗ[ℝ] W.Res → ℝ :=
  LinearMap.pi fun r => if W.deg r = p then LinearMap.proj r else 0

theorem degreePart_apply (p : ℕ) (a : W.Res → ℝ) (r : W.Res) :
    degreePart W p a r = if W.deg r = p then a r else 0 := by
  by_cases h : W.deg r = p <;> simp [degreePart, h]

theorem isHomogeneous_degreePart (p : ℕ) (a : W.Res → ℝ) :
    IsHomogeneous W p (degreePart W p a) := fun r hr => by rw [degreePart_apply, if_neg hr]

theorem sum_degreePart (a : W.Res → ℝ) :
    ∑ p ∈ Finset.range (n + 2), degreePart W p a = a := by
  funext r
  simp [Finset.sum_apply, degreePart_apply, Finset.sum_ite_eq, Finset.mem_range,
    Nat.lt_succ_iff.2 (W.deg_le r)]

/-- The part of degree `p + 1` of a differential is that of the part of degree `p`. -/
theorem differentialA_degreePart (p : ℕ) (a : W.Res → ℝ) :
    differentialA W (degreePart W p a) = degreePart W (p + 1) (differentialA W a) := by
  funext s
  rw [degreePart_apply, differentialA_apply]
  by_cases hs : W.deg s = p + 1
  · rw [if_pos hs, differentialA_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : W.deg r = p
    · rw [degreePart_apply, if_pos hr]
    · rw [W.differential_eq_zero r s (by omega), mul_zero, mul_zero]
  · rw [if_neg hs]
    exact Finset.sum_eq_zero fun r _ => by
      by_cases hr : W.deg r = p
      · rw [W.differential_eq_zero r s (by omega), mul_zero]
      · rw [degreePart_apply, if_neg hr, zero_mul]

section Reduction

variable (hM : IsResidualReduction W W' M)

include hM

/-- The coordinates of an image are the coefficients. -/
theorem projection_embedding (a : W'.Res → ℝ) : projection M (embedding M a) = a := by
  funext t
  rw [projection_apply]
  simp only [embedding_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hM.2.1]
  simp

/-- The image commutes with the differentials. -/
theorem differentialA_embedding (a : W'.Res → ℝ) :
    differentialA W (embedding M a) = embedding M (differentialA W' a) := by
  funext s
  rw [differentialA_apply, embedding_apply]
  simp only [embedding_apply, differentialA_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun u t => a t * (W'.differential t u * M true u s))]
  simp only [← Finset.mul_sum, hM.2.2.1]

/-- The coordinates commute with the differentials. -/
theorem projection_differentialA (a : W.Res → ℝ) :
    projection M (differentialA W a) = differentialA W' (projection M a) := by
  funext t
  rw [projection_apply, differentialA_apply]
  simp only [projection_apply, differentialA_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm,
    Finset.sum_comm (f := fun u r => a r * (M false u r * W'.differential u t))]
  simp only [← Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => congrArg (a s * ·) ?_
  simp only [mul_comm (W.differential s _), mul_comm (M false _ s)]
  exact hM.2.2.2.1 t s

/-- An image keeps the degree. -/
theorem isHomogeneous_embedding {q : ℕ} {a : W'.Res → ℝ} (ha : IsHomogeneous W' q a) :
    IsHomogeneous W q (embedding M a) := fun r hr => by
  rw [embedding_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : W'.deg t = q
  · rw [hM.1 true t r (ht ▸ hr), mul_zero]
  · rw [ha t ht, zero_mul]

/-- Coordinates keep the degree. -/
theorem isHomogeneous_projection {q : ℕ} {a : W.Res → ℝ} (ha : IsHomogeneous W q a) :
    IsHomogeneous W' q (projection M a) := fun t ht => by
  rw [projection_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hr : W.deg r = q
  · rw [hM.1 false t r (by omega), mul_zero]
  · rw [ha r hr, zero_mul]

/-- A cycle of the smaller space and its image have the same class. -/
theorem classA_embedding {q : ℕ} (a : cycles W' q) :
    ∃ h : embedding M a.1 ∈ cycles W q,
      P.classA q (cycleForm W q ⟨_, h⟩) = P.classA q (cycleForm W' q a) := by
  refine ⟨⟨isHomogeneous_embedding hM a.2.1, by rw [differentialA_embedding hM, a.2.2, map_zero]⟩,
    ?_⟩
  refine hM.2.2.2.2.1 q a.1 _ _ a.2.1 fun x w => ⟨formA_apply W' q a.1 x w, ?_⟩
  refine (formA_apply W q _ x w).trans (Finset.sum_congr rfl fun r _ => ?_)
  exact congrArg (· * _) (embedding_apply a.1 r)

/-- **The complement is acyclic.** -/
theorem exists_primitive_of_projection_eq_zero {q : ℕ} {a : W.Res → ℝ} (ha : a ∈ cycles W q)
    (h : projection M a = 0) :
    ∃ c : W.Res → ℝ, (∀ r, W.deg r + 1 ≠ q → c r = 0) ∧ projection M c = 0 ∧
      differentialA W c = a := by
  obtain ⟨a', ha'⟩ :=
    surjective_classA_cycleForm W' q (P.classA q (cycleForm W q ⟨a, ha⟩))
  obtain ⟨hmem, heq⟩ := classA_embedding hM a'
  obtain ⟨c, hc⟩ := W.exists_primitive q (a - embedding M a'.1)
    (cycleForm W q ((⟨a, ha⟩ : cycles W q) - (⟨embedding M a'.1, hmem⟩ : cycles W q)))
    (fun r hr => by rw [Pi.sub_apply, ha.1 r hr, hmem.1 r hr, sub_zero])
    (fun x w => formA_apply W q _ x w) (by
      rw [map_sub, map_sub, heq, sub_eq_zero]
      exact ha'.symm)
  have hcd : differentialA W c = a - embedding M a'.1 :=
    funext fun s => (differentialA_apply W c s).trans (hc s)
  let c₀ := c - embedding M (projection M c)
  have hp : projection M c₀ = 0 := by rw [map_sub, projection_embedding hM, sub_self]
  have hd : differentialA W c₀ = a := by
    rw [map_sub, differentialA_embedding hM, ← projection_differentialA hM, hcd, map_sub,
      h, projection_embedding hM, zero_sub, map_neg]
    abel
  cases q with
  | zero =>
    refine ⟨0, fun r _ => rfl, map_zero _, ?_⟩
    rw [map_zero]
    funext s
    by_cases hs : W.deg s = 0
    · rw [← hd, differentialA_apply]
      exact (Finset.sum_eq_zero fun r _ => by
        rw [W.differential_eq_zero r s (by omega), mul_zero]).symm
    · exact (ha.1 s hs).symm
  | succ q =>
    refine ⟨degreePart W q c₀, fun r hr => by rw [degreePart_apply, if_neg (by omega)], ?_, ?_⟩
    · funext t
      rw [projection_apply, Pi.zero_apply]
      by_cases ht : W'.deg t = q
      · refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_)
          ((projection_apply c₀ t).symm.trans (congrFun hp t))
        by_cases hr : W.deg r = q
        · rw [degreePart_apply, if_pos hr]
        · rw [hM.1 false t r (ht ▸ hr), mul_zero, mul_zero]
      · refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hr : W.deg r = q
        · rw [hM.1 false t r (by omega), mul_zero]
        · rw [degreePart_apply, if_neg hr, zero_mul]
    · rw [differentialA_degreePart, hd]
      funext s
      rw [degreePart_apply]
      by_cases hs : W.deg s = q + 1
      · rw [if_pos hs]
      · rw [if_neg hs, ha.1 s hs]

end Reduction

/-- A **splitting** of the coefficient vectors of `W` along a reduction: a homogeneous basis made
of the images of the coordinates of `W'`, of vectors in the complement and of their
differentials. -/
structure Splitting (W W' : ResidualSpace P) (M : Bool → W'.Res → W.Res → ℝ) where
  /-- The index of the vectors in the complement. -/
  Index : Type
  /-- There are finitely many. -/
  [fintypeIndex : Fintype Index]
  /-- Their degrees. -/
  degree : Index → ℕ
  /-- The basis. -/
  basis : Basis (W'.Res ⊕ Index ⊕ Index) ℝ (W.Res → ℝ)
  /-- It begins with the images. -/
  basis_inl : ∀ t, basis (Sum.inl t) = M true t
  /-- Its dual begins with the dual images. -/
  coord_inl : ∀ t r, basis.coord (Sum.inl t) (Pi.single r 1) = M false t r
  /-- The vectors of the complement are homogeneous. -/
  homogeneous : ∀ u, IsHomogeneous W (degree u) (basis (Sum.inr (Sum.inl u)))
  /-- The last vectors are their differentials. -/
  differential_basis : ∀ u,
    differentialA W (basis (Sum.inr (Sum.inl u))) = basis (Sum.inr (Sum.inr u))

instance (S : Splitting W W' M) : Fintype S.Index := S.fintypeIndex

/-- The degree of a basis vector of a splitting. -/
def Splitting.basisDegree (S : Splitting W W' M) : W'.Res ⊕ S.Index ⊕ S.Index → ℕ :=
  Sum.elim W'.deg (Sum.elim S.degree fun u => S.degree u + 1)

section Existence

variable (M) in
/-- The homogeneous vectors of degree `p` in the complement. -/
def complementPart (p : ℕ) : Submodule ℝ (W.Res → ℝ) where
  carrier := {a | IsHomogeneous W p a ∧ projection M a = 0}
  add_mem' := fun h h' => ⟨fun r hr => by simp [h.1 r hr, h'.1 r hr], by
    rw [map_add, h.2, h'.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, map_zero _⟩
  smul_mem' := fun c _ h => ⟨fun r hr => by simp [h.1 r hr], by rw [map_smul, h.2, smul_zero]⟩

/-- **Every reduction has a splitting.** -/
theorem exists_splitting (hM : IsResidualReduction W W' M) : Nonempty (Splitting W W' M) := by
  have hE : ∀ p, ∃ E : Submodule ℝ (W.Res → ℝ), E ≤ complementPart M p ∧
      E ⊓ LinearMap.ker (differentialA W) = ⊥ ∧
      complementPart M p ≤ E ⊔ (complementPart M p ⊓ LinearMap.ker (differentialA W)) := fun p => by
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl
      ((LinearMap.ker (differentialA W)).comap (complementPart M p).subtype)
    refine ⟨C.map (complementPart M p).subtype, Submodule.map_subtype_le _ _, ?_, fun a ha => ?_⟩
    · refine (Submodule.eq_bot_iff _).2 ?_
      rintro a ⟨⟨c, hc, rfl⟩, hk⟩
      rw [(Submodule.disjoint_def.1 hC.disjoint) c hk hc, map_zero]
    · obtain ⟨k, hk, c, hc, hkc⟩ :=
        Submodule.mem_sup.1 (hC.sup_eq_top.ge (Submodule.mem_top (x := (⟨a, ha⟩ : complementPart M p))))
      exact Submodule.mem_sup.2 ⟨c.1, ⟨c, hc, rfl⟩, k.1, ⟨k.2, hk⟩,
        (add_comm _ _).trans (congrArg Subtype.val hkc)⟩
  choose E hEle hEker hEspan using hE
  let U := Σ p : Fin (n + 2), Fin (finrank ℝ (E p))
  let u : U → W.Res → ℝ := fun i => (Module.finBasis ℝ (E i.1) i.2).1
  have hu : ∀ i, IsHomogeneous W (i.1 : ℕ) (u i) ∧ projection M (u i) = 0 :=
    fun i => hEle _ (Module.finBasis ℝ (E i.1) i.2).2
  let v : W'.Res ⊕ U ⊕ U → W.Res → ℝ :=
    Sum.elim (M true) (Sum.elim u fun i => differentialA W (u i))
  have hMt : ∀ t, M true t = embedding M (Pi.single t 1) := fun t => funext fun r => by
    simp [embedding_apply, Pi.single_apply, Finset.sum_ite_eq']
  have hπ : ∀ i, projection M (v i) =
      Sum.elim (fun t => Pi.single t (1 : ℝ)) (fun _ => 0) i := by
    rintro (t | i | i)
    · show projection M (M true t) = _
      rw [hMt, projection_embedding hM]; rfl
    · exact (hu i).2
    · show projection M (differentialA W (u i)) = _
      rw [projection_differentialA hM, (hu i).2, map_zero]; rfl
  have key : ∀ β : U → ℝ, differentialA W (∑ i, β i • u i) = 0 → β = 0 := fun β h => by
    funext i
    obtain ⟨p, j⟩ := i
    have hpart : degreePart W p (∑ i, β i • u i) =
        ((∑ j, β ⟨p, j⟩ • Module.finBasis ℝ (E p) j : E p) : W.Res → ℝ) := by
      rw [map_sum, AddSubmonoidClass.coe_finsetSum, Fintype.sum_sigma,
        Finset.sum_eq_single p ?_ fun h => absurd (Finset.mem_univ p) h]
      · refine Finset.sum_congr rfl fun j _ => funext fun r => ?_
        by_cases hr : W.deg r = p
        · simp [degreePart_apply, hr, u]
        · have h0 := (hu ⟨p, j⟩).1 r hr
          simp only [u] at h0
          simp [degreePart_apply, hr, h0]
      · intro p' _ hp'
        refine Finset.sum_eq_zero fun j _ => funext fun r => ?_
        by_cases hr : W.deg r = p
        · have h0 := (hu ⟨p', j⟩).1 r fun e => hp' (Fin.ext (e.symm.trans hr))
          simp [degreePart_apply, hr, h0]
        · simp [degreePart_apply, hr]
    have hz := (Submodule.eq_bot_iff _).1 (hEker p) (degreePart W p (∑ i, β i • u i))
      ⟨hpart ▸ Subtype.coe_prop _, LinearMap.mem_ker.2 (by
        rw [differentialA_degreePart, h, map_zero])⟩
    rw [hpart] at hz
    exact Fintype.linearIndependent_iff.1 (Module.finBasis ℝ (E p)).linearIndependent
      (fun j => β ⟨p, j⟩) (Subtype.ext hz) j
  have hli : LinearIndependent ℝ v := Fintype.linearIndependent_iff.2 fun g hg => by
    have hα : ∀ t, g (Sum.inl t) = 0 := fun t => by
      have := congrFun (congrArg (projection M) hg) t
      simpa [map_sum, hπ, Fintype.sum_sum_type, Finset.sum_apply, Pi.single_apply] using this
    have hsum : (∑ i : U, g (Sum.inr (Sum.inl i)) • u i) +
        differentialA W (∑ i : U, g (Sum.inr (Sum.inr i)) • u i) = 0 := by
      rw [map_sum]
      simpa [Fintype.sum_sum_type, hα, v, map_smul] using hg
    have hβ : (fun i : U => g (Sum.inr (Sum.inl i))) = 0 := key _ (by
      simpa [map_add, differentialA_differentialA] using congrArg (differentialA W) hsum)
    have hγ : (fun i : U => g (Sum.inr (Sum.inr i))) = 0 := key _ (by
      simpa [congrFun hβ] using hsum)
    rintro (t | i | i)
    exacts [hα t, congrFun hβ i, congrFun hγ i]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := fun a _ => by
    set S := Submodule.span ℝ (Set.range v)
    have hlast : ∀ i : U, differentialA W (u i) ∈ S :=
      fun i => Submodule.subset_span ⟨Sum.inr (Sum.inr i), rfl⟩
    have hfirst : ∀ i : U, u i ∈ S := fun i => Submodule.subset_span ⟨Sum.inr (Sum.inl i), rfl⟩
    have hle : ∀ p : Fin (n + 2), ∀ {f : (W.Res → ℝ) →ₗ[ℝ] W.Res → ℝ},
        (∀ i, f (u i) ∈ S) → ∀ x ∈ E p, f x ∈ S := fun p f hf x hx => by
      have := (Module.finBasis ℝ (E p)).sum_repr ⟨x, hx⟩
      rw [show x = ((∑ j, (Module.finBasis ℝ (E p)).repr ⟨x, hx⟩ j •
        Module.finBasis ℝ (E p) j : E p) : W.Res → ℝ) by rw [this],
        AddSubmonoidClass.coe_finsetSum, map_sum]
      exact Submodule.sum_mem _ fun j _ => by
        rw [SetLike.val_smul, map_smul]; exact S.smul_mem _ (hf ⟨p, j⟩)
    rw [← sum_degreePart a]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [Finset.mem_range] at hp
    have hemb : embedding M (projection M (degreePart W p a)) ∈ S := by
      rw [show embedding M (projection M (degreePart W p a)) =
        ∑ t, projection M (degreePart W p a) t • M true t from funext fun r => by
          simp [embedding_apply]]
      exact Submodule.sum_mem _ fun t _ =>
        S.smul_mem _ (Submodule.subset_span ⟨Sum.inl t, rfl⟩)
    have hK : degreePart W p a - embedding M (projection M (degreePart W p a)) ∈
        complementPart M p :=
      ⟨fun r hr => by
        rw [Pi.sub_apply, isHomogeneous_degreePart p a r hr,
          isHomogeneous_embedding hM (isHomogeneous_projection hM (isHomogeneous_degreePart p a))
            r hr, sub_zero],
        by rw [map_sub, projection_embedding hM, sub_self]⟩
    obtain ⟨x, hx, k, ⟨hk, hk'⟩, hxk⟩ := Submodule.mem_sup.1 (hEspan p hK)
    obtain ⟨c, hc, hcπ, hcd⟩ :=
      exists_primitive_of_projection_eq_zero hM ⟨hk.1, LinearMap.mem_ker.1 hk'⟩ hk.2
    have hkS : k ∈ S := by
      cases p with
      | zero =>
        rw [← hcd, show c = 0 from funext fun r => hc r (by omega), map_zero]
        exact zero_mem _
      | succ p =>
        obtain ⟨y, hy, l, ⟨_, hl⟩, rfl⟩ := Submodule.mem_sup.1
          (hEspan p ⟨fun r hr => hc r (by omega), hcπ⟩)
        rw [← hcd, map_add, LinearMap.mem_ker.1 hl, add_zero]
        exact hle ⟨p, by omega⟩ hlast y hy
    have : degreePart W p a =
        x + k + embedding M (projection M (degreePart W p a)) := by rw [hxk]; abel
    rw [this]
    exact S.add_mem (S.add_mem (hle ⟨p, hp⟩ (f := LinearMap.id) hfirst x hx) hkS) hemb
  let G := Basis.mk hli hsp
  have hG : ∀ i, G i = v i := fun i => Basis.mk_apply hli hsp i
  refine ⟨{ Index := U, degree := fun i => (i.1 : ℕ), basis := G, basis_inl := fun t => hG _,
            coord_inl := fun t r => ?_, homogeneous := fun i => by rw [hG]; exact (hu i).1,
            differential_basis := fun i => by rw [hG, hG]; rfl }⟩
  have h : G.coord (Sum.inl t) = (LinearMap.proj t).comp (projection M) := G.ext fun i => by
    rw [LinearMap.comp_apply, LinearMap.proj_apply, hG, hπ, ← hG, Basis.coord_apply,
      Basis.repr_self]
    rcases i with t' | i | i <;> simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  rw [h]
  simp [projection_apply, Pi.single_apply, Finset.sum_ite_eq']

end Existence

namespace Splitting

variable (hM : IsResidualReduction W W' M) (S : Splitting W W' M)

include hM

/-- The basis is homogeneous. -/
theorem isHomogeneous_basis (i : W'.Res ⊕ S.Index ⊕ S.Index) :
    IsHomogeneous W (S.basisDegree i) (S.basis i) := by
  rcases i with t | u | u
  · rw [S.basis_inl]; exact fun r hr => hM.1 true t r hr
  · exact S.homogeneous u
  · rw [← S.differential_basis]
    exact isHomogeneous_differentialA W (S.homogeneous u)

/-- **The dual basis is homogeneous.** -/
theorem coord_eq_zero (i : W'.Res ⊕ S.Index ⊕ S.Index) (r : W.Res)
    (h : W.deg r ≠ S.basisDegree i) : S.basis.coord i (Pi.single r 1) = 0 := by
  have hd : (S.basis.coord i).comp (degreePart W (W.deg r)) =
      (if S.basisDegree i = W.deg r then (1 : ℝ) else 0) • S.basis.coord i :=
    S.basis.ext fun j => by
      have hj : degreePart W (W.deg r) (S.basis j) =
          if S.basisDegree j = W.deg r then S.basis j else 0 := funext fun s => by
        rw [degreePart_apply]
        by_cases hs : S.basisDegree j = W.deg r
        · rw [if_pos hs]
          by_cases h' : W.deg s = W.deg r
          · rw [if_pos h']
          · rw [if_neg h', S.isHomogeneous_basis hM j s (hs ▸ h')]
        · rw [if_neg hs, Pi.zero_apply]
          by_cases h' : W.deg s = W.deg r
          · rw [if_pos h', S.isHomogeneous_basis hM j s (fun e => hs (e.symm.trans h'))]
          · rw [if_neg h']
      rw [LinearMap.comp_apply, hj, apply_ite (S.basis.coord i), map_zero, LinearMap.smul_apply,
        smul_eq_mul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
  have e := LinearMap.congr_fun hd (Pi.single r 1)
  rw [LinearMap.comp_apply, show degreePart W (W.deg r) (Pi.single r (1 : ℝ)) = Pi.single r 1 from
    funext fun s => by
      rw [degreePart_apply]
      by_cases hs : s = r
      · subst hs; rw [if_pos rfl]
      · simp [Pi.single_eq_of_ne hs],
    if_neg (Ne.symm h), zero_smul] at e
  exact e

end Splitting

end QuantisationTheory.BVBFV
