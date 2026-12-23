/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.ReindexForms
import Canon.MatrixFactorization.Equivariant.Square

/-!
# Spaces seen in one rank more

Forgetting the first row and column is a homomorphism of the Borel subgroups of rank `n + 1` and
`n`.  A space of rank `n` is so a space of rank `n + 1`, on which the roots of the first row act
trivially, and a factorization on it is one of rank `n + 1`, whose forms only involve the roots of
the other rows.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.borelDropFirst`: forgetting the first row and column.
* `MatrixFactorization.BorelSpace.inflate`: the space in one rank more.
* `MatrixFactorization.BorelSpace.inflateObj`: a factorization in one rank more.

## Main results

* `MatrixFactorization.BorelSpace.totalOp_inflate`: the total operators agree.
-/

noncomputable section

open Matrix

namespace MatrixFactorization

variable {n ℓ : ℕ}

/-- Without the first row and column a product with an upper triangular matrix is the product. -/
theorem submatrix_succ_mul {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hA : ∀ i : Fin n, A i.succ 0 = 0) :
    (A * B).submatrix Fin.succ Fin.succ =
      A.submatrix Fin.succ Fin.succ * B.submatrix Fin.succ Fin.succ := by
  ext i j
  simp [mul_apply, Fin.sum_univ_succ, hA i]

/-- The inverse of a matrix whose first column vanishes below the diagonal is of the same kind. -/
theorem inv_succ_zero {g : GL (Fin (n + 1)) ℂ} (hg : ∀ i : Fin n, g.val i.succ 0 = 0) (i : Fin n) :
    (g⁻¹).val i.succ 0 = 0 := by
  have h : ∀ k, ((g⁻¹).val * g.val) k 0 = (g⁻¹).val k 0 * g.val 0 0 := fun k => by
    simp [mul_apply, Fin.sum_univ_succ, hg]
  simp only [Units.inv_mul] at h
  have h00 : g.val 0 0 ≠ 0 := fun e => by simpa [e] using h 0
  exact (mul_eq_zero.1 (by simpa using (h i.succ).symm)).resolve_right h00

/-- An invertible matrix whose first column vanishes below the diagonal, without its first row and
column. -/
def blockUnit (g : GL (Fin (n + 1)) ℂ) (hg : ∀ i : Fin n, g.val i.succ 0 = 0) : GL (Fin n) ℂ where
  val := g.val.submatrix Fin.succ Fin.succ
  inv := (g⁻¹).val.submatrix Fin.succ Fin.succ
  val_inv := by rw [← submatrix_succ_mul hg, Units.mul_inv, submatrix_one _ (Fin.succ_injective _)]
  inv_val := by
    rw [← submatrix_succ_mul (inv_succ_zero hg), Units.inv_mul,
      submatrix_one _ (Fin.succ_injective _)]

/-- Forgetting the first row and column of an upper triangular matrix. -/
def borelDropFirst : borelSubgroup (n + 1) →* borelSubgroup n where
  toFun b := ⟨blockUnit b fun i => b.2 (Fin.succ_pos i),
    fun _ _ h => b.2 (Fin.succ_lt_succ_iff.2 h)⟩
  map_one' := Subtype.ext (Units.ext (submatrix_one _ (Fin.succ_injective _)))
  map_mul' b _ := Subtype.ext (Units.ext (submatrix_succ_mul fun i => b.2 (Fin.succ_pos i)))

theorem borelDropFirst_apply (b : borelSubgroup (n + 1)) (i j : Fin n) :
    (borelDropFirst b : GL (Fin n) ℂ).val i j = (b : GL (Fin (n + 1)) ℂ).val i.succ j.succ :=
  rfl

theorem borelDropFirst_borelDiag (c : Fin (n + 1) → ℂˣ) :
    borelDropFirst (borelDiag c) = borelDiag fun i => c i.succ :=
  Subtype.ext (Units.ext (submatrix_diagonal _ _ (Fin.succ_injective _)))

theorem borelDropFirst_borelTransvection_zero {j : Fin (n + 1)} (h : 0 < j) (t : ℂ) :
    borelDropFirst (borelTransvection 0 j h t) = 1 :=
  Subtype.ext <| Units.ext <| Matrix.ext fun p q => by
    rw [borelDropFirst_apply]
    simp [transvection, one_apply, (Fin.succ_ne_zero p).symm]

theorem borelDropFirst_borelTransvection_succ {i j : Fin n} (h : i < j) (t : ℂ) :
    borelDropFirst (borelTransvection i.succ j.succ (Fin.succ_lt_succ_iff.2 h) t) =
      borelTransvection i j h t :=
  Subtype.ext <| Units.ext <| Matrix.ext fun p q => by
    rw [borelDropFirst_apply]
    simp [transvection, one_apply, single_apply]

/-- A root with its row and column counted in one rank more. -/
def Root.succ (a : Root n ℓ) : Root (n + 1) ℓ :=
  ⟨a.copy, a.row.succ, a.col.succ, Fin.succ_lt_succ_iff.2 a.row_lt_col⟩

theorem Root.succ_injective : Function.Injective (Root.succ (n := n) (ℓ := ℓ)) := fun _ _ h => by
  obtain ⟨h₁, h₂, h₃⟩ := Root.ext_iff.1 h
  exact Root.ext h₁ (Fin.succ_injective _ h₂) (Fin.succ_injective _ h₃)

theorem Root.exists_succ_eq {r : Root (n + 1) ℓ} (h : r.row ≠ 0) :
    ∃ a : Root n ℓ, a.succ = r := by
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 h
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2
    (Fin.ne_zero_of_lt (lt_of_le_of_lt (Fin.zero_le _) r.row_lt_col))
  exact ⟨⟨r.copy, i, j, Fin.succ_lt_succ_iff.1 (hi ▸ hj ▸ r.row_lt_col)⟩, Root.ext rfl hi hj⟩

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- Forgetting the first row and column in each copy. -/
def dropHom (G : Type) [Group G] (n ℓ : ℕ) : EquivGroup G (n + 1) ℓ →* EquivGroup G n ℓ where
  toFun h := (h.1, fun k => borelDropFirst (h.2.1 k), h.2.2)
  map_one' := Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDropFirst) rfl)
  map_mul' _ _ := Prod.ext rfl (Prod.ext (funext fun _ => map_mul borelDropFirst _ _) rfl)

/-- Forgetting the first entry of the torus in each copy. -/
def dropStrong (G : Type) [Group G] (n ℓ : ℕ) : StrongGroup G (n + 1) ℓ →* StrongGroup G n ℓ where
  toFun s := (s.1, fun k i => s.2.1 k i.succ, s.2.2)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem dropHom_strongIncl (s : StrongGroup G (n + 1) ℓ) :
    dropHom G n ℓ (strongIncl G (n + 1) ℓ s) = strongIncl G n ℓ (dropStrong G n ℓ s) :=
  Prod.ext rfl (Prod.ext (funext fun k => borelDropFirst_borelDiag (s.2.1 k)) rfl)

theorem dropHom_rootSubgroup_succ (a : Root n ℓ) (t : ℂ) :
    dropHom G n ℓ (rootSubgroup a.succ t) = rootSubgroup a t := by
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
  show borelDropFirst (Function.update (1 : Fin ℓ → borelSubgroup (n + 1)) a.copy _ k) =
    Function.update (1 : Fin ℓ → borelSubgroup n) a.copy _ k
  by_cases hk : k = a.copy
  · subst hk
    simp [Root.succ, borelDropFirst_borelTransvection_succ a.row_lt_col]
  · simp [hk]

theorem dropHom_rootSubgroup_zero {r : Root (n + 1) ℓ} (hr : r.row = 0) (t : ℂ) :
    dropHom G n ℓ (rootSubgroup r t) = 1 := by
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
  show borelDropFirst (Function.update (1 : Fin ℓ → borelSubgroup (n + 1)) r.copy _ k) = 1
  by_cases hk : k = r.copy
  · subst hk
    obtain ⟨c, i, j, h⟩ := r
    obtain rfl : i = 0 := hr
    simp [borelDropFirst_borelTransvection_zero h]
  · simp [hk]

theorem dropHom_regular {a : EquivGroup G n ℓ → ℂ} (ha : a ∈ equivGroupRing R₀ n ℓ) :
    (fun h => a (dropHom G n ℓ h)) ∈ equivGroupRing R₀ (n + 1) ℓ := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨b, hb, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hx
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨b, hb, rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr
        ⟨(p.1, p.2.1.succ, p.2.2.succ), rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨(p.1, p.2.succ), rfl⟩))
    · refine Algebra.subset_adjoin (Or.inr ?_)
      rcases hx with rfl | rfl | rfl | rfl <;> simp [dropHom]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

namespace BorelSpace

variable (S : BorelSpace G R₀ n ℓ)

/-- The space in one rank more. -/
@[reducible]
def inflate : BorelSpace G R₀ (n + 1) ℓ where
  Point := S.Point
  action := MulAction.compHom S.Point (dropHom G n ℓ)
  ring := S.ring
  regular_inv := S.regular_inv
  regular_smul a ha := by
    suffices ∀ f ∈ prodRing (equivGroupRing R₀ n ℓ) S.ring,
        (fun p : EquivGroup G (n + 1) ℓ × S.Point => f (dropHom G n ℓ p.1, p.2)) ∈
          prodRing (equivGroupRing R₀ (n + 1) ℓ) S.ring from
      this _ (S.regular_smul a ha)
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
      · exact fst_mem_prodRing (dropHom_regular hc)
      · exact snd_mem_prodRing hc
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

variable {S} {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (EquivGroup G n ℓ) W}

theorem inflate_smul (h : EquivGroup G (n + 1) ℓ) (z : S.inflate.Point) :
    h • z = (dropHom G n ℓ h • (show S.Point from z) : S.Point) :=
  rfl

theorem isRationalRep_inflate (hρ : IsRationalRep R₀ ρ) :
    IsRationalRep R₀ (ρ.comp (dropHom G n ℓ)) := fun v =>
  comp_mem_regularMaps (dropHom G n ℓ) (fun _ ha => dropHom_regular ha) (hρ v)

theorem mapRep_inflate (h : EquivGroup G (n + 1) ℓ) (f : S.Point → W) :
    S.inflate.mapRep (ρ.comp (dropHom G n ℓ)) h f = S.mapRep ρ (dropHom G n ℓ h) f := by
  funext z
  show ρ (dropHom G n ℓ h) (f (h⁻¹ • z)) = _
  rw [inflate_smul, map_inv]
  rfl

theorem lie_inflate_succ (a : Root n ℓ) (f : S.Point → W) :
    S.inflate.lie (ρ.comp (dropHom G n ℓ)) a.succ f = S.lie ρ a f := by
  exact congrArg curveDeriv (funext fun t =>
    (mapRep_inflate _ f).trans (by rw [dropHom_rootSubgroup_succ]))

theorem lie_inflate_zero {r : Root (n + 1) ℓ} (hr : r.row = 0) (f : S.Point → W) :
    S.inflate.lie (ρ.comp (dropHom G n ℓ)) r f = 0 := by
  refine (congrArg curveDeriv (funext fun t => ?_)).trans (curveDeriv_const f)
  exact (mapRep_inflate _ f).trans (by rw [dropHom_rootSubgroup_zero hr, map_one]; rfl)

/-- Forms in one rank more. -/
abbrev inflateForms : (Finset (Root n ℓ) → S.Point → W) →ₗ[ℂ]
    Finset (Root (n + 1) ℓ) → S.inflate.Point → W :=
  Forms.reindex Root.succ id

theorem inflateForms_mem_cochains {m : Finset (Root n ℓ) → S.Point → W}
    (hm : m ∈ S.cochains W) : inflateForms m ∈ S.inflate.cochains W := fun T => by
  rw [show inflateForms m T = ∑ A, Forms.reindexCoeff Root.succ A T • m A from
    funext fun z => by rw [Finset.sum_apply, Forms.reindex_apply]; rfl]
  exact Submodule.sum_mem _ fun A _ => Submodule.smul_mem _ _ (hm A)

theorem monomialWeight_succ {A : Finset (Root n ℓ)} {T : Finset (Root (n + 1) ℓ)}
    (h : Forms.reindexCoeff Root.succ A T ≠ 0) (s : StrongGroup G (n + 1) ℓ) :
    monomialWeight G T s = monomialWeight G A (dropStrong G n ℓ s) := by
  obtain ⟨rfl, -⟩ := Forms.eq_image_of_reindexCoeff_ne_zero _ h
  rw [monomialWeight, monomialWeight, MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply,
    Finset.prod_image Root.succ_injective.injOn]
  exact Finset.prod_congr rfl fun _ _ => rfl

/-- A homogeneous field is one in one rank more. -/
theorem isHomogeneous_inflate {ρ' : Representation ℂ (EquivGroup G n ℓ) V} {σ : W →ₗ[ℂ] W}
    {σ' : V →ₗ[ℂ] V} {p : ℤ} {f : S.Field W V} (hf : S.IsHomogeneous ρ σ ρ' σ' p f) :
    S.inflate.IsHomogeneous (ρ.comp (dropHom G n ℓ)) σ (ρ'.comp (dropHom G n ℓ)) σ' p
      (inflateForms f) := by
  have happ : ∀ T z w, inflateForms f T z w =
      ∑ A, Forms.reindexCoeff Root.succ A T • f A z w := fun T z w => by
    rw [Forms.reindex_apply]
    simp [LinearMap.sum_apply]
  refine ⟨fun T w => ?_, fun T z w => ?_, fun s T z w => ?_⟩
  · rw [show (fun z => inflateForms f T z w) =
        ∑ A, Forms.reindexCoeff Root.succ A T • fun z => f A z w from
      funext fun z => by rw [Finset.sum_apply, happ]; rfl]
    exact Submodule.sum_mem _ fun A _ => Submodule.smul_mem _ _ (hf.regular A w)
  · simp only [happ, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h : Forms.reindexCoeff Root.succ A T = 0
    · simp [h]
    · rw [_root_.map_smul, hf.parity, (Forms.eq_image_of_reindexCoeff_ne_zero _ h).2, smul_comm]
  · simp only [happ, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h : Forms.reindexCoeff Root.succ A T = 0
    · simp [h]
    · rw [_root_.map_smul, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_comp,
        Function.comp_apply, inflate_smul, dropHom_strongIncl, hf.equivariant,
        monomialWeight_succ h, smul_comm]
      rfl

/-- The differentials agree. -/
theorem ce_inflate (hρ : IsRationalRep R₀ ρ) {M : Finset (Root n ℓ) → S.Point → W}
    (hM : M ∈ S.cochains W) :
    S.inflate.ce (ρ.comp (dropHom G n ℓ)) (inflateForms M) = inflateForms (S.ce ρ M) := by
  have hρ' := isRationalRep_inflate hρ
  have hsum : ∀ {α : Type} (s : Finset α) (x : α → Finset (Root n ℓ) → S.Point → W),
      (∀ i ∈ s, x i ∈ S.cochains W) →
      (∀ i ∈ s, S.inflate.ce (ρ.comp (dropHom G n ℓ)) (inflateForms (x i)) =
        inflateForms (S.ce ρ (x i))) →
      S.inflate.ce (ρ.comp (dropHom G n ℓ)) (inflateForms (∑ i ∈ s, x i)) =
        inflateForms (S.ce ρ (∑ i ∈ s, x i)) := by
    intro α s x hx he
    classical
    induction s using Finset.induction with
    | empty => simp [ce, ceOn_zero hρ, ceOn_zero hρ']
    | insert i s hi ih =>
      have hi' := hx i (Finset.mem_insert_self i s)
      have hs : ∑ j ∈ s, x j ∈ S.cochains W :=
        Submodule.sum_mem _ fun j hj => hx j (Finset.mem_insert_of_mem hj)
      have hr := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
        fun j hj => he j (Finset.mem_insert_of_mem hj)
      have hq := he i (Finset.mem_insert_self i s)
      simp only [ce] at hr hq ⊢
      rw [Finset.sum_insert hi, map_add, ceOn_add hρ' (inflateForms_mem_cochains hi')
        (inflateForms_mem_cochains hs), ceOn_add hρ hi' hs, map_add, hq, hr]
  rw [← Forms.sum_single M]
  refine hsum _ _ (fun A _ => single_mem_cochains _ (hM A)) fun A _ => ?_
  suffices h : ∀ (A : Finset (Root n ℓ)) (f : S.Point → W), f ∈ regularMaps S.ring W →
      S.inflate.ce (ρ.comp (dropHom G n ℓ)) (inflateForms (Forms.single A f)) =
        inflateForms (S.ce ρ (Forms.single A f)) from h A _ (hM A)
  intro A
  induction A using Finset.induction with
  | empty =>
    intro f hf
    simp only [ce, inflateForms]
    rw [Forms.reindex_single_empty, ceOn_single_empty, ceOn_single_empty, map_sum]
    simp only [Finset.mem_univ, Finset.filter_true, Forms.reindex_ext, Forms.reindex_single_empty]
    symm
    refine Finset.sum_bij_ne_zero (fun a _ _ => a.succ) (fun _ _ _ => Finset.mem_univ _)
      (fun _ _ _ _ _ _ h => Root.succ_injective h) (fun r _ hr => ?_) fun a _ _ => ?_
    · by_cases h0 : r.row = 0
      · refine absurd ?_ hr
        rw [show S.inflate.lie (ρ.comp (dropHom G n ℓ)) r (fun z => f (id z)) = 0 from
          lie_inflate_zero h0 f]
        rw [show Forms.single (∅ : Finset (Root (n + 1) ℓ)) (0 : S.Point → W) = 0 from
          funext fun T => by by_cases hT : T = ∅ <;>
              simp [hT, Forms.single_apply_self, Forms.single_apply_ne],
          Forms.ext_zero]
      · obtain ⟨a, rfl⟩ := Root.exists_succ_eq h0
        refine ⟨a, Finset.mem_univ _, ?_, rfl⟩
        rwa [show S.inflate.lie (ρ.comp (dropHom G n ℓ)) a.succ (fun z => f (id z)) =
          fun z => S.lie ρ a f (id z) from lie_inflate_succ a f] at hr
    · rw [show S.inflate.lie (ρ.comp (dropHom G n ℓ)) a.succ (fun z => f (id z)) =
        fun z => S.lie ρ a f (id z) from lie_inflate_succ a f]
  | insert a s ha ih =>
    intro f hf
    have hg : Forms.single s (Forms.shuffle {a} s • f) ∈ S.cochains W :=
      single_mem_cochains _ (Submodule.smul_mem _ _ hf)
    have hi := ih (Forms.shuffle {a} s • f) (Submodule.smul_mem _ _ hf)
    simp only [ce, inflateForms] at hi ⊢
    rw [Forms.single_insert ha, Forms.reindex_ext, ceOn_ext hρ a hg,
      ceOn_ext hρ' _ (inflateForms_mem_cochains hg), if_pos (Finset.mem_univ _),
      if_pos (Finset.mem_univ _), hi, map_sub, map_neg, map_sum, Forms.reindex_ext]
    congr 1
    rw [neg_inj]
    simp only [Forms.reindex_ext]
    symm
    refine Finset.sum_bij (fun j _ => (⟨j.1.succ, Fin.succ_lt_succ_iff.2 j.2.1,
        Fin.succ_lt_succ_iff.2 j.2.2⟩ :
          {i : Fin (n + 1) // a.succ.row < i ∧ i < a.succ.col}))
      (fun _ _ => Finset.mem_univ _)
      (fun i _ j _ h => Subtype.ext (Fin.succ_injective _ (congrArg Subtype.val h)))
      (fun j _ => ?_) fun j _ => rfl
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt j.2.1)
    exact ⟨⟨i, Fin.succ_lt_succ_iff.1 (hi ▸ j.2.1), Fin.succ_lt_succ_iff.1 (hi ▸ j.2.2)⟩,
      Finset.mem_univ _, Subtype.ext hi⟩

/-- The total operators agree. -/
theorem totalOp_inflate (hρ : IsRationalRep R₀ ρ) (σ : W →ₗ[ℂ] W) (d : S.Field W W)
    {M : Finset (Root n ℓ) → S.Point → W} (hM : M ∈ S.cochains W) :
    S.inflate.totalOp (ρ.comp (dropHom G n ℓ)) σ (inflateForms d) (inflateForms M) =
      inflateForms (S.totalOp ρ σ d M) := by
  rw [totalOp, totalOp, ce_inflate hρ hM, map_add, act, act, Forms.reindex_mul]

variable {F : S.Point → ℂ}

/-- A factorization in one rank more. -/
def inflateObj (X : MixedFactorization S F) : MixedFactorization S.inflate F where
  carrier := X.carrier
  rep := X.rep.comp (dropHom G n ℓ)
  rational := isRationalRep_inflate X.rational
  sign := X.sign
  sign_sign := X.sign_sign
  sign_rep _ w := X.sign_rep _ w
  diff := inflateForms X.diff
  homogeneous := isHomogeneous_inflate X.homogeneous
  filtered := by
    obtain ⟨N, Φ, h0, hN, hanti, hrep, hsign, hraise⟩ := X.filtered
    refine ⟨N, Φ, h0, hN, hanti, fun k h w hw => hrep k _ w hw, hsign, fun T hT z k w hw => ?_⟩
    simp only [inflateForms, Forms.reindex_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Submodule.sum_mem _ fun A _ => ?_
    by_cases h : Forms.reindexCoeff Root.succ A T = 0
    · rw [h, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (hraise A (fun e => hT ?_) _ k w hw)
      rw [(Forms.eq_image_of_reindexCoeff_ne_zero _ h).1, e, Finset.image_empty]
  total_total := EquivariantFactorization.total_total_of_const
    (isRationalRep_inflate X.rational) X.sign_sign
    (isHomogeneous_inflate X.homogeneous).regular (isHomogeneous_inflate X.homogeneous).parity
    fun v => by
      have hv := const_mem_cochains (S := S) (W := X.carrier) v
      have e : inflateForms (Forms.single ∅ fun _ : S.Point => v) =
          Forms.single ∅ fun _ => v := Forms.reindex_single_empty _ _ _
      rw [← e, totalOp_inflate X.rational _ _ hv]
      refine (totalOp_inflate X.rational _ _ (X.total_mem_cochains hv)).trans ?_
      refine (congrArg inflateForms (X.total_total _ hv)).trans ?_
      funext T z
      show inflateForms (S.potentialMul F (Forms.single ∅ fun _ => v)) T z =
        F z • inflateForms (Forms.single ∅ fun _ => v) T z
      rw [Forms.reindex_apply, Forms.reindex_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun A _ => smul_comm _ _ _

end BorelSpace

end MatrixFactorization
