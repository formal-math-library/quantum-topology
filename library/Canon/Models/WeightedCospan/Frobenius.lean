import Canon.Models.WeightedCospan.Surface
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

noncomputable section

namespace BordismSkeleton

open Finset

/-- Frobenius data over `k`: a linear form `ε` on a commutative `k`-algebra `A`, a finite family
`e` and a dual family `e'` with `∑ ε (x e_i) e'_i = x`. -/
structure FrobData (k A : Type) [Field k] [CommRing A] [Algebra k A] where
  /-- The index type of the two families. -/
  ι : Type
  /-- The index type is finite. -/
  [fin : Fintype ι]
  /-- The Frobenius form. -/
  ε : A →ₗ[k] k
  /-- A family of elements of `A`. -/
  e : ι → A
  /-- A family dual to `e` for `ε`, in the sense of `copair`. -/
  e' : ι → A
  /-- The copairing identity. -/
  copair : ∀ x : A, ∑ i, ε (x * e i) • e' i = x

attribute [instance] FrobData.fin

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] (D : FrobData k A)

/-- The handle element `H = ∑ e_i e'_i`. -/
def FrobData.H : A := ∑ i, D.e i * D.e' i

theorem FrobData.merge (x y : A) :
    ∑ i, D.ε (x * D.e i) * D.ε (D.e' i * y) = D.ε (x * y) := by
  have h := congrArg (fun z => D.ε (z * y)) (D.copair x)
  simpa only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul] using h

theorem FrobData.handle (x : A) : ∑ i, D.ε (x * (D.e i * D.e' i)) = D.ε (x * D.H) := by
  simp only [FrobData.H, Finset.mul_sum, map_sum]

/-- The pairing `(x, y) ↦ ε (x * y)` of a linear form `ε`. -/
def FrobData.pairing (ε : A →ₗ[k] k) : LinearMap.BilinForm k A := (LinearMap.mul k A).compr₂ ε

/-- The Frobenius data of a finite-dimensional commutative algebra with a form `ε` whose
pairing `ε (x * y)` is non-degenerate: a basis and its dual basis. -/
def FrobData.ofNondegenerate [FiniteDimensional k A] (ε : A →ₗ[k] k)
    (hε : (FrobData.pairing ε).Nondegenerate) : FrobData k A where
  ι := Fin (Module.finrank k A)
  ε := ε
  e := Module.finBasis k A
  e' := LinearMap.BilinForm.dualBasis (FrobData.pairing ε) hε (Module.finBasis k A)
  copair x := by
    conv_rhs => rw [← (LinearMap.BilinForm.dualBasis (FrobData.pairing ε) hε
      (Module.finBasis k A)).sum_repr x]
    simp only [LinearMap.BilinForm.dualBasis_repr_apply, FrobData.pairing,
      LinearMap.compr₂_apply, LinearMap.mul_apply']

section Contract

variable {P S : Type} [Fintype P] [Fintype S] [DecidableEq S]

/-- The closed-form value `∏_s ε (H ^ g s * ∏_{π p = s} a p)` of points `π : P → S` lying on
components of genus `g`, labelled by `a`. -/
def FrobData.cval (π : P → S) (g : S → ℕ) (a : P → A) : k :=
  ∏ s, D.ε (D.H ^ g s * ∏ p, if π p = s then a p else 1)

/-- Contracting a point `e_i` on `s₁` against `e'_i` on `s₀ ≠ s₁` merges the two components:
`∑ ε (x e_i) ε (e'_i y) = ε (x y)`. -/
theorem FrobData.sum_merge (f : S → A) {s₀ s₁ : S} (h : s₀ ≠ s₁) :
    ∑ i, ∏ s, D.ε (f s * ((if s₁ = s then D.e i else 1) * (if s₀ = s then D.e' i else 1))) =
      ∏ s : {s // s ≠ s₀}, D.ε (if (s : S) = s₁ then f s₁ * f s₀ else f s) := by
  have hs1 : s₁ ∈ univ.erase s₀ := mem_erase.2 ⟨h.symm, mem_univ _⟩
  rw [← Finset.prod_subtype (univ.erase s₀) (fun s => by simp)
    (fun s => D.ε (if s = s₁ then f s₁ * f s₀ else f s)), ← mul_prod_erase _ _ hs1]
  conv_lhs => enter [2, i]; rw [← mul_prod_erase univ _ (mem_univ s₀), ← mul_prod_erase _ _ hs1]
  have hrest : ∀ i, ∏ s ∈ (univ.erase s₀).erase s₁,
      D.ε (f s * ((if s₁ = s then D.e i else 1) * (if s₀ = s then D.e' i else 1))) =
      ∏ s ∈ (univ.erase s₀).erase s₁, D.ε (if s = s₁ then f s₁ * f s₀ else f s) := by
    intro i
    refine prod_congr rfl fun s hs => ?_
    obtain ⟨h1, h0⟩ : s ≠ s₁ ∧ s ≠ s₀ := by simpa using hs
    simp [h1, Ne.symm h1, Ne.symm h0]
  simp only [hrest, if_true, if_neg h, if_neg (Ne.symm h), mul_one, one_mul]
  rw [← D.merge (f s₁) (f s₀), sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm (f s₀)]; ring

/-- Contracting `e_i` against `e'_i` on one component raises its genus:
`∑ ε (x e_i e'_i) = ε (x H)`. -/
theorem FrobData.sum_handle (f : S → A) (s₀ : S) :
    ∑ i, ∏ s, D.ε (f s * ((if s₀ = s then D.e i else 1) * (if s₀ = s then D.e' i else 1))) =
      ∏ s, D.ε (if s = s₀ then f s₀ * D.H else f s) := by
  rw [← mul_prod_erase univ _ (mem_univ s₀)]
  conv_lhs => enter [2, i]; rw [← mul_prod_erase univ _ (mem_univ s₀)]
  have hrest : ∀ i, ∏ s ∈ univ.erase s₀,
      D.ε (f s * ((if s₀ = s then D.e i else 1) * (if s₀ = s then D.e' i else 1))) =
      ∏ s ∈ univ.erase s₀, D.ε (if s = s₀ then f s₀ * D.H else f s) := by
    intro i
    refine prod_congr rfl fun s hs => ?_
    simp [(mem_erase.1 hs).1, Ne.symm (mem_erase.1 hs).1]
  simp only [hrest, if_true, ← sum_mul, D.handle]

/-- The value after relabelling one point `p` by `z`: the factor of `π p` is linear in `z`. -/
theorem FrobData.cval_update [DecidableEq P] (π : P → S) (g : S → ℕ) (a : P → A) (p : P)
    (z : A) : D.cval π g (Function.update a p z) =
      D.ε (D.H ^ g (π p) * (z * ∏ q ∈ univ.erase p, if π q = π p then a q else 1)) *
        ∏ s ∈ univ.erase (π p), D.ε (D.H ^ g s * ∏ q, if π q = s then a q else 1) := by
  unfold FrobData.cval
  rw [← mul_prod_erase univ _ (mem_univ (π p))]
  congr 1
  · rw [← mul_prod_erase univ _ (mem_univ p)]
    simp only [Function.update_self, if_true]
    congr 3
    refine prod_congr rfl fun q hq => ?_
    rw [Function.update_of_ne (mem_erase.1 hq).1]
  · refine prod_congr rfl fun s hs => ?_
    congr 2
    refine prod_congr rfl fun q _ => ?_
    by_cases hqp : q = p
    · subst hqp; simp [(mem_erase.1 hs).1.symm]
    · rw [Function.update_of_ne hqp]

/-- Gluing law for one pair of boundary points `inr true`, `inr false` of a closed form lying on
the same component: contracting them against the dual bases raises that genus by one. -/
theorem FrobData.cval_contract_handle (π : P ⊕ Bool → S) (g : S → ℕ) (a : P → A)
    (h : π (.inr false) = π (.inr true)) :
    ∑ i, D.cval π g (Sum.elim a fun t => if t then D.e i else D.e' i) =
      D.cval (π ∘ Sum.inl) (Function.update g (π (.inr true)) (g (π (.inr true)) + 1)) a := by
  have key := D.sum_handle (fun s => D.H ^ g s * ∏ p, if π (.inl p) = s then a p else 1)
    (π (.inr true))
  unfold FrobData.cval
  refine ((sum_congr rfl fun i _ => prod_congr rfl fun s _ => ?_).trans key).trans
    (prod_congr rfl fun s _ => ?_)
  · congr 1
    rw [Fintype.prod_sum_type, Fintype.prod_bool, h]
    simp only [Sum.elim_inl, Sum.elim_inr, if_true, Bool.false_eq_true, if_false]
    ring
  · by_cases hs : s = π (.inr true)
    · subst hs; simp only [Function.update_self, if_true, pow_succ, Function.comp_apply]; ring_nf
    · simp only [hs, if_false, Function.update_of_ne hs, Function.comp_apply]

/-- The map of components merging `s₀` into `s₁`. -/
def mergeAt {s₀ s₁ : S} (h : s₀ ≠ s₁) (s : S) : {s // s ≠ s₀} :=
  if hs : s = s₀ then ⟨s₁, h.symm⟩ else ⟨s, hs⟩

omit [Fintype S] in
theorem mergeAt_eq_iff {s₀ s₁ : S} (h : s₀ ≠ s₁) (t : S) (s : {s // s ≠ s₀}) :
    mergeAt h t = s ↔ (t = s₁ ∨ t = s₀) ∧ (s : S) = s₁ ∨ t = s ∧ (s : S) ≠ s₁ := by
  obtain ⟨s, hs⟩ := s
  unfold mergeAt
  split_ifs with ht
  · subst ht; simp only [Subtype.mk.injEq]; constructor
    · intro e; exact Or.inl ⟨Or.inr (by simp), e.symm⟩
    · rintro (⟨-, e⟩ | ⟨e, -⟩); exacts [e.symm, absurd e.symm hs]
  · simp only [Subtype.mk.injEq]; constructor
    · intro e; by_cases h1 : s = s₁
      · exact Or.inl ⟨Or.inl (e.trans h1), h1⟩
      · exact Or.inr ⟨e, h1⟩
    · rintro (⟨ht' | ht', e⟩ | ⟨e, -⟩)
      · exact ht'.trans e.symm
      · exact absurd ht' ht
      · exact e

/-- Gluing law for one pair of boundary points `inr true`, `inr false` of a closed form lying on
different components: contracting them against the dual bases merges the two components. -/
theorem FrobData.cval_contract_merge (π : P ⊕ Bool → S) (g : S → ℕ) (a : P → A)
    (h : π (.inr false) ≠ π (.inr true)) :
    ∑ i, D.cval π g (Sum.elim a fun t => if t then D.e i else D.e' i) =
      D.cval (fun p => mergeAt h (π (.inl p)))
        (fun s => if (s : S) = π (.inr true) then g (π (.inr true)) + g (π (.inr false))
          else g s) a := by
  have key := D.sum_merge (fun s => D.H ^ g s * ∏ p, if π (.inl p) = s then a p else 1) h
  unfold FrobData.cval
  refine ((sum_congr rfl fun i _ => prod_congr rfl fun s _ => ?_).trans key).trans
    (prod_congr rfl fun s _ => ?_)
  · congr 1
    rw [Fintype.prod_sum_type, Fintype.prod_bool]
    simp only [Sum.elim_inl, Sum.elim_inr, if_true, Bool.false_eq_true, if_false]
    ring
  · congr 1
    by_cases hs : (s : S) = π (.inr true)
    · simp only [if_pos hs]
      rw [pow_add]
      have hp : ∀ p, (if mergeAt h (π (.inl p)) = s then a p else 1) =
          (if π (.inl p) = π (.inr true) then a p else 1) *
            (if π (.inl p) = π (.inr false) then a p else 1) := by
        intro p
        by_cases h1 : π (.inl p) = π (.inr true)
        · have h0 : π (.inl p) ≠ π (.inr false) := h1 ▸ Ne.symm h
          rw [if_pos ((mergeAt_eq_iff h _ s).2 (Or.inl ⟨Or.inl h1, hs⟩)), if_pos h1, if_neg h0,
            mul_one]
        · by_cases h0 : π (.inl p) = π (.inr false)
          · rw [if_pos ((mergeAt_eq_iff h _ s).2 (Or.inl ⟨Or.inr h0, hs⟩)), if_neg h1, if_pos h0,
              one_mul]
          · rw [if_neg h1, if_neg h0, one_mul, if_neg]
            rw [mergeAt_eq_iff]
            rintro (⟨h' | h', -⟩ | ⟨e, -⟩)
            · exact h1 h'
            · exact h0 h'
            · exact h1 (e.trans hs)
      rw [prod_congr rfl fun p _ => hp p, prod_mul_distrib]
      ring
    · simp only [if_neg hs]
      congr 1
      refine prod_congr rfl fun p _ => ?_
      by_cases hp : π (.inl p) = s
      · rw [if_pos hp, if_pos ((mergeAt_eq_iff h _ s).2 (Or.inr ⟨hp, hs⟩))]
      · rw [if_neg hp, if_neg]
        intro e
        rcases (mergeAt_eq_iff h _ s).1 e with ⟨-, e'⟩ | ⟨e', -⟩
        exacts [hs e', hp e']

/-- The closed-form value as a multilinear map of the labels. -/
def FrobData.cvalML (π : P → S) (g : S → ℕ) : MultilinearMap k (fun _ : P => A) k where
  toFun := D.cval π g
  map_update_add' a p x y := by
    simp only [D.cval_update, add_mul, mul_add, map_add]
  map_update_smul' a p c x := by
    simp only [D.cval_update, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, mul_assoc]

end Contract

section Cospan

open scoped Classical TensorProduct

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- The number of boundary points on a component. -/
def Cosp.npts (c : Cosp X Y) (s : c.S) : ℕ :=
  (univ.filter fun x => c.i x = s).card + (univ.filter fun y => c.o y = s).card

/-- The genus of a component, `(w + 2 - #points) / 2`. -/
def Cosp.genus (c : Cosp X Y) (s : c.S) : ℕ := ((c.w s + 2 - c.npts s) / 2).toNat

/-- The form `⟨W; a, b⟩ = ∏_s ε (H ^ g s * ∏_{i ↦ s} a_i * ∏_{j ↦ s} b_j)`. -/
def FrobData.form (c : Cosp X Y) (a : X → A) (b : Y → A) : k :=
  letI := Fintype.ofFinite c.S
  D.cval (Sum.elim c.i c.o) c.genus (Sum.elim a b)

/-- The form is multilinear in the incoming labels. -/
def FrobData.formML (c : Cosp X Y) (b : Y → A) : MultilinearMap k (fun _ : X => A) k where
  toFun a := D.form c a b
  map_update_add' a x u v := by
    let _ := Fintype.ofFinite c.S
    simp only [FrobData.form]
    simp only [← Sum.update_elim_inl]
    exact (D.cvalML (Sum.elim c.i c.o) c.genus).map_update_add _ _ _ _
  map_update_smul' a x t u := by
    let _ := Fintype.ofFinite c.S
    simp only [FrobData.form]
    simp only [← Sum.update_elim_inl]
    exact (D.cvalML (Sum.elim c.i c.o) c.genus).map_update_smul _ _ _ _

/-- The expansion `⨂ x = ∑_J ∏_j ε (x_j e_{J j}) ⨂ e'_{J j}` in the dual basis. -/
theorem FrobData.tprod_expand (x : Y → A) :
    ∑ J : Y → D.ι, (∏ j, D.ε (x j * D.e (J j))) • (⨂ₜ[k] j, D.e' (J j)) = ⨂ₜ[k] j, x j := by
  conv_rhs => rw [show x = fun j => ∑ i, D.ε (x j * D.e i) • D.e' i from
    funext fun j => (D.copair (x j)).symm]
  rw [MultilinearMap.map_sum]
  exact sum_congr rfl fun J _ => (MultilinearMap.map_smul_univ _ _ _).symm

/-- The linear map `A^{⊗ X} → A^{⊗ Y}` of a cospan, `⨂ a ↦ ∑_J ⟨W; a, e_J⟩ ⨂ e'_J`. -/
def FrobData.map (c : Cosp X Y) : (⨂[k] _ : X, A) →ₗ[k] (⨂[k] _ : Y, A) :=
  PiTensorProduct.lift
    (∑ J : Y → D.ι, (D.formML c (fun j => D.e (J j))).smulRight (⨂ₜ[k] j, D.e' (J j)))

theorem FrobData.map_tprod (c : Cosp X Y) (a : X → A) :
    D.map c (⨂ₜ[k] i, a i) =
      ∑ J : Y → D.ι, D.form c a (fun j => D.e (J j)) • (⨂ₜ[k] j, D.e' (J j)) := by
  simp [FrobData.map, PiTensorProduct.lift.tprod, FrobData.formML]

theorem FrobData.form_conn {m n : ℕ} (w : ℤ) (a : Fin m → A) (b : Fin n → A) :
    D.form (Cosp.conn m n w) a b =
      D.ε (D.H ^ ((w + 2 - (m + n)) / 2).toNat * ((∏ i, a i) * ∏ j, b j)) := by
  have : Unique (Cosp.conn m n w).S := inferInstanceAs (Unique Unit)
  unfold FrobData.form FrobData.cval
  simp only [Finset.univ_unique, Finset.prod_singleton]
  simp only [Cosp.genus, Cosp.npts, Cosp.conn]
  erw [Finsupp.single_eq_same]
  simp [Fintype.prod_sum_type]

theorem FrobData.form_graph (σ : X ≃ Y) (a : X → A) (b : Y → A) :
    D.form (Cosp.graph σ) a b = ∏ y, D.ε (a (σ.symm y) * b y) := by
  have hg : ∀ y, (Cosp.graph (σ : X → Y)).genus y = 0 := by
    intro y
    have h1 : (Cosp.graph (σ : X → Y)).npts y = 2 := by
      have e1 : (univ.filter fun x => (Cosp.graph (σ : X → Y)).i x = y) = {σ.symm y} := by
        ext x; rw [mem_filter, mem_singleton]; simp only [Cosp.graph, mem_univ, true_and]
        exact σ.eq_symm_apply.symm
      have e2 : (univ.filter fun z => (Cosp.graph (σ : X → Y)).o z = y) = {(show Y from y)} := by
        ext x; rw [mem_filter, mem_singleton]; simp [Cosp.graph]
      unfold Cosp.npts
      rw [e1, e2]; rfl
    have hw : (Cosp.graph (σ : X → Y)).w y = 0 := rfl
    simp only [Cosp.genus, h1, hw]
    norm_num
  have hg' : (Cosp.graph (σ : X → Y)).genus = fun _ => 0 := funext hg
  unfold FrobData.form
  rw [hg']
  show @FrobData.cval k A _ _ _ D (X ⊕ Y) Y _ (Fintype.ofFinite Y) _ (Sum.elim σ id) (fun _ => 0)
    (Sum.elim a b) = _
  rw [Subsingleton.elim (Fintype.ofFinite Y) ‹Fintype Y›]
  unfold FrobData.cval
  refine Finset.prod_congr rfl fun y _ => ?_
  rw [pow_zero, one_mul, Fintype.prod_sum_type]
  congr 2
  · refine (Finset.prod_eq_single (σ.symm y) ?_ ?_).trans ?_
    · intro z _ hz; exact if_neg fun h => hz (σ.eq_symm_apply.2 h)
    · intro h; exact absurd (mem_univ _) h
    · exact if_pos (σ.apply_symm_apply y)
  · refine (Finset.prod_eq_single y ?_ ?_).trans ?_
    · intro z _ hz; exact if_neg hz
    · intro h; exact absurd (mem_univ _) h
    · exact if_pos rfl

/-- The graph of a bijection permutes the tensor factors. -/
theorem FrobData.map_graph (σ : X ≃ Y) :
    D.map (Cosp.graph σ) = (PiTensorProduct.reindex k (fun _ => A) σ).toLinearMap := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  simp only [LinearMap.compMultilinearMap_apply, D.map_tprod, D.form_graph,
    LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
  exact D.tprod_expand _

/-- The identity cospan acts as the identity. -/
theorem FrobData.map_id : D.map (Cosp.id X) = LinearMap.id := by
  have h := D.map_graph (Equiv.refl X)
  rw [PiTensorProduct.reindex_refl] at h
  exact h

/-- The pair of pants is the multiplication. -/
theorem FrobData.map_pants (a : Fin 2 → A) :
    D.map (Cosp.conn 2 1 1) (⨂ₜ[k] i, a i) = ⨂ₜ[k] _ : Fin 1, a 0 * a 1 := by
  rw [D.map_tprod, ← D.tprod_expand]
  refine sum_congr rfl fun J _ => ?_
  simp [D.form_conn, Fin.prod_univ_two]

/-- The disc is the unit. -/
theorem FrobData.map_disc (a : Fin 0 → A) :
    D.map (Cosp.conn 0 1 (-1)) (⨂ₜ[k] i, a i) = ⨂ₜ[k] _ : Fin 1, (1 : A) := by
  rw [D.map_tprod, ← D.tprod_expand]
  refine sum_congr rfl fun J _ => ?_
  simp [D.form_conn]

/-- The codisc is the Frobenius form. -/
theorem FrobData.map_codisc (a : Fin 1 → A) :
    D.map (Cosp.conn 1 0 (-1)) (⨂ₜ[k] i, a i) = D.ε (a 0) • ⨂ₜ[k] _ : Fin 0, (1 : A) := by
  rw [D.map_tprod, Fintype.sum_unique]
  simp [D.form_conn]
  exact congrArg _ (congrArg _ (funext fun i => Fin.elim0 i))

/-- A closed surface of genus `g` (weight `2 g - 2`) has value `ε (H ^ g)`. -/
theorem FrobData.form_closed (g : ℕ) (a : Fin 0 → A) (b : Fin 0 → A) :
    D.form (Cosp.conn 0 0 (2 * g - 2)) a b = D.ε (D.H ^ g) := by
  rw [D.form_conn]
  have : ((2 * (g : ℤ) - 2 + 2 - ((0 : ℕ) + (0 : ℕ) : ℕ)) / 2).toNat = g := by
    simp
  simp

variable {X' Y' : Type} [Fintype X'] [Fintype Y']

theorem Cosp.genus_tensor_inl (c : Cosp X Y) (d : Cosp X' Y') (s : c.S) :
    (c.tensor d).genus (.inl s) = c.genus s := by
  have hw : (c.tensor d).w (.inl s) = c.w s := by
    show (c.w.mapDomain Sum.inl + d.w.mapDomain Sum.inr : c.S ⊕ d.S →₀ ℤ) (Sum.inl s) = c.w s
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective,
      Finsupp.mapDomain_of_notMem_range (f := Sum.inr) (x := d.w) (a := Sum.inl s)
        (by rintro ⟨_, h⟩; cases h), add_zero]
  have hn : (c.tensor d).npts (.inl s) = c.npts s := by
    unfold Cosp.npts
    rw [card_filter, card_filter, card_filter, card_filter,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [Cosp.tensor]
  simp only [Cosp.genus, hw, hn]

theorem Cosp.genus_tensor_inr (c : Cosp X Y) (d : Cosp X' Y') (s : d.S) :
    (c.tensor d).genus (.inr s) = d.genus s := by
  have hw : (c.tensor d).w (.inr s) = d.w s := by
    show (c.w.mapDomain Sum.inl + d.w.mapDomain Sum.inr : c.S ⊕ d.S →₀ ℤ) (Sum.inr s) = d.w s
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inr_injective,
      Finsupp.mapDomain_of_notMem_range (f := Sum.inl) (x := c.w) (a := Sum.inr s)
        (by rintro ⟨_, h⟩; cases h), zero_add]
  have hn : (c.tensor d).npts (.inr s) = d.npts s := by
    unfold Cosp.npts
    rw [card_filter, card_filter, card_filter, card_filter,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [Cosp.tensor]
  simp only [Cosp.genus, hw, hn]

/-- The form of a disjoint union is the product of the forms. -/
theorem FrobData.form_tensor (c : Cosp X Y) (d : Cosp X' Y') (a : X → A) (a' : X' → A)
    (b : Y → A) (b' : Y' → A) :
    D.form (c.tensor d) (Sum.elim a a') (Sum.elim b b') = D.form c a b * D.form d a' b' := by
  let _ := Fintype.ofFinite c.S
  let _ := Fintype.ofFinite d.S
  let _ := Fintype.ofFinite (c.tensor d).S
  unfold FrobData.form FrobData.cval
  refine (Fintype.prod_equiv (M := k) (ι := (c.tensor d).S) (κ := c.S ⊕ d.S) (Equiv.refl _) _
    (fun s => D.ε (D.H ^ (c.tensor d).genus s * ∏ p, if Sum.elim (c.tensor d).i (c.tensor d).o p = s
      then Sum.elim (Sum.elim a a') (Sum.elim b b') p else 1)) (fun _ => rfl)).trans ?_
  rw [Fintype.prod_sum_type]
  congr 1
  · refine prod_congr rfl fun s _ => ?_
    rw [Cosp.genus_tensor_inl]
    simp [Fintype.prod_sum_type, Cosp.tensor]
    congr
  · refine prod_congr rfl fun s _ => ?_
    rw [Cosp.genus_tensor_inr]
    simp [Fintype.prod_sum_type, Cosp.tensor]
    congr

/-- Functoriality from the gluing law `⟨c ∘ d; a, b⟩ = ∑_J ⟨c; a, e_J⟩ ⟨d; e'_J, b⟩`. -/
theorem FrobData.map_comp_of_gluing (c : Cosp X Y) (d : Cosp Y Z)
    (h : ∀ a b, D.form (c.comp d) a b = ∑ J : Y → D.ι,
      D.form c a (fun j => D.e (J j)) * D.form d (fun j => D.e' (J j)) b) :
    D.map (c.comp d) = D.map d ∘ₗ D.map c := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, D.map_tprod, map_sum,
    map_smul, h, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- The map of a disjoint union is the tensor product of the maps. -/
theorem FrobData.map_tensor (c : Cosp X Y) (d : Cosp X' Y') (a : X → A) (a' : X' → A) :
    D.map (c.tensor d) (⨂ₜ[k] i, Sum.elim a a' i) =
      PiTensorProduct.tmulEquiv k A (D.map c (⨂ₜ[k] i, a i) ⊗ₜ D.map d (⨂ₜ[k] i, a' i)) := by
  rw [D.map_tprod, D.map_tprod, D.map_tprod]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul,
    map_sum, map_smul, PiTensorProduct.tmulEquiv_apply]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  have key : ∀ J : Y ⊕ Y' → D.ι,
      D.form (c.tensor d) (Sum.elim a a') (fun j => D.e (J j)) • (⨂ₜ[k] j, D.e' (J j)) =
        (D.form c a (fun j => D.e (J (.inl j))) * D.form d a' (fun j => D.e (J (.inr j)))) •
          ⨂ₜ[k] i, Sum.elim (fun j => D.e' (J (.inl j))) (fun j => D.e' (J (.inr j))) i := by
    intro J
    have h₁ : (fun j => D.e (J j)) =
        Sum.elim (fun j => D.e (J (.inl j))) (fun j => D.e (J (.inr j))) := by
      funext j; cases j <;> rfl
    have h₂ : (fun j => D.e' (J j)) =
        Sum.elim (fun j => D.e' (J (.inl j))) (fun j => D.e' (J (.inr j))) := by
      funext j; cases j <;> rfl
    rw [h₁, h₂, D.form_tensor]
  convert Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow Y Y' D.ι) _
    (fun x => (D.form c a (fun j => D.e (x.1 j)) * D.form d a' (fun j => D.e (x.2 j))) •
      ⨂ₜ[k] i, Sum.elim (fun j => D.e' (x.1 j)) (fun j => D.e' (x.2 j)) i) key using 1
  congr
  exact Subsingleton.elim _ _

end Cospan

/-- The coefficient of `x` in `ℚ[x]/(x²)`. -/
def dualEps : DualNumber ℚ →ₗ[ℚ] ℚ := TrivSqZeroExt.sndHom ℚ ℚ

theorem dualEps_apply (x : DualNumber ℚ) : dualEps x = x.snd := rfl

/-- The dual numbers `ℚ[x]/(x²)` with `ε` the coefficient of `x`, bases `(1, x)`, `(x, 1)`. -/
def dualFrob : FrobData ℚ (DualNumber ℚ) where
  ι := Fin 2
  ε := dualEps
  e := ![1, DualNumber.eps]
  e' := ![DualNumber.eps, 1]
  copair x := by
    rw [Fin.sum_univ_two]
    ext <;> simp [dualEps_apply]

theorem dualFrob_H : dualFrob.H = DualNumber.eps + DualNumber.eps := by
  unfold FrobData.H
  erw [Fin.sum_univ_two]
  simp [dualFrob]

/-- The torus has value `2` for the dual numbers. -/
theorem dualFrob_torus (a b : Fin 0 → DualNumber ℚ) :
    dualFrob.form (Cosp.conn 0 0 0) a b = 2 := by
  have h := dualFrob.form_closed 1 a b
  norm_num at h
  rw [h, dualFrob_H]
  simp [dualFrob, dualEps_apply]; norm_num

/-- The closed genus-two surface has value `0` for the dual numbers. -/
theorem dualFrob_genus_two (a b : Fin 0 → DualNumber ℚ) :
    dualFrob.form (Cosp.conn 0 0 2) a b = 0 := by
  have h := dualFrob.form_closed 2 a b
  norm_num at h
  rw [h, dualFrob_H]
  simp [dualFrob, dualEps_apply, pow_two, add_mul, mul_add, DualNumber.eps_mul_eps]

section Contract

variable {P S : Type} [Fintype P] [Fintype S] [DecidableEq S]

/-- The value is invariant under relabelling the points. -/
theorem FrobData.cval_equiv {P' : Type} [Fintype P'] (σ : P ≃ P') (π : P' → S) (g : S → ℕ)
    (a : P' → A) : D.cval (π ∘ σ) g (a ∘ σ) = D.cval π g a := by
  unfold FrobData.cval
  refine prod_congr rfl fun s _ => ?_
  congr 2
  exact Equiv.prod_comp σ (fun p => if π p = s then a p else 1)

/-- The value is invariant under relabelling the components. -/
theorem FrobData.cval_equiv_comp {T : Type} [Fintype T] [DecidableEq T] (τ : S ≃ T) (π : P → S)
    (g : T → ℕ) (a : P → A) : D.cval (τ ∘ π) g a = D.cval π (g ∘ τ) a := by
  unfold FrobData.cval
  refine (Equiv.prod_comp τ _).symm.trans (prod_congr rfl fun s _ => ?_)
  simp only [Function.comp_apply, τ.apply_eq_iff_eq]

end Contract

theorem sum_split_ne {M S : Type} [AddCommMonoid M] [Fintype S] [DecidableEq S] (f : S → M)
    (s₀ : S) : ∑ s, f s = f s₀ + ∑ s : {s // s ≠ s₀}, f s := by
  rw [← add_sum_erase univ f (mem_univ s₀)]
  congr 1
  exact Finset.sum_subtype _ (fun s => by simp) f

/-- `q : S → T` is a coequalizer of the pairs `ρ (y, true)`, `ρ (y, false)`. -/
def IsCoeq {Y S T : Type} (ρ : Y × Bool → S) (q : S → T) : Prop :=
  Function.Surjective q ∧ (∀ y, q (ρ (y, true)) = q (ρ (y, false))) ∧
    ∀ (Z : Type) (f : S → Z), (∀ y, f (ρ (y, true)) = f (ρ (y, false))) →
      ∃ F : T → Z, f = F ∘ q

/-- The points of `P ⊕ (Y × Bool)` with the pair `y₀` split off. -/
def splitPts {P Y : Type} [DecidableEq Y] (y₀ : Y) :
    (P ⊕ ({y // y ≠ y₀} × Bool)) ⊕ Bool ≃ P ⊕ (Y × Bool) where
  toFun := Sum.elim (Sum.elim Sum.inl fun yb => Sum.inr (yb.1.1, yb.2)) fun b => Sum.inr (y₀, b)
  invFun := Sum.elim (fun p => Sum.inl (Sum.inl p)) fun yb =>
    if h : yb.1 = y₀ then Sum.inr yb.2 else Sum.inl (Sum.inr (⟨yb.1, h⟩, yb.2))
  left_inv := by
    rintro ((p | ⟨⟨y, hy⟩, b⟩) | b)
    · rfl
    · simp [hy]
    · simp
  right_inv := by
    rintro (p | ⟨y, b⟩)
    · rfl
    · by_cases h : y = y₀
      · subst h; simp
      · simp [h]

/-- The labels `e_{J y}` at `(y, true)` and `e'_{J y}` at `(y, false)`. -/
def FrobData.lab {Y : Type} (J : Y → D.ι) (yb : Y × Bool) : A :=
  if yb.2 then D.e (J yb.1) else D.e' (J yb.1)

/-- The genus of a class `t` of the coequalizer: `∑_{q s = t} (g s - 1) + #pairs + 1`. -/
def coeqGenus {Y S T : Type} [Fintype Y] [Fintype S] [DecidableEq T] (ρ : Y × Bool → S)
    (q : S → T) (g : S → ℕ) (t : T) : ℤ :=
  ∑ s, (if q s = t then (g s : ℤ) - 1 else 0) + ∑ y, (if q (ρ (y, true)) = t then 1 else 0) + 1

theorem coeqGenus_handle {Y S T : Type} [Fintype Y] [DecidableEq Y] [Fintype S] [DecidableEq S]
    [DecidableEq T] (ρ : Y × Bool → S) (q : S → T) (g : S → ℕ) (y₀ : Y) (t : T) :
    coeqGenus (fun yb : {y // y ≠ y₀} × Bool => ρ (yb.1.1, yb.2)) q
      (Function.update g (ρ (y₀, true)) (g (ρ (y₀, true)) + 1)) t = coeqGenus ρ q g t := by
  unfold coeqGenus
  rw [sum_split_ne (fun y => if q (ρ (y, true)) = t then (1 : ℤ) else 0) y₀]
  have hs : ∀ s, (if q s = t then
      ((Function.update g (ρ (y₀, true)) (g (ρ (y₀, true)) + 1) s : ℕ) : ℤ) - 1 else 0) =
      (if q s = t then (g s : ℤ) - 1 else 0) +
        if s = ρ (y₀, true) then (if q (ρ (y₀, true)) = t then 1 else 0) else 0 := by
    intro s
    by_cases h : s = ρ (y₀, true)
    · subst h; by_cases h' : q (ρ (y₀, true)) = t <;> simp [h']
    · simp [h]
  simp only [hs, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  ring

theorem q_mergeAt {S T : Type} [DecidableEq S] (q : S → T) {s₀ s₁ : S} (h : s₀ ≠ s₁)
    (hq : q s₀ = q s₁) (s : S) : q (mergeAt h s).1 = q s := by
  unfold mergeAt
  split_ifs with hs
  · rw [hs, hq]
  · rfl

theorem coeqGenus_merge {Y S T : Type} [Fintype Y] [DecidableEq Y] [Fintype S] [DecidableEq S]
    [DecidableEq T] (ρ : Y × Bool → S) (q : S → T) (g : S → ℕ) (y₀ : Y)
    (h : ρ (y₀, false) ≠ ρ (y₀, true)) (hq : q (ρ (y₀, false)) = q (ρ (y₀, true))) (t : T) :
    coeqGenus (fun yb : {y // y ≠ y₀} × Bool => mergeAt h (ρ (yb.1.1, yb.2))) (q ∘ Subtype.val)
      (fun s => if (s : S) = ρ (y₀, true) then g (ρ (y₀, true)) + g (ρ (y₀, false)) else g s)
      t = coeqGenus ρ q g t := by
  unfold coeqGenus
  rw [sum_split_ne (fun y => if q (ρ (y, true)) = t then (1 : ℤ) else 0) y₀,
    sum_split_ne (fun s => if q s = t then (g s : ℤ) - 1 else 0) (ρ (y₀, false))]
  simp only [Function.comp_apply, q_mergeAt q h hq]
  have hs : ∀ s : {s // s ≠ ρ (y₀, false)}, (if q s = t then
      (((if (s : S) = ρ (y₀, true) then g (ρ (y₀, true)) + g (ρ (y₀, false)) else g s : ℕ)) : ℤ)
        - 1 else 0) = (if q s = t then (g s : ℤ) - 1 else 0) +
        if s = ⟨ρ (y₀, true), h.symm⟩ then
          (if q (ρ (y₀, true)) = t then (g (ρ (y₀, false)) : ℤ) else 0) else 0 := by
    intro s
    by_cases h' : s = ⟨ρ (y₀, true), h.symm⟩
    · subst h'; by_cases h'' : q (ρ (y₀, true)) = t <;> simp [h'']; ring
    · have : (s : S) ≠ ρ (y₀, true) := fun e => h' (Subtype.ext e)
      simp [h', this]
  simp only [hs, sum_add_distrib, sum_ite_eq', mem_univ, if_true, hq]
  by_cases h'' : q (ρ (y₀, true)) = t
  · simp [h'']; ring
  · simp [h'']

theorem IsCoeq.handle {Y S T : Type} [DecidableEq Y] {ρ : Y × Bool → S} {q : S → T}
    (hq : IsCoeq ρ q) (y₀ : Y) (h : ρ (y₀, false) = ρ (y₀, true)) :
    IsCoeq (fun yb : {y // y ≠ y₀} × Bool => ρ (yb.1.1, yb.2)) q := by
  refine ⟨hq.1, fun y => hq.2.1 y.1, fun Z f hf => hq.2.2 Z f fun y => ?_⟩
  by_cases hy : y = y₀
  · subst hy; rw [h]
  · exact hf ⟨y, hy⟩

theorem IsCoeq.merge {Y S T : Type} [DecidableEq Y] [DecidableEq S] {ρ : Y × Bool → S}
    {q : S → T} (hq : IsCoeq ρ q) (y₀ : Y) (h : ρ (y₀, false) ≠ ρ (y₀, true)) :
    IsCoeq (fun yb : {y // y ≠ y₀} × Bool => mergeAt h (ρ (yb.1.1, yb.2)))
      (q ∘ Subtype.val) := by
  have hq0 : q (ρ (y₀, false)) = q (ρ (y₀, true)) := (hq.2.1 y₀).symm
  have hm : ∀ s : {s // s ≠ ρ (y₀, false)}, mergeAt h s.1 = s := by
    rintro ⟨s, hs⟩; unfold mergeAt; rw [dif_neg hs]
  have h01 : mergeAt h (ρ (y₀, false)) = mergeAt h (ρ (y₀, true)) := by
    unfold mergeAt; rw [dif_pos rfl, dif_neg h.symm]
  refine ⟨fun t => ?_, fun y => ?_, fun Z f hf => ?_⟩
  · obtain ⟨s, rfl⟩ := hq.1 t
    exact ⟨mergeAt h s, q_mergeAt q h hq0 s⟩
  · simp only [Function.comp_apply, q_mergeAt q h hq0]; exact hq.2.1 y.1
  · obtain ⟨F, hF⟩ := hq.2.2 Z (f ∘ mergeAt h) fun y => by
      by_cases hy : y = y₀
      · subst hy; simp only [Function.comp_apply, h01]
      · exact hf (⟨y, hy⟩ : {y // y ≠ y₀})
    refine ⟨F, funext fun s => ?_⟩
    have := congrFun hF s.1
    simp only [Function.comp_apply, hm] at this
    exact this

variable {P : Type} [Fintype P]

/-- Gluing law for closed forms: contracting all pairs `ρ (y, true)`, `ρ (y, false)` against the
dual bases gives the closed form on the coequalizer `q`, whose genus is `coeqGenus`. -/
theorem FrobData.contract_all (n : ℕ) : ∀ (Y : Type) [Fintype Y] [DecidableEq Y],
    Fintype.card Y = n → ∀ (S : Type) [Fintype S] [DecidableEq S] (T : Type) [Fintype T]
    [DecidableEq T] (π : P → S) (ρ : Y × Bool → S) (g : S → ℕ) (q : S → T) (g' : T → ℕ)
    (a : P → A), IsCoeq ρ q → (∀ t, (g' t : ℤ) = coeqGenus ρ q g t) →
    ∑ J : Y → D.ι, D.cval (Sum.elim π ρ) g (Sum.elim a (D.lab J)) = D.cval (q ∘ π) g' a := by
  induction n with
  | zero =>
    intro Y _ _ hY S _ _ T _ _ π ρ g q g' a hq hg'
    have : IsEmpty Y := Fintype.card_eq_zero_iff.1 hY
    rw [Fintype.sum_unique]
    have e1 : D.cval (Sum.elim π ρ) g (Sum.elim a (D.lab default)) = D.cval π g a :=
      (D.cval_equiv (Equiv.sumEmpty P (Y × Bool)).symm _ _ _).symm
    have hinj : Function.Injective q := by
      obtain ⟨F, hF⟩ := hq.2.2 S id fun y => isEmptyElim y
      intro s s' e; rw [show s = id s from rfl, show s' = id s' from rfl, hF]
      simp only [Function.comp_apply, e]
    have hg : g' ∘ q = g := by
      funext s
      have h := hg' (q s)
      unfold coeqGenus at h
      simp only [hinj.eq_iff, sum_ite_eq', mem_univ, if_true, univ_eq_empty, sum_empty] at h
      simp only [Function.comp_apply]; omega
    rw [e1, show q ∘ π = Equiv.ofBijective q ⟨hinj, hq.1⟩ ∘ π from rfl, D.cval_equiv_comp]
    exact congrArg (fun g => D.cval π g a) hg.symm
  | succ n ih =>
    intro Y _ _ hY S _ _ T _ _ π ρ g q g' a hq hg'
    obtain ⟨y₀⟩ : Nonempty Y := Fintype.card_pos_iff.1 (by omega)
    have hY' : Fintype.card {y // y ≠ y₀} = n := by
      have := Fintype.card_congr (Equiv.optionSubtypeNe y₀)
      rw [Fintype.card_option] at this; omega
    let ρ' : {y // y ≠ y₀} × Bool → S := fun yb => ρ (yb.1.1, yb.2)
    let π₂ : (P ⊕ ({y // y ≠ y₀} × Bool)) ⊕ Bool → S :=
      Sum.elim (Sum.elim π ρ') fun b => ρ (y₀, b)
    have hsplit : ∀ (J' : {y // y ≠ y₀} → D.ι) (i : D.ι),
        D.cval (Sum.elim π ρ) g (Sum.elim a (D.lab ((Equiv.funSplitAt y₀ D.ι).symm (i, J')))) =
          D.cval π₂ g (Sum.elim (Sum.elim a (D.lab J')) fun t => if t then D.e i else D.e' i) := by
      intro J' i
      rw [← D.cval_equiv (splitPts y₀)]
      congr 1
      · funext x; rcases x with ((p | yb) | b) <;> rfl
      · funext x
        rcases x with ((p | ⟨⟨y, hy⟩, b⟩) | b)
        · rfl
        · simp [splitPts, FrobData.lab, hy]
        · cases b <;> simp [splitPts, FrobData.lab]
    rw [← (Equiv.funSplitAt y₀ D.ι).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [hsplit]
    by_cases h : ρ (y₀, false) = ρ (y₀, true)
    · have key := fun J' => D.cval_contract_handle π₂ g (Sum.elim a (D.lab J')) h
      simp only [key]
      exact ih _ hY' S T π ρ' _ q g' a (hq.handle y₀ h)
        fun t => (hg' t).trans (coeqGenus_handle ρ q g y₀ t).symm
    · have key := fun J' => D.cval_contract_merge π₂ g (Sum.elim a (D.lab J')) h
      simp only [key]
      have hπ : (fun p => mergeAt h (π₂ (Sum.inl p))) =
          Sum.elim (fun p => mergeAt h (π p)) fun yb => mergeAt h (ρ' yb) := by
        funext x; rcases x with p | yb <;> rfl
      have hq0 : q (ρ (y₀, false)) = q (ρ (y₀, true)) := (hq.2.1 y₀).symm
      have := ih _ hY' _ T (fun p => mergeAt h (π p)) (fun yb => mergeAt h (ρ' yb)) _
        (q ∘ Subtype.val) g' a (hq.merge y₀ h)
        fun t => (hg' t).trans (coeqGenus_merge ρ q g y₀ h hq0 t).symm
      refine (Finset.sum_congr rfl fun J' _ => ?_).trans (this.trans ?_)
      · exact congrArg (fun f => D.cval f _ _) hπ
      · congr 1
        funext p
        exact q_mergeAt q h hq0 (π p)

section Glue

open scoped Classical

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem FrobData.cval_mul {P₁ P₂ S₁ S₂ : Type} [Fintype P₁] [Fintype P₂] [Fintype S₁]
    [Fintype S₂] (π₁ : P₁ → S₁) (π₂ : P₂ → S₂) (g₁ : S₁ → ℕ) (g₂ : S₂ → ℕ) (a₁ : P₁ → A)
    (a₂ : P₂ → A) : D.cval π₁ g₁ a₁ * D.cval π₂ g₂ a₂ =
      D.cval (Sum.map π₁ π₂) (Sum.elim g₁ g₂) (Sum.elim a₁ a₂) := by
  unfold FrobData.cval
  rw [Fintype.prod_sum_type]
  congr 1 <;> refine prod_congr rfl fun s _ => ?_ <;> simp [Fintype.prod_sum_type]

/-- The points of the two sides of a gluing: the free ends `X ⊕ Z` and the glued pairs. -/
def gluePts : (X ⊕ Z) ⊕ (Y × Bool) ≃ (X ⊕ Y) ⊕ (Y ⊕ Z) where
  toFun := Sum.elim (Sum.elim (fun x => .inl (.inl x)) fun z => .inr (.inr z)) fun yb =>
    if yb.2 then .inl (.inr yb.1) else .inr (.inl yb.1)
  invFun := Sum.elim (Sum.elim (fun x => .inl (.inl x)) fun y => .inr (y, true))
    (Sum.elim (fun y => .inr (y, false)) fun z => .inl (.inr z))
  left_inv := by rintro ((x | z) | ⟨y, _ | _⟩) <;> rfl
  right_inv := by rintro ((x | y) | (y | z)) <;> rfl

theorem Cosp.genus_of_surface (c : Cosp X Y) (g : c.S → ℕ)
    (hg : ∀ s, c.w s = 2 * (g s : ℤ) + Nat.card {a // c.i a = s} + Nat.card {b // c.o b = s} - 2)
    (s : c.S) : c.genus s = g s := by
  have h1 : (c.npts s : ℤ) = Nat.card {a // c.i a = s} + Nat.card {b // c.o b = s} := by
    simp only [Cosp.npts, Nat.card_eq_fintype_card, Fintype.card_subtype]; push_cast; rfl
  unfold Cosp.genus
  rw [hg s, h1]
  rw [show 2 * (g s : ℤ) + Nat.card {a // c.i a = s} + Nat.card {b // c.o b = s} - 2 + 2 -
    (Nat.card {a // c.i a = s} + Nat.card {b // c.o b = s}) = 2 * g s by ring]
  simp

/-- The pairs `c.o y`, `d.i y` glued by `Cosp.comp`. -/
def glueRho (c : Cosp X Y) (d : Cosp Y Z) (yb : Y × Bool) : c.S ⊕ d.S :=
  if yb.2 then .inl (c.o yb.1) else .inr (d.i yb.1)

theorem Cosp.genus_comp (c : Cosp X Y) (d : Cosp Y Z) (hc : c.IsSurface) (hd : d.IsSurface)
    [Fintype c.S] [Fintype d.S] (t : Quot (Glue c d)) :
    ((c.comp d).genus t : ℤ) =
      coeqGenus (glueRho c d) (Quot.mk (Glue c d)) (Sum.elim c.genus d.genus) t := by
  obtain ⟨G, hG⟩ := hc.comp hd
  obtain ⟨gc, hgc⟩ := hc
  obtain ⟨gd, hgd⟩ := hd
  have := Fintype.ofFinite (Quot (Glue c d))
  rw [Cosp.genus_of_surface _ G hG t, funext (Cosp.genus_of_surface c gc hgc),
    funext (Cosp.genus_of_surface d gd hgd)]
  have hw := hG t
  change (c.w.mapDomain (fun s => Quot.mk (Glue c d) (Sum.inl s)) +
    d.w.mapDomain (fun s => Quot.mk (Glue c d) (Sum.inr s)) : Quot (Glue c d) →₀ ℤ) t = _ at hw
  rw [Finsupp.add_apply, mapDomain_apply_sum, mapDomain_apply_sum] at hw
  simp only [hgc, hgd] at hw
  unfold coeqGenus
  rw [Fintype.sum_sum_type, ← sum_filter, ← sum_filter]
  simp only [Sum.elim_inl, Sum.elim_inr, glueRho, if_true]
  have hE : (univ.filter fun y => Quot.mk (Glue c d) (Sum.inr (d.i y)) = t) =
      univ.filter fun y => Quot.mk (Glue c d) (Sum.inl (c.o y)) = t := by
    ext y; simp only [mem_filter, mem_univ, true_and]
    rw [Quot.sound (Glue.mk y)]
  have h1 := sum_card_fiber c.i fun s => Quot.mk (Glue c d) (Sum.inl s) = t
  have h2 := sum_card_fiber c.o fun s => Quot.mk (Glue c d) (Sum.inl s) = t
  have h3 := sum_card_fiber d.i fun s => Quot.mk (Glue c d) (Sum.inr s) = t
  have h4 := sum_card_fiber d.o fun s => Quot.mk (Glue c d) (Sum.inr s) = t
  have hNI : Nat.card {a // (c.comp d).i a = t} =
      (univ.filter fun a => Quot.mk (Glue c d) (Sum.inl (c.i a)) = t).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  have hNO : Nat.card {a // (c.comp d).o a = t} =
      (univ.filter fun a => Quot.mk (Glue c d) (Sum.inr (d.o a)) = t).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  rw [hNI, hNO] at hw
  simp only [sum_add_distrib, sum_sub_distrib, ← Nat.cast_sum, h1, h2, h3, h4, hE,
    sum_const, card_filter] at hw ⊢
  push_cast at hw ⊢
  simp only [nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero] at hw ⊢
  linarith

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem isCoeq_glue (c : Cosp X Y) (d : Cosp Y Z) :
    IsCoeq (glueRho c d) (Quot.mk (Glue c d)) := by
  refine ⟨fun t => Quot.exists_rep t, fun y => Quot.sound (Glue.mk y), fun W f hf => ?_⟩
  refine ⟨Quot.lift f ?_, rfl⟩
  rintro _ _ ⟨y⟩
  exact hf y

/-- The gluing law for surfaces: `⟨c ∘ d; a, b⟩ = ∑_J ⟨c; a, e_J⟩ ⟨d; e'_J, b⟩`. -/
theorem FrobData.form_comp (c : Cosp X Y) (d : Cosp Y Z) (hc : c.IsSurface) (hd : d.IsSurface)
    (a : X → A) (b : Z → A) : D.form (c.comp d) a b = ∑ J : Y → D.ι,
      D.form c a (fun j => D.e (J j)) * D.form d (fun j => D.e' (J j)) b := by
  let _ := Fintype.ofFinite c.S
  let _ := Fintype.ofFinite d.S
  let _ : Fintype (Quot (Glue c d)) := Fintype.ofFinite (c.comp d).S
  have key := D.contract_all (Fintype.card Y) Y rfl (c.S ⊕ d.S) (Quot (Glue c d))
    (Sum.elim (fun x => .inl (c.i x)) fun z => .inr (d.o z)) (glueRho c d)
    (Sum.elim c.genus d.genus) (Quot.mk _) (c.comp d).genus (Sum.elim a b) (isCoeq_glue c d)
    (Cosp.genus_comp c d hc hd)
  unfold FrobData.form
  refine Eq.trans ?_ (key.symm.trans (sum_congr rfl fun J _ => ?_))
  · congr 1
    funext x; rcases x with x | z <;> rfl
  · rw [D.cval_mul, ← D.cval_equiv gluePts]
    congr 1
    · funext x; rcases x with ((x | z) | ⟨y, _ | _⟩) <;> rfl
    · funext x; rcases x with ((x | z) | ⟨y, _ | _⟩) <;> rfl

/-- Functoriality on surfaces: the map of a glued surface is the composite of the maps. -/
theorem FrobData.map_comp (c : Cosp X Y) (d : Cosp Y Z) (hc : c.IsSurface)
    (hd : d.IsSurface) : D.map (c.comp d) = D.map d ∘ₗ D.map c :=
  D.map_comp_of_gluing c d (D.form_comp c d hc hd)

end Glue

section Relabel

open scoped Classical TensorProduct

variable {X Y X' Y' : Type} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']

theorem FrobData.form_relabel (c : Cosp X Y) (α : X' ≃ X) (β : Y' ≃ Y) (a : X' → A)
    (b : Y' → A) : D.form (c.relabel α β) a b = D.form c (a ∘ α.symm) (b ∘ β.symm) := by
  let _ := Fintype.ofFinite c.S
  have hg : (c.relabel α β).genus = c.genus := funext fun (s : c.S) => by
    have hn : (c.relabel α β).npts s = c.npts s := by
      unfold Cosp.npts
      congr 1
      · rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        exact Fintype.card_congr (α.subtypeEquiv fun _ => Iff.rfl)
      · rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        exact Fintype.card_congr (β.subtypeEquiv fun _ => Iff.rfl)
    simp only [Cosp.genus, hn]
    rfl
  unfold FrobData.form
  rw [hg, ← D.cval_equiv (Equiv.sumCongr α β)]
  congr 1
  · funext x; rcases x with x | y <;> rfl
  · funext x; rcases x with x | y <;> simp

/-- Relabelling the boundary reindexes the tensor factors. -/
theorem FrobData.map_relabel (c : Cosp X Y) (α : X' ≃ X) (β : Y' ≃ Y) :
    D.map (c.relabel α β) = (PiTensorProduct.reindex k (fun _ => A) β.symm).toLinearMap ∘ₗ
      D.map c ∘ₗ (PiTensorProduct.reindex k (fun _ => A) α).toLinearMap := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod, D.map_tprod, D.form_relabel, map_sum, map_smul,
    Equiv.symm_symm]
  refine Fintype.sum_equiv (β.arrowCongr (Equiv.refl D.ι)) _ _ fun J => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq,
    Equiv.symm_apply_apply]
  rfl

end Relabel

open CategoryTheory

section Functor

open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The form is invariant under the relation on cospans: if `c` and `c'` are related, then they
define the same form `D.form c a b = D.form c' a b`. -/
theorem FrobData.form_rel {c c' : Cosp X Y} (h : c.Rel c') (a : X → A) (b : Y → A) :
    D.form c a b = D.form c' a b := by
  obtain ⟨e, hi, ho, hw⟩ := h
  let _ := Fintype.ofFinite c.S
  let _ := Fintype.ofFinite c'.S
  have hπ : Sum.elim c'.i c'.o = e ∘ Sum.elim c.i c.o :=
    funext (by rintro (x | y) <;> simp [hi, ho])
  have hg : c'.genus ∘ e = c.genus := funext fun s => by
    have hw' : c'.w (e s) = c.w s := by rw [← hw, Finsupp.mapDomain_equiv_apply]; simp
    have hn : c'.npts (e s) = c.npts s := by
      unfold Cosp.npts
      congr 1 <;> congr 1 <;> ext x <;> simp [← hi, ← ho]
    simp only [Cosp.genus, Function.comp_apply, hw', hn]
  unfold FrobData.form
  rw [hπ, D.cval_equiv_comp, hg]

theorem FrobData.map_rel {c c' : Cosp X Y} (h : c.Rel c') : D.map c = D.map c' := by
  unfold FrobData.map FrobData.formML
  simp only [D.form_rel h]

end Functor

section Mu

open scoped TensorProduct

/-- The structure map `A^{⊗ m} ⊗ A^{⊗ n} ≃ A^{⊗ (m + n)}`. -/
def frobMu (m n : ℕ) :
    ((⨂[k] _ : Fin m, A) ⊗[k] (⨂[k] _ : Fin n, A)) ≃ₗ[k] ⨂[k] _ : Fin (m + n), A :=
  (PiTensorProduct.tmulEquiv k A).trans (PiTensorProduct.reindex k (fun _ => A) finSumFinEquiv)

/-- The structure map is natural for the disjoint union of representatives. -/
theorem FrobData.map_krep_tensor {m n m' n' : ℕ} (W : KRep m n) (W' : KRep m' n') :
    D.map (KRep.tensor W W').1 ∘ₗ (frobMu (k := k) (A := A) m m').toLinearMap =
      (frobMu n n').toLinearMap ∘ₗ TensorProduct.map (D.map W.1) (D.map W'.1) := by
  apply TensorProduct.ext
  refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  refine PiTensorProduct.ext (MultilinearMap.ext fun b => ?_)
  simp only [KRep.tensor, D.map_relabel, LinearMap.compMultilinearMap_apply,
    LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    frobMu, LinearEquiv.trans_apply, TensorProduct.map_tmul, PiTensorProduct.tmulEquiv_apply,
    PiTensorProduct.reindex_tprod, Equiv.symm_symm]
  have h := D.map_tensor W.1 W'.1 a b
  have e : (fun i => Sum.elim a b (finSumFinEquiv.symm (finSumFinEquiv i))) = Sum.elim a b :=
    funext fun i => by simp
  rw [e, h]

end Mu

section Monoidal

open scoped TensorProduct

theorem frobMu_tprod {m n : ℕ} (a : Fin m → A) (b : Fin n → A) :
    frobMu (k := k) m n ((⨂ₜ[k] i, a i) ⊗ₜ (⨂ₜ[k] i, b i)) =
      ⨂ₜ[k] i, Sum.elim a b (finSumFinEquiv.symm i) := by
  simp only [frobMu, LinearEquiv.trans_apply, PiTensorProduct.tmulEquiv_apply,
    PiTensorProduct.reindex_tprod]

/-- The associativity law of `μ`. -/
theorem frobMu_assoc (a b c : ℕ) :
    (PiTensorProduct.reindex k (fun _ => A) (assocE a b c)).toLinearMap ∘ₗ
      (frobMu (k := k) (A := A) (a + b) c).toLinearMap ∘ₗ
        TensorProduct.map (frobMu a b).toLinearMap LinearMap.id =
      (frobMu a (b + c)).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (frobMu b c).toLinearMap ∘ₗ
          (TensorProduct.assoc k _ _ _).toLinearMap := by
  apply TensorProduct.ext
  apply TensorProduct.ext
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  refine PiTensorProduct.ext (MultilinearMap.ext fun y => ?_)
  refine PiTensorProduct.ext (MultilinearMap.ext fun z => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.assoc_tmul, frobMu_tprod, PiTensorProduct.reindex_tprod]
  congr 1
  funext i
  obtain ⟨j, rfl⟩ := (assocE a b c).surjective i
  rw [Equiv.symm_apply_apply]
  induction j using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left j => rw [assocE_castAdd_castAdd]; simp
    | right j => rw [assocE_castAdd_natAdd]; simp
  | right j => rw [assocE_natAdd]; simp

/-- The left unit law of `μ`. -/
theorem frobMu_left (n : ℕ) :
    (PiTensorProduct.reindex k (fun _ => A) (leftE n)).toLinearMap ∘ₗ
      (frobMu (k := k) (A := A) 0 n).toLinearMap ∘ₗ
        TensorProduct.map (PiTensorProduct.isEmptyEquiv (Fin 0)).symm.toLinearMap
          LinearMap.id = (TensorProduct.lid k _).toLinearMap := by
  apply TensorProduct.ext
  refine LinearMap.ext_ring ?_
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, LinearMap.id_apply,
    PiTensorProduct.isEmptyEquiv_symm_apply, one_smul, frobMu_tprod,
    PiTensorProduct.reindex_tprod, TensorProduct.lid_tmul]
  congr 1
  funext i
  obtain ⟨j, rfl⟩ := (leftE n).surjective i
  rw [Equiv.symm_apply_apply]
  induction j using Fin.addCases with
  | left j => exact j.elim0
  | right j => rw [leftE_natAdd, finSumFinEquiv_symm_apply_natAdd]; rfl

/-- The right unit law of `μ`. -/
theorem frobMu_right (n : ℕ) :
    (PiTensorProduct.reindex k (fun _ => A) (rightE n)).toLinearMap ∘ₗ
      (frobMu (k := k) (A := A) n 0).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id
          (PiTensorProduct.isEmptyEquiv (Fin 0)).symm.toLinearMap =
      (TensorProduct.rid k _).toLinearMap := by
  apply TensorProduct.ext
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  refine LinearMap.ext_ring ?_
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, LinearMap.id_apply,
    PiTensorProduct.isEmptyEquiv_symm_apply, one_smul, frobMu_tprod,
    PiTensorProduct.reindex_tprod, TensorProduct.rid_tmul]
  congr 1
  funext i
  obtain ⟨j, rfl⟩ := (rightE n).surjective i
  rw [Equiv.symm_apply_apply]
  induction j using Fin.addCases with
  | left j => rw [rightE_castAdd, finSumFinEquiv_symm_apply_castAdd]; rfl
  | right j => exact j.elim0

theorem bijective_of_twist {m n : ℕ} (φ : Fin (m + n) → Fin (n + m))
    (he : φ ∘ Sum.elim (Fin.castAdd n) (Fin.natAdd m) =
      Sum.elim (Fin.castAdd m) (Fin.natAdd n) ∘ Sum.swap) : φ.Bijective := by
  have h2 : (φ ∘ Sum.elim (Fin.castAdd n) (Fin.natAdd m)).Bijective := by
    rw [he]; exact (bijective_castAdd_natAdd n m).comp (Equiv.sumComm _ _).bijective
  exact (Function.Bijective.of_comp_iff φ (bijective_castAdd_natAdd m n)).mp h2

/-- A twist permutes the factors of `μ`. -/
theorem frobMu_twist {m n : ℕ} (e : Fin (m + n) ≃ Fin (n + m))
    (he : ⇑e ∘ Sum.elim (Fin.castAdd n) (Fin.natAdd m) =
      Sum.elim (Fin.castAdd m) (Fin.natAdd n) ∘ Sum.swap)
    (x : ⨂[k] _ : Fin m, A) (y : ⨂[k] _ : Fin n, A) :
    PiTensorProduct.reindex k (fun _ => A) e (frobMu m n (x ⊗ₜ y)) = frobMu n m (y ⊗ₜ x) := by
  have h : (PiTensorProduct.reindex k (fun _ => A) e).toLinearMap ∘ₗ
      (frobMu (k := k) (A := A) m n).toLinearMap =
      (frobMu n m).toLinearMap ∘ₗ (TensorProduct.comm k _ _).toLinearMap := by
    apply TensorProduct.ext
    refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
    refine PiTensorProduct.ext (MultilinearMap.ext fun b => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply,
      TensorProduct.mk_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, frobMu_tprod, PiTensorProduct.reindex_tprod]
    congr 1
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [Equiv.symm_apply_apply]
    induction j using Fin.addCases with
    | left j => rw [show e (Fin.castAdd n j) = Fin.natAdd n j from congrFun he (Sum.inl j)]; simp
    | right j =>
      rw [show e (Fin.natAdd m j) = Fin.castAdd m j from congrFun he (Sum.inr j)]; simp
  exact LinearMap.congr_fun h (x ⊗ₜ y)

/-- A cylinder of a twist acts on `μ (x ⊗ y)` as `μ (y ⊗ x)`. -/
theorem FrobData.map_twist {m n : ℕ} (W : KRep (m + n) (n + m))
    (hW : ∃ φ : Fin (m + n) → Fin (n + m), W.1.Rel (Cosp.graph φ) ∧
      φ ∘ Sum.elim (Fin.castAdd n) (Fin.natAdd m) =
        Sum.elim (Fin.castAdd m) (Fin.natAdd n) ∘ Sum.swap)
    (x : ⨂[k] _ : Fin m, A) (y : ⨂[k] _ : Fin n, A) :
    D.map W.1 (frobMu m n (x ⊗ₜ y)) = frobMu n m (y ⊗ₜ x) := by
  obtain ⟨φ, hφ, he⟩ := hW
  have hb := bijective_of_twist φ he
  rw [D.map_rel hφ, show Cosp.graph φ = Cosp.graph (Equiv.ofBijective φ hb) from rfl,
    D.map_graph]
  exact frobMu_twist _ he x y

theorem rel_conn_of_elem {m n : ℕ} (c : Cosp (Fin m) (Fin n)) (h1 : Nat.card c.S = 1)
    (hw : ∀ s, c.w s = (m : ℤ) + n - 2) : c.Rel (Cosp.conn m n ((m : ℤ) + n - 2)) := by
  obtain ⟨s₀, hs⟩ := Nat.card_eq_one_iff_exists.mp h1
  exact Cosp.rel_conn s₀ hs _ (by rw [← Cosp.w_eq_tot s₀ hs, hw])

theorem tprod_one_eq (x : ⨂[k] _ : Fin 1, A) :
    x = ⨂ₜ[k] _ : Fin 1, PiTensorProduct.subsingletonEquiv 0 x := by
  rw [← PiTensorProduct.subsingletonEquiv_symm_apply', LinearEquiv.symm_apply_apply]

/-- The pair of pants is the product under `A^{⊗ 1} ≃ A`. -/
theorem FrobData.mul_law (x y : ⨂[k] _ : Fin 1, A) :
    PiTensorProduct.subsingletonEquiv 0 (D.map (Cosp.conn 2 1 1) (frobMu 1 1 (x ⊗ₜ y))) =
      PiTensorProduct.subsingletonEquiv 0 x * PiTensorProduct.subsingletonEquiv 0 y := by
  rw [tprod_one_eq x, tprod_one_eq y, frobMu_tprod, D.map_pants]
  simp only [PiTensorProduct.subsingletonEquiv_apply_tprod]
  rfl

/-- The disc is the unit under `A^{⊗ 1} ≃ A`. -/
theorem FrobData.unit_law :
    PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 => A) 0
      (D.map (Cosp.conn 0 1 (-1)) ((PiTensorProduct.isEmptyEquiv (Fin 0)).symm 1)) = 1 := by
  rw [PiTensorProduct.isEmptyEquiv_symm_apply, one_smul, D.map_disc,
    PiTensorProduct.subsingletonEquiv_apply_tprod]

/-- The cap is the Frobenius form under `A^{⊗ 1} ≃ A`. -/
theorem FrobData.counit_law (x : ⨂[k] _ : Fin 1, A) :
    D.ε (PiTensorProduct.subsingletonEquiv 0 x) =
      PiTensorProduct.isEmptyEquiv (Fin 0) (D.map (Cosp.conn 1 0 (-1)) x) := by
  rw [tprod_one_eq x, D.map_codisc, map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod,
    smul_eq_mul, mul_one, PiTensorProduct.subsingletonEquiv_apply_tprod]

end Monoidal

end BordismSkeleton
