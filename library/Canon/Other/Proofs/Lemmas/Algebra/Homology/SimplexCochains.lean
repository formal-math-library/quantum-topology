import Canon.Other.Proofs.Lemmas.Algebra.Homology.AlternatingFaces
import Canon.Other.Proofs.Lemmas.Algebra.Homology.CocycleChains
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The simplicial groups of cochains and cocycles on simplices

The cochains of one degree on the standard simplices, zero on degenerate faces, form a simplicial
abelian group, and so do the cocycles. The coboundary maps the cochains onto the cocycles one
degree up, the kernel being the cocycles, and maps parametrised by the interval contract the
cochains.

## Main definitions

* `Canon.simplexCochainGroup`: the simplicial group of cochains.
* `Canon.simplexCocycleGroup`: the simplicial group of cocycles.
* `Canon.simplexCone`: a section of the coboundary over the cocycles.
* `Canon.simplexScale`: the contraction by the interval.
-/

open CategoryTheory Simplicial Opposite

namespace Canon

variable {m q q' q'' : ℕ}

section ExtendCochain

open Classical in
/-- A cochain on monotone maps of vertices, zero on the degenerate ones. -/
noncomputable def degenerateExtend (c : SimplexFace m q → ℤ) (f : Fin (m + 1) →o Fin (q + 1)) : ℤ :=
  if h : StrictMono f then c (OrderEmbedding.ofStrictMono f h) else 0

theorem degenerateExtend_coe (c : SimplexFace m q → ℤ) (v : SimplexFace m q) :
    degenerateExtend c v.toOrderHom = c v := by
  rw [degenerateExtend, dif_pos (show StrictMono v.toOrderHom from v.strictMono)]
  exact congrArg c (RelEmbedding.ext fun _ ↦ rfl)

theorem degenerateExtend_const (k : ℤ) (f : Fin 1 →o Fin (q + 1)) :
    degenerateExtend (fun _ : SimplexFace 0 q ↦ k) f = k :=
  dif_pos fun a b h ↦ absurd h (by
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    exact lt_irrefl _)

theorem degenerateExtend_eq_zero (c : SimplexFace m q → ℤ) {f : Fin (m + 1) →o Fin (q + 1)}
    (hf : ¬StrictMono f) : degenerateExtend c f = 0 :=
  dif_neg hf

theorem degenerateExtend_add (c c' : SimplexFace m q → ℤ) (f : Fin (m + 1) →o Fin (q + 1)) :
    degenerateExtend (c + c') f = degenerateExtend c f + degenerateExtend c' f := by
  by_cases h : StrictMono f <;> simp [degenerateExtend, h]

theorem simplexCoboundary_apply (c : SimplexFace m q → ℤ) (v : SimplexFace (m + 1) q) :
    simplexCoboundary m q c v =
      ∑ i : Fin (m + 2), (-1) ^ (i : ℕ) * c ((Fin.succAboveOrderEmb i).trans v) :=
  rfl

/-- The coboundary of the extension by zero is the extension of the coboundary. -/
theorem sum_degenerateExtend (c : SimplexFace m q → ℤ) (f : Fin (m + 2) →o Fin (q + 1)) :
    ∑ i : Fin (m + 2), (-1) ^ (i : ℕ) *
        degenerateExtend c (f.comp (Fin.succAboveOrderEmb i).toOrderHom) =
      degenerateExtend (simplexCoboundary m q c) f := by
  by_cases hf : StrictMono f
  · rw [degenerateExtend, dif_pos hf, simplexCoboundary_apply]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
    rw [degenerateExtend, dif_pos (show StrictMono (f.comp (Fin.succAboveOrderEmb i).toOrderHom)
      from hf.comp (Fin.succAboveOrderEmb i).strictMono)]
    exact congrArg c (RelEmbedding.ext fun _ ↦ rfl)
  rw [degenerateExtend_eq_zero _ hf]
  obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), f k.castSucc = f k.succ := by
    by_contra! h
    exact hf (Fin.strictMono_iff_lt_succ.2 fun k ↦
      lt_of_le_of_ne (f.monotone (Fin.castSucc_le_succ k)) (h k))
  have hne : ∀ i : Fin (m + 2), i ≠ k.castSucc → i ≠ k.succ →
      ¬StrictMono (f.comp (Fin.succAboveOrderEmb i).toOrderHom) := fun i h₁ h₂ h ↦ by
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq h₁.symm
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq h₂.symm
    have hab : a < b := (Fin.succAbove_lt_succAbove_iff).1 (ha.symm ▸ hb.symm ▸
      Fin.castSucc_lt_succ (i := k))
    exact (h hab).ne ((congrArg f ha).trans (hk.trans (congrArg f hb).symm))
  have heq : f.comp (Fin.succAboveOrderEmb k.castSucc).toOrderHom =
      f.comp (Fin.succAboveOrderEmb k.succ).toOrderHom := OrderHom.ext _ _ <| funext fun a ↦ by
    show f (k.castSucc.succAbove a) = f (k.succ.succAbove a)
    rcases lt_trichotomy a k with h | rfl | h
    · rw [Fin.succAbove_castSucc_of_lt _ _ h, Fin.succAbove_succ_of_le _ _ h.le]
    · rw [Fin.succAbove_castSucc_self, Fin.succAbove_succ_self, hk]
    · rw [Fin.succAbove_castSucc_of_le _ _ h.le, Fin.succAbove_succ_of_lt _ _ h]
  rw [Finset.sum_eq_add k.castSucc k.succ Fin.castSucc_lt_succ.ne
    (fun i _ h ↦ by rw [degenerateExtend_eq_zero _ (hne i h.1 h.2), mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h), heq,
    Fin.val_succ, Fin.val_castSucc, pow_succ]
  ring

end ExtendCochain

/-- The pullback of cochains along a monotone map of vertices. -/
noncomputable def simplexPull (f : Fin (q' + 1) →o Fin (q + 1)) :
    (SimplexFace m q → ℤ) →+ (SimplexFace m q' → ℤ) where
  toFun c v := degenerateExtend c (f.comp v.toOrderHom)
  map_zero' := by
    funext v
    simp [degenerateExtend]
  map_add' c c' := funext fun _ ↦ degenerateExtend_add c c' _

theorem degenerateExtend_simplexPull (f : Fin (q' + 1) →o Fin (q + 1)) (c : SimplexFace m q → ℤ)
    (g : Fin (m + 1) →o Fin (q' + 1)) :
    degenerateExtend (simplexPull f c) g = degenerateExtend c (f.comp g) := by
  by_cases hg : StrictMono g
  · rw [degenerateExtend, dif_pos hg]
    rfl
  · rw [degenerateExtend_eq_zero _ hg, degenerateExtend_eq_zero _ fun h ↦ hg fun a b hab ↦
      lt_of_le_of_ne (g.monotone hab.le) fun e ↦ (h hab).ne (congrArg f e)]

theorem simplexPull_id (c : SimplexFace m q → ℤ) :
    simplexPull (OrderHom.id (α := Fin (q + 1))) c = c :=
  funext fun v ↦ degenerateExtend_coe c v

theorem simplexPull_comp (f : Fin (q' + 1) →o Fin (q + 1)) (g : Fin (q'' + 1) →o Fin (q' + 1))
    (c : SimplexFace m q → ℤ) : simplexPull (f.comp g) c = simplexPull g (simplexPull f c) :=
  funext fun v ↦ (degenerateExtend_simplexPull f c (g.comp v.toOrderHom)).symm

theorem simplexCoboundary_simplexPull (f : Fin (q' + 1) →o Fin (q + 1))
    (c : SimplexFace m q → ℤ) :
    simplexCoboundary m q' (simplexPull f c) = simplexPull f (simplexCoboundary m q c) :=
  funext fun v ↦ sum_degenerateExtend c (f.comp v.toOrderHom)

theorem simplexCoboundary_simplexCoboundary (c : SimplexFace m q → ℤ) :
    simplexCoboundary (m + 1) q (simplexCoboundary m q c) = 0 := by
  funext v
  simp only [simplexCoboundary_apply, Finset.mul_sum, Pi.zero_apply]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    (sum_sum_alternating_eq_zero
      (fun i j ↦ c ((Fin.succAboveOrderEmb i).trans ((Fin.succAboveOrderEmb j).trans v)))
      fun i j hij ↦ congrArg c (RelEmbedding.ext fun a ↦ congrArg v ?_))
  · rw [smul_eq_mul, ← mul_assoc, ← pow_add, add_comm]
  · exact (congr($(SimplexCategory.δ_comp_δ hij).toOrderHom a) :)

/-- The simplicial group of cochains of degree `m`. -/
noncomputable def simplexCochainGroup (m : ℕ) : SimplicialObject AddCommGrpCat.{0} where
  obj n := AddCommGrpCat.of (SimplexFace m n.unop.len → ℤ)
  map f := AddCommGrpCat.ofHom (simplexPull f.unop.toOrderHom)
  map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun c ↦ simplexPull_id c)
  map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun c ↦
    simplexPull_comp f.unop.toOrderHom g.unop.toOrderHom c)

/-- The pullback of cocycles. -/
noncomputable def simplexCocycles.pull (f : Fin (q' + 1) →o Fin (q + 1)) :
    simplexCocycles m q →+ simplexCocycles m q' :=
  ((simplexPull f).comp (simplexCocycles m q).subtype).codRestrict _ fun c ↦ by
    show simplexCoboundary m q' (simplexPull f c.1) = 0
    rw [simplexCoboundary_simplexPull, show simplexCoboundary m q c.1 = 0 from c.2, map_zero]

theorem simplexCocycles.pull_succAbove (i : Fin (q + 2)) (c : simplexCocycles m (q + 1)) :
    pull (Fin.succAboveOrderEmb i).toOrderHom c = face i c :=
  Subtype.ext (funext fun v ↦
    degenerateExtend_coe c.1 (v.trans (Fin.succAboveOrderEmb i)))

/-- The simplicial group of cocycles of degree `m`. -/
noncomputable def simplexCocycleGroup (m : ℕ) : SimplicialObject AddCommGrpCat.{0} where
  obj n := AddCommGrpCat.of (simplexCocycles m n.unop.len)
  map f := AddCommGrpCat.ofHom (simplexCocycles.pull f.unop.toOrderHom)
  map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun c ↦ Subtype.ext (simplexPull_id c.1))
  map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun c ↦
    Subtype.ext (simplexPull_comp f.unop.toOrderHom g.unop.toOrderHom c.1))

/-- The inclusion of the cocycles into the cochains. -/
noncomputable def simplexCocycleGroup.incl (m : ℕ) :
    simplexCocycleGroup m ⟶ simplexCochainGroup m where
  app n := AddCommGrpCat.ofHom (simplexCocycles m n.unop.len).subtype
  naturality _ _ _ := rfl

/-- The coboundary onto the cocycles. -/
noncomputable def simplexCocycles.ofCochain (m q : ℕ) :
    (SimplexFace m q → ℤ) →+ simplexCocycles (m + 1) q :=
  (simplexCoboundary m q).codRestrict _ simplexCoboundary_simplexCoboundary

/-- The coboundary as a map of simplicial groups onto the cocycles one degree up. -/
noncomputable def simplexCocycleGroup.ofCochain (m : ℕ) :
    simplexCochainGroup m ⟶ simplexCocycleGroup (m + 1) where
  app n := AddCommGrpCat.ofHom (simplexCocycles.ofCochain m n.unop.len)
  naturality _ _ f := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun c ↦
    Subtype.ext (simplexCoboundary_simplexPull f.unop.toOrderHom c))

/-- The cone from the first vertex: a section of the coboundary over the cocycles. -/
def simplexCone (m q : ℕ) : (SimplexFace (m + 1) q → ℤ) →+ (SimplexFace m q → ℤ) where
  toFun w v := if h : 0 < v 0 then w (OrderEmbedding.ofStrictMono (Fin.cons 0 v)
    (Fin.strictMono_iff_lt_succ.2 fun i ↦ by
      cases i using Fin.cases with
      | zero => simpa using h
      | succ i => simp [v.strictMono (Fin.castSucc_lt_succ (i := i))])) else 0
  map_zero' := by
    funext v
    by_cases h : 0 < v 0 <;> simp [h]
  map_add' w w' := by
    funext v
    by_cases h : 0 < v 0 <;> simp [h]

theorem simplexCoboundary_simplexCone {w : SimplexFace (m + 1) q → ℤ}
    (hw : w ∈ simplexCocycles (m + 1) q) :
    simplexCoboundary m q (simplexCone m q w) = w := by
  funext v
  rw [simplexCoboundary_apply]
  by_cases h : 0 < v 0
  · have hs : StrictMono (Fin.cons 0 v : Fin (m + 3) → Fin (q + 1)) :=
      Fin.strictMono_iff_lt_succ.2 fun i ↦ by
        cases i using Fin.cases with
        | zero => simpa using h
        | succ i => simp [v.strictMono (Fin.castSucc_lt_succ (i := i))]
    have h₀ := congrFun (AddMonoidHom.mem_ker.1 hw) (OrderEmbedding.ofStrictMono _ hs)
    rw [simplexCoboundary_apply, Fin.sum_univ_succ] at h₀
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_mul,
      Finset.sum_neg_distrib, Pi.zero_apply] at h₀
    rw [add_neg_eq_zero] at h₀
    refine (Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_).trans (h₀.symm.trans ?_)
    ·
      have hi : 0 < v (i.succAbove 0) := h.trans_le (v.monotone (Fin.zero_le _))
      refine (dif_pos hi).trans ?_
      refine congrArg w (RelEmbedding.ext fun a ↦ ?_)
      cases a using Fin.cases with
      | zero => simp
      | succ a => simp [Fin.succ_succAbove_succ]
    · exact congrArg w (RelEmbedding.ext fun a ↦ by simp)
  · have h0 : v 0 = 0 := le_antisymm (not_lt.1 h) (Fin.zero_le _)
    rw [Finset.sum_eq_single (0 : Fin (m + 2)) (fun i _ hi ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    · have h1 : 0 < v ((0 : Fin (m + 2)).succAbove 0) := h0 ▸ v.strictMono (by simp)
      rw [Fin.val_zero, pow_zero, one_mul]
      refine (dif_pos h1).trans ?_
      refine congrArg w (RelEmbedding.ext fun a ↦ ?_)
      cases a using Fin.cases with
      | zero => simpa using h0.symm
      | succ a => simp
    · refine mul_eq_zero_of_right _ (dif_neg (not_lt.2 (le_of_eq ?_)))
      show v (i.succAbove 0) = 0
      rw [Fin.succAbove_ne_zero_zero hi]
      exact h0

theorem simplexCocycles.ofCochain_eq_zero {c : SimplexFace m q → ℤ} :
    ofCochain m q c = 0 ↔ c ∈ simplexCocycles m q :=
  Subtype.ext_iff

/-- There are no cocycles of degree above the dimension but zero. -/
theorem simplexCocycles.subsingleton_of_lt (h : q < m) : Subsingleton (simplexCocycles m q) :=
  have : IsEmpty (SimplexFace m q) := ⟨fun v ↦ by
    have := Fintype.card_le_of_injective v v.injective
    simp only [Fintype.card_fin] at this
    omega⟩
  inferInstance

instance simplexCocycles.instFinite : Module.Finite ℤ (simplexCocycles m q) :=
  have : Finite (SimplexFace m q) := Finite.of_injective _ DFunLike.coe_injective
  Module.Finite.of_injective (simplexCocycles m q).subtype.toIntLinearMap Subtype.val_injective

instance simplexCocycles.instFree : Module.Free ℤ (simplexCocycles m q) :=
  Module.free_of_finite_type_torsion_free'

/-- The value at the first vertex of a cocycle of degree zero. -/
def simplexCocycles.zeroEquiv (q : ℕ) : simplexCocycles 0 q ≃+ ℤ where
  toFun c := c.1 (OrderEmbedding.ofStrictMono (fun _ ↦ 0) fun a b h ↦ absurd h (by omega))
  invFun k := ⟨fun _ ↦ k, funext fun v ↦ by
    rw [simplexCoboundary_apply]
    simp⟩
  left_inv c := Subtype.ext (funext fun v ↦ by
    by_cases h : v 0 = 0
    · exact congrArg c.1 (RelEmbedding.ext fun a ↦ by rw [Fin.fin_one_eq_zero a]; exact h.symm)
    · have h' : (0 : Fin (q + 1)) < v 0 := Fin.pos_iff_ne_zero.2 h
      have e := congrFun (AddMonoidHom.mem_ker.1 c.2) (OrderEmbedding.ofStrictMono ![0, v 0]
        (Fin.strictMono_iff_lt_succ.2 fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h'))
      rw [simplexCoboundary_apply, Fin.sum_univ_two, Pi.zero_apply] at e
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul] at e
      rw [add_neg_eq_zero] at e
      refine Eq.trans ?_ (e.symm.trans ?_)
      · exact congrArg c.1 (RelEmbedding.ext fun a ↦ by rw [Fin.fin_one_eq_zero a]; rfl)
      · exact congrArg c.1 (RelEmbedding.ext fun a ↦ by rw [Fin.fin_one_eq_zero a]; rfl))
  right_inv _ := rfl
  map_add' _ _ := rfl

section Scale

variable {n : SimplexCategory}

open Classical in
/-- Cuts a cochain off at the second end of the interval. -/
noncomputable def simplexScale (m : ℕ) (t : n ⟶ ⦋1⦌) :
    (SimplexFace m n.len → ℤ) →+ (SimplexFace m n.len → ℤ) where
  toFun c v := if ∀ a, t.toOrderHom (v a) = 0 then c v else 0
  map_zero' := by ext; simp
  map_add' c c' := by
    funext v
    simp only [Pi.add_apply]
    split_ifs <;> simp

theorem degenerateExtend_simplexScale {p : ℕ} (t : (⦋p⦌ : SimplexCategory) ⟶ ⦋1⦌)
    (c : SimplexFace m p → ℤ) (f : Fin (m + 1) →o Fin (p + 1)) :
    degenerateExtend (simplexScale m (n := ⦋p⦌) t c) f =
      if ∀ a, t.toOrderHom (f a) = 0 then degenerateExtend c f else 0 := by
  classical
  by_cases h : StrictMono f
  · rw [degenerateExtend, dif_pos h, degenerateExtend, dif_pos h]
    rfl
  · rw [degenerateExtend_eq_zero _ h, degenerateExtend_eq_zero _ h, ite_self]

theorem simplexScale_natural {p p' : ℕ} (α : (⦋p'⦌ : SimplexCategory) ⟶ ⦋p⦌)
    (t : (⦋p⦌ : SimplexCategory) ⟶ ⦋1⦌) (c : SimplexFace m p → ℤ) :
    simplexScale m (n := ⦋p'⦌) (α ≫ t) (simplexPull α.toOrderHom c) =
      simplexPull α.toOrderHom (simplexScale m (n := ⦋p⦌) t c) :=
  funext fun v ↦ (degenerateExtend_simplexScale t c (α.toOrderHom.comp v.toOrderHom)).symm

theorem simplexScale_zero : simplexScale m (intervalEnd 0 n) = AddMonoidHom.id _ := by
  ext c v
  exact if_pos fun _ ↦ rfl

theorem simplexScale_one : simplexScale m (intervalEnd 1 n) = 0 := by
  ext c v
  exact if_neg fun h ↦ by simpa using (show (1 : Fin 2) = 0 from h 0)

end Scale

end Canon
