/-
Objects of the centre of Vec_G whose braiding permutes a basis.
-/
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.DrinfeldCenter.Forget
import Canon.Lemmas.TensorCat.VecG.ToricModular
import Canon.ReshetikhinTuraev.Invariant

/-!
# Braids on an object whose braiding permutes a basis

In the centre of `VecG k 1` let `Z` be an object with `β_ Z Z` a permutation `σ` of the pairs of
basis vectors.  Then every braid permutes the tuples of basis vectors, and the trace of a braid
preceded by projections onto sets of basis vectors is the number of allowed fixed tuples.

## Main results

* `TensorCat.VecG.isBasisMap_rep`: a word acts by the product of the moves of its letters.
* `TensorCat.VecG.endScalar_ribbonTrace_proj_rep`: the trace is the number of fixed tuples.
-/

universe u

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace TensorCat

namespace VecG

open groupCohomology

section BasisMap

variable {k : Type u} [CommRing k] {G : Type} [Group G] {ω : mulCocycles₃ G kˣ}
  {X Y Z W : VecG k ω}

/-- A morphism sends the basis vector `i` to the basis vector `e i`. -/
def IsBasisMap (f : X ⟶ Y) (e : X.ι → Y.ι) : Prop :=
  ∀ i j, mat f i j = if e i = j then 1 else 0

/-- The identity is a map of bases. -/
theorem isBasisMap_id (X : VecG k ω) : IsBasisMap (𝟙 X) id :=
  fun i j => mat_id_apply X i j

/-- Maps of bases compose. -/
theorem IsBasisMap.comp {f : X ⟶ Y} {g : Y ⟶ Z} {e : X.ι → Y.ι} {e' : Y.ι → Z.ι}
    (hf : IsBasisMap f e) (hg : IsBasisMap g e') : IsBasisMap (f ≫ g) (e' ∘ e) := by
  intro i l
  rw [mat_comp_apply, Finset.sum_eq_single (e i)]
  · simp [hf i, hg (e i) l]
  · intro j _ hj
    simp [hf i, Ne.symm hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The inverse of an isomorphism that is a bijection of bases is the inverse bijection. -/
theorem IsBasisMap.inv {f : X ≅ Y} {e : X.ι ≃ Y.ι} (hf : IsBasisMap f.hom e) :
    IsBasisMap f.inv e.symm := by
  intro j i
  have h : mat (f.hom ≫ f.inv) (e.symm j) i = if e.symm j = i then 1 else 0 := by
    rw [f.hom_inv_id]
    exact mat_id_apply X _ i
  rw [mat_comp_apply, Finset.sum_eq_single j] at h
  · rw [hf, if_pos (e.apply_symm_apply j), one_mul] at h
    exact h
  · intro b _ hb
    rw [hf, e.apply_symm_apply, if_neg (Ne.symm hb), zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ _) hj

/-- A tensor product of maps of bases. -/
theorem IsBasisMap.tensorHom {f : X ⟶ Y} {g : Z ⟶ W} {e : X.ι → Y.ι} {e' : Z.ι → W.ι}
    (hf : IsBasisMap f e) (hg : IsBasisMap g e') : IsBasisMap (f ⊗ₘ g) (Prod.map e e') := by
  intro p q
  rw [mat_tensorHom, hf, hg]
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := q
  simp only [Prod.map_apply]
  by_cases h1 : e i = i'
  · by_cases h2 : e' j = j'
    · simp [h1, h2]
    · rw [if_neg h2, mul_zero]
      exact (if_neg fun h => h2 (congrArg Prod.snd h)).symm
  · rw [if_neg h1, zero_mul]
    exact (if_neg fun h => h1 (congrArg Prod.fst h)).symm

/-- Whiskering a map of bases on the left. -/
theorem IsBasisMap.whiskerLeft (X : VecG k ω) {g : Z ⟶ W} {e' : Z.ι → W.ι}
    (hg : IsBasisMap g e') : IsBasisMap (X ◁ g) (Prod.map id e') := by
  rw [← id_tensorHom]
  exact (isBasisMap_id X).tensorHom hg

/-- Whiskering a map of bases on the right. -/
theorem IsBasisMap.whiskerRight {f : X ⟶ Y} {e : X.ι → Y.ι} (hf : IsBasisMap f e)
    (Z : VecG k ω) : IsBasisMap (f ▷ Z) (Prod.map e id) := by
  rw [← tensorHom_id]
  exact hf.tensorHom (isBasisMap_id Z)

end BasisMap

section Moves

variable {S : Type} {n : ℕ}

/-- The move of `σ` on two different entries of a tuple. -/
def pairMove (σ : S × S → S × S) (p q : Fin n) (x : Fin n → S) : Fin n → S :=
  fun a => if a = p then (σ (x p, x q)).1 else if a = q then (σ (x p, x q)).2 else x a

/-- The move of a bijection on two different entries, as a bijection of tuples. -/
def pairMovePerm (σ : S × S ≃ S × S) (p q : Fin n) (h : p ≠ q) : Equiv.Perm (Fin n → S) where
  toFun := pairMove σ p q
  invFun := pairMove σ.symm p q
  left_inv x := by
    funext a
    simp only [pairMove, if_true, if_neg h.symm, Prod.mk.eta, Equiv.symm_apply_apply]
    split_ifs with h1 h2 <;> simp_all
  right_inv x := by
    funext a
    simp only [pairMove, if_true, if_neg h.symm, Prod.mk.eta, Equiv.apply_symm_apply]
    split_ifs with h1 h2 <;> simp_all

/-- The move of a letter: `σ` for a positive one, its inverse for a negative one. -/
def letterMove (σ : S × S ≃ S × S) (a : Fin (n - 1) × Bool) : Equiv.Perm (Fin n → S) :=
  let e := pairMovePerm σ (⟨a.1.val, by have := a.1.isLt; omega⟩ : Fin n)
    ⟨a.1.val + 1, by have := a.1.isLt; omega⟩ (by simp [Fin.ext_iff])
  if a.2 then e else e.symm

/-- The move of a word: the product of the moves of its letters. -/
def wordMove (σ : S × S ≃ S × S) (w : List (Fin (n - 1) × Bool)) : Equiv.Perm (Fin n → S) :=
  (w.map (letterMove σ)).prod

end Moves

variable {k : Type u} [CommRing k] {G : Type} [Group G]
  (Z : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)))

/-- The basis of the underlying object. -/
abbrev centerBasis : Type := ((DrinfeldCenter.forget (VecG k (1 : mulCocycles₃ G kˣ))).obj Z).ι

/-- The basis of a tensor power, read as tuples. -/
def powBasis : (n : ℕ) → centerBasis (BraidRep.tensorPow Z n) ≃ (Fin n → centerBasis Z)
  | 0 => Equiv.ofUnique PUnit _
  | n + 1 => ((Equiv.refl _).prodCongr (powBasis n)).trans (Fin.consEquiv fun _ => centerBasis Z)

/-- The coordinates of a basis vector of a tensor power. -/
theorem powBasis_succ (n : ℕ) (i : centerBasis Z) (t : centerBasis (BraidRep.tensorPow Z n)) :
    powBasis Z (n + 1) (i, t) = Fin.cons i (powBasis Z n t) := rfl

/-- The associator of the trivial cocycle is the bijection of bases. -/
theorem isBasisMap_associator (A B C : VecG k (1 : mulCocycles₃ G kˣ)) :
    IsBasisMap (α_ A B C).hom (Equiv.prodAssoc A.ι B.ι C.ι) := fun _ _ => by
  rw [mat_associator_hom]
  rfl

variable {Z} {σ : centerBasis Z × centerBasis Z ≃ centerBasis Z × centerBasis Z}

/-- A generator moves two neighbouring basis vectors. -/
theorem isBasisMap_gen
    (h : IsBasisMap ((DrinfeldCenter.forget (VecG k (1 : mulCocycles₃ G kˣ))).map (β_ Z Z).hom) σ) :
    ∀ (n : ℕ) (i : Fin n),
      IsBasisMap ((DrinfeldCenter.forget (VecG k (1 : mulCocycles₃ G kˣ))).map
          (BraidRep.gen Z n i).hom)
        ((powBasis Z (n + 1)).trans ((pairMovePerm σ i.castSucc i.succ (by simp [Fin.ext_iff])).trans
          (powBasis Z (n + 1)).symm))
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      let F := DrinfeldCenter.forget (VecG k (1 : mulCocycles₃ G kˣ))
      have hα := isBasisMap_associator (F.obj Z) (F.obj Z) (F.obj (BraidRep.tensorPow Z n))
      intro p q
      have hc := (((IsBasisMap.inv (f := α_ (F.obj Z) (F.obj Z) (F.obj (BraidRep.tensorPow Z n)))
        hα).comp (h.whiskerRight (F.obj (BraidRep.tensorPow Z n)))).comp hα) p q
      have hg : F.map (BraidRep.gen Z (n + 1) 0).hom =
          ((α_ (F.obj Z) (F.obj Z) (F.obj (BraidRep.tensorPow Z n))).inv ≫
            F.map (β_ Z Z).hom ▷ F.obj (BraidRep.tensorPow Z n)) ≫
          (α_ (F.obj Z) (F.obj Z) (F.obj (BraidRep.tensorPow Z n))).hom := by
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        change F.map ((α_ Z Z (BraidRep.tensorPow Z n)).inv ≫
          (β_ Z Z).hom ▷ BraidRep.tensorPow Z n ≫ (α_ Z Z (BraidRep.tensorPow Z n)).hom) = _
        rw [F.map_comp, F.map_comp, DrinfeldCenter.forget_map_associator_inv]
        rfl
      refine ((congrArg (fun t => mat t p q) hg).trans hc).trans ?_
      obtain ⟨a, b, t⟩ := p
      congr 2
      change _ = (powBasis Z (n + 1 + 1)).symm _
      refine (Equiv.eq_symm_apply _).mpr ?_
      funext j
      induction j using Fin.cases with
      | zero => simp [pairMovePerm, pairMove]; rfl
      | succ j =>
        induction j using Fin.cases with
        | zero => simp [pairMovePerm, pairMove]; rfl
        | succ j =>
          simp [pairMovePerm, pairMove, Fin.ext_iff]
          rfl
    | succ i =>
      intro p q
      refine ((isBasisMap_gen h n i).whiskerLeft _ p q).trans ?_
      obtain ⟨a, t⟩ := p
      congr 2
      change _ = (powBasis Z (n + 1 + 1)).symm _
      refine (Equiv.eq_symm_apply _).mpr ?_
      funext j
      induction j using Fin.cases with
      | zero =>
        change a = pairMove σ i.succ.castSucc i.succ.succ (Fin.cons a (powBasis Z (n + 1) t)) 0
        simp [pairMove, Fin.castSucc_succ, (Fin.succ_ne_zero _).symm]
        rfl
      | succ j =>
        change powBasis Z (n + 1) ((powBasis Z (n + 1)).symm
            (pairMove σ i.castSucc i.succ (powBasis Z (n + 1) t))) j =
          pairMove σ i.succ.castSucc i.succ.succ (Fin.cons a (powBasis Z (n + 1) t)) j.succ
        rw [Equiv.apply_symm_apply]
        simp [pairMove, Fin.castSucc_succ]
        rfl

/-- A word moves the tuples by the product of the moves of its letters. -/
theorem isBasisMap_rep
    (h : IsBasisMap ((DrinfeldCenter.forget (VecG k (1 : mulCocycles₃ G kˣ))).map (β_ Z Z).hom) σ)
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    IsBasisMap ((DrinfeldCenter.forget (VecG k (1 : mulCocycles₃ G kˣ))).map
        (BraidRep.rep Z n (Braid.BraidGroup.mk n (FreeGroup.mk w))).hom)
      ((powBasis Z n).trans ((wordMove σ w).trans (powBasis Z n).symm)) := by
  let F := DrinfeldCenter.forget (VecG k (1 : mulCocycles₃ G kˣ))
  induction w with
  | nil =>
    rw [show FreeGroup.mk ([] : List (Fin (n - 1) × Bool)) = 1 from rfl, map_one, map_one]
    intro p q
    refine ((congrArg (fun t => mat t p q) (F.map_id _)).trans (mat_id_apply _ p q)).trans ?_
    simp [wordMove]
  | cons a w ih =>
    rw [show FreeGroup.mk (a :: w) = FreeGroup.mk [a] * FreeGroup.mk w from rfl, map_mul, map_mul]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := a.1.isLt; omega⟩
    have hσ := isBasisMap_gen (σ := σ) h m a.1
    have ha : IsBasisMap (F.map (BraidRep.rep Z (m + 1)
          (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk [a]))).hom)
        ((powBasis Z (m + 1)).trans ((letterMove σ a).trans (powBasis Z (m + 1)).symm)) := by
      obtain ⟨i, s⟩ := a
      cases s
      · rw [show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv,
          Braid.BraidGroup.mk_of, map_inv, BraidRep.rep_σ]
        exact IsBasisMap.inv (f := F.mapIso (BraidRep.gen Z m i)) hσ
      · rw [show FreeGroup.mk [(i, true)] = FreeGroup.of i from rfl, Braid.BraidGroup.mk_of,
          BraidRep.rep_σ]
        exact hσ
    intro p q
    refine ((congrArg (fun t => mat t p q) (F.map_comp _ _)).trans ((ih.comp ha) p q)).trans ?_
    refine if_congr (Iff.of_eq ?_) rfl rfl
    congr 1
    simp only [wordMove, List.map_cons, List.prod_cons]
    change (powBasis Z (m + 1)).symm (letterMove σ a (powBasis Z (m + 1)
      ((powBasis Z (m + 1)).symm ((w.map (letterMove σ)).prod (powBasis Z (m + 1) p))))) =
      (powBasis Z (m + 1)).symm
        ((letterMove σ a * (w.map (letterMove σ)).prod) (powBasis Z (m + 1) p))
    rw [Equiv.apply_symm_apply, Equiv.Perm.mul_apply]

section Trace

/-- A morphism is the projection onto the basis vectors in `A`. -/
def IsProjMap {G : Type} [Group G] {k : Type u} [CommRing k] {ω : mulCocycles₃ G kˣ}
    {X : VecG k ω} (f : X ⟶ X) (A : X.ι → Prop) [DecidablePred A] : Prop :=
  ∀ i j, mat f i j = if i = j ∧ A i then 1 else 0

variable {k : Type u} [Field k] {G : Type} [Group G]
  {Z : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))}

/-- A tensor product of projections is the projection onto the allowed tuples. -/
theorem isProjMap_tensorPowMap : ∀ (n : ℕ) (f : Fin n → (Z ⟶ Z))
    (A : Fin n → centerBasis Z → Prop) [∀ a, DecidablePred (A a)],
    (∀ a, IsProjMap ((DrinfeldCenter.forget (VecG k (1 : mulCocycles₃ G kˣ))).map (f a)) (A a)) →
      IsProjMap ((DrinfeldCenter.forget (VecG k (1 : mulCocycles₃ G kˣ))).map
          (ReshetikhinTuraev.braidClosureValue.tensorPowMap n f))
        (fun t => ∀ a, A a (powBasis Z n t a))
  | 0, _, A, _, _ => fun i j => by
    classical
    refine (mat_id_apply (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ))) i j).trans ?_
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd ⟨h1, fun a => a.elim0⟩ h2
    · exact absurd h3.1 h1
    · rfl
  | n + 1, f, A, _, h => fun i j => by
    classical
    obtain ⟨a, t⟩ := i
    obtain ⟨a', t'⟩ := j
    refine (congrArg₂ (· * ·) (h 0 a a')
      (isProjMap_tensorPowMap n (fun j => f j.succ) (fun j => A j.succ) (fun j => h j.succ)
        t t')).trans ?_
    rw [ite_zero_mul_ite_zero, one_mul]
    split_ifs with h1 h2 h3
    · rfl
    · obtain ⟨⟨rfl, h0⟩, rfl, hs⟩ := h1
      exact absurd ⟨rfl, fun l => Fin.cases h0 hs l⟩ h2
    · exact absurd ⟨⟨congrArg Prod.fst h3.1, h3.2 0⟩, congrArg Prod.snd h3.1,
        fun l => h3.2 l.succ⟩ h1
    · rfl

/-- **The trace of a braid is the number of fixed tuples.** -/
theorem endScalar_ribbonTrace_proj_rep
    {σ : centerBasis Z × centerBasis Z ≃ centerBasis Z × centerBasis Z}
    (hσ : IsBasisMap ((DrinfeldCenter.forget (VecG k (1 : mulCocycles₃ G kˣ))).map (β_ Z Z).hom) σ)
    {n : ℕ} (f : Fin n → (Z ⟶ Z)) (A : Fin n → centerBasis Z → Prop) [∀ a, DecidablePred (A a)]
    (hf : ∀ a, IsProjMap ((DrinfeldCenter.forget (VecG k (1 : mulCocycles₃ G kˣ))).map (f a))
      (A a))
    (w : List (Fin (n - 1) × Bool)) :
    endScalar k (ribbonTrace
        (pivotalTwist (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))) pivotalIso
          pivotalIso_naturality)
        (ReshetikhinTuraev.braidClosureValue.tensorPowMap n f ≫
          (BraidRep.rep Z n (Braid.BraidGroup.mk n (FreeGroup.mk w))).hom)) =
      (Nat.card {x : Fin n → centerBasis Z // (∀ a, A a (x a)) ∧ wordMove σ w x = x} : k) := by
  classical
  let F := DrinfeldCenter.forget (VecG k (1 : mulCocycles₃ G kˣ))
  have hid : 𝟙 (𝟙_ (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)))) ≠ 0 := fun h =>
    id_unit_ne_zero (1 : mulCocycles₃ G kˣ) (congrArg F.map h)
  rw [ribbonTrace_pivotalTwist_drinfeldCenter, endScalar_smul_id k hid]
  have hdiag : ∀ p, mat (F.map (ReshetikhinTuraev.braidClosureValue.tensorPowMap n f ≫
      (BraidRep.rep Z n (Braid.BraidGroup.mk n (FreeGroup.mk w))).hom)) p p =
      if (∀ a, A a (powBasis Z n p a)) ∧ wordMove σ w (powBasis Z n p) = powBasis Z n p
      then 1 else 0 := fun p => by
    rw [F.map_comp]
    refine (mat_comp_apply _ _ p p).trans ((Finset.sum_eq_single p ?_ ?_).trans ?_)
    · intro j _ hj
      rw [isProjMap_tensorPowMap n f A hf p j, if_neg fun h => hj h.1.symm, zero_mul]
    · exact fun h => absurd (Finset.mem_univ p) h
    · rw [isProjMap_tensorPowMap n f A hf p p, isBasisMap_rep hσ w p p, ite_zero_mul_ite_zero,
        one_mul]
      refine if_congr ?_ rfl rfl
      simp [Equiv.symm_apply_eq]
  refine (Finset.sum_congr rfl fun p _ => hdiag p).trans ?_
  rw [Finset.sum_boole]
  congr 1
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((powBasis Z n).subtypeEquiv fun _ => Iff.rfl)

end Trace

end VecG

end TensorCat
