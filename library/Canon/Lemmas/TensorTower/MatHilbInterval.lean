import Canon.Lemmas.TensorTower.MatHilb

/-!
# Interval algebras of the infinite tensor power as endomorphisms of tails

In the matrix model of Hilbert spaces the `(i + k)`-fold product of `ℂⁿ` splits as the product of
the first `i` factors with the product of the last `k` factors. Under the embedding
`TensorCat.MatHilb.towerHom` of the endomorphisms of the `(i + k)`-fold product into the infinite
tensor power of `M_n(ℂ)`, the endomorphisms `1 ⊗ g` of the second factor of this splitting are
exactly the local algebra of the sites `i, …, i + k - 1`.

* `TensorCat.MatHilb.tailIdx n i k`: the basis of the product of the last `k` factors, as
  configurations of the sites `i, …, i + k - 1`.
* `TensorCat.MatHilb.splitIdx n i k`: the bijection of bases under the splitting isomorphism.
* `TensorCat.MatHilb.towerHom_split`: the image of `1 ⊗ g` in the infinite tensor power.
* `TensorCat.MatHilb.interval_eq_image_towerHom`: the interval algebra is the image of the
  endomorphisms `1 ⊗ g`.
-/

namespace TensorCat

namespace MatHilb

open CategoryTheory MonoidalCategory TensorTower

/-- In the matrix model of Hilbert spaces every bijection of bases preserves the degrees: the
grading group is trivial. -/
theorem equiv_degPreserving (X Y : MatHilb) (e : X.ι ≃ Y.ι) : VecG.Obj.DegPreserving X Y e :=
  fun _ => Subsingleton.elim _ _

/-- The bijection of bases under the splitting isomorphism: a basis vector of the
`(i + k)`-fold product is a basis vector of the `i`-fold product and one of the product of the
last `k` factors. -/
def splitIdx (n i : ℕ) : (k : ℕ) → ((selfObj (std n) (std n) (i + k)).ι ≃
    (selfObj (std n) (std n) i).ι × (selfTail (std n) (std n) i k).ι)
  | 0 => (Equiv.prodPUnit _).symm
  | k + 1 => ((splitIdx n i k).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

/-- The splitting isomorphism is the monomial morphism of the bijection of bases, with all
scalars equal to one. -/
theorem selfSplit_hom_eq (n i k : ℕ) :
    (selfSplit (std n) (std n) i k).hom =
      VecG.mono (splitIdx n i k) (equiv_degPreserving _ _ _) (fun _ => 1) := by
  induction k with
  | zero =>
    change (ρ_ _).inv = _
    rw [VecG.rightUnitor_inv_eq]
    exact VecG.mono_congr (fun _ => rfl) (fun _ => by simp)
  | succ k ih =>
    change (selfSplit (std n) (std n) i k).hom ▷ _ ≫ (α_ _ _ _).hom = _
    rw [ih, VecG.mono_whiskerRight, VecG.associator_hom_eq, VecG.mono_comp_mono]
    exact VecG.mono_congr (fun _ => rfl) (fun _ => by simp)

/-- The inverse of the splitting isomorphism is the monomial morphism of the inverse bijection of
bases, with all scalars equal to one. -/
theorem selfSplit_inv_eq (n i k : ℕ) :
    (selfSplit (std n) (std n) i k).inv =
      VecG.mono (splitIdx n i k).symm (equiv_degPreserving _ _ _) (fun _ => 1) := by
  rw [← cancel_epi (selfSplit (std n) (std n) i k).hom, Iso.hom_inv_id, selfSplit_hom_eq,
    VecG.mono_comp_mono, VecG.id_eq_mono]
  exact VecG.mono_congr (fun _ => by simp) (fun _ => by simp)

/-- The entries of the endomorphism `1 ⊗ g` carried along the splitting isomorphism. -/
theorem mat_split_conj (n i k : ℕ) (g : End (selfTail (std n) (std n) i k))
    (x y : (selfObj (std n) (std n) (i + k)).ι) :
    VecG.mat ((selfSplit (std n) (std n) i k).hom ≫ selfObj (std n) (std n) i ◁ g ≫
      (selfSplit (std n) (std n) i k).inv) x y =
      if (splitIdx n i k x).1 = (splitIdx n i k y).1 then
        VecG.mat g (splitIdx n i k x).2 (splitIdx n i k y).2 else 0 := by
  rw [selfSplit_hom_eq, selfSplit_inv_eq, VecG.mat_mono_comp, VecG.mat_comp_mono, one_mul,
    mul_one, Equiv.symm_symm, VecG.mat_whiskerLeft]

/-- A configuration of the sites `i, …, i + k` is a configuration of the sites
`i, …, i + k - 1` and a value at the site `i + k`. -/
def snocIco (n i k : ℕ) :
    Config n (Finset.Ico i (i + k)) × Fin n ≃ Config n (Finset.Ico i (i + (k + 1))) where
  toFun p m := if h : m.1 < i + k then
    p.1 ⟨m.1, Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 m.2).1, h⟩⟩ else p.2
  invFun q := (fun m => q ⟨m.1, Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 m.2).1,
    Nat.lt_succ_of_lt (Finset.mem_Ico.1 m.2).2⟩⟩,
    q ⟨i + k, Finset.mem_Ico.2 ⟨Nat.le_add_right i k, Nat.lt_succ_self (i + k)⟩⟩)
  left_inv p := by
    refine Prod.ext (funext fun m => ?_) ?_
    · simp [(Finset.mem_Ico.1 m.2).2]
    · simp
  right_inv q := by
    funext m
    by_cases h : m.1 < i + k
    · simp [h]
    · have hm : m.1 = i + k := by
        have := (Finset.mem_Ico.1 m.2).2
        omega
      have : m = ⟨i + k, Finset.mem_Ico.2 ⟨Nat.le_add_right i k, Nat.lt_succ_self (i + k)⟩⟩ :=
        Subtype.ext hm
      subst this
      simp

/-- The basis of the product of the `k` factors in positions `i + 1, …, i + k` of the product
of copies of `ℂⁿ`: the configurations of the sites `i, …, i + k - 1`. -/
def tailIdx (n i : ℕ) :
    (k : ℕ) → ((selfTail (std n) (std n) i k).ι ≃ Config n (Finset.Ico i (i + k)))
  | 0 =>
    { toFun := fun _ m => absurd m.2 (by simp)
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun _ => funext fun m => absurd m.2 (by simp) }
  | k + 1 => ((tailIdx n i k).prodCongr (factorIdx n (i + k))).trans (snocIco n i k)

/-- Under the splitting, the configuration of a basis vector of the `(i + k)`-fold product
agrees at the sites before `i` with the configuration of its first component. -/
theorem objIdx_split_apply_of_lt (n i k : ℕ) (x : (selfObj (std n) (std n) (i + k)).ι) (m : ℕ)
    (hm : m < i) :
    objIdx n (i + k) x ⟨m, Finset.mem_range.2 (Nat.lt_add_right k hm)⟩ =
      objIdx n i (splitIdx n i k x).1 ⟨m, Finset.mem_range.2 hm⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hmk : m < i + k := Nat.lt_add_right k hm
    change (if h : m < i + k then objIdx n (i + k) x.1 ⟨m, Finset.mem_range.2 h⟩
      else factorIdx n (i + k) x.2) = objIdx n i (splitIdx n i k x.1).1 ⟨m, Finset.mem_range.2 hm⟩
    rw [dif_pos hmk]
    exact ih x.1

/-- Under the splitting, the configuration of a basis vector of the `(i + k)`-fold product
agrees at the sites `i, …, i + k - 1` with the configuration of its second component. -/
theorem objIdx_split_apply_of_mem_Ico (n i k : ℕ) (x : (selfObj (std n) (std n) (i + k)).ι) (m : ℕ)
    (hm : m ∈ Finset.Ico i (i + k)) :
    objIdx n (i + k) x ⟨m, Finset.mem_range.2 (Finset.mem_Ico.1 hm).2⟩ =
      tailIdx n i k (splitIdx n i k x).2 ⟨m, hm⟩ := by
  induction k with
  | zero => exact absurd hm (by simp)
  | succ k ih =>
    change (if h : m < i + k then objIdx n (i + k) x.1 ⟨m, Finset.mem_range.2 h⟩
      else factorIdx n (i + k) x.2) =
      if h : m < i + k then tailIdx n i k (splitIdx n i k x.1).2
        ⟨m, Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hm).1, h⟩⟩ else factorIdx n (i + k) x.2
    by_cases h : m < i + k
    · rw [dif_pos h, dif_pos h]
      exact ih x.1 (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hm).1, h⟩)
    · rw [dif_neg h, dif_neg h]

/-- The sites `i, …, i + k - 1` are among the first `i + k` sites. -/
theorem tailSites_subset (i k : ℕ) : Finset.Ico i (i + k) ⊆ Finset.range (i + k) :=
  fun _ hm => Finset.mem_range.2 (Finset.mem_Ico.1 hm).2

/-- The configuration of the second component of a basis vector under the splitting is the
restriction of its configuration to the sites `i, …, i + k - 1`. -/
theorem tailIdx_splitIdx_snd (n i k : ℕ) (x : (selfObj (std n) (std n) (i + k)).ι) :
    tailIdx n i k (splitIdx n i k x).2 = res (tailSites_subset i k) (objIdx n (i + k) x) :=
  funext fun m => (objIdx_split_apply_of_mem_Ico n i k x m.1 m.2).symm

/-- Two basis vectors of the `(i + k)`-fold product have the same first component under the
splitting exactly when their configurations agree outside the sites `i, …, i + k - 1`. -/
theorem splitIdx_fst_eq_iff (n i k : ℕ) (x y : (selfObj (std n) (std n) (i + k)).ι) :
    (splitIdx n i k x).1 = (splitIdx n i k y).1 ↔
      AgreeOff (Finset.Ico i (i + k)) (objIdx n (i + k) x) (objIdx n (i + k) y) := by
  constructor
  · intro h m hm
    have hlt : m.1 < i := by
      by_contra hge
      exact hm (Finset.mem_Ico.2 ⟨Nat.le_of_not_lt hge, Finset.mem_range.1 m.2⟩)
    have hx := objIdx_split_apply_of_lt n i k x m.1 hlt
    rw [h] at hx
    exact hx.trans (objIdx_split_apply_of_lt n i k y m.1 hlt).symm
  · intro h
    refine (objIdx n i).injective (funext fun m => ?_)
    have hlt : m.1 < i := Finset.mem_range.1 m.2
    have hm := h ⟨m.1, Finset.mem_range.2 (Nat.lt_add_right k hlt)⟩
      (fun hmem => absurd (Finset.mem_Ico.1 hmem).1 (Nat.not_le_of_lt hlt))
    exact (objIdx_split_apply_of_lt n i k x m.1 hlt).symm.trans
      (hm.trans (objIdx_split_apply_of_lt n i k y m.1 hlt))

/-- The image in the infinite tensor power of the endomorphism `1 ⊗ g` carried along the
splitting isomorphism: the local operator on the sites `i, …, i + k - 1` given by the transposed
matrix of `g`. -/
theorem towerHom_split (n i k : ℕ) (g : End (selfTail (std n) (std n) i k)) :
    towerHom n (i + k) ((selfSplit (std n) (std n) i k).hom ≫ selfObj (std n) (std n) i ◁ g ≫
      (selfSplit (std n) (std n) i k).inv) =
      TensorTower.of (Finset.Ico i (i + k))
        (Matrix.reindex (tailIdx n i k) (tailIdx n i k) (VecG.mat g).transpose) := by
  rw [towerHom_apply, ← of_incl (tailSites_subset i k)]
  congr 1
  funext p q
  rw [incl_apply, inclFun_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.transpose_apply, mat_split_conj, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.transpose_apply]
  have hq := tailIdx_splitIdx_snd n i k ((objIdx n (i + k)).symm q)
  have hp := tailIdx_splitIdx_snd n i k ((objIdx n (i + k)).symm p)
  rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply] at hq hp
  have hiff := splitIdx_fst_eq_iff n i k ((objIdx n (i + k)).symm q) ((objIdx n (i + k)).symm p)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hiff
  rw [hq, hp]
  by_cases hpq : AgreeOff (Finset.Ico i (i + k)) p q
  · rw [if_pos hpq, if_pos (hiff.2 hpq.symm)]
  · rw [if_neg hpq, if_neg (fun h => hpq (hiff.1 h).symm)]

/-- The interval algebra of the sites `i, …, i + k - 1` of the infinite tensor power of
`M_n(ℂ)` is the image, under the embedding of the endomorphisms of the `(i + k)`-fold product of
`ℂⁿ`, of the endomorphisms `1 ⊗ g` of the product of the first `i` factors with the product of
the last `k` factors, carried along the splitting isomorphism. -/
theorem interval_eq_image_towerHom (n : ℕ) [NeZero n] (i k : ℕ) :
    (interval n i (i + k) : Set (TensorTower n)) = towerHom n (i + k) ''
      {h | ∃ g : End (selfTail (std n) (std n) i k),
        h = (selfSplit (std n) (std n) i k).hom ≫ selfObj (std n) (std n) i ◁ g ≫
          (selfSplit (std n) (std n) i k).inv} := by
  ext x
  constructor
  · intro hx
    obtain ⟨G, rfl⟩ := mem_loc.1 hx
    refine ⟨_, ⟨VecG.ofMat (fun a b => G (tailIdx n i k b) (tailIdx n i k a))
      (fun _ _ h => absurd (Subsingleton.elim _ _) h), rfl⟩, ?_⟩
    rw [towerHom_split]
    congr 1
    funext s t
    change G (tailIdx n i k ((tailIdx n i k).symm s)) (tailIdx n i k ((tailIdx n i k).symm t)) =
      G s t
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · rintro ⟨h, ⟨g, rfl⟩, rfl⟩
    rw [towerHom_split]
    exact of_mem_loc _

end MatHilb

end TensorCat
