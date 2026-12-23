import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.IrreducibleEntry

/-!
# The state sum of a diagram on irreducible modules has small q-growth

A sum over several variables with finitely many nonzero terms keeps small growth. So the sum over
the states of the edges of a diagram of the products of the entries of its crossings and of the
weights of its edges is a function of small growth of the dimensions on the components.
-/

noncomputable section

namespace Canon.QHolonomicity

variable {K : Type*} [Field K] {t : Kˣ}

/-- A sum over several variables with finitely many nonzero terms keeps small growth. -/
theorem IsQBounded.finsum_right {ι : Type*} [Fintype ι] :
    ∀ {κ : Type} [Fintype κ] {f : (ι ⊕ κ → ℤ) → K}, IsQBounded t f →
      (∀ n : ι → ℤ, (Function.support fun y : κ → ℤ => f (Sum.elim n y)).Finite) →
      IsQBounded t fun n : ι → ℤ => ∑ᶠ y : κ → ℤ, f (Sum.elim n y) := by
  suffices h : ∀ k (f : (ι ⊕ Fin k → ℤ) → K), IsQBounded t f →
      (∀ n : ι → ℤ, (Function.support fun y : Fin k → ℤ => f (Sum.elim n y)).Finite) →
      IsQBounded t fun n : ι → ℤ => ∑ᶠ y : Fin k → ℤ, f (Sum.elim n y) by
    intro κ _ f hf hfin
    let e := Fintype.equivFin κ
    have key : ∀ (n : ι → ℤ) (y : Fin (Fintype.card κ) → ℤ),
        Sum.elim n y ∘ Equiv.sumCongr (Equiv.refl ι) e = Sum.elim n (y ∘ e) := fun n y => by
      ext (i | x) <;> rfl
    have := h _ _ (hf.reindex (Equiv.sumCongr (Equiv.refl ι) e)) fun n => by
      simp only [key]
      exact (hfin n).preimage (e.surjective.injective_comp_right.injOn)
    convert this using 2 with n
    simp only [key]
    exact (finsum_comp_equiv (Equiv.arrowCongr e.symm (Equiv.refl ℤ))
      (f := fun y => f (Sum.elim n y))).symm
  intro k
  induction k with
  | zero =>
    intro f hf _
    have := hf.reindex (Equiv.sumEmpty ι (Fin 0))
    convert this using 2 with n
    rw [finsum_unique]
    congr 1
    ext (i | x)
    · rfl
    · exact x.elim0
  | succ k ih =>
    intro f hf hfin
    let e : ι ⊕ Fin (k + 1) ≃ Option (ι ⊕ Fin k) :=
      { toFun := Sum.elim (fun i => some (.inl i))
          (Fin.cases none fun x => some (.inr x))
        invFun := fun o => o.elim (.inr 0) (Sum.map id Fin.succ)
        left_inv := by
          rintro (i | x)
          · rfl
          · cases x using Fin.cases <;> simp
        right_inv := by rintro (_ | (i | x)) <;> simp }
    have he : ∀ (n : ι → ℤ) (y : Fin k → ℤ) (z : ℤ),
        (fun o => o.elim z (Sum.elim n y)) ∘ e = Sum.elim n (Fin.cons z y : Fin (k + 1) → ℤ) :=
      fun n y z => by
        ext (i | x)
        · rfl
        · cases x using Fin.cases <;> simp [e]
    have hline : ∀ m : ι ⊕ Fin k → ℤ,
        (Function.support fun z : ℤ => f ((fun o => o.elim z m) ∘ e)).Finite := fun m => by
      rw [← Sum.elim_comp_inl_inr m]
      simp only [he]
      exact (hfin (m ∘ Sum.inl)).preimage (Fin.cons_left_injective _).injOn
    have := ih _ ((hf.reindex e).finsum hline) fun n => by
      refine ((hfin n).image Fin.tail).subset fun y hy => ?_
      obtain ⟨z, hz⟩ : ∃ z, f ((fun o => o.elim z (Sum.elim n y)) ∘ e) ≠ 0 := by
        by_contra! h
        exact hy (by simp [h])
      exact ⟨Fin.cons z y, by simpa [he] using hz, Fin.tail_cons _ _⟩
    convert this using 2 with n
    simp only [he]
    let c : (Fin k → ℤ) × ℤ ≃ (Fin (k + 1) → ℤ) :=
      (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => ℤ)
    rw [← finsum_comp_equiv c, finsum_curry _ ((hfin n).preimage c.injective.injOn)]
    rfl

variable {A : Kˣ}

/-- A crossing's entry from the states `a`, `b` of its upper and lower strand to `a'`, `b'`, on
irreducible modules of highest weights `N` and `M`: zero unless `b' - b = a - a'`. -/
def transitionEntry (A : Kˣ) (pos : Bool) (N M a b a' b' : ℤ) : K :=
  if b' - b = a - a' then irreducibleEntry A pos N M a b (a - a') else 0

theorem transitionEntry_eq_mul (pos : Bool) (N M a b a' b' : ℤ) :
    transitionEntry A pos N M a b a' b' = irreducibleEntry A pos N M a b (a - a') *
      (cutOff 1 (b' - b - (a - a')) * cutOff 1 (a - a' - (b' - b))) := by
  unfold transitionEntry
  split_ifs with h
  · simp [h, cutOff]
  · rcases lt_or_gt_of_ne h with h' | h'
    · simp [cutOff_of_neg _ (sub_neg.2 h')]
    · simp [cutOff_of_neg _ (sub_neg.2 h')]

/-- The transition entries are a function of small growth of their six integers. -/
theorem isQBounded_transitionEntry (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) (pos : Bool) :
    IsQBounded A fun n : Fin 6 → ℤ =>
      transitionEntry A pos (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) := by
  let e : Fin 6 → (Fin 6 → ℤ) →+ ℤ := Pi.evalAddMonoidHom fun _ => ℤ
  have h1 := (isQBounded_irreducibleEntry (A := A) hA pos).comp_affine hA
    (AddMonoidHom.mk' (fun n : Fin 6 → ℤ => ![n 0, n 1, n 2, n 3, n 2 - n 4])
      fun n n' => by ext i; fin_cases i <;> simp [add_sub_add_comm]) 0
  have h2 := IsQBounded.comp_linearForm hA (isQBounded_cutOff_one (A := A))
    (e 5 - e 3 - (e 2 - e 4)) 0
  have h3 := IsQBounded.comp_linearForm hA (isQBounded_cutOff_one (A := A))
    (e 2 - e 4 - (e 5 - e 3)) 0
  convert h1.mul hA (h2.mul hA h3) using 2 with n
  simp [transitionEntry_eq_mul, e]

/-- A power of a unit to an affine form has small growth. -/
theorem isQBounded_zpow_affine (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) {ι : Type} [Fintype ι] (ζ : Kˣ)
    (l : (ι → ℤ) →+ ℤ) (v : ℤ) : IsQBounded A fun n : ι → ℤ => ((ζ ^ (l n + v) : Kˣ) : K) :=
  IsQBounded.comp_linearForm hA (f := fun z : ℤ => ((ζ ^ z : Kˣ) : K)) (isQBounded_zpow ζ) l v

variable (A) in
/-- The term of the states `a` in the state sum of a diagram whose components are coloured by the
irreducible modules of dimensions `n`, the edge into a visit `v` weighted by `(-A²) ^ (s v * wt)`.
-/
def irreducibleStateTerm (D : LinkDiagram) (s : Fin D.numCrossings × Bool → ℤ)
    (n : D.Component → ℤ) (a : Fin D.numCrossings × Bool → ℤ) : K :=
  (∏ c, transitionEntry A (D.isPositive c) (n (D.componentAt (c, true)) - 1)
      (n (D.componentAt (c, false)) - 1) (a (c, true)) (a (c, false))
      (a (D.nextVisit (c, true))) (a (D.nextVisit (c, false)))) *
    ∏ v, (((-A ^ 2) ^ (s v * (n (D.componentAt v) - 1 - 2 * a v)) : Kˣ) : K)

variable (A) in
/-- The state sum of a diagram whose components are coloured by irreducible modules, as a function
of all integers put as their dimensions; free circles are left aside. -/
def irreducibleStateSum (D : LinkDiagram) (s : Fin D.numCrossings × Bool → ℤ)
    (n : D.Component → ℤ) : K :=
  ∑ᶠ a, irreducibleStateTerm A D s n a

theorem range_of_irreducibleStateTerm_ne_zero {D : LinkDiagram}
    {s : Fin D.numCrossings × Bool → ℤ} {n : D.Component → ℤ}
    {a : Fin D.numCrossings × Bool → ℤ} (h : irreducibleStateTerm A D s n a ≠ 0)
    (v : Fin D.numCrossings × Bool) : 0 ≤ a v ∧ a v < n (D.componentAt v) := by
  have := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h) v.1 (Finset.mem_univ _)
  rw [transitionEntry] at this
  split_ifs at this with hb
  · obtain ⟨h1, h2, h3, h4, h5⟩ := range_of_irreducibleEntry_ne_zero A this
    obtain ⟨c, b⟩ := v
    cases b <;> simp only at h1 h2 h3 h4 h5 ⊢ <;> omega
  · exact absurd rfl this

variable (A) in
theorem finite_support_irreducibleStateTerm (D : LinkDiagram)
    (s : Fin D.numCrossings × Bool → ℤ) (n : D.Component → ℤ) :
    (Function.support (irreducibleStateTerm A D s n)).Finite :=
  (Fintype.piFinset fun v => Finset.Ico 0 (n (D.componentAt v))).finite_toSet.subset fun _ h =>
    Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun v => Finset.mem_Ico.2
      (range_of_irreducibleStateTerm_ne_zero h v))

/-- The state sum is a function of small growth of the dimensions. -/
theorem isQBounded_irreducibleStateSum (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) (D : LinkDiagram)
    (s : Fin D.numCrossings × Bool → ℤ) : IsQBounded A (irreducibleStateSum A D s) := by
  let V := Fin D.numCrossings × Bool
  let ev : D.Component ⊕ V → (D.Component ⊕ V → ℤ) →+ ℤ := Pi.evalAddMonoidHom fun _ => ℤ
  have h₁ := IsQBounded.prod hA Finset.univ (f := fun c (m : D.Component ⊕ V → ℤ) =>
    transitionEntry A (D.isPositive c) (m (.inl (D.componentAt (c, true))) - 1)
      (m (.inl (D.componentAt (c, false))) - 1) (m (.inr (c, true))) (m (.inr (c, false)))
      (m (.inr (D.nextVisit (c, true)))) (m (.inr (D.nextVisit (c, false))))) fun c _ => by
    have := (isQBounded_transitionEntry hA (D.isPositive c)).comp_affine hA
      (AddMonoidHom.mk' (fun m : D.Component ⊕ V → ℤ => ![m (.inl (D.componentAt (c, true))),
        m (.inl (D.componentAt (c, false))), m (.inr (c, true)), m (.inr (c, false)),
        m (.inr (D.nextVisit (c, true))), m (.inr (D.nextVisit (c, false)))])
        fun m m' => by ext i; fin_cases i <;> simp) ![-1, -1, 0, 0, 0, 0]
    convert this using 2 with m
    simp [sub_eq_add_neg]
  have h₂ := IsQBounded.prod hA Finset.univ (f := fun v (m : D.Component ⊕ V → ℤ) =>
    (((-A ^ 2) ^ (s v * (m (.inl (D.componentAt v)) - 1 - 2 * m (.inr v))) : Kˣ) : K)) fun v _ => by
    have := isQBounded_zpow_affine hA ((-A ^ 2) ^ s v)
      (ev (.inl (D.componentAt v)) - 2 • ev (.inr v)) (-1)
    refine (congrArg (IsQBounded A) (funext fun m => ?_)).mp this
    rw [← zpow_mul, AddMonoidHom.sub_apply, AddMonoidHom.coe_smul, Pi.smul_apply, nsmul_eq_mul]
    refine congrArg (fun x : ℤ => (((-A ^ 2) ^ x : Kˣ) : K)) ?_
    simp only [ev, Pi.evalAddMonoidHom_apply]
    ring
  let F : (D.Component ⊕ V → ℤ) → K := fun m =>
    irreducibleStateTerm A D s (fun i => m (.inl i)) fun v => m (.inr v)
  have hF : IsQBounded A F := by
    convert IsQBounded.mul hA h₁ h₂ using 1
    funext m
    rw [Pi.mul_apply, Finset.prod_apply, Finset.prod_apply]
    rfl
  exact IsQBounded.finsum_right (t := A) (ι := D.Component) (κ := V) (f := F) hF
    (finite_support_irreducibleStateTerm A D s)

/-- On natural dimensions the state sum runs over the labellings of the edges by basis vectors. -/
theorem irreducibleStateSum_natCast (D : LinkDiagram) (s : Fin D.numCrossings × Bool → ℤ)
    (n : D.Component → ℕ) :
    irreducibleStateSum A D s (fun i => (n i : ℤ)) =
      ∑ w : ∀ v, Fin (n (D.componentAt v)),
        irreducibleStateTerm A D s (fun i => (n i : ℤ)) fun v => (w v : ℤ) := by
  have hinj : Function.Injective
      fun (w : ∀ v, Fin (n (D.componentAt v))) v => ((w v : ℕ) : ℤ) := fun w w' h =>
    funext fun v => Fin.ext (Int.ofNat.inj (congrFun h v))
  rw [irreducibleStateSum, finsum_eq_sum_of_support_subset _
    (s := Finset.univ.map ⟨_, hinj⟩) fun a ha => ?_, Finset.sum_map]
  · rfl
  · have h := range_of_irreducibleStateTerm_ne_zero (Function.mem_support.1 ha)
    refine Finset.mem_coe.2 (Finset.mem_map.2
      ⟨fun v => ⟨(a v).toNat, by have := h v; omega⟩, Finset.mem_univ _, funext fun v => ?_⟩)
    have := h v
    simp only [Function.Embedding.coeFn_mk]
    omega

end Canon.QHolonomicity

end
