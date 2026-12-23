import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.AttachGraft
import Canon.Other.Proofs.Lemmas.FiniteType.UniversalWeight.Linear

/-!
# The universal weight system and link relations

Grafting a leg at another one puts a new vertex whose third label is summed. A sum of such values
over all legs of one colour, times anything without legs of that colour, is taken by the functional
of open diagrams to a link relation.

## Main results

* `Canon.FiniteType.UniversalWeight.wordValue_graft`: the value of a grafted diagram.
* `Canon.FiniteType.UniversalWeight.openFunctional_linkSum_mem`: link sums go to link relations.
-/

noncomputable section

namespace Canon.FiniteType.UniversalWeight

open JacobiDiagram

variable {R : Type*} [CommRing R] {X : Skeleton} {C β : Type*} [Fintype β]

/-- The labels of the legs left after grafting: the one grafted at gets the new label. -/
def graftLabel {κ : Type*} [DecidableEq κ] (lab : κ → β) (b : κ) (c : β) : κ → β :=
  Function.update lab b c

/-- The product of structure constants and leg variables named by labels at vertices and legs with
the leg `a` grafted at `b` by a new vertex with third label `c`. -/
def graftTerm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : ι → β × β × β)
    (col : κ → C)
    (lab : κ → β) (a b : κ) (c : β) : Coeff R C β :=
  ((∏ i, (constants R C β).f (t i).1 (t i).2.1 (t i).2.2) *
      (constants R C β).f (lab a) c (lab b)) *
    ∏ r ∈ Finset.univ.erase a, legVar (col r) (graftLabel lab b c r)

open scoped Classical in
/-- Labellings of a grafted diagram are labellings of the diagram and one more label. -/
def graftLabelling (D : JacobiDiagram X C) (a b : Fin D.numLegs) (hab : b ≠ a) :
    Labelling (D.graft a b hab) β ≃ Labelling D β × β where
  toFun L := ⟨⟨fun x => L.1 (D.graftEnd a b hab (.inl x)), fun x => by
    have := L.2 (D.graftEnd a b hab (.inl x))
    rwa [D.mate_graft a b hab] at this⟩, L.1 (D.graftEnd a b hab (.inr 0))⟩
  invFun q := ⟨fun z => Sum.elim q.1.1 (fun _ => q.2)
      (Fintype.bijInv (D.graftEnd_bijective a b hab) z), fun z => by
    obtain ⟨e, rfl⟩ := (D.graftEnd_bijective a b hab).2 z
    simp only [D.mate_graft a b hab,
      Fintype.leftInverse_bijInv (D.graftEnd_bijective a b hab) _]
    rcases e with e | e
    exacts [q.1.2 e, rfl]⟩
  left_inv L := Subtype.ext (funext fun z => by
    obtain ⟨e, rfl⟩ := (D.graftEnd_bijective a b hab).2 z
    simp only [Fintype.leftInverse_bijInv (D.graftEnd_bijective a b hab) _]
    rcases e with e | e
    · rfl
    · fin_cases e
      · rfl
      · have := L.2 (D.graftEnd a b hab (.inr 0))
        rw [D.mate_graft a b hab] at this
        exact this.symm)
  right_inv q := by
    refine Prod.ext (Subtype.ext (funext fun x => ?_)) ?_ <;>
      simp [Fintype.leftInverse_bijInv (D.graftEnd_bijective a b hab) _]

omit [Fintype β] in
/-- The labels of the legs of a grafted diagram. -/
theorem graftEnd_label (D : JacobiDiagram X C) (a b : Fin D.numLegs) (hab : b ≠ a)
    (L : (D.graft a b hab).Ends → β) (ℓ : D.Ends → β) (c : β)
    (hL : ∀ z, L (D.graftEnd a b hab z) = Sum.elim ℓ (fun _ => c) z)
    (r : {j : Fin D.numLegs // j ≠ a}) :
    L (legEnd ((skipEquiv a).symm r)) = graftLabel (fun j => ℓ (legEnd j)) b c r.1 := by
  rw [graftLabel]
  rcases eq_or_ne r.1 b with h | h
  · obtain ⟨r, hr⟩ := r
    obtain rfl : r = b := h
    rw [Function.update_self]
    exact (congrArg L (D.graftEnd_one a r hab).symm).trans (hL _)
  · refine ((congrArg L ?_).trans (hL (.inl (legEnd r.1)))).trans
      (by simp [Function.update_of_ne h])
    rw [D.graftEnd_legEnd a b hab, dif_neg r.2, if_neg h]
    rfl

variable {M : Type*} [AddCommGroup M] [Module (Coeff R C β) M]

open scoped Classical in
/-- The value of a grafted diagram, labelling by labelling. -/
theorem wordValue_graft (W : (X.Component → List β) → M) (D : JacobiDiagram X C)
    (a b : Fin D.numLegs) (hab : b ≠ a) :
    wordValue (R := R) W (D.graft a b hab) = ∑ ℓ : Labelling D β, ∑ c,
      graftTerm (R := R) (fun w => tripleAt ℓ.1 w) D.colour (fun j => ℓ.1 (legEnd j)) a b c •
        W fun x => List.ofFn fun p => ℓ.1 (pointEnd x p) := by
  rw [wordValue, ← (graftLabelling D a b hab).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun c _ => ?_
  set L : (D.graft a b hab).Ends → β := ((graftLabelling D a b hab).symm (ℓ, c)).1
  have hL : ∀ z, L (D.graftEnd a b hab z) = Sum.elim ℓ.1 (fun _ => c) z := fun z => by
    show Sum.elim _ _ (Fintype.bijInv _ _) = _
    rw [Fintype.leftInverse_bijInv (D.graftEnd_bijective a b hab) z]
  refine congrArg₂ (· • ·) ?_ (congrArg W (funext fun x => congrArg List.ofFn (funext fun p =>
    hL (.inl (pointEnd x p)))))
  refine congrArg₂ (· * ·) ?_ ?_
  · show (∏ v : Fin (D.numVertices + 1), _) = _
    rw [Fin.prod_univ_castSucc]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun v _ => ?_) ?_
    · exact (congrArg₂ (fun r s => (constants R C β).f r s _) (hL (.inl (vertexEnd v 0)))
        (hL (.inl (vertexEnd v 1)))).trans (congrArg _ (hL (.inl (vertexEnd v 2))))
    · have e0 : D.graftEnd a b hab (.inl (legEnd a)) = vertexEnd (Fin.last _) 0 := by
        simp [graftEnd]
      have e2 : D.graftEnd a b hab (.inl (legEnd b)) = vertexEnd (Fin.last _) 2 := by
        simp [graftEnd, hab]
      rw [show L (vertexEnd (Fin.last _) 0) = ℓ.1 (legEnd a) from e0 ▸ hL _,
        show L (vertexEnd (Fin.last _) 1) = c from hL (.inr 0),
        show L (vertexEnd (Fin.last _) 2) = ℓ.1 (legEnd b) from e2 ▸ hL _]
  · refine Eq.trans ?_ (Finset.prod_subtype (Finset.univ.erase a) (p := (· ≠ a))
      (F := Subtype.fintype _) (fun j => by simp) fun r => legVar (R := R) (D.colour r)
        (graftLabel (fun j => ℓ.1 (legEnd j)) b c r)).symm
    rw [← (skipEquiv a).prod_comp]
    refine Finset.prod_congr rfl fun q _ => ?_
    exact congrArg₂ legVar rfl
      ((congrArg L (congrArg legEnd ((skipEquiv a).symm_apply_apply q).symm)).trans
        (graftEnd_label D a b hab L ℓ.1 c hL _))

variable [Algebra ℚ R]

omit [Fintype β] [Algebra ℚ R] in
/-- The exponent of a product of variables. -/
theorem count_toMultiset_comap {γ σ ι : Type*} [Fintype ι] [DecidableEq γ] [DecidableEq σ]
    (e : γ → σ) (he : Function.Injective e) (x : ι → σ) (z : γ) :
    Multiset.count z (Finsupp.toMultiset
      ((∑ i, Finsupp.single (x i) 1).comapDomain e he.injOn)) =
      (Finset.univ.filter fun i => x i = e z).card := by
  rw [Finsupp.count_toMultiset, Finset.card_filter, Finsupp.comapDomain_apply,
    Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

open scoped Classical in
/-- The functional on a product of structure constants and leg variables. -/
theorem coeffFunctional_prod (d : ℕ) (ws : X.Component → List β) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (t : ι → β × β × β) (l : κ → C × β) :
    coeffFunctional R d ws
        ((∏ i, (constants R C β).f (t i).1 (t i).2.1 (t i).2.2) * ∏ j, legVar (l j).1 (l j).2) =
      LabelKey.keyClass R d ⟨Finset.univ.val.map t, ws, Finset.univ.val.map l⟩ := by
  set x : ι ⊕ κ → Var C β := Sum.elim (fun i => .inl (t i)) fun j => .inr (l j)
  have hterm : (∏ i, (constants R C β).f (t i).1 (t i).2.1 (t i).2.2) *
      ∏ j, legVar (R := R) (l j).1 (l j).2 =
      toCoeff R C β (MvPolynomial.monomial (∑ i, Finsupp.single (x i) 1) 1) := by
    rw [MvPolynomial.monomial_sum_one, map_prod, Fintype.prod_sum_type]
    rfl
  rw [hterm, coeffFunctional_toCoeff, polyFunctional_monomial, one_smul]
  refine congrArg _ ?_
  simp only [monomialKey]
  congr 1
  · refine Multiset.ext.2 fun z => ?_
    rw [count_toMultiset_comap (he := Sum.inl_injective), Multiset.count_map, ← Finset.filter_val, ←
        Finset.card_def,
      ← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun i => match i with
          | ⟨.inl i, h⟩ => ⟨i, (Sum.inl_injective h).symm⟩
          | ⟨.inr j, h⟩ => absurd h (by simp [x])
        invFun := fun i => ⟨.inl i.1, congrArg Sum.inl i.2.symm⟩
        left_inv := by
          rintro ⟨i | j, h⟩
          · rfl
          · simp [x] at h
        right_inv := fun i => rfl }
  · refine Multiset.ext.2 fun z => ?_
    rw [count_toMultiset_comap (he := Sum.inr_injective), Multiset.count_map, ← Finset.filter_val, ←
        Finset.card_def,
      ← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun i => match i with
          | ⟨.inr j, h⟩ => ⟨j, (Sum.inr_injective h).symm⟩
          | ⟨.inl i, h⟩ => absurd h (by simp [x])
        invFun := fun i => ⟨.inr i.1, congrArg Sum.inr i.2.symm⟩
        left_inv := by
          rintro ⟨i | j, h⟩
          · simp [x] at h
          · rfl
        right_inv := fun i => rfl }

end Canon.FiniteType.UniversalWeight

namespace Canon.FiniteType.LabelKey

open JacobiDiagram

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C β : Type*} [Fintype β] {d : ℕ}

/-- The data of a grafting: one more triple, one leg fewer. -/
def graft {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : ι → β × β × β) (col : κ → C)
    (lab : κ → β) (a b : κ) (c : β) : LabelKey (Skeleton.circles 0) C β :=
  ⟨(lab a, c, lab b) ::ₘ Finset.univ.val.map t, fun _ => [],
    (Finset.univ.erase a).val.map fun r => (col r, UniversalWeight.graftLabel lab b c r)⟩

open scoped Classical in
/-- Summed over the new label, the classes of the data of a grafting are a multiple of the class of
the grafted diagram, with a factor that does not depend on the place. -/
theorem sum_keyClass_graft_mem [DecidableEq C] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ]
    (t : ι → β × β × β) (col : κ → C) (lab : κ → β) (a : κ) (y : C) :
    ∑ b : {b : κ // b ≠ a ∧ col b = y}, ∑ c, keyClass R d (graft t col lab a b.1 c) ∈
      linkRelations R := by
  set T : LabelKey (Skeleton.circles 0) C β :=
    ⟨Finset.univ.val.map t, fun _ => [], Finset.univ.val.map fun r => (col r, lab r)⟩ with hTdef
  have hlab : ∀ b, b ≠ a → ∀ c, (graft t col lab a b c).labels = c ::ₘ c ::ₘ T.labels := by
    intro b hb c
    have hua : (Finset.univ : Finset κ).val =
        a ::ₘ b ::ₘ ((Finset.univ.erase a).erase b).val := by
      rw [univ_val_eq_cons a]
      refine congrArg _ ?_
      rw [Finset.erase_val (Finset.univ.erase a) b, Multiset.cons_erase]
      exact Finset.mem_def.1 (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩)
    have hua' : (Finset.univ.erase a).val = b ::ₘ ((Finset.univ.erase a).erase b).val :=
      Multiset.cons_inj_right a |>.1 ((univ_val_eq_cons a).symm.trans hua)
    have hrest : ((Finset.univ.erase a).erase b).val.map
        (fun r => (UniversalWeight.graftLabel lab b c r)) =
          ((Finset.univ.erase a).erase b).val.map lab :=
      Multiset.map_congr rfl fun r hr => Function.update_of_ne
        (Finset.ne_of_mem_erase (Finset.mem_def.2 hr)) _ _
    simp only [graft, T, labels, Multiset.map_cons, Multiset.sum_cons, hua', hua,
      Multiset.map_map, Function.comp_def, hrest]
    simp only [endLabels, Multiset.insert_eq_cons, UniversalWeight.graftLabel,
      Function.update_self, ← Multiset.singleton_add]
    abel
  have hsize : ∀ b c, (graft t col lab a b c).size = T.size := fun b c => by
    simp only [graft, T, size, Multiset.card_map, Multiset.card_cons, Finset.card_val,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    have := Fintype.card_pos_iff.2 ⟨a⟩
    simp
    omega
  have hvalid : ∀ b, b ≠ a → ∀ c, (graft t col lab a b c).IsValid d →
      T.IsValid d ∧ c ∉ T.labels := fun b hb c h => by
    have hc : c ∉ T.labels := fun hc => by
      have := h.count_eq c (by simp [hlab b hb])
      simp [hlab b hb, Multiset.count_eq_zero, hc] at this
    refine ⟨⟨(hsize b c).symm.trans h.size_eq, fun z hz => ?_⟩, hc⟩
    have := h.count_eq z (by simp [hlab b hb, hz])
    rwa [hlab b hb, Multiset.count_cons_of_ne (fun e => hc (by subst e; exact hz)),
      Multiset.count_cons_of_ne (fun e => hc (by subst e; exact hz))] at this
  by_cases hT : T.IsValid d
  swap
  · rw [Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
      keyClass_of_not_isValid fun h => hT (hvalid b.1 b.2.1 c h).1]
    exact Submodule.zero_mem _
  obtain ⟨D, ℓ, h, -⟩ := hT.exists_realises
  obtain ⟨τ, hτ⟩ := exists_equiv_of_map_univ_eq h.legs_eq
  simp only [Prod.mk.injEq] at hτ
  set q : R := algebraMap ℚ R
    (1 / (Nat.descFactorial (Fintype.card β) (T.labels.toFinset.card + 1) : ℚ))
  have hterm : ∀ b, (hb : b ≠ a) → ∀ c, c ∉ T.labels →
      keyClass R d (graft t col lab a b c) =
        q • JacobiSpace.cls R (D.graft (τ a) (τ b) (τ.injective.ne hb)) := by
    intro b hb c hc
    let F := D.graftEnd (τ a) (τ b) (τ.injective.ne hb)
    have hF : Function.Bijective F := D.graftEnd_bijective _ _ _
    let L : (D.graft (τ a) (τ b) (τ.injective.ne hb)).Ends → β :=
      fun z => Sum.elim ℓ (fun _ => c) (Fintype.bijInv hF z)
    have hL : ∀ z, L (F z) = Sum.elim ℓ (fun _ => c) z := fun z =>
      congrArg _ (Fintype.leftInverse_bijInv hF z)
    have hne : ∀ z, ℓ z ≠ c := fun z e => hc (by
      rw [h.labels_eq]; exact Multiset.mem_map.2 ⟨z, Finset.mem_univ_val z, e⟩)
    have hK : (D.graft (τ a) (τ b) (τ.injective.ne hb)).HasLabelKey L
        (graft t col lab a b c) := by
      refine HasLabelKey.ofBijection _ _ hF _ (fun z z' => ?_) L hL ?_ (fun x => ?_) ?_
      · rcases z with z | i <;> rcases z' with z' | i'
        · simp [h.eq_iff]
        · simp [hne z]
        · simp [(hne z').symm]
        · simpa using (show ∀ i i' : Fin 2, i = i' ∨ i.rev = i' by decide) i i'
      · rw [Fin.univ_castSuccEmb, Finset.cons_val, Multiset.map_cons, Finset.map_val,
          Multiset.map_map]
        show (lab a, c, lab b) ::ₘ Finset.univ.val.map t = _
        refine congrArg₂ _ ?_ (h.triples_eq.trans (Multiset.map_congr rfl fun w _ => ?_))
        · have e0 : F (.inl (legEnd (τ a))) = vertexEnd (Fin.last _) 0 := by simp [F, graftEnd]
          have e2 : F (.inl (legEnd (τ b))) = vertexEnd (Fin.last _) 2 := by
            simp [F, graftEnd, hb]
          rw [← e0, ← e2, show vertexEnd (Fin.last _) 1 = F (.inr 0) from rfl, hL, hL, hL]
          simp [(hτ a).2, (hτ b).2]
        · simp only [Function.comp_apply, Fin.coe_castSuccEmb, tripleAt]
          have e : ∀ i, L (vertexEnd w.castSucc i) = ℓ (vertexEnd w i) :=
            fun i => hL (.inl (vertexEnd w i))
          exact (congrArg₂ (fun r s => (r, s, _)) (e 0).symm (e 1).symm).trans
            (congrArg (fun r => (_, _, r)) (e 2).symm)
      · rcases x with x | x <;> exact x.elim0
      · have hsub : (Finset.univ.erase a).val =
            (Finset.univ : Finset {r : κ // r ≠ a}).val.map Subtype.val := by
          refine Eq.trans ?_ (Finset.map_val (Function.Embedding.subtype _) _)
          congr 1
          ext
          simp
        let σ : Fin (D.numLegs - 1) ≃ {r : κ // r ≠ a} :=
          (skipEquiv (τ a)).trans (τ.symm.subtypeEquiv fun j => by simp [Equiv.symm_apply_eq])
        show (Finset.univ.erase a).val.map
          (fun r => (col r, UniversalWeight.graftLabel lab b c r)) = _
        rw [hsub, ← Multiset.map_univ_val_equiv σ, Multiset.map_map, Multiset.map_map]
        refine Multiset.map_congr rfl fun j _ => ?_
        have hj : τ (σ j).1 = (skipEquiv (τ a) j).1 := τ.apply_symm_apply _
        have hl := UniversalWeight.graftEnd_label D (τ a) (τ b) (τ.injective.ne hb) L ℓ c hL
          (skipEquiv (τ a) j)
        rw [Equiv.symm_apply_apply] at hl
        refine Prod.ext ((hτ (σ j).1).1.symm.trans (congrArg D.colour hj)) ?_
        refine Eq.trans ?_ hl.symm
        rw [← hj]
        simp only [Function.comp_apply, UniversalWeight.graftLabel]
        rw [Function.update_apply, Function.update_apply]
        simp only [τ.injective.eq_iff, (hτ _).2]
    have hv : (graft t col lab a b c).IsValid d := ⟨(hsize b c).trans hT.size_eq, fun z hz => by
      rw [hlab b hb] at hz ⊢
      by_cases hzc : z = c
      · subst hzc
        simp [Multiset.count_eq_zero.2 hc]
      · rw [Multiset.count_cons_of_ne hzc, Multiset.count_cons_of_ne hzc]
        exact hT.count_eq z (by simpa [hzc] using hz)⟩
    rw [keyClass_of_realises hv hK, hlab b hb, Multiset.toFinset_cons, Multiset.toFinset_cons,
      Finset.insert_idem, Finset.card_insert_of_notMem (by simpa using hc)]
  have hsum : ∀ b : {b : κ // b ≠ a ∧ col b = y}, ∑ c, keyClass R d (graft t col lab a b.1 c) =
      (Finset.card T.labels.toFinsetᶜ : R) •
        q • JacobiSpace.cls R (D.graft (τ a) (τ b.1) (τ.injective.ne b.2.1)) := fun b => by
    rw [← Finset.sum_subset (Finset.subset_univ T.labels.toFinsetᶜ) fun c _ hc =>
      keyClass_of_not_isValid fun h' => hc (by simpa using (hvalid b.1 b.2.1 c h').2),
      Finset.sum_congr rfl fun c hc => hterm b.1 b.2.1 c (by simpa using hc), Finset.sum_const,
      Nat.cast_smul_eq_nsmul R]
  rw [Finset.sum_congr rfl fun b _ => hsum b, ← Finset.smul_sum, ← Finset.smul_sum]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  let e : {b : κ // b ≠ a ∧ col b = y} ≃
      {j : Fin D.numLegs // j ≠ τ a ∧ D.colour j = y} :=
    τ.subtypeEquiv fun b => by simp [(hτ b).1]
  by_cases hD : D.HasNoClosedComponent
  · refine Submodule.subset_span ⟨D, τ a, y,
      fun j => (D.hasNoClosedComponent_graft _ _ _).2 hD, hD, ?_⟩
    refine Fintype.sum_equiv e _ _ fun b => ?_
    exact JacobiSpace.cls_of _
  · rw [Finset.sum_eq_zero fun b _ => ?_]
    · exact Submodule.zero_mem _
    · rw [JacobiSpace.cls, JacobiSpace.classMap_single_of_not]
      exact fun h' => hD ((D.hasNoClosedComponent_graft _ _ _).1 h')

end Canon.FiniteType.LabelKey

namespace Canon.FiniteType.UniversalWeight

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C β : Type*} [Fintype β] {d : ℕ}

/-- The sum over all places of colour `y` and all new labels of the graftings of the leg `a`. -/
def linkSum [DecidableEq C] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (t : ι → β × β × β) (col : κ → C)
    (lab : κ → β) (a : κ) (y : C) : Coeff R C β :=
  ∑ b : {b : κ // b ≠ a ∧ col b = y}, ∑ c, graftTerm t col lab a b.1 c

/-- The coefficient ring over `ℚ` of the structure constants and of the legs of colours other
than `y`. -/
def avoiding (R : Type*) [CommRing R] [Algebra ℚ R] (β : Type*) [Fintype β] (y : C) :
    Subalgebra ℚ (Coeff R C β) :=
  Algebra.adjoin ℚ ({x | ∃ a b c, x = (constants R C β).f a b c} ∪
    {x | ∃ z a, z ≠ y ∧ x = legVar z a})

/-- The functional of open diagrams takes a link sum, times coefficients without legs of its
colour, to link relations. -/
theorem openFunctional_linkSum_mem [DecidableEq C] (y : C) {p : Coeff R C β}
    (hp : p ∈ avoiding R β y) :
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : ι → β × β × β) (col : κ → C)
        (lab : κ → β)
      (a : κ), openFunctional R β d (p * linkSum t col lab a y) ∈ linkRelations R := by
  classical
  let Good : Coeff R C β → Prop := fun s => ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (t : ι → β × β × β) (col : κ → C) (lab : κ → β) (a : κ),
      openFunctional R β d (s * linkSum t col lab a y) ∈ linkRelations R
  have hone : Good 1 := fun {ι κ} _ _ _ t col lab a => by
    rw [one_mul, linkSum, map_sum]
    simp only [map_sum]
    refine (congrArg (· ∈ linkRelations R) (Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_)).mpr
        (LabelKey.sum_keyClass_graft_mem (R := R) (d := d) t col lab a y)
    have := coeffFunctional_prod (R := R) (X := Skeleton.circles 0) d (fun _ => [])
      (fun i : Option ι => i.elim (lab a, c, lab b.1) t)
      (fun r : ↥(Finset.univ.erase a) => (col r, graftLabel lab b.1 c r))
    refine Eq.trans ?_ (this.trans (congrArg _ ?_))
    · refine congrArg _ ?_
      rw [graftTerm, Fintype.prod_option, ← Finset.prod_coe_sort (Finset.univ.erase a)]
      exact congrArg₂ (fun u v : Coeff R C β => u * v) (mul_comm _ _) rfl
    · simp only [LabelKey.graft]
      congr 1
      · rw [univ_option, show (Finset.insertNone (Finset.univ : Finset ι)).val =
          none ::ₘ Finset.univ.val.map some from rfl]
        simp [Multiset.map_map, Function.comp_def]
      · rw [Finset.univ_eq_attach]
        exact Multiset.attach_map_val' (Finset.univ.erase a).val
          fun r => (col r, graftLabel lab b.1 c r)
  suffices h : ∀ s, Good s → Good (p * s) by
    intro ι κ _ _ _ t col lab a
    simpa using h 1 (fun {ι κ} _ _ _ => hone (ι := ι) (κ := κ)) t col lab a
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    intro s hs ι κ _ _ _ t col lab a
    rcases hx with ⟨u, v, w, rfl⟩ | ⟨z, e, hz, rfl⟩
    · have := hs (fun i : Option ι => i.elim (u, v, w) t) col lab a
      refine (congrArg (· ∈ linkRelations R) (congrArg _ ?_)).mp this
      simp only [linkSum, graftTerm, Fintype.prod_option, Option.elim, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    · have := hs t (fun r : Option κ => r.elim z col) (fun r => r.elim e lab) (some a)
      refine (congrArg (· ∈ linkRelations R) (congrArg _ ?_)).mp this
      simp only [linkSum, Finset.mul_sum]
      let g : {b : κ // b ≠ a ∧ col b = y} ≃
          {b : Option κ // b ≠ some a ∧ b.elim z col = y} :=
        { toFun := fun b => ⟨some b.1, by simpa using b.2⟩
          invFun := fun b => match b with
            | ⟨some b, h⟩ => ⟨b, by simpa using h⟩
            | ⟨none, h⟩ => absurd h.2 hz
          left_inv := fun b => rfl
          right_inv := fun b => match b with
            | ⟨some b, h⟩ => rfl
            | ⟨none, h⟩ => absurd h.2 hz }
      refine (Fintype.sum_equiv g _ _ fun b => Finset.sum_congr rfl fun c _ => ?_).symm
      have hlabel : ∀ r, graftLabel (fun r : Option κ => r.elim e lab) (some b.1) c r =
          r.elim e (graftLabel lab b.1 c) := fun r => by
        rcases r with _ | r
        · exact Function.update_of_ne (by simp) _ _
        · simp [graftLabel, Function.update_apply]
      simp only [g, Equiv.coe_fn_mk, graftTerm, hlabel]
      rw [show (Finset.univ.erase (some a) : Finset (Option κ)) =
          Finset.insertNone (Finset.univ.erase a) by
        ext (_ | r) <;> simp, Finset.prod_insertNone]
      simp only [Option.elim]
      ring
  | algebraMap r =>
    intro s hs ι κ _ _ _ t col lab a
    rw [mul_assoc, ← Algebra.smul_def, ← IsScalarTower.algebraMap_smul R r, map_smul]
    exact Submodule.smul_mem _ _ (hs t col lab a)
  | add x x' _ _ hx hx' =>
    intro s hs ι κ _ _ _ t col lab a
    rw [add_mul, add_mul, map_add]
    exact Submodule.add_mem _ (hx s hs t col lab a) (hx' s hs t col lab a)
  | mul x x' _ _ hx hx' =>
    intro s hs ι κ _ _ _ t col lab a
    rw [mul_assoc x x' s]
    exact hx _ (fun {ι κ} _ _ _ => hx' s hs (ι := ι) (κ := κ)) t col lab a

end Canon.FiniteType.UniversalWeight
