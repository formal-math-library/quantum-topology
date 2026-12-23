import Canon.Lemmas.Links5.Connection.FlatCategory

/-!
# Flat fields that rename vertical edges

## Main definitions

* `Links5.IsRelabel`: a flat field that only gives the vertical edges other names.
* `Links5.relabelIso`: the isomorphism of connections that differ by the names of their vertical
  edges.

## Main results

* `Links5.IsRelabel.comp`, `Links5.IsRelabel.besideLeft`, `Links5.IsRelabel.besideRight`
* `Links5.IsRelabel.eq`: such flat fields agree if the maps of edges agree.
-/

open CategoryTheory MonoidalCategory
open scoped Matrix

noncomputable section

namespace Links5

open Published5

variable {K L M : PointedGraph} {α α' α'' : Connection K L} {β β' : Connection L M}

/-- The flat field sends every vertical edge to one vertical edge. -/
def IsRelabel (u : FlatField α α') (σ : ∀ x z, α.Edge x z → α'.Edge x z) : Prop :=
  ∀ x z n m, u.val x z n m = if σ x z m = n then 1 else 0

theorem isRelabel_relabelFlat (σ : ∀ x z, α.Edge x z ≃ α'.Edge x z)
    (h : ∀ {x y z w} (k : K.Edge x y) (m : α.Edge x z) (m' : α.Edge y w) (l : L.Edge z w),
      α'.val k (σ x z m) (σ y w m') l = α.val k m m' l) :
    IsRelabel (relabelFlat σ h) fun x z => σ x z := fun _ _ _ _ => rfl

namespace IsRelabel

variable {u u' : FlatField α α'} {σ σ' : ∀ x z, α.Edge x z → α'.Edge x z}

theorem eq (h : IsRelabel u σ) (h' : IsRelabel u' σ') (hσ : ∀ x z m, σ x z m = σ' x z m) :
    u = u' :=
  FlatField.ext <| funext fun x => funext fun z => Matrix.ext fun n m =>
    (h x z n m).trans ((if_congr (by rw [hσ]) rfl rfl).trans (h' x z n m).symm)

theorem compFlat_val (h : IsRelabel u σ) (v : FlatField α' α'') (x : K.Vertex) (z : L.Vertex)
    (n : α''.Edge x z) (m : α.Edge x z) :
    (compFlat u v).val x z n m = v.val x z n (σ x z m) := by
  refine (Matrix.mul_apply (M := v.val x z) (N := u.val x z)).trans ?_
  simp only [h x z, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem val_compFlat {v : FlatField α' α''} {τ : ∀ x z, α'.Edge x z → α''.Edge x z}
    (h : IsRelabel v τ) (u : FlatField α α') {x : K.Vertex} {z : L.Vertex}
    (hτ : Function.Injective (τ x z)) (n : α'.Edge x z) (m : α.Edge x z) :
    (compFlat u v).val x z (τ x z n) m = u.val x z n m := by
  refine (Matrix.mul_apply (M := v.val x z) (N := u.val x z)).trans ?_
  simp only [h x z, hτ.eq_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

theorem comp {v : FlatField α' α''} {τ : ∀ x z, α'.Edge x z → α''.Edge x z} (h : IsRelabel u σ)
    (h' : IsRelabel v τ) : IsRelabel (compFlat u v) fun x z m => τ x z (σ x z m) :=
  fun x z n m => (h.compFlat_val v x z n m).trans (h' x z n (σ x z m))

theorem besideLeft {v : FlatField β β'} {τ : ∀ x z, β.Edge x z → β'.Edge x z} (h : IsRelabel v τ)
    (α : Connection K L) : IsRelabel (besideLeft α v) fun _ w p => ⟨p.1, p.2.1, τ p.1 w p.2.2⟩ := by
  rintro x w ⟨y, e, f⟩ ⟨y', e', f'⟩
  show whisker (α.Edge x) v.val w ⟨y, e, f⟩ ⟨y', e', f'⟩ =
    if (⟨y', e', τ y' w f'⟩ : Prolong (α.Edge x) β'.Edge w) = ⟨y, e, f⟩ then 1 else 0
  by_cases hy : y = y'
  · subst hy
    rw [whisker_apply, h y w]
    by_cases he : e = e' <;> by_cases hf : τ y w f' = f <;> simp [he, hf, Ne.symm]
  · rw [whisker_apply_of_ne _ _ hy, if_neg fun h' => hy (congrArg Sigma.fst h').symm]

theorem besideRight (h : IsRelabel u σ) (β : Connection L M) :
    IsRelabel (besideRight u β) fun x _ p => ⟨p.1, σ x p.1 p.2.1, p.2.2⟩ := by
  rintro x w ⟨y, e, f⟩ ⟨y', e', f'⟩
  show amplify β.Edge (u.val x) w ⟨y, e, f⟩ ⟨y', e', f'⟩ =
    if (⟨y', σ x y' e', f'⟩ : Prolong (α'.Edge x) β.Edge w) = ⟨y, e, f⟩ then 1 else 0
  by_cases hy : y = y'
  · subst hy
    rw [amplify_apply, h x y]
    by_cases he : σ x y e' = e <;> by_cases hf : f = f' <;> simp [he, hf, Ne.symm]
  · rw [amplify_apply_of_ne _ _ hy, if_neg fun h' => hy (congrArg Sigma.fst h').symm]

end IsRelabel

theorem isRelabel_idFlat (α : Connection K L) : IsRelabel (idFlat α) fun _ _ m => m :=
  fun _ _ _ _ => Matrix.one_apply.trans (if_congr eq_comm rfl rfl)

/-- Connections that differ by the names of their vertical edges are isomorphic. -/
def relabelIso {α β : ConnectionCategory K}
    (σ : ∀ x z, Connection.Edge (K := K) (L := K) α x z ≃ Connection.Edge (K := K) (L := K) β x z)
    (h : ∀ {x y z w} (k : K.Edge x y) (m : Connection.Edge (K := K) (L := K) α x z)
      (m' : Connection.Edge (K := K) (L := K) α y w) (l : K.Edge z w),
      Connection.val (K := K) (L := K) β k (σ x z m) (σ y w m') l =
        Connection.val (K := K) (L := K) α k m m' l) : α ≅ β where
  hom := ofFlat (relabelFlat σ h)
  inv := ofFlat (relabelFlat (fun x z => (σ x z).symm) fun {x y z w} k m m' l => by
    rw [← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  hom_inv_id := by
    rw [ofFlat_comp, ← ofFlat_idFlat]
    exact congrArg ofFlat (((isRelabel_relabelFlat _ _).comp (isRelabel_relabelFlat _ _)).eq
      (isRelabel_idFlat (K := K) (L := K) α) fun x z m => (σ x z).symm_apply_apply m)
  inv_hom_id := by
    rw [ofFlat_comp, ← ofFlat_idFlat]
    exact congrArg ofFlat (((isRelabel_relabelFlat _ _).comp (isRelabel_relabelFlat _ _)).eq
      (isRelabel_idFlat (K := K) (L := K) β) fun x z m => (σ x z).apply_symm_apply m)

end Links5
