import Canon.Other.Proofs.HigherCategory.Morita.Category
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Contractible
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.CellSplit
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.ParameterSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.ParameterSpaces
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.UnderlyingEnMonoidal

/-!
# Monoidal diagrams of spaces of composite algebras

For an `E_{m+n}`-monoidal quasicategory the spaces of composite algebras form, in the first `m`
indices, an iterated Segal monoid of `(n + 1)`-uple Segal spaces; for a symmetric monoidal one
their diagram over finite pointed sets has weakly invertible Segal maps. Both are stated over the
hypotheses that composite algebras at each parameter stay composite along maps of parameters and
that at the unit parameter one has an `(n + 1)`-uple Segal space.

## Main results

* `Canon.EnMonoidalQuasicategory.segalMonoid_outerDiagram`
* `Canon.SymmetricMonoidalQuasicategory.segalSpace_moritaGamma`
-/

open CategoryTheory MonoidalCategory Limits Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift lift_fst_assoc lift_snd_assoc tensorHom_fst_assoc
  tensorHom_snd_assoc)

universe u

namespace Canon

variable {m n : ℕ}

namespace MultiSimplex

/-- Letting one index vary moves the vertices in that direction only. -/
theorem val_directionMap {M : ℕ} (i : Fin M) (k : MultiSimplex M) {p q : SimplexCategory}
    (f : p ⟶ q) (j : Fin M) :
    ((Functor.pi' fun j ↦ if j = i then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj (k j) : SimplexCategory ⥤ MultiSimplex M).obj p
          j).len
        = (if j = i then p.len else (k j).len) ∧
      ∀ x, (((Functor.pi' fun j ↦ if j = i then 𝟭 SimplexCategory
        else (Functor.const SimplexCategory).obj (k j) : SimplexCategory ⥤ MultiSimplex M).map f j
          ).toOrderHom x).val =
        if j = i then (f.toOrderHom (Fin.ofNat (p.len + 1) x.val)).val else x.val := by
  suffices ∀ A : SimplexCategory ⥤ SimplexCategory,
      A = (if j = i then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (k j)) →
      (A.obj p).len = (if j = i then p.len else (k j).len) ∧ ∀ x, ((A.map f).toOrderHom x).val =
        if j = i then (f.toOrderHom (Fin.ofNat (p.len + 1) x.val)).val else x.val from
    this _ rfl
  intro A hA
  by_cases h : j = i
  · rw [if_pos h] at hA
    subst hA
    simp only [if_pos h]
    exact ⟨rfl, fun x ↦ congrArg (fun y ↦ (f.toOrderHom y).val)
      (Fin.ext (Nat.mod_eq_of_lt x.isLt).symm)⟩
  · rw [if_neg h] at hA
    subst hA
    simp only [if_neg h]
    exact ⟨rfl, fun _ ↦ rfl⟩

/-- Letting one index vary changes no other index. -/
theorem isIso_directionMap {M : ℕ} (i : Fin M) (k : MultiSimplex M) {p q : SimplexCategory}
    (f : p ⟶ q) {j : Fin M} (hj : j ≠ i) :
    IsIso ((Functor.pi' fun j ↦ if j = i then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj (k j) : SimplexCategory ⥤ MultiSimplex M).map f
        j) := by
  suffices ∀ A : SimplexCategory ⥤ SimplexCategory,
      A = (if j = i then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (k j)) →
      IsIso (A.map f) from this _ rfl
  intro A hA
  rw [if_neg hj] at hA
  subst hA
  exact inferInstanceAs (IsIso (𝟙 (k j)))

end MultiSimplex

open MultiSimplex

/-- Up to weak equivalence a space of composite algebras at a product of parameters is a product,
so the diagram in the outer indices of an `E_{m+n}`-monoidal quasicategory gives an iterated Segal
monoid in `(n + 1)`-uple Segal spaces. -/
theorem EnMonoidalQuasicategory.segalMonoid_outerDiagram (C : EnMonoidalQuasicategory.{u} (m + n))
    (D : EnMonoidalQuasicategory.{u} n) (hD : D.diagram = C.outerDiagram.obj (op (one m)))
    (hst : ∀ a, HasStableFamilies C.outerDiagram a) (hseg : D.moritaUple.IsNUpleSegalSpace) :
    let A : MultiSimplicialSpace.{u} (m + (n + 1)) :=
      (splitOuterOp m (n + 1)).functor ⋙ moritaSpace C.outerDiagram
    (∀ a, (A.innerPart a).IsNUpleSegalSpace) ∧
    (∀ (i : Fin m) (k : MultiSimplex (m + (n + 1))),
      (A.direction (Fin.castAdd (n + 1) i) k).IsSegalSpace) ∧
    ∀ (i : Fin m) (k : MultiSimplex (m + (n + 1))), k (Fin.castAdd (n + 1) i) = ⦋0⦌ →
      IsWeakEquivalence (terminal.from (A.obj (op k))) := by
  intro A
  have hF : ∀ j k, SSet.Quasicategory ((C.outerDiagram.obj j).obj k) :=
    fun _ _ ↦ C.isQuasicategory _
  have hone : MultiSimplicialSpace.IsNUpleSegalSpace
      ((Functor.curry.obj (moritaSpace C.outerDiagram)).obj (op (one m))) := by
    obtain ⟨e⟩ := nonempty_moritaSpace_iso_moritaUple D hD fun s hs ↦ hst _ s hs
    refine MultiSimplicialSpace.isNUpleSegalSpace_of_family (I := PUnit.{1})
      (kanComplex_moritaSpace_obj D hD (hst _)) (fun _ ↦ hseg) (fun _ ↦ e.hom) fun v ↦ ?_
    have : IsIso (Pi.lift fun _ : PUnit.{1} ↦ e.hom.app v) :=
      ⟨Pi.π _ ⟨⟩ ≫ e.inv.app v, by simp, Pi.hom_ext _ _ fun _ ↦ by simp⟩
    exact IsWeakEquivalence.of_isIso _
  have hval : ∀ a : MultiSimplex m, ∃ E : EnMonoidalQuasicategory.{u} n,
      E.diagram = C.outerDiagram.obj (op a) := fun a ↦
    exists_enMonoidal_of_segal (fun c : Cell a ↦ (cellMap c).op) hF (C.segal_outerDiagram a) D hD
  have hkan : ∀ k, SSet.KanComplex (A.obj k) := fun k ↦ by
    obtain ⟨E, hE⟩ := hval ((outerProj m (n + 1)).obj k.unop)
    exact kanComplex_moritaSpace_obj E hE (hst _) _
  have hzero : ∀ (i : Fin m) (k : MultiSimplex (m + (n + 1))),
      (k (Fin.castAdd (n + 1) i)).len = 0 →
        IsWeakEquivalence (terminal.from (A.obj (op k))) := fun i k hk ↦ by
    have : IsEmpty (Cell ((outerProj m (n + 1)).obj k)) :=
      ⟨fun c ↦ Nat.not_lt_zero _ ((c i).isLt.trans_eq hk)⟩
    show IsWeakEquivalence (terminal.from ((moritaSpace C.outerDiagram).obj
      (op ((outerProj m (n + 1)).obj k), op ((innerProj m (n + 1)).obj k))))
    exact isWeakEquivalence_terminal_moritaSpace (fun c : Cell _ ↦ (cellMap c).op) hF
      (C.segal_outerDiagram _) (hst _) (hst _) _
  refine ⟨fun a ↦ ?_, fun i k ↦ ⟨fun _ ↦ hkan _, fun p l ↦ ?_⟩,
    fun i k hk ↦ hzero i k (congrArg SimplexCategory.len hk)⟩
  · obtain ⟨E, hE⟩ := hval a
    rw [C.innerPart_splitOuterOp_moritaSpace]
    exact isNUpleSegalSpace_moritaSpace (fun c : Cell a ↦ (cellMap c).op) hF
      (C.segal_outerDiagram a) (hst _) (hst _) E hE hone
  let G : SimplexCategory ⥤ MultiSimplex (m + (n + 1)) := Functor.pi' fun j ↦
    if j = Fin.castAdd (n + 1) i then 𝟭 SimplexCategory
    else (Functor.const SimplexCategory).obj (k j)
  have hlen : ∀ b j, (G.obj b j).len = if j = Fin.castAdd (n + 1) i then b.len else (k j).len :=
    fun b j ↦ (val_directionMap _ k (𝟙 b) j).1
  have hiso : ∀ {b b' : SimplexCategory} (f : b ⟶ b'),
      IsIso ((innerProj m (n + 1)).map (G.map f)).op := fun f ↦ by
    have : ∀ j, IsIso ((innerProj m (n + 1)).map (G.map f) j) := fun j ↦
      isIso_directionMap _ k f (fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega)
    have : IsIso ((innerProj m (n + 1)).map (G.map f)) := (isIso_pi_iff _).2 this
    exact isIso_op _
  let gF := SimplicialSpace.frontIncl p l
  let gB := SimplicialSpace.backIncl p l
  have := hkan (op (G.obj ⦋0⦌))
  have : SSet.KanComplex (((A.direction (Fin.castAdd (n + 1) i) k)).obj (op ⦋0⦌)) :=
    hkan _
  refine (isHomotopyPullback_iff_of_contractible
    (hzero i _ (by rw [hlen]; simp)) _).2 ?_
  show IsWeakEquivalence (lift (A.map (G.map gF).op) (A.map (G.map gB).op))
  let a (b : SimplexCategory) : MultiSimplex m := (outerProj m (n + 1)).obj (G.obj b)
  let w (b : SimplexCategory) : MultiSimplex (n + 1) := (innerProj m (n + 1)).obj (G.obj b)
  have hci : ∀ {j : Fin m}, Fin.castAdd (n + 1) j = Fin.castAdd (n + 1) i ↔ j = i :=
    fun {j} ↦ (Fin.castAdd_injective _ _).eq_iff
  have hlen' : ∀ b j, (a b j).len = if j = i then b.len else (k (Fin.castAdd (n + 1) j)).len :=
    fun b j ↦ (hlen b (Fin.castAdd (n + 1) j)).trans (if_congr hci rfl rfl)
  have hmap : ∀ {b b' : SimplexCategory} (f : b ⟶ b') j x,
      (((outerProj m (n + 1)).map (G.map f) j).toOrderHom x).val =
        if j = i then (f.toOrderHom (Fin.ofNat (b.len + 1) x.val)).val else x.val :=
    fun f j x ↦ ((val_directionMap _ k f _).2 x).trans (if_congr hci rfl rfl)
  have hlt : ∀ {b : SimplexCategory} {j} (x : Fin ((a b j).len + 1)), j = i →
      x.val % (b.len + 1) = x.val := fun {b j} x hj ↦ Nat.mod_eq_of_lt (lt_of_lt_of_eq x.isLt
        (congrArg (· + 1) ((hlen' b j).trans (if_pos hj))))
  obtain ⟨e, heF, heB⟩ := exists_cellEquiv_of_cut (a := a ⦋p + l⦌) (aF := a ⦋p⦌) (aB := a ⦋l⦌) i
    ((outerProj m (n + 1)).map (G.map gF)) ((outerProj m (n + 1)).map (G.map gB))
    (fun j x ↦ (hmap gF j x).trans (by
      split
      · exact hlt x ‹_›
      · rfl))
    (fun j x ↦ (hmap gB j x).trans (by
      by_cases hj : j = i
      · rw [if_pos hj, if_pos hj, (hlen' ⦋p⦌ i).trans (if_pos rfl)]
        exact congrArg (p + ·) (hlt x hj)
      · rw [if_neg hj, if_neg hj, Nat.zero_add]))
    (by rw [hlen', hlen', hlen', if_pos rfl, if_pos rfl, if_pos rfl])
    (fun j hj ↦ by rw [hlen', hlen', hlen', if_neg hj, if_neg hj, if_neg hj]; exact ⟨rfl, rfl⟩)
  let φ : Cell (a ⦋p⦌) ⊕ Cell (a ⦋l⦌) → (op (a ⦋p + l⦌) ⟶ op (one m)) :=
    fun c ↦ (cellMap (e c)).op
  have hφ : ∀ k, SSet.IsCategoricalEquivalence_o
      (Pi.lift fun c ↦ (C.outerDiagram.map (φ c)).app k) := fun k ↦ by
    let B : SSet.{u} := (C.outerDiagram.obj (op (one m))).obj k
    let r : (∏ᶜ fun _ : Cell (a ⦋p + l⦌) ↦ B) ⟶ ∏ᶜ fun _ : Cell (a ⦋p⦌) ⊕ Cell (a ⦋l⦌) ↦ B :=
      Pi.lift fun c ↦ Pi.π _ (e c)
    have : IsIso r := ⟨Pi.lift fun c ↦ Pi.π _ (e.symm c), Pi.hom_ext _ _ fun c ↦ by simp [r],
      Pi.hom_ext _ _ fun c ↦ by simp [r]⟩
    refine Eq.mp (congrArg SSet.IsCategoricalEquivalence_o (Pi.hom_ext _ _ fun c ↦ ?_))
      ((C.segal_outerDiagram (a ⦋p + l⦌) k).comp_isIso r)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pi.lift_π _ c)).trans
      ((Pi.lift_π _ (e c)).trans (Pi.lift_π (fun c ↦ (C.outerDiagram.map (φ c)).app k) c).symm))
  let T (b : SimplexCategory) : SSet.{u} :=
    (moritaSpace C.outerDiagram).obj (op (one m), op (w b))
  let src : Cell (a ⦋p⦌) ⊕ Cell (a ⦋l⦌) → SimplexCategory := Sum.elim (fun _ ↦ ⦋p⦌) fun _ ↦ ⦋l⦌
  let g : ∀ c, op (w ⦋p + l⦌) ⟶ op (w (src c)) := fun c ↦ c.rec
    (fun _ ↦ ((innerProj m (n + 1)).map (G.map gF)).op)
    fun _ ↦ ((innerProj m (n + 1)).map (G.map gB)).op
  have hall := isWeakEquivalence_moritaSpace_lift_of_isIso φ hF hφ (hst _) (hst _) _ g
    fun c ↦ by cases c <;> exact hiso _
  have hfac : ∀ b, IsWeakEquivalence (Pi.lift fun c : Cell (a b) ↦
      (moritaSpace C.outerDiagram).map
        (Prod.mkHom (cellMap c).op (𝟙 (op (w b))) : (op (a b), op (w b)) ⟶ _)) := fun b ↦
    isWeakEquivalence_moritaSpace_lift (fun c : Cell (a b) ↦ (cellMap c).op) hF
      (C.segal_outerDiagram _) (hst _) (hst _) _
  let s : ((∏ᶜ fun _ : Cell (a ⦋p⦌) ↦ T ⦋p⦌) ⊗ ∏ᶜ fun _ : Cell (a ⦋l⦌) ↦ T ⦋l⦌) ⟶
      ∏ᶜ fun c ↦ T (src c) :=
    Pi.lift fun c ↦ c.rec (fun c ↦ fst _ _ ≫ Pi.π _ c) fun c ↦ snd _ _ ≫ Pi.π _ c
  have : IsIso s := ⟨lift (Pi.lift fun c ↦ Pi.π (fun c ↦ T (src c)) (.inl c))
      (Pi.lift fun c ↦ Pi.π (fun c ↦ T (src c)) (.inr c)),
    CartesianMonoidalCategory.hom_ext _ _
      (Pi.hom_ext _ _ fun c ↦ by
        simp only [Category.assoc, Category.id_comp, lift_fst_assoc]
        exact (congrArg (s ≫ ·) (Pi.lift_π _ c)).trans (Pi.lift_π _ (Sum.inl c)))
      (Pi.hom_ext _ _ fun c ↦ by
        simp only [Category.assoc, Category.id_comp, lift_snd_assoc]
        exact (congrArg (s ≫ ·) (Pi.lift_π _ c)).trans (Pi.lift_π _ (Sum.inr c))),
    Pi.hom_ext _ _ fun c ↦ by
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Pi.lift_π _ c))).trans
        (Eq.trans ?_ (Category.id_comp _).symm)
      cases c with
      | inl c => exact (lift_fst_assoc _ _ _).trans (Pi.lift_π _ c)
      | inr c => exact (lift_snd_assoc _ _ _).trans (Pi.lift_π _ c)⟩
  refine (IsWeakEquivalence.comp_iff_left
    (((hfac ⦋p⦌).tensorHom (hfac ⦋l⦌)).comp (IsWeakEquivalence.of_isIso s))).1 ?_
  refine Eq.mp (congrArg IsWeakEquivalence (Pi.hom_ext _ _ fun c ↦ ?_)) hall
  cases c with
  | inl c =>
    refine (Pi.lift_π _ (Sum.inl c)).trans ?_
    have hs : s ≫ Pi.π (fun c ↦ T (src c)) (Sum.inl c) = fst _ _ ≫ Pi.π _ c := Pi.lift_π _ _
    symm
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans (whisker_eq _ ((Category.assoc _ _ _).trans ((whisker_eq _ hs).trans
      (tensorHom_fst_assoc _ _ _)))) ?_
    refine (lift_fst_assoc _ _ _).trans ((whisker_eq _ (Pi.lift_π _ c)).trans ?_)
    symm
    refine Eq.trans ?_ ((moritaSpace C.outerDiagram).map_comp _ _)
    exact congrArg (moritaSpace C.outerDiagram).map
      (Prod.ext (congrArg Quiver.Hom.op (heF c)) (Category.comp_id _).symm)
  | inr c =>
    refine (Pi.lift_π _ (Sum.inr c)).trans ?_
    have hs : s ≫ Pi.π (fun c ↦ T (src c)) (Sum.inr c) = snd _ _ ≫ Pi.π _ c := Pi.lift_π _ _
    symm
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans (whisker_eq _ ((Category.assoc _ _ _).trans ((whisker_eq _ hs).trans
      (tensorHom_snd_assoc _ _ _)))) ?_
    refine (lift_snd_assoc _ _ _).trans ((whisker_eq _ (Pi.lift_π _ c)).trans ?_)
    symm
    refine Eq.trans ?_ ((moritaSpace C.outerDiagram).map_comp _ _)
    exact congrArg (moritaSpace C.outerDiagram).map
      (Prod.ext (congrArg Quiver.Hom.op (heB c)) (Category.comp_id _).symm)

/-- The Segal maps of the diagram of spaces of composite algebras in the powers of a symmetric
monoidal quasicategory are weak equivalences, and its levels are `(n + 1)`-uple Segal spaces. -/
theorem SymmetricMonoidalQuasicategory.segalSpace_moritaGamma
    (S : SymmetricMonoidalQuasicategory.{u}) (hst : ∀ a, HasStableFamilies (S.gridDiagram n) a)
    (hseg : (S.underlyingEn n).moritaUple.IsNUpleSegalSpace) :
    (∀ k, ((S.moritaGamma n).level k).IsNUpleSegalSpace) ∧
      ∀ k v, IsWeakEquivalence ((S.moritaGamma n).segalMap k v) := by
  have hF : ∀ j k, SSet.Quasicategory (((S.gridDiagram n).obj j).obj k) :=
    fun _ _ ↦ S.isQuasicategory _
  have hone : MultiSimplicialSpace.IsNUpleSegalSpace
      ((Functor.curry.obj (moritaSpace (S.gridDiagram n))).obj (SegalGamma.mk 1)) := by
    obtain ⟨e⟩ := nonempty_moritaSpace_iso_moritaUple (S.underlyingEn n) rfl
      fun s hs ↦ hst _ s hs
    refine MultiSimplicialSpace.isNUpleSegalSpace_of_family (I := PUnit.{1})
      (kanComplex_moritaSpace_obj (S.underlyingEn n) rfl (hst _)) (fun _ ↦ hseg) (fun _ ↦ e.hom) fun
          v ↦ ?_
    have : IsIso (Pi.lift fun _ : PUnit.{1} ↦ e.hom.app v) :=
      ⟨Pi.π _ ⟨⟩ ≫ e.inv.app v, by simp, Pi.hom_ext _ _ fun _ ↦ by simp⟩
    exact IsWeakEquivalence.of_isIso _
  refine ⟨fun k ↦ ?_, fun k v ↦ ?_⟩
  · obtain ⟨E, hE⟩ := exists_enMonoidal_of_segal (fun β : Fin k ↦ SegalGamma.proj k β) hF
      (S.segal_gridDiagram k) (S.underlyingEn n) rfl
    exact isNUpleSegalSpace_moritaSpace (fun β : Fin k ↦ SegalGamma.proj k β) hF
      (S.segal_gridDiagram k) (hst _) (hst _) E hE hone
  · exact isWeakEquivalence_moritaSpace_lift (fun β : Fin k ↦ SegalGamma.proj k β) hF
      (S.segal_gridDiagram k) (hst _) (hst _) v

end Canon
