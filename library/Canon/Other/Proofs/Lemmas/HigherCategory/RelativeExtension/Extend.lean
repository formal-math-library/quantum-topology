import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.NewSimplex

/-!
# Extending a section by one suffix length

Cells over the simplices whose first vertex lacks a property extend a section on the simplices
with suffix of length at most `n` to those with suffix of length at most `n + 1`.

## Main results

* `Canon.RelativeExtension.exists_extend`
* `Canon.RelativeExtension.exists_union`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.RelativeExtension

open RelativeJoin

variable {I : Type} [SmallCategory I] {X : SSet.{u}}
  {p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)} {F : I ⥤ SSet.{u}}
  {P : X _⦋0⦌ → Prop} {n : ℕ}

theorem overMap_id_apply {c : I} {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m) :
    (overMap p (𝟙 c)).app m x = x := by
  obtain ⟨σ, φ, rfl⟩ : ∃ σ φ, x = mk p σ φ := ⟨_, _, eq_mk x⟩
  rw [overMap_mk, Category.comp_id]

variable (Φ : PartialSection p F fun {m} σ ↦ Short P n (m := m) σ)
  (C : ∀ ρ : X _⦋n⦌, ¬ P (firstVertex ρ) → Cell Φ ρ)

/-- The values of an extension by cells. -/
def IsExtendedValue {c : I} {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m)
    (v : (F.obj c).obj m) : Prop :=
  (∃ h, v = Φ.val c x h) ∨ ∃ L : NewSimplex Φ c, L.IsCellValue Φ C ∧ ∃ w : m.unop ≅ L.dim,
    x = (over p c : SSet.{u}).map w.hom.op L.elem ∧ v = (F.obj c).map w.hom.op L.val

variable {Φ C}

theorem IsExtendedValue.map {c : I} {a b : SimplexCategory} (f : b ⟶ a)
    {x : (over p c : SSet.{u}).obj (op a)} {v : (F.obj c).obj (op a)}
    {x' : (over p c : SSet.{u}).obj (op b)} {v' : (F.obj c).obj (op b)}
    (hv : IsExtendedValue Φ C x v) (hv' : IsExtendedValue Φ C x' v')
    (e : (over p c : SSet.{u}).map f.op x = x') : (F.obj c).map f.op v = v' := by
  rcases hv with ⟨h, rfl⟩ | ⟨L, hL, w, rfl, rfl⟩ <;>
    rcases hv' with ⟨h', rfl⟩ | ⟨L', hL', w', rfl, rfl⟩
  · subst e
    exact (Φ.val_map f.op x h h').symm
  · let g : L'.dim ⟶ a := w'.inv ≫ f
    have hg : (over p c : SSet.{u}).map g.op x = L'.elem := by
      refine (map_op_map_op w'.inv f x).symm.trans ?_
      rw [e, map_op_map_op, w'.inv_hom_id]
      exact (over p c : SSet.{u}).map_id_apply _ _
    obtain ⟨j, hj⟩ := L'.exists_step_comp_of_short g hg h
    have hfix : X.map (L'.step j).op (under L'.elem) = under L'.elem := by
      rw [← show X.map g.op (under x) = under L'.elem from congrArg under hg,
        ← X.map_comp_apply, ← op_comp, hj]
    rw [L'.val_fixed j hfix, missValue_eq_map g x h hg (L'.step_missed j), hj, map_op_map_op,
      w'.hom_inv_id_assoc]
  · subst e
    have hs : Short P n (X.map (f ≫ w.hom).op (under L.elem)) := by
      rw [op_comp, X.map_comp_apply]
      exact h'
    have hm : Missed n (f ≫ w.hom) := missed_of_short L.start_add L.start_notMem hs
    rw [map_op_map_op, L.map_missed _ hm, missValue_of_short hm hs]
    exact Φ.val_congr (map_op_map_op _ _ _).symm _ _
  · let g : L'.dim ⟶ L.dim := w'.inv ≫ f ≫ w.hom
    have hg : (over p c : SSet.{u}).map g.op L.elem = L'.elem := by
      refine (map_op_map_op w'.inv (f ≫ w.hom) _).symm.trans ?_
      rw [← map_op_map_op f w.hom, e, map_op_map_op, w'.inv_hom_id]
      exact (over p c : SSet.{u}).map_id_apply _ _
    rw [← NewSimplex.map_val hL hL' g hg, map_op_map_op, map_op_map_op]
    simp only [g, w'.hom_inv_id_assoc]

theorem exists_isExtendedValue {c : I} {m : SimplexCategoryᵒᵖ}
    (x : (over p c : SSet.{u}).obj m) (hx : Short P (n + 1) (under x)) :
    ∃ v, IsExtendedValue Φ C x v := by
  by_cases h : Short P n (under x)
  · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
  obtain ⟨i, hi, hPi⟩ : ∃ i : Fin (m.unop.len + 1), (i : ℕ) + n ≤ m.unop.len ∧
      ¬ P (X.map (SimplexCategory.const ⦋0⦌ m.unop i).op (under x)) := by
    simp only [Short, not_forall] at h
    obtain ⟨i, hi, hP⟩ := h
    exact ⟨i, hi, hP⟩
  have hlen : (i : ℕ) + n = m.unop.len := by
    by_contra hne
    exact hPi (hx i (by omega))
  obtain ⟨m⟩ := m
  induction m using SimplexCategory.rec with | _ N => ?_
  change (i : ℕ) + n = N at hlen
  obtain ⟨_ | a, hiN⟩ := i
  · obtain rfl : n = N := by simpa using hlen
    let ρ : X _⦋n⦌ := under x
    refine ⟨_, Or.inr ⟨_, .top ρ hPi (lastHom x), Iso.refl _, ?_, rfl⟩⟩
    refine Eq.trans ?_ ((over p c : SSet.{u}).map_id_apply _ _).symm
    exact (eq_mk x).trans ((congrArg (mk p ρ) (Category.id_comp _).symm).trans
      (overMap_mk _ _ _).symm)
  · obtain rfl : N = a + n + 1 := by
      change a + 1 + n = N at hlen
      omega
    let σ : X.obj (op (joinObj n ⦋a⦌)) := under x
    let ρ : X _⦋n⦌ := X.map (rightIncl n ⦋a⦌).op σ
    have hρ : ¬ P (firstVertex ρ) := fun hP ↦ hPi ((congrArg P (map_vertexMap _ _ _)).mp hP)
    let κ : (overSimplex P ρ : SSet.{u}).obj (op ⦋a⦌) := ⟨σ, rfl, fun l ↦
      hx (left (m := a) (n := n) l) (show (l : ℕ) + (n + 1) ≤ a + n + 1 by
        have := l.isLt
        change (l : ℕ) < a + 1 at this
        omega)⟩
    let φ : lastObj p ρ ⟶ c := eqToHom (lastObj_eq κ).symm ≫ lastHom x
    refine ⟨_, Or.inr ⟨_, .join ρ hρ κ φ, Iso.refl _, ?_, rfl⟩⟩
    refine Eq.trans ?_ ((over p c : SSet.{u}).map_id_apply _ _).symm
    refine (eq_mk x).trans (Eq.trans ?_ (overMap_mk _ _ _).symm)
    refine congrArg (mk p σ) ?_
    show lastHom x = eqToHom _ ≫ eqToHom _ ≫ lastHom x
    exact ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)).symm

theorem IsExtendedValue.push {c c' : I} (h : c ⟶ c') {m : SimplexCategoryᵒᵖ}
    {x : (over p c : SSet.{u}).obj m} {v : (F.obj c).obj m} (hv : IsExtendedValue Φ C x v) :
    IsExtendedValue Φ C ((overMap p h).app m x) ((F.map h).app m v) := by
  rcases hv with ⟨hs, rfl⟩ | ⟨L, hL, w, rfl, rfl⟩
  · exact Or.inl ⟨hs, (Φ.val_push h x hs).symm⟩
  cases hL with
  | top ρ hρ φ =>
    refine Or.inr ⟨_, .top ρ hρ (φ ≫ h), w, ?_, ?_⟩
    · rw [NatTrans.naturality_apply]
      exact congrArg _ (overMap_comp φ h _).symm
    · rw [NatTrans.naturality_apply]
      refine congrArg _ ?_
      show (F.map h).app _ ((F.map φ).app _ _) = (F.map (φ ≫ h)).app _ _
      rw [F.map_comp]
      rfl
  | join ρ hρ κ φ =>
    refine Or.inr ⟨_, .join ρ hρ κ (φ ≫ h), w, ?_, ?_⟩
    · rw [NatTrans.naturality_apply]
      exact congrArg _ (overMap_comp φ h _).symm
    · rw [NatTrans.naturality_apply]
      refine congrArg _ ?_
      show (F.map h).app _ ((F.map φ).app _ _) = (F.map (φ ≫ h)).app _ _
      rw [F.map_comp]
      rfl

theorem IsExtendedValue.unique {c : I} {m : SimplexCategoryᵒᵖ}
    {x : (over p c : SSet.{u}).obj m} {v v' : (F.obj c).obj m} (hv : IsExtendedValue Φ C x v)
    (hv' : IsExtendedValue Φ C x v') : v = v' :=
  ((F.obj c).map_id_apply _ v).symm.trans
    (IsExtendedValue.map (a := m.unop) (𝟙 _) hv hv' ((over p c : SSet.{u}).map_id_apply _ x))

variable (C)

/-- A section extends by cells to the next suffix length. -/
theorem exists_extend : ∃ Φ' : PartialSection p F fun {m} σ ↦ Short P (n + 1) (m := m) σ,
    (∀ {c : I} {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m)
      (h : Short P n (under x)), Φ'.val c x (h.mono (Nat.le_succ n)) = Φ.val c x h) ∧
    (∀ (ρ : X _⦋n⦌) (hρ : ¬ P (firstVertex ρ)) {a : SimplexCategory}
      (κ : (overSimplex P ρ : SSet.{u}).obj (op a)),
      Φ'.val _ (joinEl p P ρ κ) (short_join κ) = (C ρ hρ).fill.app (op a) κ) ∧
    ∀ (ρ : X _⦋n⦌) (hρ : ¬ P (firstVertex ρ)),
      Φ'.val _ (topEl p ρ) (short_top ρ) = (C ρ hρ).apex := by
  choose v hv using @exists_isExtendedValue I _ X p F P n Φ C
  let Φ' : PartialSection p F fun {m} σ ↦ Short P (n + 1) (m := m) σ :=
    { val := fun c {m} x h ↦ v x h
      val_map := fun {c m m'} g x h h' ↦
        (IsExtendedValue.map (a := m.unop) (b := m'.unop) g.unop (hv x h) (hv _ h') rfl).symm
      val_push := fun {c c'} a {m} x h ↦ IsExtendedValue.unique (hv ((overMap p a).app m x) h)
        ((hv x h).push a) }
  refine ⟨Φ', fun x h ↦ IsExtendedValue.unique (hv _ _) (Or.inl ⟨h, rfl⟩),
    fun ρ hρ {a} κ ↦ IsExtendedValue.unique (hv _ _) ?_,
    fun ρ hρ ↦ IsExtendedValue.unique (hv _ _) ?_⟩
  · refine Or.inr ⟨_, .join ρ hρ κ (𝟙 _), Iso.refl _, ?_, ?_⟩
    · exact (((over p _ : SSet.{u}).map_id_apply _ _).trans (overMap_id_apply _)).symm
    · refine Eq.trans ?_ ((F.obj _).map_id_apply _ _).symm
      show _ = (F.map (𝟙 _)).app _ _
      rw [F.map_id]
      rfl
  · refine Or.inr ⟨_, .top ρ hρ (𝟙 _), Iso.refl _, ?_, ?_⟩
    · exact (((over p _ : SSet.{u}).map_id_apply _ _).trans (overMap_id_apply _)).symm
    · refine Eq.trans ?_ ((F.obj _).map_id_apply _ _).symm
      show _ = (F.map (𝟙 _)).app _ _
      rw [F.map_id]
      rfl

omit Φ C in
/-- Sections on ever longer suffixes, each extending the last, unite to a total section. -/
theorem exists_union (T : ∀ k, PartialSection p F fun {m} σ ↦ Short P k (m := m) σ)
    (hT : ∀ (k : ℕ) {c : I} {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m)
      (h : Short P k (under x)), (T (k + 1)).val c x (h.mono (Nat.le_succ k)) = (T k).val c x h) :
    ∃ Φ : PartialSection p F fun {_} _ ↦ True, ∀ (k : ℕ) {c : I} {m : SimplexCategoryᵒᵖ}
      (x : (over p c : SSet.{u}).obj m) (h : Short P k (under x)),
        Φ.val c x trivial = (T k).val c x h := by
  have coh : ∀ {k k' : ℕ} (hkk' : k ≤ k') {c : I} {m : SimplexCategoryᵒᵖ}
      (x : (over p c : SSet.{u}).obj m) (h : Short P k (under x)),
      (T k').val c x (h.mono hkk') = (T k).val c x h := by
    intro k k' hkk'
    induction hkk' with
    | refl => exact fun _ _ ↦ rfl
    | @step k' hk ih => exact fun x h ↦ (hT k' x (h.mono hk)).trans (ih x h)
  have hbig : ∀ {m : SimplexCategoryᵒᵖ} (σ : X.obj m), Short P (m.unop.len + 1) σ :=
    fun {m} σ i hi ↦ by omega
  have hval : ∀ {c : I} {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m) k
      (h : Short P k (under x)),
      (T (m.unop.len + 1)).val c x (hbig _) = (T k).val c x h := fun {c m} x k h ↦ by
    rcases le_total k (m.unop.len + 1) with hk | hk
    · exact coh hk x h
    · exact (coh hk x (hbig _)).symm
  exact ⟨
    { val := fun c {m} x _ ↦ (T (m.unop.len + 1)).val c x (hbig _)
      val_map := fun {c m m'} g x _ _ ↦ by
        let k := m.unop.len + 1 + (m'.unop.len + 1)
        have hk : Short P k (under x) := (hbig _).mono (Nat.le_add_right _ _)
        have hk' : Short P k (X.map g (under x)) := (hbig _).mono (Nat.le_add_left _ _)
        rw [hval x k hk, hval _ k hk']
        exact (T k).val_map g x hk hk'
      val_push := fun {c c'} a {m} x _ ↦ (T (m.unop.len + 1)).val_push a x (hbig _) },
    fun k _ _ x h ↦ hval x k h⟩

end Canon.RelativeExtension
