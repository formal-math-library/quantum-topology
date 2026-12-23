import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.CellData

/-!
# The simplices with a given suffix length and their values

A simplex whose suffix has length `n + 1` is a simplex over a simplex `ρ` of dimension `n` or `ρ`
itself. The values of cells at these are compatible with a section on the shorter suffixes along
every map of simplices.

## Main results

* `Canon.RelativeExtension.NewSimplex.map_val`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.RelativeExtension

open RelativeJoin

variable {I : Type} [SmallCategory I] {X : SSet.{u}}
  {p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)} {F : I ⥤ SSet.{u}}
  {P : X _⦋0⦌ → Prop} {n : ℕ}

theorem overMap_comp {c c' c'' : I} (h : c ⟶ c') (h' : c' ⟶ c'') {m : SimplexCategoryᵒᵖ}
    (x : (over p c : SSet.{u}).obj m) :
    (overMap p (h ≫ h')).app m x = (overMap p h').app m ((overMap p h).app m x) := by
  obtain ⟨σ, φ, rfl⟩ : ∃ σ φ, x = mk p σ φ := ⟨_, _, eq_mk x⟩
  rw [overMap_mk, overMap_mk, overMap_mk, Category.assoc]

theorem overMap_topEl_injective {c : I} {ρ : X _⦋n⦌} {φ φ' : lastObj p ρ ⟶ c}
    (h : (overMap p φ).app _ (topEl p ρ) = (overMap p φ').app _ (topEl p ρ)) : φ = φ' := by
  have key : ∀ {z w : (over p c : SSet.{u}).obj (op ⦋n⦌)}, z = w →
      HEq (lastHom z) (lastHom w) := by rintro z _ rfl; rfl
  rw [topEl, overMap_mk, overMap_mk] at h
  have e := key h
  rw [lastHom_mk, lastHom_mk, Category.id_comp, Category.id_comp] at e
  exact eq_of_heq e

/-- At a simplex which is the image of one with a short suffix, the values are the images. -/
theorem missValue_eq_map {Φ : PartialSection p F fun {m} σ ↦ Short P n (m := m) σ} {c : I}
    {a a' b : SimplexCategory} (f : a ⟶ a') (x : (over p c : SSet.{u}).obj (op a'))
    (hx : Short P n (under x)) {e : (over p c : SSet.{u}).obj (op a)}
    {he : Short P (n + 1) (under e)} (h : (over p c : SSet.{u}).map f.op x = e) {y : b ⟶ a}
    (hy : Missed n y) :
    missValue Φ e he y hy = (F.obj c).map (y ≫ f).op (Φ.val c x hx) := by
  let z := Limits.image.ι y
  have hz := short_map_of_injective he (injective_imageι y) hy.imageι
  have e₁ : (over p c : SSet.{u}).map z.op e = (over p c : SSet.{u}).map (z ≫ f).op x := by
    rw [op_comp, (over p c : SSet.{u}).map_comp_apply, h]
  have hz' : Short P n (X.map (z ≫ f).op (under x)) := by
    have := hz
    rw [← h] at this
    rwa [op_comp, X.map_comp_apply]
  refine (congrArg ((F.obj c).map (Limits.factorThruImage y).op)
    ((Φ.val_congr e₁ hz hz').trans (Φ.val_map _ x hx hz'))).trans ?_
  rw [← (F.obj c).map_comp_apply, ← op_comp]
  simp only [z, Limits.image.fac_assoc]

variable (Φ : PartialSection p F fun {m} σ ↦ Short P n (m := m) σ)

/-- A simplex over an object with suffix of length `n + 1` and a value at it compatible with the
section. -/
structure NewSimplex (c : I) where
  /-- The dimension. -/
  dim : SimplexCategory
  /-- The start of the suffix. -/
  start : Fin (dim.len + 1)
  start_add : (start : ℕ) + n = dim.len
  /-- The simplex. -/
  elem : (over p c : SSet.{u}).obj (op dim)
  short : Short P (n + 1) (under elem)
  start_notMem : ¬ P (X.map (SimplexCategory.const ⦋0⦌ dim start).op (under elem))
  /-- The value. -/
  val : (F.obj c).obj (op dim)
  map_missed {b : SimplexCategory} (y : b ⟶ dim) (h : Missed n y) :
    (F.obj c).map y.op val = missValue Φ elem short y h
  /-- The collapse of a step of the suffix. -/
  step : Fin n → (dim ⟶ dim)
  step_missed (j : Fin n) : Missed n (step j)
  step_comp {b : SimplexCategory} (f : dim ⟶ b) (j : Fin n) :
    f.toOrderHom ⟨start + j + 1, by omega⟩ = f.toOrderHom ⟨start + j, by omega⟩ →
      step j ≫ f = f
  val_fixed (j : Fin n) : X.map (step j).op (under elem) = under elem →
    val = missValue Φ elem short (step j) (step_missed j)

variable {Φ}

theorem collapseAt_comp {b : SimplexCategory} (f : ⦋n⦌ ⟶ b) (j : Fin n)
    (h : f.toOrderHom j.succ = f.toOrderHom j.castSucc) : collapseAt j ≫ f = f :=
  hom_ext fun l ↦ by
    show f.toOrderHom ((collapseAt j).toOrderHom l) = _
    by_cases hl : l = j.succ
    · rw [hl, collapseAt_succ, h]
    · rw [collapseAt_of_ne hl]

variable (Φ) {c : I}

/-- A simplex with a cell as a simplex with a value. -/
noncomputable def NewSimplex.top {ρ : X _⦋n⦌} (hρ : ¬ P (firstVertex ρ)) (C : Cell Φ ρ)
    (φ : lastObj p ρ ⟶ c) : NewSimplex Φ c where
  dim := ⦋n⦌
  start := (0 : Fin (n + 1))
  start_add := Nat.zero_add n
  elem := (overMap p φ).app _ (topEl p ρ)
  short := short_top ρ
  start_notMem := hρ
  val := (F.map φ).app _ C.apex
  map_missed y h := by
    obtain ⟨i, -, hi⟩ := h
    refine (NatTrans.naturality_apply (F.map φ) y.op C.apex).symm.trans ?_
    rw [C.apex_boundary y ⟨i, hi⟩]
    exact (missValue_push Φ φ (topEl p ρ) (short_top ρ) _).symm
  step := collapseAt
  step_missed j := missed_of_notSurjective (collapseAt_ne_succ j)
  step_comp f j h := collapseAt_comp f j (by
    refine Eq.trans ?_ (h.trans (congrArg f.toOrderHom ?_))
    · exact congrArg f.toOrderHom (Fin.ext (show (j : ℕ) + 1 = 0 + j + 1 by omega))
    · exact Fin.ext (show 0 + (j : ℕ) = j by omega))
  val_fixed j h := by
    rw [C.apex_fixed h]
    exact (missValue_push Φ φ (topEl p ρ) (short_top ρ) _).symm

/-- A simplex over a simplex with a cell as a simplex with a value. -/
noncomputable def NewSimplex.join {ρ : X _⦋n⦌} (hρ : ¬ P (firstVertex ρ)) (C : Cell Φ ρ)
    {a : SimplexCategory} (κ : (overSimplex P ρ : SSet.{u}).obj (op a))
    (φ : lastObj p ρ ⟶ c) : NewSimplex Φ c where
  dim := joinObj n a
  start := right 0
  start_add := show a.len + 1 + 0 + n = a.len + n + 1 by omega
  elem := (overMap p φ).app _ (joinEl p P ρ κ)
  short := short_join κ
  start_notMem := by
    refine fun h ↦ hρ ((congrArg P ?_).mp h)
    exact (map_vertexMap (rightIncl n a) κ.1 0).symm.trans
      (congrArg (X.map (vertexMap (0 : Fin (n + 1))).op) κ.2.1)
  val := (F.map φ).app _ (C.fill.app (op a) κ)
  map_missed y h := by
    obtain ⟨i, hi, hne⟩ := h
    have h' : MissesRight y := by
      obtain ⟨l, rfl⟩ | ⟨l, rfl⟩ := exists_left_or_right (m := a.len) (n := n) i
      · exact absurd hi (show ¬ (a.len + n + 1 ≤ (l : ℕ) + n) by omega)
      · exact ⟨l, hne⟩
    refine (NatTrans.naturality_apply (F.map φ) y.op _).symm.trans ?_
    refine (congrArg ((F.map φ).app _) (C.fill_boundary κ y h')).trans ?_
    exact (missValue_push Φ φ (joinEl p P ρ κ) (short_join κ) _).symm
  step j := rightMap (collapseAt j) a
  step_missed j := missed_of_missesRight (missesRight_rightMap j)
  step_comp {b} f j h := hom_ext fun z ↦ by
    show f.toOrderHom (rightFun (collapseAt j) z) = f.toOrderHom z
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.len) (n := n) z
    · rw [rightFun_left]
    · rw [rightFun_right]
      by_cases hi : i = j.succ
      · rw [hi, collapseAt_succ]
        refine Eq.trans ?_ (h.symm.trans (congrArg f.toOrderHom ?_))
        · exact congrArg f.toOrderHom
            (Fin.ext (show a.len + 1 + (j : ℕ) = a.len + 1 + 0 + j by omega))
        · exact Fin.ext (show a.len + 1 + 0 + (j : ℕ) + 1 = a.len + 1 + (j + 1) by omega)
      · rw [collapseAt_of_ne hi]
  val_fixed j h := by
    refine (congrArg ((F.map φ).app _) (C.fill_fixed κ h)).trans ?_
    exact (missValue_push Φ φ (joinEl p P ρ κ) (short_join κ) _).symm

variable (C : ∀ ρ : X _⦋n⦌, ¬ P (firstVertex ρ) → Cell Φ ρ)

/-- The simplices with values given by cells. -/
inductive NewSimplex.IsCellValue : NewSimplex Φ c → Prop
  /-- A simplex. -/
  | top (ρ : X _⦋n⦌) (hρ : ¬ P (firstVertex ρ)) (φ : lastObj p ρ ⟶ c) :
    IsCellValue (NewSimplex.top Φ hρ (C ρ hρ) φ)
  /-- A simplex over a simplex. -/
  | join (ρ : X _⦋n⦌) (hρ : ¬ P (firstVertex ρ)) {a : SimplexCategory}
    (κ : (overSimplex P ρ : SSet.{u}).obj (op a)) (φ : lastObj p ρ ⟶ c) :
    IsCellValue (NewSimplex.join Φ hρ (C ρ hρ) κ φ)

variable {Φ C}

namespace NewSimplex

variable (L : NewSimplex Φ c)

theorem not_mem_before {l : Fin (L.dim.len + 1)} (hl : l < L.start) :
    P (X.map (SimplexCategory.const ⦋0⦌ L.dim l).op (under L.elem)) :=
  L.short l (by
    rw [Fin.lt_def] at hl
    have := L.start_add
    show (l : ℕ) + (n + 1) ≤ L.dim.len
    omega)

variable {L} {b : SimplexCategory} (f : L.dim ⟶ b)

/-- Either a step of the suffix is repeated or the suffix goes injectively. -/
theorem exists_step_comp_or : (∃ j, L.step j ≫ f = f) ∨
    ∀ i i' : Fin (n + 1), i < i' →
      f.toOrderHom ⟨L.start + i, by have := L.start_add; omega⟩ <
        f.toOrderHom ⟨L.start + i', by have := L.start_add; omega⟩ := by
  by_cases h : ∃ j : Fin n, f.toOrderHom ⟨L.start + j + 1, by have := L.start_add; omega⟩ =
      f.toOrderHom ⟨L.start + j, by have := L.start_add; omega⟩
  · exact Or.inl (h.imp fun j hj ↦ L.step_comp f j hj)
  refine Or.inr fun i i' hii' ↦ ?_
  let u : Fin (n + 1) → Fin (b.len + 1) := fun i ↦
    f.toOrderHom ⟨L.start + i, by have := L.start_add; omega⟩
  have hu : StrictMono u := Fin.strictMono_iff_lt_succ.2 fun j ↦ by
    refine lt_of_le_of_ne (f.toOrderHom.monotone ?_) fun e ↦ h ⟨j, ?_⟩
    · rw [Fin.le_def]
      simp
    · exact e.symm
  exact hu hii'

end NewSimplex

open NewSimplex

/-- A map from a new simplex onto one with a short suffix repeats a step. -/
theorem NewSimplex.exists_step_comp_of_short {L : NewSimplex Φ c} {b : SimplexCategory}
    (f : L.dim ⟶ b) {x : (over p c : SSet.{u}).obj (op b)}
    (h : (over p c : SSet.{u}).map f.op x = L.elem) (hx : Short P n (under x)) :
    ∃ j, L.step j ≫ f = f := by
  refine (exists_step_comp_or f).resolve_right fun hinj ↦ L.start_notMem ?_
  have e : X.map f.op (under x) = under L.elem := congrArg under h
  rw [← e, ← X.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
  refine hx _ ?_
  show (f.toOrderHom L.start : ℕ) + n ≤ b.len
  have key : ∀ i : Fin (n + 1), (f.toOrderHom L.start : ℕ) + i ≤
      f.toOrderHom ⟨L.start + i, by have := L.start_add; omega⟩ := fun i ↦ by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have := Fin.lt_def.1 (hinj i.castSucc i.succ Fin.castSucc_lt_succ)
      simp only [Fin.val_castSucc, Fin.val_succ] at this ih ⊢
      omega
  have := key (Fin.last n)
  have := (f.toOrderHom ⟨L.start + (Fin.last n : ℕ), by have := L.start_add; simp; omega⟩).isLt
  simp only [Fin.val_last] at *
  omega

/-- A map between new simplices missing a vertex of the suffix repeats a step. -/
theorem NewSimplex.exists_step_comp_of_missed {L L' : NewSimplex Φ c} (f : L'.dim ⟶ L.dim)
    (h : (over p c : SSet.{u}).map f.op L.elem = L'.elem) (hf : Missed n f) :
    ∃ j, L'.step j ≫ f = f := by
  refine (exists_step_comp_or f).resolve_right fun hinj ↦ ?_
  obtain ⟨i, hi, hne⟩ := hf
  have hge : ∀ i' : Fin (n + 1), L.start ≤
      f.toOrderHom ⟨L'.start + i', by have := L'.start_add; omega⟩ := fun i' ↦ by
    refine le_trans ?_ (f.toOrderHom.monotone (show L'.start ≤ _ from
      Fin.le_def.2 (Nat.le_add_right _ _)))
    by_contra hlt
    refine L'.start_notMem ((congrArg P ?_).mp (L.not_mem_before (not_le.1 hlt)))
    rw [← show X.map f.op (under L.elem) = under L'.elem from congrArg under h,
      ← X.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
  let v : Fin (n + 1) → Fin (n + 1) := fun i' ↦
    ⟨(f.toOrderHom ⟨L'.start + i', by have := L'.start_add; omega⟩ : ℕ) - L.start, by
      have := L.start_add
      have := (f.toOrderHom ⟨L'.start + i', by have := L'.start_add; omega⟩).isLt
      omega⟩
  have hv : Function.Injective v := fun i₁ i₂ e ↦ by
    by_contra hne'
    have := congrArg Fin.val e
    have h₁ := Fin.le_def.1 (hge i₁)
    have h₂ := Fin.le_def.1 (hge i₂)
    simp only [v] at this
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have := Fin.lt_def.1 (hinj _ _ hlt); omega
    · have := Fin.lt_def.1 (hinj _ _ hlt); omega
  have hiL : (L.start : ℕ) ≤ i := by have := L.start_add; omega
  obtain ⟨i', hi'⟩ := (Finite.injective_iff_surjective.1 hv)
    ⟨(i : ℕ) - L.start, by have := L.start_add; have := i.isLt; omega⟩
  refine hne ⟨L'.start + i', by have := L'.start_add; omega⟩ (Fin.ext ?_)
  have := congrArg Fin.val hi'
  have := Fin.le_def.1 (hge i')
  simp only [v] at *
  omega

/-- A map between new simplices hitting the suffix maps it identically and the rest before it. -/
theorem NewSimplex.map_of_not_missed {L L' : NewSimplex Φ c} (f : L'.dim ⟶ L.dim)
    (h : (over p c : SSet.{u}).map f.op L.elem = L'.elem) (hf : ¬ Missed n f) :
    (∀ i : Fin (n + 1), (f.toOrderHom ⟨L'.start + i, by have := L'.start_add; omega⟩ : ℕ) =
        L.start + i) ∧ ∀ l, l < L'.start → f.toOrderHom l < L.start := by
  simp only [Missed, not_exists, not_and, not_forall, not_not] at hf
  have hP : ∀ l, X.map (SimplexCategory.const ⦋0⦌ L.dim (f.toOrderHom l)).op (under L.elem) =
      X.map (SimplexCategory.const ⦋0⦌ L'.dim l).op (under L'.elem) := fun l ↦ by
    rw [← show X.map f.op (under L.elem) = under L'.elem from congrArg under h,
      ← X.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
  have hlow : ∀ l, l < L'.start → f.toOrderHom l < L.start := fun l hl ↦ by
    by_contra hge
    obtain ⟨l₀, hl₀⟩ := hf L.start (le_of_eq L.start_add.symm)
    have hl₀' : L'.start ≤ l₀ := by
      by_contra hlt
      exact L.start_notMem ((congrArg P (by rw [← hl₀, hP])).mp
        (L'.not_mem_before (not_le.1 hlt)))
    have : f.toOrderHom l = L.start := le_antisymm
      (hl₀ ▸ f.toOrderHom.monotone (hl.le.trans hl₀')) (not_lt.1 hge)
    exact L.start_notMem ((congrArg P (by rw [← this, hP])).mp (L'.not_mem_before hl))
  refine ⟨?_, hlow⟩
  let g : Fin (n + 1) → Fin (L.dim.len + 1) := fun i ↦
    f.toOrderHom ⟨L'.start + i, by have := L'.start_add; omega⟩
  have hex : ∀ j : Fin (n + 1), ∃ i : Fin (n + 1), (g i : ℕ) = L.start + j := fun j ↦ by
    obtain ⟨l, hl⟩ := hf ⟨L.start + j, by have := L.start_add; omega⟩
      (by have := L.start_add; show L.dim.len ≤ L.start + j + n; omega)
    have : L'.start ≤ l := by
      by_contra hlt
      have := Fin.lt_def.1 (hlow l (not_le.1 hlt))
      rw [hl] at this
      simp at this
    rw [Fin.le_def] at this
    refine ⟨⟨(l : ℕ) - L'.start, by have := L'.start_add; have := l.isLt; omega⟩, ?_⟩
    refine (congrArg (fun z ↦ (f.toOrderHom z : ℕ)) (Fin.ext ?_)).trans (congrArg Fin.val hl)
    show (L'.start : ℕ) + ((l : ℕ) - L'.start) = l
    omega
  choose r hr using hex
  have hrs : StrictMono r := fun j j' hj ↦ by
    by_contra hle
    have := Fin.le_def.1 (f.toOrderHom.monotone (show
      (⟨L'.start + r j', by have := L'.start_add; omega⟩ : Fin (L'.dim.len + 1)) ≤
        ⟨L'.start + r j, by have := L'.start_add; omega⟩ from
      Fin.le_def.2 (Nat.add_le_add_left (Fin.le_def.1 (not_lt.1 hle)) _)))
    have h₁ := hr j
    have h₂ := hr j'
    simp only [g] at h₁ h₂
    rw [Fin.lt_def] at hj
    omega
  intro i
  have : r i = i := by
    have := congrFun ((hrs.range_inj strictMono_id).1
      ((Finite.injective_iff_surjective.1 hrs.injective).range_eq.trans Set.range_id.symm)) i
    exact this
  conv_lhs => rw [← this]
  exact hr i

/-- The values of cells at new simplices are compatible. -/
theorem NewSimplex.map_val {L L' : NewSimplex Φ c} (hL : IsCellValue Φ C L)
    (hL' : IsCellValue Φ C L') (f : L'.dim ⟶ L.dim)
    (h : (over p c : SSet.{u}).map f.op L.elem = L'.elem) :
    (F.obj c).map f.op L.val = L'.val := by
  by_cases hf : Missed n f
  · obtain ⟨j, hj⟩ := exists_step_comp_of_missed f h hf
    have hfix : X.map (L'.step j).op (under L'.elem) = under L'.elem := by
      rw [← show X.map f.op (under L.elem) = under L'.elem from congrArg under h,
        ← X.map_comp_apply, ← op_comp, hj]
    rw [L.map_missed f hf, L'.val_fixed j hfix,
      missValue_map (hx' := L.short) f h (L'.step_missed j)
      (hf.comp _)]
    exact missValue_congr hj.symm _ _
  obtain ⟨hsuffix, hlow⟩ := map_of_not_missed f h hf
  cases hL with
  | top ρ hρ φ =>
    cases hL' with
    | top ρ' hρ' φ' =>
      obtain rfl : f = 𝟙 _ := hom_ext fun l ↦ by
        have := hsuffix l
        refine Fin.ext (Eq.trans ?_ (this.trans (Nat.zero_add _)))
        exact congrArg (fun z ↦ (f.toOrderHom z : ℕ)) (Fin.ext (Nat.zero_add _).symm)
      replace h : (overMap p φ).app _ (topEl p ρ) = (overMap p φ').app _ (topEl p ρ') :=
        ((over p c : SSet.{u}).map_id_apply _ _).symm.trans h
      obtain rfl : ρ = ρ' := congrArg under h
      obtain rfl : φ = φ' := overMap_topEl_injective h
      exact (F.obj c).map_id_apply _ _
    | join ρ' hρ' κ' φ' =>
      exact absurd (Fin.lt_def.1 (hlow (left 0) (Fin.lt_def.2 (by
        show (0 : ℕ) < _ + 1 + 0
        omega)))) (Nat.not_lt_zero _)
  | @join ρ hρ a κ φ =>
    cases hL' with
    | top ρ' hρ' φ' =>
      obtain rfl : f = rightIncl n a := hom_ext fun l ↦ by
        have := hsuffix l
        refine Fin.ext (Eq.trans ?_ (this.trans (show a.len + 1 + 0 + (l : ℕ) = a.len + 1 + l by
          omega)))
        exact congrArg (fun z ↦ (f.toOrderHom z : ℕ)) (Fin.ext (Nat.zero_add _).symm)
      have h' : (overMap p φ).app _ (topEl p ρ) = (overMap p φ').app _ (topEl p ρ') := by
        refine Eq.trans ?_ h
        rw [← rightIncl_joinEl ρ κ]
        exact NatTrans.naturality_apply (overMap p φ) _ _
      obtain rfl : ρ = ρ' := congrArg under h'
      obtain rfl : φ = φ' := overMap_topEl_injective h'
      exact (NatTrans.naturality_apply (F.map φ) _ _).symm.trans
        (congrArg ((F.map φ).app _) ((C ρ hρ).fill_right κ))
    | @join ρ' hρ' a' κ' φ' =>
      have hl : ∀ l : Fin (a'.len + 1), (f.toOrderHom (left l) : ℕ) < a.len + 1 := fun l ↦
        Fin.lt_def.1 (hlow (left l) (Fin.lt_def.2 (show (l : ℕ) < a'.len + 1 + 0 by omega)))
      obtain ⟨f₀, rfl⟩ : ∃ f₀ : a' ⟶ a, f = joinMap n f₀ := ⟨SimplexCategory.Hom.mk
        ⟨fun l ↦ ⟨f.toOrderHom (left l), hl l⟩, fun _ _ hll' ↦
          Fin.le_def.2 (Fin.le_def.1 (f.toOrderHom.monotone (left_le_left hll')))⟩,
        hom_ext fun z ↦ by
        show f.toOrderHom z = joinFun _ z
        obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a'.len) (n := n) z
        · rw [joinFun_left]
          rfl
        · rw [joinFun_right]
          refine Fin.ext (Eq.trans ?_ ((hsuffix i).trans
            (show a.len + 1 + 0 + (i : ℕ) = a.len + 1 + i by omega)))
          exact congrArg (fun z ↦ (f.toOrderHom z : ℕ))
            (Fin.ext (show a'.len + 1 + (i : ℕ) = a'.len + 1 + 0 + i by omega))⟩
      have h' : (overMap p φ).app _ (topEl p ρ) = (overMap p φ').app _ (topEl p ρ') := by
        rw [← rightIncl_joinEl ρ κ, ← rightIncl_joinEl ρ' κ',
          NatTrans.naturality_apply (overMap p φ), NatTrans.naturality_apply (overMap p φ')]
        refine Eq.trans ?_ (congrArg _ h)
        exact (congrArg (fun θ : ⦋n⦌ ⟶ joinObj n a ↦ (over p c : SSet.{u}).map θ.op
          ((overMap p φ).app _ (joinEl p P ρ κ))) (rightIncl_comp f₀)).symm.trans
            (map_op_map_op (rightIncl n a') (joinMap n f₀) _).symm
      obtain rfl : ρ = ρ' := congrArg under h'
      obtain rfl : φ = φ' := overMap_topEl_injective h'
      obtain rfl : κ' = (overSimplex P ρ : SSet.{u}).map f₀.op κ :=
        Subtype.ext (congrArg under h).symm
      refine (NatTrans.naturality_apply (F.map φ) _ _).symm.trans (congrArg ((F.map φ).app _) ?_)
      exact (NatTrans.naturality_apply (C ρ hρ).fill f₀.op κ).symm

end Canon.RelativeExtension
