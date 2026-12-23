import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.ActiveInert

/-!
# Bar indices of the cells of a map

An active cellular map under `ψ` restricts over each cell `c` of the source of `ψ` to an object
of the bar index of `cellMap c ≫ ψ`. This projection is final: a map under the cell extends by
the intervals before and after it to the largest map under `ψ` restricting to it.
-/

open CategoryTheory Opposite Simplicial Limits

namespace Canon.MultiSimplex

variable {n : ℕ} {k : MultiSimplex n} (d : (Over k)ᵒᵖ) (c : Cell d.unop.left)

/-- The restriction of an active cellular map under `d` over a cell. -/
noncomputable def cellProjectionObj (X : (activeUnder d).FullSubcategory) :
    BarIndex (cellMap c ≫ d.unop.hom) :=
  ⟨⟨Over.mk (spanIncl (cellMap c ≫ X.obj.hom.unop.left) ≫ X.obj.left.unop.obj.hom)⟩,
    isCellular_comp (isInert_spanIncl _) X.obj.left.unop.property,
    (congrArg (· ≫ spanIncl (cellMap c ≫ X.obj.hom.unop.left) ≫ X.obj.left.unop.obj.hom)
        (eq_endsMap (isActive_toSpan (cellMap c ≫ X.obj.hom.unop.left))).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ X.obj.left.unop.obj.hom) (toSpan_comp _)).trans
          ((Category.assoc _ _ _).trans (congrArg (cellMap c ≫ ·) (Over.w X.obj.hom.unop)))))⟩

theorem exists_cellProjectionMap {X Y : (activeUnder d).FullSubcategory} (f : X ⟶ Y) :
    ∃ u : span (cellMap c ≫ Y.obj.hom.unop.left) ⟶ span (cellMap c ≫ X.obj.hom.unop.left),
      u ≫ spanIncl (cellMap c ≫ X.obj.hom.unop.left) =
          spanIncl (cellMap c ≫ Y.obj.hom.unop.left) ≫ f.hom.left.unop.hom.left ∧ IsActive u := by
  let hX := cellMap c ≫ X.obj.hom.unop.left
  let hY := cellMap c ≫ Y.obj.hom.unop.left
  have w : toSpan hY ≫ spanIncl hY ≫ f.hom.left.unop.hom.left = hX := by
    rw [← Category.assoc, toSpan_comp, Category.assoc]
    exact congrArg (cellMap c ≫ ·) (congrArg (fun g ↦ g.unop.left) (CostructuredArrow.w f.hom))
  have he := fun i ↦ (isActive_toSpan hY).comp_apply_ends
    (spanIncl hY ≫ f.hom.left.unop.hom.left) i
  rw [w] at he
  obtain ⟨u, hu⟩ := exists_comp_spanIncl hX (spanIncl hY ≫ f.hom.left.unop.hom.left)
    (fun i ↦ (he i).1.ge) fun i ↦ (he i).2.le
  refine ⟨u, hu, (isActive_toSpan hY).of_comp ?_⟩
  rw [comp_spanIncl_cancel (u := toSpan hY ≫ u) (u' := toSpan hX)
    (by rw [Category.assoc, hu, w, toSpan_comp])]
  exact isActive_toSpan hX

/-- The projection to the bar index of a cell. -/
noncomputable def cellProjection :
    (activeUnder d).FullSubcategory ⥤ (BarIndex (cellMap c ≫ d.unop.hom))ᵒᵖ where
  obj X := op (cellProjectionObj d c X)
  map {X Y} f :=
    let q : cellProjectionObj d c Y ⟶ cellProjectionObj d c X :=
      ObjectProperty.homMk ⟨Over.homMk (exists_cellProjectionMap d c f).choose
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ X.obj.left.unop.obj.hom)
              (exists_cellProjectionMap d c f).choose_spec.1).trans
            ((Category.assoc _ _ _).trans (congrArg (spanIncl _ ≫ ·)
              (Over.w f.hom.left.unop.hom))))),
        (exists_cellProjectionMap d c f).choose_spec.2⟩
    q.op
  map_id X := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext
    (Over.OverMorphism.ext (comp_spanIncl_cancel
      ((exists_cellProjectionMap d c (𝟙 X)).choose_spec.1.trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))))))
  map_comp {X Y Z} f g := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
    (InducedWideCategory.Hom.ext (Over.OverMorphism.ext (comp_spanIncl_cancel (by
      exact (exists_cellProjectionMap d c (f ≫ g)).choose_spec.1.trans
        ((Category.assoc _ _ _).trans
          ((congrArg ((exists_cellProjectionMap d c g).choose ≫ ·)
              (exists_cellProjectionMap d c f).choose_spec.1).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ f.hom.left.unop.hom.left)
                  (exists_cellProjectionMap d c g).choose_spec.1).trans
                (Category.assoc _ _ _))))).symm)))))

/-- The `t`-th vertex of the interval from `ψ₀` to `ψ₀ + A`, followed by the values `γ` of a chain
of length `N` and then by the interval from `ψ₁` on. -/
def gluedValue (ψ₀ ψ₁ A N : ℕ) (γ : ℕ → ℕ) (t : ℕ) : ℕ :=
  if t ≤ A then ψ₀ + t else if t ≤ A + N then γ (t - A) else ψ₁ + (t - A - N)

theorem gluedValue_le {ψ₀ ψ₁ A N t u : ℕ} {γ : ℕ → ℕ} (h₀ : ψ₀ + A ≤ u) (hγ : γ (t - A) ≤ u)
    (h₁ : ψ₁ + (t - A - N) ≤ u) : gluedValue ψ₀ ψ₁ A N γ t ≤ u := by
  unfold gluedValue
  split_ifs <;> omega

variable {d c}

section Glue

variable (γ : BarIndex (cellMap c ≫ d.unop.hom))

/-- The values of `d` in the `i`-th direction, as natural numbers. -/
def value (d : (Over k)ᵒᵖ) (i : Fin n) (q : Fin ((d.unop.left i).len + 1)) : ℕ :=
  ((d.unop.hom i).toOrderHom q : ℕ)

/-- The lengths of the parts before and after the cell. -/
def beforeLen (d : (Over k)ᵒᵖ) (c : Cell d.unop.left) (i : Fin n) : ℕ :=
  value d i (c i).castSucc - value d i 0

/-- The length of the part after the cell. -/
def afterLen (d : (Over k)ᵒᵖ) (c : Cell d.unop.left) (i : Fin n) : ℕ :=
  value d i (Fin.last _) - value d i (c i).succ

theorem value_mono (i : Fin n) {q q' : Fin ((d.unop.left i).len + 1)} (h : q ≤ q') :
    value d i q ≤ value d i q' :=
  Fin.le_def.1 ((d.unop.hom i).toOrderHom.monotone h)

theorem gamma_ends (i : Fin n) :
    ((γ.obj.obj.hom i).toOrderHom 0 : ℕ) = value d i (c i).castSucc ∧
      ((γ.obj.obj.hom i).toOrderHom (Fin.last _) : ℕ) = value d i (c i).succ :=
  ⟨congrArg (fun f : one n ⟶ k ↦ ((f i).toOrderHom 0 : ℕ)) γ.property.2,
    congrArg (fun f : one n ⟶ k ↦ ((f i).toOrderHom 1 : ℕ)) γ.property.2⟩

/-- The glued chain: before the cell, `γ`, after the cell. -/
noncomputable def glue : MultiSimplex n :=
  fun i ↦ ⦋beforeLen d c i + (γ.obj.obj.left i).len + afterLen d c i⦌

/-- The values of `γ` in the `i`-th direction, extended by the last one. -/
def chainValue (i : Fin n) (t : ℕ) : ℕ :=
  ((γ.obj.obj.hom i).toOrderHom ⟨min t (γ.obj.obj.left i).len, by omega⟩ : ℕ)

theorem chainValue_mem (i : Fin n) (t : ℕ) :
    value d i (c i).castSucc ≤ chainValue γ i t ∧ chainValue γ i t ≤ value d i (c i).succ := by
  obtain ⟨h₀, h₁⟩ := gamma_ends γ i
  exact ⟨h₀.ge.trans (Fin.le_def.1 ((γ.obj.obj.hom i).toOrderHom.monotone (Fin.zero_le _))),
    (Fin.le_def.1 ((γ.obj.obj.hom i).toOrderHom.monotone (Fin.le_last _))).trans h₁.le⟩

theorem chainValue_succ_le (i : Fin n) (t : ℕ) :
    chainValue γ i t ≤ chainValue γ i (t + 1) ∧ chainValue γ i (t + 1) ≤ chainValue γ i t + 1 := by
  refine ⟨Fin.le_def.1 ((γ.obj.obj.hom i).toOrderHom.monotone (Fin.mk_le_mk.2 (by omega))), ?_⟩
  by_cases h : t < (γ.obj.obj.left i).len
  · have := γ.property.1 i ⟨t, h⟩
    simp only [chainValue]
    rwa [show (⟨min (t + 1) (γ.obj.obj.left i).len, by omega⟩ :
        Fin ((γ.obj.obj.left i).len + 1)) = (⟨t, h⟩ : Fin (γ.obj.obj.left i).len).succ from
        Fin.ext (Nat.min_eq_left h),
      show (⟨min t (γ.obj.obj.left i).len, by omega⟩ : Fin ((γ.obj.obj.left i).len + 1)) =
        (⟨t, h⟩ : Fin (γ.obj.obj.left i).len).castSucc from Fin.ext (Nat.min_eq_left h.le)]
  · refine le_of_eq_of_le (congrArg (fun z ↦ ((γ.obj.obj.hom i).toOrderHom z : ℕ))
      (Fin.ext ?_)) (Nat.le_succ _)
    show min (t + 1) _ = min t _
    omega

/-- The glued map into `k`. -/
noncomputable def glueMap : glue γ ⟶ k := fun i ↦ SimplexCategory.Hom.mk
  ⟨fun t ↦ ⟨gluedValue (value d i 0) (value d i (c i).succ) (beforeLen d c i)
      (γ.obj.obj.left i).len (chainValue γ i) t, by
    have := chainValue_mem γ i ((t : ℕ) - beforeLen d c i)
    have := value_mono (d := d) i (Fin.zero_le (c i).castSucc)
    have := value_mono (d := d) i (Fin.le_last (c i).succ)
    have := value_mono (d := d) i (Fin.castSucc_le_succ (c i))
    have hlast : value d i (Fin.last _) < (k i).len + 1 :=
      ((d.unop.hom i).toOrderHom (Fin.last _)).isLt
    have hA : beforeLen d c i = value d i (c i).castSucc - value d i 0 := rfl
    have hB : afterLen d c i = value d i (Fin.last _) - value d i (c i).succ := rfl
    have : (t : ℕ) < beforeLen d c i + (γ.obj.obj.left i).len + afterLen d c i + 1 := t.isLt
    exact (gluedValue_le (u := value d i (Fin.last _)) (by omega) (by omega) (by omega)).trans_lt
      hlast⟩, by
    refine Fin.monotone_iff_le_succ.2 fun t ↦ ?_
    show gluedValue _ _ _ _ _ (t : ℕ) ≤ gluedValue _ _ _ _ _ ((t : ℕ) + 1)
    have h₁ := chainValue_mem γ i ((t : ℕ) - beforeLen d c i)
    have h₂ := chainValue_succ_le γ i ((t : ℕ) - beforeLen d c i)
    have h₃ := chainValue_mem γ i ((t : ℕ) + 1 - beforeLen d c i)
    have := value_mono (d := d) i (Fin.zero_le (c i).castSucc)
    simp only [gluedValue]
    by_cases hA : (t : ℕ) < beforeLen d c i
    · rw [if_pos hA.le, if_pos (show (t : ℕ) + 1 ≤ _ from hA)]; omega
    · rw [show (t : ℕ) + 1 - beforeLen d c i = (t : ℕ) - beforeLen d c i + 1 by omega] at *
      split_ifs <;> simp only [beforeLen] at * <;> omega⟩

theorem gluedValue_before (i : Fin n) {t : ℕ} (h : t ≤ beforeLen d c i) :
    gluedValue (value d i 0) (value d i (c i).succ) (beforeLen d c i) (γ.obj.obj.left i).len
      (chainValue γ i) t = value d i 0 + t :=
  if_pos h

theorem gluedValue_middle (i : Fin n) {t : ℕ} (h : t ≤ (γ.obj.obj.left i).len) :
    gluedValue (value d i 0) (value d i (c i).succ) (beforeLen d c i) (γ.obj.obj.left i).len
      (chainValue γ i) (beforeLen d c i + t) = chainValue γ i t := by
  have := value_mono (d := d) i (Fin.zero_le (c i).castSucc)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [Nat.add_zero (beforeLen d c i), gluedValue_before γ i le_rfl]
    refine Eq.trans ?_ (((congrArg (fun z ↦ ((γ.obj.obj.hom i).toOrderHom z : ℕ))
      (Fin.ext (Nat.zero_min _) : (⟨min 0 _, _⟩ : Fin _) = 0))).trans (gamma_ends γ i).1).symm
    simp only [beforeLen]
    omega
  · rw [gluedValue, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem gluedValue_after (i : Fin n) (t : ℕ) :
    gluedValue (value d i 0) (value d i (c i).succ) (beforeLen d c i) (γ.obj.obj.left i).len
      (chainValue γ i) (beforeLen d c i + (γ.obj.obj.left i).len + t) =
        value d i (c i).succ + t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [Nat.add_zero (beforeLen d c i + _), gluedValue_middle γ i le_rfl,
      Nat.add_zero (value d i (c i).succ)]
    exact (congrArg (fun z ↦ ((γ.obj.obj.hom i).toOrderHom z : ℕ))
      (Fin.ext (Nat.min_self _) : (⟨min _ _, _⟩ : Fin _) = Fin.last _)).trans (gamma_ends γ i).2
  · rw [gluedValue, if_neg (by omega), if_neg (by omega)]
    omega

theorem isCellular_glueMap : IsCellular (glueMap γ) := fun i t ↦ by
  show gluedValue _ _ _ _ _ ((t : ℕ) + 1) ≤ gluedValue _ _ _ _ _ (t : ℕ) + 1
  by_cases hA : (t : ℕ) < beforeLen d c i
  · rw [gluedValue_before γ i hA, gluedValue_before γ i hA.le]
    exact le_rfl
  by_cases hN : (t : ℕ) < beforeLen d c i + (γ.obj.obj.left i).len
  · have e₁ := gluedValue_middle γ i (t := (t : ℕ) - beforeLen d c i) (by omega)
    have e₂ := gluedValue_middle γ i (t := (t : ℕ) - beforeLen d c i + 1) (by omega)
    rw [Nat.add_sub_cancel' (by omega)] at e₁
    rw [show beforeLen d c i + ((t : ℕ) - beforeLen d c i + 1) = t + 1 by omega] at e₂
    rw [e₁, e₂]
    exact (chainValue_succ_le γ i _).2
  · have e₁ := gluedValue_after γ i ((t : ℕ) - (beforeLen d c i + (γ.obj.obj.left i).len))
    have e₂ := gluedValue_after γ i ((t : ℕ) - (beforeLen d c i + (γ.obj.obj.left i).len) + 1)
    rw [Nat.add_sub_cancel' (by omega)] at e₁
    rw [show beforeLen d c i + (γ.obj.obj.left i).len +
      ((t : ℕ) - (beforeLen d c i + (γ.obj.obj.left i).len) + 1) = t + 1 by omega] at e₂
    rw [e₁, e₂]
    omega

/-- The active map of the source of `d` onto the glued chain. -/
noncomputable def glueUnit : d.unop.left ⟶ glue γ := fun i ↦ SimplexCategory.Hom.mk
  ⟨fun q ↦ ⟨if (q : ℕ) ≤ (c i : ℕ) then value d i q - value d i 0
      else beforeLen d c i + (γ.obj.obj.left i).len + (value d i q - value d i (c i).succ), by
    show _ < beforeLen d c i + (γ.obj.obj.left i).len + afterLen d c i + 1
    have := value_mono (d := d) i (Fin.le_last q)
    simp only [beforeLen, afterLen]
    split_ifs with h
    · have := value_mono (d := d) i (Fin.le_def.2 h : q ≤ (c i).castSucc)
      omega
    · omega⟩, fun q q' h ↦ by
    have := value_mono (d := d) i h
    rw [Fin.le_def] at h
    show (if (q : ℕ) ≤ (c i : ℕ) then value d i q - value d i 0
        else beforeLen d c i + (γ.obj.obj.left i).len + (value d i q - value d i (c i).succ)) ≤
      if (q' : ℕ) ≤ (c i : ℕ) then value d i q' - value d i 0
        else beforeLen d c i + (γ.obj.obj.left i).len + (value d i q' - value d i (c i).succ)
    simp only [beforeLen]
    split_ifs with h₁ h₂ h₂
    · omega
    · have := value_mono (d := d) i (Fin.le_def.2 h₁ : q ≤ (c i).castSucc)
      omega
    · omega
    · omega⟩

theorem glueUnit_comp : glueUnit γ ≫ glueMap γ = d.unop.hom :=
  funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ Fin.ext (by
    show gluedValue _ _ _ _ _ (if (q : ℕ) ≤ (c i : ℕ) then value d i q - value d i 0
      else _) = value d i q
    have := value_mono (d := d) i (Fin.zero_le q)
    split_ifs with h
    · have := value_mono (d := d) i (Fin.le_def.2 h : q ≤ (c i).castSucc)
      rw [gluedValue_before γ i (by simp only [beforeLen]; omega)]
      omega
    · have := value_mono (d := d) i (Fin.le_def.2 (show (c i : ℕ) + 1 ≤ q by omega) :
        (c i).succ ≤ q)
      rw [gluedValue_after]
      omega)))

theorem isActive_glueUnit : IsActive (glueUnit γ) := fun i ↦ by
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩
  · show (if ((0 : Fin ((d.unop.left i).len + 1)) : ℕ) ≤ (c i : ℕ) then
      value d i 0 - value d i 0 else beforeLen d c i + (γ.obj.obj.left i).len +
        (value d i 0 - value d i (c i).succ)) = 0
    rw [if_pos (by simp), Nat.sub_self]
  · show (if ((Fin.last (d.unop.left i).len) : ℕ) ≤ (c i : ℕ) then
      value d i (Fin.last _) - value d i 0 else
      beforeLen d c i + (γ.obj.obj.left i).len + afterLen d c i) = _
    rw [if_neg (by simp only [Fin.val_last]; have := (c i).isLt; omega)]
    rfl

theorem glueUnit_cell (i : Fin n) :
    ((glueUnit γ i).toOrderHom (c i).castSucc : ℕ) = beforeLen d c i ∧
      ((glueUnit γ i).toOrderHom (c i).succ : ℕ) =
        beforeLen d c i + (γ.obj.obj.left i).len := by
  constructor
  · show (if ((c i).castSucc : ℕ) ≤ (c i : ℕ) then beforeLen d c i else beforeLen d c i +
      (γ.obj.obj.left i).len +
      (value d i (c i).castSucc - value d i (c i).succ)) = _
    rw [if_pos (by simp)]
  · show (if ((c i).succ : ℕ) ≤ (c i : ℕ) then value d i (c i).succ - value d i 0 else beforeLen d c
      i + (γ.obj.obj.left i).len +
      (value d i (c i).succ - value d i (c i).succ)) = _
    rw [if_neg (by simp), Nat.sub_self, Nat.add_zero]

/-- The cellular map under `d` glued from `γ`. -/
noncomputable def glueObj : (activeUnder d).FullSubcategory :=
  ⟨CostructuredArrow.mk (Y := op (⟨Over.mk (glueMap γ), isCellular_glueMap γ⟩ :
      (cellularOver k).FullSubcategory))
    (Over.homMk (glueUnit γ) (glueUnit_comp γ) : d.unop ⟶ Over.mk (glueMap γ)).op,
    isActive_glueUnit γ⟩

theorem exists_glueRetract : ∃ s : (cellProjectionObj d c (glueObj γ)) ⟶ γ,
    ∀ i t, ((s.hom.1.left i).toOrderHom t : ℕ) = (t : ℕ) := by
  have hlen : ∀ i, (span (cellMap c ≫ glueUnit γ) i).len = (γ.obj.obj.left i).len := fun i ↦ by
    show ((glueUnit γ i).toOrderHom (c i).succ : ℕ) - (glueUnit γ i).toOrderHom (c i).castSucc = _
    obtain ⟨h₀, h₁⟩ := glueUnit_cell γ i
    omega
  let u : span (cellMap c ≫ glueUnit γ) ⟶ γ.obj.obj.left := fun i ↦ SimplexCategory.Hom.mk
    ⟨fun t ↦ ⟨t, t.isLt.trans_eq (congrArg (· + 1) (hlen i))⟩, fun _ _ h ↦ Fin.mk_le_mk.2 h⟩
  have hu : u ≫ γ.obj.obj.hom = spanIncl (cellMap c ≫ glueUnit γ) ≫ glueMap γ :=
    funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ Fin.ext (by
      show ((γ.obj.obj.hom i).toOrderHom _ : ℕ) =
        gluedValue _ _ _ _ _ (((glueUnit γ i).toOrderHom (c i).castSucc : ℕ) + t)
      have ht : (t : ℕ) ≤ (γ.obj.obj.left i).len :=
        Nat.lt_succ_iff.1 (t.isLt.trans_eq (congrArg (· + 1) (hlen i)))
      rw [(glueUnit_cell γ i).1, gluedValue_middle γ i ht]
      exact congrArg (fun z ↦ ((γ.obj.obj.hom i).toOrderHom z : ℕ))
        (Fin.ext (Nat.min_eq_left ht).symm))))
  exact ⟨ObjectProperty.homMk ⟨Over.homMk u hu, fun i ↦ ⟨Fin.ext rfl, Fin.ext (hlen i)⟩⟩,
    fun i t ↦ rfl⟩

/-- Any map under `d` restricting to a refinement of `γ` refines the glued one, in one way. -/
theorem existsUnique_glueLift {X : (activeUnder d).FullSubcategory}
    (s : cellProjectionObj d c X ⟶ γ) :
    ∃! u : X.obj.left.unop.obj.left ⟶ glue γ, u ≫ glueMap γ = X.obj.left.unop.obj.hom ∧
      X.obj.hom.unop.left ≫ u = glueUnit γ ∧
      ∀ i t, ((u i).toOrderHom ((spanIncl (cellMap c ≫ X.obj.hom.unop.left) i).toOrderHom t) : ℕ) =
        beforeLen d c i + ((s.hom.1.left i).toOrderHom t : ℕ) := by
  let h := X.obj.hom.unop.left
  let ξ := X.obj.left.unop.obj.hom
  have hξ : ∀ i q, ((ξ i).toOrderHom ((h i).toOrderHom q) : ℕ) = value d i q := fun i q ↦
    congrArg (fun f : d.unop.left ⟶ k ↦ ((f i).toOrderHom q : ℕ)) (Over.w X.obj.hom.unop)
  let hp : Fin n → ℕ := fun i ↦ ((h i).toOrderHom (c i).castSucc : ℕ)
  let hq : Fin n → ℕ := fun i ↦ ((h i).toOrderHom (c i).succ : ℕ)
  have hpq : ∀ i, hp i ≤ hq i := fun i ↦
    Fin.le_def.1 ((h i).toOrderHom.monotone (Fin.castSucc_le_succ _))
  have hsl : ∀ i, (span (cellMap c ≫ h) i).len = hq i - hp i := fun i ↦ rfl
  have hse : ∀ i, ((s.hom.1.left i).toOrderHom 0 : ℕ) = 0 ∧
      ((s.hom.1.left i).toOrderHom (Fin.last _) : ℕ) = (γ.obj.obj.left i).len := fun i ↦
    ⟨congrArg Fin.val (s.hom.2 i).1, congrArg Fin.val (s.hom.2 i).2⟩
  have hsγ : ∀ i (t : Fin ((span (cellMap c ≫ h) i).len + 1))
      (z : Fin ((X.obj.left.unop.obj.left i).len + 1)), (z : ℕ) = hp i + t →
      ((ξ i).toOrderHom z : ℕ) = chainValue γ i ((s.hom.1.left i).toOrderHom t) := fun i t z hz ↦ by
    refine Eq.trans ?_ (((congrArg (fun f : span (cellMap c ≫ h) ⟶ k ↦
      ((f i).toOrderHom t : ℕ)) (Over.w s.hom.1)).symm).trans
        (congrArg (fun z ↦ ((γ.obj.obj.hom i).toOrderHom z : ℕ))
          (Fin.ext (Nat.min_eq_left (Fin.is_le _)).symm)))
    exact congrArg (fun z ↦ ((ξ i).toOrderHom z : ℕ)) (Fin.ext hz)
  let S : Fin n → ℕ → ℕ := fun i t ↦ ((s.hom.1.left i).toOrderHom
    ⟨min t (hq i - hp i), Nat.lt_succ_iff.2 (min_le_right _ _)⟩ : ℕ)
  have hS : ∀ i t, S i t ≤ (γ.obj.obj.left i).len := fun i t ↦ Fin.is_le _
  let V : ∀ i, Fin ((X.obj.left.unop.obj.left i).len + 1) → ℕ := fun i t ↦
    if (t : ℕ) ≤ hp i then ((ξ i).toOrderHom t : ℕ) - value d i 0
    else if (t : ℕ) ≤ hq i then beforeLen d c i + S i (t - hp i)
    else beforeLen d c i + (γ.obj.obj.left i).len +
      (((ξ i).toOrderHom t : ℕ) - value d i (c i).succ)
  have hb : ∀ i (t : Fin ((X.obj.left.unop.obj.left i).len + 1)), (t : ℕ) ≤ hp i →
      ((ξ i).toOrderHom t : ℕ) ≤ value d i (c i).castSucc := fun i t ht ↦
    (Fin.le_def.1 ((ξ i).toOrderHom.monotone
      (Fin.le_def.2 ht : t ≤ (h i).toOrderHom (c i).castSucc))).trans (hξ i _).le
  have ha : ∀ i (t : Fin ((X.obj.left.unop.obj.left i).len + 1)), hq i ≤ (t : ℕ) →
      value d i (c i).succ ≤ ((ξ i).toOrderHom t : ℕ) := fun i t ht ↦
    (hξ i _).ge.trans (Fin.le_def.1 ((ξ i).toOrderHom.monotone
      (Fin.le_def.2 ht : (h i).toOrderHom (c i).succ ≤ t)))
  have hfirst : ∀ i t, value d i 0 ≤ ((ξ i).toOrderHom t : ℕ) := fun i t ↦ by
    have := Fin.le_def.1 ((ξ i).toOrderHom.monotone (Fin.zero_le t))
    rwa [show (0 : Fin ((X.obj.left.unop.obj.left i).len + 1)) = (h i).toOrderHom 0 from
      (X.property i).1.symm, hξ] at this
  have hlast : ∀ i t, ((ξ i).toOrderHom t : ℕ) ≤ value d i (Fin.last _) := fun i t ↦ by
    have := Fin.le_def.1 ((ξ i).toOrderHom.monotone (Fin.le_last t))
    rwa [show Fin.last (X.obj.left.unop.obj.left i).len = (h i).toOrderHom (Fin.last _) from
      (X.property i).2.symm, hξ] at this
  let u : X.obj.left.unop.obj.left ⟶ glue γ := fun i ↦ SimplexCategory.Hom.mk
    ⟨fun t ↦ ⟨V i t, by
      show V i t < beforeLen d c i + (γ.obj.obj.left i).len + afterLen d c i + 1
      have := hS i ((t : ℕ) - hp i)
      have := hfirst i t
      have := hlast i t
      simp only [V]
      split_ifs with h₁ h₂
      · have := hb i t h₁; simp only [beforeLen]; omega
      · omega
      · simp only [afterLen]; omega⟩, fun t t' htt ↦ by
      show V i t ≤ V i t'
      have := Fin.le_def.1 ((ξ i).toOrderHom.monotone htt)
      rw [Fin.le_def] at htt
      have := hS i ((t : ℕ) - hp i)
      have hSS : S i (t - hp i) ≤ S i (t' - hp i) :=
        Fin.le_def.1 ((s.hom.1.left i).toOrderHom.monotone (Fin.mk_le_mk.2 (by omega)))
      have := hpq i
      simp only [V]
      by_cases h₁ : (t : ℕ) ≤ hp i
      · have := hb i t h₁
        have := value_mono (d := d) i (Fin.zero_le (c i).castSucc)
        rw [if_pos h₁]
        simp only [beforeLen] at *
        split_ifs <;> omega
      · rw [if_neg h₁, if_neg (show ¬ (t' : ℕ) ≤ hp i by omega)]
        split_ifs <;> omega⟩
  have hu_mid : ∀ i (t : Fin ((span (cellMap c ≫ h) i).len + 1)),
      V i ((spanIncl (cellMap c ≫ h) i).toOrderHom t) =
        beforeLen d c i + ((s.hom.1.left i).toOrderHom t : ℕ) := fun i t ↦ by
    have htl : (t : ℕ) ≤ hq i - hp i := Fin.is_le t
    have := hpq i
    show (if hp i + (t : ℕ) ≤ hp i then _ else if hp i + (t : ℕ) ≤ hq i then _ else _) = _
    by_cases h₀ : (t : ℕ) = 0
    · rw [if_pos (by omega)]
      rw [show t = 0 from Fin.ext h₀]
      refine Eq.trans ?_ (congrArg (beforeLen d c i + ·) (hse i).1).symm
      show ((ξ i).toOrderHom _ : ℕ) - value d i 0 = _
      rw [show (spanIncl (cellMap c ≫ h) i).toOrderHom 0 = (h i).toOrderHom (c i).castSucc from
        Fin.ext (Nat.add_zero _), hξ]
      rfl
    · rw [if_neg (by omega), if_pos (by omega)]
      refine congrArg (beforeLen d c i + ·) (congrArg (fun z ↦
        ((s.hom.1.left i).toOrderHom z : ℕ)) (Fin.ext ?_))
      show min (hp i + (t : ℕ) - hp i) _ = _
      omega
  refine ⟨u, ⟨?_, ?_, hu_mid⟩, fun v ⟨hv₁, hv₂, hv₃⟩ ↦ ?_⟩
  · refine funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ Fin.ext ?_))
    show gluedValue _ _ _ _ _ (V i t) = ((ξ i).toOrderHom t : ℕ)
    have := hfirst i t
    simp only [V]
    split_ifs with h₁ h₂
    · have := hb i t h₁
      rw [gluedValue_before γ i (by simp only [beforeLen]; omega)]
      omega
    · rw [gluedValue_middle γ i (hS i _)]
      refine (hsγ i ⟨_, _⟩ t ?_).symm
      show (t : ℕ) = hp i + min ((t : ℕ) - hp i) (hq i - hp i)
      omega
    · have := ha i t (by omega)
      rw [gluedValue_after]
      omega
  · refine funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ Fin.ext ?_))
    show V i ((h i).toOrderHom q) = if (q : ℕ) ≤ (c i : ℕ) then _ else _
    by_cases hq' : (q : ℕ) ≤ (c i : ℕ)
    · rw [if_pos hq']
      show (if _ then _ else _) = _
      rw [if_pos (Fin.le_def.1 ((h i).toOrderHom.monotone
        (Fin.le_def.2 hq' : q ≤ (c i).castSucc))), hξ]
    · rw [if_neg hq']
      have hge : hq i ≤ ((h i).toOrderHom q : ℕ) := Fin.le_def.1 ((h i).toOrderHom.monotone
        (Fin.le_def.2 (show (c i : ℕ) + 1 ≤ q by omega) : (c i).succ ≤ q))
      have hγ₁ := (gamma_ends γ i).2
      have := hpq i
      show (if _ then _ else _) = _
      rcases Nat.lt_or_ge (hq i) ((h i).toOrderHom q : ℕ) with hlt | hle
      · rw [if_neg (by omega), if_neg (by omega), hξ]
      · have he : ((h i).toOrderHom q : ℕ) = hq i := le_antisymm hle hge
        have hv : value d i q = value d i (c i).succ := by
          exact (hξ i q).symm.trans
            ((congrArg (fun z ↦ ((ξ i).toOrderHom z : ℕ)) (Fin.ext he)).trans (hξ i _))
        rw [hξ i q, hv, Nat.sub_self, Nat.add_zero (beforeLen d c i + (γ.obj.obj.left i).len)]
        split_ifs with h₁
        · have hN : (γ.obj.obj.left i).len = 0 := (hse i).2.symm.trans
            ((congrArg (fun z ↦ ((s.hom.1.left i).toOrderHom z : ℕ))
              (Fin.ext (show hq i - hp i = 0 by omega))).trans (hse i).1)
          have hc : value d i (c i).succ = value d i (c i).castSucc := (hξ i _).symm.trans
            ((congrArg (fun z ↦ ((ξ i).toOrderHom z : ℕ))
              (Fin.ext (show hq i = hp i by omega))).trans (hξ i _))
          exact (congrArg (· - value d i 0) hc).trans
            ((congrArg (beforeLen d c i + ·) hN).trans (Nat.add_zero _)).symm
        · refine congrArg (beforeLen d c i + ·) (Eq.trans ?_ (hse i).2)
          exact congrArg (fun z ↦ ((s.hom.1.left i).toOrderHom z : ℕ))
            (Fin.ext (show min (((h i).toOrderHom q : ℕ) - hp i) (hq i - hp i) = hq i - hp i by
              omega))
  · refine funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ Fin.ext ?_))
    have e : gluedValue _ _ _ _ _ ((v i).toOrderHom t : ℕ) = ((ξ i).toOrderHom t : ℕ) :=
      congrArg (fun f : X.obj.left.unop.obj.left ⟶ k ↦ ((f i).toOrderHom t : ℕ)) hv₁
    have hvh : ∀ q, ((v i).toOrderHom ((h i).toOrderHom q) : ℕ) = (glueUnit γ i).toOrderHom q :=
      fun q ↦ congrArg (fun f : d.unop.left ⟶ glue γ ↦ ((f i).toOrderHom q : ℕ)) hv₂
    show ((v i).toOrderHom t : ℕ) = if (t : ℕ) ≤ hp i then ((ξ i).toOrderHom t : ℕ) - value d i 0
      else if (t : ℕ) ≤ hq i then beforeLen d c i + S i (t - hp i)
      else beforeLen d c i + (γ.obj.obj.left i).len +
        (((ξ i).toOrderHom t : ℕ) - value d i (c i).succ)
    obtain ⟨g₀, g₁⟩ := glueUnit_cell γ i
    split_ifs with h₁ h₂
    · have := Fin.le_def.1 ((v i).toOrderHom.monotone
        (Fin.le_def.2 h₁ : t ≤ (h i).toOrderHom (c i).castSucc))
      rw [hvh, g₀] at this
      rw [gluedValue_before γ i this] at e
      omega
    · have hti : (spanIncl (cellMap c ≫ h) i).toOrderHom
          (⟨min ((t : ℕ) - hp i) (hq i - hp i), Nat.lt_succ_iff.2 (min_le_right _ _)⟩ :
            Fin ((span (cellMap c ≫ h) i).len + 1)) = t :=
        Fin.ext (show hp i + min ((t : ℕ) - hp i) (hq i - hp i) = (t : ℕ) by omega)
      have := hv₃ i ⟨min ((t : ℕ) - hp i) (hq i - hp i), Nat.lt_succ_iff.2 (min_le_right _ _)⟩
      rwa [hti] at this
    · have hl := Fin.le_def.1 ((v i).toOrderHom.monotone
        (Fin.le_def.2 (show hq i ≤ (t : ℕ) by omega) : (h i).toOrderHom (c i).succ ≤ t))
      rw [hvh, g₁] at hl
      rw [← Nat.add_sub_cancel' hl, gluedValue_after] at e
      omega

end Glue

/-- The projection to the bar index of a cell is final. -/
theorem isWeakEquivalence_nerve_cellProjection (l : (BarIndex (cellMap c ≫ d.unop.hom))ᵒᵖ) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (cellProjection d c)))) := by
  obtain ⟨s₀, hs₀⟩ := exists_glueRetract l.unop
  let S₀ : StructuredArrow l (cellProjection d c) :=
    StructuredArrow.mk (Y := glueObj l.unop) s₀.op
  have hu : ∀ S : StructuredArrow l (cellProjection d c), ∃! v : S₀ ⟶ S, True := fun S ↦ by
    obtain ⟨u, ⟨hu₁, hu₂, hu₃⟩, huniq⟩ := existsUnique_glueLift l.unop S.hom.unop
    let q : S.right.obj.left.unop ⟶ (glueObj l.unop).obj.left.unop :=
      ObjectProperty.homMk (Over.homMk u hu₁)
    let f : glueObj l.unop ⟶ S.right := ObjectProperty.homMk (CostructuredArrow.homMk q.op
      (Quiver.Hom.unop_inj (Over.OverMorphism.ext hu₂)))
    have key : ∀ f' : glueObj l.unop ⟶ S.right, ∀ i t,
        ((f'.hom.left.unop.hom.left i).toOrderHom
          ((spanIncl (cellMap c ≫ S.right.obj.hom.unop.left) i).toOrderHom t) : ℕ) =
        beforeLen d c i +
          (((exists_cellProjectionMap d c f').choose i).toOrderHom t : ℕ) := fun f' i t ↦ by
      refine (congrArg (fun g : span (cellMap c ≫ S.right.obj.hom.unop.left) ⟶ glue l.unop ↦
        ((g i).toOrderHom t : ℕ)) (exists_cellProjectionMap d c f').choose_spec.1).symm.trans ?_
      show ((glueUnit l.unop i).toOrderHom (c i).castSucc : ℕ) + _ = _
      rw [(glueUnit_cell l.unop i).1]
    refine ⟨StructuredArrow.homMk f ?_, trivial, fun w _ ↦ ?_⟩
    · refine Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext
        (Over.OverMorphism.ext (funext fun i ↦ SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun t ↦ Fin.ext ?_))))))
      refine (hs₀ i _).trans ?_
      exact Nat.add_left_cancel ((key f i t).symm.trans (hu₃ i t))
    · refine StructuredArrow.ext _ _ (ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
        (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)))))
      refine huniq _ ⟨Over.w _, congrArg (fun g ↦ g.unop.left)
        (CostructuredArrow.w w.right.hom), fun i t ↦ ?_⟩
      refine (key w.right i t).trans (congrArg (beforeLen d c i + ·) ?_)
      refine Eq.trans (hs₀ i _).symm ?_
      exact congrArg (fun g ↦ ((g.unop.hom.1.left i).toOrderHom t : ℕ)) (StructuredArrow.w w)
  choose v hv hv' using hu
  exact isWeakEquivalence_terminalFrom_nerve_of_natTrans ((Functor.const _).obj S₀) S₀
    { app := fun S ↦ v S
      naturality := fun S S' f ↦ (Category.id_comp (v S')).trans (hv' S' (v S ≫ f) trivial).symm }
    (𝟙 _)

end Canon.MultiSimplex
