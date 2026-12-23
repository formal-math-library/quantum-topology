import Canon.Lemmas.MainEquivalence.ProjectiveLine.SymbolSheaf

/-!
# The complex of symbols of a filtered module on the projective line

A connection on a filtered sheaf on the projective line that raises degrees by one has a symbol. The
complex of the symbol is the graded complex of the complex of the connection, if the degrees of the
sections are raised by one.

## Main definitions

* `LineSheaf.IsFiltration.symbol`: the symbol of a connection.

## Main results

* `LineSheaf.IsFiltration.grMap_d_grSource`, `LineSheaf.IsFiltration.grMap_e_grMiddle`: its complex.
-/

noncomputable section

open MvPolynomial DifferentialFrame DifferentialFrame.Filtration

namespace LineSheaf

variable {R D M₀ M₁ M : Type*} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  [AddCommGroup M₀] [Module D M₀] [AddCommGroup M₁] [Module D M₁] [AddCommGroup M] [Module D M]
  {L : LineSheaf D M₀ M₁ M}

/-- A map to the twist by the differential forms that raises degrees by one. -/
structure FormMap.RaisesDegree (f : L.FormMap) (F₀ : Φ.Filtration M₀) (F₁ : Φ.Filtration M₁)
    (F : Φ.Filtration M) : Prop where
  op₀_mem : ∀ j, ∀ x ∈ F₀.raise.level j, f.op₀ x ∈ F₀.level j
  op₁_mem : ∀ j, ∀ x ∈ F₁.raise.level j, f.op₁ x ∈ F₁.level j
  op_mem : ∀ j, ∀ x ∈ F.raise.level j, f.op x ∈ F.level j

namespace IsFiltration

variable {F₀ : Φ.Filtration M₀} {F₁ : Φ.Filtration M₁} {F : Φ.Filtration M}
  (h : L.IsFiltration F₀ F₁ F) {f : L.FormMap} (hf : f.RaisesDegree F₀ F₁ F)

/-- The symbol of a connection. -/
def symbol : h.gr.FormMap where
  op₀ := F₀.grSucc f.op₀ hf.op₀_mem
  op₁ := F₁.grSucc f.op₁ hf.op₁_mem
  op := F.grSucc f.op hf.op_mem
  res₀_op₀ x := by
    induction x using F₀.gr_induction with
    | zero => simp only [map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | cls j x =>
      rw [grSucc_cls, gr_res₀_cls, gr_res₀_cls, grSucc_cls]
      exact F.cls_congr rfl (f.res₀_op₀ x)
  res₁_op₁ x := by
    induction x using F₁.gr_induction with
    | zero => simp only [map_zero, neg_zero]
    | add p q hp hq => simp only [map_add, hp, hq, neg_add]
    | cls j x =>
      rw [grSucc_cls, gr_res₁_cls, gr_res₁_cls, grSucc_cls, gr_coord_cls, gr_coord_cls, ← map_neg]
      exact F.cls_congr rfl (f.res₁_op₁ x)

variable (F₀ F₁ F) in
/-- The filtration of pairs of sections, raised by one. -/
abbrev sourceFiltration : Φ.Filtration (M₀ × M₁) := F₀.raise.prod F₁.raise

variable (F₀ F₁ F) in
/-- The filtration of pairs of forms and sections over the intersection. -/
abbrev middleFiltration : Φ.Filtration (M₀ × M₁ × M) := F₀.prod (F₁.prod F.raise)

/-- The graded module of pairs of sections. -/
def grSource : (F₀.Gr × F₁.Gr) ≃ₗ[MvPolynomial (Fin n) R] (sourceFiltration F₀ F₁).Gr :=
  (F₀.grRaise.prodCongr F₁.grRaise).trans (F₀.raise.grProd F₁.raise).symm

/-- The graded module of pairs of forms and sections over the intersection. -/
def grMiddle : (F₀.Gr × F₁.Gr × F.Gr) ≃ₗ[MvPolynomial (Fin n) R] (middleFiltration F₀ F₁ F).Gr :=
  ((LinearEquiv.refl _ _).prodCongr (((LinearEquiv.refl _ _).prodCongr F.grRaise).trans
    (F₁.grProd F.raise).symm)).trans (F₀.grProd (F₁.prod F.raise)).symm

theorem grSource_apply (x : F₀.Gr × F₁.Gr) :
    grSource x = (F₀.raise.grProd F₁.raise).symm (F₀.grRaise x.1, F₁.grRaise x.2) := rfl

theorem grMiddle_apply (x : F₀.Gr × F₁.Gr × F.Gr) : grMiddle x =
    (F₀.grProd (F₁.prod F.raise)).symm (x.1, (F₁.grProd F.raise).symm (x.2.1, F.grRaise x.2.2)) :=
  rfl

theorem grSource_left (j : ℕ) (x : F₀.level (j + 1)) : grSource (F₁ := F₁) (F₀.cls j x, 0) =
    (sourceFiltration F₀ F₁).cls (j + 1) ⟨((x : M₀), (0 : M₁)),
      mem_prod_level.2 ⟨mem_raise_level.2 x.2, zero_mem _⟩⟩ := by
  rw [grSource_apply, grRaise_cls, map_zero, grProd_symm_cls_left]

theorem grSource_right (j : ℕ) (x : F₁.level (j + 1)) : grSource (F₀ := F₀) (0, F₁.cls j x) =
    (sourceFiltration F₀ F₁).cls (j + 1) ⟨((0 : M₀), (x : M₁)),
      mem_prod_level.2 ⟨zero_mem _, mem_raise_level.2 x.2⟩⟩ := by
  rw [grSource_apply, grRaise_cls, map_zero, grProd_symm_cls_right]

theorem grMiddle_fst (j : ℕ) (x : F₀.level (j + 1)) :
    grMiddle (F₁ := F₁) (F := F) (F₀.cls j x, 0, 0) =
      (middleFiltration F₀ F₁ F).cls j ⟨((x : M₀), (0 : M₁ × M)),
        mem_prod_level.2 ⟨x.2, zero_mem _⟩⟩ := by
  have h1 : (F₁.grProd F.raise).symm (0, F.grRaise 0) = 0 := by
    rw [map_zero, Prod.mk_zero_zero, map_zero]
  rw [grMiddle_apply, h1, grProd_symm_cls_left]

theorem grMiddle_snd (j : ℕ) (x : F₁.level (j + 1)) :
    grMiddle (F₀ := F₀) (F := F) (0, F₁.cls j x, 0) =
      (middleFiltration F₀ F₁ F).cls j ⟨((0 : M₀), (x : M₁), (0 : M)),
        mem_prod_level.2 ⟨zero_mem _, mem_prod_level.2 ⟨x.2, zero_mem _⟩⟩⟩ := by
  rw [grMiddle_apply, map_zero, grProd_symm_cls_left, grProd_symm_cls_right]

theorem grMiddle_thd (j : ℕ) (x : F.level (j + 1)) :
    grMiddle (F₀ := F₀) (F₁ := F₁) (0, 0, F.cls j x) =
      (middleFiltration F₀ F₁ F).cls (j + 1) ⟨((0 : M₀), (0 : M₁), (x : M)),
        mem_prod_level.2 ⟨zero_mem _, mem_prod_level.2 ⟨zero_mem _, mem_raise_level.2 x.2⟩⟩⟩ := by
  rw [grMiddle_apply, grRaise_cls, grProd_symm_cls_right, grProd_symm_cls_right]

include h hf

theorem d_mem (j : ℕ) (x : M₀ × M₁) (hx : x ∈ (sourceFiltration F₀ F₁).level j) :
    f.d x ∈ (middleFiltration F₀ F₁ F).level j := by
  obtain ⟨h₀, h₁⟩ := mem_prod_level.1 hx
  exact mem_prod_level.2 ⟨hf.op₀_mem j _ h₀, mem_prod_level.2 ⟨hf.op₁_mem j _ h₁,
    mem_raise_level.2 (sub_mem (h.res₀_mem _ _ h₀) (h.res₁_mem _ _ h₁))⟩⟩

theorem e_mem (j : ℕ) (x : M₀ × M₁ × M) (hx : x ∈ (middleFiltration F₀ F₁ F).level j) :
    f.e x ∈ F.level j := by
  obtain ⟨h₀, h₁⟩ := mem_prod_level.1 hx
  obtain ⟨h₁, h₂⟩ := mem_prod_level.1 h₁
  rw [FormMap.e_apply]
  exact add_mem (h.res₀_mem _ _ h₀) (sub_mem (h.coord_symm_mem _ _ (h.coord_symm_mem _ _
    (h.res₁_mem _ _ h₁))) (hf.op_mem _ _ h₂))

/-- **The first differential** of the complex of symbols. -/
theorem grMap_d_grSource (x : F₀.Gr × F₁.Gr) :
    grMap _ _ f.d (h.d_mem hf) (grSource x) = grMiddle ((h.symbol hf).d x) := by
  suffices H : grMap _ _ f.d (h.d_mem hf) ∘ₗ grSource.toLinearMap =
      grMiddle.toLinearMap ∘ₗ (h.symbol hf).d from LinearMap.congr_fun H x
  refine LinearMap.prod_ext (gr_linearMap_ext fun j x => ?_) (gr_linearMap_ext fun j x => ?_)
  · have h1 : (h.symbol hf).d (F₀.cls j x, 0) =
        (F₀.cls (j + 1) ⟨f.op₀ x, hf.op₀_mem (j + 1 + 1) _ (mem_raise_level.2 x.2)⟩, 0, 0) +
          (0, 0, F.cls j ⟨L.res₀ x, h.res₀_mem _ _ x.2⟩) := by
      rw [FormMap.d_apply, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero, zero_add]
      refine Prod.ext (grSucc_cls _ _ _) (Prod.ext (map_zero _) ?_)
      change h.gr.res₀ (F₀.cls j x) - h.gr.res₁ 0 = _
      rw [map_zero, sub_zero, gr_res₀_cls]
    change grMap _ _ f.d (h.d_mem hf) (grSource (F₀.cls j x, 0)) = grMiddle _
    rw [grSource_left, grMap_cls]
    refine .trans ?_ (congrArg grMiddle h1).symm
    rw [map_add, grMiddle_fst, grMiddle_thd, ← map_add]
    refine cls_congr _ rfl ?_
    simp
  · have h1 : (h.symbol hf).d (0, F₁.cls j x) =
        (0, F₁.cls (j + 1) ⟨f.op₁ x, hf.op₁_mem (j + 1 + 1) _ (mem_raise_level.2 x.2)⟩, 0) -
          (0, 0, F.cls j ⟨L.res₁ x, h.res₁_mem _ _ x.2⟩) := by
      rw [FormMap.d_apply, Prod.mk_sub_mk, Prod.mk_sub_mk, sub_zero, sub_zero, zero_sub]
      refine Prod.ext (map_zero _) (Prod.ext (grSucc_cls _ _ _) ?_)
      change h.gr.res₀ 0 - h.gr.res₁ (F₁.cls j x) = _
      rw [map_zero, zero_sub, gr_res₁_cls]
    change grMap _ _ f.d (h.d_mem hf) (grSource (0, F₁.cls j x)) = grMiddle _
    rw [grSource_right, grMap_cls]
    refine .trans ?_ (congrArg grMiddle h1).symm
    rw [map_sub, grMiddle_snd, grMiddle_thd, ← map_sub]
    refine cls_congr _ rfl ?_
    simp

/-- **The second differential** of the complex of symbols. -/
theorem grMap_e_grMiddle (x : F₀.Gr × F₁.Gr × F.Gr) :
    grMap _ _ f.e (h.e_mem hf) (grMiddle x) = (h.symbol hf).e x := by
  suffices H : grMap _ _ f.e (h.e_mem hf) ∘ₗ grMiddle.toLinearMap = (h.symbol hf).e from
    LinearMap.congr_fun H x
  refine LinearMap.prod_ext (gr_linearMap_ext fun j x => ?_) (LinearMap.prod_ext
    (gr_linearMap_ext fun j x => ?_) (gr_linearMap_ext fun j x => ?_))
  · have h1 : (h.symbol hf).e (F₀.cls j x, 0, 0) = F.cls j ⟨L.res₀ x, h.res₀_mem _ _ x.2⟩ := by
      rw [FormMap.e_apply]
      change h.gr.res₀ _ + (h.gr.coord.symm (h.gr.coord.symm (h.gr.res₁ 0)) -
        (h.symbol hf).op 0) = _
      rw [map_zero, map_zero, map_zero, map_zero, sub_zero, add_zero, gr_res₀_cls]
    refine .trans ?_ h1.symm
    change grMap _ _ f.e (h.e_mem hf) (grMiddle (F₀.cls j x, 0, 0)) = _
    rw [grMiddle_fst, grMap_cls]
    refine cls_congr _ rfl ?_
    simp
  · have h1 : (h.symbol hf).e (0, F₁.cls j x, 0) =
        F.cls j ⟨L.coord.symm (L.coord.symm (L.res₁ x)),
          h.coord_symm_mem _ _ (h.coord_symm_mem _ _ (h.res₁_mem _ _ x.2))⟩ := by
      rw [FormMap.e_apply]
      change h.gr.res₀ 0 + (h.gr.coord.symm (h.gr.coord.symm (h.gr.res₁ (F₁.cls j x))) -
        (h.symbol hf).op 0) = _
      rw [map_zero, map_zero, sub_zero, zero_add, gr_res₁_cls, LinearEquiv.symm_apply_eq,
        LinearEquiv.symm_apply_eq, gr_coord_cls, gr_coord_cls]
      refine cls_congr _ rfl ?_
      simp
    refine .trans ?_ h1.symm
    change grMap _ _ f.e (h.e_mem hf) (grMiddle (0, F₁.cls j x, 0)) = _
    rw [grMiddle_snd, grMap_cls]
    refine cls_congr _ rfl ?_
    simp
  · have h1 : (h.symbol hf).e (0, 0, F.cls j x) =
        -F.cls (j + 1) ⟨f.op x, hf.op_mem (j + 1 + 1) _ (mem_raise_level.2 x.2)⟩ := by
      rw [FormMap.e_apply]
      change h.gr.res₀ 0 + (h.gr.coord.symm (h.gr.coord.symm (h.gr.res₁ 0)) -
        (h.symbol hf).op (F.cls j x)) = _
      rw [map_zero, map_zero, map_zero, map_zero, zero_sub, zero_add]
      exact congrArg _ (grSucc_cls _ _ _)
    refine .trans ?_ h1.symm
    change grMap _ _ f.e (h.e_mem hf) (grMiddle (0, 0, F.cls j x)) = _
    rw [grMiddle_thd, grMap_cls, ← map_neg]
    refine cls_congr _ rfl ?_
    simp

omit hf

variable (h' : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x)

include h'

/-- A connection that raises degrees by one in the charts raises degrees by one. -/
theorem raisesDegree (h₀ : ∀ j, ∀ x ∈ F₀.raise.level j, f.op₀ x ∈ F₀.level j)
    (h₁ : ∀ j, ∀ x ∈ F₁.raise.level j, f.op₁ x ∈ F₁.level j) : f.RaisesDegree F₀ F₁ F where
  op₀_mem := h₀
  op₁_mem := h₁
  op_mem := by
    have key : ∀ i j y, y ∈ F.raise.level j → f.op ((L.coord ^ i) y) ∈ F.level j →
        f.op y ∈ F.level j := by
      intro i j y hy
      induction i with
      | zero => exact id
      | succ i ih =>
        intro h1
        rw [pow_succ', LinearEquiv.mul_apply, h'] at h1
        have h2 := h.coord_symm_mem _ _ ((AddSubgroup.add_mem_cancel_right _
          (F.mono' (Nat.sub_le j 1) (h.coord_pow_mem i _ _ hy))).1 h1)
        exact ih (by simpa using h2)
    intro j y hy
    obtain ⟨i, x, hx, hxy⟩ := (h.mem_iff₀ _ _).1 hy
    refine key i j y hy ?_
    rw [← hxy, ← f.res₀_op₀]
    exact h.res₀_mem _ _ (h₀ j x hx)

theorem symbol_op_coord (hf : f.RaisesDegree F₀ F₁ F) (y : F.Gr) :
    (h.symbol hf).op (h.gr.coord y) = h.gr.coord ((h.symbol hf).op y) := by
  induction y using F.gr_induction with
  | zero => simp only [map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | cls j y =>
    have h1 : ∀ j x, (h.symbol hf).op (F.cls j x) =
      F.cls (j + 1) ⟨f.op x, hf.op_mem (j + 1 + 1) _ (mem_raise_level.2 x.2)⟩ :=
        fun j x => grSucc_cls _ _ _
    rw [h1, gr_coord_cls, gr_coord_cls, h1, cls_eq_cls_iff]
    simp [h']

end IsFiltration

end LineSheaf
