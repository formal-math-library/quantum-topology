import Canon.Lemmas.MainEquivalence.Frame.FiltrationProduct
import Canon.Lemmas.MainEquivalence.Frame.LoweredDegree
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The sheaf of symbols of a filtered module on the projective line

Filtrations of the sections over the two charts of the projective line that agree on the
intersection have graded modules that are the sections of a sheaf, and a connection has a symbol.

## Main definitions

* `LineSheaf.IsFiltration`: filtrations of the sections that correspond under restriction.
* `LineSheaf.IsFiltration.gr`: the sheaf of symbols.
-/

noncomputable section

open MvPolynomial DifferentialFrame DifferentialFrame.Filtration

namespace LineSheaf

variable {R D M₀ M₁ M : Type*} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  [AddCommGroup M₀] [Module D M₀] [AddCommGroup M₁] [Module D M₁] [AddCommGroup M] [Module D M]

/-- Filtrations of the sections over the two charts and over the intersection that correspond under
restriction. -/
structure IsFiltration (L : LineSheaf D M₀ M₁ M) (F₀ : Φ.Filtration M₀) (F₁ : Φ.Filtration M₁)
    (F : Φ.Filtration M) : Prop where
  coord₀_mem : ∀ j, ∀ x ∈ F₀.level j, L.coord₀ x ∈ F₀.level j
  coord₁_mem : ∀ j, ∀ x ∈ F₁.level j, L.coord₁ x ∈ F₁.level j
  mem_iff₀ : ∀ j y, y ∈ F.level j ↔ ∃ i, ∃ x ∈ F₀.level j, L.res₀ x = (L.coord ^ i) y
  mem_iff₁ : ∀ j y, y ∈ F.level j ↔ ∃ i, ∃ x ∈ F₁.level j, (L.coord ^ i) (L.res₁ x) = y

/-- Elements that are restrictions after multiplication by a power of `t` form a group. -/
theorem exists_apply_eq_pow_add {S N N' : Type*} [Ring S] [AddCommGroup N] [Module S N]
    [AddCommGroup N'] [Module S N'] {f : N →ₗ[S] N'} {a : Module.End S N} {b : N' ≃ₗ[S] N'}
    (h : ∀ x, f (a x) = b (f x)) {p q : N'} (hp : ∃ (i : ℕ) (x : N), f x = (b ^ i) p)
    (hq : ∃ (i : ℕ) (x : N), f x = (b ^ i) q) : ∃ (i : ℕ) (x : N), f x = (b ^ i) (p + q) := by
  have h' : ∀ (i : ℕ) x, f ((a ^ i) x) = (b ^ i) (f x) := fun i x => by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', pow_succ', Module.End.mul_apply, h, ih, LinearEquiv.mul_apply]
  obtain ⟨i, x, hx⟩ := hp
  obtain ⟨j, y, hy⟩ := hq
  refine ⟨i + j, (a ^ j) x + (a ^ i) y, ?_⟩
  rw [map_add, h', h', hx, hy, map_add, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply,
    ← pow_add, ← pow_add, add_comm j i]

namespace IsFiltration

variable {L : LineSheaf D M₀ M₁ M} {F₀ : Φ.Filtration M₀} {F₁ : Φ.Filtration M₁}
  {F : Φ.Filtration M} (h : L.IsFiltration F₀ F₁ F)

include h

theorem res₀_mem (j : ℕ) (x : M₀) (hx : x ∈ F₀.level j) : L.res₀ x ∈ F.level j :=
  (h.mem_iff₀ _ _).2 ⟨0, x, hx, rfl⟩

theorem res₁_mem (j : ℕ) (x : M₁) (hx : x ∈ F₁.level j) : L.res₁ x ∈ F.level j :=
  (h.mem_iff₁ _ _).2 ⟨0, x, hx, rfl⟩

theorem coord_mem (j : ℕ) (y : M) (hy : y ∈ F.level j) : L.coord.toLinearMap y ∈ F.level j := by
  obtain ⟨i, x, hx, hxy⟩ := (h.mem_iff₁ _ _).1 hy
  refine (h.mem_iff₁ _ _).2 ⟨i + 1, x, hx, ?_⟩
  rw [pow_succ', LinearEquiv.mul_apply, hxy]
  rfl

theorem coord_symm_mem (j : ℕ) (y : M) (hy : y ∈ F.level j) :
    L.coord.symm.toLinearMap y ∈ F.level j := by
  obtain ⟨i, x, hx, hxy⟩ := (h.mem_iff₀ _ _).1 hy
  refine (h.mem_iff₀ _ _).2 ⟨i + 1, x, hx, ?_⟩
  rw [pow_succ, LinearEquiv.mul_apply, hxy]
  exact congrArg _ (L.coord.apply_symm_apply y).symm

/-- Multiplication by `t` on the graded module of the intersection. -/
def grCoord : F.Gr ≃ₗ[MvPolynomial (Fin n) R] F.Gr :=
  .ofLinearMap (grMap F F _ h.coord_mem) (grMap F F _ h.coord_symm_mem)
    ((grMap_comp _ _ _ _ _ _ _).trans (grMap_id _ (by ext; simp) _))
    ((grMap_comp _ _ _ _ _ _ _).trans (grMap_id _ (by ext; simp) _))

theorem coord_pow_mem (i j : ℕ) (y : M) (hy : y ∈ F.level j) : (L.coord ^ i) y ∈ F.level j := by
  induction i with
  | zero => exact hy
  | succ i ih =>
    rw [pow_succ', LinearEquiv.mul_apply]
    exact h.coord_mem _ _ ih

theorem grCoord_cls (j : ℕ) (y : F.level (j + 1)) :
    h.grCoord (F.cls j y) = F.cls j ⟨L.coord y, h.coord_mem _ _ y.2⟩ :=
  grMap_cls F F L.coord.toLinearMap h.coord_mem j y

theorem grCoord_pow_cls (i j : ℕ) (y : F.level (j + 1)) :
    (h.grCoord ^ i) (F.cls j y) = F.cls j ⟨(L.coord ^ i) y, h.coord_pow_mem _ _ _ y.2⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ih, grCoord_cls]
    exact F.cls_congr rfl (DFunLike.congr_fun (pow_succ' L.coord i) (y : M)).symm

omit h in
theorem grMap_pow_cls {N : Type*} [AddCommGroup N] [Module D N] {G : Φ.Filtration N}
    {a : Module.End D N} (ha : ∀ j, ∀ x ∈ G.level j, a x ∈ G.level j)
    (ha' : ∀ i j, ∀ x ∈ G.level j, (a ^ i) x ∈ G.level j) (i j : ℕ) (x : G.level (j + 1)) :
    (grMap G G a ha ^ i : Module.End _ _) (G.cls j x) = G.cls j ⟨(a ^ i) x, ha' i _ _ x.2⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    exact (grMap_cls _ _ _ _ _ _).trans
      (G.cls_congr rfl (DFunLike.congr_fun (pow_succ' a i) (x : N)).symm)

theorem coord₀_pow_mem (i j : ℕ) (x : M₀) (hx : x ∈ F₀.level j) :
    (L.coord₀ ^ i) x ∈ F₀.level j := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact h.coord₀_mem _ _ ih

theorem coord₁_pow_mem (i j : ℕ) (x : M₁) (hx : x ∈ F₁.level j) :
    (L.coord₁ ^ i) x ∈ F₁.level j := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact h.coord₁_mem _ _ ih

omit h in
/-- A symbol whose restriction is zero is annihilated by a power of the coordinate. -/
theorem exists_grMap_pow_eq_zero {N N' : Type*} [AddCommGroup N] [Module D N] [AddCommGroup N']
    [Module D N'] {G : Φ.Filtration N} {G' : Φ.Filtration N'} {f : N →ₗ[D] N'}
    (hf : ∀ j, ∀ x ∈ G.level j, f x ∈ G'.level j) {a : Module.End D N}
    (ha : ∀ j, ∀ x ∈ G.level j, a x ∈ G.level j)
    (ha' : ∀ i j, ∀ x ∈ G.level j, (a ^ i) x ∈ G.level j)
    (h : ∀ j x, f x ∈ G'.level j → ∃ i : ℕ, (a ^ i) x ∈ G.level j) {y : G.Gr}
    (hy : grMap G G' f hf y = 0) : ∃ i : ℕ, (grMap G G a ha ^ i : Module.End _ _) y = 0 := by
  have h1 : y ∈ Module.End.maxGenEigenspace (grMap G G a ha) 0 := by
    refine mem_of_part_mem _ fun j => ?_
    obtain ⟨x, hx⟩ := G.exists_eq_cls_part j y
    have h2 := grMap_part G G' f hf j y
    rw [hy, map_zero, ← hx, grMap_cls, cls_eq_zero_iff] at h2
    obtain ⟨i, hi⟩ := h j x h2
    rw [Module.End.mem_maxGenEigenspace, ← hx]
    refine ⟨i, ?_⟩
    rw [zero_smul, sub_zero, grMap_pow_cls ha ha', cls_eq_zero_iff]
    exact hi
  simpa [Module.End.mem_maxGenEigenspace] using h1

theorem exists_coord₀_pow_mem (j : ℕ) (x : M₀) (hx : L.res₀ x ∈ F.level j) :
    ∃ i : ℕ, (L.coord₀ ^ i) x ∈ F₀.level j := by
  obtain ⟨i, y, hy, hxy⟩ := (h.mem_iff₀ _ _).1 hx
  have h' : ∀ (i : ℕ) x, L.res₀ ((L.coord₀ ^ i) x) = (L.coord ^ i) (L.res₀ x) := fun i x => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, L.res₀_coord₀, ih, LinearEquiv.mul_apply]
  obtain ⟨k, hk⟩ := L.exists_coord₀ ((L.coord₀ ^ i) x - y) (by rw [map_sub, h', hxy, sub_self])
  refine ⟨k + i, ?_⟩
  rw [map_sub, sub_eq_zero] at hk
  rw [pow_add, Module.End.mul_apply, hk]
  exact h.coord₀_pow_mem _ _ _ hy

theorem exists_coord₁_pow_mem (j : ℕ) (x : M₁) (hx : L.res₁ x ∈ F.level j) :
    ∃ i : ℕ, (L.coord₁ ^ i) x ∈ F₁.level j := by
  obtain ⟨i, y, hy, hxy⟩ := (h.mem_iff₁ _ _).1 hx
  have h' : ∀ (i : ℕ) x, (L.coord ^ i) (L.res₁ ((L.coord₁ ^ i) x)) = L.res₁ x := fun i x => by
    induction i generalizing x with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ' L.coord₁, pow_succ, Module.End.mul_apply, LinearEquiv.mul_apply, L.coord_res₁,
        ih]
  obtain ⟨k, hk⟩ := L.exists_coord₁ ((L.coord₁ ^ i) x - y) ((L.coord ^ i).injective (by
    rw [map_sub, map_sub, h', hxy, sub_self, map_zero]))
  refine ⟨k + i, ?_⟩
  rw [map_sub, sub_eq_zero] at hk
  rw [pow_add, Module.End.mul_apply, hk]
  exact h.coord₁_pow_mem _ _ _ hy

theorem grMap_res₀_coord₀ (x : F₀.Gr) :
    grMap F₀ F L.res₀ h.res₀_mem (grMap F₀ F₀ L.coord₀ h.coord₀_mem x) =
      h.grCoord (grMap F₀ F L.res₀ h.res₀_mem x) := by
  induction x using F₀.gr_induction with
  | zero => simp only [map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | cls j x =>
    rw [grMap_cls, grMap_cls, grMap_cls, grCoord_cls]
    exact F.cls_congr rfl (L.res₀_coord₀ x)

theorem grCoord_res₁ (x : F₁.Gr) :
    h.grCoord (grMap F₁ F L.res₁ h.res₁_mem (grMap F₁ F₁ L.coord₁ h.coord₁_mem x)) =
      grMap F₁ F L.res₁ h.res₁_mem x := by
  induction x using F₁.gr_induction with
  | zero => simp only [map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | cls j x =>
    rw [grMap_cls, grMap_cls, grMap_cls, grCoord_cls]
    exact F.cls_congr rfl (L.coord_res₁ x)

/-- The sheaf of symbols. -/
def gr : LineSheaf (MvPolynomial (Fin n) R) F₀.Gr F₁.Gr F.Gr where
  coord₀ := grMap F₀ F₀ L.coord₀ h.coord₀_mem
  coord₁ := grMap F₁ F₁ L.coord₁ h.coord₁_mem
  coord := h.grCoord
  res₀ := grMap F₀ F L.res₀ h.res₀_mem
  res₁ := grMap F₁ F L.res₁ h.res₁_mem
  res₀_coord₀ := h.grMap_res₀_coord₀
  coord_res₁ := h.grCoord_res₁
  exists_res₀ y := by
    induction y using F.gr_induction with
    | zero => exact ⟨0, 0, by rw [map_zero, map_zero]⟩
    | add p q hp hq =>
      refine exists_apply_eq_pow_add (a := grMap F₀ F₀ L.coord₀ h.coord₀_mem) (fun x => ?_) hp hq
      exact h.grMap_res₀_coord₀ x
    | cls j y =>
      obtain ⟨i, x, hx, hxy⟩ := (h.mem_iff₀ _ _).1 y.2
      refine ⟨i, F₀.cls j ⟨x, hx⟩, ?_⟩
      rw [grMap_cls, grCoord_pow_cls]
      exact F.cls_congr rfl hxy
  exists_res₁ y := by
    induction y using F.gr_induction with
    | zero => exact ⟨0, 0, by rw [map_zero, map_zero]⟩
    | add p q hp hq =>
      have h1 : ∀ (i : ℕ) y z, (h.grCoord ^ i) y = z ↔ y = (h.grCoord⁻¹ ^ i) z := fun i y z => by
        rw [inv_pow]
        exact (h.grCoord ^ i).toEquiv.eq_symm_apply.symm
      simp only [h1] at hp hq ⊢
      exact exists_apply_eq_pow_add (a := grMap F₁ F₁ L.coord₁ h.coord₁_mem)
        (fun x => (h1 1 _ _).1 (h.grCoord_res₁ x)) hp hq
    | cls j y =>
      obtain ⟨i, x, hx, hxy⟩ := (h.mem_iff₁ _ _).1 y.2
      refine ⟨i, F₁.cls j ⟨x, hx⟩, ?_⟩
      rw [grMap_cls, grCoord_pow_cls]
      exact F.cls_congr rfl hxy
  exists_coord₀ _ hx :=
    exists_grMap_pow_eq_zero _ h.coord₀_mem h.coord₀_pow_mem h.exists_coord₀_pow_mem hx
  exists_coord₁ _ hx :=
    exists_grMap_pow_eq_zero _ h.coord₁_mem h.coord₁_pow_mem h.exists_coord₁_pow_mem hx

theorem gr_coord₀_cls (j : ℕ) (x : F₀.level (j + 1)) :
    h.gr.coord₀ (F₀.cls j x) = F₀.cls j ⟨L.coord₀ x, h.coord₀_mem _ _ x.2⟩ :=
  grMap_cls _ _ _ h.coord₀_mem _ _

theorem gr_coord₁_cls (j : ℕ) (x : F₁.level (j + 1)) :
    h.gr.coord₁ (F₁.cls j x) = F₁.cls j ⟨L.coord₁ x, h.coord₁_mem _ _ x.2⟩ :=
  grMap_cls _ _ _ h.coord₁_mem _ _

theorem gr_coord_cls (j : ℕ) (x : F.level (j + 1)) :
    h.gr.coord (F.cls j x) = F.cls j ⟨L.coord x, h.coord_mem _ _ x.2⟩ :=
  h.grCoord_cls j x

theorem gr_res₀_cls (j : ℕ) (x : F₀.level (j + 1)) :
    h.gr.res₀ (F₀.cls j x) = F.cls j ⟨L.res₀ x, h.res₀_mem _ _ x.2⟩ :=
  grMap_cls _ _ _ h.res₀_mem _ _

theorem gr_res₁_cls (j : ℕ) (x : F₁.level (j + 1)) :
    h.gr.res₁ (F₁.cls j x) = F.cls j ⟨L.res₁ x, h.res₁_mem _ _ x.2⟩ :=
  grMap_cls _ _ _ h.res₁_mem _ _

end IsFiltration

end LineSheaf
