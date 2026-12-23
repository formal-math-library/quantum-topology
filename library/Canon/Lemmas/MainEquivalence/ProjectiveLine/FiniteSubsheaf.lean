import Canon.Lemmas.MainEquivalence.ProjectiveLine.Filtration
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Subsheaf

/-!
# Finitely generated subsheaves on the projective line

Every element of a module over the differential operators on the product of a base with the
projective line belongs to a submodule that is finitely generated over both charts.

## Main definitions

* `DifferentialFrame.IsLineChart.base`: submodules over one chart as submodules over the base.
* `LineSheaf.saturation`: the sections over the intersection that come from one chart.

## Main result

* `LineSheaf.FormMap.exists_isSubsheaf`
-/

noncomputable section

open MvPolynomial

namespace DifferentialFrame.IsLineChart

variable {R D E M : Type*} [CommRing R] [Ring D] [Ring E] {n : ℕ} [AddCommGroup M] [Module D M]
  [Module E M] {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame (Polynomial R) E (n + 1)}
  {t d : Module.End D M} (h : IsLineChart Φ Ψ t d) (N : Submodule E M)

include h

theorem smul_mem_submodule (P : D) {x : M} (hx : x ∈ N) : P • x ∈ N := by
  obtain ⟨s, rfl⟩ := Φ.nf.surjective P
  rw [← h.nf_lineSymbol_smul]
  exact N.smul_mem _ hx

/-- A submodule over the operators on the product with the line as one over the operators on the
base. -/
abbrev base : Submodule D M :=
  { N with smul_mem' := fun P _ hx => h.smul_mem_submodule N P hx }

/-- The operators on the product with the line on the submodule. -/
abbrev baseModule : Module E (h.base N) := inferInstanceAs (Module E N)

/-- The operators on the product with the line on the quotient. -/
abbrev quotientModule : Module E (M ⧸ h.base N) := inferInstanceAs (Module E (M ⧸ N))

theorem t_mem_base (x : M) (hx : x ∈ h.base N) : t x ∈ h.base N := by
  rw [← h.coeff_X_smul]
  exact N.smul_mem _ hx

theorem d_mem_base (x : M) (hx : x ∈ h.base N) : d x ∈ h.base N := by
  rw [← h.op_last_smul]
  exact N.smul_mem _ hx

/-- Multiplication by `t` and derivation by `t` on a submodule. -/
theorem restrict_base :
    letI := h.baseModule N
    IsLineChart Φ Ψ (t.restrict (h.t_mem_base N)) (d.restrict (h.d_mem_base N)) :=
  letI := h.baseModule N
  { der_last_C := h.der_last_C
    der_last_X := h.der_last_X
    coeff_C_smul := fun r x => Subtype.ext (h.coeff_C_smul r x)
    coeff_X_smul := fun x => Subtype.ext (h.coeff_X_smul x)
    op_smul := fun i x => Subtype.ext (h.op_smul i x)
    op_last_smul := fun x => Subtype.ext (h.op_last_smul x) }

/-- Multiplication by `t` and derivation by `t` on a quotient. -/
theorem mapQ_base :
    letI := h.quotientModule N
    IsLineChart Φ Ψ ((h.base N).mapQ _ t (h.t_mem_base N)) ((h.base N).mapQ _ d (h.d_mem_base N)) :=
  letI := h.quotientModule N
  { der_last_C := h.der_last_C
    der_last_X := h.der_last_X
    coeff_C_smul := fun r x => by
      obtain ⟨x, rfl⟩ := (h.base N).mkQ_surjective x
      exact congrArg (h.base N).mkQ (h.coeff_C_smul r x)
    coeff_X_smul := fun x => by
      obtain ⟨x, rfl⟩ := (h.base N).mkQ_surjective x
      exact congrArg (h.base N).mkQ (h.coeff_X_smul x)
    op_smul := fun i x => by
      obtain ⟨x, rfl⟩ := (h.base N).mkQ_surjective x
      exact congrArg (h.base N).mkQ (h.op_smul i x)
    op_last_smul := fun x => by
      obtain ⟨x, rfl⟩ := (h.base N).mkQ_surjective x
      exact congrArg (h.base N).mkQ (h.op_last_smul x) }

omit N in
/-- A submodule over the operators on the base that multiplication by `t` and derivation by `t` keep
is one over the operators on the product with the line. -/
theorem smul_mem_of_mem {W : Submodule D M} (ht : ∀ x ∈ W, t x ∈ W) (hd : ∀ x ∈ W, d x ∈ W) (P : E)
    {x : M} (hx : x ∈ W) : P • x ∈ W := by
  obtain ⟨s, rfl⟩ := Ψ.nf.surjective P
  induction s using MvPolynomial.induction_on generalizing x with
  | C f =>
    rw [nf_C]
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, add_smul]; exact add_mem hp hq
    | monomial i r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, mul_smul, h.coeff_C_smul,
        h.coeff_X_pow_smul]
      refine W.smul_mem _ ?_
      induction i with
      | zero => exact hx
      | succ i ih => rw [pow_succ', Module.End.mul_apply]; exact ht _ ih
  | add p q hp hq => rw [map_add, add_smul]; exact add_mem (hp hx) (hq hx)
  | mul_X p i hp =>
    rw [nf_mul_X, mul_smul]
    refine hp (Fin.lastCases ?_ (fun i => ?_) i)
    · rw [h.op_last_smul]
      exact hd x hx
    · rw [h.op_smul]
      exact W.smul_mem _ hx

end DifferentialFrame.IsLineChart

namespace LineSheaf

variable {S M₀ M₁ M : Type*} [Ring S] [AddCommGroup M₀] [Module S M₀]
  [AddCommGroup M₁] [Module S M₁] [AddCommGroup M] [Module S M] (L : LineSheaf S M₀ M₁ M)
  (N₀ : Submodule S M₀) (h₀ : ∀ x ∈ N₀, L.coord₀ x ∈ N₀)

variable {N₀} in
include h₀ in
theorem pow_coord₀_mem {x : M₀} (hx : x ∈ N₀) (i : ℕ) : (L.coord₀ ^ i) x ∈ N₀ := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [pow_succ', Module.End.mul_apply]; exact h₀ _ ih

/-- The sections over the intersection that come from a submodule of the sections over a chart. -/
def saturation : Submodule S M where
  carrier := {y | ∃ i, ∃ x ∈ N₀, L.res₀ x = (L.coord ^ i) y}
  zero_mem' := ⟨0, 0, zero_mem _, by rw [map_zero, map_zero]⟩
  add_mem' := by
    rintro y z ⟨i, x, hx, hxy⟩ ⟨k, w, hw, hwz⟩
    refine ⟨k + i, _, add_mem (L.pow_coord₀_mem h₀ hx k) (L.pow_coord₀_mem h₀ hw i), ?_⟩
    rw [map_add, L.res₀_pow_coord₀, L.res₀_pow_coord₀, hxy, hwz, map_add, pow_add,
      LinearEquiv.mul_apply, ← pow_add, add_comm k i, pow_add, LinearEquiv.mul_apply]
  smul_mem' := fun c y ⟨i, x, hx, hxy⟩ => ⟨i, c • x, N₀.smul_mem c hx, by
    rw [map_smul, map_smul, hxy]⟩

variable {L N₀ h₀}

theorem coord_mem_saturation {y : M} :
    L.coord y ∈ L.saturation N₀ h₀ ↔ y ∈ L.saturation N₀ h₀ := by
  constructor
  · rintro ⟨i, x, hx, hxy⟩
    exact ⟨i + 1, x, hx, by rw [hxy, pow_succ, LinearEquiv.mul_apply]⟩
  · rintro ⟨i, x, hx, hxy⟩
    refine ⟨i, L.coord₀ x, h₀ x hx, ?_⟩
    rw [L.res₀_coord₀, hxy, ← LinearEquiv.mul_apply, ← pow_succ', pow_succ, LinearEquiv.mul_apply]

theorem op_mem_saturation {f : L.FormMap} (hf₀ : ∀ x ∈ N₀, f.op₀ x ∈ N₀)
    (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x) {y : M} (hy : y ∈ L.saturation N₀ h₀) :
    f.op y ∈ L.saturation N₀ h₀ := by
  obtain ⟨i, x, hx, hxy⟩ := hy
  refine ⟨i + 1, L.coord₀ (f.op₀ x) - i • x, sub_mem (h₀ _ (hf₀ x hx)) (nsmul_mem hx i), ?_⟩
  rw [map_sub, map_nsmul, L.res₀_coord₀, f.res₀_op₀, hxy, FormMap.coord_op_pow h,
    add_sub_cancel_right]

end LineSheaf

namespace LineSheaf.FormMap

open DifferentialFrame

variable {R D E₀ E₁ M₀ M₁ M : Type*} [CommRing R] [Ring D] [Ring E₀] [Ring E₁] {n : ℕ}
  [AddCommGroup M₀] [Module D M₀] [AddCommGroup M₁] [Module D M₁] [AddCommGroup M] [Module D M]
  [Module E₀ M₀] [Module E₁ M₁] {L : LineSheaf D M₀ M₁ M} {f : L.FormMap}
  {Φ : DifferentialFrame R D n} {Ψ₀ : DifferentialFrame (Polynomial R) E₀ (n + 1)}
  {Ψ₁ : DifferentialFrame (Polynomial R) E₁ (n + 1)}

/-- The sections over the intersection that come from one chart come from the other one if the
generators do. -/
theorem saturation_le (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀) (h₁ : IsLineChart Φ Ψ₁ L.coord₁ f.op₁)
    (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x) {s : Set M₀} {N₁ : Submodule E₁ M₁}
    (hs : ∀ x ∈ s, L.res₀ x ∈ L.flip.saturation (h₁.base N₁) (h₁.t_mem_base N₁)) :
    L.saturation (h₀.base (Submodule.span E₀ s)) (h₀.t_mem_base _) ≤
      L.flip.saturation (h₁.base N₁) (h₁.t_mem_base N₁) := by
  set W := L.flip.saturation (h₁.base N₁) (h₁.t_mem_base N₁)
  have ht : ∀ y, L.coord y ∈ W ↔ y ∈ W := fun y => by
    have h1 := coord_mem_saturation (L := L.flip) (h₀ := h₁.t_mem_base N₁) (y := L.coord y)
    rwa [show L.flip.coord (L.coord y) = y from L.coord.symm_apply_apply y, iff_comm] at h1
  have hd : ∀ y ∈ W, f.op y ∈ W := fun y hy => by
    have h1 := op_mem_saturation (f := f.flip) (h₀ := h₁.t_mem_base N₁) (h₁.d_mem_base N₁)
      (flip_op_coord h) hy
    exact (ht _).1 ((ht _).1 (neg_mem_iff.1 h1))
  have key : ∀ x ∈ Submodule.span E₀ s, L.res₀ x ∈ W := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => exact hs x hx
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul P x _ hx =>
      exact h₀.smul_mem_of_mem (W := W.comap L.res₀)
        (fun x hx => by rw [Submodule.mem_comap, L.res₀_coord₀]; exact (ht _).2 hx)
        (fun x hx => by rw [Submodule.mem_comap, f.res₀_op₀]; exact hd _ hx) P hx
  rintro y ⟨i, x, hx, hxy⟩
  have h1 := key x hx
  rw [hxy] at h1
  clear hxy hx
  induction i with
  | zero => exact h1
  | succ i ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ht] at h1
    exact ih h1

/-- **Finitely generated subsheaves**: elements over the charts and over the intersection belong to
one. -/
theorem exists_isSubsheaf (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀)
    (h₁ : IsLineChart Φ Ψ₁ L.coord₁ f.op₁) (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x)
    (x₀ : M₀) (x₁ : M₁) (y : M) :
    ∃ (N₀ : Submodule E₀ M₀) (N₁ : Submodule E₁ M₁) (N : Submodule D M), N₀.FG ∧ N₁.FG ∧
      L.IsSubsheaf (h₀.base N₀) (h₁.base N₁) N ∧ (∀ y ∈ N, f.op y ∈ N) ∧
        x₀ ∈ N₀ ∧ x₁ ∈ N₁ ∧ y ∈ N := by
  obtain ⟨j, a, ha⟩ := L.exists_res₀ y
  obtain ⟨k, c, hc⟩ := L.exists_res₀ (L.res₁ x₁)
  obtain ⟨i, b, hb⟩ := L.flip.exists_res₀ (L.res₀ x₀)
  obtain ⟨i', b', hb'⟩ := L.flip.exists_res₀ (L.res₀ a)
  have hflip (i : ℕ) (x y : M) : x = (L.flip.coord ^ i) y ↔ (L.coord ^ i) x = y := by
    change x = (L.coord⁻¹ ^ i) y ↔ _
    rw [inv_pow]
    exact (L.coord ^ i).eq_symm_apply
  have hle := saturation_le h₀ h₁ h (s := {x₀, a, c}) (N₁ := Submodule.span E₁ {x₁, b, b'}) <| by
    rintro x (rfl | rfl | rfl)
    · exact ⟨i, b, Submodule.subset_span (by simp), hb⟩
    · exact ⟨i', b', Submodule.subset_span (by simp), hb'⟩
    · exact ⟨k, x₁, Submodule.subset_span (by simp), (hflip _ _ _).2 hc.symm⟩
  have hge := saturation_le (f := f.flip) h₁ h₀ (flip_op_coord h) (s := {x₁, b, b'})
    (N₁ := Submodule.span E₀ {x₀, a, c}) <| by
    rintro x (rfl | rfl | rfl)
    · exact ⟨k, c, Submodule.subset_span (by simp), hc⟩
    · exact ⟨i, x₀, Submodule.subset_span (by simp), ((hflip _ _ _).1 hb).symm⟩
    · exact ⟨i', a, Submodule.subset_span (by simp), ((hflip _ _ _).1 hb').symm⟩
  refine ⟨_, _, L.saturation (h₀.base (Submodule.span E₀ {x₀, a, c})) (h₀.t_mem_base _),
    Submodule.fg_span (Set.toFinite _), Submodule.fg_span (Set.toFinite {x₁, b, b'}),
    ⟨h₀.t_mem_base _, h₁.t_mem_base _, fun y => Iff.rfl, fun y => ⟨fun hy => ?_, ?_⟩⟩,
    fun y => op_mem_saturation (h₀.d_mem_base _) h, Submodule.subset_span (by simp),
    Submodule.subset_span (by simp), j, a, Submodule.subset_span (by simp), ha⟩
  · obtain ⟨i, x, hx, hxy⟩ := hle hy
    exact ⟨i, x, hx, (hflip _ _ _).1 hxy⟩
  · rintro ⟨i, x, hx, hxy⟩
    exact hge ⟨i, x, hx, (hflip _ _ _).2 hxy⟩

end LineSheaf.FormMap
