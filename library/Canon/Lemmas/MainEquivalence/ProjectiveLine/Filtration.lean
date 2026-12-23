import Canon.Lemmas.MainEquivalence.ProjectiveLine.Chart
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Flip

/-!
# Good filtrations on both charts of the projective line

A module over the differential operators on the product of a base with the projective line has good
filtrations over the two charts that agree over their intersection.

## Main definitions

* `LineSheaf.FormMap.restrictFiltration`: a filtration over a chart gives one over the intersection.

## Main result

* `LineSheaf.FormMap.exists_isGood`
-/

noncomputable section

namespace DifferentialFrame

variable {R D M : Type*} [CommRing R] [Ring D] {n : ℕ} [AddCommGroup M] [Module D M]

/-- Operators of order `a` raise subgroups by `a` if the derivations of the frame raise them by
one. -/
theorem smul_mem_add_of_op (Φ : DifferentialFrame R D n) {W : ℕ → AddSubgroup M} (hW : Monotone W)
    (hc : ∀ (j : ℕ) (c : R), ∀ x ∈ W j, Φ.coeff c • x ∈ W j)
    (ho : ∀ (j : ℕ) (i : Fin n), ∀ x ∈ W j, Φ.op i • x ∈ W (j + 1)) {a j : ℕ} {P : D}
    (hP : P ∈ Φ.orderLT (a + 1)) {x : M} (hx : x ∈ W j) : P • x ∈ W (a + j) := by
  obtain ⟨s, hs, rfl⟩ := hP
  have key (α : Fin n →₀ ℕ) : ∀ (j : ℕ), ∀ x ∈ W j, Φ.opMonomial α • x ∈ W (α.degree + j) := by
    induction α using Finsupp.induction_linear with
    | zero => intro j x hx; rwa [opMonomial_zero, one_smul, map_zero, zero_add]
    | add α β hα hβ =>
      intro j x hx
      rw [opMonomial_add, mul_smul, map_add, add_assoc]
      exact hα _ _ (hβ _ _ hx)
    | single i k =>
      induction k with
      | zero =>
        intro j x hx
        rwa [Finsupp.single_zero, opMonomial_zero, one_smul, map_zero, zero_add]
      | succ k ih =>
        intro j x hx
        rw [Finsupp.single_add, opMonomial_add, mul_smul, opMonomial_single, map_add, add_assoc,
          Finsupp.degree_single i 1, add_comm 1 j]
        exact ih _ _ (ho _ _ _ hx)
  refine polyLT_induction (P := fun s => Φ.nf s • x ∈ W (a + j))
    (by rw [map_zero, zero_smul]; exact zero_mem _)
    (fun p q hp hq => by rw [map_add, add_smul]; exact add_mem hp hq) (fun α c hα => ?_) hs
  rw [nf_monomial, mul_smul]
  exact hc _ _ _ (hW (by omega) (key α j x hx))

/-- The filtration that generators span is contained in every other one. -/
theorem level_spanFiltration_le (Φ : DifferentialFrame R D n) {W : ℕ → AddSubgroup M}
    (hW : Monotone W) (hc : ∀ (j : ℕ) (c : R), ∀ x ∈ W j, Φ.coeff c • x ∈ W j)
    (ho : ∀ (j : ℕ) (i : Fin n), ∀ x ∈ W j, Φ.op i • x ∈ W (j + 1)) {s : Set M}
    (hs : Submodule.span D s = ⊤) (h : s ⊆ W 1) (j : ℕ) :
    (Φ.spanFiltration s hs).level j ≤ W j := by
  rcases j with _ | j
  · rw [Filtration.level_zero]
    exact bot_le
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨P, hP, g, hg, rfl⟩
    exact Φ.smul_mem_add_of_op hW hc ho hP (h hg)

end DifferentialFrame

namespace DifferentialFrame.IsLineChart

variable {R D E M : Type*} [CommRing R] [Ring D] [Ring E] {n : ℕ} [AddCommGroup M] [Module D M]
  [Module E M] {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame (Polynomial R) E (n + 1)}
  {t d : Module.End D M} (h : IsLineChart Φ Ψ t d) (F : Ψ.Filtration M) {j : ℕ} {x : M}

include h

theorem pow_t_mem (hx : x ∈ F.level j) (i : ℕ) : (t ^ i) x ∈ F.level j := by
  have h1 := F.smul_mem' (Ψ.coeff_mem_orderLT (Polynomial.X ^ i)) hx
  rwa [zero_add, h.coeff_X_pow_smul] at h1

theorem d_mem (hx : x ∈ F.level j) : d x ∈ F.level (j + 1) := by
  have h1 := F.smul_mem' (Ψ.op_mem_orderLT (Fin.last n)) hx
  rwa [add_comm 1 j, h.op_last_smul] at h1

theorem smul_mem {a : ℕ} {P : D} (hP : P ∈ Φ.orderLT (a + 1)) (hx : x ∈ F.level j) :
    P • x ∈ F.level (a + j) := by
  refine Φ.smul_mem_add_of_op F.mono' (fun j c x hx => ?_) (fun j i x hx => ?_) hP hx
  · have h1 := F.smul_mem' (Ψ.coeff_mem_orderLT (Polynomial.C c)) hx
    rwa [zero_add, h.coeff_C_smul] at h1
  · have h1 := F.smul_mem' (Ψ.op_mem_orderLT i.castSucc) hx
    rwa [add_comm 1 j, h.op_smul] at h1

end DifferentialFrame.IsLineChart

namespace LineSheaf.FormMap

open DifferentialFrame

variable {R D E₀ E₁ M₀ M₁ M : Type*} [CommRing R] [Ring D] [Ring E₀] [Ring E₁] {n : ℕ}
  [AddCommGroup M₀] [Module D M₀] [AddCommGroup M₁] [Module D M₁] [AddCommGroup M] [Module D M]
  [Module E₀ M₀] [Module E₁ M₁] {L : LineSheaf D M₀ M₁ M} {f : L.FormMap}
  {Φ : DifferentialFrame R D n} {Ψ₀ : DifferentialFrame (Polynomial R) E₀ (n + 1)}
  {Ψ₁ : DifferentialFrame (Polynomial R) E₁ (n + 1)}

/-- A filtration of the sections over a chart gives one of the sections over the intersection. -/
def restrictFiltration (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀) (F : Ψ₀.Filtration M₀) :
    Φ.Filtration M where
  level j :=
    { carrier := {y | ∃ i, ∃ x ∈ F.level j, L.res₀ x = (L.coord ^ i) y}
      zero_mem' := ⟨0, 0, zero_mem _, by rw [map_zero, map_zero]⟩
      add_mem' := by
        rintro y z ⟨i, x, hx, hxy⟩ ⟨k, w, hw, hwz⟩
        refine ⟨k + i, _, add_mem (h₀.pow_t_mem F hx k) (h₀.pow_t_mem F hw i), ?_⟩
        rw [map_add, L.res₀_pow_coord₀, L.res₀_pow_coord₀, hxy, hwz, map_add, pow_add,
          LinearEquiv.mul_apply, ← pow_add, add_comm k i, pow_add, LinearEquiv.mul_apply]
      neg_mem' := by
        rintro y ⟨i, x, hx, hxy⟩
        exact ⟨i, -x, neg_mem hx, by rw [map_neg, map_neg, hxy]⟩ }
  level_zero := by
    refine (AddSubgroup.eq_bot_iff_forall _).2 ?_
    rintro y ⟨i, x, hx, hxy⟩
    rw [F.level_zero, AddSubgroup.mem_bot] at hx
    rwa [hx, map_zero, eq_comm, map_eq_zero_iff _ (L.coord ^ i).injective] at hxy
  mono' := fun _ _ h _ ⟨i, x, hx, hxy⟩ => ⟨i, x, F.mono' h hx, hxy⟩
  exhaustive y := by
    obtain ⟨i, x, hx⟩ := L.exists_res₀ y
    obtain ⟨j, hj⟩ := F.exhaustive x
    exact ⟨j, i, x, hj, hx⟩
  smul_mem' := by
    rintro a j P y hP ⟨i, x, hx, hxy⟩
    exact ⟨i, P • x, h₀.smul_mem F hP hx, by rw [map_smul, map_smul, hxy]⟩

theorem mem_restrictFiltration {h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀} {F : Ψ₀.Filtration M₀} {j : ℕ}
    {y : M} : y ∈ (restrictFiltration h₀ F).level j ↔
      ∃ i, ∃ x ∈ F.level j, L.res₀ x = (L.coord ^ i) y := Iff.rfl

section

variable (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀) (F : Ψ₀.Filtration M₀) {j : ℕ} {y : M}

theorem coord_mem (hy : y ∈ (restrictFiltration h₀ F).level j) :
    L.coord y ∈ (restrictFiltration h₀ F).level j := by
  obtain ⟨i, x, hx, hxy⟩ := hy
  refine ⟨i, L.coord₀ x, by simpa using h₀.pow_t_mem F hx 1, ?_⟩
  rw [L.res₀_coord₀, hxy, ← LinearEquiv.mul_apply, ← pow_succ', pow_succ, LinearEquiv.mul_apply]

theorem pow_coord_mem (hy : y ∈ (restrictFiltration h₀ F).level j) (i : ℕ) :
    (L.coord ^ i) y ∈ (restrictFiltration h₀ F).level j := by
  induction i with
  | zero => exact hy
  | succ i ih =>
    rw [pow_succ', LinearEquiv.mul_apply]
    exact coord_mem h₀ F ih

theorem coord_symm_mem (hy : y ∈ (restrictFiltration h₀ F).level j) :
    L.coord.symm y ∈ (restrictFiltration h₀ F).level j := by
  obtain ⟨i, x, hx, hxy⟩ := hy
  exact ⟨i + 1, x, hx, by rw [hxy, pow_succ, LinearEquiv.mul_apply, L.coord.apply_symm_apply]⟩

theorem coord_op_pow (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x) (i : ℕ) (y : M) :
    L.coord (f.op ((L.coord ^ i) y)) = (L.coord ^ (i + 1)) (f.op y) + i • (L.coord ^ i) y := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', LinearEquiv.mul_apply, h, map_add, ih, map_add, map_nsmul, succ_nsmul,
      ← LinearEquiv.mul_apply, ← pow_succ', ← LinearEquiv.mul_apply, ← pow_succ', add_assoc]

theorem op_mem (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x)
    (hy : y ∈ (restrictFiltration h₀ F).level j) :
    f.op y ∈ (restrictFiltration h₀ F).level (j + 1) := by
  obtain ⟨i, x, hx, hxy⟩ := hy
  refine ⟨i + 1, L.coord₀ (f.op₀ x) - i • x, sub_mem (by
    simpa using h₀.pow_t_mem F (h₀.d_mem F hx) 1) (nsmul_mem (F.mono' (Nat.le_succ j) hx) i), ?_⟩
  rw [map_sub, map_nsmul, L.res₀_coord₀, f.res₀_op₀, hxy, coord_op_pow h, add_sub_cancel_right]

end

theorem flip_op_coord (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x) (x : M) :
    f.flip.op (L.flip.coord x) = L.flip.coord (f.flip.op x) + x := by
  have h1 := h (L.coord.symm x)
  rw [L.coord.apply_symm_apply] at h1
  show -L.coord (L.coord (f.op (L.coord.symm x))) = L.coord.symm (-L.coord (L.coord (f.op x))) + x
  rw [map_neg, L.coord.symm_apply_apply, h1, map_add, L.coord.apply_symm_apply]
  abel

/-- A filtration over the second chart contains the one that generators over the first chart span,
if it contains the generators. -/
theorem level_restrictFiltration_le (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀)
    (h₁ : IsLineChart Φ Ψ₁ L.coord₁ f.op₁) (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x)
    {s₀ : Set M₀} {s₁ : Set M₁} (hs₀ : Submodule.span E₀ s₀ = ⊤) (hs₁ : Submodule.span E₁ s₁ = ⊤)
    (hs : ∀ g ∈ s₀, ∃ i, ∃ g' ∈ s₁, L.res₁ g' = (L.flip.coord ^ i) (L.res₀ g)) (j : ℕ) :
    (restrictFiltration h₀ (Ψ₀.spanFiltration s₀ hs₀)).level j ≤
      (restrictFiltration (f := f.flip) h₁ (Ψ₁.spanFiltration s₁ hs₁)).level j := by
  set F := Ψ₁.spanFiltration s₁ hs₁
  set G := restrictFiltration (f := f.flip) h₁ F
  have hcoord (j : ℕ) (y : M) (hy : y ∈ G.level j) : L.coord y ∈ G.level j :=
    coord_symm_mem (f := f.flip) h₁ F hy
  have key : (Ψ₀.spanFiltration s₀ hs₀).level j ≤ (G.level j).comap L.res₀.toAddMonoidHom := by
    refine Ψ₀.level_spanFiltration_le (W := fun j => (G.level j).comap L.res₀.toAddMonoidHom)
      (fun _ _ h => AddSubgroup.comap_mono (G.mono' h)) (fun j c => ?_) (fun j i x hx => ?_) hs₀
      ?_ j
    · induction c using Polynomial.induction_on with
      | C r =>
        intro x hx
        show L.res₀ (Ψ₀.coeff (Polynomial.C r) • x) ∈ G.level j
        rw [h₀.coeff_C_smul, map_smul]
        simpa using G.smul_mem' (Φ.coeff_mem_orderLT r) hx
      | add p q hp hq =>
        intro x hx
        rw [map_add, add_smul]
        exact add_mem (hp x hx) (hq x hx)
      | monomial k r ih =>
        intro x hx
        rw [pow_succ, ← mul_assoc, map_mul, mul_smul]
        refine ih _ ?_
        show L.res₀ (Ψ₀.coeff Polynomial.X • x) ∈ G.level j
        rw [h₀.coeff_X_smul, L.res₀_coord₀]
        exact hcoord j _ hx
    · show L.res₀ (Ψ₀.op i • x) ∈ G.level (j + 1)
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [h₀.op_last_smul, f.res₀_op₀]
        have h1 := op_mem (f := f.flip) h₁ F (flip_op_coord h) hx
        have h2 := coord_mem (f := f.flip) h₁ F (coord_mem (f := f.flip) h₁ F h1)
        have h3 : L.flip.coord (L.flip.coord (f.flip.op (L.res₀ x))) = -f.op (L.res₀ x) := by
          show L.coord.symm (L.coord.symm (-L.coord (L.coord (f.op (L.res₀ x))))) = _
          rw [map_neg, map_neg, L.coord.symm_apply_apply, L.coord.symm_apply_apply]
        exact neg_mem_iff.1 (h3 ▸ h2)
      · rw [h₀.op_smul, map_smul]
        have h1 := G.smul_mem' (Φ.op_mem_orderLT i) hx
        rwa [add_comm 1 j] at h1
    · intro g hg
      obtain ⟨i, g', hg', h1⟩ := hs g hg
      exact ⟨i, g', AddSubgroup.subset_closure
        ⟨1, Ψ₁.one_mem_orderLT, g', hg', (one_smul _ _).symm⟩, h1⟩
  rintro y ⟨i, x, hx, hxy⟩
  have h1 : (L.coord ^ i) y ∈ G.level j := hxy ▸ key hx
  have h2 := pow_coord_mem (f := f.flip) h₁ F h1 i
  have h3 : (L.flip.coord ^ i) ((L.coord ^ i) y) = y := by
    show (L.coord⁻¹ ^ i) _ = _
    rw [inv_pow]
    exact (L.coord ^ i).symm_apply_apply y
  exact h3 ▸ h2

/-- **Good filtrations over both charts** that agree over the intersection. -/
theorem exists_isGood [Module.Finite E₀ M₀] [Module.Finite E₁ M₁]
    (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀) (h₁ : IsLineChart Φ Ψ₁ L.coord₁ f.op₁)
    (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x) :
    ∃ (F₀ : Ψ₀.Filtration M₀) (F₁ : Ψ₁.Filtration M₁) (F : Φ.Filtration M),
      F₀.IsGood ∧ F₁.IsGood ∧
      (∀ j y, y ∈ F.level j ↔ ∃ i, ∃ x ∈ F₀.level j, L.res₀ x = (L.coord ^ i) y) ∧
      ∀ j y, y ∈ F.level j ↔ ∃ i, ∃ x ∈ F₁.level j, (L.coord ^ i) (L.res₁ x) = y := by
  classical
  obtain ⟨s₀, hs₀⟩ := Module.Finite.fg_top (R := E₀) (M := M₀)
  obtain ⟨s₁, hs₁⟩ := Module.Finite.fg_top (R := E₁) (M := M₁)
  choose i₀ p₀ hp₀ using fun x : M₁ => L.exists_res₀ (L.res₁ x)
  choose i₁ p₁ hp₁ using fun x : M₀ => L.exists_res₁ (L.res₀ x)
  have hu₀ : Submodule.span E₀ ((s₀ ∪ s₁.image p₀ : Finset M₀) : Set M₀) = ⊤ :=
    eq_top_iff.2 (hs₀ ▸ Submodule.span_mono (by simp))
  have hu₁ : Submodule.span E₁ ((s₁ ∪ s₀.image p₁ : Finset M₁) : Set M₁) = ⊤ :=
    eq_top_iff.2 (hs₁ ▸ Submodule.span_mono (by simp))
  have hflip (i : ℕ) (x y : M) : x = (L.flip.coord ^ i) y ↔ (L.coord ^ i) x = y := by
    show x = (L.coord⁻¹ ^ i) y ↔ _
    rw [inv_pow]
    exact (L.coord ^ i).eq_symm_apply
  have hle := level_restrictFiltration_le h₀ h₁ h hu₀ hu₁ fun g hg => by
    rcases Finset.mem_union.1 hg with hg | hg
    · exact ⟨i₁ g, p₁ g, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg),
        (hflip _ _ _).2 (hp₁ g)⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hg
      exact ⟨i₀ x, x, Finset.mem_union_left _ hx, (hflip _ _ _).2 (hp₀ x).symm⟩
  have hge := level_restrictFiltration_le (f := f.flip) h₁ h₀ (flip_op_coord h) hu₁ hu₀
    fun g hg => by
    rcases Finset.mem_union.1 hg with hg | hg
    · exact ⟨i₀ g, p₀ g, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg), hp₀ g⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hg
      exact ⟨i₁ x, x, Finset.mem_union_left _ hx, (hp₁ x).symm⟩
  refine ⟨_, _, restrictFiltration h₀ (Ψ₀.spanFiltration _ hu₀), spanFiltration_isGood _ hu₀,
    spanFiltration_isGood _ hu₁, fun j y => Iff.rfl, fun j y => ⟨fun hy => ?_, ?_⟩⟩
  · obtain ⟨i, x, hx, hxy⟩ := hle j hy
    exact ⟨i, x, hx, (hflip _ _ _).1 hxy⟩
  · rintro ⟨i, x, hx, hxy⟩
    exact hge j ⟨i, x, hx, (hflip _ _ _).2 hxy⟩

end LineSheaf.FormMap
