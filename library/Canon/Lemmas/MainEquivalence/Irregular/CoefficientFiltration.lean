/-
Filtrations over operators with coefficients.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GoodFiltration
import Canon.Lemmas.MainEquivalence.Irregular.CoefficientOrder

/-!
# Filtrations over operators with coefficients

An additive map that respects filtrations gives a map of graded groups.  In particular let `M` be a
filtered module over the operators with coefficients in an algebra `A`, and `Q` a submodule over the
operators without coefficients.  The graded module of `Q` lies in that of `M`.

## Main definitions

* `DifferentialFrame.Filtration.grAdd`: the map of graded groups.
* `DifferentialFrame.Filtration.ofCoefficients`: the filtration of a submodule over the operators
  without coefficients.
* `DifferentialFrame.Filtration.grInclusion`: the inclusion of its graded module.
-/

noncomputable section

open MvPolynomial TensorProduct

namespace DifferentialFrame.Filtration

section Additive

variable {R R' D D' : Type*} [CommRing R] [CommRing R'] [Ring D] [Ring D'] {n n' : ℕ}
  {Φ : DifferentialFrame R D n} {Φ' : DifferentialFrame R' D' n'} {M M' : Type*} [AddCommGroup M]
  [Module D M] [AddCommGroup M'] [Module D' M'] (G : Φ.Filtration M) (G' : Φ'.Filtration M')

/-- The map of graded groups of an additive map that respects the filtrations. -/
def grAdd (t : M →+ M') (ht : ∀ j, ∀ m ∈ G.level j, t m ∈ G'.level j) : G.Gr →+ G'.Gr :=
  DirectSum.toAddMonoid fun j => QuotientAddGroup.lift _
    ((G'.cls j).comp (AddMonoidHom.mk' (fun x : G.level (j + 1) =>
      (⟨t x, ht _ _ x.2⟩ : G'.level (j + 1))) fun x y => Subtype.ext (map_add t (x : M) y)))
    fun _ hx => (G'.cls_eq_zero_iff _).2 (ht _ _ (AddSubgroup.mem_addSubgroupOf.1 hx))

variable {G G'} {t : M →+ M'} {ht : ∀ j, ∀ m ∈ G.level j, t m ∈ G'.level j}

theorem grAdd_cls (j : ℕ) (x : G.level (j + 1)) :
    grAdd G G' t ht (G.cls j x) = G'.cls j ⟨t x, ht _ _ x.2⟩ :=
  DirectSum.toAddMonoid_of _ _ _

theorem grAdd_injective (h : ∀ j m, t m ∈ G'.level j → m ∈ G.level j) :
    Function.Injective (grAdd G G' t ht) := by
  have hpart (j : ℕ) (y : G.Gr) : grAdd G G' t ht (G.part j y) = G'.part j (grAdd G G' t ht y) := by
    induction y using G.gr_induction with
    | zero => simp only [map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | cls i x =>
      rw [G.part_cls, grAdd_cls, G'.part_cls]
      split_ifs with h
      · exact grAdd_cls i x
      · exact map_zero _
  refine (injective_iff_map_eq_zero _).2 fun y hy => G.eq_zero_of_part_eq_zero fun j => ?_
  obtain ⟨x, hx⟩ := G.exists_eq_cls_part j y
  have h1 := hpart j y
  rw [hy, map_zero, ← hx, grAdd_cls, cls_eq_zero_iff] at h1
  rw [← hx, cls_eq_zero_iff]
  exact h _ _ h1

end Additive

variable {k R D : Type*} [Field k] [CommRing R] [Algebra k R] [Ring D] [Algebra k D] {n : ℕ}
  {Φ : DifferentialFrame R D n} {hΦ : ∀ a, Φ.coeff (algebraMap k R a) = algebraMap k D a}
  {A : Type*} [CommRing A] [Algebra k A] {M : Type*} [AddCommGroup M] [Module (A ⊗[k] D) M]
  [Module D M]

/-- The filtration of a module over the operators without coefficients. -/
def ofCoefficients (G : (Φ.withCoefficients hΦ A).Filtration M)
    (hD : ∀ (d : D) (m : M), ((1 : A) ⊗ₜ[k] d) • m = d • m) (Q : Submodule D M) :
    Φ.Filtration Q where
  level j := (G.level j).comap Q.subtype.toAddMonoidHom
  level_zero := by
    rw [G.level_zero, AddSubgroup.eq_bot_iff_forall]
    exact fun x hx => Subtype.ext (AddSubgroup.mem_bot.1 hx)
  mono' := fun _ _ h => AddSubgroup.comap_mono (G.mono' h)
  exhaustive m := G.exhaustive m
  smul_mem' {a j P m} hP hm := by
    change P • (m : M) ∈ G.level (a + j)
    rw [← hD]
    exact G.smul_mem' (tmul_mem_orderLT _ 1 hP) hm

theorem rTensorAlgEquiv_tmul_monomial (α : Fin n →₀ ℕ) (a : A) (r : R) :
    rTensorAlgEquiv (a ⊗ₜ[k] monomial α r) = monomial α (a ⊗ₜ[k] r) := by
  classical
  ext β
  rw [coeff_rTensorAlgEquiv_monomial_tmul, coeff_monomial]

omit [Module D M] in
theorem rTensorAlgEquiv_smul_cls (G : (Φ.withCoefficients hΦ A).Filtration M) (α : Fin n →₀ ℕ)
    (a : A) (r : R) (j : ℕ) (x : G.level (j + 1)) :
    (rTensorAlgEquiv (a ⊗ₜ[k] monomial α r) : MvPolynomial (Fin n) (A ⊗[k] R)) • G.cls j x =
      G.cls (α.degree + j) ⟨(a ⊗ₜ[k] Φ.nf (monomial α r)) • (x : M), G.smul_mem_succ
        (tmul_mem_orderLT _ a (Φ.nf_mem_orderLT (monomial_mem_polyLT r (Nat.lt_succ_self _))))
        x.2⟩ := by
  rw [rTensorAlgEquiv_tmul_monomial, monomial_smul_cls]
  exact G.cls_congr rfl (congrArg (· • (x : M)) (withCoefficients_nf_monomial α a r))

variable (G : (Φ.withCoefficients hΦ A).Filtration M)
  (hD : ∀ (d : D) (m : M), ((1 : A) ⊗ₜ[k] d) • m = d • m) (Q : Submodule D M)

/-- The inclusion of the graded module of a submodule over the operators without coefficients. -/
def grInclusion : (G.ofCoefficients hD Q).Gr →+ G.Gr :=
  grAdd (G.ofCoefficients hD Q) G Q.subtype.toAddMonoidHom fun _ _ hm => hm

theorem grInclusion_cls (j : ℕ) (x : (G.ofCoefficients hD Q).level (j + 1)) :
    G.grInclusion hD Q ((G.ofCoefficients hD Q).cls j x) = G.cls j ⟨(x : Q), x.2⟩ :=
  grAdd_cls j x

theorem grInclusion_injective : Function.Injective (G.grInclusion hD Q) :=
  grAdd_injective fun _ _ hm => hm

theorem grInclusion_smul (s : MvPolynomial (Fin n) R) (v : (G.ofCoefficients hD Q).Gr) :
    G.grInclusion hD Q (s • v) = (rTensorAlgEquiv ((1 : A) ⊗ₜ[k] s) :
      MvPolynomial (Fin n) (A ⊗[k] R)) • G.grInclusion hD Q v := by
  induction v using (G.ofCoefficients hD Q).gr_induction with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | cls j x =>
    induction s using MvPolynomial.induction_on' with
    | monomial α r =>
      rw [monomial_smul_cls, grInclusion_cls, grInclusion_cls, rTensorAlgEquiv_smul_cls]
      exact G.cls_congr rfl (hD _ _).symm
    | add p q hp hq => rw [add_smul, map_add, hp, hq, tmul_add, map_add, add_smul]

end DifferentialFrame.Filtration
