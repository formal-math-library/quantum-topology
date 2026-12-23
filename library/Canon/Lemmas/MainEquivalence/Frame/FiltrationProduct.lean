import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GoodFiltration
import Mathlib.LinearAlgebra.Prod

/-!
# Products and shifts of filtrations

## Main definitions

* `DifferentialFrame.Filtration.prod`, `DifferentialFrame.Filtration.grProd`: products and their
  graded modules.
* `DifferentialFrame.Filtration.raise`, `DifferentialFrame.Filtration.grRaise`: the filtration with
  all degrees raised by one and its graded module.
* `DifferentialFrame.Filtration.grSucc`: the symbol of an endomorphism that raises degrees by one.
-/

noncomputable section

open MvPolynomial

namespace DifferentialFrame.Filtration

variable {R D : Type*} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  {M N : Type*} [AddCommGroup M] [Module D M] [AddCommGroup N] [Module D N]

theorem gr_linearMap_ext {G : Φ.Filtration M} {P : Type*} [AddCommGroup P]
    [Module (MvPolynomial (Fin n) R) P] {f g : G.Gr →ₗ[MvPolynomial (Fin n) R] P}
    (h : ∀ j x, f (G.cls j x) = g (G.cls j x)) : f = g :=
  LinearMap.toAddMonoidHom_injective (G.gr_hom_ext h)

/-- The product of two filtrations. -/
def prod (G : Φ.Filtration M) (H : Φ.Filtration N) : Φ.Filtration (M × N) where
  level j := (G.level j).prod (H.level j)
  level_zero := by rw [G.level_zero, H.level_zero, AddSubgroup.bot_prod_bot]
  mono' _ _ h := AddSubgroup.prod_mono (G.mono' h) (H.mono' h)
  exhaustive m := by
    obtain ⟨i, hi⟩ := G.exhaustive m.1
    obtain ⟨j, hj⟩ := H.exhaustive m.2
    exact ⟨max i j, G.mono' (le_max_left i j) hi, H.mono' (le_max_right i j) hj⟩
  smul_mem' hP hm := ⟨G.smul_mem' hP hm.1, H.smul_mem' hP hm.2⟩

theorem mem_prod_level {G : Φ.Filtration M} {H : Φ.Filtration N} {j : ℕ} {m : M × N} :
    m ∈ (G.prod H).level j ↔ m.1 ∈ G.level j ∧ m.2 ∈ H.level j := AddSubgroup.mem_prod

theorem grMap_comp {L : Type*} [AddCommGroup L] [Module D L] (F : Φ.Filtration L)
    (G : Φ.Filtration M) (H : Φ.Filtration N) (f : L →ₗ[D] M) (g : M →ₗ[D] N)
    (hf : ∀ j, ∀ m ∈ F.level j, f m ∈ G.level j) (hg : ∀ j, ∀ m ∈ G.level j, g m ∈ H.level j) :
    grMap G H g hg ∘ₗ grMap F G f hf =
      grMap F H (g ∘ₗ f) fun j m hm => hg j _ (hf j m hm) :=
  gr_linearMap_ext fun j x => by
    rw [LinearMap.comp_apply, grMap_cls, grMap_cls, grMap_cls]
    rfl

theorem grMap_id (G : Φ.Filtration M) {f : M →ₗ[D] M} (h : f = .id)
    (hf : ∀ j, ∀ m ∈ G.level j, f m ∈ G.level j) : grMap G G f hf = .id := by
  subst h
  exact gr_linearMap_ext fun j x => grMap_cls _ _ _ _ _ _

theorem grMap_zero (G : Φ.Filtration M) (H : Φ.Filtration N) {f : M →ₗ[D] N} (h : f = 0)
    (hf : ∀ j, ∀ m ∈ G.level j, f m ∈ H.level j) : grMap G H f hf = 0 := by
  subst h
  exact gr_linearMap_ext fun j x => (grMap_cls _ _ _ _ _ _).trans (map_zero (H.cls j))

theorem grMap_add (G : Φ.Filtration M) (H : Φ.Filtration N) (f g : M →ₗ[D] N)
    (hf : ∀ j, ∀ m ∈ G.level j, f m ∈ H.level j) (hg : ∀ j, ∀ m ∈ G.level j, g m ∈ H.level j)
    (hfg : ∀ j, ∀ m ∈ G.level j, (f + g) m ∈ H.level j) :
    grMap G H (f + g) hfg = grMap G H f hf + grMap G H g hg :=
  gr_linearMap_ext fun j x => by
    rw [LinearMap.add_apply, grMap_cls, grMap_cls, grMap_cls, ← map_add]
    rfl

theorem fst_mem_level (G : Φ.Filtration M) (H : Φ.Filtration N) :
    ∀ j, ∀ m ∈ (G.prod H).level j, LinearMap.fst D M N m ∈ G.level j :=
  fun _ _ h => (mem_prod_level.1 h).1

theorem snd_mem_level (G : Φ.Filtration M) (H : Φ.Filtration N) :
    ∀ j, ∀ m ∈ (G.prod H).level j, LinearMap.snd D M N m ∈ H.level j :=
  fun _ _ h => (mem_prod_level.1 h).2

theorem inl_mem_level (G : Φ.Filtration M) (H : Φ.Filtration N) :
    ∀ j, ∀ m ∈ G.level j, LinearMap.inl D M N m ∈ (G.prod H).level j :=
  fun _ _ h => mem_prod_level.2 ⟨h, zero_mem _⟩

theorem inr_mem_level (G : Φ.Filtration M) (H : Φ.Filtration N) :
    ∀ j, ∀ m ∈ H.level j, LinearMap.inr D M N m ∈ (G.prod H).level j :=
  fun _ _ h => mem_prod_level.2 ⟨zero_mem _, h⟩

/-- The graded module of a product. -/
def grProd (G : Φ.Filtration M) (H : Φ.Filtration N) :
    (G.prod H).Gr ≃ₗ[MvPolynomial (Fin n) R] G.Gr × H.Gr :=
  .ofLinearMap ((grMap (G.prod H) G _ (fst_mem_level G H)).prod
      (grMap (G.prod H) H _ (snd_mem_level G H)))
    ((grMap G (G.prod H) _ (inl_mem_level G H)).coprod
      (grMap H (G.prod H) _ (inr_mem_level G H)))
    (by
      rw [LinearMap.comp_coprod, LinearMap.prod_comp, LinearMap.prod_comp, grMap_comp, grMap_comp,
        grMap_comp, grMap_comp, grMap_id _ (LinearMap.fst_comp_inl D M N),
        grMap_id _ (LinearMap.snd_comp_inr D M N), grMap_zero _ _ (LinearMap.snd_comp_inl D M N),
        grMap_zero _ _ (LinearMap.fst_comp_inr D M N)]
      exact LinearMap.coprod_inl_inr)
    (by
      rw [LinearMap.coprod_comp_prod, grMap_comp, grMap_comp]
      exact (grMap_add _ _ _ _ _ _ fun j m hm => by simpa using hm).symm.trans
        (grMap_id _ (by ext <;> simp) _))

theorem grProd_symm_cls_left {G : Φ.Filtration M} {H : Φ.Filtration N} (j : ℕ)
    (x : G.level (j + 1)) : (G.grProd H).symm (G.cls j x, 0) =
      (G.prod H).cls j ⟨((x : M), (0 : N)), mem_prod_level.2 ⟨x.2, zero_mem _⟩⟩ := by
  refine (LinearMap.coprod_apply _ _ _).trans ?_
  rw [map_zero, add_zero, grMap_cls]
  rfl

theorem grProd_symm_cls_right {G : Φ.Filtration M} {H : Φ.Filtration N} (j : ℕ)
    (x : H.level (j + 1)) : (G.grProd H).symm (0, H.cls j x) =
      (G.prod H).cls j ⟨((0 : M), (x : N)), mem_prod_level.2 ⟨zero_mem _, x.2⟩⟩ := by
  refine (LinearMap.coprod_apply _ _ _).trans ?_
  rw [map_zero, zero_add, grMap_cls]
  rfl

/-- The filtration with all degrees raised by one. -/
def raise (G : Φ.Filtration M) : Φ.Filtration M where
  level j := G.level (j - 1)
  level_zero := G.level_zero
  mono' _ _ h := G.mono' (Nat.sub_le_sub_right h 1)
  exhaustive m := (G.exhaustive m).imp' Nat.succ fun _ h => h
  smul_mem' {a j P m} hP hm := by
    rcases j with _ | j
    · rw [show m = 0 by simpa [G.level_zero] using hm, smul_zero]
      exact zero_mem _
    · exact G.smul_mem' hP hm

theorem mem_raise_level {G : Φ.Filtration M} {j : ℕ} {m : M} :
    m ∈ G.raise.level j ↔ m ∈ G.level (j - 1) := Iff.rfl

/-- The identity as a map that raises all degrees by one. -/
def grRaiseHom (G : Φ.Filtration M) : G.Gr →+ G.raise.Gr :=
  DirectSum.toAddMonoid fun j => QuotientAddGroup.lift _
    ((G.raise.cls (j + 1)).comp (AddMonoidHom.mk' (fun x : G.level (j + 1) =>
      (⟨x, mem_raise_level.2 x.2⟩ : G.raise.level (j + 1 + 1))) fun _ _ => rfl))
    fun _ hx => (G.raise.cls_eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.1 hx)

theorem grRaiseHom_cls (G : Φ.Filtration M) (j : ℕ) (x : G.level (j + 1)) :
    G.grRaiseHom (G.cls j x) = G.raise.cls (j + 1) ⟨x, mem_raise_level.2 x.2⟩ :=
  DirectSum.toAddMonoid_of _ _ _

/-- The graded module with all degrees raised by one. -/
def grRaise (G : Φ.Filtration M) : G.Gr ≃ₗ[MvPolynomial (Fin n) R] G.raise.Gr :=
  .ofBijective
    { toFun := G.grRaiseHom
      map_add' := G.grRaiseHom.map_add
      map_smul' := fun s y => by
        rw [RingHom.id_apply]
        induction y using G.gr_induction with
        | zero => simp only [smul_zero, map_zero]
        | add p q hp hq => simp only [smul_add, map_add, hp, hq]
        | cls j x =>
          induction s using MvPolynomial.induction_on' with
          | monomial α c =>
            rw [grRaiseHom_cls, G.monomial_smul_cls, grRaiseHom_cls, G.raise.monomial_smul_cls]
            exact G.raise.cls_congr (add_assoc _ _ _) rfl
          | add p q hp hq => simp only [add_smul, map_add, hp, hq] }
    ⟨(injective_iff_map_eq_zero G.grRaiseHom).2 fun y hy => by
      refine G.eq_zero_of_part_eq_zero fun j => ?_
      have h : G.grRaiseHom (G.part j y) = G.raise.part (j + 1) (G.grRaiseHom y) := by
        clear hy
        induction y using G.gr_induction with
        | zero => simp only [map_zero]
        | add p q hp hq => simp only [map_add, hp, hq]
        | cls i x =>
          rw [G.part_cls, grRaiseHom_cls, G.raise.part_cls, apply_ite G.grRaiseHom, map_zero,
            grRaiseHom_cls]
          exact if_congr (by omega) rfl rfl
      obtain ⟨x, hx⟩ := G.exists_eq_cls_part j y
      rw [hy, map_zero, ← hx, grRaiseHom_cls, cls_eq_zero_iff] at h
      rw [← hx, cls_eq_zero_iff]
      exact h, fun y => by
      induction y using G.raise.gr_induction with
      | zero => exact ⟨0, map_zero _⟩
      | add p q hp hq =>
        obtain ⟨a, rfl⟩ := hp
        obtain ⟨b, rfl⟩ := hq
        exact ⟨a + b, map_add _ _ _⟩
      | cls j x =>
        rcases j with _ | j
        · refine ⟨0, (map_zero _).trans ?_⟩
          rw [eq_comm, cls_eq_zero_iff]
          exact x.2
        · exact ⟨G.cls j ⟨x, x.2⟩, G.grRaiseHom_cls j _⟩⟩

theorem grRaise_cls {G : Φ.Filtration M} (j : ℕ) (x : G.level (j + 1)) :
    G.grRaise (G.cls j x) = G.raise.cls (j + 1) ⟨x, mem_raise_level.2 x.2⟩ :=
  G.grRaiseHom_cls j x

/-- The symbol of an endomorphism that raises degrees by one. -/
def grSucc (G : Φ.Filtration M) (a : Module.End D M)
    (ha : ∀ j, ∀ x ∈ G.raise.level j, a x ∈ G.level j) : Module.End (MvPolynomial (Fin n) R) G.Gr :=
  grMap G.raise G a ha ∘ₗ G.grRaise.toLinearMap

theorem grSucc_cls {G : Φ.Filtration M} {a : Module.End D M}
    (ha : ∀ j, ∀ x ∈ G.raise.level j, a x ∈ G.level j) (j : ℕ) (x : G.level (j + 1)) :
    G.grSucc a ha (G.cls j x) = G.cls (j + 1) ⟨a x, ha (j + 1 + 1) _ (mem_raise_level.2 x.2)⟩ :=
  (congrArg (grMap G.raise G a ha) (G.grRaiseHom_cls j x)).trans (grMap_cls _ _ _ _ _ _)

end DifferentialFrame.Filtration
