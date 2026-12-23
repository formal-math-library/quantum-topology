/-
Forgetting structures on singular manifolds is a right fibration.
-/
import Canon.Lemmas.StratifiedFactorization.MfldExtension

/-!
# `Mfld(B) ⟶ Snglr` is a right fibration

When singular manifolds form an `∞`-category, forgetting a `B`-structure is a right fibration.
The horn `Λ[n + 1, i]` with `i ≠ 0` is a retract of the inclusion of
`(Λ[n + 1, i] ⊗ Δ[1]) ∪ (Δ[n + 1] ⊗ {1})` in `Δ[n + 1] ⊗ Δ[1]`, along which structures extend.

## Main results

* `BManifold.forget_isRightFibration`: forgetting the structure is a right fibration.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics}

section Horn

variable {n : ℕ} (i : Fin (n + 2))

/-- The retraction of a cylinder on `Δ[n + 1]` that moves the vertex before `i` to `i` at the
time `1` and keeps all others, on vertices. -/
def retractVertex : Fin (n + 2) × Fin 2 →o Fin (n + 2) where
  toFun q := if q.1.1 + 1 = i.1 ∧ q.2 = 1 then i else q.1
  monotone' a b hab := by
    obtain ⟨h₁, h₂⟩ := hab
    have h₁' : a.1.1 ≤ b.1.1 := h₁
    dsimp only
    split_ifs with ha hb hb
    · exact le_rfl
    · refine Fin.le_def.2 ?_
      by_contra hlt
      exact hb ⟨by omega, le_antisymm (Fin.le_last _) (ha.2.symm.le.trans h₂)⟩
    · exact Fin.le_def.2 (by omega)
    · exact h₁

/-- The retraction of a cylinder on `Δ[n + 1]`. -/
def retract : (Δ[n + 1] ⊗ Δ[1] : SSet.{1}) ⟶ Δ[n + 1] :=
  mapOfPair (retractVertex i)

/-- The retraction is a retraction. -/
theorem ι₀_retract : ι₀ ≫ retract i = 𝟙 _ := by
  apply NatTrans.ext
  funext m
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine stdSimplex.objEquiv.injective ?_
  ext j : 3
  exact if_neg fun h => Fin.zero_ne_one h.2

/-- The retraction takes `(Λ[n + 1, i] ⊗ Δ[1]) ∪ (Δ[n + 1] ⊗ {1})` into the horn. -/
theorem retract_mem (hi : 0 < i) {m : SimplexCategoryᵒᵖ}
    (q : (Δ[n + 1] ⊗ Δ[1] : SSet.{1}).obj m)
    (hq : q ∈ ((Λ[n + 1, i] : (Δ[n + 1] : SSet.{1}).Subcomplex).preimage (fst _ Δ[1]) ⊔
      Subcomplex.range ι₁).obj m) :
    (retract i).app m q ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{1}).Subcomplex).obj m := by
  obtain ⟨⟨d⟩⟩ := m
  refine (mem_horn_iff_notMem_range _ i).2 ?_
  obtain hq | ⟨x, rfl⟩ := hq
  · obtain ⟨j, hj, hj'⟩ := (mem_horn_iff_notMem_range q.1 i).1 hq
    refine ⟨j, hj, ?_⟩
    rintro ⟨k, hk⟩
    change retractVertex i (q.1 k, q.2 k) = j at hk
    change (if _ then _ else _) = j at hk
    split_ifs at hk
    · exact hj hk.symm
    · exact hj' ⟨k, hk⟩
  · have hi' : 0 < i.1 := hi
    refine ⟨⟨i.1 - 1, by omega⟩, fun h => ?_, ?_⟩
    · have h' : i.1 - 1 = i.1 := congrArg Fin.val h
      omega
    rintro ⟨k, hk⟩
    change retractVertex i (x k, 1) = _ at hk
    change (if _ then _ else _) = _ at hk
    split_ifs at hk with hc
    · have h' : i.1 = i.1 - 1 := congrArg Fin.val hk
      omega
    · refine hc ⟨?_, rfl⟩
      have h' : (x k).1 = i.1 - 1 := congrArg Fin.val hk
      show (x k).1 + 1 = i.1
      omega

end Horn

variable (B) in
/-- Forgetting the structure of a `B`-manifold is a right fibration, when singular manifolds form
an `∞`-category. -/
theorem forget_isRightFibration [Quasicategory snglrNerve] : IsRightFibration (forget B) := by
  intro n i hi σ₀ τ h
  have hS : ∀ (m : SimplexCategoryᵒᵖ) (x : (basicsOver (retract i ≫ τ)).obj m),
      x ∈ (((Λ[n + 1, i] : (Δ[n + 1] : SSet.{1}).Subcomplex).preimage (fst _ Δ[1]) ⊔
        Subcomplex.range ι₁).preimage (basicsOver.base (retract i ≫ τ))).obj m →
      (basicsOver.comap (retract i) rfl).app m x ∈
        ((Λ[n + 1, i] : (Δ[n + 1] : SSet.{1}).Subcomplex).preimage (basicsOver.base τ)).obj m := by
    intro m x hx
    change (basicsOver.comap (retract i) rfl ≫ basicsOver.base τ).app m x ∈
      (Λ[n + 1, i] : (Δ[n + 1] : SSet.{1}).Subcomplex).obj m
    rw [basicsOver.comap_base]
    exact retract_mem i hi _ hx
  let r := Subcomplex.lift ((((Λ[n + 1, i] : (Δ[n + 1] : SSet.{1}).Subcomplex).preimage
      (fst _ Δ[1]) ⊔ Subcomplex.range ι₁).preimage (basicsOver.base (retract i ≫ τ))).ι ≫
        basicsOver.comap (retract i) rfl) (B :=
      (Λ[n + 1, i] : (Δ[n + 1] : SSet.{1}).Subcomplex).preimage (basicsOver.base τ)) (by
    rintro m _ ⟨x, rfl⟩
    exact hS m x.1 x.2)
  obtain ⟨G', hG'₁, hG'₂⟩ := basicsOver.exists_extension (retract i ≫ τ) B.isRightFibration
    (Λ[n + 1, i] : (Δ[n + 1] : SSet.{1}).Subcomplex) (r ≫ value τ _ σ₀ h) (by
      rw [Category.assoc, value_toBsc]
      rfl)
  have hι : (ι₀ : (Δ[n + 1] : SSet.{1}) ⟶ _) ≫ retract i ≫ τ = τ := by
    rw [← Category.assoc, ι₀_retract, Category.id_comp]
  suffices ∃ σ, σ ≫ forget B = τ ∧ Λ[n + 1, i].ι ≫ σ = σ₀ from
    this.imp fun _ h => ⟨h.2, h.1⟩
  refine exists_extension_of_value τ _ σ₀ h (basicsOver.comap ι₀ hι ≫ G') ?_ ?_
  · rw [Category.assoc, hG'₁]
    rfl
  · apply NatTrans.ext
    funext m
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    have hy : (basicsOver.comap ι₀ hι).app m x.1 ∈
        (((Λ[n + 1, i] : (Δ[n + 1] : SSet.{1}).Subcomplex).preimage (fst _ Δ[1]) ⊔
          Subcomplex.range ι₁).preimage (basicsOver.base (retract i ≫ τ))).obj m := by
      change (basicsOver.comap ι₀ hι ≫ basicsOver.base (retract i ≫ τ)).app m x.1 ∈
        ((Λ[n + 1, i] : (Δ[n + 1] : SSet.{1}).Subcomplex).preimage (fst _ Δ[1]) ⊔
          Subcomplex.range ι₁).obj m
      rw [basicsOver.comap_base]
      exact Or.inl x.2
    refine (ConcreteCategory.congr_hom (congr_app hG'₂ m) ⟨_, hy⟩).trans ?_
    refine congrArg ((value τ _ σ₀ h).app m) (Subtype.ext (Subtype.ext ?_))
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change ((Subtype.val x.1).2.1 ≫ ι₀) ≫ retract i = (Subtype.val x.1).2.1
    rw [Category.assoc, ι₀_retract, Category.comp_id]

end BManifold
