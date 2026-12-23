/-
Sections of a complex of sheaves of modules over open sets, relative to an open set.
-/
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Sections of complexes of sheaves

Elementary calculus of the sections of a cochain complex of sheaves of modules: restriction,
differential, gluing, extension of sections of flasque sheaves. A section over `W` is relative to
an open set `U` when it vanishes on `W ⊓ U`. These are the sections of the complex that computes
the sections supported away from `U`.

## Main definitions

* `TopCat.SheafComplex.IsRelCocycle`, `TopCat.SheafComplex.IsRelCoboundary`: relative cocycles and
  relative coboundaries over an open set.
* `TopCat.SheafComplex.RelAcyclicAt`: near a point every relative cocycle is a relative coboundary.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace TopCat.SheafComplex

variable {R : Type u} [Ring R] {X : TopCat.{u}}
variable (F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ)

/-- The module of sections in degree `i` over the open set `V`. -/
abbrev sec (i : ℤ) (V : Opens X) : ModuleCat.{u} R := (F.X i).presheaf.obj (op V)

/-- Restriction of sections to a smaller open set. -/
def res {i : ℤ} {V W : Opens X} (h : V ≤ W) : sec F i W →ₗ[R] sec F i V :=
  ((F.X i).presheaf.map (homOfLE h).op).hom

/-- The differential on sections over an open set. -/
def diff (i j : ℤ) (V : Opens X) : sec F i V →ₗ[R] sec F j V := ((F.d i j).hom.app (op V)).hom

variable {F} {i j k : ℤ} {U U' V V₁ V₂ W W' : Opens X}

/-- Restricting twice is restricting once. -/
@[simp]
theorem res_res (h : V₁ ≤ V₂) (h' : V₂ ≤ W) (s : sec F i W) :
    res F h (res F h' s) = res F (h.trans h') s :=
  (ConcreteCategory.congr_hom ((F.X i).presheaf.map_comp (homOfLE h').op (homOfLE h).op) s).symm

/-- Restricting to the same open set does nothing. -/
@[simp]
theorem res_self (h : V ≤ V) (s : sec F i V) : res F h s = s :=
  ConcreteCategory.congr_hom ((F.X i).presheaf.map_id (op V)) s

/-- The differential commutes with restriction. -/
theorem res_diff (h : V ≤ W) (s : sec F i W) :
    res F h (diff F i j W s) = diff F i j V (res F h s) :=
  (ConcreteCategory.congr_hom ((F.d i j).hom.naturality (homOfLE h).op) s).symm

/-- The differential squares to zero. -/
@[simp]
theorem diff_diff (s : sec F i V) : diff F j k V (diff F i j V s) = 0 :=
  have h : (F.d i j).hom.app (op V) ≫ (F.d j k).hom.app (op V) = 0 := by
    rw [← Sheaf.comp_app, F.d_comp_d]
    rfl
  ConcreteCategory.congr_hom h s

/-- The differential vanishes unless it raises the degree by one. -/
theorem diff_of_ne (h : i + 1 ≠ j) (s : sec F i V) : diff F i j V s = 0 :=
  have hd : (F.d i j).hom.app (op V) = 0 := by
    rw [F.shape i j h]
    rfl
  ConcreteCategory.congr_hom hd s

/-- The sections of a zero sheaf vanish. -/
theorem eq_zero_of_isZero (h : IsZero (F.X i)) (s : sec F i V) : s = 0 :=
  have hid : (𝟙 (F.X i) : F.X i ⟶ F.X i).hom.app (op V) = (0 : F.X i ⟶ F.X i).hom.app (op V) :=
    congrArg (fun φ : F.X i ⟶ F.X i => φ.hom.app (op V)) (h.eq_of_src _ _)
  ConcreteCategory.congr_hom hid s

/-- A section of a flasque sheaf extends to every larger open set. -/
theorem res_surjective [(F.X i).IsFlasque] (h : V ≤ W) :
    Function.Surjective (res F (i := i) h) :=
  (ModuleCat.epi_iff_surjective _).1 (Presheaf.IsFlasque.epi (F := (F.X i).obj) (homOfLE h).op)

/-- Two sections agreeing on the members of a cover are equal. -/
theorem eq_of_cover {ι : Type*} {Vs : ι → Opens X} (hle : ∀ a, Vs a ≤ W) (hcov : W ≤ ⨆ a, Vs a)
    {s t : sec F i W} (h : ∀ a, res F (hle a) s = res F (hle a) t) : s = t :=
  (F.X i).eq_of_locally_eq' Vs W (fun a => homOfLE (hle a)) hcov s t h

/-- Two sections agreeing on two open sets that cover their domain are equal. -/
theorem eq_of_cover₂ (h₁ : V₁ ≤ W) (h₂ : V₂ ≤ W) (hcov : W ≤ V₁ ⊔ V₂) {s t : sec F i W}
    (e₁ : res F h₁ s = res F h₁ t) (e₂ : res F h₂ s = res F h₂ t) : s = t :=
  (F.X i).eq_of_locally_eq₂ (homOfLE h₁) (homOfLE h₂) hcov s t e₁ e₂

/-- Compatible sections over a cover glue. -/
theorem exists_glue {ι : Type*} {Vs : ι → Opens X} (hle : ∀ a, Vs a ≤ W) (hcov : W ≤ ⨆ a, Vs a)
    (s : ∀ a, sec F i (Vs a))
    (h : ∀ a b, res F (inf_le_left : Vs a ⊓ Vs b ≤ Vs a) (s a) =
      res F (inf_le_right : Vs a ⊓ Vs b ≤ Vs b) (s b)) :
    ∃ t : sec F i W, ∀ a, res F (hle a) t = s a := by
  obtain ⟨t, ht, -⟩ := (F.X i).existsUnique_gluing' Vs W (fun a => homOfLE (hle a)) hcov s h
  exact ⟨t, ht⟩

/-- Two compatible sections glue. -/
theorem exists_glue₂ (s₁ : sec F i V₁) (s₂ : sec F i V₂)
    (h : res F (inf_le_left : V₁ ⊓ V₂ ≤ V₁) s₁ = res F (inf_le_right : V₁ ⊓ V₂ ≤ V₂) s₂) :
    ∃ t : sec F i (V₁ ⊔ V₂), res F le_sup_left t = s₁ ∧ res F le_sup_right t = s₂ := by
  let Vs : Bool → Opens X := fun b => bif b then V₁ else V₂
  have hle : ∀ b, Vs b ≤ V₁ ⊔ V₂ := Bool.forall_bool.2 ⟨le_sup_right, le_sup_left⟩
  have hcov : V₁ ⊔ V₂ ≤ ⨆ b, Vs b := sup_le (le_iSup Vs true) (le_iSup Vs false)
  have hc : ∀ a b (W : Opens X) (ha : W ≤ Vs a) (hb : W ≤ Vs b),
      res F ha (Bool.rec (motive := fun b => sec F i (Vs b)) s₂ s₁ a) =
        res F hb (Bool.rec (motive := fun b => sec F i (Vs b)) s₂ s₁ b) := by
    intro a b W ha hb
    cases a <;> cases b
    · rfl
    · simpa using (congrArg (res F (le_inf hb ha : W ≤ V₁ ⊓ V₂)) h).symm
    · simpa using congrArg (res F (le_inf ha hb : W ≤ V₁ ⊓ V₂)) h
    · rfl
  obtain ⟨t, ht⟩ := exists_glue hle hcov (Bool.rec (motive := fun b => sec F i (Vs b)) s₂ s₁)
    fun a b => hc a b _ _ _
  exact ⟨t, ht true, ht false⟩

/-- A section over `W` vanishes relative to `U` when its restriction to `W ⊓ U` is zero. -/
def IsRel (U : Opens X) (s : sec F i W) : Prop := res F (inf_le_left : W ⊓ U ≤ W) s = 0

/-- Vanishing on a set inside `W ⊓ U` for a relative section. -/
theorem IsRel.res_eq_zero {s : sec F i W} (hs : IsRel U s) (hW : V ≤ W) (hU : V ≤ U) :
    res F hW s = 0 := by
  simpa using congrArg (res F (le_inf hW hU)) hs

/-- The restriction of a relative section is relative. -/
theorem IsRel.res {s : sec F i W} (hs : IsRel U s) (h : V ≤ W) : IsRel U (res F h s) := by
  simpa [IsRel] using hs.res_eq_zero (inf_le_left.trans h) inf_le_right

/-- Every section vanishes relative to the empty set. -/
theorem isRel_bot (s : sec F i W) : IsRel ⊥ s :=
  eq_of_cover (Vs := fun a : Empty => (a.elim : Opens X)) (fun a => a.elim)
    (inf_le_right.trans bot_le) fun a => a.elim

/-- The differential of a relative section is relative. -/
theorem IsRel.diff {s : sec F i W} (hs : IsRel U s) : IsRel U (diff F i j W s) := by
  rw [IsRel, res_diff, show SheafComplex.res F _ s = 0 from hs, map_zero]

/-- Sums of relative sections are relative. -/
theorem IsRel.add {s t : sec F i W} (hs : IsRel U s) (ht : IsRel U t) : IsRel U (s + t) := by
  rw [IsRel, map_add, show SheafComplex.res F _ s = 0 from hs,
    show SheafComplex.res F _ t = 0 from ht, add_zero]

/-- Differences of relative sections are relative. -/
theorem IsRel.sub {s t : sec F i W} (hs : IsRel U s) (ht : IsRel U t) : IsRel U (s - t) := by
  rw [IsRel, map_sub, show SheafComplex.res F _ s = 0 from hs,
    show SheafComplex.res F _ t = 0 from ht, sub_zero]

/-- A relative section of a flasque sheaf extends to a relative section. -/
theorem IsRel.exists_extend [(F.X i).IsFlasque] {s : sec F i W} (hs : IsRel U s) (h : W ≤ W') :
    ∃ t : sec F i W', IsRel U t ∧ SheafComplex.res F h t = s := by
  obtain ⟨g, hg₁, hg₂⟩ := exists_glue₂ s (0 : sec F i (W' ⊓ U)) (by
    rw [map_zero]
    exact hs.res_eq_zero _ (inf_le_right.trans inf_le_right))
  obtain ⟨t, rfl⟩ := res_surjective (sup_le h inf_le_left : W ⊔ W' ⊓ U ≤ W') g
  exact ⟨t, by simpa [IsRel] using hg₂, by simpa using hg₁⟩

/-- A cocycle over `W` relative to `U`: a relative section killed by every differential. -/
def IsRelCocycle (U : Opens X) (c : sec F k W) : Prop :=
  (∀ j, SheafComplex.diff F k j W c = 0) ∧ IsRel U c

/-- A coboundary over `W` relative to `U`: the differential of a relative section. -/
def IsRelCoboundary (U : Opens X) (c : sec F k W) : Prop :=
  ∃ b : sec F (k - 1) W, IsRel U b ∧ SheafComplex.diff F (k - 1) k W b = c

/-- The restriction of a relative cocycle is one. -/
theorem IsRelCocycle.res {c : sec F k W} (hc : IsRelCocycle U c) (h : V ≤ W) :
    IsRelCocycle U (SheafComplex.res F h c) :=
  ⟨fun j => by rw [← res_diff, hc.1, map_zero], hc.2.res h⟩

/-- The restriction of a relative coboundary is one. -/
theorem IsRelCoboundary.res {c : sec F k W} (hc : IsRelCoboundary U c) (h : V ≤ W) :
    IsRelCoboundary U (SheafComplex.res F h c) := by
  obtain ⟨b, hb, rfl⟩ := hc
  exact ⟨SheafComplex.res F h b, hb.res h, (res_diff h b).symm⟩

/-- Zero is a relative coboundary. -/
theorem isRelCoboundary_zero : IsRelCoboundary U (0 : sec F k W) :=
  ⟨0, map_zero _, map_zero _⟩

/-- Vanishing relative to an open set passes to smaller ones. -/
theorem IsRel.mono {s : sec F i W} (hs : IsRel U s) (h : U' ≤ U) : IsRel U' s :=
  hs.res_eq_zero inf_le_left (inf_le_right.trans h)

/-- The differential of a relative section from any degree is a relative coboundary. -/
theorem IsRel.isRelCoboundary_diff {b : sec F i W} (hb : IsRel U b) :
    IsRelCoboundary U (SheafComplex.diff F i k W b) := by
  by_cases h : i + 1 = k
  · obtain rfl : i = k - 1 := by omega
    exact ⟨b, hb, rfl⟩
  · rw [diff_of_ne h]
    exact isRelCoboundary_zero

/-- A relative coboundary comes from the degree below. -/
theorem IsRelCoboundary.exists_diff {c : sec F k W} (hc : IsRelCoboundary U c) (h : i + 1 = k) :
    ∃ b : sec F i W, IsRel U b ∧ SheafComplex.diff F i k W b = c := by
  obtain rfl : i = k - 1 := by omega
  exact hc

/-- The difference of two relative primitives of one section is a relative cocycle. -/
theorem isRelCocycle_sub {b₁ b₂ : sec F (k - 1) W} (h₁ : IsRel U b₁) (h₂ : IsRel U b₂)
    (h : diff F (k - 1) k W b₁ = diff F (k - 1) k W b₂) : IsRelCocycle U (b₁ - b₂) := by
  refine ⟨fun j => ?_, h₁.sub h₂⟩
  by_cases hj : k - 1 + 1 = j
  · obtain rfl : k = j := by omega
    rw [map_sub, h, sub_self]
  · exact diff_of_ne hj _

/-- Near `x` every cocycle over `U'` relative to `U` is a relative coboundary: the complex of
sections over traces on `U'` that vanish on `U` has exact germs at `x`. -/
def RelAcyclicAt (F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ) (U U' : Opens X)
    (x : X) : Prop :=
  ∀ (k : ℤ) (V : Opens X), x ∈ V → ∀ c : sec F k (V ⊓ U'), IsRelCocycle U c →
    ∃ (V' : Opens X) (h : V' ≤ V), x ∈ V' ∧
      IsRelCoboundary U (SheafComplex.res F (inf_le_inf_right U' h) c)

/-- At a point of `U` the relative complex is acyclic. -/
theorem relAcyclicAt_of_mem {x : X} (hx : x ∈ U) : RelAcyclicAt F U U' x := by
  intro k V hxV c hc
  refine ⟨V ⊓ U, inf_le_left, ⟨hxV, hx⟩, ?_⟩
  rw [hc.2.res_eq_zero _ (inf_le_left.trans inf_le_right)]
  exact isRelCoboundary_zero

/-- Acyclicity at a point gives a primitive near it for a relative cocycle inside `U'`. -/
theorem RelAcyclicAt.exists_primitive {x : X} (h : RelAcyclicAt F U U' x) (hW : W ≤ U')
    (hx : x ∈ W) {c : sec F k W} (hc : IsRelCocycle U c) :
    ∃ (V : Opens X) (hV : V ≤ W), x ∈ V ∧ IsRelCoboundary U (SheafComplex.res F hV c) := by
  obtain ⟨V', hV', hxV', hb⟩ := h k W hx _ (hc.res (inf_le_left : W ⊓ U' ≤ W))
  refine ⟨V' ⊓ U', inf_le_left.trans hV', ⟨hxV', hW hx⟩, ?_⟩
  simpa using hb

/-- Induction on a degree from below a bound. -/
theorem forall_of_lt_of_step {P : ℤ → Prop} (n₀ : ℤ) (hlt : ∀ k < n₀, P k)
    (hstep : ∀ k, P (k - 1) → P k) : ∀ k, P k := by
  suffices ∀ n : ℕ, ∀ k < n₀ + n, P k from
    fun k => this (k - n₀ + 1).toNat k (by omega)
  intro n
  induction n with
  | zero => simpa using hlt
  | succ n ih => exact fun k hk => hstep k (ih _ (by omega))

end TopCat.SheafComplex
