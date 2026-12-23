/-
Systems of orthogonal hyperbolic pairs.
-/
import Canon.Lemmas.SimplyConnectedFour.Isometry.Split
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.BigOperators

/-!
# Systems of orthogonal hyperbolic pairs

Finitely many mutually orthogonal hyperbolic pairs span a unimodular submodule, and so does
adding an orthogonal vector of square `±1`.

## Main definitions

* `IntegralForm.IsSystem`: mutually orthogonal hyperbolic pairs in a submodule.
* `IntegralForm.hull`: the double orthogonal of a system.

## Main results

* `IntegralForm.IsSystem.isUnimodularSub_hull`: the hull is unimodular.
* `IntegralForm.IsSystem.inf_perp`: removing a system.
* `IntegralForm.IsUnimodularSub.sup_unit`: adding a vector of square `±1`.
-/

namespace IntegralForm

variable {V : Type*} [AddCommGroup V]

/-- Mutually orthogonal hyperbolic pairs in a submodule. -/
structure IsSystem {ι : Type*} (B : LinearMap.BilinForm ℤ V) (L : Submodule ℤ V) (a b : ι → V) :
    Prop where
  pair : ∀ i, IsPair B (a i) (b i)
  mem : ∀ i, a i ∈ L ∧ b i ∈ L
  orth : ∀ i j, i ≠ j →
    B (a i) (a j) = 0 ∧ B (a i) (b j) = 0 ∧ B (b i) (a j) = 0 ∧ B (b i) (b j) = 0

/-- The double orthogonal of the vectors of a system. -/
def hull {ι : Type*} (B : LinearMap.BilinForm ℤ V) (a b : ι → V) : Submodule ℤ V :=
  perp B (perp B (Set.range a ∪ Set.range b) : Set V)

variable {ι : Type*} {B : LinearMap.BilinForm ℤ V} {L M : Submodule ℤ V} {a b : ι → V}

/-- The vectors orthogonal to a system. -/
theorem mem_perp_system {z : V} :
    z ∈ perp B (Set.range a ∪ Set.range b) ↔ ∀ i, B z (a i) = 0 ∧ B z (b i) = 0 := by
  constructor
  · exact fun h i => ⟨h _ (Or.inl ⟨i, rfl⟩), h _ (Or.inr ⟨i, rfl⟩)⟩
  · rintro h y (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [(h i).1, (h i).2]

/-- A system in a larger submodule. -/
theorem IsSystem.mono (h : IsSystem B L a b) (hLM : L ≤ M) : IsSystem B M a b :=
  ⟨h.pair, fun i => ⟨hLM (h.mem i).1, hLM (h.mem i).2⟩, h.orth⟩

/-- A part of a system. -/
theorem IsSystem.comp {κ : Type*} (h : IsSystem B L a b) {e : κ → ι} (he : Function.Injective e) :
    IsSystem B L (a ∘ e) (b ∘ e) :=
  ⟨fun i => h.pair (e i), fun i => h.mem (e i), fun _ _ hij => h.orth _ _ (he.ne hij)⟩

/-- A system lies in its hull. -/
theorem IsSystem.mem_hull (hB : B.IsSymm) (i : ι) : a i ∈ hull B a b ∧ b i ∈ hull B a b :=
  ⟨fun z hz => (hB.eq _ z).trans (mem_perp_system.1 hz i).1,
    fun z hz => (hB.eq _ z).trans (mem_perp_system.1 hz i).2⟩

variable [Fintype ι]

/-- The part of a vector along a system. -/
def alongSystem (B : LinearMap.BilinForm ℤ V) (a b : ι → V) : V →ₗ[ℤ] V :=
  ∑ i, ((B.flip (b i)).smulRight (a i) + (B.flip (a i)).smulRight (b i))

/-- The value of the part along a system. -/
theorem alongSystem_apply (y : V) :
    alongSystem B a b y = ∑ i, (B y (b i) • a i + B y (a i) • b i) := by
  simp [alongSystem]

/-- What remains is orthogonal to the system. -/
theorem IsSystem.sub_alongSystem_mem (h : IsSystem B L a b) (hB : B.IsSymm) (y : V) :
    y - alongSystem B a b y ∈ perp B (Set.range a ∪ Set.range b) := by
  classical
  refine mem_perp_system.2 fun j => ⟨?_, ?_⟩
  · have e : B (alongSystem B a b y) (a j) = B y (a j) := by
      rw [alongSystem_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
      · simp [(h.pair j).left, ((h.pair j).symm hB).pairing]
      · intro i _ hij
        simp [(h.orth i j hij).1, (h.orth i j hij).2.2.1]
      · simp
    rw [map_sub, LinearMap.sub_apply, e, sub_self]
  · have e : B (alongSystem B a b y) (b j) = B y (b j) := by
      rw [alongSystem_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
      · simp [(h.pair j).right, (h.pair j).pairing]
      · intro i _ hij
        simp [(h.orth i j hij).2.1, (h.orth i j hij).2.2.2]
      · simp
    rw [map_sub, LinearMap.sub_apply, e, sub_self]

/-- The part along a system lies where the system does. -/
theorem alongSystem_mem (ha : ∀ i, a i ∈ L ∧ b i ∈ L) (y : V) : alongSystem B a b y ∈ L := by
  rw [alongSystem_apply]
  exact L.sum_mem fun i _ => L.add_mem (L.smul_mem _ (ha i).1) (L.smul_mem _ (ha i).2)

/-- A vector of the hull orthogonal to the system is zero. -/
theorem IsSystem.eq_zero_of_mem_hull (h : IsSystem B L a b) (hB : B.IsSymm)
    (hU : Function.Bijective fun x => B x) {x : V} (hx : x ∈ hull B a b)
    (hxp : x ∈ perp B (Set.range a ∪ Set.range b)) : x = 0 := by
  refine eq_zero_of_forall hU fun y => ?_
  have h₁ : B x (alongSystem B a b y) = 0 := by
    simp [alongSystem_apply, map_sum, (mem_perp_system.1 hxp _).1, (mem_perp_system.1 hxp _).2]
  rw [← add_sub_cancel (alongSystem B a b y) y, map_add, h₁, zero_add]
  exact hx _ (h.sub_alongSystem_mem hB y)

/-- A vector of the hull is its part along the system. -/
theorem IsSystem.eq_alongSystem (h : IsSystem B L a b) (hB : B.IsSymm)
    (hU : Function.Bijective fun x => B x) {x : V} (hx : x ∈ hull B a b) :
    x = alongSystem B a b x :=
  sub_eq_zero.1 (h.eq_zero_of_mem_hull hB hU
    ((hull B a b).sub_mem hx (alongSystem_mem (fun i => IsSystem.mem_hull hB i) x))
    (h.sub_alongSystem_mem hB x))

/-- **The hull of a system is unimodular.** -/
theorem IsSystem.isUnimodularSub_hull (h : IsSystem B L a b) (hB : B.IsSymm)
    (hU : Function.Bijective fun x => B x) : IsUnimodularSub B (hull B a b) := by
  refine ⟨fun φ => ⟨∑ i, (φ ⟨b i, (IsSystem.mem_hull hB i).2⟩ • a i +
      φ ⟨a i, (IsSystem.mem_hull hB i).1⟩ • b i),
    (hull B a b).sum_mem fun i _ => (hull B a b).add_mem
      ((hull B a b).smul_mem _ (IsSystem.mem_hull hB i).1)
      ((hull B a b).smul_mem _ (IsSystem.mem_hull hB i).2), fun x => ?_⟩, fun x hx hxy =>
    h.eq_zero_of_mem_hull hB hU hx (mem_perp_system.2 fun i =>
      ⟨hxy _ (IsSystem.mem_hull hB i).1, hxy _ (IsSystem.mem_hull hB i).2⟩)⟩
  have hx : x = ∑ i, (B x (b i) • (⟨a i, (IsSystem.mem_hull hB i).1⟩ : hull B a b) +
      B x (a i) • ⟨b i, (IsSystem.mem_hull hB i).2⟩) := Subtype.ext (by
    conv_lhs => rw [h.eq_alongSystem hB hU x.2, alongSystem_apply]
    simp)
  conv_lhs => rw [hx]
  rw [map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hB.eq (a i) x.1, hB.eq (b i) x.1]
  ring

/-- Vectors of a hull have even squares. -/
theorem IsSystem.even_sq (h : IsSystem B L a b) (hB : B.IsSymm)
    (hU : Function.Bijective fun x => B x) {x : V} (hx : x ∈ hull B a b) : Even (B x x) := by
  refine ⟨∑ i, B x (b i) * B x (a i), ?_⟩
  conv_lhs => arg 2; rw [h.eq_alongSystem hB hU hx, alongSystem_apply]
  rw [map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

/-- **Removing a system** keeps unimodularity. -/
theorem IsSystem.inf_perp (h : IsSystem B L a b) (hB : B.IsSymm) (hL : IsUnimodularSub B L) :
    IsUnimodularSub B (L ⊓ perp B (Set.range a ∪ Set.range b)) := by
  let P : L →ₗ[ℤ] ↥(L ⊓ perp B (Set.range a ∪ Set.range b)) :=
    { toFun := fun y => ⟨y.1 - alongSystem B a b y.1, L.sub_mem y.2 (alongSystem_mem h.mem _),
        h.sub_alongSystem_mem hB _⟩
      map_add' := fun x y => Subtype.ext (by simp; abel)
      map_smul' := fun c x => Subtype.ext (by simp [smul_sub]) }
  have hfix : ∀ x : ↥(L ⊓ perp B (Set.range a ∪ Set.range b)), P ⟨x.1, x.2.1⟩ = x := fun x =>
    Subtype.ext (by
      simp [P, alongSystem_apply, (mem_perp_system.1 x.2.2 _).1, (mem_perp_system.1 x.2.2 _).2])
  refine ⟨fun φ => ?_, fun x hx hxy => hL.eq_zero x hx.1 fun y hy => ?_⟩
  · obtain ⟨c, hc, hcφ⟩ := hL.exists_eq (φ ∘ₗ P)
    refine ⟨c, ⟨hc, mem_perp_system.2 fun i => ?_⟩, fun x => ?_⟩
    · have hz : ∀ z ∈ L, z = a i ∨ z = b i → B c z = 0 := fun z hz hzi => by
        have hzero : (P ⟨z, hz⟩ : V) = 0 := by
          have e : alongSystem B a b z = z := by
            classical
            rw [alongSystem_apply, Finset.sum_eq_single i]
            · rcases hzi with rfl | rfl <;>
                simp [(h.pair i).left, (h.pair i).right, (h.pair i).pairing,
                  ((h.pair i).symm hB).pairing]
            · intro j _ hji
              rcases hzi with rfl | rfl <;> simp [h.orth i j hji.symm]
            · simp
          simp [P, e]
        simpa [show P ⟨z, hz⟩ = 0 from Subtype.ext hzero] using (hcφ ⟨z, hz⟩).symm
      exact ⟨hz _ (h.mem i).1 (Or.inl rfl), hz _ (h.mem i).2 (Or.inr rfl)⟩
    · simpa [hfix] using hcφ ⟨x.1, x.2.1⟩
  · have h' := hxy _ (P ⟨y, hy⟩).2
    simpa [P, alongSystem_apply, map_sum, (mem_perp_system.1 hx.2 _).1,
      (mem_perp_system.1 hx.2 _).2] using h'

/-- **Adding an orthogonal vector of square `±1`** keeps unimodularity. -/
theorem IsUnimodularSub.sup_unit (hL : IsUnimodularSub B L) (hB : B.IsSymm) {v : V} {ε : ℤ}
    (hε : ε * ε = 1) (hvv : B v v = ε) (hv : v ∈ perp B (L : Set V)) :
    IsUnimodularSub B (L ⊔ Submodule.span ℤ {v}) := by
  have hLle : L ≤ L ⊔ Submodule.span ℤ {v} := le_sup_left
  have hvM : v ∈ L ⊔ Submodule.span ℤ {v} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
  refine ⟨fun φ => ?_, fun x hx h => ?_⟩
  · obtain ⟨c, hc, h⟩ := hL.exists_eq (φ ∘ₗ Submodule.inclusion hLle)
    refine ⟨c + (ε * φ ⟨v, hvM⟩) • v,
      Submodule.add_mem _ (hLle hc) (Submodule.smul_mem _ _ hvM), fun x => ?_⟩
    obtain ⟨l, hl, y, hy, hxy⟩ := Submodule.mem_sup.1 x.2
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have hx : x = Submodule.inclusion hLle ⟨l, hl⟩ + t • ⟨v, hvM⟩ :=
      Subtype.ext (by simp [← hxy])
    have h' : φ (Submodule.inclusion hLle ⟨l, hl⟩) = B c l := h ⟨l, hl⟩
    conv_lhs => rw [hx, map_add, map_smul, h', smul_eq_mul]
    rw [← hxy]
    simp [hv l hl, hB.eq c v, hv c hc, hvv]
    linear_combination (-(t * φ ⟨v, hvM⟩)) * hε
  · obtain ⟨l, hl, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have ht : t = 0 := by
      have h' := h v hvM
      simp [hB.eq l v, hv l hl, hvv] at h'
      rcases h' with h' | h'
      · exact h'
      · rw [h'] at hε; simp at hε
    subst ht
    simp only [zero_smul, add_zero] at h ⊢
    exact hL.eq_zero l hl fun z hz => h z (hLle hz)

end IntegralForm
