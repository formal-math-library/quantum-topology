/-
Unimodular submodules of an integral form.
-/
import Canon.Lemmas.SimplyConnectedFour.Isometry.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Unimodular submodules

A submodule on which the form is unimodular splits off: every vector is the sum of one of the
submodule and one orthogonal to it.  Removing a hyperbolic pair or a vector of square `±1` keeps
unimodularity, and an isometry fixing the orthogonal and the removed vectors fixes the larger
orthogonal.

## Main definitions

* `IntegralForm.IsUnimodularSub`: the form is unimodular on the submodule.

## Main results

* `IntegralForm.IsUnimodularSub.exists_split`: the splitting.
* `IntegralForm.IsUnimodularSub.fixes_of`: isometries fixing the orthogonal move along it.
* `IntegralForm.IsUnimodularSub.inf_perp_unit`, `IntegralForm.IsUnimodularSub.inf_perp_pair`:
  removing a summand.
* `IntegralForm.IsUnimodularSub.exists_characteristic`: characteristic vectors.
* `IntegralForm.IsUnimodularSub.exists_dualBasis`: dual families.
-/

namespace IntegralForm

variable {V : Type*} [AddCommGroup V] {B : LinearMap.BilinForm ℤ V} {L : Submodule ℤ V}
  {u w v z : V} {g : V ≃ₗ[ℤ] V}

/-- The form is unimodular on the submodule. -/
structure IsUnimodularSub (B : LinearMap.BilinForm ℤ V) (L : Submodule ℤ V) : Prop where
  exists_eq : ∀ φ : L →ₗ[ℤ] ℤ, ∃ c ∈ L, ∀ x : L, φ x = B c x
  eq_zero : ∀ x ∈ L, (∀ y ∈ L, B x y = 0) → x = 0

/-- A unimodular form is unimodular on everything. -/
theorem isUnimodularSub_top (hU : Function.Bijective fun x => B x) : IsUnimodularSub B ⊤ := by
  refine ⟨fun φ => ?_, fun x _ h => hU.1 (LinearMap.ext fun y => by simpa using h y trivial)⟩
  obtain ⟨c, hc⟩ := hU.2 (φ ∘ₗ (Submodule.topEquiv (R := ℤ) (M := V)).symm.toLinearMap)
  exact ⟨c, trivial, fun x => (LinearMap.congr_fun hc x.1).symm⟩

/-- A form on everything which is unimodular has no kernel. -/
theorem eq_zero_of_forall (hU : Function.Bijective fun x => B x) (h : ∀ y, B v y = 0) : v = 0 :=
  hU.1 (LinearMap.ext fun y => by simpa using h y)

/-- **The splitting.** -/
theorem IsUnimodularSub.exists_split (hL : IsUnimodularSub B L) (y : V) :
    ∃ y₀ ∈ L, y - y₀ ∈ perp B (L : Set V) := by
  obtain ⟨c, hc, h⟩ := hL.exists_eq ((B y).comp L.subtype)
  exact ⟨c, hc, fun x hx => by simpa [sub_eq_zero] using h ⟨x, hx⟩⟩

/-- A vector orthogonal to the orthogonal of a unimodular submodule lies in it. -/
theorem IsUnimodularSub.mem_of_perp_perp (hL : IsUnimodularSub B L) (hB : B.IsSymm)
    (hU : Function.Bijective fun x => B x) (h : ∀ z ∈ perp B (L : Set V), B v z = 0) : v ∈ L := by
  obtain ⟨v₀, hv₀, hv⟩ := hL.exists_split v
  suffices v - v₀ = 0 by rwa [sub_eq_zero.1 this]
  refine eq_zero_of_forall hU fun y => ?_
  obtain ⟨y₀, hy₀, hy⟩ := hL.exists_split y
  have h₁ : B (v - v₀) y₀ = 0 := hv y₀ hy₀
  have h₂ : B (v - v₀) (y - y₀) = 0 := by
    have e : B v₀ (y - y₀) = 0 := (hB.eq _ _).trans (hy v₀ hv₀)
    rw [map_sub B v v₀, LinearMap.sub_apply, h _ hy, e, sub_zero]
  rw [← add_sub_cancel y₀ y, map_add, h₁, h₂, add_zero]

/-- An isometry fixing the orthogonal of a unimodular submodule moves vectors along it. -/
theorem IsUnimodularSub.fixes_of (hL : IsUnimodularSub B L) (hB : B.IsSymm)
    (hU : Function.Bijective fun x => B x) (hg : g ∈ isometries B)
    (h : ∀ z ∈ perp B (L : Set V), g z = z) : Fixes B L g := by
  refine ⟨h, fun y => ?_⟩
  obtain ⟨y₀, hy₀, hy⟩ := hL.exists_split y
  have e : g y - y = g y₀ - y₀ := by
    have h' := h _ hy
    rw [map_sub] at h'
    linear_combination (norm := abel) h'
  rw [e]
  refine L.sub_mem (hL.mem_of_perp_perp hB hU fun z hz => ?_) hy₀
  have h' := hg y₀ z
  rw [h z hz] at h'
  rw [h', hB.eq y₀ z, hz y₀ hy₀]

/-- Removing a vector of square `±1`. -/
theorem IsUnimodularSub.inf_perp_unit (hL : IsUnimodularSub B L) {ε : ℤ}
    (hε : ε * ε = 1) (hv : v ∈ L) (hvv : B v v = ε) :
    IsUnimodularSub B (L ⊓ perp B {v}) := by
  have hp : ∀ y ∈ L, y - (ε * B y v) • v ∈ L ⊓ perp B {v} := fun y hy =>
    ⟨L.sub_mem hy (L.smul_mem _ hv), by
      intro z hz
      rw [Set.mem_singleton_iff.1 hz]
      simp [hvv, mul_right_comm, hε]⟩
  let P : L →ₗ[ℤ] ↥(L ⊓ perp B {v}) :=
    { toFun := fun y => ⟨_, hp y y.2⟩
      map_add' := fun a b => Subtype.ext (by simp; module)
      map_smul' := fun c a => Subtype.ext (by simp; module) }
  refine ⟨fun φ => ?_, fun x hx h => hL.eq_zero x hx.1 fun y hy => ?_⟩
  · obtain ⟨c, hc, h⟩ := hL.exists_eq (φ ∘ₗ P)
    refine ⟨c, ⟨hc, ?_⟩, fun x => ?_⟩
    · intro z hz
      rw [Set.mem_singleton_iff.1 hz]
      have h' := h ⟨v, hv⟩
      have hP : P ⟨v, hv⟩ = 0 := Subtype.ext (by simp [P, hvv, hε])
      simpa [hP] using h'.symm
    · have h' := h ⟨x.1, x.2.1⟩
      have hP : P ⟨x.1, x.2.1⟩ = x := Subtype.ext (by simp [P, x.2.2 v rfl])
      simpa [hP] using h'
  · have h' := h _ (hp y hy)
    simpa [hx.2 v rfl] using h'

/-- Removing a hyperbolic pair. -/
theorem IsUnimodularSub.inf_perp_pair (hL : IsUnimodularSub B L) (hB : B.IsSymm)
    (hp : IsPair B u w) (hu : u ∈ L) (hw : w ∈ L) :
    IsUnimodularSub B (L ⊓ perp B {u, w}) := by
  have hwu : B w u = 1 := (hp.symm hB).pairing
  have hq : ∀ y ∈ L, y - B y w • u - B y u • w ∈ L ⊓ perp B {u, w} := fun y hy =>
    ⟨L.sub_mem (L.sub_mem hy (L.smul_mem _ hu)) (L.smul_mem _ hw), by
      rintro z (rfl | rfl) <;> simp [hp.left, hp.right, hp.pairing, hwu]⟩
  let P : L →ₗ[ℤ] ↥(L ⊓ perp B {u, w}) :=
    { toFun := fun y => ⟨_, hq y y.2⟩
      map_add' := fun a b => Subtype.ext (by simp; module)
      map_smul' := fun c a => Subtype.ext (by simp; module) }
  refine ⟨fun φ => ?_, fun x hx h => hL.eq_zero x hx.1 fun y hy => ?_⟩
  · obtain ⟨c, hc, h⟩ := hL.exists_eq (φ ∘ₗ P)
    refine ⟨c, ⟨hc, ?_⟩, fun x => ?_⟩
    · intro z hz
      have hz' : z ∈ L := by rcases hz with rfl | rfl <;> assumption
      have hP : P ⟨z, hz'⟩ = 0 := by
        rcases hz with rfl | rfl <;>
          exact Subtype.ext (by simp [P, hp.left, hp.right, hp.pairing, hwu])
      simpa [hP] using (h ⟨z, hz'⟩).symm
    · have h' := h ⟨x.1, x.2.1⟩
      have hP : P ⟨x.1, x.2.1⟩ = x :=
        Subtype.ext (by simp [P, x.2.2 u (Or.inl rfl), x.2.2 w (Or.inr rfl)])
      simpa [hP] using h'
  · have h' := h _ (hq y hy)
    simpa [hx.2 u (Or.inl rfl), hx.2 w (Or.inr rfl)] using h'

/-- An isometry fixing the orthogonal of `L` and a vector of square `±1` in `L` fixes the
orthogonal of the rest. -/
theorem IsUnimodularSub.fixes_inf_unit (hL : IsUnimodularSub B L) (hB : B.IsSymm)
    (hU : Function.Bijective fun x => B x) (hg : g ∈ isometries B) (hgL : Fixes B L g) {ε : ℤ}
    (hε : ε * ε = 1) (hv : v ∈ L) (hvv : B v v = ε) (hgv : g v = v) :
    Fixes B (L ⊓ perp B {v}) g := by
  refine (hL.inf_perp_unit hε hv hvv).fixes_of hB hU hg fun z hz => ?_
  have h : z - (ε * B z v) • v ∈ perp B (L : Set V) := fun y hy => by
    have h' := hz (y - (ε * B y v) • v) ⟨L.sub_mem hy (L.smul_mem _ hv), by
      rintro a (rfl : a = v)
      simp [hvv, mul_right_comm, hε]⟩
    simp only [map_sub, map_smul, smul_eq_mul, LinearMap.sub_apply, LinearMap.smul_apply] at h' ⊢
    rw [hB.eq v y]
    linarith
  have h' := hgL.1 _ h
  rwa [map_sub, map_zsmul, hgv, sub_left_inj] at h'

/-- An isometry fixing the orthogonal of `L` and a hyperbolic pair in `L` fixes the orthogonal
of the rest. -/
theorem IsUnimodularSub.fixes_inf_pair (hL : IsUnimodularSub B L) (hB : B.IsSymm)
    (hU : Function.Bijective fun x => B x) (hg : g ∈ isometries B) (hgL : Fixes B L g)
    (hp : IsPair B u w) (hu : u ∈ L) (hw : w ∈ L) (hgu : g u = u) (hgw : g w = w) :
    Fixes B (L ⊓ perp B {u, w}) g := by
  refine (hL.inf_perp_pair hB hp hu hw).fixes_of hB hU hg fun z hz => ?_
  have h : z - B z w • u - B z u • w ∈ perp B (L : Set V) := fun y hy => by
    have h' := hz (y - B y w • u - B y u • w)
      ⟨L.sub_mem (L.sub_mem hy (L.smul_mem _ hu)) (L.smul_mem _ hw), by
        rintro a (rfl | rfl) <;> simp [hp.left, hp.right, hp.pairing, (hp.symm hB).pairing]⟩
    simp only [map_sub, map_smul, smul_eq_mul, LinearMap.sub_apply, LinearMap.smul_apply] at h' ⊢
    rw [hB.eq u y, hB.eq w y]
    linarith
  have h' := hgL.1 _ h
  rwa [map_sub, map_sub, map_zsmul, map_zsmul, hgu, hgw, sub_left_inj, sub_left_inj] at h'

variable [Module.Free ℤ V] [Module.Finite ℤ V]

/-- **Characteristic vectors.** -/
theorem IsUnimodularSub.exists_characteristic (hL : IsUnimodularSub B L) (hB : B.IsSymm) :
    ∃ c ∈ L, ∀ x ∈ L, Even (B c x - B x x) := by
  let b := Module.Free.chooseBasis ℤ L
  obtain ⟨c, hc, h⟩ := hL.exists_eq (b.constr ℤ fun i => B (b i) (b i))
  refine ⟨c, hc, fun x hx => ?_⟩
  suffices ∀ s ∈ Submodule.span ℤ (Set.range b), Even (B c (s : L) - B (s : V) s) from
    this ⟨x, hx⟩ (by rw [b.span_eq]; trivial)
  intro s hs
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨i, rfl⟩ := hs
    rw [← h (b i), b.constr_basis, sub_self]
    exact Even.zero
  | zero => simp
  | add a a' _ _ ha ha' =>
    have e : B c ((a + a' : L) : V) - B ((a + a' : L) : V) (a + a' : L) =
        (B c a - B (a : V) a) + (B c a' - B (a' : V) a') - (B (a : V) a' + B (a : V) a') := by
      simp [hB.eq (a' : V) a]
      ring
    rw [e]
    exact (ha.add ha').sub ⟨_, rfl⟩
  | smul k a _ ha =>
    have e : B c ((k • a : L) : V) - B ((k • a : L) : V) (k • a : L) =
        k * (B c a - B (a : V) a) - (k * (k - 1)) * B (a : V) a := by
      simp
      ring
    rw [e]
    exact (ha.mul_left k).sub (((Int.even_mul_pred_self k)).mul_right _)

/-- **Dual families**: a family of `L` and the dual one, which spans. -/
theorem IsUnimodularSub.exists_dualBasis (hL : IsUnimodularSub B L) :
    ∃ b c : Fin (Module.finrank ℤ L) → V, (∀ i, b i ∈ L) ∧ (∀ i, c i ∈ L) ∧
      (∀ i j, B (c i) (b j) = if i = j then 1 else 0) ∧
      ∀ z, (∀ i, B (c i) z = 0) → ∀ x ∈ L, B x z = 0 := by
  classical
  let b := Module.finBasis ℤ L
  choose c hc h using fun i => hL.exists_eq (b.coord i)
  have hexp : ∀ x ∈ L, x = ∑ i, B x (b i : V) • c i := fun x hx => by
    refine sub_eq_zero.1 (hL.eq_zero _ (L.sub_mem hx (L.sum_mem fun i _ => L.smul_mem _ (hc i)))
      fun y hy => ?_)
    have hy' : (⟨y, hy⟩ : L) = ∑ i, B (c i) y • b i := by
      conv_lhs => rw [← b.sum_repr ⟨y, hy⟩]
      exact Finset.sum_congr rfl fun i _ => by rw [← h i ⟨y, hy⟩]; rfl
    have hxy : B x y = ∑ i, B (c i) y * B x (b i : V) := by
      have e : y = ∑ i, B (c i) y • (b i : V) := by simpa using congrArg Subtype.val hy'
      conv_lhs => rw [e]
      simp
    simp [hxy, map_sum, LinearMap.sum_apply, mul_comm]
  refine ⟨fun i => b i, c, fun i => (b i).2, hc, fun i j => ?_, fun z hz x hx => ?_⟩
  · rw [← h i (b j)]
    simp [Finsupp.single_apply, eq_comm]
  · rw [hexp x hx]
    simp [map_sum, LinearMap.sum_apply, hz]

end IntegralForm
