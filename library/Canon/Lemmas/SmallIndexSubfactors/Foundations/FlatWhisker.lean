/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.Foundations.ConnectionTranspose

/-!
# Flat fields whiskered by a connection

A flat field between two connections from `L` to `M` gives one between their products with a
connection `γ` from `K` to `L` on the left, and only the zero field gives zero, as every vertex of
`L` is the lower end of an edge of `γ`. So multiplying by a connection on the left does not
decrease the dimensions of the spaces of morphisms.

## Main definitions

* `SmallIndexSubfactors.flatWhiskerLeft`: the linear map of flat fields.

## Main statements

* `SmallIndexSubfactors.finrank_hom_le_whiskerLeft`
* `SmallIndexSubfactors.finrank_flat_add_le_comp`,
  `SmallIndexSubfactors.finrank_hom_add_le_tensor`: two summands of a connection `a` with no
  morphism between them give two summands of `Y ⊗ a`.
* `SmallIndexSubfactors.finrank_hom_le_tensor`: so does one.
-/

open Matrix CategoryTheory MonoidalCategory
open Subfactor Subfactor.Connection
open scoped ComplexOrder

namespace SmallIndexSubfactors

variable {K L M : StringGraph}

/-- The product of the unit field of `γ` with a flat field from `δ` to `δ'` is flat. -/
theorem flat_whiskerLeft_mem (γ : Connection K L) {δ δ' : Connection L M}
    {c : Matrix δ'.E δ.E ℂ} (hc : c ∈ Flat δ δ') :
    (Matrix.of fun (f : (γ.comp δ').E) (e : (γ.comp δ).E) =>
      if f.1.1 = e.1.1 then c f.1.2 e.1.2 else 0) ∈ Flat (γ.comp δ) (γ.comp δ') := by
  refine ⟨fun f e h => ?_, ?_⟩
  · rw [Matrix.of_apply]
    split_ifs with h1
    · refine hc.1 _ _ fun h2 => h ⟨?_, h2.2⟩
      change γ.s f.1.1 = γ.s e.1.1
      rw [h1]
    · rfl
  · ext f e'
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    have hL : ∑ e : (γ.comp δ).E, (if f.1.1 = e.1.1 then c f.1.2 e.1.2 else 0) *
        (γ.comp δ).W e e' = γ.W f.1.1 e'.1.1 * ∑ e₂, c f.1.2 e₂ * δ.W e₂ e'.1.2 := by
      refine (sum_composable γ δ fun e₁ e₂ => (if f.1.1 = e₁ then c f.1.2 e₂ else 0) *
        (γ.W e₁ e'.1.1 * δ.W e₂ e'.1.2)).trans ?_
      rw [Finset.sum_eq_single f.1.1, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun e₂ _ => ?_
        rw [if_pos rfl]
        split_ifs with h
        · ring
        · rw [hc.1 _ _ fun h2 => h (f.2.trans h2.1), zero_mul, mul_zero]
      · intro e₁ _ he
        exact Finset.sum_eq_zero fun e₂ _ => by rw [if_neg (Ne.symm he), zero_mul, ite_self]
      · exact fun h => absurd (Finset.mem_univ _) h
    have hR : ∑ f' : (γ.comp δ').E, (γ.comp δ').W f f' *
        (if f'.1.1 = e'.1.1 then c f'.1.2 e'.1.2 else 0) =
        γ.W f.1.1 e'.1.1 * ∑ f₂, δ'.W f.1.2 f₂ * c f₂ e'.1.2 := by
      refine (sum_composable γ δ' fun f₁ f₂ => (γ.W f.1.1 f₁ * δ'.W f.1.2 f₂) *
        (if f₁ = e'.1.1 then c f₂ e'.1.2 else 0)).trans ?_
      rw [Finset.sum_eq_single e'.1.1, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun f₂ _ => ?_
        rw [if_pos rfl]
        split_ifs with h
        · ring
        · rw [hc.1 _ _ fun h2 => h (e'.2.trans h2.1.symm), mul_zero, mul_zero]
      · intro f₁ _ hf
        exact Finset.sum_eq_zero fun f₂ _ => by rw [if_neg hf, mul_zero, ite_self]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [hL, hR, Flat.sum_mul_W hc]

/-- The left whiskering of flat fields by a connection. -/
def flatWhiskerLeft (γ : Connection K L) (δ δ' : Connection L M) :
    Flat δ δ' →ₗ[ℂ] Flat (γ.comp δ) (γ.comp δ') where
  toFun c := ⟨_, flat_whiskerLeft_mem γ c.2⟩
  map_add' c c' := Subtype.ext (Matrix.ext fun f e => by
    change (if f.1.1 = e.1.1 then (c.1 + c'.1) f.1.2 e.1.2 else 0) =
      (if f.1.1 = e.1.1 then c.1 f.1.2 e.1.2 else 0) +
        (if f.1.1 = e.1.1 then c'.1 f.1.2 e.1.2 else 0)
    split_ifs <;> simp)
  map_smul' r c := Subtype.ext (Matrix.ext fun f e => by
    change (if f.1.1 = e.1.1 then (r • c.1) f.1.2 e.1.2 else 0) =
      r • (if f.1.1 = e.1.1 then c.1 f.1.2 e.1.2 else 0)
    split_ifs <;> simp)

/-- Whiskering is injective: every vertex of `L` is the lower end of an edge of `γ`. -/
theorem flatWhiskerLeft_injective (γ : Connection K L) (δ δ' : Connection L M) :
    Function.Injective (flatWhiskerLeft γ δ δ') := by
  intro c c' h
  refine Subtype.ext (Matrix.ext fun f₂ e₂ => ?_)
  by_cases hp : δ'.s f₂ = δ.s e₂ ∧ δ'.t f₂ = δ.t e₂
  · obtain ⟨g, hg⟩ : ∃ g, γ.t g = δ'.s f₂ := by
      by_contra hn
      push Not at hn
      have h1 := γ.sum_μ_s (δ'.s f₂)
      rw [Finset.sum_eq_zero fun g _ => if_neg (hn g)] at h1
      exact (mul_pos γ.dim_pos (L.μ_pos _)).ne h1
    have h1 := congrFun (congrFun (congrArg Subtype.val h) ⟨(g, f₂), hg⟩)
      ⟨(g, e₂), hg.trans hp.1⟩
    simpa [flatWhiskerLeft] using h1
  · rw [c.2.1 _ _ hp, c'.2.1 _ _ hp]

/-- Multiplying by a connection on the left does not decrease the dimension of a space of
morphisms. -/
theorem finrank_hom_le_whiskerLeft (hK : K.IsConnected) (γ δ δ' : ConnCat K) :
    Module.finrank ℂ (δ ⟶ δ') ≤ Module.finrank ℂ (γ ⊗ δ ⟶ γ ⊗ δ') := by
  have := Connection.finite_hom hK (γ ⊗ δ) (γ ⊗ δ')
  have := Module.Finite.equiv (homEquivFlat hK (γ ⊗ δ) (γ ⊗ δ'))
  refine LinearMap.finrank_le_finrank_of_injective
    (f := ((homEquivFlat hK (γ ⊗ δ) (γ ⊗ δ')).symm.toLinearMap ∘ₗ
      flatWhiskerLeft (K := K) (L := K) (M := K) γ δ δ') ∘ₗ (homEquivFlat hK δ δ').toLinearMap) ?_
  exact (homEquivFlat hK (γ ⊗ δ) (γ ⊗ δ')).symm.injective.comp
    ((flatWhiskerLeft_injective γ δ δ').comp (homEquivFlat hK δ δ').injective)

/-- The product of whiskered fields with an adjoint is the whiskered product. -/
theorem flatWhiskerLeft_conjTranspose_mul (γ : Connection K L) {δ δ' δ'' : Connection L M}
    (c : Flat δ' δ) (c' : Flat δ'' δ) :
    (flatWhiskerLeft γ δ' δ c).1ᴴ * (flatWhiskerLeft γ δ'' δ c').1 =
      Matrix.of fun (f : (γ.comp δ').E) (e : (γ.comp δ'').E) =>
        if f.1.1 = e.1.1 then (c.1ᴴ * c'.1) f.1.2 e.1.2 else 0 := by
  ext f e
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, flatWhiskerLeft, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply]
  refine (sum_composable γ δ fun g₁ g₂ => star (if g₁ = f.1.1 then c.1 g₂ f.1.2 else 0) *
    (if g₁ = e.1.1 then c'.1 g₂ e.1.2 else 0)).trans ?_
  rw [Finset.sum_eq_single f.1.1]
  · simp only [if_true, Matrix.mul_apply, Matrix.conjTranspose_apply]
    by_cases h : f.1.1 = e.1.1
    · simp only [if_pos h]
      refine Finset.sum_congr rfl fun g₂ _ => ?_
      split_ifs with h'
      · rfl
      · rw [c.2.1 g₂ f.1.2 fun hp => h' (f.2.trans hp.1.symm), star_zero, zero_mul]
    · simp only [if_neg h, mul_zero, ite_self, Finset.sum_const_zero]
  · intro g₁ _ hg
    exact Finset.sum_eq_zero fun g₂ _ => by rw [if_neg hg, star_zero, zero_mul, ite_self]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The whiskering of a non-zero field out of a connection with one pair of parallel edges out of
a vertex has its adjoint as a left inverse, up to a scalar. -/
theorem flatWhiskerLeft_conjTranspose_mul_self (hK : K.IsConnected) (o : K.V) (Y : Connection K K)
    {a b : Connection K K} (hb : ∑ x, b.count o x * b.count o x ≤ 1) (u : Flat b a) (hu : u ≠ 0) :
    ∃ r : ℂ, r ≠ 0 ∧ (flatWhiskerLeft Y b a u).1ᴴ * (flatWhiskerLeft Y b a u).1 =
      r • (1 : Matrix (Y.comp b).E (Y.comp b).E ℂ) := by
  obtain ⟨r, hr0, hr⟩ := exists_conjTranspose_mul_self_eq hK o hb u.2
    fun h => hu (Subtype.ext h)
  refine ⟨r, hr0, ?_⟩
  rw [flatWhiskerLeft_conjTranspose_mul, hr]
  refine Matrix.ext fun f e => ?_
  rw [Matrix.of_apply, Matrix.smul_apply, Matrix.smul_apply]
  by_cases h : f = e
  · subst h
    rw [if_pos rfl, Matrix.one_apply_eq, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne h, smul_zero]
    split_ifs with h'
    · rw [Matrix.one_apply_ne fun h2 => h (Subtype.ext (Prod.ext h' h2)), smul_zero]
    · rfl

/-- A non-zero flat field out of a connection `b` with one pair of parallel edges out of a vertex
makes the flat fields into `Y b` at most those into `Y a`. -/
theorem finrank_flat_le_comp (hK : K.IsConnected) (o : K.V) (X Y a b : Connection K K)
    (hb : ∑ x, b.count o x * b.count o x ≤ 1) (u : Flat b a) (hu : u ≠ 0) :
    Module.finrank ℂ (Flat X (Y.comp b)) ≤ Module.finrank ℂ (Flat X (Y.comp a)) := by
  obtain ⟨r, hr0, hUU⟩ := flatWhiskerLeft_conjTranspose_mul_self hK o Y hb u hu
  let U := flatWhiskerLeft Y b a u
  let F : Flat X (Y.comp b) →ₗ[ℂ] Flat X (Y.comp a) :=
    { toFun := fun p => ⟨U.1 * p.1, flat_mul_mem p.2 U.2⟩
      map_add' := fun p q => Subtype.ext (Matrix.mul_add _ _ _)
      map_smul' := fun t p => Subtype.ext (Matrix.mul_smul _ _ _) }
  refine LinearMap.finrank_le_finrank_of_injective (f := F)
    ((injective_iff_map_eq_zero F).2 fun p hp => Subtype.ext ?_)
  have h : U.1ᴴ * (U.1 * p.1) = 0 := by
    rw [show U.1 * p.1 = 0 from congrArg Subtype.val hp, Matrix.mul_zero]
  rw [← Matrix.mul_assoc, hUU, Matrix.smul_mul, Matrix.one_mul, smul_eq_zero] at h
  exact h.resolve_left hr0

/-- **Two orthogonal summands.** If `b` and `b'` have non-zero flat fields to `a`, each has at
most one pair of parallel edges out of a vertex `o` and there is none between them, then the
morphisms into `Y ⊗ b` and `Y ⊗ b'` add up to at most those into `Y ⊗ a`. -/
theorem finrank_flat_add_le_comp (hK : K.IsConnected) (o : K.V) (X Y a b b' : Connection K K)
    (hb : ∑ x, b.count o x * b.count o x ≤ 1) (hb' : ∑ x, b'.count o x * b'.count o x ≤ 1)
    (hbb' : ∑ x, b.count o x * b'.count o x = 0) (u : Flat b a) (hu : u ≠ 0) (v : Flat b' a)
    (hv : v ≠ 0) :
    Module.finrank ℂ (Flat X (Y.comp b)) + Module.finrank ℂ (Flat X (Y.comp b')) ≤
      Module.finrank ℂ (Flat X (Y.comp a)) := by
  obtain ⟨r, hr0, hUU⟩ := flatWhiskerLeft_conjTranspose_mul_self hK o Y hb u hu
  obtain ⟨r', hr0', hVV⟩ := flatWhiskerLeft_conjTranspose_mul_self hK o Y hb' v hv
  have hcross : u.1ᴴ * v.1 = 0 := by
    have h0 : Module.finrank ℂ (Flat b' b) = 0 :=
      Nat.eq_zero_of_le_zero ((Connection.finrank_flat_le_sum_count hK b' b o).trans hbb'.le)
    have : Subsingleton (Flat b' b) := Module.finrank_zero_iff.1 h0
    exact congrArg Subtype.val (Subsingleton.elim
      (⟨_, flat_mul_mem v.2 (Flat.conjTranspose_mem u.2)⟩ : Flat b' b) 0)
  have hcross' : v.1ᴴ * u.1 = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose (v.1ᴴ * u.1), Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hcross, Matrix.conjTranspose_zero]
  rw [← Module.finrank_prod]
  -- the linear map and its injectivity
  let U := flatWhiskerLeft Y b a u
  let V := flatWhiskerLeft Y b' a v
  let F : Flat X (Y.comp b) × Flat X (Y.comp b') →ₗ[ℂ] Flat X (Y.comp a) :=
    { toFun := fun p => ⟨U.1 * p.1.1 + V.1 * p.2.1,
        add_mem (flat_mul_mem p.1.2 U.2) (flat_mul_mem p.2.2 V.2)⟩
      map_add' := fun p q => Subtype.ext (by
        change U.1 * (p.1.1 + q.1.1) + V.1 * (p.2.1 + q.2.1) =
          U.1 * p.1.1 + V.1 * p.2.1 + (U.1 * q.1.1 + V.1 * q.2.1)
        rw [Matrix.mul_add, Matrix.mul_add]
        abel)
      map_smul' := fun t p => Subtype.ext (by
        change U.1 * (t • p.1.1) + V.1 * (t • p.2.1) = t • (U.1 * p.1.1 + V.1 * p.2.1)
        rw [Matrix.mul_smul, Matrix.mul_smul, smul_add]) }
  refine LinearMap.finrank_le_finrank_of_injective (f := F)
    ((injective_iff_map_eq_zero F).2 fun p hp => ?_)
  have hp' : U.1 * p.1.1 + V.1 * p.2.1 = 0 := congrArg Subtype.val hp
  have hUV := flatWhiskerLeft_conjTranspose_mul Y u v
  have hVU := flatWhiskerLeft_conjTranspose_mul Y v u
  rw [hcross] at hUV
  rw [hcross'] at hVU
  have hzero : ∀ {δ δ' : Connection K K},
      (Matrix.of fun (f : (Y.comp δ).E)
        (e : (Y.comp δ').E) =>
        if f.1.1 = e.1.1 then (0 : Matrix δ.E δ'.E ℂ) f.1.2 e.1.2 else 0) = 0 := fun {δ δ'} =>
    Matrix.ext fun f e => by rw [Matrix.of_apply, Matrix.zero_apply, ite_self]; rfl
  rw [hzero] at hUV hVU
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · have h := congrArg (U.1ᴴ * ·) hp'
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_zero] at h
    rw [hUU, hUV, Matrix.zero_mul, add_zero, Matrix.smul_mul, Matrix.one_mul, smul_eq_zero] at h
    exact h.resolve_left hr0
  · have h := congrArg (V.1ᴴ * ·) hp'
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_zero] at h
    rw [hVU, hVV, Matrix.zero_mul, zero_add, Matrix.smul_mul, Matrix.one_mul, smul_eq_zero] at h
    exact h.resolve_left hr0'

/-- `SmallIndexSubfactors.finrank_flat_add_le_comp` for morphisms of connections. -/
theorem finrank_hom_add_le_tensor (hK : K.IsConnected) (o : K.V) (X Y a b b' : ConnCat K)
    (hb : ∑ x, Connection.count (K := K) (L := K) b o x *
      Connection.count (K := K) (L := K) b o x ≤ 1)
    (hb' : ∑ x, Connection.count (K := K) (L := K) b' o x *
      Connection.count (K := K) (L := K) b' o x ≤ 1)
    (hbb' : ∑ x, Connection.count (K := K) (L := K) b o x *
      Connection.count (K := K) (L := K) b' o x = 0)
    (u : Flat (K := K) (L := K) b a) (hu : u ≠ 0) (v : Flat (K := K) (L := K) b' a) (hv : v ≠ 0) :
    Module.finrank ℂ (X ⟶ Y ⊗ b) + Module.finrank ℂ (X ⟶ Y ⊗ b') ≤
      Module.finrank ℂ (X ⟶ Y ⊗ a) := by
  rw [(homEquivFlat hK X (Y ⊗ b)).finrank_eq, (homEquivFlat hK X (Y ⊗ b')).finrank_eq,
    (homEquivFlat hK X (Y ⊗ a)).finrank_eq]
  exact finrank_flat_add_le_comp hK o X Y a b b' hb hb' hbb' u hu v hv

/-- `SmallIndexSubfactors.finrank_flat_le_comp` for morphisms of connections. -/
theorem finrank_hom_le_tensor (hK : K.IsConnected) (o : K.V) (X Y a b : ConnCat K)
    (hb : ∑ x, Connection.count (K := K) (L := K) b o x *
      Connection.count (K := K) (L := K) b o x ≤ 1)
    (h : 0 < Module.finrank ℂ (b ⟶ a)) :
    Module.finrank ℂ (X ⟶ Y ⊗ b) ≤ Module.finrank ℂ (X ⟶ Y ⊗ a) := by
  have := Connection.finite_hom hK b a
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.1 h
  have hu := (homEquivFlat hK b a).map_ne_zero_iff.2 hf
  rw [(homEquivFlat hK X (Y ⊗ b)).finrank_eq, (homEquivFlat hK X (Y ⊗ a)).finrank_eq]
  exact finrank_flat_le_comp hK o X Y a b hb _ hu

end SmallIndexSubfactors
