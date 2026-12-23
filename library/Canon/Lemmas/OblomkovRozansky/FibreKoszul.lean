/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Contraction
import Canon.Lemmas.MatrixFactorization.RegularRetraction
import Canon.OblomkovRozansky.BorelProduct

/-!
# Koszul factors on the fibre of the Knörrer reduction

A factorization on the product of a space with the fibre `𝔫` of the Knörrer reduction may have
operators whose anticommutators with the differential are the entries of `A - Ad_g Y` above the
diagonal.  Then the maps from the fibre retract to the values where all these entries vanish, modulo
the images of the operators.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `FurtherTheory.zeroFibre`: the point of the fibre where the entries vanish.
* `FurtherTheory.IsFibreKoszul`: there are such operators.

## Main results

* `FurtherTheory.IsFibreKoszul.exists_isRetraction`: the deformation retraction.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

/-! ### Homotopies in succession -/

section Homotopy

variable {M N ι : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- The operator to which a homotopy contracts the identity. -/
def homotopyRetract (d k : Module.End ℂ M) : Module.End ℂ M :=
  1 - (d * k + k * d)

theorem homotopyRetract_apply (d k : Module.End ℂ M) (v : M) :
    homotopyRetract d k v = v - (d (k v) + k (d v)) :=
  rfl

theorem homotopyRetract_mul {d : Module.End ℂ M} {c : ℂ} (h : ∀ v, d (d v) = c • v)
    (k : Module.End ℂ M) : homotopyRetract d k * d = d * homotopyRetract d k :=
  LinearMap.ext fun v => by
    simp only [Module.End.mul_apply, homotopyRetract_apply, map_sub, map_add, h, map_smul]
    abel

/-- Several homotopies in succession. -/
def listHomotopy (d : Module.End ℂ M) (k : ι → Module.End ℂ M) : List ι → Module.End ℂ M
  | [] => 0
  | b :: l => k b + homotopyRetract d (k b) * listHomotopy d k l

theorem homotopyRetract_listHomotopy {d : Module.End ℂ M} {c : ℂ} (h : ∀ v, d (d v) = c • v)
    (k : ι → Module.End ℂ M) (l : List ι) :
    homotopyRetract d (listHomotopy d k l) = (l.map fun b => homotopyRetract d (k b)).prod := by
  induction l with
  | nil => simp [listHomotopy, homotopyRetract]
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    exact one_sub_anticommutator_mul rfl (homotopyRetract_mul h (k b)) _

/-- If a projection kills all the homotopies, then it kills them in succession. -/
theorem apply_listHomotopy {d : Module.End ℂ M} {d' : Module.End ℂ N} {p : M →ₗ[ℂ] N}
    (hp : ∀ v, p (d v) = d' (p v)) {k : ι → Module.End ℂ M} (hk : ∀ b v, p (k b v) = 0)
    (l : List ι) (v : M) : p (listHomotopy d k l v) = 0 := by
  induction l with
  | nil => exact map_zero p
  | cons b l ih =>
    rw [listHomotopy, LinearMap.add_apply, Module.End.mul_apply, homotopyRetract_apply, map_add,
      map_sub, map_add, hp, hk, hk, hk, ih, map_zero, add_zero, sub_zero, add_zero]

/-- A homotopy that a projection kills, and that contracts to an operator which is zero on the
kernel of the projection, gives a deformation retraction. -/
theorem homotopyRetract_section {d h : Module.End ℂ M} {c : ℂ} (hd : ∀ v, d (d v) = c • v)
    {p : M →ₗ[ℂ] N} {i : N →ₗ[ℂ] M} {d' : Module.End ℂ N} (hp : ∀ v, p (d v) = d' (p v))
    (hi : ∀ w, p (i w) = w) (hh : ∀ v, p (h v) = 0)
    (h₀ : ∀ v, p v = 0 → homotopyRetract d h v = 0) :
    (∀ w, p (homotopyRetract d h (i w)) = w) ∧
      (∀ w, homotopyRetract d h (i (d' w)) = d (homotopyRetract d h (i w))) ∧
      ∀ v, v - homotopyRetract d h (i (p v)) = d (h v) + h (d v) := by
  have e (v w : M) (h' : p v = p w) : homotopyRetract d h v = homotopyRetract d h w :=
    sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h₀ _ ((map_sub _ _ _).trans (sub_eq_zero.2 h'))))
  refine ⟨fun w => ?_, fun w => ?_, fun v => ?_⟩
  · rw [homotopyRetract_apply, map_sub, map_add, hp, hh, hh, hi, map_zero, add_zero, sub_zero]
  · refine (e _ (d (i w)) ?_).trans (LinearMap.congr_fun (homotopyRetract_mul hd h) (i w))
    rw [hi, hp, hi]
  · rw [e _ v (hi _), homotopyRetract_apply, sub_sub_cancel]

/-- A product of operators that anticommute with `x` anticommutes with it up to a sign. -/
theorem prod_map_apply_of_anticommute {x : Module.End ℂ M} {k : ι → Module.End ℂ M} {l : List ι}
    (h : ∀ b ∈ l, ∀ v, k b (x v) = -x (k b v)) (v : M) :
    (l.map k).prod (x v) = (-1 : ℂ) ^ l.length • x ((l.map k).prod v) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, Module.End.mul_apply,
      ih fun c hc => h c (List.mem_cons_of_mem b hc), map_smul, h b List.mem_cons_self,
      List.length_cons, pow_succ, mul_neg_one, neg_smul, smul_neg]

/-- A product of anticommuting operators is zero on the images of its factors. -/
theorem prod_map_apply_eq_zero {k : ι → Module.End ℂ M} (h : ∀ a b v, k a (k b v) = -k b (k a v))
    {l : List ι} {b : ι} (hb : b ∈ l) (v : M) : (l.map k).prod (k b v) = 0 := by
  induction l with
  | nil => cases hb
  | cons c l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rcases List.mem_cons.1 hb with rfl | hb
    · have h' : (2 : ℂ) • k b (k b ((l.map k).prod v)) = 0 :=
        (two_smul ℂ _).trans (eq_neg_iff_add_eq_zero.1 (h b b _))
      rw [prod_map_apply_of_anticommute fun c _ => h c b, map_smul,
        (smul_eq_zero.1 h').resolve_left two_ne_zero, smul_zero]
    · rw [ih hb, map_zero]

variable {Z : Type*} {R : Subalgebra ℂ (Z → ℂ)} {d : Z → Module.End ℂ M}

theorem homotopyRetract_mem (hd : ∀ v, (fun z => d z v) ∈ regularMaps R M) {k : Z → Module.End ℂ M}
    (hk : ∀ v, (fun z => k z v) ∈ regularMaps R M) (v : M) :
    (fun z => homotopyRetract (d z) (k z) v) ∈ regularMaps R M :=
  sub_mem (const_mem_regularMaps v) (add_mem (pointwise_mem_regularMaps hd (hk v))
    (pointwise_mem_regularMaps hk (hd v)))

theorem listHomotopy_mem (hd : ∀ v, (fun z => d z v) ∈ regularMaps R M)
    {k : ι → Z → Module.End ℂ M} (hk : ∀ b v, (fun z => k b z v) ∈ regularMaps R M) (l : List ι)
    (v : M) : (fun z => listHomotopy (d z) (fun b => k b z) l v) ∈ regularMaps R M := by
  induction l with
  | nil => exact (regularMaps R M).zero_mem
  | cons b l ih =>
    exact add_mem (hk b v) (pointwise_mem_regularMaps (homotopyRetract_mem hd (hk b)) ih)

end Homotopy

/-! ### The zeros of the entries -/

variable {n : ℕ}

/-- The point of the fibre where all the entries vanish: the part of `Ad_g Y` above the diagonal. -/
def zeroFibre (r : ReducedPoint n) : strictUpper n :=
  ⟨Matrix.of fun i j => if i < j then (r.g.val * r.Y * (r.g⁻¹).val) i j else 0,
    fun _ _ h => if_neg h.not_gt⟩

theorem fibreGap_zeroFibre (b : Root n 1) (r : ReducedPoint n) : fibreGap b r (zeroFibre r) = 0 :=
  sub_eq_zero.2 (if_pos b.row_lt_col)

theorem comp_zeroFibre_mem {a : strictUpper n → ℂ} (ha : a ∈ strictRing n) :
    (fun r => a (zeroFibre r)) ∈ reducedRing n := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    by_cases h : i < j
    · have h' := neg_mem (comp_prodRing_mem
        (φ := fun r : ReducedPoint n => (r, (0 : strictUpper n))) (fibreGap_mem ⟨0, i, j, h⟩)
        (fun _ => id) fun b _ => Subalgebra.algebraMap_mem _ (b 0))
      refine (congrArg (· ∈ reducedRing n) (funext fun r => ?_)).mp h'
      show -(0 - (r.g.val * r.Y * (r.g⁻¹).val) i j) = if i < j then _ else 0
      rw [if_pos h, zero_sub, neg_neg]
    · refine (congrArg (· ∈ reducedRing n) (funext fun r => ?_)).mp (Subalgebra.zero_mem _)
      exact (if_neg h).symm
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The projection to the zeros of several entries. -/
def dropList (r : ReducedPoint n) : List (Root n 1) → strictUpper n → strictUpper n
  | [], A => A
  | b :: l, A => dropList r l (dropFibre b r A)

theorem fibreGap_dropList (b : Root n 1) (r : ReducedPoint n) (l : List (Root n 1))
    (A : strictUpper n) : fibreGap b r (dropList r l A) = if b ∈ l then 0 else fibreGap b r A := by
  induction l generalizing A with
  | nil => simp [dropList]
  | cons c l ih =>
    rw [dropList, ih, fibreGap_dropFibre]
    by_cases h : b = c <;> by_cases h' : b ∈ l <;> simp [h, h']

theorem dropList_univ (r : ReducedPoint n) (A : strictUpper n) :
    dropList r Finset.univ.toList A = zeroFibre r :=
  ext_fibreGap (r := r) fun b => by
    rw [fibreGap_dropList, fibreGap_zeroFibre, if_pos (Finset.mem_toList.2 (Finset.mem_univ b))]

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- The value at the zero of the entries, followed by a linear map. -/
def zeroValue (q : W →ₗ[ℂ] W') (r : ReducedPoint n) : fibreMaps n W →ₗ[ℂ] W' :=
  q ∘ₗ LinearMap.proj (zeroFibre r) ∘ₗ Submodule.subtype _

/-- The product of an entry and a vector. -/
def gapMap (c : Root n 1) (r : ReducedPoint n) (w : W) : fibreMaps n W :=
  ⟨fun A => fibreGap c r A • w, smul_mem_regularMaps
    (section_mem_of_mem_prodRing (fibreGap_mem c) r) (const_mem_regularMaps w)⟩

theorem fibreQuotient_gapMap (b c : Root n 1) (r : ReducedPoint n) (w : W) :
    fibreQuotient b r (gapMap c r w) = if c = b then constFibre W w else 0 := by
  refine fibreQuotient_eq fun A => ?_
  show _ = fibreGap c r A • w - fibreGap c r (dropFibre b r A) • w
  rw [fibreGap_dropFibre]
  split_ifs with e
  · subst e
    rw [zero_smul, sub_zero]
    rfl
  · rw [sub_self]
    exact smul_zero _

/-! ### The retraction -/

/-- The differential `D` on a product with the fibre over the points `ρ z` of the reduced space has
the operators `k`, whose anticommutators with it are the entries of `A - Ad_g Y` above the
diagonal. -/
structure IsFibreKoszul {Z : Type*} (R : Subalgebra ℂ (Z → ℂ)) (ρ : Z → ReducedPoint n)
    (D : Z × strictUpper n → Module.End ℂ W) (k : Root n 1 → Module.End ℂ W) (φ : Z → ℂ) :
    Prop where
  point_mem : ∀ a ∈ reducedRing n, (fun z => a (ρ z)) ∈ R
  diff_mem : ∀ w, (fun q => D q w) ∈ regularMaps (prodRing R (strictRing n)) W
  diff_diff : ∀ q w, D q (D q w) = φ q.1 • w
  anticommute : ∀ a b w, k a (k b w) = -k b (k a w)
  gap : ∀ q b w, D q (k b w) + k b (D q w) = fibreGap b (ρ q.1) q.2 • w

namespace IsFibreKoszul

variable {Z : Type*} {R : Subalgebra ℂ (Z → ℂ)} {ρ : Z → ReducedPoint n}
  {D : Z × strictUpper n → Module.End ℂ W} {k : Root n 1 → Module.End ℂ W} {φ : Z → ℂ}
  (f : IsFibreKoszul R ρ D k φ)

/-- The differential on the maps from the fibre. -/
abbrev diff : Z → Module.End ℂ (fibreMaps n W) :=
  fibreOperator f.diff_mem

theorem diff_apply_apply (z : Z) (u : fibreMaps n W) : f.diff z (f.diff z u) = φ z • u :=
  Subtype.ext (funext fun A => f.diff_diff (z, A) (u.1 A))

/-- The differential of a vector, as a map from the fibre. -/
def values (z : Z) : W →ₗ[ℂ] fibreMaps n W where
  toFun w := ⟨fun A => D (z, A) w, section_vec_mem_regularMaps (f.diff_mem w) z⟩
  map_add' v w := Subtype.ext (funext fun A => map_add (D (z, A)) v w)
  map_smul' c w := Subtype.ext (funext fun A => map_smul (D (z, A)) c w)

/-- The differential, divided by an entry. -/
def quotient (b : Root n 1) (z : Z) (A : strictUpper n) : Module.End ℂ W :=
  (LinearMap.proj A ∘ₗ Submodule.subtype _) ∘ₗ fibreQuotient b (ρ z) ∘ₗ f.values z

theorem quotient_add (b c : Root n 1) (z : Z) (A : strictUpper n) (w : W) :
    f.quotient b z A (k c w) + k c (f.quotient b z A w) = if c = b then w else 0 := by
  have e : f.values z (k c w) + fibreMap (k c) (f.values z w) = gapMap c (ρ z) w :=
    Subtype.ext (funext fun A => f.gap (z, A) c w)
  have h := (congrArg (fibreQuotient b (ρ z)) e).trans (fibreQuotient_gapMap b c (ρ z) w)
  rw [map_add, fibreQuotient_fibreMap] at h
  refine (congrArg (fun v : fibreMaps n W => v.1 A) h).trans ?_
  split_ifs <;> rfl

/-- Division by an entry, followed by its operator. -/
def contraction (_ : IsFibreKoszul R ρ D k φ) (b : Root n 1) (z : Z) :
    Module.End ℂ (fibreMaps n W) :=
  fibreMap (k b) ∘ₗ fibreQuotient b (ρ z)

theorem contraction_mem (b : Root n 1) (u : fibreMaps n W) :
    (fun z => f.contraction b z u) ∈ regularMaps R (fibreMaps n W) :=
  linearMap_comp_mem_regularMaps (fibreMap (k b))
    (comp_mem_regularMaps ρ (fun _ => f.point_mem _) (fibreQuotient_mem u))

/-- The contraction takes the values where the entry vanishes. -/
theorem homotopyRetract_contraction (b : Root n 1) (z : Z) (u : fibreMaps n W)
    (A : strictUpper n) : (homotopyRetract (f.diff z) (f.contraction b z) u).1 A =
      f.quotient b z A (k b (u.1 (dropFibre b (ρ z) A))) := by
  set q := fibreQuotient b (ρ z) u with hq
  have hq' := fibreGap_smul_fibreQuotient (a := b) (ρ z) u
  let v : fibreMaps n W := ⟨fun A => f.quotient b z A (u.1 (dropFibre b (ρ z) A)),
    pointwise_mem_regularMaps (fun w => (fibreQuotient b (ρ z) (f.values z w)).2)
      (fibreDrop b (ρ z) u).2⟩
  have e : fibreQuotient b (ρ z) (f.diff z u) = f.diff z q + v := by
    refine fibreQuotient_eq fun A => ?_
    have h := fibreGap_smul_fibreQuotient (a := b) (ρ z)
      (f.values z (u.1 (dropFibre b (ρ z) A))) A
    show fibreGap b (ρ z) A • (D (z, A) (q.1 A) + (fibreQuotient b (ρ z)
      (f.values z (u.1 (dropFibre b (ρ z) A)))).1 A) = D (z, A) (u.1 A) -
        D (z, dropFibre b (ρ z) A) (u.1 (dropFibre b (ρ z) A))
    rw [smul_add, h, ← map_smul, hq', map_sub]
    exact sub_add_sub_cancel _ _ _
  have h₁ := f.gap (z, A) b (q.1 A)
  have h₂ := f.quotient_add b b z A (u.1 (dropFibre b (ρ z) A))
  rw [if_pos rfl] at h₂
  show u.1 A - (D (z, A) (k b (q.1 A)) + k b ((fibreQuotient b (ρ z) (f.diff z u)).1 A)) = _
  rw [e]
  show u.1 A - (D (z, A) (k b (q.1 A)) + k b (D (z, A) (q.1 A) +
    f.quotient b z A (u.1 (dropFibre b (ρ z) A)))) = _
  rw [map_add, ← add_assoc, h₁, hq', eq_sub_of_add_eq h₂]
  abel

/-- The operators of other entries commute with the projections. -/
theorem fibreMap_prod (z : Z) {b : Root n 1} {l : List (Root n 1)} (hb : b ∉ l)
    (u : fibreMaps n W) :
    fibreMap (k b) ((l.map fun c => homotopyRetract (f.diff z) (f.contraction c z)).prod u) =
      (l.map fun c => homotopyRetract (f.diff z) (f.contraction c z)).prod (fibreMap (k b) u) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.map_cons, List.prod_cons]
    refine Eq.trans (Subtype.ext (funext fun A => ?_))
      (congrArg (homotopyRetract (f.diff z) (f.contraction c z))
        (ih fun h => hb (List.mem_cons_of_mem c h)))
    set u' := (l.map fun c => homotopyRetract (f.diff z) (f.contraction c z)).prod u
    have h := f.quotient_add c b z A (k c (u'.1 (dropFibre c (ρ z) A)))
    rw [if_neg fun e => hb (List.mem_cons.2 (Or.inl e)), f.anticommute, map_neg] at h
    exact (congrArg (k b) (f.homotopyRetract_contraction c z u' A)).trans
      ((neg_add_eq_zero.1 h).symm.trans
        (f.homotopyRetract_contraction c z (fibreMap (k b) u') A).symm)

/-- The successive projections kill a map if the product of the operators kills its value at the
zero. -/
theorem prod_apply_eq_zero {z : Z} {l : List (Root n 1)} (hl : l.Nodup) {u : fibreMaps n W}
    {A : strictUpper n} (h : (l.map k).prod (u.1 (dropList (ρ z) l A)) = 0) :
    ((l.map fun b => homotopyRetract (f.diff z) (f.contraction b z)).prod u).1 A = 0 := by
  induction l generalizing u A with
  | nil => exact h
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    rw [List.map_cons, List.prod_cons]
    refine (f.homotopyRetract_contraction b z _ A).trans ?_
    have h' : (l.map k).prod (k b (u.1 (dropList (ρ z) (b :: l) A))) = 0 := by
      rw [prod_map_apply_of_anticommute fun c _ v => f.anticommute c b v]
      exact (congrArg _ h).trans (smul_zero _)
    exact (congrArg (f.quotient b z A) ((congrArg (fun v : fibreMaps n W =>
      v.1 (dropFibre b (ρ z) A)) (f.fibreMap_prod z hb u)).trans (ih hl h'))).trans (map_zero _)

/-- The contractions in succession. -/
def homotopy (z : Z) : Module.End ℂ (fibreMaps n W) :=
  listHomotopy (f.diff z) (fun b => f.contraction b z) Finset.univ.toList

theorem homotopyRetract_homotopy {z : Z} {u : fibreMaps n W}
    (h : ((Finset.univ.toList).map k).prod (u.1 (zeroFibre (ρ z))) = 0) :
    homotopyRetract (f.diff z) (f.homotopy z) u = 0 :=
  (LinearMap.congr_fun (homotopyRetract_listHomotopy (f.diff_apply_apply z) _ _) u).trans
    (Subtype.ext (funext fun A => f.prod_apply_eq_zero (Finset.nodup_toList _)
      (dropList_univ (ρ z) A ▸ h)))

/-- The maps from the fibre retract to the image of the product of the operators, over the zeros of
the entries. -/
theorem exists_isRetraction {q : W →ₗ[ℂ] W'} (hq : Function.Surjective q) {i : W' →ₗ[ℂ] W}
    (hi : Function.Injective i) (hk : ∀ v, i (q v) = ((Finset.univ.toList).map k).prod v)
    {D' : Z → Module.End ℂ W'} (hD : ∀ z v, q (D (z, zeroFibre (ρ z)) v) = D' z (q v)) :
    ∃ j h, IsRetraction R f.diff D' (fun z => zeroValue q (ρ z)) j h := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective q (LinearMap.range_eq_top.2 hq)
  have hq' (b : Root n 1) (v : W) : q (k b v) = 0 := hi ((hk _).trans ((prod_map_apply_eq_zero
    f.anticommute (Finset.mem_toList.2 (Finset.mem_univ b)) v).trans (map_zero i).symm))
  have h₁ (z : Z) (u : fibreMaps n W) : zeroValue q (ρ z) (f.diff z u) =
      D' z (zeroValue q (ρ z) u) := hD z _
  have key (z : Z) := homotopyRetract_section (h := f.homotopy z) (i := constFibre W ∘ₗ s)
    (f.diff_apply_apply z) (h₁ z) (fun w => LinearMap.congr_fun hs w)
    (apply_listHomotopy (h₁ z) (fun b _ => hq' b _) _)
    fun u hu => f.homotopyRetract_homotopy ((hk _).symm.trans ((congrArg i hu).trans (map_zero i)))
  have hd := fibreOperator_mem f.diff_mem
  have hh := listHomotopy_mem hd f.contraction_mem Finset.univ.toList
  exact ⟨fun z => homotopyRetract (f.diff z) (f.homotopy z) ∘ₗ constFibre W ∘ₗ s, f.homotopy,
    { proj_mem := fun u => linearMap_comp_mem_regularMaps q (comp_mem_regularMaps
        (fun z => zeroFibre (ρ z)) (fun a ha => f.point_mem _ (comp_zeroFibre_mem ha)) u.2)
      incl_mem := fun w => homotopyRetract_mem hd hh _
      homotopy_mem := hh
      proj_incl := fun z => (key z).1
      proj_diff := h₁
      incl_diff := fun z => (key z).2.1
      contract := fun z => (key z).2.2 }⟩

end IsFibreKoszul

end FurtherTheory
