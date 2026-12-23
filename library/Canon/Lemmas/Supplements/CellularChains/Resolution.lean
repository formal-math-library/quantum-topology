/-
Resolutions of the cochains of nodal surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.PairCochains

/-!
# Resolutions of the cochains of nodal surfaces

A surface that consists of discs and annuli, glued at nodes, has its cohomology relative to its
outgoing points from a complex of free groups: the discs and annuli number a basis in degree `0`, and
the nodes, the outgoing points and the annuli one in degree `1`.

## Main definitions

* `Supplements.nodalCoboundary`: the cochains of the surface, read on its discs and annuli.
* `Supplements.IsNodalData`: the discs and annuli with their nodes and outgoing points.
* `Supplements.IsNodalData.approx`: the complex of free groups.

## Main results

* `Supplements.IsNodalData.isQuis_approx`: the complex is a resolution.
-/

open Set DetCohomology StatementNotions.OpenModuli Matrix

noncomputable section

namespace Supplements

universe u

theorem ofColumns_apply {R : Type*} [CommRing R] {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (f : Fin n → M) (y : Fin n → R) : ofColumns f y = ∑ i, y i • f i := by
  rw [ofColumns, Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun]
  rfl

section Functions

variable {N ι : Type u}

/-- The value that a function has at the point of a node on the second branch, or `0` at an outgoing
point, less its value at the point itself. -/
def jump : Option (N × Option N) → (N → ℤ) →ₗ[ℤ] ℤ
  | none => 0
  | some (z, none) => -(LinearMap.proj z : (N → ℤ) →ₗ[ℤ] ℤ)
  | some (z, some q) => (LinearMap.proj q : (N → ℤ) →ₗ[ℤ] ℤ) - LinearMap.proj z

/-- The function that is `1` at the point. -/
def spot : Option (N × Option N) → N → ℤ
  | none => 0
  | some (z, _) => Set.indicator {z} 1

/-- The functions that have the same value at both branches of each node and vanish at the outgoing
points. -/
def nodalFunctions (pt : ι → Option (N × Option N)) : Submodule ℤ (N → ℤ) :=
  ⨅ i, LinearMap.ker (jump (pt i))

theorem mem_nodalFunctions {pt : ι → Option (N × Option N)} {f : N → ℤ} :
    f ∈ nodalFunctions pt ↔ ∀ i, jump (pt i) f = 0 := by
  simp [nodalFunctions]

end Functions

variable {N ι : Type u} [TopologicalSpace N]

/-- The cocycle of the differences of a function. -/
def pathDiff : (N → ℤ) →ₗ[ℤ] relCocycles (∅ : Set N) where
  toFun f := relCoboundary ∅ ⟨f, fun _ h => h.elim⟩
  map_add' f g := map_add (relCoboundary ∅) ⟨f, fun _ h => h.elim⟩ ⟨g, fun _ h => h.elim⟩
  map_smul' r f := map_smul (relCoboundary ∅) r ⟨f, fun _ h => h.elim⟩

theorem pathDiff_apply (f : N → ℤ) {x y : N} (p : Path x y) : (pathDiff f).1 x y p = f y - f x :=
  rfl

theorem pathDiff_eq_zero {f : N → ℤ} : pathDiff f = 0 ↔ ∀ {x y : N}, Path x y → f x = f y := by
  constructor
  · intro h x y p
    have := congrFun (congrFun (congrFun (congrArg Subtype.val h) x) y) p
    exact (sub_eq_zero.1 this).symm
  · intro h
    exact Subtype.ext (funext fun x => funext fun y => funext fun p => sub_eq_zero.2 (h p).symm)

/-- The differences of the functions that descend to the nodal surface. -/
def nodalCoboundary (pt : ι → Option (N × Option N)) :
    nodalFunctions pt →ₗ[ℤ] relCocycles (∅ : Set N) :=
  pathDiff ∘ₗ (nodalFunctions pt).subtype

/-- Discs and annuli with nodes and outgoing points: `comp` is the component of a point, `wind` the
cocycle that counts the turns around an annulus. -/
structure IsNodalData [Fintype ι] (comp : N → ι) (pt : ι → Option (N × Option N))
    (wind : ι → relCocycles (∅ : Set N)) : Prop where
  joined : ∀ x y, Nonempty (Path x y) ↔ comp x = comp y
  inj : ∀ {i j z t t'}, pt i = some (z, t) → pt j = some (z, t') → i = j
  partner : ∀ {i j z q t}, pt i = some (z, some q) → pt j ≠ some (q, t)
  free : ∀ n, ∃ n₀, comp n₀ = comp n ∧ ∀ i t, pt i ≠ some (n₀, t)
  wind_eq_zero : ∀ i, pt i ≠ none → wind i = 0
  span : ∀ c : relCocycles (∅ : Set N), ∃ (y : ι → ℤ) (g : N → ℤ),
    c = ∑ i, y i • wind i + pathDiff g
  indep : ∀ (y : ι → ℤ) (g : N → ℤ), ∑ i, y i • wind i = pathDiff g → ∀ i, wind i ≠ 0 → y i = 0

namespace IsNodalData

variable [Fintype ι] {comp : N → ι} {pt : ι → Option (N × Option N)}
  {wind : ι → relCocycles (∅ : Set N)} (h : IsNodalData comp pt wind)
include h

open Classical in
theorem spot_apply {i : ι} {z : N} {t : Option N} (hi : pt i = some (z, t)) (j : ι) :
    spot (pt j) z = if j = i then 1 else 0 := by
  rcases hj : pt j with _ | ⟨z', t'⟩
  · rw [if_neg fun e => by rw [e, hi] at hj; cases hj]
    rfl
  · by_cases e : j = i
    · subst e
      rw [hi] at hj
      cases hj
      simp [spot]
    · rw [if_neg e]
      refine Set.indicator_of_notMem (fun hz => e ?_) _
      obtain rfl : z = z' := hz
      exact h.inj hj hi

theorem spot_apply_partner {i : ι} {z q : N} (hi : pt i = some (z, some q)) (j : ι) :
    spot (pt j) q = 0 := by
  rcases hj : pt j with _ | ⟨z', t'⟩
  · rfl
  · refine Set.indicator_of_notMem (fun hz => ?_) _
    obtain rfl : q = z' := hz
    exact h.partner hi hj

open Classical in
theorem jump_spot {i : ι} (hi : pt i ≠ none) (j : ι) :
    jump (pt i) (spot (pt j)) = if j = i then -1 else 0 := by
  rcases e : pt i with _ | ⟨z, _ | q⟩
  · exact absurd e hi
  · simp only [jump, LinearMap.neg_apply, LinearMap.proj_apply, h.spot_apply e]
    split <;> simp
  · simp only [jump, LinearMap.sub_apply, LinearMap.proj_apply, h.spot_apply e,
      h.spot_apply_partner e]
    split <;> simp

/-- A function changed at the special points so that it becomes nodal. -/
theorem mend_mem (g : N → ℤ) :
    g + ∑ j, jump (pt j) g • spot (pt j) ∈ nodalFunctions pt := by
  classical
  refine mem_nodalFunctions.2 fun i => ?_
  by_cases hi : pt i = none
  · rw [hi]
    rfl
  · rw [map_add, map_sum]
    simp only [map_smul, h.jump_spot hi]
    simp

end IsNodalData

section Resolution

variable [Fintype ι] {comp : N → ι} {pt : ι → Option (N × Option N)}
  {wind : ι → relCocycles (∅ : Set N)}

open Classical in
/-- The function that is `1` on a component. -/
def indicatorOf (comp : N → ι) (v : ι) (n : N) : ℤ := if comp n = v then 1 else 0

/-- The cocycle of a node, of an outgoing point or of an annulus. -/
def rowCocycle (pt : ι → Option (N × Option N)) (wind : ι → relCocycles (∅ : Set N)) (i : ι) :
    relCocycles (∅ : Set N) :=
  pathDiff (spot (pt i)) + wind i

namespace IsNodalData

/-- A sum over the rows. -/
theorem sum_rows {q : ℕ} {w : Fin q → ι} (hw : Function.Injective w)
    (hw' : range w = {i | pt i ≠ none ∨ wind i ≠ 0}) (c : ι → ℤ) :
    ∑ a, c (w a) • rowCocycle pt wind (w a) = ∑ i, c i • rowCocycle pt wind i := by
  refine Fintype.sum_of_injective w hw _ _ (fun i hi => ?_) fun _ => rfl
  rw [hw', mem_ofPred_eq, not_or, not_not, not_not] at hi
  rw [rowCocycle, hi.1, hi.2, add_zero, show spot (none : Option (N × Option N)) = 0 from rfl,
    map_zero, smul_zero]

variable (h : IsNodalData comp pt wind)
include h

theorem pathDiff_indicatorOf (v : ι) : pathDiff (indicatorOf comp v) = 0 :=
  pathDiff_eq_zero.2 fun p => by rw [indicatorOf, indicatorOf, (h.joined _ _).1 ⟨p⟩]

theorem smul_rowCocycle (g : N → ℤ) (i : ι) :
    jump (pt i) g • rowCocycle pt wind i = jump (pt i) g • pathDiff (spot (pt i)) := by
  by_cases hi : pt i = none
  · rw [hi, show jump (none : Option (N × Option N)) g = 0 from rfl, zero_smul, zero_smul]
  · rw [rowCocycle, h.wind_eq_zero i hi, add_zero]

/-- The function that is `1` on a component, changed at the special points. -/
def column (v : ι) : nodalFunctions pt := ⟨_, h.mend_mem (indicatorOf comp v)⟩

theorem nodalCoboundary_column (v : ι) : nodalCoboundary pt (h.column v) =
    ∑ i, jump (pt i) (indicatorOf comp v) • rowCocycle pt wind i := by
  change pathDiff (_ + _) = _
  rw [map_add, h.pathDiff_indicatorOf, zero_add, map_sum]
  simp only [map_smul, h.smul_rowCocycle]

/-- The resolution with a given order of the components and of the other items. -/
def approx {p q : ℕ} (u : Fin p → ι) {w : Fin q → ι} (hw : Function.Injective w)
    (hw' : range w = {i | pt i ≠ none ∨ wind i ≠ 0}) : Approx (nodalCoboundary pt) where
  cx := ⟨p, q, Matrix.of fun a b => jump (pt (w a)) (indicatorOf comp (u b))⟩
  ψ₀ := ofColumns fun b => h.column (u b)
  ψ₁ := ofColumns fun a => rowCocycle pt wind (w a)
  comm := by
    suffices H : nodalCoboundary pt ∘ₗ (ofColumns fun b => h.column (u b)) =
        (ofColumns fun a => rowCocycle pt wind (w a)) ∘ₗ Matrix.toLin'
          (Matrix.of fun a b => jump (pt (w a)) (indicatorOf comp (u b))) from
      fun x => LinearMap.congr_fun H x
    refine ext_single fun b => ?_
    rw [LinearMap.comp_apply, ofColumns_single, h.nodalCoboundary_column, LinearMap.comp_apply,
      ← sum_rows hw hw' fun i => jump (pt i) (indicatorOf comp (u b)), ofColumns_apply,
      Matrix.toLin'_apply, Matrix.mulVec_single_one]
    rfl

theorem column_apply_free {n : N} (hn : ∀ i t, pt i ≠ some (n, t)) (v : ι) :
    (h.column v).1 n = indicatorOf comp v n := by
  have hs : ∀ j, spot (pt j) n = 0 := fun j => by
    rcases hj : pt j with _ | ⟨z, t⟩
    · rfl
    · refine Set.indicator_of_notMem (fun hz => hn j t ?_) _
      rw [hj, show n = z from hz]
  simp [column, hs]

theorem sum_column {p : ℕ} (u : Fin p → ι) (x : Fin p → ℤ) {g : N → ℤ}
    (hg : g = ∑ b, x b • indicatorOf comp (u b)) :
    (∑ b, x b • h.column (u b) : nodalFunctions pt).1 = g + ∑ j, jump (pt j) g • spot (pt j) := by
  subst hg
  simp only [map_sum, map_smul, Finset.sum_smul, column, AddSubmonoidClass.coe_finsetSum,
    SetLike.val_smul, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_assoc]
  rw [Finset.sum_comm]

theorem exists_of_pathDiff_eq_zero {p : ℕ} {u : Fin p → ι} (hu : Function.Injective u)
    (hu' : range u = range comp) {g : N → ℤ} (hg : pathDiff g = 0) :
    ∃ x : Fin p → ℤ, g = ∑ b, x b • indicatorOf comp (u b) := by
  have hb : ∀ b, ∃ n, comp n = u b := fun b => hu'.le ⟨b, rfl⟩
  choose n hn using hb
  refine ⟨fun b => g (n b), funext fun z => ?_⟩
  obtain ⟨b, hz⟩ : comp z ∈ range u := hu'.ge ⟨z, rfl⟩
  obtain ⟨r⟩ := (h.joined z (n b)).2 (hz.symm.trans (hn b).symm)
  rw [Finset.sum_apply, Finset.sum_eq_single b]
  · simp [indicatorOf, hz, pathDiff_eq_zero.1 hg r]
  · intro c _ hc
    simp [indicatorOf, ← hz, hu.ne hc.symm]
  · simp

theorem isQuis_approx {p q : ℕ} {u : Fin p → ι} (hu : Function.Injective u)
    (hu' : range u = range comp) {w : Fin q → ι} (hw : Function.Injective w)
    (hw' : range w = {i | pt i ≠ none ∨ wind i ≠ 0}) : (h.approx u hw hw').IsQuis := by
  classical
  have hD : ∀ (x : Fin p → ℤ) (a : Fin q),
      ((Matrix.of fun a b => jump (pt (w a)) (indicatorOf comp (u b))) *ᵥ x) a =
        jump (pt (w a)) (∑ b, x b • indicatorOf comp (u b)) := fun x a => by
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm (x _)]
    rfl
  have hψ₀ : ∀ x : Fin p → ℤ, ofColumns (fun b => h.column (u b)) x = ∑ b, x b • h.column (u b) :=
    fun x => ofColumns_apply _ _
  have hψ₁ : ∀ y : Fin q → ℤ, ofColumns (fun a => rowCocycle pt wind (w a)) y =
      ∑ a, y a • rowCocycle pt wind (w a) := fun y => ofColumns_apply _ _
  have h₁ : ∀ x : Fin p → ℤ, ofColumns (fun b => h.column (u b)) x = 0 → x = 0 := by
    refine fun x hx => funext fun b => ?_
    obtain ⟨n, hn⟩ : u b ∈ range comp := hu'.le ⟨b, rfl⟩
    obtain ⟨n₀, hn₀, hfree⟩ := h.free n
    have := congrFun (congrArg Subtype.val ((hψ₀ x).symm.trans hx)) n₀
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single b] at this
    · simpa [h.column_apply_free hfree, indicatorOf, hn₀, hn] using this
    · intro c _ hc
      simp [h.column_apply_free hfree, indicatorOf, hn₀, hn, hu.ne hc.symm]
    · simp
  have h₂ : ∀ m : nodalFunctions pt, nodalCoboundary pt m = 0 → ∃ x : Fin p → ℤ,
      (Matrix.of fun a b => jump (pt (w a)) (indicatorOf comp (u b))) *ᵥ x = 0 ∧
        ofColumns (fun b => h.column (u b)) x = m := by
    intro m hm
    obtain ⟨x, hx⟩ := h.exists_of_pathDiff_eq_zero hu hu' (g := m.1) hm
    refine ⟨x, funext fun a => ?_, Subtype.ext ?_⟩
    · rw [hD, ← hx]
      exact mem_nodalFunctions.1 m.2 _
    · rw [hψ₀, h.sum_column u x hx]
      simp [mem_nodalFunctions.1 m.2]
  have h₃ : ∀ (y : Fin q → ℤ) (m : nodalFunctions pt),
      nodalCoboundary pt m = ofColumns (fun a => rowCocycle pt wind (w a)) y → ∃ x : Fin p → ℤ,
        (Matrix.of fun a b => jump (pt (w a)) (indicatorOf comp (u b))) *ᵥ x = y := by
    intro y m hym
    let Y : ι → ℤ := Function.extend w y 0
    have hY : ∀ a, Y (w a) = y a := hw.extend_apply y 0
    have h₁ : ∑ i, Y i • rowCocycle pt wind i = pathDiff m.1 := by
      rw [← sum_rows hw hw' Y, show pathDiff m.1 = _ from hym, hψ₁]
      simp only [hY]
    have h₂ : ∑ i, Y i • wind i = pathDiff (m.1 - ∑ i, Y i • spot (pt i)) := by
      simp only [map_sub, ← h₁, map_sum, map_smul, rowCocycle, smul_add, Finset.sum_add_distrib]
      abel
    have h₃ := h.indep Y _ h₂
    have h₄ : ∑ i, Y i • wind i = 0 := Finset.sum_eq_zero fun i _ => by
      by_cases hi : wind i = 0
      · rw [hi, smul_zero]
      · rw [h₃ i hi, zero_smul]
    obtain ⟨x, hx⟩ := h.exists_of_pathDiff_eq_zero hu hu' (h₂.symm.trans h₄)
    refine ⟨x, funext fun a => ?_⟩
    rw [hD, ← hx, map_sub, mem_nodalFunctions.1 m.2, map_sum, zero_sub]
    by_cases ha : pt (w a) = none
    · have : wind (w a) ≠ 0 := (hw'.le ⟨a, rfl⟩).resolve_left (not_not.2 ha)
      rw [ha, ← hY, h₃ _ this]
      simp [show ∀ g : N → ℤ, jump (none : Option (N × Option N)) g = 0 from fun _ => rfl]
    · simp only [map_smul, h.jump_spot ha]
      simp [hY]
  refine ⟨fun x _ hx => h₁ x hx, h₂, fun y m hym => h₃ y m hym.symm, fun c => ?_⟩
  obtain ⟨y, g, rfl⟩ := h.span c
  let c : ι → ℤ := fun i => (if pt i = none then y i else 0) - jump (pt i) g
  refine ⟨fun a => c (w a), ⟨_, h.mend_mem g⟩, ?_⟩
  have : ∀ i, c i • rowCocycle pt wind i =
      y i • wind i - jump (pt i) g • pathDiff (spot (pt i)) := fun i => by
    rw [sub_smul, h.smul_rowCocycle]
    by_cases hi : pt i = none
    · rw [if_pos hi, rowCocycle, hi, show spot (none : Option (N × Option N)) = 0 from rfl,
        map_zero, zero_add]
    · rw [if_neg hi, h.wind_eq_zero i hi, zero_smul, smul_zero]
  have H : (∑ i, y i • wind i + pathDiff g : relCocycles (∅ : Set N)) =
      ofColumns (fun a => rowCocycle pt wind (w a)) (fun a => c (w a)) +
        pathDiff (g + ∑ j, jump (pt j) g • spot (pt j)) := by
    rw [hψ₁, sum_rows hw hw' c, map_add, map_sum]
    simp only [this, Finset.sum_sub_distrib, map_smul]
    abel
  exact H

end IsNodalData

end Resolution

end Supplements
