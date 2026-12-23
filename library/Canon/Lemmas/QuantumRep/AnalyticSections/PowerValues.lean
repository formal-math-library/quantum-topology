/-
The values of the sections of the powers of a line bundle.
-/
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.StatementNotions.ChernForm.Connection

/-!
# Values of sections of powers of a line bundle

Let the sections of a line bundle over a complex scheme have values at the points of a set over its
complex points, such as the circle bundle of a Hermitian metric. Then so have the sections of its
powers, and the value of the power of a section is the power of its value.

## Main results

* `QuantumRep.AnalyticSections.exists_values_of_isGenerator`: values with given ones at generators.
* `QuantumRep.AnalyticSections.exists_tensorPower_values`: the values for the powers.
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.ValuedPoints StatementNotions
open StatementNotions.SchemePoints

namespace QuantumRep.AnalyticSections

variable {X : Over (Spec (CommRingCat.of ℂ))} {N : X.left.Modules} {U V W : X.left.Opens}
  {T : Type*} {x : T → analyticPoints X}

/-- The value of the quotient of a section by a generator. -/
theorem evalOrZero_ratio_eq {e : Γ(N, U)} (he : IsGenerator N e) {s : Γ(N, W)} (hU : V ≤ U)
    (hW : V ≤ W) {a : Γ(X.left, V)} (ha : a • N.res hU e = N.res hW s) {p : analyticPoints X}
    (hp : p ∈ pointsIn V) : evalOrZero (ratio he s) p = evalOrZero a p := by
  rw [← evalOrZero_res (le_inf hU hW) _ hp]
  refine congrArg (evalOrZero · p) ((he V hU).1 ?_)
  have h := congrArg (N.res (le_inf hU hW)) (ratio_smul he s)
  rw [res_smul, res_res, res_res] at h
  exact h.trans ha.symm

/-- **Values of the sections of a line bundle** with given values at a generator near every
point. -/
theorem exists_values_of_isGenerator {U : T → X.left.Opens} {e : ∀ t, Γ(N, U t)}
    (he : ∀ t, IsGenerator N (e t)) (hU : ∀ t, x t ∈ pointsIn (U t)) (a : T → ℂ) :
    ∃ v : ∀ {W : X.left.Opens}, Γ(N, W) → T → ℂ,
      (∀ {W W' : X.left.Opens} (hW : W' ≤ W) (s : Γ(N, W)) (f : Γ(X.left, W')) (t : T),
        x t ∈ pointsIn W' → v (f • N.res hW s) t = evalOrZero f (x t) * v s t) ∧
      ∀ t, v (e t) t = a t := by
  have hp {t : T} {W : X.left.Opens} (ht : x t ∈ pointsIn W) : x t ∈ pointsIn (U t ⊓ W) := by
    rw [pointsIn_inf]
    exact ⟨hU t, ht⟩
  refine ⟨fun s t => evalOrZero (ratio (he t) s) (x t) * a t, fun {W W'} hW s f t ht => ?_,
    fun t => ?_⟩
  · have h := congrArg (N.res (inf_le_inf_left (U t) hW)) (ratio_smul (he t) s)
    rw [res_smul, res_res, res_res] at h
    refine (congrArg (· * a t) ((evalOrZero_ratio_eq (he t) inf_le_left inf_le_right
      (a := X.left.presheaf.map (homOfLE inf_le_right).op f *
        X.left.presheaf.map (homOfLE (inf_le_inf_left (U t) hW)).op (ratio (he t) s)) ?_
          (hp ht)).trans ?_)).trans (mul_assoc _ _ _)
    · rw [mul_smul, h, res_smul, res_res]
    · rw [evalOrZero_mul _ _ (hp ht), evalOrZero_res _ _ (hp ht), evalOrZero_res _ _ (hp ht)]
  · change evalOrZero (ratio (he t) (e t)) (x t) * a t = a t
    rw [evalOrZero_ratio_eq (he t) le_rfl le_rfl (one_smul _ _) (hU t), evalOrZero_of_mem _ (hU t),
      map_one, one_mul]

section Values

variable {v : ∀ {W : X.left.Opens}, Γ(N, W) → T → ℂ}
  (hv : ∀ {W W' : X.left.Opens} (hW : W' ≤ W) (s : Γ(N, W)) (f : Γ(X.left, W')) (t : T),
    x t ∈ pointsIn W' → v (f • N.res hW s) t = evalOrZero f (x t) * v s t)
include hv

/-- The values of a section that is a multiple of another one near a point. -/
theorem value_eq_mul {s : Γ(N, W)} {e : Γ(N, U)} {f : Γ(X.left, V)} (hW : V ≤ W) (hU : V ≤ U)
    (h : f • N.res hU e = N.res hW s) {t : T} (ht : x t ∈ pointsIn V) :
    v s t = evalOrZero f (x t) * v e t := by
  have h1 := hv hW s 1 t ht
  rw [one_smul, evalOrZero_of_mem _ ht, map_one, one_mul] at h1
  rw [← h1, ← h, hv hU e f t ht]

end Values

/-- **The values of the sections of the powers.** If the sections of a line bundle `L` have values
at the points of a set `T` over the complex points, which are multiplied by the values of functions,
so have the sections of its `k`-th power, and the value of the power of a section is the power of
its value. -/
theorem exists_tensorPower_values {L : X.left.Modules} (hL : L.IsInvertible)
    (x : T → analyticPoints X) {v : ∀ {W : X.left.Opens}, Γ(L, W) → T → ℂ}
    (hv : ∀ {W W' : X.left.Opens} (hW : W' ≤ W) (s : Γ(L, W)) (f : Γ(X.left, W')) (t : T),
      x t ∈ pointsIn W' → v (f • L.res hW s) t = evalOrZero f (x t) * v s t) (k : ℕ) :
    ∃ w : ∀ {W : X.left.Opens}, Γ(tensorPower L k, W) → T → ℂ,
      (∀ {W W' : X.left.Opens} (hW : W' ≤ W) (s : Γ(tensorPower L k, W)) (f : Γ(X.left, W'))
        (t : T), x t ∈ pointsIn W' →
          w (f • (tensorPower L k).res hW s) t = evalOrZero f (x t) * w s t) ∧
      ∀ {W : X.left.Opens} (s : Γ(L, W)) (t : T), x t ∈ pointsIn W →
        w (powSection s k) t = v s t ^ k := by
  have hU (t : T) : ∃ (U : X.left.Opens) (e : Γ(L, U)), x t ∈ pointsIn U ∧ IsGenerator L e := by
    obtain ⟨U, hU, e, he⟩ := hL.exists_isGenerator (basePoint (x t))
    exact ⟨U, e, mem_pointsIn_iff.2 hU, he⟩
  choose U e hxU he using hU
  obtain ⟨w, hw, hwe⟩ :=
    exists_values_of_isGenerator (fun t => (he t).powSection k) hxU fun t => v (e t) t ^ k
  refine ⟨w, hw, fun {W} s t ht => ?_⟩
  have hp : x t ∈ pointsIn (U t ⊓ W) := by
    rw [pointsIn_inf]
    exact ⟨hxU t, ht⟩
  have h := ratio_smul (he t) s
  have h' := congrArg (powSection · k) h
  simp only [powSection_smul, ← res_powSection] at h'
  change w (powSection s k) t = v s t ^ k
  rw [value_eq_mul hw inf_le_right inf_le_left h' hp, hwe, value_eq_mul hv inf_le_right inf_le_left
    h hp, evalOrZero_of_mem _ hp, evalOrZero_of_mem _ hp, map_pow, mul_pow]

end QuantumRep.AnalyticSections
