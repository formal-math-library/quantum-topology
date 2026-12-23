import Canon.Lemmas.FurtherTheory.PDGTriangle.Cohomology
import Canon.Lemmas.PDG.Derived.Kernel
import Canon.Lemmas.PDG.Derived.ShortExact

/-!
# Surjective quasi-isomorphisms of p-DG modules

Over a field the kernel of a surjective quasi-isomorphism `v` of p-DG modules is contractible over
the field (`PDG.IsQuasiIso.isNullHomotopic_ker`), as its cycles are `(p - 1)`-st boundaries. So the
equations `v y = w` and `∂ y = u` have a common solution when they are compatible
(`PDG.IsQuasiIso.exists_d_eq`).
-/

noncomputable section

open CategoryTheory Finset

namespace PDG

universe u

variable {k : Type u}

section Ring

variable [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ} {Y W : Mod A}

/-- The cycles in the kernel of a surjective quasi-isomorphism are `(p - 1)`-st boundaries there. -/
theorem IsQuasiIso.exists_pow_eq {v : Y ⟶ W} (hq : IsQuasiIso v)
    (hv : Function.Surjective v.toLinearMap) {z : Y.carrier} (hz : v.toLinearMap z = 0)
    (hdz : Y.d z = 0) : ∃ y, v.toLinearMap y = 0 ∧ (Y.d ^ (p - 1)) y = z := by
  obtain ⟨g, hg, hgd, ⟨h, hh, hh'⟩, ⟨l, hl, hl'⟩⟩ := hq
  replace hh' : ∀ m, g (v.toLinearMap m) - m = Mod.homotopySum h m := hh'
  replace hl' : ∀ m, v.toLinearMap (g m) - m = Mod.homotopySum l m := hl'
  obtain ⟨a, ha⟩ := FurtherTheory.PDGTriangle.homotopySum_mem_range_of_ker h (j := 0)
    (by simpa using hdz)
  rw [← hh', hz, map_zero, zero_sub, Nat.sub_zero] at ha
  rcases Nat.lt_or_ge 1 p with h2 | h1
  · obtain ⟨c, hc⟩ := FurtherTheory.PDGTriangle.homotopySum_mem_range_of_ker l (j := p - 2)
      (m := v.toLinearMap a) (by
        rw [show p - 2 + 1 = p - 1 by omega, ← v.map_pow, ha, map_neg, hz, neg_zero])
    obtain ⟨c, rfl⟩ := hv c
    rw [← hl', show p - 1 - (p - 2) = 1 by omega, pow_one] at hc
    refine ⟨g (v.toLinearMap a) - Y.d c - a, ?_, ?_⟩
    · rw [map_sub, map_sub, v.map_d, hc]
      abel
    · rw [map_sub, map_sub, ha, ← Module.End.mul_apply _ Y.d, ← pow_succ,
        show p - 1 + 1 = p by omega, Y.pow_eq_zero, ← Mod.map_d_pow hgd, ← v.map_pow, ha, map_neg,
        hz]
      simp
  · exact ⟨z, hz, by rw [Nat.sub_eq_zero_of_le h1]; rfl⟩

/-- In a p-DG module that is contractible over the ground ring, the elements killed by the
`(p - 1)`-st power of the differential are boundaries. -/
theorem exists_d_eq_of_isNullHomotopic_id [Fact p.Prime] {K : Mod A}
    (hK : IsNullHomotopic k (M := K) (N := K) fun x => x) {n : ℤ}
    {z : K.carrier} (hz : z ∈ K.grading (n + δ)) (hzp : (K.d ^ (p - 1)) z = 0) :
    ∃ b ∈ K.grading n, K.d b = z := by
  obtain ⟨h, hh, hh'⟩ := hK
  refine ⟨∑ i ∈ range (p - 1), (K.d ^ i) (h ((K.d ^ (p - 1 - (i + 1))) z)),
    Submodule.sum_mem _ fun i hi => ?_, Eq.trans ?_ (hh' z).symm⟩
  · have := K.pow_mem i (hh _ _ (K.pow_mem (p - 1 - (i + 1)) hz))
    rwa [show n + δ + ((p - 1 - (i + 1) : ℕ) : ℤ) * δ - ((p : ℤ) - 1) * δ + i * δ = n by
      rw [show ((p - 1 - (i + 1) : ℕ) : ℤ) = (p : ℤ) - 1 - (i + 1) by
        have := mem_range.1 hi; omega]
      ring] at this
  · rw [show range p = range (p - 1 + 1) by rw [Nat.sub_add_cancel (Fact.out : p.Prime).pos],
      sum_range_succ', Nat.sub_zero, hzp, map_zero, map_zero, add_zero, map_sum]
    exact sum_congr rfl fun i _ => by rw [pow_succ', Module.End.mul_apply]

end Ring

variable [Field k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

/-- Over a field a p-DG module whose cycles are `(p - 1)`-st boundaries is contractible over the
field. -/
theorem isNullHomotopic_id_of_exact {K : Mod A}
    (hK : ∀ z, K.d z = 0 → ∃ y, (K.d ^ (p - 1)) y = z) :
    IsNullHomotopic k (M := K) (N := K) fun x => x := by
  obtain ⟨g, -, -, hg⟩ := FurtherTheory.PDGTriangle.exists_rightInverse (M := K) (N := K) 0
    (fun _ _ _ => zero_mem _) (fun m => by simp) fun r => by
      induction r with
      | zero =>
        intro hr n hn
        obtain ⟨y, hy⟩ := hK n (by simpa using hn)
        exact ⟨0, map_zero _, -y, by simp [hy]⟩
      | succ r ih =>
        intro hr n hn
        obtain ⟨y, hy⟩ := hK ((K.d ^ (r + 1)) n) (by rw [← Module.End.mul_apply, ← pow_succ', hn])
        obtain ⟨m, hm, w, hw⟩ := ih (by omega) (n - (K.d ^ (p - 1 - (r + 1))) y) (by
          rw [map_sub, ← Module.End.mul_apply (K.d ^ (r + 1)), ← pow_add,
            show r + 1 + (p - 1 - (r + 1)) = p - 1 by omega, hy, sub_self])
        refine ⟨0, map_zero _, K.d w - y, ?_⟩
        rw [map_sub, ← Module.End.mul_apply _ K.d, ← pow_succ,
          show p - 1 - (r + 1) + 1 = p - 1 - r by omega, hw]
        simp
  exact hg.neg.congr fun x => by simp

variable {Y W : Mod A} {v : Y ⟶ W}

/-- Over a field the kernel of a surjective quasi-isomorphism is contractible over the field. -/
theorem IsQuasiIso.isNullHomotopic_ker (hq : IsQuasiIso v)
    (hv : Function.Surjective v.toLinearMap) :
    IsNullHomotopic k (M := Mod.ker v) (N := Mod.ker v) fun x => x :=
  isNullHomotopic_id_of_exact fun z hz => by
    obtain ⟨y, hy, hyz⟩ := hq.exists_pow_eq hv z.2 (congrArg Subtype.val hz)
    exact ⟨⟨y, hy⟩, Subtype.ext (((Mod.kerι v).map_pow _ _).trans hyz)⟩

/-- Over a field, if `v` is a surjective quasi-isomorphism, the equations `v y = w`, `∂ y = u` have
a common solution as soon as `v u = ∂ w` and the `(p - 1)`-st power of `∂` kills `u`. -/
theorem IsQuasiIso.exists_d_eq [Fact p.Prime] (hq : IsQuasiIso v)
    (hv : Function.Surjective v.toLinearMap) {n : ℤ} {w : W.carrier} (hw : w ∈ W.grading n)
    {u : Y.carrier} (hu : u ∈ Y.grading (n + δ)) (huw : v.toLinearMap u = W.d w)
    (hup : (Y.d ^ (p - 1)) u = 0) : ∃ y ∈ Y.grading n, v.toLinearMap y = w ∧ Y.d y = u := by
  obtain ⟨y, hy, rfl⟩ := Mod.exists_mem_grading_of_surjective hv hw
  obtain ⟨b, hb, hbz⟩ := exists_d_eq_of_isNullHomotopic_id (hq.isNullHomotopic_ker hv)
    (z := (⟨u - Y.d y, by rw [LinearMap.mem_ker, map_sub, huw, v.map_d, sub_self]⟩ :
      LinearMap.ker v.toLinearMap))
    (sub_mem hu (Y.map_mem n y hy)) (Subtype.ext <| ((Mod.kerι v).map_pow _ _).trans <| by
      change (Y.d ^ (p - 1)) (u - Y.d y) = 0
      rw [map_sub, hup, ← Module.End.mul_apply _ Y.d, ← pow_succ,
        Nat.sub_add_cancel (Fact.out : p.Prime).pos, Y.pow_eq_zero, LinearMap.zero_apply, sub_zero])
  refine ⟨y + b.1, add_mem hy hb, ?_, ?_⟩
  · rw [map_add, show v.toLinearMap b.1 = 0 from b.2, add_zero]
  · rw [map_add, show Y.d b.1 = u - Y.d y from congrArg Subtype.val hbz]
    exact add_sub_cancel _ _

end PDG
