/-
The small vertices are standard vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.SmallFamilies
import Canon.Lemmas.LowDimensionalTopology.Fibred.SmallRigid
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.StandardGraph

/-!
# Small standard vertices

A Klein vertex with trivial parity, a mirrored cusp whose even part is its edge group, and a
Moebius vertex with odd reflections, each marked by its end and without fibre, are standard small
vertices.

## Main results

* `LowDimensionalTopology.Refuter.isStandardVertex_klein`, `LowDimensionalTopology.Refuter.isStandardVertex_cusp`,
  `LowDimensionalTopology.Refuter.isStandardVertex_moebius`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred DihedralGroup

namespace LowDimensionalTopology.Refuter

variable {G : Type} [Group G] {X : MarkedVertex G} {small : Prop} {e : ℕ}

/-- A small vertex with one end of index two is standard once its even part is. -/
theorem isStandardVertex_of_small (hs : small) (hf : X.fibre = 1) (he : X.ends = [e])
    (htor : ∀ a, X.parity a = 1 → ∀ n : ℕ, 0 < n → a ^ n = 1 → a = 1)
    (hinj : (X.mark e).Injective) (hev : IsEvenEnd X.parity (X.mark e)) {g : G}
    (hidx : (X.mark e).range.index = 2) (hg : g ∉ (X.mark e).range)
    (hsq : ∀ a b, X.parity a = 1 → X.parity b = 1 → Commute (a * a) (b * b)) :
    IsStandardVertex X small where
  fibre_conj g := Or.inl (by simp [hf])
  torsionFree a ha hfin := by
    obtain ⟨n, hn, han⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    exact htor a ha n hn han
  injective i hi := by
    rw [he, List.mem_singleton] at hi
    exact hi ▸ hinj
  evenEnd i hi := by
    rw [he, List.mem_singleton] at hi
    exact hi ▸ hev
  star h := absurd hs h
  rigid h := absurd hs h
  small_end _ := ⟨e, he, g, hg, mem_or_inv_mul_mem_of_index_two hidx hg⟩
  small_squares _ := hsq

/-- **A Klein vertex is standard.** -/
theorem isStandardVertex_klein {ι : TorusEnd →* G} {a t : G} (h : IsKleinVertex ι.range a t)
    (ha : ι firstVec = a) (ht : ι secondVec = t * t) (hs : small) (hf : X.fibre = 1)
    (he : X.ends = [e]) (hm : X.mark e = .inl ι) (hp : ∀ x, X.parity x = 1) :
    IsStandardVertex X small :=
  isStandardVertex_of_small hs hf he (fun _ _ _ hn hx => h.eq_one_of_pow hn hx)
    (by rw [hm]; exact h.injective ha ht) (by rw [hm]; exact fun y => hp _)
    (by rw [hm]; exact h.index_eq) (by rw [hm]; exact h.not_mem)
    fun x y _ _ => h.commute_sq x y

/-- **A mirrored cusp is standard.** -/
theorem isStandardVertex_cusp {ι : TorusEnd →* G} {r : G} (h : IsMirroredCusp ι.range r)
    (hι : Function.Injective ι) (hs : small) (hf : X.fibre = 1) (he : X.ends = [e])
    (hm : X.mark e = .inl ι) (hp : ∀ x, X.parity x = 1 ↔ x ∈ ι.range) :
    IsStandardVertex X small :=
  isStandardVertex_of_small hs hf he
    (fun _ ha _ hn hx => h.eq_one_of_pow (Q := X.parity.ker) hι
      (fun hr => h.not_mem ((hp r).1 hr)) ha hn hx)
    (by rw [hm]; exact hι) (by rw [hm]; exact fun y => (hp _).2 ⟨y, rfl⟩)
    (by rw [hm]; exact h.index_eq) (by rw [hm]; exact h.not_mem)
    fun x y _ _ => h.commute_sq x y

/-- **A Moebius vertex is standard.** -/
theorem isStandardVertex_moebius {ι : AnnulusEnd →* G} {g : G} (h : IsMoebiusVertex ι g)
    (hs : small) (hf : X.fibre = 1) (he : X.ends = [e]) (hm : X.mark e = .inr ι)
    (hodd : ∀ i, X.parity (ι (1, sr i)) ≠ 1) : IsStandardVertex X small := by
  have hz : ∀ a : Multiplicative (ZMod 2), a ≠ 1 → a = Multiplicative.ofAdd 1 := by decide
  have hsq : ∀ a : Multiplicative (ZMod 2), a * a = 1 := by decide
  refine isStandardVertex_of_small hs hf he
    (fun _ ha _ hn hx => h.eq_one_of_pow (Q := X.parity.ker) (hodd 0) ha hn hx)
    (by rw [hm]; exact h.injective) ?_ (g := g) (by rw [hm]; exact h.index_eq)
    (by rw [hm]; exact h.not_mem) fun x y _ _ => h.commute_sq x y
  rw [hm]
  refine ⟨fun t => ?_, fun i => hz _ (hodd i)⟩
  rw [show ((t, 1) : AnnulusEnd) = (Multiplicative.ofAdd 1, 1) ^ t.toAdd by
      ext <;> simp [← ofAdd_zsmul], map_zpow, ← h.sq_eq, map_zpow, map_mul, hsq, one_zpow]

end LowDimensionalTopology.Refuter
