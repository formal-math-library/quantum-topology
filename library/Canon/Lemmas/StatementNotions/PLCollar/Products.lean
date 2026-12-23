/-
Products of manifolds with intervals.
-/
import Canon.Lemmas.StatementNotions.PLCollar.Union

/-!
# Products with intervals

Products of piecewise-linear manifolds with intervals are manifolds.  The interval gives the first
coordinate of the product.

## Main definitions

* `PLTopology.prodSet Q P`: the product of `Q ⊆ ℝ` and `P ⊆ ℝᴺ` in `ℝᴺ⁺¹`.

## Main results

* `PLTopology.isLocallyCube_prodSet`: products of manifolds and intervals are manifolds.
* `PLTopology.mem_boundarySet_prodSet_iff`: their boundary points.
-/

open Set Filter Topology PLBlob

namespace PLTopology

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {N N' k : ℕ}

/-- The product of `Q ⊆ ℝ` and `P ⊆ ℝᴺ` in `ℝᴺ⁺¹`. -/
def prodSet (Q : Set ℝ) (P : Set (Fin N → ℝ)) : Set (Fin (N + 1) → ℝ) :=
  {p | p 0 ∈ Q ∧ Fin.tail p ∈ P}

@[simp] theorem cons_mem_prodSet {Q : Set ℝ} {P : Set (Fin N → ℝ)} {c : ℝ} {x : Fin N → ℝ} :
    (Fin.cons c x : Fin (N + 1) → ℝ) ∈ prodSet Q P ↔ c ∈ Q ∧ x ∈ P := Iff.rfl

theorem SameGerm.mem {P : Set V} {x : V} {Q : Set W} {y : W} (h : SameGerm P x Q y) : x ∈ P :=
  h.choose_spec.choose_spec.mem

theorem sameGerm_prod_prodSet {Q : Set ℝ} {P : Set (Fin N → ℝ)} {c : ℝ} {x : Fin N → ℝ}
    (hc : c ∈ Q) (hx : x ∈ P) :
    SameGerm (P ×ˢ Q) (x, c) (prodSet Q P) (Fin.cons c x) := by
  refine ⟨fun p => Fin.cons p.2 p.1, fun w => (Fin.tail w, w 0), isGermIso_linear ?_ ?_
    (fun _ => by simp) (fun _ => by simp) ⟨hx, hc⟩ fun _ => and_comm⟩
  · refine ⟨fun p q => ?_, fun c p => ?_⟩ <;>
      refine funext fun i => Fin.cases ?_ (fun i => ?_) i <;> simp
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem SameGerm.prodSet {P : Set (Fin N → ℝ)} {x : Fin N → ℝ} {P' : Set (Fin N' → ℝ)}
    {x' : Fin N' → ℝ} {Q Q' : Set ℝ} {c c' : ℝ} (h' : SameGerm Q c Q' c')
    (h : SameGerm P x P' x') :
    SameGerm (prodSet Q P) (Fin.cons c x) (prodSet Q' P') (Fin.cons c' x') := by
  obtain ⟨f, g, h⟩ := h
  obtain ⟨f', g', h'⟩ := h'
  exact (sameGerm_prod_prodSet h'.mem h.mem).symm.trans (.trans ⟨_, _, h.prodMap h'⟩
    (sameGerm_prod_prodSet h'.mem_right h.mem_right))

theorem prodSet_orthant : prodSet (Ici 0) (orthant k) = orthant (k + 1) :=
  Set.ext fun _ => ⟨fun h i => Fin.cases h.1 h.2 i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

/-- The germs of a compact interval. -/
theorem exists_sameGerm_Icc {s t c : ℝ} (hst : s < t) (hc : c ∈ Icc s t) :
    ∃ c', (c' = 0 ↔ c = s ∨ c = t) ∧ SameGerm (Icc s t) c (Ici (0 : ℝ)) c' := by
  have hid : IsPLOn (fun z : ℝ => z) univ := isPLOn_id univ
  have hconst := fun a : ℝ => isPLOn_const (E := ℝ) a univ
  rcases hc.2.lt_or_eq with h | rfl
  · refine ⟨c - s, by simp [sub_eq_zero, h.ne], fun z => z - s, fun z => z + s, .of_affine hc rfl
      ⟨univ, univ_mem, hid.sub (hconst s)⟩
      ⟨univ, univ_mem, hid.add (hconst s)⟩
      (.of_forall fun z hz => ⟨sub_nonneg.2 hz.1, by simp⟩) ?_⟩
    filter_upwards [gt_mem_nhds (sub_lt_sub_right h s)] with z hz hz0
    exact ⟨⟨le_add_of_nonneg_left hz0, by linarith⟩, by simp⟩
  · refine ⟨0, by simp, fun z => c - z, fun z => c - z, .of_affine hc (sub_self c)
      ⟨univ, univ_mem, (hconst c).sub hid⟩
      ⟨univ, univ_mem, (hconst c).sub hid⟩
      (.of_forall fun z hz => ⟨sub_nonneg.2 hz.2, by simp⟩) ?_⟩
    filter_upwards [gt_mem_nhds (sub_pos.2 hst)] with z hz hz0
    exact ⟨⟨by linarith, sub_le_self c hz0⟩, by simp⟩

/-- The boundary points of a manifold of any dimension; in dimension `0` there are none. -/
def rimSet : ℕ → Set V → Set V
  | 0, _ => ∅
  | k + 1, P => boundarySet (k + 1) P

theorem mem_rimSet_iff_of_sameGerm [FiniteDimensional ℝ V] {P : Set V} {x : V} {y : Fin k → ℝ}
    (h : SameGerm P x (orthant k) y) : x ∈ rimSet k P ↔ ∃ i, y i = 0 := by
  cases k with
  | zero => simp [rimSet]
  | succ k =>
    exact (mem_boundarySet_iff_of_sameGerm h).trans (mem_boundarySet_orthant_iff h.symm.mem)

theorem exists_sameGerm_prodSet {P : Set (Fin N → ℝ)} {x : Fin N → ℝ} {s t c : ℝ} (hst : s < t)
    (hc : c ∈ Icc s t) (h : IsLocallyCube k P x) (hx : x ∈ P) :
    ∃ y : Fin (k + 1) → ℝ, (y 0 = 0 ↔ c = s ∨ c = t) ∧ SameGerm P x (orthant k) (Fin.tail y) ∧
      SameGerm (prodSet (Icc s t) P) (Fin.cons c x) (orthant (k + 1)) y := by
  obtain ⟨y, hy⟩ := exists_sameGerm_orthant h hx
  obtain ⟨c', hc', h'⟩ := exists_sameGerm_Icc hst hc
  exact ⟨Fin.cons c' y, hc', hy, prodSet_orthant ▸ h'.prodSet hy⟩

/-- Products of manifolds with intervals are manifolds. -/
theorem isLocallyCube_prodSet {P : Set (Fin N → ℝ)} {s t : ℝ} (hst : s < t) {p : Fin (N + 1) → ℝ}
    (hp : p ∈ prodSet (Icc s t) P) (h : IsLocallyCube k P (Fin.tail p)) :
    IsLocallyCube (k + 1) (prodSet (Icc s t) P) p := by
  obtain ⟨y, -, -, hy⟩ := exists_sameGerm_prodSet hst hp.1 h hp.2
  rw [Fin.cons_self_tail] at hy
  exact isLocallyCube_of_sameGerm hy (isLocallyCube_orthant hy.symm.mem)

/-- The boundary of the product of a manifold with an interval. -/
theorem mem_boundarySet_prodSet_iff {P : Set (Fin N → ℝ)} {s t : ℝ} (hst : s < t)
    {p : Fin (N + 1) → ℝ} (hp : p ∈ prodSet (Icc s t) P) (h : IsLocallyCube k P (Fin.tail p)) :
    p ∈ boundarySet (k + 1) (prodSet (Icc s t) P) ↔
      p 0 = s ∨ p 0 = t ∨ Fin.tail p ∈ rimSet k P := by
  obtain ⟨y, hy0, hyt, hy⟩ := exists_sameGerm_prodSet hst hp.1 h hp.2
  rw [Fin.cons_self_tail] at hy
  rw [mem_boundarySet_iff_of_sameGerm hy, mem_boundarySet_orthant_iff hy.symm.mem,
    Fin.exists_fin_succ, hy0, or_assoc, mem_rimSet_iff_of_sameGerm hyt]
  rfl

end PLTopology
