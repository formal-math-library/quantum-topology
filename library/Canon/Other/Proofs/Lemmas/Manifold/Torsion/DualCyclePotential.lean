import Canon.Other.Proofs.Lemmas.Combinatorics.CyclePotential
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonWalk

/-!
# Potentials of weights on the middle faces

An additive weight on the pairs of middle faces whose sums round the dual cycles vanish is the
difference of a potential, when the tetrahedra round each middle face are joined through triangles
on it: the potential of the dual graph spreads to the lower faces.

## Main results

* `Canon.IsCoreComplex.exists_potential_of_dualCycles`.
-/

noncomputable section

open Finset

namespace Canon

variable {V : Type} [LinearOrder V] {K : Set (Finset V)} {C : Finset V}

/-- Two tetrahedra meet in a middle triangle on the face. -/
def AdjacentAbove (K : Set (Finset V)) (C x t t' : Finset V) : Prop :=
  t ∈ K ∧ t.card = 4 ∧ t' ∈ K ∧ t'.card = 4 ∧
    ∃ r, IsMiddleFace K C r ∧ r.card = 3 ∧ x ⊆ r ∧ r ⊆ t ∧ r ⊆ t'

/-- The tetrahedra meeting the core, joined through middle triangles. -/
def coreDualGraph (K : Set (Finset V)) (C : Finset V) : SimpleGraph (Finset V) where
  Adj t t' := t ≠ t' ∧ IsMiddleFace K C t ∧ t.card = 4 ∧ IsMiddleFace K C t' ∧ t'.card = 4 ∧
    IsMiddleFace K C (t ∩ t') ∧ (t ∩ t').card = 3
  symm := ⟨fun t t' ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ =>
    ⟨h₁.symm, h₄, h₅, h₂, h₃, inter_comm t t' ▸ h₆, inter_comm t t' ▸ h₇⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {o : Finset V → ℤ} {A : Type} [AddCommGroup A]

/-- An additive weight whose sums round the dual cycles vanish is a difference of a potential. -/
theorem IsCoreComplex.exists_potential_of_dualCycles (h : IsCoreComplex K C o)
    (hconn : ∀ x, IsMiddleFace K C x → ∀ t ∈ K, ∀ t' ∈ K, t.card = 4 → t'.card = 4 → x ⊆ t →
      x ⊆ t' → Relation.ReflTransGen (AdjacentAbove K C x) t t')
    (w : Finset V → Finset V → A)
    (hw : ∀ a b c, IsMiddleFace K C a → b ∈ K → c ∈ K → a ⊆ b → b ⊆ c → w a c = w a b + w b c)
    (hcyc : ∀ k τ, IsDualCycle K C k τ → ∑ i ∈ range k,
      (w (τ (i + 1) ∩ τ (i + 1 + 1)) (τ (i + 1)) -
        w (τ (i + 1) ∩ τ (i + 1 + 1)) (τ (i + 1 + 1))) = 0) :
    ∃ φ : Finset V → A, ∀ a b, IsMiddleFace K C a → b ∈ K → a ⊆ b → w a b = φ a - φ b := by
  classical
  set ω : Finset V → Finset V → A := fun t t' => w (t ∩ t') t - w (t ∩ t') t'
  have hG : ∀ (u : Finset V) (p : (coreDualGraph K C).Walk u u), p.IsCycle → p.weightSum ω = 0 := by
    intro u p hp
    have hlen := hp.three_le_length
    set k := p.length
    let τ : ℕ → Finset V := fun i => p.getVert (i % k)
    have hsucc : ∀ i, τ (i + 1) = p.getVert (i % k + 1) := fun i => by
      show p.getVert ((i + 1) % k) = _
      rcases Nat.lt_or_ge (i % k + 1) k with hlt | hge
      · rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega), Nat.mod_eq_of_lt hlt]
      · have := Nat.mod_lt i (show k > 0 by omega)
        rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega), show i % k + 1 = k by omega, Nat.mod_self,
          SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
    have hadj : ∀ i, (coreDualGraph K C).Adj (τ i) (τ (i + 1)) := fun i => by
      rw [hsucc]
      exact p.adj_getVert_succ (Nat.mod_lt i (by omega))
    have hτ : IsDualCycle K C k τ :=
      { three_le := hlen
        periodic := fun i => by simp [τ]
        tet := fun i => ⟨(hadj i).2.1, (hadj i).2.2.1⟩
        wall := fun i => (hadj i).2.2.2.2.2
        injOn := fun i hi j hj e => by
          simp only [τ, Nat.mod_eq_of_lt (Set.mem_Iio.1 hi),
            Nat.mod_eq_of_lt (Set.mem_Iio.1 hj)] at e
          exact hp.getVert_injOn' (show i ≤ p.length - 1 by simp only [Set.mem_Iio] at hi; omega)
            (show j ≤ p.length - 1 by simp only [Set.mem_Iio] at hj; omega) e }
    rw [SimpleGraph.Walk.weightSum_eq_sum_range]
    have e : ∀ i < k, ω (p.getVert i) (p.getVert (i + 1)) =
        w (τ i ∩ τ (i + 1)) (τ i) - w (τ i ∩ τ (i + 1)) (τ (i + 1)) := fun i hi => by
      rw [hsucc]
      simp [ω, τ, Nat.mod_eq_of_lt hi]
    rw [sum_congr rfl fun i hi => e i (mem_range.1 hi), ← hcyc k τ hτ]
    have hper : ∀ i, w (τ (i + k) ∩ τ (i + k + 1)) (τ (i + k)) -
        w (τ (i + k) ∩ τ (i + k + 1)) (τ (i + k + 1)) =
        w (τ i ∩ τ (i + 1)) (τ i) - w (τ i ∩ τ (i + 1)) (τ (i + 1)) := fun i => by
      rw [show i + k + 1 = i + 1 + k by omega, hτ.periodic, hτ.periodic]
    have h1 := sum_range_succ (fun i => w (τ i ∩ τ (i + 1)) (τ i) -
      w (τ i ∩ τ (i + 1)) (τ (i + 1))) k
    rw [sum_range_succ'] at h1
    have h0 := hper 0
    simp only [zero_add] at h0 h1
    rw [h0] at h1
    exact (add_right_cancel h1).symm
  have hanti : ∀ t t', (coreDualGraph K C).Adj t t' → ω t t' + ω t' t = 0 := fun t t' _ => by
    simp only [ω, inter_comm t' t]
    abel
  obtain ⟨φ₀, hφ₀⟩ := SimpleGraph.exists_potential_of_cycles hanti hG
  have htet : ∀ x, IsMiddleFace K C x → ∃ t ∈ K, x ⊆ t ∧ t.card = 4 :=
    fun x hx => h.exists_tet x hx.mem
  choose top htop hsub hcard using htet
  let φ : Finset V → A := fun x =>
    if hx : IsMiddleFace K C x then w x (top x hx) + φ₀ (top x hx) else 0
  -- the value at any tetrahedron above
  have hval : ∀ x, IsMiddleFace K C x → ∀ t ∈ K, x ⊆ t → t.card = 4 → φ x = w x t + φ₀ t := by
    intro x hx t ht hxt ht4
    simp only [φ, dif_pos hx]
    have hstep : ∀ {u}, Relation.ReflTransGen (AdjacentAbove K C x) (top x hx) u →
        w x u + φ₀ u = w x (top x hx) + φ₀ (top x hx) := by
      intro u hu
      induction hu with
      | refl => rfl
      | @tail u u' _ hs ih =>
        obtain ⟨huK, hu4, huK', hu4', r, hr, hr3, hxr, hru, hru'⟩ := hs
        rw [← ih]
        by_cases hne : u = u'
        · rw [hne]
        have hr' : r = u ∩ u' := eq_of_subset_of_card_le (subset_inter hru hru') (by
          have hss : u ∩ u' ⊂ u := inter_subset_left.ssubset_of_ne fun e =>
            hne (eq_of_subset_of_card_le (inter_eq_left.1 e) (by rw [hu4, hu4']))
          have := card_lt_card hss
          omega)
        have hadj : (coreDualGraph K C).Adj u u' := ⟨hne, hr.of_subset huK hru, hu4,
          hr.of_subset huK' hru', hu4', hr' ▸ hr, hr' ▸ hr3⟩
        have hω := hφ₀ u u' hadj
        simp only [ω, ← hr'] at hω
        rw [hw x r u hx hr.mem huK hxr hru, hw x r u' hx hr.mem huK' hxr hru']
        linear_combination (norm := abel) -hω
    exact (hstep (hconn x hx _ (htop x hx) t ht (hcard x hx) ht4 (hsub x hx) hxt)).symm
  refine ⟨φ, fun a b ha hb hab => ?_⟩
  have hbm := ha.of_subset hb hab
  obtain ⟨t, ht, hbt, ht4⟩ := h.exists_tet b hb
  rw [hval a ha t ht (hab.trans hbt) ht4, hval b hbm t ht hbt ht4,
    hw a b t ha hb ht hab hbt]
  abel

end Canon

end
