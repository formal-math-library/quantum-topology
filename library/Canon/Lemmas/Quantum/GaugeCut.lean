import Canon.Lemmas.Quantum.FlatSpectrum
import Mathlib.Tactic.Group

/-!
# A cut through the pure gauge labellings of a graph

A graph is given by a type of edges with a start and an end in a type `V` of vertices.  Its edges
are labelled by a group `G`, and a function `g` on the vertices acts on a labelling by
`x e ↦ g (tl e) * x e * (g (hd e))⁻¹`.  The pure gauge labellings are the orbit of the trivial
one.  For a splitting of the edges into two connected subgraphs with boundary `bd`, the set of
the vertices on both sides, a labelling is pure gauge exactly when both restrictions are and their
data on the boundary agree, a potential on `bd` modulo one constant.  So the equal superposition
of the pure gauge labellings has a reduced density matrix with flat spectrum of rank
`|G| ^ (n - 1)`, `n` the number of boundary vertices.

## Main definitions

* `Quantum.GaugeCut.gauge`, `Quantum.GaugeCut.IsPureGauge`: the action and the pure gauge
  labellings.
* `Quantum.GaugeCut.datum`: the potential of a pure gauge labelling on the boundary, normalised at
  a base vertex.

## Main results

* `Quantum.GaugeCut.invariant_gauge`: invariance under the transformations at single vertices is
  invariance under the whole action.
* `Quantum.GaugeCut.isPureGauge_iff_datum_eq`: gluing along the boundary.
* `Quantum.GaugeCut.sum_negMulLog_eigenvalues`, `Quantum.GaugeCut.card_eigenvalues_ne_zero`,
  `Quantum.GaugeCut.eigenvalue_eq`: the spectrum and the entropy of the reduced density matrix.
-/

open scoped ComplexConjugate

namespace Quantum.GaugeCut

variable {V α G : Type*} [Group G]

/-- The gauge transformation by a function `g` on the vertices: the label of an edge from `tl e`
to `hd e` becomes `g (tl e) * x e * (g (hd e))⁻¹`. -/
def gauge (tl hd : α → V) (g : V → G) (x : α → G) : α → G :=
  fun e => g (tl e) * x e * (g (hd e))⁻¹

/-- A labelling is pure gauge when it is a gauge transform of the trivial labelling. -/
def IsPureGauge (tl hd : α → V) (x : α → G) : Prop :=
  ∃ g : V → G, ∀ e, x e = g (tl e) * (g (hd e))⁻¹

/-- The vertices at the ends of the edges. -/
def ends (tl hd : α → V) : Set V :=
  {v | ∃ e, tl e = v ∨ hd e = v}

/-- The edges connect their ends: a property that is the same at the two ends of every edge is
the same at all the ends of edges. -/
def IsConnected (tl hd : α → V) : Prop :=
  ∀ P : V → Prop, (∀ e, P (tl e) ↔ P (hd e)) →
    ∀ u ∈ ends tl hd, ∀ w ∈ ends tl hd, P u → P w

variable (tl hd : α → V)

/-- Gauge transformations compose. -/
theorem gauge_gauge (g h : V → G) (x : α → G) :
    gauge tl hd g (gauge tl hd h x) = gauge tl hd (g * h) x := by
  funext e
  simp [gauge, mul_assoc]

/-- A gauge transform of a pure gauge labelling is pure gauge. -/
theorem IsPureGauge.gauge {tl hd : α → V} {x : α → G} (hx : IsPureGauge tl hd x) (g : V → G) :
    IsPureGauge tl hd (gauge tl hd g x) := by
  obtain ⟨h, hh⟩ := hx
  exact ⟨g * h, fun e => by simp [Quantum.GaugeCut.gauge, hh e, mul_assoc]⟩

/-- A function of the labellings that no transformation at a single vertex changes is changed by
no gauge transformation. -/
theorem invariant_gauge [Finite V] [DecidableEq V] {β : Type*} (φ : (α → G) → β)
    (hφ : ∀ v h x, φ (gauge tl hd (Pi.mulSingle v h) x) = φ x) (g : V → G) (x : α → G) :
    φ (gauge tl hd g x) = φ x := by
  have := Fintype.ofFinite V
  suffices ∀ s : Finset V, ∀ g : V → G, (∀ v ∉ s, g v = 1) → ∀ x, φ (gauge tl hd g x) = φ x from
    this Finset.univ g (fun v hv => absurd (Finset.mem_univ v) hv) x
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg x
    have : gauge tl hd g x = x := funext fun e => by simp [gauge, hg]
    rw [this]
  | insert v s hv ih =>
    intro g hg x
    have hsplit : g = Pi.mulSingle v (g v) * Function.update g v 1 := by
      funext w
      by_cases hw : w = v
      · subst hw; simp
      · simp [hw]
    rw [hsplit, ← gauge_gauge, hφ]
    refine ih _ (fun w hw => ?_) x
    by_cases hwv : w = v
    · subst hwv; simp
    · rw [Function.update_of_ne hwv]
      exact hg w (by simp [hwv, hw])

/-- A function invariant under the gauge action takes the value of the trivial labelling on
every pure gauge labelling. -/
theorem apply_eq_of_isPureGauge {β : Type*} (φ : (α → G) → β)
    (hφ : ∀ g x, φ (gauge tl hd g x) = φ x) {x : α → G} (hx : IsPureGauge tl hd x) :
    φ x = φ 1 := by
  obtain ⟨g, hg⟩ := hx
  rw [← hφ g 1]
  congr 1
  funext e
  simp [gauge, hg e]

variable {tl hd}

/-- Two potentials of one labelling of a connected graph differ by a constant on the right. -/
theorem IsConnected.potential_unique (hc : IsConnected tl hd) {g g' : V → G}
    (h : ∀ e, g (tl e) * (g (hd e))⁻¹ = g' (tl e) * (g' (hd e))⁻¹) {u w : V}
    (hu : u ∈ ends tl hd) (hw : w ∈ ends tl hd) : g u * (g w)⁻¹ = g' u * (g' w)⁻¹ := by
  have key : (g' w)⁻¹ * g w = (g' u)⁻¹ * g u := by
    refine hc (fun v => (g' v)⁻¹ * g v = (g' u)⁻¹ * g u) (fun e => ?_) u hu w hw rfl
    have he : g (tl e) = g' (tl e) * (g' (hd e))⁻¹ * g (hd e) := by
      rw [← h e, inv_mul_cancel_right]
    simp [he, mul_assoc]
  have hgu : g u = g' u * ((g' w)⁻¹ * g w) := by rw [key, mul_inv_cancel_left]
  rw [hgu]
  group

section Datum

variable (tl hd) (bd : Finset V) (b₀ : bd)

open scoped Classical in
/-- The datum of a labelling on the boundary `bd`: for a pure gauge labelling, the restriction to
`bd` of a potential, normalised to be `1` at `b₀`; for the others, the trivial function. -/
noncomputable def datum (x : α → G) : {k : bd → G // k b₀ = 1} :=
  if h : IsPureGauge tl hd x then
    ⟨fun b => h.choose b.1 * (h.choose b₀.1)⁻¹, mul_inv_cancel _⟩
  else ⟨1, rfl⟩

variable {tl hd bd}

/-- The datum does not depend on the potential. -/
theorem datum_apply (hc : IsConnected tl hd) (hbd : ∀ v ∈ bd, v ∈ ends tl hd) {x : α → G}
    {g : V → G} (hg : ∀ e, x e = g (tl e) * (g (hd e))⁻¹) (b : bd) :
    (datum tl hd bd b₀ x).1 b = g b.1 * (g b₀.1)⁻¹ := by
  have h : IsPureGauge tl hd x := ⟨g, hg⟩
  rw [datum, dif_pos h]
  exact hc.potential_unique (fun e => by rw [← h.choose_spec e, hg e]) (hbd _ b.2) (hbd _ b₀.2)

open scoped Classical in
/-- All the boundary data are taken by equally many pure gauge labellings. -/
theorem card_fiber_eq [Fintype α] [DecidableEq α] [Fintype G] [DecidableEq G]
    (hc : IsConnected tl hd) (hbd : ∀ v ∈ bd, v ∈ ends tl hd) (k k' : {k : bd → G // k b₀ = 1}) :
    (Finset.univ.filter fun x : α → G => IsPureGauge tl hd x ∧ datum tl hd bd b₀ x = k).card =
      (Finset.univ.filter fun x : α → G =>
        IsPureGauge tl hd x ∧ datum tl hd bd b₀ x = k').card := by
  suffices ∀ k k' : {k : bd → G // k b₀ = 1},
      (Finset.univ.filter fun x : α → G => IsPureGauge tl hd x ∧ datum tl hd bd b₀ x = k).card ≤
        (Finset.univ.filter fun x : α → G =>
          IsPureGauge tl hd x ∧ datum tl hd bd b₀ x = k').card from
    le_antisymm (this k k') (this k' k)
  intro k k'
  let h : V → G := fun v => if hv : v ∈ bd then k'.1 ⟨v, hv⟩ * (k.1 ⟨v, hv⟩)⁻¹ else 1
  have hh : ∀ b : bd, h b.1 = k'.1 b * (k.1 b)⁻¹ := fun b => dif_pos b.2
  refine Finset.card_le_card_of_injOn (gauge tl hd h) ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨⟨g, hg⟩, hd'⟩ := hx
    refine ⟨IsPureGauge.gauge ⟨g, hg⟩ h, Subtype.ext (funext fun b => ?_)⟩
    rw [datum_apply b₀ hc hbd (g := h * g) (fun e => by simp [gauge, hg e, mul_assoc]),
      Pi.mul_apply, Pi.mul_apply, hh b, hh b₀, k.2, k'.2]
    have hb : k.1 b = g b.1 * (g b₀.1)⁻¹ := by rw [← hd', datum_apply b₀ hc hbd hg]
    rw [hb]
    group
  · intro x _ y _ hxy
    funext e
    simpa [gauge] using congrFun hxy e

open scoped Classical in
/-- Every boundary datum is taken by some pure gauge labelling. -/
theorem card_fiber_pos [Fintype α] [DecidableEq α] [Fintype G] [DecidableEq G]
    (hc : IsConnected tl hd) (hbd : ∀ v ∈ bd, v ∈ ends tl hd) (k : {k : bd → G // k b₀ = 1}) :
    0 < (Finset.univ.filter fun x : α → G =>
      IsPureGauge tl hd x ∧ datum tl hd bd b₀ x = k).card := by
  rw [← card_fiber_eq b₀ hc hbd ⟨1, rfl⟩ k, Finset.card_pos]
  refine ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨1, fun e => by simp⟩, ?_⟩⟩
  refine Subtype.ext (funext fun b => ?_)
  rw [datum_apply b₀ hc hbd (g := 1) (fun e => by simp)]
  simp

/-- There are `|G| ^ (n - 1)` boundary data on `n` vertices. -/
theorem card_data [Fintype G] :
    Nat.card {k : bd → G // k b₀ = 1} = Fintype.card G ^ (bd.card - 1) := by
  classical
  let e : {k : bd → G // k b₀ = 1} ≃ ({b : bd // b ≠ b₀} → G) :=
    { toFun := fun k b => k.1 b.1
      invFun := fun k => ⟨fun b => if h : b = b₀ then 1 else k ⟨b, h⟩, dif_pos rfl⟩
      left_inv := fun k => Subtype.ext (funext fun b => by
        by_cases h : b = b₀
        · simp [h, k.2]
        · simp [h])
      right_inv := fun k => funext fun b => by simp [b.2] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Fintype.card_coe]

end Datum

section Cut

variable {E : Type*} (tl hd : E → V) (A : Finset E)

/-- The boundary of a set of edges: the vertices that meet an edge inside it and an edge outside
it. -/
def IsBoundary (bd : Finset V) : Prop :=
  ∀ v, v ∈ bd ↔ v ∈ ends (fun e : A => tl e) (fun e => hd e) ∧
    v ∈ ends (fun e : {e // e ∉ A} => tl e) (fun e => hd e)

/-- A connected graph split into two nonempty sets of edges has a boundary vertex. -/
theorem IsBoundary.nonempty {bd : Finset V} (hbd : IsBoundary tl hd A bd)
    (hc : IsConnected tl hd) (hA : A.Nonempty) (hB : ∃ e, e ∉ A) : bd.Nonempty := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  by_contra hno
  have hiff : ∀ e, tl e ∈ ends (fun e : A => tl e) (fun e => hd e) ↔
      hd e ∈ ends (fun e : A => tl e) (fun e => hd e) := by
    intro e
    by_cases he : e ∈ A
    · exact ⟨fun _ => ⟨⟨e, he⟩, Or.inr rfl⟩, fun _ => ⟨⟨e, he⟩, Or.inl rfl⟩⟩
    · refine ⟨fun h => absurd ⟨tl e, (hbd _).2 ⟨h, ⟨e, he⟩, Or.inl rfl⟩⟩ hno,
        fun h => absurd ⟨hd e, (hbd _).2 ⟨h, ⟨e, he⟩, Or.inr rfl⟩⟩ hno⟩
  refine hno ⟨tl b, (hbd _).2 ⟨?_, ⟨b, hb⟩, Or.inl rfl⟩⟩
  exact hc _ hiff (tl a) ⟨a, Or.inl rfl⟩ (tl b) ⟨b, Or.inl rfl⟩ ⟨⟨a, ha⟩, Or.inl rfl⟩

variable [DecidableEq E] {bd : Finset V} (b₀ : bd) (hbd : IsBoundary tl hd A bd)
  (hcA : IsConnected (fun e : A => tl e) fun e => hd e)
  (hcB : IsConnected (fun e : {e // e ∉ A} => tl e) fun e => hd e)

include hbd hcA hcB

/-- A labelling is pure gauge exactly when its two restrictions are and their data on the
boundary agree. -/
theorem isPureGauge_iff_datum_eq (a : A → G) (z : {e // e ∉ A} → G) :
    IsPureGauge tl hd ((Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ : E => G).symm (a, z)) ↔
      IsPureGauge (fun e : A => tl e) (fun e => hd e) a ∧
        IsPureGauge (fun e : {e // e ∉ A} => tl e) (fun e => hd e) z ∧
          datum (fun e : A => tl e) (fun e => hd e) bd b₀ a =
            datum (fun e : {e // e ∉ A} => tl e) (fun e => hd e) bd b₀ z := by
  classical
  have hA : ∀ v ∈ bd, v ∈ ends (fun e : A => tl e) (fun e => hd e) := fun v hv => ((hbd v).1 hv).1
  have hB : ∀ v ∈ bd, v ∈ ends (fun e : {e // e ∉ A} => tl e) (fun e => hd e) :=
    fun v hv => ((hbd v).1 hv).2
  constructor
  · rintro ⟨g, hg⟩
    have ha : ∀ e : A, a e = g (tl e) * (g (hd e))⁻¹ := fun e => by
      simpa [Equiv.piEquivPiSubtypeProd, e.2] using hg e.1
    have hz : ∀ e : {e // e ∉ A}, z e = g (tl e) * (g (hd e))⁻¹ := fun e => by
      simpa [Equiv.piEquivPiSubtypeProd, e.2] using hg e.1
    exact ⟨⟨g, ha⟩, ⟨g, hz⟩, Subtype.ext (funext fun b => by
      rw [datum_apply b₀ hcA hA ha, datum_apply b₀ hcB hB hz])⟩
  · rintro ⟨⟨ga, ha⟩, ⟨gz, hz⟩, hab⟩
    refine ⟨fun v => if v ∈ ends (fun e : A => tl e) (fun e => hd e)
      then ga v * (ga b₀.1)⁻¹ else gz v * (gz b₀.1)⁻¹, fun e => ?_⟩
    by_cases he : e ∈ A
    · have h1 : tl e ∈ ends (fun e : A => tl e) (fun e => hd e) := ⟨⟨e, he⟩, Or.inl rfl⟩
      have h2 : hd e ∈ ends (fun e : A => tl e) (fun e => hd e) := ⟨⟨e, he⟩, Or.inr rfl⟩
      simp [Equiv.piEquivPiSubtypeProd, he, h1, h2, ha ⟨e, he⟩, mul_assoc]
    · have hv : ∀ v, v ∈ ends (fun e : {e // e ∉ A} => tl e) (fun e => hd e) →
          (if v ∈ ends (fun e : A => tl e) (fun e => hd e)
            then ga v * (ga b₀.1)⁻¹ else gz v * (gz b₀.1)⁻¹) = gz v * (gz b₀.1)⁻¹ := by
        intro v hvB
        split
        · next hvA =>
          have hb := congrArg (fun k => k.1 (⟨v, (hbd v).2 ⟨hvA, hvB⟩⟩ : bd)) hab
          rwa [datum_apply b₀ hcA hA ha, datum_apply b₀ hcB hB hz] at hb
        · rfl
      beta_reduce
      rw [hv (tl e) ⟨⟨e, he⟩, Or.inl rfl⟩, hv (hd e) ⟨⟨e, he⟩, Or.inr rfl⟩]
      simp [Equiv.piEquivPiSubtypeProd, he, hz ⟨e, he⟩, mul_assoc]

variable [Fintype E] [Fintype G] [DecidableEq G] (ψ : (E → G) → ℂ) (c : ℂ)
  (hψ : ∀ x, IsPureGauge tl hd x → ψ x = c) (hψ₀ : ∀ x, ¬IsPureGauge tl hd x → ψ x = 0)

include b₀ hψ hψ₀

open scoped Classical in
/-- The rows of the amplitudes of the equal superposition of the pure gauge labellings, split at
the cut, have the inner product `N` when their boundary data agree and `0` otherwise, for an `N`
that depends on no row. -/
theorem exists_gram : ∃ N : ℂ,
    ∀ a ∈ Finset.univ.filter fun a : A → G => IsPureGauge (fun e : A => tl e) (fun e => hd e) a,
    ∀ a' ∈ Finset.univ.filter fun a : A → G => IsPureGauge (fun e : A => tl e) (fun e => hd e) a,
      ∑ z : {e // e ∉ A} → G,
        ψ ((Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ : E => G).symm (a, z)) *
          conj (ψ ((Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ : E => G).symm (a', z))) =
        if datum (fun e : A => tl e) (fun e => hd e) bd b₀ a =
          datum (fun e : A => tl e) (fun e => hd e) bd b₀ a' then N else 0 := by
  have hB : ∀ v ∈ bd, v ∈ ends (fun e : {e // e ∉ A} => tl e) (fun e => hd e) :=
    fun v hv => ((hbd v).1 hv).2
  refine ⟨((Finset.univ.filter fun z : {e // e ∉ A} → G =>
    IsPureGauge (fun e : {e // e ∉ A} => tl e) (fun e => hd e) z ∧
      datum (fun e : {e // e ∉ A} => tl e) (fun e => hd e) bd b₀ z = ⟨1, rfl⟩).card : ℂ) *
        (c * conj c), fun a ha a' ha' => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
  have hval : ∀ a, IsPureGauge (fun e : A => tl e) (fun e => hd e) a →
      ∀ z, ψ ((Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ : E => G).symm (a, z)) =
        if IsPureGauge (fun e : {e // e ∉ A} => tl e) (fun e => hd e) z ∧
          datum (fun e : A => tl e) (fun e => hd e) bd b₀ a =
            datum (fun e : {e // e ∉ A} => tl e) (fun e => hd e) bd b₀ z then c else 0 := by
    intro a ha z
    split
    · next h => exact hψ _ ((isPureGauge_iff_datum_eq tl hd A b₀ hbd hcA hcB a z).2 ⟨ha, h⟩)
    · next h =>
      exact hψ₀ _ fun h' => h ((isPureGauge_iff_datum_eq tl hd A b₀ hbd hcA hcB a z).1 h').2
  rw [Finset.sum_congr rfl fun z _ => by rw [hval a ha z, hval a' ha' z]]
  split
  · next h =>
    rw [h, ← card_fiber_eq b₀ hcB hB (datum (fun e : A => tl e) (fun e => hd e) bd b₀ a') ⟨1, rfl⟩]
    rw [Finset.natCast_card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : IsPureGauge (fun e : {e // e ∉ A} => tl e) (fun e => hd e) z ∧
        datum (fun e : A => tl e) (fun e => hd e) bd b₀ a' =
          datum (fun e : {e // e ∉ A} => tl e) (fun e => hd e) bd b₀ z
    · rw [if_pos hz, if_pos ⟨hz.1, hz.2.symm⟩]
      simp
    · rw [if_neg hz, if_neg fun hh => hz ⟨hh.1, hh.2.symm⟩]
      simp
  · next h =>
    refine Finset.sum_eq_zero fun z _ => ?_
    split <;> rename_i h1
    · rw [if_neg fun h2 => h (h1.2.trans h2.2.symm)]
      simp
    · simp

variable (ρ : Matrix (A → G) (A → G) ℂ) (hρh : ρ.IsHermitian)
  (hρ : ∀ a a', ρ a a' = ∑ z : {e // e ∉ A} → G,
    ψ ((Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ : E => G).symm (a, z)) *
      conj (ψ ((Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ : E => G).symm (a', z))))
  (hnorm : ∑ x, ψ x * conj (ψ x) = 1)

include hρ hnorm

/-- The inputs of `Quantum.FlatSpectrum` for the reduced density matrix of the equal superposition
of the pure gauge labellings. -/
theorem spectrum :
    (∑ i, Real.negMulLog (hρh.eigenvalues i)) =
        Real.log ((Fintype.card G : ℝ) ^ (bd.card - 1)) ∧
      Nat.card {i // hρh.eigenvalues i ≠ 0} = Fintype.card G ^ (bd.card - 1) ∧
      ∀ i, hρh.eigenvalues i ≠ 0 →
        hρh.eigenvalues i = ((Fintype.card G : ℝ) ^ (bd.card - 1))⁻¹ := by
  classical
  have hA : ∀ v ∈ bd, v ∈ ends (fun e : A => tl e) (fun e => hd e) := fun v hv => ((hbd v).1 hv).1
  set join := (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ : E => G).symm with hjoin
  set f := datum (fun e : A => tl e) (fun e => hd e) bd b₀ (G := G) with hf
  set S := Finset.univ.filter fun a : A → G => IsPureGauge (fun e : A => tl e) (fun e => hd e) a
  obtain ⟨N, hN⟩ := exists_gram tl hd A b₀ hbd hcA hcB ψ c hψ hψ₀
  have hsupp : ∀ a, a ∉ S → ∀ z, ψ (join (a, z)) = 0 := fun a ha z => hψ₀ _ fun h =>
    ha (Finset.mem_filter.2
      ⟨Finset.mem_univ _, ((isPureGauge_iff_datum_eq tl hd A b₀ hbd hcA hcB a z).1 h).1⟩)
  have hfib : ∀ k, (S.filter fun a => f a = k).card = (S.filter fun a => f a = ⟨1, rfl⟩).card :=
    fun k => by
      rw [Finset.filter_filter, Finset.filter_filter]
      exact card_fiber_eq b₀ hcA hA k _
  have hm : 0 < (S.filter fun a => f a = ⟨1, rfl⟩).card := by
    rw [Finset.filter_filter]
    exact card_fiber_pos b₀ hcA hA _
  have hnorm' : ∑ a, ∑ z, ψ (join (a, z)) * conj (ψ (join (a, z))) = 1 := by
    rw [← Fintype.sum_prod_type' fun a z => ψ (join (a, z)) * conj (ψ (join (a, z))), ← hnorm]
    exact join.sum_comp fun x => ψ x * conj (ψ x)
  have hK : Fintype.card {k : bd → G // k b₀ = 1} = Fintype.card G ^ (bd.card - 1) := by
    rw [← Nat.card_eq_fintype_card, card_data]
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · rw [FlatSpectrum.sum_negMulLog_eigenvalues (fun a z => ψ (join (a, z))) S f _ N hρh hρ hsupp hm
      hfib hN hnorm', hK, Nat.cast_pow]
  · rw [FlatSpectrum.card_eigenvalues_ne_zero (fun a z => ψ (join (a, z))) S f _ N hρh hρ hsupp hm
      hfib hN hnorm', hK]
  · rw [FlatSpectrum.eigenvalue_eq (fun a z => ψ (join (a, z))) S f _ N hρh hρ hsupp hm hfib hN
      hnorm' hi, hK, Nat.cast_pow]

end Cut

omit [Group G] in
/-- The logarithm of the number of boundary data, in the form `n log |G| - log |G|`. -/
theorem log_pow_card_sub_one [Fintype G] {bd : Finset V} (hbd : bd.Nonempty) :
    Real.log ((Fintype.card G : ℝ) ^ (bd.card - 1)) =
      bd.card * Real.log (Fintype.card G) - Real.log (Fintype.card G) := by
  rw [Real.log_pow, Nat.cast_sub (Finset.card_pos.2 hbd), Nat.cast_one, sub_one_mul]

end Quantum.GaugeCut
