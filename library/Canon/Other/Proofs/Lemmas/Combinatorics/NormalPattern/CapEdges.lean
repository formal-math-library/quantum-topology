import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Count
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Surface
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The edges dual to an edge function on the boundary

With the corners of a boundary triangle in order, an edge function `w` mod 2 gives each side its
value from the least corner to the least end of that side. The edges that get an odd total over
their boundary triangles are dual to `w` on the boundary surface: a pattern has an odd number of
points on them exactly when no labelling of its boundary points changes by `w` along the boundary
arcs, for a pattern whose boundary arcs are connected.

## Main definitions

* `Canon.TetraComplex.rimValue`: the value of a side of a triangle.
* `Canon.TetraComplex.capEdges`: the edges of odd total.

## Main results

* `Canon.TetraComplex.Pattern.countOn_capEdges_eq_zero`: a labelling makes the count even.
* `Canon.TetraComplex.Pattern.exists_potential`: an even count gives a labelling.
-/

namespace Canon.TetraComplex

variable {V : Type*} [LinearOrder V] (K : TetraComplex V)

/-- The value of `w` from the least corner of a triangle to the least end of one of its sides. -/
def rimValue (w : V → V → ZMod 2) (F e : Finset V) : ZMod 2 :=
  ∑ a ∈ F with ∀ c ∈ F, a ≤ c, ∑ b ∈ e with ∀ c ∈ e, b ≤ c, w a b

/-- The edges on which the rim values over the boundary triangles have an odd total. -/
def capEdges (w : V → V → ZMod 2) : Finset (Finset V) :=
  {e ∈ K.edges | ∑ F ∈ K.trianglesAt e with (K.tetsAt F).card = 1, rimValue w F e = 1}

/-- The least element as a filter. -/
theorem filter_le_eq_singleton {s : Finset V} (h : s.Nonempty) :
    ({a ∈ s | ∀ c ∈ s, a ≤ c} : Finset V) = {s.min' h} := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun ⟨ha, hle⟩ => le_antisymm (hle _ (s.min'_mem h)) (s.min'_le a ha),
    fun e => e ▸ ⟨s.min'_mem h, fun c hc => s.min'_le c hc⟩⟩

/-- The rim value by the least elements. -/
theorem rimValue_eq (w : V → V → ZMod 2) {F e : Finset V} (hF : F.Nonempty) (he : e.Nonempty) :
    rimValue w F e = w (F.min' hF) (e.min' he) := by
  simp [rimValue, filter_le_eq_singleton hF, filter_le_eq_singleton he]

/-- Where `w` adds up on the corners, two rim values differ by `w` between the least ends. -/
theorem rimValue_add_rimValue {w : V → V → ZMod 2} {F e e' : Finset V}
    (hw : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, w a b + w b c = w a c) (he : e.Nonempty) (he' : e'.Nonempty)
    (heF : e ⊆ F) (he'F : e' ⊆ F) :
    rimValue w F e + rimValue w F e' = w (e.min' he) (e'.min' he') := by
  have hF : F.Nonempty := he.mono heF
  rw [rimValue_eq w hF he, rimValue_eq w hF he']
  have ha := F.min'_mem hF
  have hb := heF (e.min'_mem he)
  have hc := he'F (e'.min'_mem he')
  have h := hw _ ha _ hb _ hc
  generalize w (F.min' hF) (e.min' he) = p, w (F.min' hF) (e'.min' he') = q,
    w (e.min' he) (e'.min' he') = r at h ⊢
  revert h p q r
  decide

variable {K}

/-- Such an edge lies on a boundary triangle. -/
theorem exists_boundary_of_mem_capEdges {w : V → V → ZMod 2} {e : Finset V}
    (he : e ∈ K.capEdges w) : ∃ F ∈ K.trianglesAt e, (K.tetsAt F).card = 1 := by
  by_contra h
  push Not at h
  have := (Finset.mem_filter.1 he).2
  rw [Finset.sum_eq_zero fun F hF => absurd (Finset.mem_filter.1 hF).2
    (h F (Finset.mem_filter.1 hF).1)] at this
  exact zero_ne_one this

namespace Pattern

variable {P : K.Pattern} {w : V → V → ZMod 2}

/-- The incidences of a pattern on the boundary. -/
def boundaryIncidences (P : K.Pattern) : Finset (Finset V × (Finset V × ℤ)) :=
  {q ∈ P.incidences | (K.tetsAt q.1).card = 1}

/-- Membership in the incidences on the boundary. -/
theorem mem_boundaryIncidences {q : Finset V × (Finset V × ℤ)} :
    q ∈ P.boundaryIncidences ↔ P.IsIncidence q.1 q.2 ∧ K.IsBoundaryTriangle q.1 := by
  simp only [boundaryIncidences, Finset.mem_filter, mem_incidences]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, h.1, h'⟩, fun ⟨h, h'⟩ => ⟨h, h'.2⟩⟩

/-- The count on the dual edges is the total of the rim values at the incidences on the
boundary. -/
theorem countOn_capEdges (P : K.Pattern) (w : V → V → ZMod 2) :
    (P.countOn (K.capEdges w) : ZMod 2) =
      ∑ q ∈ P.boundaryIncidences, rimValue w q.1 q.2.1 := by
  rw [countOn, ← Finset.sum_boole]
  rw [boundaryIncidences, incidences, Finset.filter_filter, Finset.sum_filter,
    Finset.sum_product_right]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsum : (∑ F ∈ K.triangles, if x.1 ⊆ F ∧ (K.tetsAt F).card = 1 then rimValue w F x.1 else 0)
      = ∑ F ∈ K.trianglesAt x.1 with (K.tetsAt F).card = 1, rimValue w F x.1 := by
    rw [← Finset.sum_filter, trianglesAt, Finset.filter_filter]
  rw [hsum]
  have key : ∀ a : ZMod 2, (if a = 1 then (1 : ZMod 2) else 0) = a := by decide
  simp only [capEdges, Finset.mem_filter, P.mem_edges x hx, true_and, key]

open Classical in
/-- A labelling of the points that changes by the rim values along the boundary arcs makes the
count on the dual edges even. -/
theorem countOn_capEdges_eq_zero (hK : K.IsPseudoManifold) (ψ : Finset V × ℤ → ZMod 2)
    (hψ : ∀ F x, K.IsBoundaryTriangle F → P.IsIncidence F x →
      rimValue w F x.1 + rimValue w F (P.partner F x).1 = ψ x + ψ (P.partner F x)) :
    (P.countOn (K.capEdges w) : ZMod 2) = 0 := by
  have hψ0 : ∑ q ∈ P.boundaryIncidences, ψ q.2 = 0 := by
    rw [boundaryIncidences, incidences, Finset.filter_filter, Finset.sum_filter,
      Finset.sum_product_right]
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_eq_zero_of_left ?_ _
    rw [← hK.even_boundary_trianglesAt (P.card_fst hx), trianglesAt, Finset.filter_filter]
    congr 2
    ext F
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.1, h.1, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.2⟩⟩
  have h : ∑ q ∈ P.boundaryIncidences, (rimValue w q.1 q.2.1 + ψ q.2) = 0 := by
    refine Finset.sum_involution (fun q _ => (q.1, P.partner q.1 q.2)) (fun q hq => ?_)
      (fun q hq _ e => ?_) (fun q hq => ?_) fun q hq => ?_
    all_goals obtain ⟨hi, hb⟩ := mem_boundaryIncidences.1 hq
    · have := hψ q.1 q.2 hb hi
      generalize rimValue w q.1 q.2.1 = a, rimValue w q.1 (P.partner q.1 q.2).1 = b, ψ q.2 = c,
        ψ (P.partner q.1 q.2) = d at this ⊢
      revert this a b c d
      decide
    · exact hi.partner_ne (congrArg Prod.snd e)
    · exact mem_boundaryIncidences.2 ⟨hi.partner, hb⟩
    · exact Prod.ext rfl hi.partner_partner
  rw [Finset.sum_add_distrib, hψ0, add_zero] at h
  rw [countOn_capEdges, h]

/-- An even count on the dual edges gives such a labelling, when each boundary edge is in two
boundary triangles and the boundary arcs are connected: every labelling constant along them is
constant on the points of the boundary. -/
theorem exists_potential
    (hdeg : ∀ x ∈ P.pts, K.IsBoundaryEdge x.1 →
      {F ∈ K.trianglesAt x.1 | (K.tetsAt F).card = 1}.card = 2)
    (hconn : ∀ f : Finset V × ℤ → ZMod 2,
      (∀ F x, K.IsBoundaryTriangle F → P.IsIncidence F x → f (P.partner F x) = f x) →
      ∀ x ∈ P.pts, K.IsBoundaryEdge x.1 → ∀ y ∈ P.pts, K.IsBoundaryEdge y.1 → f x = f y)
    (h0 : (P.countOn (K.capEdges w) : ZMod 2) = 0) :
    ∃ ψ : Finset V × ℤ → ZMod 2, ∀ F x, K.IsBoundaryTriangle F → P.IsIncidence F x →
      rimValue w F x.1 + rimValue w F (P.partner F x).1 = ψ x + ψ (P.partner F x) := by
  classical
  let B := P.boundaryIncidences
  let δ : (Finset V × ℤ → ZMod 2) →ₗ[ZMod 2] ({q // q ∈ B} → ZMod 2) :=
    { toFun := fun ψ q => ψ q.1.2 + ψ (P.partner q.1.1 q.1.2)
      map_add' := fun a b => funext fun q => by simp; ring
      map_smul' := fun r a => funext fun q => by simp; ring }
  let t : {q // q ∈ B} → ZMod 2 := fun q =>
    rimValue w q.1.1 q.1.2.1 + rimValue w q.1.1 (P.partner q.1.1 q.1.2).1
  suffices ht : t ∈ LinearMap.range δ by
    obtain ⟨ψ, hψ⟩ := ht
    exact ⟨ψ, fun F x hb hi =>
      (congrFun hψ ⟨(F, x), mem_boundaryIncidences.2 ⟨hi, hb⟩⟩).symm⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (LinearMap.range δ) t).1
    fun φ hφ => ?_
  -- the functional on the two ends of an arc
  let c : Finset V → Finset V × ℤ → ZMod 2 := fun F x =>
    if h : (F, x) ∈ B then φ (Pi.single ⟨(F, x), h⟩ 1) else 0
  have hφc : ∀ g, φ g = ∑ q : {q // q ∈ B}, c q.1.1 q.1.2 * g q := fun g => by
    conv_lhs => rw [show g = ∑ q, g q • (Pi.single q 1 : {q // q ∈ B} → ZMod 2) from
      funext fun q => by simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    have hc : c q.1.1 q.1.2 = φ (Pi.single q 1) := dif_pos q.2
    rw [hc]
  let u : Finset V → Finset V × ℤ → ZMod 2 := fun F x => c F x + c F (P.partner F x)
  have hbd : ∀ ψ : Finset V × ℤ → ZMod 2, ∑ q ∈ B, u q.1 q.2 * ψ q.2 = 0 := fun ψ => by
    have := (Submodule.mem_dualAnnihilator φ).1 hφ _ ⟨ψ, rfl⟩
    rw [hφc, ← Finset.attach_eq_univ] at this
    replace this : ∑ q ∈ B, c q.1 q.2 * (ψ q.2 + ψ (P.partner q.1 q.2)) = 0 :=
      (Finset.sum_attach B fun q => c q.1 q.2 * (ψ q.2 + ψ (P.partner q.1 q.2))).symm.trans this
    rw [← this]
    simp only [u, add_mul, mul_add, Finset.sum_add_distrib]
    refine congrArg₂ _ rfl ?_
    refine Finset.sum_bij' (fun q _ => (q.1, P.partner q.1 q.2))
      (fun q _ => (q.1, P.partner q.1 q.2)) ?_ ?_ ?_ ?_ ?_
    all_goals
      intro q hq
      obtain ⟨hi, hb⟩ := mem_boundaryIncidences.1 hq
    · exact mem_boundaryIncidences.2 ⟨hi.partner, hb⟩
    · exact mem_boundaryIncidences.2 ⟨hi.partner, hb⟩
    · exact Prod.ext rfl hi.partner_partner
    · exact Prod.ext rfl hi.partner_partner
    · rw [hi.partner_partner]
  -- so it is constant at every point, and then on all
  have hu : ∀ F x, K.IsBoundaryTriangle F → P.IsIncidence F x →
      u F (P.partner F x) = u F x := fun F x _ hi => by
    simp only [u, hi.partner_partner, add_comm]
  have hmeet : ∀ x ∈ P.pts, ∀ F ∈ K.trianglesAt x.1, (K.tetsAt F).card = 1 →
      ∀ G ∈ K.trianglesAt x.1, (K.tetsAt G).card = 1 → u F x = u G x := by
    intro x hx F hF hF1 G hG hG1
    rcases eq_or_ne F G with rfl | hne
    · rfl
    have hFb : K.IsBoundaryTriangle F := ⟨(Finset.mem_filter.1 hF).1, hF1⟩
    have e : ({H ∈ K.trianglesAt x.1 | (K.tetsAt H).card = 1} : Finset _) = {F, G} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · simp [Finset.insert_subset_iff, hF, hF1, hG, hG1]
      · rw [hdeg x hx ⟨F, hF, hFb⟩, Finset.card_pair hne]
    have h := hbd fun y => if y = x then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, B, boundaryIncidences, incidences,
      Finset.filter_filter, Finset.sum_filter, Finset.sum_product_right] at h
    rw [Finset.sum_eq_single_of_mem x hx (fun y _ hy => by simp [hy])] at h
    simp only [if_true] at h
    rw [← Finset.sum_filter, ← Finset.filter_filter] at h
    rw [show ({H ∈ K.triangles | x.1 ⊆ H} : Finset _) = K.trianglesAt x.1 from rfl, e,
      Finset.sum_pair hne] at h
    exact CharTwo.add_eq_zero.1 h
  let f : Finset V × ℤ → ZMod 2 := fun x =>
    if h : ∃ F ∈ K.trianglesAt x.1, (K.tetsAt F).card = 1 then u h.choose x else 0
  have hf : ∀ F x, K.IsBoundaryTriangle F → P.IsIncidence F x → f x = u F x := by
    intro F x hb hi
    have h : ∃ F ∈ K.trianglesAt x.1, (K.tetsAt F).card = 1 :=
      ⟨F, Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩, hb.2⟩
    simp only [f, dif_pos h]
    exact hmeet x hi.2.1 _ h.choose_spec.1 h.choose_spec.2 F (Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩)
      hb.2
  obtain ⟨k, hk⟩ : ∃ k, ∀ q ∈ B, u q.1 q.2 = k := by
    rcases B.eq_empty_or_nonempty with e | ⟨q₀, hq₀⟩
    · exact ⟨0, by simp [e]⟩
    obtain ⟨hi₀, hb₀⟩ := mem_boundaryIncidences.1 hq₀
    refine ⟨u q₀.1 q₀.2, fun q hq => ?_⟩
    obtain ⟨hi, hb⟩ := mem_boundaryIncidences.1 hq
    rw [← hf _ _ hb hi, ← hf _ _ hb₀ hi₀]
    exact hconn f (fun F x hb hi => by
        rw [hf F _ hb hi.partner, hf F x hb hi, hu F x hb hi]) _ hi.2.1
      ⟨q.1, Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩, hb⟩ _ hi₀.2.1
      ⟨q₀.1, Finset.mem_filter.2 ⟨hi₀.1, hi₀.2.2⟩, hb₀⟩
  rw [hφc, ← Finset.attach_eq_univ]
  refine (Finset.sum_attach B fun q =>
    c q.1 q.2 * (rimValue w q.1 q.2.1 + rimValue w q.1 (P.partner q.1 q.2).1)).trans ?_
  have h2 : ∑ q ∈ B, c q.1 q.2 * rimValue w q.1 (P.partner q.1 q.2).1 =
      ∑ q ∈ B, c q.1 (P.partner q.1 q.2) * rimValue w q.1 q.2.1 := by
    refine Finset.sum_bij' (fun q _ => (q.1, P.partner q.1 q.2))
      (fun q _ => (q.1, P.partner q.1 q.2)) ?_ ?_ ?_ ?_ ?_
    all_goals
      intro q hq
      obtain ⟨hi, hb⟩ := mem_boundaryIncidences.1 hq
    · exact mem_boundaryIncidences.2 ⟨hi.partner, hb⟩
    · exact mem_boundaryIncidences.2 ⟨hi.partner, hb⟩
    · exact Prod.ext rfl hi.partner_partner
    · exact Prod.ext rfl hi.partner_partner
    · rw [hi.partner_partner]
  simp only [mul_add, Finset.sum_add_distrib, h2]
  rw [← Finset.sum_add_distrib]
  calc ∑ q ∈ B, (c q.1 q.2 * rimValue w q.1 q.2.1 + c q.1
    (P.partner q.1 q.2) * rimValue w q.1 q.2.1)
      = k * ∑ q ∈ B, rimValue w q.1 q.2.1 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q hq => by rw [← add_mul]; exact congrArg (· * _) (hk q hq)
    _ = 0 := by rw [← countOn_capEdges, h0, mul_zero]

end Pattern

end Canon.TetraComplex
