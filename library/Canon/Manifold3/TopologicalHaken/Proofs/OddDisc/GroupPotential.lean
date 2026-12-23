/-
Group valued potentials on the patterns of discs.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Potential
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Surface

/-!
# Potentials with values in a group

A connected acyclic pattern with an arc in the boundary collapses: while some curve on a
tetrahedron is left, one of the arcs still there is on one curve only, and when no curve is left
the arcs make a forest.  So labels of the pairs of vertices that multiply inside each tetrahedron
are differences of labels of the points, whatever the group.

## Main definitions and results

* `NormalSurfaces.Haken.IsLabelling`: labels that multiply inside each tetrahedron.
* `NormalSurfaces.Haken.exists_groupPotential`: the potential.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern

namespace NormalSurfaces.Haken

variable {V G : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern} [Group G]
  {a : V → V → G} {ℓ : Finset V × ℤ → V}

/-- Labels of pairs of vertices that multiply inside each tetrahedron. -/
def IsLabelling (K : TetraComplex V) (a : V → V → G) : Prop :=
  ∀ s ∈ K.tets, ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, a u v * a v w = a u w

/-- The chains that vanish off a set of incidences. -/
def supportedOn (A : Finset (Finset V × (Finset V × ℤ))) :
    Submodule (ZMod 2) (Finset V → Finset V × ℤ → ZMod 2) where
  carrier := {c | ∀ F x, (F, x) ∉ A → c F x = 0}
  add_mem' := fun {c d} hc hd F x h => by simp [hc F x h, hd F x h]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun r c hc F x h => by simp [hc F x h]

/-- A number mod two that is not zero is one. -/
theorem eq_one_of_ne_zero : ∀ {r : ZMod 2}, r ≠ 0 → r = 1 := by decide

/-- A function of the points that is equal at both ends of every arc of a set kills the boundary
of a chain on this set. -/
theorem sum_mul_boundary_eq_zero {A : Finset (Finset V × (Finset V × ℤ))}
    (hA : ∀ i ∈ A, P.IsIncidence i.1 i.2) (hA' : ∀ i ∈ A, (i.1, P.partner i.1 i.2) ∈ A)
    {c : Finset V → Finset V × ℤ → ZMod 2} (hc : c ∈ P.chains) (hcA : c ∈ supportedOn A)
    {φ : Finset V × ℤ → ZMod 2} (hφ : ∀ i ∈ A, φ (P.partner i.1 i.2) = φ i.2) :
    ∑ w ∈ P.pts, φ w * boundary (K := K) c w = 0 := by
  classical
  have h : ∑ w ∈ P.pts, φ w * boundary (K := K) c w = ∑ i ∈ A, φ i.2 * c i.1 i.2 := by
    simp only [TetraComplex.Pattern.boundary, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine (Finset.sum_bij_ne_zero (fun i _ _ => ⟨i.2, i.1⟩) ?_ ?_ ?_ ?_).symm
    · intro i hi _
      exact Finset.mem_sigma.2 ⟨(hA i hi).2.1,
        Finset.mem_filter.2 ⟨(hA i hi).1, (hA i hi).2.2⟩⟩
    · intro i _ _ j _ _ e
      simp only [Sigma.mk.injEq, heq_eq_eq] at e
      exact Prod.ext e.2 e.1
    · rintro ⟨w, F⟩ _ hne
      by_cases hm : (F, w) ∈ A
      · exact ⟨(F, w), hm, hne, rfl⟩
      · exact absurd (by simp [hcA F w hm]) hne
    · intro i _ _
      rfl
  rw [h]
  refine Finset.sum_involution (fun i _ => (i.1, P.partner i.1 i.2)) (fun i hi => ?_)
    (fun i hi _ e => (hA i hi).partner_ne (congrArg Prod.snd e)) (fun i hi => hA' i hi)
    fun i hi => Prod.ext rfl (hA i hi).partner_partner
  rw [hφ i hi, hc.2 i.1 i.2 (hA i hi)]
  exact CharTwo.add_self_eq_zero _

/-- The boundary of an arc, paired with a function. -/
theorem sum_mul_single_add_single {x y : Finset V × ℤ} (hx : x ∈ P.pts) (hy : y ∈ P.pts)
    (φ : Finset V × ℤ → ZMod 2) :
    ∑ w ∈ P.pts, φ w * (Pi.single x 1 + Pi.single y 1 : Finset V × ℤ → ZMod 2) w = φ x + φ y := by
  classical
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', hx, hy, if_true]

/-- An arc whose incidences lie in a set is a chain on this set. -/
theorem arcChain_mem_supportedOn {A : Finset (Finset V × (Finset V × ℤ))}
    (hA' : ∀ i ∈ A, (i.1, P.partner i.1 i.2) ∈ A) {F : Finset V} {x : Finset V × ℤ}
    (hi : (F, x) ∈ A) : P.arcChain F x ∈ supportedOn A := by
  intro H w hw
  refine if_neg ?_
  rintro ⟨rfl, rfl | rfl⟩
  · exact hw hi
  · exact hw (hA' _ hi)

/-- Points joined by arcs of a set cobound a chain on it. -/
theorem exists_chain_of_eqvGen {A : Finset (Finset V × (Finset V × ℤ))}
    (hA : ∀ i ∈ A, P.IsIncidence i.1 i.2) (hA' : ∀ i ∈ A, (i.1, P.partner i.1 i.2) ∈ A)
    {x y : Finset V × ℤ}
    (h : Relation.EqvGen (fun v w => ∃ F, (F, v) ∈ A ∧ w = P.partner F v) x y) :
    ∃ c ∈ P.chains, c ∈ supportedOn A ∧
      boundary (K := K) c = Pi.single x 1 + Pi.single y 1 := by
  induction h with
  | rel v w hvw =>
    obtain ⟨F, hF, rfl⟩ := hvw
    exact ⟨_, (arcChain_spec (hA _ hF)).1, arcChain_mem_supportedOn hA' hF,
      (arcChain_spec (hA _ hF)).2⟩
  | refl v => exact ⟨0, zero_mem _, zero_mem _, by rw [map_zero, ← Pi.single_add,
      CharTwo.add_self_eq_zero, Pi.single_zero]⟩
  | symm v w _ ih =>
    obtain ⟨c, hc, hcA, hb⟩ := ih
    exact ⟨c, hc, hcA, hb.trans (add_comm _ _)⟩
  | trans u v w _ _ ih ih' =>
    obtain ⟨c, hc, hcA, hb⟩ := ih
    obtain ⟨c', hc', hcA', hb'⟩ := ih'
    refine ⟨c + c', add_mem hc hc', add_mem hcA hcA', ?_⟩
    rw [map_add, hb, hb', add_add_add_comm]
    funext z
    have solve : ∀ p q r : ZMod 2, p + q + (q + r) = p + r := by decide
    simpa [add_assoc, add_left_comm, add_comm] using solve ((Pi.single u 1 :
      Finset V × ℤ → ZMod 2) z) ((Pi.single v 1 : Finset V × ℤ → ZMod 2) z)
      ((Pi.single w 1 : Finset V × ℤ → ZMod 2) z)

/-- The two incidences in a tetrahedron at a point carry a cycle on it alike. -/
theorem apply_eq_one_of_mem_cyclesIn {s : Finset V} (hs : s ∈ K.tets)
    {d : Finset V → Finset V × ℤ → ZMod 2} (hd : d ∈ P.cyclesIn s) {F F' : Finset V}
    {x : Finset V × ℤ} (hx : d F x ≠ 0) (hF' : F' ∈ K.trianglesAt x.1) (hF's : F' ⊆ s) :
    F ⊆ s ∧ d F' x = 1 := by
  classical
  have hi : P.IsIncidence F x := by_contra fun h => hx (hd.1.1.1 F x h)
  have hFs : F ⊆ s := by_contra fun h => hx (hd.2 F x h)
  refine ⟨hFs, ?_⟩
  rcases eq_or_ne F' F with rfl | hne
  · exact eq_one_of_ne_zero hx
  have hFe : F ∈ K.trianglesAt x.1 := Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩
  have hse : s ∈ K.tetsAt x.1 := Finset.mem_filter.2 ⟨hs, hi.2.2.trans hFs⟩
  have h2 := sum_trianglesAt_in hse (P.card_fst hi.2.1)
  have hpair : ({F', F} : Finset (Finset V)) = {H ∈ K.trianglesAt x.1 | H ⊆ s} :=
    Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hF', hF's, hFe, hFs])
      (by rw [h2, Finset.card_pair hne])
  have h0 := congrFun (LinearMap.mem_ker.1 hd.1.2) x
  simp only [TetraComplex.Pattern.boundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    at h0
  rw [← Finset.sum_filter_of_ne (p := fun H => H ⊆ s)
    (fun H _ hH => by_contra fun hn => hH (hd.2 H x hn)), ← hpair, Finset.sum_pair hne,
    eq_one_of_ne_zero hx] at h0
  exact (by decide : ∀ r : ZMod 2, r + 1 = 0 → r = 1) _ h0

/-- In a connected pattern with boundary, a set of incidences that holds a curve on a tetrahedron
has one on one such curve only. -/
theorem exists_free_incidence (hK : K.IsPseudoManifold) (hc : P.IsConnected)
    (hbd : ∃ F x, P.IsIncidence F x ∧ K.IsBoundaryTriangle F)
    {A : Finset (Finset V × (Finset V × ℤ))} {s : Finset V} (hs : s ∈ K.tets)
    {d : Finset V → Finset V × ℤ → ZMod 2} (hd : d ∈ P.cyclesIn s) (hdA : d ∈ supportedOn A)
    (hd0 : d ≠ 0) :
    ∃ F x, ∃ s ∈ K.tets, ∃ d ∈ P.cyclesIn s, d ∈ supportedOn A ∧ d F x ≠ 0 ∧
      ∀ t ∈ K.tets, t ≠ s → ∀ d' ∈ P.cyclesIn t, d' ∈ supportedOn A → d' F x = 0 := by
  classical
  by_contra hcon
  simp only [not_exists, not_and, not_forall] at hcon
  -- the tetrahedra in which a point is on a curve
  let D : Finset V × ℤ → Finset V → ZMod 2 := fun w t =>
    if ∃ d ∈ P.cyclesIn t, d ∈ supportedOn A ∧ ∃ F, d F w ≠ 0 then 1 else 0
  let good : Finset V × ℤ → Prop := fun w =>
    ∃ t ∈ K.tets, ∃ d ∈ P.cyclesIn t, d ∈ supportedOn A ∧ ∃ F, d F w ≠ 0
  have hall : ∀ w, good w → ∀ t ∈ K.tetsAt w.1,
      ∃ d ∈ P.cyclesIn t, d ∈ supportedOn A ∧ ∃ F, d F w ≠ 0 := by
    rintro w ⟨s, hs, d, hd, hdA, F, hF⟩ t ht
    have hi : P.IsIncidence F w := by_contra fun h => hF (hd.1.1.1 F w h)
    have hse : s ∈ K.tetsAt w.1 := Finset.mem_filter.2
      ⟨hs, hi.2.2.trans (by_contra fun h => hF (hd.2 F w h))⟩
    have hconst := hK.star_connected w.1 (P.mem_edges w hi.2.1) (D w) (fun H hH => ?_) s hse t ht
    · have hDs : D w s = 1 := if_pos ⟨d, hd, hdA, F, hF⟩
      rw [hDs] at hconst
      by_contra hn
      simp only [D, if_neg hn] at hconst
      exact one_ne_zero hconst
    · suffices ∀ u ∈ K.tetsAt H, ∀ v ∈ K.tetsAt H, D w u = 1 → D w v = 1 by
        intro u hu v hv
        rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) (D w u) with h | h
        · rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) (D w v) with h' | h'
          · rw [h, h']
          · rw [this v hv u hu h', h']
        · rw [h, this u hu v hv h]
      intro u hu v hv hDu
      rcases eq_or_ne u v with rfl | huv
      · exact hDu
      by_cases hex : ∃ d ∈ P.cyclesIn u, d ∈ supportedOn A ∧ ∃ F, d F w ≠ 0
      · obtain ⟨d₁, hd₁, hd₁A, F₁, hF₁⟩ := hex
        obtain ⟨hut, hHu⟩ := Finset.mem_filter.1 hu
        have h1 := (apply_eq_one_of_mem_cyclesIn hut hd₁ hF₁ hH hHu).2
        obtain ⟨t', ht', htu, d', hd', hd'A, hne⟩ :=
          hcon H w u hut d₁ hd₁ hd₁A (by rw [h1]; exact one_ne_zero)
        have hHt' : H ⊆ t' := by_contra fun h => hne (hd'.2 H w h)
        obtain rfl : t' = v := by
          by_contra hv'
          have h3 : ({u, v, t'} : Finset (Finset V)) ⊆ K.tetsAt H := by
            simp [Finset.insert_subset_iff, hu, hv]
            exact Finset.mem_filter.2 ⟨ht', hHt'⟩
          have h4 := (Finset.card_le_card h3).trans
            (hK.card_tetsAt_le H (Finset.mem_filter.1 hH).1)
          rw [Finset.card_eq_three.2 ⟨u, v, t', huv, Ne.symm htu, Ne.symm hv', rfl⟩] at h4
          omega
        exact if_pos ⟨d', hd', hd'A, H, hne⟩
      · simp only [D, if_neg hex] at hDu
        exact absurd hDu zero_ne_one
  have hin : ∀ w, good w → ∀ H, P.IsIncidence H w →
      ¬ K.IsBoundaryTriangle H ∧ good (P.partner H w) := by
    intro w hw H hi
    obtain ⟨t, ht⟩ := tetsAt_nonempty hi.1
    obtain ⟨htt, hHt⟩ := Finset.mem_filter.1 ht
    obtain ⟨d, hd, hdA, F, hF⟩ :=
      hall w hw t (Finset.mem_filter.2 ⟨htt, hi.2.2.trans hHt⟩)
    have h1 := (apply_eq_one_of_mem_cyclesIn htt hd hF
      (Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩) hHt).2
    have hne : d H w ≠ 0 := by rw [h1]; exact one_ne_zero
    refine ⟨fun hb => ?_, t, htt, d, hd, hdA, H, by rwa [hd.1.1.2 H w hi]⟩
    obtain ⟨t', ht', htu, d', hd', -, hne'⟩ := hcon H w t htt d hd hdA hne
    have hHt' : H ⊆ t' := by_contra fun h => hne' (hd'.2 H w h)
    exact htu (Finset.card_le_one.1 hb.2.le _ (Finset.mem_filter.2 ⟨ht', hHt'⟩) _ ht)
  obtain ⟨F, x, hx⟩ : ∃ F x, d F x ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hd0 (funext fun F => funext (h F))
  obtain ⟨F₀, x₀, hi₀, hb₀⟩ := hbd
  have hi : P.IsIncidence F x := by_contra fun h => hx (hd.1.1.1 F x h)
  have hgood : good x := ⟨s, hs, d, hd, hdA, F, hx⟩
  have hconst := hc.2 (fun w => if good w then 1 else 0) (fun H w hiw => ?_) x hi.2.1 x₀ hi₀.2.1
  · simp only [if_pos hgood] at hconst
    by_cases h0 : good x₀
    · exact (hin x₀ h0 F₀ hi₀).1 hb₀
    · simp only [if_neg h0] at hconst
      exact one_ne_zero hconst
  · by_cases hw : good w
    · simp [hw, (hin w hw H hiw).2]
    · have : ¬ good (P.partner H w) := fun h => hw (by
        have := (hin _ h H hiw.partner).2
        rwa [hiw.partner_partner] at this)
      simp [hw, this]

/-- A set of arcs without one arc. -/
theorem without_arc_spec {A : Finset (Finset V × (Finset V × ℤ))}
    (hA : ∀ i ∈ A, P.IsIncidence i.1 i.2) (hA' : ∀ i ∈ A, (i.1, P.partner i.1 i.2) ∈ A)
    {F : Finset V} {x : Finset V × ℤ} (hFx : (F, x) ∈ A) :
    let A' := A.filter fun i => ¬(i.1 = F ∧ (i.2 = x ∨ i.2 = P.partner F x))
    A' ⊂ A ∧ (∀ i ∈ A', P.IsIncidence i.1 i.2) ∧ (∀ i ∈ A', (i.1, P.partner i.1 i.2) ∈ A') ∧
      (∀ c ∈ P.chains, c ∈ supportedOn A → c F x = 0 → c ∈ supportedOn A') ∧
      (supportedOn A' : Submodule (ZMod 2) _) ≤ supportedOn A := by
  classical
  refine ⟨Finset.filter_ssubset.2 ⟨(F, x), hFx, by simp⟩,
    fun i hi => hA i (Finset.mem_filter.1 hi).1, fun i hi => ?_, fun c hc hcA h0 H w hn => ?_,
    fun c hc H w hn => hc H w fun h => hn (Finset.mem_filter.1 h).1⟩
  · obtain ⟨hi, hn⟩ := Finset.mem_filter.1 hi
    refine Finset.mem_filter.2 ⟨hA' i hi, fun ⟨e, h⟩ => hn ⟨e, ?_⟩⟩
    dsimp only at e h
    have hix := hA _ hFx
    rw [e] at h
    have hii : P.IsIncidence F i.2 := e ▸ hA i hi
    rcases h with h | h
    · exact Or.inr (by rw [← h, hii.partner_partner])
    · exact Or.inl (hii.partner_inj hix h)
  · by_cases hw : (H, w) ∈ A
    · have hn' : ¬¬(H = F ∧ (w = x ∨ w = P.partner F x)) :=
        fun h => hn (Finset.mem_filter.2 ⟨hw, h⟩)
      obtain ⟨rfl, rfl | rfl⟩ := not_not.1 hn'
      · exact h0
      · rw [hc.2 _ _ (hA _ hFx)]; exact h0
    · exact hcA H w hw

/-- Along the rest of a curve on a tetrahedron the labels carried to one vertex are equal, so
the potential extends over the free arc. -/
theorem potential_of_curve {A A' : Finset (Finset V × (Finset V × ℤ))}
    (hA : ∀ i ∈ A, P.IsIncidence i.1 i.2) (hA' : ∀ i ∈ A, (i.1, P.partner i.1 i.2) ∈ A)
    (ha : IsLabelling K a) (hℓ : ∀ x ∈ P.pts, ℓ x ∈ x.1) {p : Finset V × ℤ → G}
    (hp : ∀ i ∈ A', p (P.partner i.1 i.2) = p i.2 * a (ℓ i.2) (ℓ (P.partner i.1 i.2)))
    (hA1 : ∀ i ∈ A', P.IsIncidence i.1 i.2) (hA2 : ∀ i ∈ A', (i.1, P.partner i.1 i.2) ∈ A')
    {F : Finset V} {x : Finset V × ℤ}
    (hA3 : ∀ c ∈ P.chains, c ∈ supportedOn A → c F x = 0 → c ∈ supportedOn A') {s : Finset V}
    (hs : s ∈ K.tets) {d : Finset V → Finset V × ℤ → ZMod 2} (hd : d ∈ P.cyclesIn s)
    (hdA : d ∈ supportedOn A) (hdne : d F x ≠ 0) (hFx : (F, x) ∈ A) :
    p (P.partner F x) = p x * a (ℓ x) (ℓ (P.partner F x)) := by
  classical
  have hix : P.IsIncidence F x := hA _ hFx
  have hFs : F ⊆ s := by_contra fun h => hdne (hd.2 F x h)
  have hxs : x.1 ⊆ s := hix.2.2.trans hFs
  have hys : (P.partner F x).1 ⊆ s := hix.partner.2.2.trans hFs
  have hmem : ∀ w ∈ P.pts, w.1 ⊆ s → ℓ w ∈ s := fun w hw h => h (hℓ w hw)
  let φ : Finset V × ℤ → ZMod 2 := fun w =>
    if p w * a (ℓ w) (ℓ x) = p x * a (ℓ x) (ℓ x) then 1 else 0
  let B := A'.filter fun i => i.1 ⊆ s
  have hdB : d + P.arcChain F x ∈ supportedOn B := by
    intro H w hn
    by_cases hH : H ⊆ s
    · exact hA3 _ (add_mem hd.1.1 (arcChain_spec hix).1)
        (add_mem hdA (arcChain_mem_supportedOn hA' hFx))
        (by simp [eq_one_of_ne_zero hdne, TetraComplex.Pattern.arcChain,
          CharTwo.add_self_eq_zero]) H w
        fun h => hn (Finset.mem_filter.2 ⟨h, hH⟩)
    · have hHF : H ≠ F := fun e => hH (e ▸ hFs)
      simp [hd.2 H w hH, TetraComplex.Pattern.arcChain, hHF]
  have h0 := sum_mul_boundary_eq_zero (A := B) (fun j hj => hA1 j (Finset.mem_filter.1 hj).1)
    (fun j hj => Finset.mem_filter.2 ⟨hA2 j (Finset.mem_filter.1 hj).1,
      (Finset.mem_filter.1 hj).2⟩)
    (add_mem hd.1.1 (arcChain_spec hix).1) hdB (φ := φ) (fun j hj => by
      obtain ⟨hjA, hjs⟩ := Finset.mem_filter.1 hj
      have hij := hA1 j hjA
      simp only [φ, hp j hjA, mul_assoc, ha s hs _ (hmem _ hij.2.1 (hij.2.2.trans hjs)) _
        (hmem _ hij.partner.2.1 (hij.partner.2.2.trans hjs)) _ (hmem _ hix.2.1 hxs)])
  rw [map_add, show boundary (K := K) d = 0 from hd.1.2, zero_add, (arcChain_spec hix).2,
    sum_mul_single_add_single hix.2.1 hix.partner.2.1] at h0
  have hφy : p (P.partner F x) * a (ℓ (P.partner F x)) (ℓ x) = p x * a (ℓ x) (ℓ x) := by
    by_contra hn
    simp [φ, hn] at h0
  have hl₁ := hmem _ hix.2.1 hxs
  have hl₂ := hmem _ hix.partner.2.1 hys
  have e := congrArg (· * a (ℓ x) (ℓ (P.partner F x))) hφy
  simp only [mul_assoc, ha s hs _ hl₂ _ hl₁ _ hl₂, ha s hs _ hl₁ _ hl₁ _ hl₂] at e
  rwa [show a (ℓ (P.partner F x)) (ℓ (P.partner F x)) = 1 from mul_eq_left.1
    (ha s hs _ hl₂ _ hl₂ _ hl₂), mul_one] at e

/-- A potential off an arc whose ends no arcs join extends over it. -/
theorem exists_potential_across {A : Finset (Finset V × (Finset V × ℤ))}
    (hA : ∀ i ∈ A, P.IsIncidence i.1 i.2) (hA' : ∀ i ∈ A, (i.1, P.partner i.1 i.2) ∈ A)
    (ha : IsLabelling K a) (hℓ : ∀ x ∈ P.pts, ℓ x ∈ x.1)
    (hzero : ∀ z ∈ P.cycles, z ∈ supportedOn A → z = 0) {F : Finset V} {x : Finset V × ℤ}
    (hi₀ : (F, x) ∈ A) :
    let A' := A.filter fun i => ¬(i.1 = F ∧ (i.2 = x ∨ i.2 = P.partner F x))
    (∀ i ∈ A', P.IsIncidence i.1 i.2) → (∀ i ∈ A', (i.1, P.partner i.1 i.2) ∈ A') →
    (supportedOn A' : Submodule (ZMod 2) _) ≤ supportedOn A → ∀ {p : Finset V × ℤ → G},
    (∀ i ∈ A', p (P.partner i.1 i.2) = p i.2 * a (ℓ i.2) (ℓ (P.partner i.1 i.2))) →
    ∃ p : Finset V × ℤ → G, ∀ i ∈ A,
      p (P.partner i.1 i.2) = p i.2 * a (ℓ i.2) (ℓ (P.partner i.1 i.2)) := by
  classical
  intro A' hA1 hA2 hA4 p hp
  let R := Relation.EqvGen fun v w => ∃ F, (F, v) ∈ A' ∧ w = P.partner F v
  have hix : P.IsIncidence F x := hA _ hi₀
  have hR : ¬ R x (P.partner F x) := by
    intro h
    obtain ⟨c, hc', hcA, hb⟩ := exists_chain_of_eqvGen hA1 hA2 h
    have e := hzero (c + P.arcChain F x) ⟨add_mem hc' (arcChain_spec hix).1,
      LinearMap.mem_ker.2 (by rw [map_add, hb, (arcChain_spec hix).2]
                              exact funext fun z => by simp [CharTwo.add_self_eq_zero])⟩
      (add_mem (hA4 hcA) (arcChain_mem_supportedOn hA' hi₀))
    have e' := congrFun (congrFun e F) x
    simp [hcA F x fun h => (Finset.mem_filter.1 h).2 ⟨rfl, Or.inl rfl⟩,
      TetraComplex.Pattern.arcChain] at e'
  let g := p x * a (ℓ x) (ℓ (P.partner F x)) * (p (P.partner F x))⁻¹
  refine ⟨fun w => if R (P.partner F x) w then g * p w else p w, fun i hi => ?_⟩
  have hy : R (P.partner F x) (P.partner F x) := Relation.EqvGen.refl _
  have hx' : ¬ R (P.partner F x) x := fun h => hR (Relation.EqvGen.symm _ _ h)
  by_cases hi' : i ∈ A'
  · have hr : R i.2 (P.partner i.1 i.2) := Relation.EqvGen.rel _ _ ⟨i.1, hi', rfl⟩
    have hiff : R (P.partner F x) (P.partner i.1 i.2) ↔ R (P.partner F x) i.2 :=
      ⟨fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hr),
        fun h => Relation.EqvGen.trans _ _ _ h hr⟩
    by_cases hm : R (P.partner F x) i.2
    · simp only [if_pos hm, if_pos (hiff.2 hm), hp i hi', mul_assoc]
    · simp only [if_neg hm, if_neg fun h => hm (hiff.1 h), hp i hi']
  · obtain ⟨e, h | h⟩ := (not_not.1 fun h => hi' (Finset.mem_filter.2 ⟨hi, h⟩) :
      i.1 = F ∧ (i.2 = x ∨ i.2 = P.partner F x))
    · simp only [e, h, if_pos hy, if_neg hx', g, inv_mul_cancel_right]
    · obtain ⟨s, hs⟩ := tetsAt_nonempty hix.1
      obtain ⟨hst, hFs⟩ := Finset.mem_filter.1 hs
      have hl₁ : ℓ x ∈ s := hFs (hix.2.2 (hℓ x hix.2.1))
      have hl₂ : ℓ (P.partner F x) ∈ s := hFs (hix.partner.2.2 (hℓ _ hix.partner.2.1))
      simp only [e, h, hix.partner_partner, if_pos hy, if_neg hx', g, inv_mul_cancel_left,
        mul_assoc, ha s hst _ hl₁ _ hl₂ _ hl₁,
        show a (ℓ x) (ℓ x) = 1 from mul_eq_left.1 (ha s hst _ hl₁ _ hl₁ _ hl₁), mul_one]

/-- **A potential in a group.** -/
theorem exists_groupPotential (hK : K.IsPseudoManifold) (hP : P.IsAcyclic) (hc : P.IsConnected)
    (hbd : ∃ F x, P.IsIncidence F x ∧ K.IsBoundaryTriangle F) (ha : IsLabelling K a)
    (hℓ : ∀ x ∈ P.pts, ℓ x ∈ x.1) :
    ∃ p : Finset V × ℤ → G, ∀ F x, P.IsIncidence F x →
      p (P.partner F x) = p x * a (ℓ x) (ℓ (P.partner F x)) := by
  classical
  suffices hmain : ∀ A : Finset (Finset V × (Finset V × ℤ)),
      (∀ i ∈ A, P.IsIncidence i.1 i.2) → (∀ i ∈ A, (i.1, P.partner i.1 i.2) ∈ A) →
      P.cycles ⊓ supportedOn A ≤ (⨆ s ∈ K.tets, P.cyclesIn s ⊓ supportedOn A) →
      ∃ p : Finset V × ℤ → G, ∀ i ∈ A,
        p (P.partner i.1 i.2) = p i.2 * a (ℓ i.2) (ℓ (P.partner i.1 i.2)) by
    let A₀ := (K.triangles ×ˢ P.pts).filter fun i => i.2.1 ⊆ i.1
    have hA₀ : ∀ {F x}, (F, x) ∈ A₀ ↔ P.IsIncidence F x := by
      intro F x
      simp [A₀, IsIncidence, and_assoc]
    have hle : ∀ s, P.cyclesIn s ≤ supportedOn A₀ := fun s d hd F x hn =>
      hd.1.1.1 F x fun h => hn (hA₀.2 h)
    obtain ⟨p, hp⟩ := hmain A₀ (fun i hi => hA₀.1 hi) (fun i hi => hA₀.2 (hA₀.1 hi).partner)
      (inf_le_left.trans (hP.trans (iSup₂_mono fun s _ => le_inf le_rfl (hle s))))
    exact ⟨p, fun F x hi => hp (F, x) (hA₀.2 hi)⟩
  intro A
  induction A using Finset.strongInduction with
  | _ A ih =>
  intro hA hA' hH
  rcases A.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · exact ⟨fun _ => 1, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  by_cases hd : ∃ s ∈ K.tets, ∃ d ∈ P.cyclesIn s, d ∈ supportedOn A ∧ d ≠ 0
  · -- an arc on one curve only
    obtain ⟨s₀, hs₀, d₀, hd₀, hd₀A, hne₀⟩ := hd
    obtain ⟨F, x, s, hs, d, hd, hdA, hdne, honly⟩ :=
      exists_free_incidence hK hc hbd hs₀ hd₀ hd₀A hne₀
    have hFx : (F, x) ∈ A := by_contra fun h => hdne (hdA F x h)
    obtain ⟨hss, hA1, hA2, hA3, hA4⟩ := without_arc_spec hA hA' hFx
    set A' := A.filter fun i => ¬(i.1 = F ∧ (i.2 = x ∨ i.2 = P.partner F x))
    obtain ⟨p, hp⟩ := ih A' hss hA1 hA2 (by
      rintro z ⟨hz, hzA'⟩
      have hzA := hA4 hzA'
      obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ z).1 (hH ⟨hz, hzA⟩)
      have hsum : ∑ t ∈ K.tets, (μ t : Finset V → Finset V × ℤ → ZMod 2) F x = 0 := by
        rw [← Finset.sum_apply, ← Finset.sum_apply, hμ]
        exact hzA' F x fun h => (Finset.mem_filter.1 h).2 ⟨rfl, Or.inl rfl⟩
      have hz0 : ∀ t ∈ K.tets, (μ t : Finset V → Finset V × ℤ → ZMod 2) F x = 0 := by
        intro t ht
        rcases eq_or_ne t s with rfl | hts
        · rwa [Finset.sum_eq_single_of_mem t ht fun u hu hut =>
            honly u hu hut _ (μ u).2.1 (μ u).2.2] at hsum
        · exact honly t ht hts _ (μ t).2.1 (μ t).2.2
      rw [← hμ]
      exact Submodule.sum_mem _ fun t ht => Submodule.mem_iSup_of_mem t
        (Submodule.mem_iSup_of_mem ht
          ⟨(μ t).2.1, hA3 _ (μ t).2.1.1.1 (μ t).2.2 (hz0 t ht)⟩))
    refine ⟨p, fun i hi => ?_⟩
    by_cases hi' : i ∈ A'
    · exact hp i hi'
    -- along the rest of the curve the labels carried to one vertex are equal
    have hie : i.1 = F ∧ (i.2 = x ∨ i.2 = P.partner F x) :=
      not_not.1 fun h => hi' (Finset.mem_filter.2 ⟨hi, h⟩)
    have hix : P.IsIncidence F x := hA _ hFx
    have hFs : F ⊆ s := by_contra fun h => hdne (hd.2 F x h)
    have hxs : x.1 ⊆ s := hix.2.2.trans hFs
    have hys : (P.partner F x).1 ⊆ s := hix.partner.2.2.trans hFs
    have key := potential_of_curve hA hA' ha hℓ hp hA1 hA2 hA3 hs hd hdA hdne hFx
    have hl₁ : ℓ x ∈ s := hxs (hℓ x hix.2.1)
    have hl₂ : ℓ (P.partner F x) ∈ s := hys (hℓ _ hix.partner.2.1)
    obtain ⟨e, h | h⟩ := hie
    · rw [e, h]; exact key
    · rw [e, h, hix.partner_partner, key, mul_assoc, ha s hs _ hl₁ _ hl₂ _ hl₁,
        show a (ℓ x) (ℓ x) = 1 from mul_eq_left.1 (ha s hs _ hl₁ _ hl₁ _ hl₁), mul_one]
  · -- a forest
    simp only [not_exists, not_and, not_not] at hd
    have hzero : ∀ z ∈ P.cycles, z ∈ supportedOn A → z = 0 := fun z hz hzA => by
      obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ z).1 (hH ⟨hz, hzA⟩)
      rw [← hμ]
      exact Finset.sum_eq_zero fun t ht => hd t ht _ (μ t).2.1 (μ t).2.2
    obtain ⟨F, x⟩ := i₀
    obtain ⟨hss, hA1, hA2, hA3, hA4⟩ := without_arc_spec hA hA' hi₀
    set A' := A.filter fun i => ¬(i.1 = F ∧ (i.2 = x ∨ i.2 = P.partner F x))
    obtain ⟨p, hp⟩ := ih A' hss hA1 hA2 fun z hz => by
      rw [hzero z hz.1 (hA4 hz.2)]
      exact zero_mem _
    exact exists_potential_across hA hA' ha hℓ hzero hi₀ hA1 hA2 hA4 hp

end NormalSurfaces.Haken
