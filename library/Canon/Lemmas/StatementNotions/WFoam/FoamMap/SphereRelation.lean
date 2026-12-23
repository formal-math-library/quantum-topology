import Canon.Lemmas.CombinatorialMap.PieceEuler
import Canon.Lemmas.CombinatorialMap.PureGauge

/-!
# Relations around the points of a planar map

On a map of genus zero with values of a group on the darts that invert along the edges, when the
ordered product around every point but one is trivial, so is the product around the last one:
the loop around it is contractible in the sphere with the other points.

The gauge argument is that of `CombinatorialMapB.IsFlat.exists_potential`, which asks for
trivial products around all faces and never uses the one at the root of the dual tree.

## Main results

* `CombinatorialMapB.exists_potential_of_away`.
* `CombinatorialMapB.IsGenusZero.prod_eq_one_of_away`.
-/

namespace CombinatorialMapB

open Equiv

section Potential

variable {D V E F : Type*} [Finite D] {G : Type*} [Group G]

/-- A function with trivial product around the face of a dart whose values at all other darts of
this face are trivial is trivial at that dart as well. -/
theorem eq_one_of_face_prod {M : CombinatorialMapB D V E F} {c : D → G} (d : D)
    (hc : ∀ n, ((M.rot⁻¹ * M.flip) ^ n) d = d →
      ((List.range n).map fun k => c (((M.rot⁻¹ * M.flip) ^ k) d)).prod = 1)
    (h : ∀ e, M.face e = M.face d → e ≠ d → c e = 1) : c d = 1 := by
  set φ : Equiv.Perm D := M.rot⁻¹ * M.flip with hφ
  set m := Function.minimalPeriod φ d with hm
  have hm0 : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts (φ.injective.mem_periodicPts _)
  have hret : (φ ^ m) d = d := by
    rw [← Equiv.Perm.iterate_eq_pow]
    exact Function.iterate_minimalPeriod
  have hprod := hc m hret
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [hk, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map] at hprod
  have htail : ((List.range k).map ((fun j => c ((φ ^ j) d)) ∘ Nat.succ)).prod = 1 := by
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range] at hj
    refine h _ ((M.face_eq_iff _ _).2 ⟨-((j + 1 : ℕ) : ℤ), ?_⟩) ?_
    · rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    · intro he
      refine Nat.succ_ne_zero j (Function.iterate_injOn_Iio_minimalPeriod (f := φ) (x := d)
        (show j + 1 < m by omega) (show 0 < m from hm0) ?_)
      simpa only [Equiv.Perm.iterate_eq_pow, pow_zero, Equiv.Perm.one_apply] using he
  rw [htail] at hprod
  simpa using hprod

/-- **Trivial products around all faces but one give a potential.** On a combinatorial map of
genus zero a function with values in a group that inverts under `flip` and has trivial product
around every face except possibly one is the difference of a potential on the vertices. -/
theorem exists_potential_of_away {M : CombinatorialMapB D V E F} {c : D → G} (hM : M.HasGenus 0)
    (f₀ : F) (hinv : ∀ d, c (M.flip d) = (c d)⁻¹)
    (hc : ∀ d, M.face d ≠ f₀ → ∀ n, ((M.rot⁻¹ * M.flip) ^ n) d = d →
      ((List.range n).map fun k => c (((M.rot⁻¹ * M.flip) ^ k) d)).prod = 1) :
    ∃ g : V → G, ∀ d, c d = (g (M.vert d))⁻¹ * g (M.vert (M.flip d)) := by
  classical
  obtain ⟨-, hconn, heuler⟩ := hM
  obtain ⟨d₀, rfl⟩ := M.face_surjective f₀
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have : Finite F := Finite.of_surjective _ M.face_surjective
  -- the spanning tree
  obtain ⟨rk, p, hp⟩ := exists_parent (X := V) M.vert (fun d => M.vert (M.flip d)) (M.vert d₀) (by
    intro S hr hclosed x
    obtain ⟨d, rfl⟩ := M.vert_surjective x
    refine (eq_of_invariant M hconn (fun e => M.vert e ∈ S) (fun e => by rw [vert_rot_eq])
      (fun e => propext ⟨fun h => hclosed e h, fun h => hclosed (M.flip e) ?_⟩) d₀ d) ▸ hr
    rwa [M.flip_flip])
  -- the potential that trivialises the tree
  obtain ⟨g, hg⟩ : ∃ g : V → G, ∀ v : {v // v ≠ M.vert d₀},
      c (p v) = (g (M.vert (p v)))⁻¹ * g (M.vert (M.flip (p v))) := by
    have key : ∀ n, ∃ g : V → G, ∀ v : {v // v ≠ M.vert d₀}, rk v.1 < n →
        c (p v) = (g (M.vert (p v)))⁻¹ * g (M.vert (M.flip (p v))) := by
      intro n
      induction n with
      | zero => exact ⟨fun _ => 1, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
      | succ n ih =>
        obtain ⟨g, hg⟩ := ih
        refine ⟨fun x => if h : x ≠ M.vert d₀ ∧ rk x = n then
          g (M.vert (M.flip (p ⟨x, h.1⟩))) * (c (p ⟨x, h.1⟩))⁻¹ else g x, fun v hv => ?_⟩
        have hlow : rk (M.vert (M.flip (p v))) < n := by have := (hp v).2; omega
        by_cases hn : rk v.1 = n
        · simp only [(hp v).1]
          rw [dif_pos ⟨v.2, hn⟩, dif_neg (fun h => by omega)]
          simp
        · simp only [(hp v).1]
          rw [dif_neg (fun h => hn h.2), dif_neg (fun h => by omega)]
          have := hg v (by omega)
          rwa [(hp v).1] at this
    have : Fintype V := Fintype.ofFinite V
    obtain ⟨g, hg⟩ := key (Finset.univ.sup rk + 1)
    exact ⟨g, fun v => hg v (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ _)))⟩
  refine ⟨g, ?_⟩
  -- the gauge transformed function
  set c' : D → G := fun d => g (M.vert d) * c d * (g (M.vert (M.flip d)))⁻¹ with hc'
  have hflat : (∀ d, c' (M.flip d) = (c' d)⁻¹) ∧
      ∀ d, M.face d ≠ M.face d₀ → ∀ n, ((M.rot⁻¹ * M.flip) ^ n) d = d →
        ((List.range n).map fun k => c' (((M.rot⁻¹ * M.flip) ^ k) d)).prod = 1 := by
    refine ⟨fun d => ?_, fun d hd n hn => ?_⟩
    · simp only [hc', M.flip_flip, hinv d]
      group
    · have key : ∀ n, ((List.range n).map fun k => c' (((M.rot⁻¹ * M.flip) ^ k) d)).prod =
          g (M.vert d) * ((List.range n).map fun k => c (((M.rot⁻¹ * M.flip) ^ k) d)).prod *
            (g (M.vert (((M.rot⁻¹ * M.flip) ^ n) d)))⁻¹ := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hv : M.vert (((M.rot⁻¹ * M.flip) ^ (n + 1)) d) =
              M.vert (M.flip (((M.rot⁻¹ * M.flip) ^ n) d)) := by
            rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← vert_rot_eq M (M.rot⁻¹ _),
              Equiv.Perm.inv_def, Equiv.apply_symm_apply]
          simp only [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
            List.prod_singleton]
          rw [ih, hv]
          simp only [hc', mul_assoc, inv_mul_cancel_left]
      rw [key, hn, hc d hd n hn, mul_one, mul_inv_cancel]
  suffices h1 : ∀ d, c' d = 1 by
    intro d
    have h := h1 d
    simp only [hc', mul_inv_eq_one] at h
    rw [← h, inv_mul_cancel_left]
  have htree : ∀ d v, M.edge (p v) = M.edge d → c' d = 1 := by
    intro d v hv
    have h0 : c' (p v) = 1 := by simp only [hc', hg v]; group
    rcases (M.edge_eq_iff (p v) d).1 hv with h | h
    · rwa [h]
    · rw [h, hflat.1, h0, inv_one]
  -- the tree of the other edges in the dual map
  obtain ⟨rkF, q, hq⟩ := exists_parent (X := F) (D := {d // ∀ v, M.edge (p v) ≠ M.edge d})
    (fun d => M.face d.1) (fun d => M.face (M.flip d.1)) (M.face d₀) (by
    intro S hr hclosed x
    obtain ⟨d, rfl⟩ := M.face_surjective x
    have hside : ∀ e, M.face e ∈ S ↔ M.face (M.flip e) ∈ S := by
      refine face_flip_iff_of_tree M hp S fun e he => ⟨fun h => ?_, fun h => hclosed ⟨e, he⟩ h⟩
      exact hclosed ⟨M.flip e, fun v => by rw [edge_flip_eq]; exact he v⟩ (by rwa [M.flip_flip])
    refine (eq_of_invariant M hconn (fun e => M.face e ∈ S) (fun e => propext ?_)
      (fun e => propext (hside e).symm) d₀ d) ▸ hr
    conv_lhs => rw [hside (M.rot e), face_flip_eq, Equiv.symm_apply_apply])
  -- every edge lies in one of the two trees
  have hcover : ∀ d, (∀ v, M.edge (p v) ≠ M.edge d) → ∃ f, M.edge (q f).1 = M.edge d := by
    intro d hd
    by_contra hno
    push Not at hno
    let j : {v // v ≠ M.vert d₀} ⊕ {f // f ≠ M.face d₀} ⊕ Unit → E :=
      Sum.elim (fun v => M.edge (p v)) (Sum.elim (fun f => M.edge (q f).1) fun _ => M.edge d)
    have hj : Function.Injective j := by
      refine (edge_parent_injective M M.vert hp).sumElim
        ((?_ : Function.Injective fun f => M.edge (q f).1).sumElim
          (fun _ _ _ => rfl) fun f _ => hno f) ?_
      · exact edge_parent_injective M M.face (p := fun f => (q f).1) hq
      · rintro v (f | u)
        · exact (q f).2 v
        · exact hd v
    have hcard := Nat.card_le_card_of_injective j hj
    have : Fintype V := Fintype.ofFinite V
    have : Fintype F := Fintype.ofFinite F
    rw [Nat.card_sum, Nat.card_sum, Nat.card_unique (α := Unit), Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_subtype_eq] at hcard
    have hV : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨M.vert d₀⟩
    have hF : 0 < Fintype.card F := Fintype.card_pos_iff.2 ⟨M.face d₀⟩
    simp only [Nat.card_eq_fintype_card] at heuler hcard
    omega
  -- from the leaves of the dual tree to the root
  have : Fintype F := Fintype.ofFinite F
  have hq1 : ∀ k, ∀ f : {f // f ≠ M.face d₀}, Finset.univ.sup rkF ≤ rkF f.1 + k →
      c' (q f).1 = 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro f hf
      refine eq_one_of_face_prod _ (hflat.2 _ (by rw [(hq f).1]; exact f.2)) fun e he hne => ?_
      rw [(hq f).1] at he
      by_cases hT : ∃ v, M.edge (p v) = M.edge e
      · obtain ⟨v, hv⟩ := hT
        exact htree e v hv
      · push Not at hT
        obtain ⟨f', hf'⟩ := hcover e hT
        rcases (M.edge_eq_iff (q f').1 e).1 hf' with h | h
        · have : f' = f := Subtype.ext (by rw [← (hq f').1, ← h, he])
          exact absurd (this ▸ h) hne
        · have hlt := (hq f').2
          rw [← h, he] at hlt
          have hle : rkF f'.1 ≤ Finset.univ.sup rkF := Finset.le_sup (Finset.mem_univ _)
          rw [h, hflat.1, ih (k - (rkF f'.1 - rkF f.1)) (by omega) f' (by omega), inv_one]
  intro d
  by_cases hT : ∃ v, M.edge (p v) = M.edge d
  · obtain ⟨v, hv⟩ := hT
    exact htree d v hv
  · push Not at hT
    obtain ⟨f, hf⟩ := hcover d hT
    have h0 := hq1 (Finset.univ.sup rkF) f le_add_self
    rcases (M.edge_eq_iff (q f).1 d).1 hf with h | h
    · rwa [h]
    · rw [h, hflat.1, h0, inv_one]

end Potential


/-- **The last relation follows from the others.** On a map of genus zero, with rotation `σ` and
flip `α`, values `c` in a group that invert along `α` and have trivial product around every cycle
of `σ` except possibly that of `x` have trivial product around that cycle too. -/
theorem IsGenusZero.prod_eq_one_of_away {D : Type*} [Finite D] {G : Type*} [Group G]
    {σ α : Perm D} (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d) (h : IsGenusZero σ α)
    {c : D → G} (hinv : ∀ d, c (α d) = (c d)⁻¹) (x : D)
    (hc : ∀ d, ¬σ.SameCycle x d → ∀ n, (σ ^ n) d = d →
      ((List.range n).map fun k => c ((σ ^ k) d)).prod = 1)
    (n : ℕ) (hn : (σ ^ n) x = x) : ((List.range n).map fun k => c ((σ ^ k) x)).prod = 1 := by
  classical
  set R := Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α
  let P : D → Prop := fun d => R x d
  have hσP : ∀ d, P (σ d) ↔ P d := fun d =>
    ⟨fun e => R.trans' e (R.symm' ((le_sup_left : Perm.SameCycle.setoid σ ≤ R) ⟨1, by simp⟩)),
      fun e => R.trans' e ((le_sup_left : Perm.SameCycle.setoid σ ≤ R) ⟨1, by simp⟩)⟩
  have hαP : ∀ d, P (α d) ↔ P d := fun d =>
    ⟨fun e => R.trans' e (R.symm' ((le_sup_right : Perm.SameCycle.setoid α ≤ R) ⟨1, by simp⟩)),
      fun e => R.trans' e ((le_sup_right : Perm.SameCycle.setoid α ≤ R) ⟨1, by simp⟩)⟩
  set s := σ.subtypePerm hσP
  set a := α.subtypePerm hαP
  have ha : ∀ d, a (a d) = d := fun d => Subtype.ext (hα d.1)
  have hainv : a⁻¹ = a := by
    ext1 d
    rw [Perm.inv_eq_iff_eq, ha]
  have hrot : (a * s⁻¹)⁻¹ * a = s := by rw [mul_inv_rev, inv_inv, hainv, mul_assoc,
    show a * a = 1 from Perm.ext ha, mul_one]
  let M : CombinatorialMapB {d // P d} (Quotient (Perm.SameCycle.setoid (a * s⁻¹)))
      (Quotient (Perm.SameCycle.setoid a)) (Quotient (Perm.SameCycle.setoid s)) :=
    { rot := a * s⁻¹
      flip := a
      vert := Quotient.mk _
      edge := Quotient.mk _
      face := Quotient.mk _
      flip_flip := ha
      flip_ne := fun d e => hα' d.1 (congrArg Subtype.val e)
      vert_surjective := Quotient.mk_surjective
      edge_surjective := Quotient.mk_surjective
      face_surjective := Quotient.mk_surjective
      vert_eq_iff := fun d d' => Quotient.eq
      edge_eq_iff := fun d d' => by
        refine Quotient.eq.trans ⟨?_, ?_⟩
        · rintro ⟨i, rfl⟩
          rcases Int.even_or_odd' i with ⟨j, rfl | rfl⟩
          · left
            rw [zpow_mul, zpow_two, show a * a = 1 from Perm.ext ha, one_zpow, Perm.one_apply]
          · right
            rw [zpow_add, zpow_mul, zpow_two, show a * a = 1 from Perm.ext ha, one_zpow, one_mul,
              zpow_one]
        · rintro (rfl | rfl)
          exacts [Perm.SameCycle.refl _ _, ⟨1, by simp⟩]
      face_eq_iff := fun d d' => by rw [hrot]; exact Quotient.eq }
  have hgen : M.HasGenus 0 := by
    have hz := h.subtypePerm_of_closed hσP hαP
    have hsup : ∀ d d' : {d // P d}, (Perm.SameCycle.setoid s ⊔ Perm.SameCycle.setoid a) d d' :=
      fun d d' => (sup_subtypePerm_iff hσP hαP d d').2 (R.trans' (R.symm' d.2) d'.2)
    refine ⟨⟨⟨x, R.refl' x⟩⟩, fun d d' => ?_, ?_⟩
    · have hcl : ∀ g ∈ ({s, a} : Set _), g ∈ Subgroup.closure {M.rot, M.flip} := by
        have h1 : M.rot ∈ Subgroup.closure {M.rot, M.flip} :=
          Subgroup.subset_closure (Set.mem_insert ..)
        have h2 : M.flip ∈ Subgroup.closure {M.rot, M.flip} :=
          Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
        rintro g (rfl | rfl)
        · have h3 := mul_mem (inv_mem h1) h2
          rwa [show M.rot⁻¹ * M.flip = s from hrot] at h3
        · exact h2
      have hd := hsup d d'
      rw [← orbitRel_closure_pair] at hd
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1
        ((MulAction.orbitRel _ _).symm' hd))
      exact ⟨g.1, (Subgroup.closure_le _).2 hcl g.2, hg⟩
    · rw [isGenusZero_iff] at hz
      have h1 : Perm.SameCycle.setoid (a * s⁻¹) = Perm.SameCycle.setoid (s * a) := by
        rw [show a * s⁻¹ = (s * a)⁻¹ by rw [mul_inv_rev, hainv]]
        exact Setoid.ext fun _ _ => Perm.sameCycle_inv
      have h2 : Nat.card (Quotient (Perm.SameCycle.setoid s ⊔ Perm.SameCycle.setoid a)) = 1 :=
        Nat.card_eq_one_iff_unique.2 ⟨⟨fun u v => by
          induction u using Quotient.inductionOn with | h u =>
          induction v using Quotient.inductionOn with | h v =>
          exact Quotient.sound (hsup u v)⟩, ⟨Quotient.mk _ ⟨x, R.refl' x⟩⟩⟩
      have h3 : Nat.card {d // P d} = 2 * Nat.card (Quotient (Perm.SameCycle.setoid a)) := by
        have : Fintype {d // P d} := Fintype.ofFinite _
        rw [← numOrbits_singleton, Nat.card_eq_fintype_card]
        exact card_eq_two_mul_numOrbits ha fun d e => hα' d.1 (congrArg Subtype.val e)
      have h4 : (Nat.card (Quotient (Perm.SameCycle.setoid s)) : ℤ) +
          Nat.card (Quotient (Perm.SameCycle.setoid a)) +
          Nat.card (Quotient (Perm.SameCycle.setoid (s * a))) = Nat.card {d // P d} +
          2 * Nat.card (Quotient (Perm.SameCycle.setoid s ⊔ Perm.SameCycle.setoid a)) := by
        exact_mod_cast hz
      rw [h1]
      omega
  have hpow : ∀ (d : {d // P d}) (k : ℕ), ((s ^ k) d).1 = (σ ^ k) d.1 := fun d k => by
    rw [Perm.subtypePerm_pow]
    rfl
  obtain ⟨g, hg⟩ := exists_potential_of_away (c := fun d : {d // P d} => c d.1) hgen
    (M.face ⟨x, R.refl' x⟩) (fun d => hinv d.1) fun d hd m hm => by
      have hns : ¬σ.SameCycle x d.1 := fun e => hd (Quotient.sound
        (Perm.sameCycle_subtypePerm.2 e).symm)
      simp only [show M.rot⁻¹ * M.flip = s from hrot] at hm ⊢
      simp only [hpow]
      exact hc d.1 hns m (by rw [← hpow, hm])
  have := (isFlat_of_potential M g).2 ⟨x, R.refl' x⟩ n
  simp only [show M.rot⁻¹ * M.flip = s from hrot, ← hg, hpow] at this
  exact this (Subtype.ext (by rw [hpow, hn]))

end CombinatorialMapB
