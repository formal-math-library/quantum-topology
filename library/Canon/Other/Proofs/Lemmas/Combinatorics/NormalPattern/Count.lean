import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Normal
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Potential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Acyclicity by counting

The surface of a pattern has the points as vertices, the arcs as edges and a disc in each curve on
a tetrahedron. If it is connected and has boundary then the discs are independent mod 2, so the
pattern is acyclic exactly when its Euler characteristic is one. For a reduced pattern this number
is linear in the points on the edges and the normal coordinates.

## Main definitions

* `Canon.TetraComplex.Pattern.arcs`: one incidence for each arc.
* `Canon.TetraComplex.Pattern.eulerChar`: points less arcs plus curves.
-/

open Module

namespace Canon.TetraComplex.Pattern

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}

/-- The points on the rims of the triangles. -/
def incidences (P : K.Pattern) : Finset (Finset V × (Finset V × ℤ)) :=
  {q ∈ K.triangles ×ˢ P.pts | q.2.1 ⊆ q.1}

/-- One incidence for each arc: the end that comes first on its rim. -/
def arcs (P : K.Pattern) : Finset (Finset V × (Finset V × ℤ)) :=
  {q ∈ P.incidences | rimKey q.1 q.2 < rimKey q.1 (P.partner q.1 q.2)}

/-- Membership in the incidences. -/
theorem mem_incidences {q : Finset V × (Finset V × ℤ)} :
    q ∈ P.incidences ↔ P.IsIncidence q.1 q.2 := by
  simp [incidences, IsIncidence, and_assoc]

/-- Of the two ends of an arc exactly one stands for it. -/
theorem mem_arcs_partner_iff {F : Finset V} {x : Finset V × ℤ} (hi : P.IsIncidence F x) :
    (F, P.partner F x) ∈ P.arcs ↔ (F, x) ∉ P.arcs := by
  have hne : rimKey F x ≠ rimKey F (P.partner F x) := fun h => hi.partner_ne
    (rimKey_inj (card_of_mem_triangles hi.1) hi.2.2 (P.card_fst hi.2.1) hi.partner.2.2
      (P.card_fst hi.partner.2.1) h).symm
  simp only [arcs, Finset.mem_filter, mem_incidences, hi, hi.partner, hi.partner_partner, true_and,
    not_lt]
  exact ⟨fun h => h.le, fun h => h.lt_of_ne hne.symm⟩

/-- Every arc has two incidences. -/
theorem card_incidences (P : K.Pattern) : P.incidences.card = 2 * P.arcs.card := by
  rw [← Finset.card_filter_add_card_filter_not (s := P.incidences)
    (fun q => rimKey q.1 q.2 < rimKey q.1 (P.partner q.1 q.2)), two_mul]
  refine congrArg (P.arcs.card + ·) ?_
  refine Finset.card_bij' (fun q _ => (q.1, P.partner q.1 q.2))
    (fun q _ => (q.1, P.partner q.1 q.2)) ?_ ?_ ?_ ?_
  · rintro ⟨F, x⟩ hq
    obtain ⟨hq, hn⟩ := Finset.mem_filter.1 hq
    exact (mem_arcs_partner_iff (mem_incidences.1 hq)).2 fun h => hn (Finset.mem_filter.1 h).2
  · rintro ⟨F, x⟩ hq
    have hi := mem_incidences.1 (Finset.mem_filter.1 hq).1
    refine Finset.mem_filter.2 ⟨mem_incidences.2 hi.partner, fun h => ?_⟩
    exact (mem_arcs_partner_iff hi).1 (Finset.mem_filter.2 ⟨mem_incidences.2 hi.partner, h⟩) hq
  · rintro ⟨F, x⟩ hq
    exact Prod.ext rfl (mem_incidences.1 (Finset.mem_filter.1 hq).1).partner_partner
  · rintro ⟨F, x⟩ hq
    exact Prod.ext rfl (mem_incidences.1 (Finset.mem_filter.1 hq).1).partner_partner

/-- The Euler characteristic of the surface of a pattern: points less arcs plus curves. -/
noncomputable def eulerChar (P : K.Pattern) : ℤ :=
  P.pts.card - P.arcs.card + ∑ s ∈ K.tets, ((P.curvesIn s).card : ℤ)

/-- Twice the arcs: on each edge its points, once for every triangle at it. -/
theorem two_mul_card_arcs (P : K.Pattern) :
    2 * P.arcs.card = ∑ e ∈ K.edges, P.count e * (K.trianglesAt e).card := by
  have : P.incidences.card = ∑ x ∈ P.pts, (K.trianglesAt x.1).card := by
    rw [incidences, Finset.card_filter, Finset.sum_product_right]
    exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
  rw [← card_incidences, this,
    ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := K.edges) fun x hx => P.mem_edges x hx]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2],
    Finset.sum_const, smul_eq_mul]
  rfl

/-- The points are those on all edges. -/
theorem card_pts_eq_sum_count (P : K.Pattern) : P.pts.card = ∑ e ∈ K.edges, P.count e :=
  Finset.card_eq_sum_card_fiberwise fun x hx => P.mem_edges x hx

/-- The curves of a reduced pattern on a tetrahedron are counted by its coordinates. -/
theorem IsReduced.card_curvesIn (hR : P.IsReduced) {s : Finset V} (hs : s ∈ K.tets) :
    (P.curvesIn s).card = ∑ U ∈ discParts s, P.coord s U := by
  refine Finset.card_eq_sum_card_fiberwise fun C hC => ?_
  obtain ⟨x, rfl⟩ := (mem_curvesIn hs).1 hC
  exact hR.curvePart_mem hs x

/-- A chain is its values on one end of each arc. -/
def chainsEquiv (P : K.Pattern) : P.chains ≃ₗ[ZMod 2] (P.arcs → ZMod 2) where
  toFun c q := c.1 q.1.1 q.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨fun F x => if h : (F, x) ∈ P.arcs then g ⟨_, h⟩
      else if h' : (F, P.partner F x) ∈ P.arcs ∧ (F, x) ∈ P.incidences then g ⟨_, h'.1⟩
      else 0, by
    refine ⟨fun F x hn => ?_, fun F x hi => ?_⟩
    · show dite _ _ _ = _
      rw [dif_neg fun h : (F, x) ∈ P.arcs => hn (mem_incidences.1 (Finset.mem_filter.1 h).1),
        dif_neg fun h => hn (mem_incidences.1 h.2)]
    · show dite _ _ _ = dite _ _ _
      by_cases h : (F, x) ∈ P.arcs
      · rw [dif_pos h, dif_neg fun h' => (mem_arcs_partner_iff hi).1 h' h,
          dif_pos ⟨by rwa [hi.partner_partner], mem_incidences.2 hi.partner⟩]
        simp [hi.partner_partner]
      · rw [dif_neg h, dif_pos ((mem_arcs_partner_iff hi).2 h),
          dif_pos ⟨(mem_arcs_partner_iff hi).2 h, mem_incidences.2 hi⟩]⟩
  left_inv c := by
    ext F x
    show dite _ _ _ = _
    by_cases h : (F, x) ∈ P.arcs
    · rw [dif_pos h]
    · rw [dif_neg h]
      by_cases hi : P.IsIncidence F x
      · rw [dif_pos ⟨(mem_arcs_partner_iff hi).2 h, mem_incidences.2 hi⟩]
        exact c.2.2 F x hi
      · rw [dif_neg fun h' => hi (mem_incidences.1 h'.2), c.2.1 F x hi]
  right_inv g := funext fun q => dif_pos q.2

/-- Chains of arcs form a space of finite dimension. -/
instance (P : K.Pattern) : FiniteDimensional (ZMod 2) P.chains :=
  LinearEquiv.finiteDimensional P.chainsEquiv.symm

/-- The dimension of the chains is the number of arcs. -/
theorem finrank_chains (P : K.Pattern) : finrank (ZMod 2) P.chains = P.arcs.card := by
  rw [P.chainsEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- The boundary of a chain, at the points of the pattern. -/
def boundaryAtPts (P : K.Pattern) : P.chains →ₗ[ZMod 2] (P.pts → ZMod 2) :=
  (LinearMap.funLeft (ZMod 2) (ZMod 2) Subtype.val).comp
    ((boundary (K := K)).comp P.chains.subtype)

/-- Chains have evenly many ends. -/
theorem sum_boundary_eq_zero {c : Finset V → Finset V × ℤ → ZMod 2} (hc : c ∈ P.chains) :
    ∑ x ∈ P.pts, boundary (K := K) c x = 0 := by
  have : ∑ x ∈ P.pts, boundary (K := K) c x = ∑ q ∈ P.incidences, c q.1 q.2 := by
    rw [incidences, Finset.sum_filter, Finset.sum_product_right]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_filter _ _
  rw [this]
  refine Finset.sum_involution (fun q _ => (q.1, P.partner q.1 q.2)) ?_ ?_ ?_ ?_
  · intro q hq
    rw [hc.2 q.1 q.2 (mem_incidences.1 hq)]
    exact CharTwo.add_self_eq_zero _
  · intro q hq _ h
    exact (mem_incidences.1 hq).partner_ne (congrArg Prod.snd h)
  · intro q hq
    exact mem_incidences.2 (mem_incidences.1 hq).partner
  · intro q hq
    exact Prod.ext rfl (mem_incidences.1 hq).partner_partner

/-- In a connected pattern all sets of evenly many points are boundaries. -/
theorem IsConnected.finrank_range_boundaryAtPts (hc : P.IsConnected) :
    finrank (ZMod 2) (LinearMap.range P.boundaryAtPts) + 1 = P.pts.card := by
  classical
  obtain ⟨x₀, hx₀⟩ := hc.1
  let total : Module.Dual (ZMod 2) (P.pts → ZMod 2) := ∑ x : P.pts, LinearMap.proj x
  have htotal : ∀ g : P.pts → ZMod 2, total g = ∑ x : P.pts, g x := fun g => by simp [total]
  have hann : (LinearMap.range P.boundaryAtPts).dualAnnihilator =
      Submodule.span (ZMod 2) {total} := by
    refine le_antisymm (fun ψ hψ => ?_) ?_
    · let f : Finset V × ℤ → ZMod 2 := fun x =>
        if h : x ∈ P.pts then ψ (Pi.single ⟨x, h⟩ 1) else 0
      have hf : ∀ F x, P.IsIncidence F x → f (P.partner F x) = f x := by
        intro F x hi
        have := (Submodule.mem_dualAnnihilator _).1 hψ _
          ⟨⟨_, (arcChain_spec hi).1⟩, rfl⟩
        have e : P.boundaryAtPts ⟨_, (arcChain_spec hi).1⟩ =
            Pi.single ⟨x, hi.2.1⟩ 1 + Pi.single ⟨_, hi.partner.2.1⟩ 1 := by
          funext z
          show boundary (K := K) (P.arcChain F x) z = _
          simp [(arcChain_spec hi).2, Pi.single_apply, Subtype.ext_iff]
        rw [e, map_add] at this
        simp only [f, hi.2.1, hi.partner.2.1, dite_true]
        exact ((CharTwo.add_eq_zero).1 this).symm
      rw [Submodule.mem_span_singleton]
      refine ⟨f x₀, LinearMap.pi_ext' fun x => LinearMap.ext_ring ?_⟩
      have h := hc.2 f hf x₀ hx₀ x x.2
      have hx : f x = ψ (Pi.single x 1) := by simp [f]
      simp [htotal, h.trans hx]
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_dualAnnihilator]
      rintro _ ⟨c, rfl⟩
      rw [htotal, ← sum_boundary_eq_zero c.2, ← Finset.sum_coe_sort P.pts]
      rfl
  have hne : total ≠ 0 := fun h => by
    have := LinearMap.congr_fun h (Pi.single ⟨x₀, hx₀⟩ 1)
    simp [htotal] at this
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range P.boundaryAtPts)
  rw [hann, finrank_span_singleton hne, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at this
  exact this

/-- The cycles of a connected pattern: as many as arcs less points and one. -/
theorem IsConnected.finrank_cycles (hc : P.IsConnected) :
    (finrank (ZMod 2) P.cycles : ℤ) = P.arcs.card - P.pts.card + 1 := by
  have hker : LinearMap.ker P.boundaryAtPts = P.cycles.comap P.chains.subtype := by
    ext c
    simp only [LinearMap.mem_ker, Submodule.mem_comap, cycles, Submodule.mem_inf]
    refine ⟨fun h => ⟨c.2, funext fun x => ?_⟩, fun h => funext fun x => congrFun h.2 x⟩
    by_cases hx : x ∈ P.pts
    · exact congrFun h ⟨x, hx⟩
    · exact boundary_eq_zero_of_notMem c.2 hx
  have h1 := P.boundaryAtPts.finrank_range_add_finrank_ker
  have hle : P.cycles ≤ P.chains := inf_le_left
  rw [hker, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, finrank_chains] at h1
  have h2 := hc.finrank_range_boundaryAtPts
  omega

open Classical in
/-- A curve as a chain on its tetrahedron. -/
noncomputable def curveChain (P : K.Pattern) (q : (_ : Finset V) × Finset (Finset V × ℤ)) :
    Finset V → Finset V × ℤ → ZMod 2 :=
  fun F x => if P.IsIncidence F x ∧ F ⊆ q.1 ∧ x ∈ q.2 then 1 else 0

/-- The curves of all tetrahedra. -/
noncomputable def allCurves (P : K.Pattern) :
    Finset ((_ : Finset V) × Finset (Finset V × ℤ)) :=
  K.tets.sigma P.curvesIn

/-- A curve is a cycle on its tetrahedron. -/
theorem curveChain_mem_cyclesIn {q : (_ : Finset V) × Finset (Finset V × ℤ)}
    (hq : q ∈ P.allCurves) : P.curveChain q ∈ P.cyclesIn q.1 := by
  classical
  obtain ⟨s, C⟩ := q
  obtain ⟨hs, hC⟩ : s ∈ K.tets ∧ C ∈ P.curvesIn s := Finset.mem_sigma.1 hq
  obtain ⟨z, rfl⟩ := (mem_curvesIn hs).1 hC
  have hcl := isClosedIn_curve hs z
  refine ⟨⟨⟨fun F x h => if_neg fun h' => h h'.1, fun F x hi => ?_⟩, ?_⟩,
    fun F x h => if_neg fun h' => h h'.2.1⟩
  · refine if_congr ⟨fun h => ⟨hi, h.2.1, ?_⟩, fun h => ⟨hi.partner, h.2.1, ?_⟩⟩ rfl rfl
    · have := hcl.partner_mem _ h.2.2 F (Finset.mem_filter.2 ⟨hi.1, hi.partner.2.2⟩) h.2.1
      rwa [hi.partner_partner] at this
    · exact hcl.partner_mem _ h.2.2 F (Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩) h.2.1
  · refine LinearMap.mem_ker.2 (funext fun x => ?_)
    show ∑ F ∈ K.trianglesAt x.1, _ = (0 : ZMod 2)
    by_cases hx : x ∈ P.curve hs z
    · obtain ⟨hxp, hxs⟩ := Finset.mem_filter.1 (mem_curve.1 hx).choose
      obtain ⟨F, G, hne, hF, hFs, hG, hGs⟩ := exists_two_trianglesAt hs hxs (P.card_fst hxp)
      have he : {H ∈ K.trianglesAt x.1 | P.IsIncidence H x ∧ H ⊆ s ∧ x ∈ P.curve hs z} =
          {F, G} := by
        ext H
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · exact eq_or_eq_of_card (K.card_of_mem s hs) (P.card_fst hxp) hxs
            ⟨(Finset.mem_filter.1 hF).2, hFs, card_of_mem_triangles (Finset.mem_filter.1 hF).1⟩
            ⟨(Finset.mem_filter.1 hG).2, hGs, card_of_mem_triangles (Finset.mem_filter.1 hG).1⟩
            ⟨(Finset.mem_filter.1 h.1).2, h.2.2.1,
              card_of_mem_triangles (Finset.mem_filter.1 h.1).1⟩ hne
        · rcases h with rfl | rfl
          exacts [⟨hF, isIncidence_of_mem_trianglesAt hxp hF, hFs, hx⟩,
            ⟨hG, isIncidence_of_mem_trianglesAt hxp hG, hGs, hx⟩]
      rw [show (fun F => P.curveChain ⟨s, P.curve hs z⟩ F x) = fun F =>
          if P.IsIncidence F x ∧ F ⊆ s ∧ x ∈ P.curve hs z then 1 else 0 from rfl,
        Finset.sum_boole, he, Finset.card_pair hne]
      rfl
    · exact Finset.sum_eq_zero fun F _ => if_neg fun h => hx h.2.2

/-- Cycles on single tetrahedra are sums of curves. -/
theorem boundaries_eq_span (P : K.Pattern) :
    P.boundaries = Submodule.span (ZMod 2) (P.curveChain '' P.allCurves) := by
  classical
  refine le_antisymm (iSup₂_le fun s hs c hc => ?_) (Submodule.span_le.2 ?_)
  · have hzero : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    have hsum : c = ∑ C ∈ P.curvesIn s with (∃ F x, F ⊆ s ∧ x ∈ C ∧ c F x = 1),
        P.curveChain ⟨s, C⟩ := by
      ext F x
      simp only [Finset.sum_apply]
      by_cases hi : P.IsIncidence F x ∧ F ⊆ s
      · have hxs : x ∈ P.ptsIn s := Finset.mem_filter.2 ⟨hi.1.2.1, hi.1.2.2.trans hi.2⟩
        let z : P.ptsIn s := ⟨x, hxs⟩
        have hconst : ∀ y ∈ P.curve hs z, ∀ G, P.IsIncidence G y → G ⊆ s → c G y = c F x := by
          have hcl : P.IsClosedIn s {y ∈ P.ptsIn s |
              ∀ G, P.IsIncidence G y → G ⊆ s → c G y = c F x} := by
            refine ⟨fun y hy => (Finset.mem_filter.1 (Finset.mem_filter.1 hy).1).1,
              fun y hy => (Finset.mem_filter.1 (Finset.mem_filter.1 hy).1).2,
              fun y hy G hG hGs => ?_⟩
            obtain ⟨hy, hyc⟩ := Finset.mem_filter.1 hy
            have hiy := isIncidence_of_mem_trianglesAt (Finset.mem_filter.1 hy).1 hG
            refine Finset.mem_filter.2 ⟨isClosedIn_ptsIn.partner_mem y hy G hG hGs,
              fun H hH hHs => ?_⟩
            rw [cyclesIn_const hs hc hH.2.1 (hH.2.2.trans hHs)
                (Finset.mem_filter.2 ⟨hH.1, hH.2.2⟩) hHs
                (Finset.mem_filter.2 ⟨hiy.1, hiy.partner.2.2⟩) hGs,
              hc.1.1.2 G y hiy]
            exact hyc G hiy hGs
          intro y hy
          refine (Finset.mem_filter.1 (hcl.curve_subset hs (x := z) ?_ hy)).2
          exact Finset.mem_filter.2 ⟨hxs, fun G hG hGs => cyclesIn_const hs hc
            hG.2.1 (Finset.mem_filter.1 hxs).2 (Finset.mem_filter.2 ⟨hG.1, hG.2.2⟩) hGs
            (Finset.mem_filter.2 ⟨hi.1.1, hi.1.2.2⟩) hi.2⟩
        rw [Finset.sum_filter, Finset.sum_eq_single (P.curve hs z)]
        · rcases hzero (c F x) with h0 | h1
          · rw [if_neg, h0]
            rintro ⟨G, y, hGs, hy, h⟩
            have hG : P.IsIncidence G y := by_contra fun hn => by simp [hc.1.1.1 G y hn] at h
            simp [hconst y hy G hG hGs, h0] at h
          · rw [if_pos ⟨F, x, hi.2, self_mem_curve hs z, h1⟩, curveChain,
              if_pos ⟨hi.1, hi.2, self_mem_curve hs z⟩, h1]
        · intro C hC hne
          obtain ⟨w, rfl⟩ := (mem_curvesIn hs).1 hC
          have : x ∉ P.curve hs w := fun h => hne (curve_eq_of_mem hs h).2.symm
          simp [curveChain, this]
        · exact fun h => absurd ((mem_curvesIn hs).2 ⟨z, rfl⟩) h
      · rw [Finset.sum_eq_zero fun C _ => show P.curveChain ⟨s, C⟩ F x = 0 from
          if_neg fun h => hi ⟨h.1, h.2.1⟩]
        by_cases hFs : F ⊆ s
        · exact hc.1.1.1 F x fun h => hi ⟨h, hFs⟩
        · exact hc.2 F x hFs
    rw [hsum]
    exact Submodule.sum_mem _ fun C hC => Submodule.subset_span
      ⟨⟨s, C⟩, Finset.mem_sigma.2 ⟨hs, (Finset.mem_filter.1 hC).1⟩, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact Submodule.mem_iSup_of_mem q.1 (Submodule.mem_iSup_of_mem
      (Finset.mem_sigma.1 hq).1 (curveChain_mem_cyclesIn hq))

/-- In a connected pattern with boundary the curves are independent. -/
theorem IsConnected.linearIndependent_curveChain (hK : K.IsPseudoManifold) (hc : P.IsConnected)
    (hb : ∃ F x, P.IsIncidence F x ∧ (K.tetsAt F).card = 1) :
    LinearIndependent (ZMod 2) fun q : P.allCurves => P.curveChain q := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro ε hε
  let E : Finset V → Finset V × ℤ → ZMod 2 := fun s x =>
    ∑ q : P.allCurves, if q.1.1 = s ∧ x ∈ q.1.2 then ε q else 0
  have hval : ∀ F x, P.IsIncidence F x → ∑ s ∈ K.tetsAt F, E s x = 0 := by
    intro F x hi
    have h : (∑ q : P.allCurves, ε q • P.curveChain q) F x = (0 : ZMod 2) := by rw [hε]; rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, curveChain, mul_ite, mul_one,
      mul_zero] at h
    rw [← h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [ite_and, Finset.sum_ite_eq, hi, if_true]
    exact if_congr ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2
      ⟨(Finset.mem_sigma.1 q.2).1, h⟩⟩ rfl rfl
  -- the value does not depend on the tetrahedron at a point
  have hstar : ∀ x ∈ P.pts, ∀ s ∈ K.tetsAt x.1, ∀ t ∈ K.tetsAt x.1, E s x = E t x := by
    intro x hx
    refine hK.star_connected x.1 (P.mem_edges x hx) (fun s => E s x) fun F hF s hs t ht => ?_
    by_cases hst : s = t
    · rw [hst]
    have hsub : ({s, t} : Finset (Finset V)) ⊆ K.tetsAt F := by
      simp [Finset.insert_subset_iff, hs, ht]
    have h2 : K.tetsAt F = {s, t} := (Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_pair hst]; exact hK.card_tetsAt_le F (Finset.mem_filter.1 hF).1)).symm
    have := hval F x (isIncidence_of_mem_trianglesAt hx hF)
    rw [h2, Finset.sum_pair hst] at this
    exact CharTwo.add_eq_zero.1 this
  have hcur : ∀ F x, P.IsIncidence F x → ∀ s ∈ K.tetsAt F,
      E s (P.partner F x) = E s x := by
    intro F x hi s hs
    refine Finset.sum_congr rfl fun q _ => if_congr (and_congr_right fun hq => ?_) rfl rfl
    obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.1 q.2
    obtain ⟨z, hz⟩ := (mem_curvesIn hq1).1 hq2
    rw [← hz]
    have hFs : F ⊆ q.1.1 := hq ▸ (Finset.mem_filter.1 hs).2
    have hcl := isClosedIn_curve hq1 z
    refine ⟨fun h => ?_, fun h => hcl.partner_mem x h F
      (Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩) hFs⟩
    have := hcl.partner_mem _ h F (Finset.mem_filter.2 ⟨hi.1, hi.partner.2.2⟩) hFs
    rwa [hi.partner_partner] at this
  let f : Finset V × ℤ → ZMod 2 := fun x =>
    if h : (K.tetsAt x.1).Nonempty then E h.choose x else 0
  have hfE : ∀ x ∈ P.pts, ∀ s ∈ K.tetsAt x.1, f x = E s x := by
    intro x hx s hs
    have h : (K.tetsAt x.1).Nonempty := ⟨s, hs⟩
    show dite _ _ _ = _
    rw [dif_pos h]
    exact hstar x hx _ h.choose_spec s hs
  have hftrans : ∀ F x, P.IsIncidence F x → f (P.partner F x) = f x := by
    intro F x hi
    obtain ⟨s, hs, hFs, -⟩ := K.mem_triangles.1 hi.1
    rw [hfE _ hi.partner.2.1 s (Finset.mem_filter.2 ⟨hs, hi.partner.2.2.trans hFs⟩),
      hfE x hi.2.1 s (Finset.mem_filter.2 ⟨hs, hi.2.2.trans hFs⟩),
      hcur F x hi s (Finset.mem_filter.2 ⟨hs, hFs⟩)]
  obtain ⟨F, x, hi, hone⟩ := hb
  obtain ⟨s, hs⟩ := Finset.card_eq_one.1 hone
  have hfx : f x = 0 := by
    have hsF : s ∈ K.tetsAt F := by simp [hs]
    have := hval F x hi
    rw [hs, Finset.sum_singleton] at this
    rw [hfE x hi.2.1 s (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hsF).1,
      hi.2.2.trans (Finset.mem_filter.1 hsF).2⟩), this]
  rintro ⟨⟨t, C⟩, hq⟩
  obtain ⟨ht, hC⟩ : t ∈ K.tets ∧ C ∈ P.curvesIn t := Finset.mem_sigma.1 hq
  obtain ⟨z, rfl⟩ := (mem_curvesIn ht).1 hC
  obtain ⟨hz, hzt⟩ := Finset.mem_filter.1 z.2
  have h := (hfE z hz t (Finset.mem_filter.2 ⟨ht, hzt⟩)).symm.trans
    ((hc.2 f hftrans z hz x hi.2.1).trans hfx)
  rwa [show E t z = ε ⟨⟨t, P.curve ht z⟩, hq⟩ from ?_] at h
  refine (Finset.sum_eq_single (⟨⟨t, P.curve ht z⟩, hq⟩ : P.allCurves) ?_ ?_).trans
    (if_pos ⟨rfl, self_mem_curve ht z⟩)
  · rintro ⟨⟨u, D⟩, hu⟩ - hne
    refine if_neg ?_
    rintro ⟨hut, hzD⟩
    change u = t at hut
    change (z : Finset V × ℤ) ∈ D at hzD
    subst hut
    have hD : D ∈ P.curvesIn u := (Finset.mem_sigma.1 hu).2
    obtain ⟨w, rfl⟩ := (mem_curvesIn ht).1 hD
    obtain ⟨_, e⟩ := curve_eq_of_mem ht hzD
    exact hne (Subtype.ext (congrArg (Sigma.mk _) e.symm))
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A connected pattern with boundary is acyclic exactly when its Euler characteristic is one. -/
theorem IsConnected.isAcyclic_iff_eulerChar_eq_one (hK : K.IsPseudoManifold) (hc : P.IsConnected)
    (hb : ∃ F x, P.IsIncidence F x ∧ (K.tetsAt F).card = 1) :
    P.IsAcyclic ↔ P.eulerChar = 1 := by
  have : FiniteDimensional (ZMod 2) P.cycles :=
    Submodule.finiteDimensional_of_le (inf_le_left : P.cycles ≤ P.chains)
  have hle : P.boundaries ≤ P.cycles := iSup₂_le fun s _ _ h => h.1
  have hB : finrank (ZMod 2) P.boundaries = ∑ s ∈ K.tets, (P.curvesIn s).card := by
    rw [boundaries_eq_span, Set.image_eq_range]
    exact (finrank_span_eq_card (hc.linearIndependent_curveChain hK hb)).trans
      ((Fintype.card_coe _).trans (Finset.card_sigma _ _))
  have hZ := hc.finrank_cycles
  have hcast : (∑ s ∈ K.tets, ((P.curvesIn s).card : ℤ)) =
      (finrank (ZMod 2) P.boundaries : ℤ) := by
    rw [hB, Nat.cast_sum]
  rw [eulerChar, hcast]
  constructor
  · intro h
    rw [le_antisymm hle h]
    omega
  · intro h
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).ge

end Canon.TetraComplex.Pattern
