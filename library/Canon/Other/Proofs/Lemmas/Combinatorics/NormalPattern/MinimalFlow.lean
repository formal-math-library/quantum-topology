import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Strips
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Flows along strips

A flow puts weights mod 2 on the strips in the interior which cancel at every gap on an interior
edge. Every flow is a sum of flows of least support, and such a flow runs along a single circuit or
a single path between gaps on the boundary.

## Main definitions

* `Canon.TetraComplex.Pattern.flows`: the flows.
* `Canon.TetraComplex.Pattern.IsMinimalFlow`: flows of least support.
-/

namespace Canon.TetraComplex.Pattern

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}

/-- The flows: weights on the interior strips, equal at both ends of each, with even total at each
gap of an interior edge. -/
def flows (P : K.Pattern) :
    Submodule (ZMod 2) (Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2) where
  carrier := {z | (∀ F g, ¬ (P.IsStrip F g ∧ ¬ K.IsBoundaryTriangle F) → z F g = 0) ∧
    (∀ F g, P.IsStrip F g → z F (P.mate F g) = z F g) ∧
    ∀ g ∈ P.gaps, ¬ K.IsBoundaryEdge g.1.1 → ∑ F ∈ K.trianglesAt g.1.1, z F g = 0}
  add_mem' := fun {a b} ha hb => ⟨fun F g h => by simp [ha.1 F g h, hb.1 F g h],
    fun F g h => by simp [ha.2.1 F g h, hb.2.1 F g h],
    fun g hg he => by simp [Finset.sum_add_distrib, ha.2.2 g hg he, hb.2.2 g hg he]⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => Finset.sum_const_zero⟩
  smul_mem' := fun r a ha => ⟨fun F g h => by simp [ha.1 F g h],
    fun F g h => by simp [ha.2.1 F g h],
    fun g hg he => by simp [← Finset.mul_sum, ha.2.2 g hg he]⟩

/-- A flow of least support: the only flows carried by its strips are zero and itself. -/
def IsMinimalFlow (P : K.Pattern) (z : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2) :
    Prop :=
  z ∈ P.flows ∧ z ≠ 0 ∧ ∀ f ∈ P.flows, (∀ F g, z F g = 0 → f F g = 0) → f = 0 ∨ f = z

/-- The partial sums of a balanced chain without boundary in the interior form a flow. -/
theorem stripFlow_mem_flows (hR : P.IsReduced) {h : Finset V → Finset V × ℤ → ZMod 2}
    (hh : h ∈ P.chains) (hb : P.IsBalanced h)
    (hc : ∀ x ∈ P.pts, ¬ K.IsBoundaryEdge x.1 → boundary (K := K) h x = 0) :
    P.stripFlow h ∈ P.flows := by
  classical
  exact ⟨fun F g hn => if_neg hn, fun F g hs => stripFlow_mate hR hh hb hs,
    fun g hg he => sum_stripFlow hR hb hc hg he⟩

open Classical in
/-- The strip ends that carry a weight. -/
noncomputable def flowEnds (P : K.Pattern)
    (z : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2) :
    Finset (Finset V × ((Finset V × ℤ) × (Finset V × ℤ))) :=
  {i ∈ K.triangles ×ˢ P.gaps | i.1 ∈ K.trianglesAt i.2.1.1 ∧ z i.1 i.2 ≠ 0}

/-- The strip ends of a flow are those where it is non-zero. -/
theorem mem_flowEnds {z : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2} (hz : z ∈ P.flows)
    {F : Finset V} {g : (Finset V × ℤ) × (Finset V × ℤ)} :
    (F, g) ∈ P.flowEnds z ↔ z F g ≠ 0 := by
  simp only [flowEnds, Finset.mem_filter, Finset.mem_product]
  refine ⟨fun h => h.2.2, fun h => ?_⟩
  have hs : P.IsStrip F g ∧ ¬ K.IsBoundaryTriangle F := by_contra fun hn => h (hz.1 F g hn)
  exact ⟨⟨hs.1.2.1.1, hs.1.1⟩, Finset.mem_filter.2 ⟨hs.1.2.1.1, hs.1.2.1.2.2⟩, h⟩

/-- Every flow is a sum of flows of least support: an additive property which they have holds for
all flows. -/
theorem flows_induction {Q : (Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2) → Prop}
    (h0 : Q 0) (hmin : ∀ z, P.IsMinimalFlow z → Q z) (hadd : ∀ a b, Q a → Q b → Q (a + b)) :
    ∀ z ∈ P.flows, Q z := by
  intro z hz
  induction hn : (P.flowEnds z).card using Nat.strong_induction_on generalizing z with
  | _ n ih =>
    subst hn
    rcases eq_or_ne z 0 with rfl | hne
    · exact h0
    by_cases hm : P.IsMinimalFlow z
    · exact hmin z hm
    simp only [IsMinimalFlow, hz, hne, ne_eq, not_false_eq_true, true_and, not_forall, not_or,
      exists_prop] at hm
    obtain ⟨f, hf, hsupp, hf0, hfz⟩ := hm
    have hone : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
    have sub : ∀ a ∈ P.flows, (∀ F g, z F g = 0 → a F g = 0) → a ≠ z →
        (P.flowEnds a).card < (P.flowEnds z).card := by
      intro a ha hs hne'
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨fun ⟨F, g⟩ hi => (mem_flowEnds hz).2 fun h => (mem_flowEnds ha).1 hi (hs F g h), fun he =>
          hne' (funext fun F => funext fun g => ?_)⟩)
      by_cases hzero : z F g = 0
      · rw [hzero, hs F g hzero]
      · rw [hone _ hzero, hone _ ((mem_flowEnds ha).1 (he ▸ (mem_flowEnds hz).2 hzero))]
    have hsum : f + (z + f) = z := funext fun F => funext fun g => by
      simp only [Pi.add_apply]
      exact (by decide : ∀ a b : ZMod 2, a + (b + a) = b) _ _
    have hne2 : z + f ≠ z := fun e => hf0 <| funext fun F => funext fun g => by
      have h' := congrFun (congrFun e F) g
      simp only [Pi.add_apply] at h'
      exact (by decide : ∀ a b : ZMod 2, a + b = a → b = 0) _ _ h'
    rw [← hsum]
    exact hadd _ _ (ih _ (sub f hf hsupp hfz) f hf rfl)
      (ih _ (sub (z + f) (add_mem hz hf) (fun F g h => by simp [h, hsupp F g h]) hne2)
        (z + f) (add_mem hz hf) rfl)

variable {z : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2}

/-- A labelling of the strips of a flow of least support that agrees at the two ends of each strip
and at interior gaps is constant. -/
theorem IsMinimalFlow.eq_of_constant (hz : P.IsMinimalFlow z)
    {φ : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2}
    (hmate : ∀ F g, z F g ≠ 0 → φ F (P.mate F g) = φ F g)
    (hnode : ∀ F G g, ¬ K.IsBoundaryEdge g.1.1 → z F g ≠ 0 → z G g ≠ 0 → φ F g = φ G g)
    {F G : Finset V} {g g' : (Finset V × ℤ) × (Finset V × ℤ)} (hF : z F g ≠ 0) (hG : z G g' ≠ 0) :
    φ F g = φ G g' := by
  have hone : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
  obtain ⟨hzf, -, hmin⟩ := hz
  let f : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2 := fun F g => z F g * φ F g
  have hf : f ∈ P.flows := by
    refine ⟨fun F g hn => by simp [f, hzf.1 F g hn], fun F g hs => ?_, fun g hg he => ?_⟩
    · simp only [f, hzf.2.1 F g hs]
      by_cases h : z F g = 0
      · simp [h]
      · rw [hmate F g h]
    · by_cases hall : ∀ H ∈ K.trianglesAt g.1.1, z H g = 0
      · exact Finset.sum_eq_zero fun H hH => by simp [f, hall H hH]
      · simp only [not_forall, exists_prop] at hall
        obtain ⟨H, -, hH⟩ := hall
        rw [Finset.sum_congr rfl fun G _ => show f G g = z G g * φ H g by
          by_cases h : z G g = 0
          · simp [f, h]
          · simp only [f]; rw [hnode G H g he h hH], ← Finset.sum_mul, hzf.2.2 g hg he, zero_mul]
  rcases hmin f hf fun F g h => by simp [f, h] with h | h
  · have a := congrFun (congrFun h F) g
    have b := congrFun (congrFun h G) g'
    simp only [f, hone _ hF, hone _ hG, one_mul, Pi.zero_apply] at a b
    rw [a, b]
  · have a := congrFun (congrFun h F) g
    have b := congrFun (congrFun h G) g'
    simp only [f, hone _ hF, hone _ hG, one_mul] at a b
    rw [a, b]

open Classical in
/-- The number of strips of a flow at a gap. -/
noncomputable def flowDegree (K : TetraComplex V)
    (z : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2)
    (g : (Finset V × ℤ) × (Finset V × ℤ)) : ℕ :=
  {F ∈ K.trianglesAt g.1.1 | z F g ≠ 0}.card

open Classical in
/-- A flow of least support has two strips or none at every gap of an interior edge, and at most
two strip ends on the boundary. -/
theorem IsMinimalFlow.degree (hR : P.IsReduced) (hz : P.IsMinimalFlow z) :
    (∀ g ∈ P.gaps, ¬ K.IsBoundaryEdge g.1.1 → flowDegree K z g = 0 ∨ flowDegree K z g = 2) ∧
    ∑ g ∈ P.gaps with K.IsBoundaryEdge g.1.1, flowDegree K z g ≤ 2 := by
  obtain ⟨hzf, -, hmin⟩ := hz
  set I := P.flowEnds z with hI
  set N := {g ∈ P.gaps | ¬ K.IsBoundaryEdge g.1.1 ∧ flowDegree K z g ≠ 0} with hN
  have hmate : ∀ i : I, (i.1.1, P.mate i.1.1 i.1.2)
      ∈ I := fun ⟨⟨F, g⟩, hi⟩ => by
    have h := (mem_flowEnds hzf).1 hi
    have hs : P.IsStrip F g ∧ ¬ K.IsBoundaryTriangle F := by_contra fun hn => h (hzf.1 F g hn)
    exact (mem_flowEnds hzf).2 (by rwa [hzf.2.1 F g hs.1])
  let m : I → I := fun i => ⟨_, hmate i⟩
  have hmm : ∀ i, m (m i) = i := fun ⟨⟨F, g⟩, hi⟩ => by
    have h := (mem_flowEnds hzf).1 hi
    have hs : P.IsStrip F g ∧ ¬ K.IsBoundaryTriangle F := by_contra fun hn => h (hzf.1 F g hn)
    exact Subtype.ext (Prod.ext rfl (hs.1.mate_spec hR).2)
  let A : (I → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2) :=
    LinearMap.id + LinearMap.funLeft (ZMod 2) (ZMod 2) m
  have hAA : LinearMap.range A ≤ LinearMap.ker A := by
    rintro _ ⟨f, rfl⟩
    refine LinearMap.mem_ker.2 (funext fun i => ?_)
    simp only [A, LinearMap.add_apply, LinearMap.id_apply, Pi.add_apply, LinearMap.funLeft_apply,
      hmm, Pi.zero_apply]
    exact (by decide : ∀ a b : ZMod 2, a + b + (b + a) = 0) _ _
  let B : (I → ZMod 2) →ₗ[ZMod 2] (N → ZMod 2) :=
    { toFun := fun f n => ∑ i : I with i.1.2 = n.1, f i
      map_add' := fun a b => funext fun n => by simp [Finset.sum_add_distrib]
      map_smul' := fun r a => funext fun n => by simp [Finset.mul_sum] }
  let B₀ := B.comp (LinearMap.ker A).subtype
  -- a weighting of the strips balanced at the interior gaps is zero or everywhere one
  have hker : Module.finrank (ZMod 2) (LinearMap.ker B₀) ≤ 1 := by
    refine finrank_le_one_iff.2 ?_
    have hcase : ∀ c : LinearMap.ker B₀, (∀ i, (c : LinearMap.ker A).1 i = 0) ∨
        ∀ i, (c : LinearMap.ker A).1 i = 1 := by
      rintro ⟨⟨f, hfA⟩, hfB⟩
      let e : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2 := fun F g =>
        if h : (F, g) ∈ I then f ⟨(F, g), h⟩ else 0
      have hsupp : ∀ F g, z F g = 0 → e F g = 0 := fun F g h =>
        dif_neg fun hi => (mem_flowEnds hzf).1 hi h
      have he : e ∈ P.flows := by
        refine ⟨fun F g hn => hsupp F g (hzf.1 F g hn), fun F g hs => ?_, fun g hg hb => ?_⟩
        · by_cases h : z F g = 0
          · rw [hsupp F g h, hsupp F _ (by rw [hzf.2.1 F g hs, h])]
          · have hi : (F, g) ∈ I := (mem_flowEnds hzf).2 h
            have hi' : (F, P.mate F g) ∈ I := hmate ⟨_, hi⟩
            simp only [e, dif_pos hi, dif_pos hi']
            have := congrFun (LinearMap.mem_ker.1 hfA) ⟨_, hi⟩
            simp only [A, LinearMap.add_apply, LinearMap.id_apply, Pi.add_apply,
              LinearMap.funLeft_apply, Pi.zero_apply] at this
            exact (CharTwo.add_eq_zero.1 this).symm
        · by_cases hd : flowDegree K z g = 0
          · exact Finset.sum_eq_zero fun F hF => hsupp F g <| by_contra fun hne =>
              Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 hd) hF hne
          · have hn : g ∈ N := Finset.mem_filter.2 ⟨hg, hb, hd⟩
            have := congrFun (LinearMap.mem_ker.1 hfB) ⟨g, hn⟩
            simp only [B₀, B, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.coe_mk,
              AddHom.coe_mk, Pi.zero_apply] at this
            rw [← this]
            symm
            refine Finset.sum_bij_ne_zero (fun i _ _ => i.1.1) ?_ ?_ ?_ ?_
            · rintro ⟨⟨F, g'⟩, hi⟩ hi' -
              obtain rfl : g' = g := (Finset.mem_filter.1 hi').2
              exact (Finset.mem_filter.1 hi).2.1
            · rintro ⟨⟨F, g'⟩, hi⟩ h₁ - ⟨⟨F', g''⟩, hi'⟩ h₂ - hFF
              exact Subtype.ext (Prod.ext hFF
                ((Finset.mem_filter.1 h₁).2.trans (Finset.mem_filter.1 h₂).2.symm))
            · intro F hF hne
              have hi : (F, g) ∈ I := by_contra fun h => hne (dif_neg h)
              exact ⟨⟨(F, g), hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩,
                by simpa [e, dif_pos hi] using hne, rfl⟩
            · rintro ⟨⟨F, g'⟩, hi⟩ hi' -
              obtain rfl : g' = g := (Finset.mem_filter.1 hi').2
              simp [e, dif_pos hi]
      rcases hmin e he hsupp with h | h
      · exact Or.inl fun ⟨⟨F, g⟩, hi⟩ => by
          simpa [e, dif_pos hi] using congrFun (congrFun h F) g
      · refine Or.inr fun ⟨⟨F, g⟩, hi⟩ => ?_
        have := congrFun (congrFun h F) g
        simp only [e, dif_pos hi] at this
        show f ⟨(F, g), hi⟩ = 1
        rw [this]
        exact (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ ((mem_flowEnds hzf).1 hi)
    by_cases hex : ∃ c : LinearMap.ker B₀, ∀ i, (c : LinearMap.ker A).1 i = 1
    · obtain ⟨v, hv⟩ := hex
      refine ⟨v, fun c => ?_⟩
      rcases hcase c with h | h
      · exact ⟨0, Subtype.ext (Subtype.ext (funext fun i => by simp [h i]))⟩
      · exact ⟨1, Subtype.ext (Subtype.ext (funext fun i => by simp [h i, hv i]))⟩
    · refine ⟨0, fun c => ⟨0, ?_⟩⟩
      rcases hcase c with h | h
      · exact Subtype.ext (Subtype.ext (funext fun i => by simp [h i]))
      · exact absurd ⟨c, h⟩ hex
  have hA := LinearMap.finrank_range_add_finrank_ker A
  have hle := Submodule.finrank_mono hAA
  have hB := LinearMap.finrank_range_add_finrank_ker B₀
  have hI' : Module.finrank (ZMod 2) (I → ZMod 2) = I.card := by simp
  have hN' : Module.finrank (ZMod 2) (N → ZMod 2) = N.card := by simp
  have hBle := (LinearMap.range B₀).finrank_le
  have hfib : I.card = ∑ g ∈ P.gaps, flowDegree K z g := by
    rw [Finset.card_eq_sum_card_fiberwise (s := I) (f := Prod.snd) (t := P.gaps) fun i hi =>
      (Finset.mem_product.1 (Finset.mem_filter.1 (show i ∈ P.flowEnds z from hi)).1).2]
    refine Finset.sum_congr rfl fun g hg => ?_
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · rintro ⟨F, g'⟩ hi
      obtain ⟨hi', rfl⟩ := Finset.mem_filter.1 hi
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (show (F, g') ∈ P.flowEnds z from hi')).2.1,
        (mem_flowEnds hzf).1 hi'⟩
    · rintro ⟨F, g₁⟩ h₁ ⟨G, g₂⟩ h₂ rfl
      exact Prod.ext rfl ((Finset.mem_filter.1 h₁).2.trans (Finset.mem_filter.1 h₂).2.symm)
    · intro F hF
      exact ⟨(F, g), Finset.mem_filter.2
        ⟨(mem_flowEnds hzf).2 (Finset.mem_filter.1 hF).2, rfl⟩, rfl⟩
  have heven : ∀ g ∈ P.gaps, ¬ K.IsBoundaryEdge g.1.1 → Even (flowDegree K z g) := fun g hg hb => by
    rw [← ZMod.natCast_eq_zero_iff_even, ← hzf.2.2 g hg hb, flowDegree, ← Finset.sum_boole]
    exact Finset.sum_congr rfl fun F _ => (by decide : ∀ t : ZMod 2, ite (t ≠ 0) 1 0 = t) _
  have hcongr : ∑ g ∈ P.gaps, flowDegree K z g =
      ∑ g ∈ N, flowDegree K z g + ∑ g ∈ P.gaps with K.IsBoundaryEdge g.1.1, flowDegree K z g := by
    rw [← Finset.sum_filter_add_sum_filter_not P.gaps (fun g => K.IsBoundaryEdge g.1.1), add_comm]
    congr 1
    refine (Finset.sum_subset (fun g hg => ?_) fun g hg hn => ?_).symm
    · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hg).1, (Finset.mem_filter.1 hg).2.1⟩
    · by_contra h
      exact hn (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hg).1, (Finset.mem_filter.1 hg).2, h⟩)
  have hN2 : ∀ g ∈ N, 2 ≤ flowDegree K z g ∧ Even (flowDegree K z g) := fun g hg => by
    obtain ⟨hg, hb, hd⟩ := Finset.mem_filter.1 hg
    obtain ⟨k, hk⟩ := heven g hg hb
    exact ⟨by omega, k, hk⟩
  set free := ∑ g ∈ P.gaps with K.IsBoundaryEdge g.1.1, flowDegree K z g
  have hlow : 2 * N.card ≤ ∑ g ∈ N, flowDegree K z g := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun g hg => (hN2 g hg).1
  -- without free ends the total at the interior gaps vanishes
  have hclosed : free = 0 → N.Nonempty → Module.finrank (ZMod 2) (LinearMap.range B₀) < N.card := by
    intro hf ⟨n, hn⟩
    rw [← hN']
    refine Submodule.finrank_lt fun htop => ?_
    obtain ⟨c, hc⟩ : Pi.single (⟨n, hn⟩ : N) (1 : ZMod 2) ∈ LinearMap.range B₀ := by simp [htop]
    have htot : ∑ k : N, B₀ c k = 0 := by
      simp only [B₀, B, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.coe_mk,
        AddHom.coe_mk]
      have hall : ∀ i : I, i.1.2 ∈ N := fun ⟨⟨F, g⟩, hi⟩ => by
        have hne : flowDegree K z g ≠ 0 := Finset.card_ne_zero.2
          ⟨F, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).2.1, (mem_flowEnds hzf).1 hi⟩⟩
        have hg := (Finset.mem_product.1 (Finset.mem_filter.1 hi).1).2
        exact Finset.mem_filter.2 ⟨hg, fun hb => hne
          (Finset.sum_eq_zero_iff.1 hf g (Finset.mem_filter.2 ⟨hg, hb⟩)), hne⟩
      have hfibre : ∀ k : N, ∑ i : I with i.1.2 = k.1, c.1 i =
          ∑ i : I with (⟨_, hall i⟩ : N) = k, c.1 i := fun k =>
        Finset.sum_congr (Finset.filter_congr fun i _ => by simp [Subtype.ext_iff]) fun _ _ => rfl
      rw [Finset.sum_congr rfl fun k _ => hfibre k, Finset.sum_fiberwise]
      refine Finset.sum_involution (fun i _ => m i) (fun i _ => ?_) (fun i _ _ e => ?_)
        (fun i _ => Finset.mem_univ _) fun i _ => hmm i
      · have := congrFun (LinearMap.mem_ker.1 c.2) i
        simp only [A, LinearMap.add_apply, LinearMap.id_apply, Pi.add_apply,
          LinearMap.funLeft_apply, Pi.zero_apply] at this
        exact this
      · obtain ⟨⟨F, g⟩, hi⟩ := i
        have h := (mem_flowEnds hzf).1 hi
        have hs : P.IsStrip F g := (by_contra fun hn => h (hzf.1 F g hn) :
          P.IsStrip F g ∧ ¬ K.IsBoundaryTriangle F).1
        have e₁ : (P.mate F g).1.1 = g.1.1 :=
          congrArg (fun q => q.1.1) (congrArg (fun i : I => i.1.2) e)
        have hp := hR.partner_fst_ne hs.2.1
        unfold mate at e₁
        split_ifs at e₁
        · exact hp e₁
        · exact hp (hs.2.2.trans e₁)
    rw [hc, Finset.sum_eq_single (⟨n, hn⟩ : N) (by simp +contextual) (by simp)] at htot
    simp at htot
  have hfe : Even free := by
    have h2 : Even I.card := by
      have : ((I.card : ℕ) : ZMod 2) = ∑ _i : I, (1 : ZMod 2) := by simp
      rw [← ZMod.natCast_eq_zero_iff_even, this]
      refine Finset.sum_involution (fun i _ => m i) (fun _ _ => rfl) (fun i _ _ e => ?_)
        (fun i _ => Finset.mem_univ _) fun i _ => hmm i
      obtain ⟨⟨F, g⟩, hi⟩ := i
      have h := (mem_flowEnds hzf).1 hi
      have hs : P.IsStrip F g := (by_contra fun hn => h (hzf.1 F g hn) :
        P.IsStrip F g ∧ ¬ K.IsBoundaryTriangle F).1
      have e₁ : (P.mate F g).1.1 = g.1.1 :=
        congrArg (fun q => q.1.1) (congrArg (fun i : I => i.1.2) e)
      have hp := hR.partner_fst_ne hs.2.1
      unfold mate at e₁
      split_ifs at e₁
      · exact hp e₁
      · exact hp (hs.2.2.trans e₁)
    obtain ⟨a, ha⟩ := h2
    obtain ⟨b, hb⟩ := Finset.even_sum (f := fun g => flowDegree K z g) fun g hg => (hN2 g hg).2
    exact ⟨a - b, by omega⟩
  have hsharp : free ≤ 2 ∧ ∑ g ∈ N, flowDegree K z g = 2 * N.card := by
    obtain ⟨k, hk⟩ := hfe
    by_cases hf : free = 0
    · rcases N.eq_empty_or_nonempty with he | hne
      · simp only [he, Finset.sum_empty, Finset.card_empty] at *
        omega
      · have := hclosed hf hne
        omega
    · omega
  refine ⟨fun g hg hb => ?_, hsharp.1⟩
  by_cases hd : flowDegree K z g = 0
  · exact Or.inl hd
  · refine Or.inr ?_
    have hgN : g ∈ N := Finset.mem_filter.2 ⟨hg, hb, hd⟩
    by_contra hne
    have hlt : ∑ _g ∈ N, 2 < ∑ g ∈ N, flowDegree K z g :=
      Finset.sum_lt_sum (fun g hg => (hN2 g hg).1) ⟨g, hgN, by have := (hN2 g hgN).1; omega⟩
    simp only [Finset.sum_const, smul_eq_mul] at hlt
    omega

end Canon.TetraComplex.Pattern
