/-
Models of the vertices of a rigid splitting are standard models.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.SmallEnds
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VertexModel
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Extend

/-!
# Standard models of a rigid splitting

In a rigid splitting a rigid vertex has two edges, so the fibre of a model there has a power among
the powers of the fibre of the splitting, and models of neighbours have fibres without a common
power.  Beside a rigid vertex with a fibre a small vertex has no outside element that acts on the
even part of its end like an element of the end, as the fibre of that vertex would be kept or
inverted: this leaves small vertices of Klein type.

## Main results

* `LowDimensionalTopology.Refuter.hasStandardModels_of_isRigidSplitting`.
* `LowDimensionalTopology.Refuter.exists_conj_of_isMoebiusVertex`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred LowDimensionalTopology.Splitting MulAction DihedralGroup

noncomputable section

namespace LowDimensionalTopology.Refuter

/-- The translations of an end are even. -/
theorem parity_coordVal {G : Type} [Group G] {π : G →* Multiplicative (ZMod 2)} {m : MarkedEnd G}
    (h : IsEvenEnd π m) (p : ℤ × ℤ) : π (coordVal m p) = 1 := by
  rcases m with m | m
  · exact h _
  · have key : ∀ (t : Multiplicative ℤ) (i : ZMod 0), π (m (t, r i)) = 1 := fun t i => by
      rw [show ((t, r i) : AnnulusEnd) = (t, 1) * (1, sr 0) * (1, sr i) by simp, map_mul,
        map_mul, map_mul, map_mul, h.1, h.2, h.2]
      decide
    exact key _ _

/-- At a Moebius vertex the outside element acts on the translations as a reflection. -/
theorem exists_conj_of_isMoebiusVertex {G : Type} [Group G] {ι : AnnulusEnd →* G} {g : G}
    {π : G →* Multiplicative (ZMod 2)} (hι : IsMoebiusVertex ι g)
    (hev : IsEvenEnd π (.inr ι)) :
    ∃ k, k ∉ ι.range ∧ ∃ c ∈ ι.range, ∀ z ∈ ι.range, π z = 1 → k * z * k⁻¹ = c * z * c⁻¹ := by
  refine ⟨g, hι.not_mem, ι (1, sr 0), ⟨_, rfl⟩, ?_⟩
  rintro _ ⟨⟨t, y⟩, rfl⟩ hz
  rcases y with i | i
  · rw [hι.conj, annulusMap_apply, ← map_inv, ← map_mul, ← map_mul]
    refine congrArg ι (Prod.ext ?_ ?_)
    · simp
    · simp [pairMap]
  · exfalso
    rw [show ((t, sr i) : AnnulusEnd) = (t, 1) * (1, sr i) by simp, map_mul, map_mul, hev.1,
      hev.2, one_mul] at hz
    exact absurd hz (by decide)

variable {O : Type} [Group O] {X : Type} [MulAction O X] {T : SimpleGraph X}
  {χ : O →* Multiplicative (ZMod 2)} {small klein : Set X} {fibre : X → O}
  {M : ∀ x, VertexModel T χ x}

/-- The fibre of a model is even and fixes every neighbour. -/
theorem VertexModel.fibreVal_facts {x : X} (N : VertexModel T χ x) {p : Prop}
    (h : IsStandardVertex { N.vertex with ends := N.glued } p) {y : X} (hy : T.Adj x y) :
    χ N.fibreVal = 1 ∧ N.fibreVal • x = x ∧ N.fibreVal • y = y := by
  refine ⟨?_, mem_stabilizer_iff.1 (N.equiv N.vertex.fibre).2, ?_⟩
  all_goals obtain ⟨e, he, g, rfl⟩ := N.orbit_cover y hy
  · rcases eq_or_ne N.vertex.fibre 1 with hf | hf
    · simp [VertexModel.fibreVal, hf]
    · obtain ⟨p, hp⟩ := N.fibre_coord hf e (N.glued_subset e he)
      rw [VertexModel.fibreVal, ← N.parity_eq, ← hp]
      exact parity_coordVal (h.evenEnd e he) p
  · have hmem : ∀ z, z = N.vertex.fibre ∨ z = N.vertex.fibre⁻¹ →
        z ∈ (N.vertex.mark e).range := by
      intro z hz
      rcases eq_or_ne N.vertex.fibre 1 with hf | hf
      · rcases hz with rfl | rfl <;> simp [hf]
      · obtain ⟨p, hp⟩ := N.fibre_coord hf e (N.glued_subset e he)
        rcases hz with rfl | rfl <;> rw [← hp]
        exacts [PieceCode.coordVal_mem_range _ p, inv_mem (PieceCode.coordVal_mem_range _ p)]
    have hfix := (N.range_iff e he _).1 (hmem (g⁻¹ * N.vertex.fibre * g)
      (by simpa using h.fibre_conj g⁻¹))
    rw [map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      mul_smul, mul_smul, inv_smul_eq_iff] at hfix
    exact hfix

variable (h : IsRigidSplitting χ.ker T small fibre)
include h

/-- A rigid vertex with a neighbour has another one. -/
theorem exists_two_neighbours {v a : X} (hv : v ∉ small) (hva : T.Adj v a) :
    ∃ b, b ≠ a ∧ T.Adj v b := by
  obtain ⟨⟨⟨p, hpv, hpP⟩, ⟨q, hqv, hqP⟩, hpq⟩, -⟩ := h.rigid v hv
  by_contra! hone
  have hfix : ∀ g : O, g • v = v → g • a = a := fun g hg => by
    by_contra hne
    exact hone (g • a) hne (by
      have := h.preservesAdj g hva
      rwa [hg] at this)
  refine hpq (Subtype.ext ?_)
  exact ((h.commute hva (p * p) (mul_mem hpP hpP) (q * q) (mul_mem hqP hqP)
    (mul_smul p p v ▸ by rw [hpv, hpv]) (by rw [mul_smul, hfix p hpv, hfix p hpv])
    (mul_smul q q v ▸ by rw [hqv, hqv]) (by rw [mul_smul, hfix q hqv, hfix q hqv])).eq)

/-- An even element that fixes a rigid vertex and its neighbours has a power among those of the
fibre. -/
theorem exists_pow_eq_fibre {v a : X} (hv : v ∉ small) (hva : T.Adj v a) {u : O} (hu : χ u = 1)
    (huv : u • v = v) (hfix : ∀ z, T.Adj v z → u • z = z) :
    ∃ n : ℕ, 0 < n ∧ ∃ j : ℤ, u ^ n = fibre v ^ j := by
  obtain ⟨b, hba, hvb⟩ := exists_two_neighbours h hv hva
  exact h.star v hv hva hvb hba.symm u hu (hfix a hva) huv (hfix b hvb)

variable (hstd : ∀ x, IsStandardVertex { (M x).vertex with ends := (M x).glued } (x ∈ small))
include hstd

/-- Models at neighbours have fibres without a common power, also after a translation. -/
theorem noCommonPower_fibreVal {x y : X} {g : O} {a b : X} (hxy : Neighbours T small x (g • y))
    (hxa : T.Adj x a) (hyb : T.Adj y b) :
    NoCommonPower (M x).fibreVal (g * (M y).fibreVal * g⁻¹) := by
  have hu : ∀ z, T.Adj x z → χ (M x).fibreVal = 1 ∧ (M x).fibreVal • x = x ∧
      (M x).fibreVal • z = z := fun z hz => (M x).fibreVal_facts (hstd x) hz
  have hu' : ∀ z, T.Adj y z → χ (M y).fibreVal = 1 ∧ (M y).fibreVal • y = y ∧
      (M y).fibreVal • z = z := fun z hz => (M y).fibreVal_facts (hstd y) hz
  obtain ⟨n, hn, j, ej⟩ := exists_pow_eq_fibre h hxy.1 hxa (hu a hxa).1 (hu a hxa).2.1
    fun z hz => (hu z hz).2.2
  obtain ⟨n', hn', j', ej'⟩ := exists_pow_eq_fibre h hxy.2.1 (h.preservesAdj g hyb)
    (u := g * (M y).fibreVal * g⁻¹)
    (by rw [map_mul, map_mul, map_inv, (hu' b hyb).1, mul_one, mul_inv_cancel])
    (by rw [mul_smul, mul_smul, inv_smul_smul, (hu' b hyb).2.1]) fun z hz => by
      have hz' : T.Adj y (g⁻¹ • z) := by
        have := h.preservesAdj g⁻¹ hz
        rwa [inv_smul_smul] at this
      rw [mul_smul, mul_smul, (hu' _ hz').2.2, smul_inv_smul]
  intro m k hmk
  set u := (M x).fibreVal
  set u' := g * (M y).fibreVal * g⁻¹
  have e : fibre x ^ (j * (m * n')) = fibre (g • y) ^ (j' * (k * n)) := by
    rw [zpow_mul, ← ej, zpow_mul (fibre (g • y)), ← ej', ← zpow_natCast u, ← zpow_natCast u',
      ← zpow_mul, ← zpow_mul, show (n : ℤ) * (m * n') = m * (n * n') by ring,
      show (n' : ℤ) * (k * n) = k * (n * n') by ring, zpow_mul u, hmk, ← zpow_mul]
  have h1 := h.fibre_ne hxy _ _ e
  rw [zpow_mul, ← ej, ← zpow_natCast u, ← zpow_mul,
    show (n : ℤ) * (m * n') = m * (n * n' : ℕ) by push_cast; ring, zpow_mul, zpow_natCast] at h1
  exact h.torsionFree _ (zpow_mem (show u ∈ χ.ker from (hu a hxa).1) m) _ (Nat.mul_pos hn hn') h1

/-- **Models of the vertices of a rigid splitting are standard models**, when a small one has one
glued end, and at it is of Klein type or has an outside element that acts on the translations as
an element of the end. -/
theorem hasStandardModels_of_isRigidSplitting
    (hends : ∀ x ∈ small, ∃ e, (M x).vertex.ends = [e] ∧ e ∈ (M x).glued)
    (hklein : ∀ x ∈ small, x ∈ klein → ∀ e ∈ (M x).vertex.ends,
      ∀ g, g ∉ ((M x).vertex.mark e).range → ∀ a b,
        g * coordVal ((M x).vertex.mark e) (a, b) * g⁻¹ = coordVal ((M x).vertex.mark e) (-a, b))
    (hkind : ∀ x ∈ small, ∀ e ∈ (M x).glued,
      (x ∈ klein ∧ ((M x).vertex.mark e).isLeft = true) ∨
        ∃ k, k ∉ ((M x).vertex.mark e).range ∧ ∃ c ∈ ((M x).vertex.mark e).range,
          ∀ z ∈ ((M x).vertex.mark e).range, (M x).vertex.parity z = 1 →
            k * z * k⁻¹ = c * z * c⁻¹) :
    HasStandardModels M small klein where
  standard := hstd
  smul_mem g x hx := (h.smul_mem_small_iff g).2 hx
  small_end x hx := by
    obtain ⟨e, he, heg⟩ := hends x hx
    exact ⟨e, he, heg, h.notMem_of_adj hx ((M x).adj e heg)⟩
  klein_conj := hklein
  fibre_ne x y g hx hy hxy := by
    have hgy : g • y ∉ small := fun hc => hy ((h.smul_mem_small_iff g).1 hc)
    refine noCommonPower_fibreVal h hstd ⟨hx, hgy, Or.inl hxy⟩ hxy (b := g⁻¹ • x) ?_
    have := h.preservesAdj g⁻¹ hxy.symm
    rwa [inv_smul_smul] at this
  fibre_ne_small x s g hx hs hxs hne := by
    have hgs : g • s ∈ small := (h.smul_mem_small_iff g).2 hs
    -- outside elements of the small vertex move the fibre to an independent one
    have key : ∀ k : O, k • g • s = g • s → k • x ≠ x →
        NoCommonPower (M x).fibreVal (k * (M x).fibreVal * k⁻¹) := fun k hk hkx => by
      refine noCommonPower_fibreVal h hstd ⟨hx, fun hc => hx ((h.smul_mem_small_iff k).1 hc),
        Or.inr ⟨Ne.symm hkx, g • s, hgs, hxs.symm, ?_⟩⟩ hxs hxs
      have := h.preservesAdj k hxs
      rw [hk] at this
      exact this.symm
    obtain ⟨e, he, heg⟩ := hends s hs
    set N := M s
    have honly : ∀ e' ∈ (M s).glued, e' = e := fun e' he' =>
      List.mem_singleton.1 (he ▸ (M s).glued_subset e' he')
    rcases hkind s hs e heg with hk | ⟨k, hk, c, hc, hconj⟩
    · exact ⟨hk.1, fun e' he' => honly e' he' ▸ hk.2, key⟩
    exfalso
    -- carry the edge to the edge of the model
    obtain ⟨e', he', a, ha⟩ := N.orbit_cover (g⁻¹ • x) (by
      have := h.preservesAdj g⁻¹ hxs.symm
      rwa [inv_smul_smul] at this)
    obtain rfl := honly e' he'
    set w := g * (N.equiv a : O) with hw
    have hws : w • s = g • s := by rw [hw, mul_smul, mem_stabilizer_iff.1 (N.equiv a).2]
    have hwe : w • N.edge e' = x := by rw [hw, mul_smul, ha, smul_inv_smul]
    obtain ⟨ht1, htx, hts⟩ := (M x).fibreVal_facts (hstd x) hxs
    set t := (M x).fibreVal with ht
    have ht's : (w⁻¹ * t * w) • s = s := by rw [mul_smul, mul_smul, hws, hts, inv_smul_eq_iff, hws]
    obtain ⟨z, hz⟩ := N.equiv.surjective ⟨_, mem_stabilizer_iff.2 ht's⟩
    have hzv : (N.equiv z : O) = w⁻¹ * t * w := congrArg Subtype.val hz
    have hzr : z ∈ (N.vertex.mark e').range :=
      (N.range_iff e' he' z).2 (by rw [hzv, mul_smul, mul_smul, hwe, htx, inv_smul_eq_iff, hwe])
    have hz1 : N.vertex.parity z = 1 := by
      rw [N.parity_eq, hzv, map_mul, map_mul, map_inv, ht1, mul_one, inv_mul_cancel]
    have hcv := congrArg (fun b => (N.equiv b : O)) (hconj z hzr hz1)
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, hzv] at hcv
    -- the element of the end fixes the rigid vertex, so it keeps or inverts the fibre
    set K := w * (N.equiv k : O) * w⁻¹ with hK
    set Cw := w * (N.equiv c : O) * w⁻¹ with hCw
    have hCx : Cw • x = x := by
      rw [hCw, mul_smul, mul_smul, inv_smul_eq_iff.2 hwe.symm, (N.range_iff e' he' c).1 hc, hwe]
    have hKs : K • g • s = g • s := by
      rw [hK, mul_smul, mul_smul, inv_smul_eq_iff.2 hws.symm,
        mem_stabilizer_iff.1 (N.equiv k).2, hws]
    have hKx : K • x ≠ x := fun hfix => hk ((N.range_iff e' he' k).2 (by
      rw [hK, mul_smul, mul_smul, inv_smul_eq_iff.2 hwe.symm] at hfix
      exact MulAction.injective w (hfix.trans hwe.symm)))
    have hKt : K * t * K⁻¹ = Cw * t * Cw⁻¹ := by
      calc K * t * K⁻¹ = w * ((N.equiv k : O) * (w⁻¹ * t * w) * (N.equiv k : O)⁻¹) * w⁻¹ := by
            rw [hK]; group
        _ = _ := by rw [hcv, hCw]; group
    obtain ⟨d, hd⟩ := (M x).equiv.surjective ⟨Cw, mem_stabilizer_iff.2 hCx⟩
    have hpm : K * t * K⁻¹ = t ∨ K * t * K⁻¹ = t⁻¹ := by
      have hdv : ((M x).equiv d : O) = Cw := congrArg Subtype.val hd
      rw [hKt, ← hdv, ht, VertexModel.fibreVal, ← Subgroup.coe_inv, ← map_inv,
        ← Subgroup.coe_mul, ← map_mul, ← Subgroup.coe_mul, ← map_mul, ← Subgroup.coe_inv,
        ← map_inv]
      exact ((hstd x).fibre_conj d).imp (fun e => congrArg (fun b => ((M x).equiv b : O)) e)
        fun e => congrArg (fun b => ((M x).equiv b : O)) e
    have ht0 : t = 1 := by
      rcases hpm with hp | hp
      · simpa using key K hKs hKx 1 1 (by rw [hp])
      · simpa using key K hKs hKx 1 (-1) (by rw [hp]; simp)
    exact hne ht0

end LowDimensionalTopology.Refuter
