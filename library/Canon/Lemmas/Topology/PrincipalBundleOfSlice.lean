import Canon.Topology.PrincipalBundle
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Orbit maps that are principal bundles

A continuous action of a topological group `G` on a space `P` that admits, around every point,
an open invariant set with a continuous equivariant map to `G` has a principal `G`-bundle as
orbit map `P → P / G`: such an equivariant map `c` gives the local trivialisation
`p ↦ ([p], c p)`.
-/

open Set Topology

namespace IsPrincipalBundle

variable {G P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]

/-- The local trivialisation `p ↦ ([p], c p)` of the orbit map of a continuous action over the
image of an open invariant set `U`, for a continuous map `c : U → G` that is equivariant for
the left translations of `G`. -/
noncomputable def trivializationOfEquivariant {U : Set P} (hU : IsOpen U)
    (hinv : ∀ g : G, ∀ q ∈ U, g • q ∈ U) {c : P → G} (hc : ContinuousOn c U)
    (hequiv : ∀ g : G, ∀ q ∈ U, c (g • q) = g * c q) :
    Bundle.Trivialization G (Quotient.mk (MulAction.orbitRel G P)) :=
  let π : P → Quotient (MulAction.orbitRel G P) := Quotient.mk _
  let s₀ : P → P := fun p => (c p)⁻¹ • p
  let s : Quotient (MulAction.orbitRel G P) → P := fun b => s₀ b.out
  have hs₀ : ∀ g : G, ∀ q ∈ U, s₀ (g • q) = s₀ q := fun g q hq => by
    simp only [s₀, hequiv g q hq, mul_inv_rev, mul_smul, inv_smul_smul]
  have hout : ∀ q : P, ∃ g : G, (π q).out = g • q := fun q => by
    have h : MulAction.orbitRel G P (π q).out q := Quotient.exact (Quotient.out_eq (π q))
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 h
    exact ⟨g, hg.symm⟩
  have hs : ∀ q ∈ U, s (π q) = s₀ q := fun q hq => by
    obtain ⟨g, hg⟩ := hout q
    simp only [s, hg, hs₀ g q hq]
  have hπ : ∀ (g : G) (q : P), π (g • q) = π q := fun g q =>
    Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
  have hpre : π ⁻¹' (π '' U) = U := by
    ext p
    constructor
    · rintro ⟨q, hq, hqp⟩
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hqp)
      have hg' : g • p = q := hg
      have := hinv g⁻¹ q hq
      rwa [← hg', inv_smul_smul] at this
    · exact fun hp => ⟨p, hp, rfl⟩
  have hopen : IsOpen (π '' U) := isOpenMap_quotient_mk'_mul U hU
  have hs₀c : ContinuousOn s₀ U := hc.inv.smul continuousOn_id
  have hsc : ContinuousOn s (π '' U) := by
    have hq : IsQuotientMap π := isQuotientMap_quotient_mk'
    rw [hq.continuousOn_isOpen_iff hopen, hpre]
    exact hs₀c.congr fun q hq => hs q hq
  have hcs : ∀ q ∈ U, c (s₀ q) = 1 := fun q hq => by
    simp only [s₀, hequiv _ q hq, inv_mul_cancel]
  { toFun := fun p => (π p, c p)
    invFun := fun bh => bh.2 • s bh.1
    source := U
    target := (π '' U) ×ˢ univ
    map_source' := fun p hp => ⟨⟨p, hp, rfl⟩, mem_univ _⟩
    map_target' := by
      rintro ⟨b, h⟩ ⟨⟨q, hq, rfl⟩, -⟩
      change h • s (π q) ∈ U
      rw [hs q hq]
      exact hinv _ _ (hinv _ _ hq)
    left_inv' := fun p hp => by
      change c p • s (π p) = p
      rw [hs p hp]
      exact smul_inv_smul _ _
    right_inv' := by
      rintro ⟨b, h⟩ ⟨⟨q, hq, rfl⟩, -⟩
      change (π (h • s (π q)), c (h • s (π q))) = (π q, h)
      rw [hs q hq, hπ, hequiv h _ (hinv _ _ hq), hcs q hq, mul_one]
      exact Prod.ext (hπ _ q) rfl
    open_source := hU
    open_target := hopen.prod isOpen_univ
    continuousOn_toFun := (continuous_quotient_mk'.continuousOn).prodMk hc
    continuousOn_invFun :=
      continuousOn_snd.smul (hsc.comp continuousOn_fst fun bh hbh => hbh.1)
    baseSet := π '' U
    open_baseSet := hopen
    source_eq := hpre.symm
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }

/-- The orbit map of a continuous action of a topological group is a principal bundle when
every point lies in an open invariant set carrying a continuous map to the group that is
equivariant for the left translations. -/
theorem of_equivariant_charts
    (h : ∀ p : P, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ (∀ g : G, ∀ q ∈ U, g • q ∈ U) ∧
      ∃ c : P → G, ContinuousOn c U ∧ ∀ g : G, ∀ q ∈ U, c (g • q) = g * c q) :
    IsPrincipalBundle G (Quotient.mk (MulAction.orbitRel G P)) := by
  refine of_leftChart fun b => ?_
  induction b using Quotient.inductionOn with
  | _ p =>
    obtain ⟨U, hU, hp, hinv, c, hc, hequiv⟩ := h p
    refine ⟨trivializationOfEquivariant hU hinv hc hequiv, ⟨p, hp, rfl⟩, fun q hq g => ?_⟩
    have hq' : q ∈ U := hq
    refine ⟨hinv g q hq', ?_⟩
    change (Quotient.mk (MulAction.orbitRel G P) (g • q), c (g • q)) =
      (Quotient.mk (MulAction.orbitRel G P) q, g * c q)
    rw [hequiv g q hq']
    exact Prod.ext (Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)) rfl

end IsPrincipalBundle
