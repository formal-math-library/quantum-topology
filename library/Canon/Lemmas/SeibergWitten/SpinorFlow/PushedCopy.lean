/-
Sections that follow surfaces have no zeros on a copy of a surface outside the common points.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.CompactImage
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Sections on a copy of a surface

## Main results

* `EmbeddedContact.IsPushed.eventually_eq`: near the punctures a copy is known.
* `SeibergWitten.SpinorFlow.Follows.exists_forall_ne_zero`: sections that follow surfaces have no
  zeros near the ends of the line away from the orbits there.
* `SeibergWitten.SpinorFlow.Follows.eventually_ne_zero_of_isPushed`: sections that follow surfaces
  have no zeros on a copy of another one, outside the common points.
-/

open EmbeddedContact Filter Manifold Manifold3 Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {ψ : (y : Y) → TangentSpace (𝓡 3) y}
  {w : Parametrisation Y} {g : w.Domain → ℝ × Y} {P : Y → Y}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Near the punctures a copy is known. -/
theorem EmbeddedContact.IsPushed.eventually_eq [T2Space w.Domain] (hg : IsPushed w P g)
    {p : w.Domain} (hp : p ∈ w.punctures) :
    ∀ᶠ z in 𝓝[≠] p, z ∈ w.interior ∧ g z = ((w.map z).1, P (w.map z).2) := by
  obtain ⟨-, C, H, hC, hCw, -, h1, h2⟩ := hg
  filter_upwards [nhdsNE_le_cofinite p w.punctures.finite_toSet.compl_mem_cofinite,
    nhdsWithin_le_nhds (hC.isClosed.isOpen_compl.mem_nhds fun h => hCw h hp)] with z hz hzC
  exact ⟨hz, (h1 z hz).2.symm.trans (h2 1 ⟨zero_le_one, le_rfl⟩ z ⟨hz, hzC⟩)⟩

namespace SeibergWitten.SpinorFlow

variable {v n : Y → Fin 3 → ℝ} {K : Type*} [Finite K] {u : K → Parametrisation Y} {N : Type*}
  {l : Filter N} {a : N → ℝ × Y → ℍ[ℝ]}

/-- **Near the ends of the line** sections that follow surfaces have no zeros away from the orbits
at the ends. -/
theorem Follows.exists_forall_ne_zero [T2Space Y] (hα : IsContactForm o α) {d : K → ℕ}
    (ha : Follows α v n d u l a) (hu : ∀ k, IsFramedSurface α ψ (u k)) {𝒞 : Set (Set Y)}
    (hue : ∀ k, ∀ p ∈ (u k).punctures, ∃ σ, ∃ C ∈ 𝒞, ∃ m, (u k).IsEnd α p σ C m) {Q : Set Y}
    (hQ : IsCompact Q) (hQ𝒞 : ∀ C ∈ 𝒞, Disjoint Q C) :
    ∃ R : ℝ, ∀ᶠ j in l, ∀ s : ℝ, R ≤ |s| → ∀ y ∈ Q, a j (s, y) ≠ 0 := by
  have h1 : ({⊤, ⊥} : Set EReal) ×ˢ Q ⊆ (compactImage u)ᶜ := fun x hx hxu => by
    rcases exists_of_mem_compactImage hα hu hue hxu with ⟨k, z, -, h⟩ | ⟨-, C, hC, h⟩
    · rw [← h] at hx
      exact hx.1.elim (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
    · exact disjoint_left.1 (hQ𝒞 C hC) hx.2 h
  obtain ⟨U, V, hU, -, hUI, hQV, hUV⟩ := generalized_tube_lemma (toFinite _).isCompact hQ
    isClosed_closure.isOpen_compl h1
  obtain ⟨R, hR⟩ := EReal.mem_nhds_top_iff.1 (hU.mem_nhds (hUI (.inl rfl)))
  obtain ⟨R', hR'⟩ := EReal.mem_nhds_bot_iff.1 (hU.mem_nhds (hUI (.inr rfl)))
  let r : ℝ := max R (-R') + 1
  have hr : R < r ∧ -r < R' := by
    constructor <;> linarith [le_max_left R (-R'), le_max_right R (-R')]
  let F : Set (EReal × Y) := (Ici (r : EReal) ∪ Iic ((-r : ℝ) : EReal)) ×ˢ Q
  have hF : IsClosed F := (isClosed_Ici.union isClosed_Iic).prod hQ.isClosed
  refine ⟨r, (ha.eventually_ne_zero Fᶜ (hF.isOpen_compl.mem_nhdsSet.2 fun x hx hxF =>
    hUV ⟨?_, hQV hxF.2⟩ hx)).mono fun j hj s hs y hy => hj (s, y) fun h => h ⟨?_, hy⟩⟩
  · exact hxF.1.elim (fun h => hR ((EReal.coe_lt_coe_iff.2 hr.1).trans_le h))
      fun h => hR' (lt_of_le_of_lt h (EReal.coe_lt_coe_iff.2 hr.2))
  · rcases le_abs.1 hs with h | h
    · exact .inl (EReal.coe_le_coe_iff.2 h)
    · exact .inr (EReal.coe_le_coe_iff.2 (le_neg.2 h))

/-- **Outside the common points** sections that follow surfaces have no zeros on a copy of another
surface. -/
theorem Follows.eventually_ne_zero_of_isPushed [T2Space Y] (hα : IsContactForm o α) {d : K → ℕ}
    (ha : Follows α v n d u l a) (hu : ∀ k, IsFramedSurface α ψ (u k)) {𝒞 : Set (Set Y)}
    (hue : ∀ k, ∀ p ∈ (u k).punctures, ∃ σ, ∃ C ∈ 𝒞, ∃ m, (u k).IsEnd α p σ C m)
    (hw : IsFramedSurface α ψ w)
    (hwe : ∀ p ∈ w.punctures, ∃ σ, ∃ C ∈ 𝒞, ∃ m, w.IsEnd α p σ C m) (hP : Continuous P)
    (hP𝒞 : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, ∀ y ∈ C', P y ∉ C) (hg : IsPushed w P g) {S : Set w.Domain}
    (hS : S ⊆ w.interior) (hSf : ∀ z ∈ closure S, z ∈ w.interior → fibre u (g z) = ∅) :
    ∀ᶠ j in l, ∀ z ∈ S, a j (g z) ≠ 0 := by
  let i : ℝ × Y → EReal × Y := Prod.map Real.toEReal id
  have h1 : (closure (i '' (g '' S)))ᶜ ∈ 𝓝ˢ (compactImage u) := by
    refine isClosed_closure.isOpen_compl.mem_nhdsSet.2 fun x hx hxS => ?_
    obtain ⟨-, _, ht2, -, -⟩ := id hw
    choose! σ C hC m hm using hwe
    have h2 := exists_of_mem_closure_image (u := { w with map := g }) (C := fun p => P '' C p)
      hg.1.continuousOn (fun p hp => ?_) hS hxS
    · rcases h2 with ⟨z, hz, hzw, h2⟩ | ⟨h2, p, hp, y, hy, hyx⟩
      · rcases exists_of_mem_compactImage hα hu hue hx with ⟨k, z', hz', h3⟩ | h3
        · have h4 : (u k).map z' = g z :=
            (EReal.coe_injective.prodMap Function.injective_id) (h3.trans h2.symm)
          have h5 : (⟨k, z'⟩ : Σ k, (u k).Domain) ∈ fibre u (g z) := ⟨hz', h4⟩
          rw [hSf z hz hzw] at h5
          exact h5
        · rw [← h2] at h3
          exact h3.1.elim (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
      · rcases exists_of_mem_compactImage hα hu hue hx with ⟨k, z', hz', h3⟩ | h3
        · rw [← h3] at h2
          exact h2.elim (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
        · obtain ⟨-, C', hC', hxC'⟩ := h3
          exact hP𝒞 C' hC' _ (hC p hp) y hy (hyx ▸ hxC')
    · have h3 := (hm p hp).tendsToEnd hα
      obtain ⟨-, γ, T, c, hγ, h4, -⟩ := hm p hp
      refine ⟨(h4 ▸ isCompact_of_mem_reebOrbits hα ⟨γ, T, hγ, rfl⟩).image hP, σ p, fun R => ?_,
        fun {U} hU => ?_⟩
      · filter_upwards [h3.height R, hg.eventually_eq hp] with z h5 h6 t ht
        exact h6.2.symm ▸ h5 t ht
      · have h5 : P ⁻¹' U ∈ 𝓝ˢ (C p) := mem_nhdsSet_iff_forall.2 fun y hy =>
          hP.continuousAt.preimage_mem_nhds (mem_nhdsSet_iff_forall.1 hU _ ⟨y, hy, rfl⟩)
        filter_upwards [h3.near h5, hg.eventually_eq hp] with z h5 h6 t ht
        exact h6.2.symm ▸ h5 t ht
  filter_upwards [ha.eventually_ne_zero _ h1] with j hj z hz
  exact hj (g z) fun h => h (subset_closure ⟨g z, mem_image_of_mem g hz, rfl⟩)

end SeibergWitten.SpinorFlow
