/-
The facets, the local finiteness and the symmetry of the cells of a system of null sites.
-/
import Canon.Lemmas.SpineCalculus.EpsteinPenner.SupportingForms

/-!
# Facets and local finiteness of the cells of null sites

A facet of a cell, cut out by a linear form that is nonnegative on the cell and vanishes on three
of its sites, is a facet of exactly one further cell, on the other side. Only finitely many cells
meet a compact part of the open cone.

## Main results

* `SpineCalculus.EpsteinPenner.IsVertex.exists_neighbour`, `eq_of_facet`: the neighbour at a facet.
* `SpineCalculus.EpsteinPenner.IsVertex.exists_separating`: two cells with three common sites lie
  on opposite sides of a hyperplane through them.
* `SpineCalculus.EpsteinPenner.finite_isVertex_meeting`: local finiteness.
-/

noncomputable section

open Filter Set Hyperbolic Hyperbolic.SiteCells
open scoped Topology Pointwise

namespace SpineCalculus.EpsteinPenner

variable {ι : Type*} {S : Sites ι}

/-- A linear form that vanishes at two sites is not that of a vector of the closed cone. -/
theorem notMem_causal_of_value_eq_zero {d : Space} (hd : d ≠ 0) {a b : ι} (hab : a ≠ b)
    (ha : S.value a d = 0) (hb : S.value b d = 0) : d ∉ causal := fun hc => by
  have e : ∀ {c}, S.value c d = 0 → ∃ r : ℝ, r • d = S.site c := fun {c} h =>
    exists_smul_eq_of_polar_eq_zero (S.site_mem c) hc hd ((polar_comm _ _).trans h)
  obtain ⟨r, hr⟩ := e ha
  obtain ⟨r', hr'⟩ := e hb
  have hr0 : r ≠ 0 := fun h => S.site_ne a (by rw [← hr, h, zero_smul])
  have hq : quad d = 0 := quad_eq_zero_of_mem_causal hc fun hf => by
    have := polar_pos hf (S.site_mem a) (S.site_ne a)
    rw [polar_comm] at this
    exact this.ne' ha
  have := S.polar_lt hab
  rw [← hr, ← hr', map_smul, map_smul, map_smul, LinearMap.smul_apply, polar_self, hq] at this
  simp at this

variable (hnull : ∀ a, quad (S.site a) = 0)

include hnull in
/-- **Every facet of a cell has a cell on its other side.** -/
theorem IsVertex.exists_neighbour {x d : Space} (hx : IsVertex S x) (hd : d ≠ 0)
    (hpos : ∀ a ∈ contact S x, 0 ≤ S.value a d)
    (hthree : 3 ≤ {a ∈ contact S x | S.value a d = 0}.ncard) :
    ∃ t : ℝ, 0 < t ∧ IsVertex S (x + t • d) ∧
      (∀ a ∈ contact S (x + t • d), S.value a d ≤ 0) ∧
      contact S x ∩ contact S (x + t • d) = {a ∈ contact S x | S.value a d = 0} := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    (Set.two_lt_ncard_iff (hx.1.finite_contact.subset (sep_subset _ _))).1 hthree
  obtain ⟨t, ht, hsup, e, he, hneg⟩ := hx.1.exists_new_contact
    (notMem_causal_of_value_eq_zero hd hab ha.2 hb.2) hpos
  have hF : {u ∈ contact S x | S.value u d = 0} ⊆ contact S (x + t • d) := fun u hu => by
    rw [mem_contact, map_add, map_smul, hu.2, smul_zero, add_zero]
    exact hu.1
  refine ⟨t, ht, ⟨hsup, ?_⟩, fun u hu => ?_, ?_⟩
  · by_contra htop
    set W := Submodule.span ℝ (S.site '' contact S (x + t • d))
    have hker : LinearMap.ker (polar d) ≤ W := by
      rw [← span_eq_ker hd hnull (fun u hu => hu.2) ha hb hc hab hac hbc]
      exact Submodule.span_mono (image_mono hF)
    have hlt : LinearMap.ker (polar d) < W := by
      refine lt_of_le_of_ne hker fun h => hneg.ne ?_
      have : S.site e ∈ LinearMap.ker (polar d) := h ▸ Submodule.subset_span ⟨e, he, rfl⟩
      rw [Hyperbolic.SiteCells.Sites.value, polar_comm]
      exact LinearMap.mem_ker.1 this
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := LinearMap.finrank_range_add_finrank_ker (polar d)
    have h3 : Module.finrank ℝ (LinearMap.range (polar d)) ≤ 1 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_self ℝ)
    have h4 := Submodule.finrank_lt htop
    omega
  · have h := hx.1 u
    rw [mem_contact, map_add, map_smul, smul_eq_mul] at hu
    nlinarith
  · refine Subset.antisymm (fun u hu => ⟨hu.1, ?_⟩) fun u hu => ⟨hu.1, hF hu⟩
    have h := hu.2
    rw [mem_contact, map_add, map_smul, mem_contact.1 hu.1, smul_eq_mul] at h
    nlinarith

/-- The supporting vectors with the same three sites on a hyperplane lie on one line. -/
theorem exists_eq_add_smul {x x' d : Space} (hd : d ≠ 0) (hnull : ∀ a, quad (S.site a) = 0)
    {F : Set ι} (hF : F ⊆ contact S x ∩ contact S x') (hFd : ∀ a ∈ F, S.value a d = 0) {a b c : ι}
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ t : ℝ, x' = x + t • d := by
  have hle : LinearMap.ker (polar d) ≤ LinearMap.ker (polar (x' - x)) := by
    rw [← span_eq_ker hd hnull hFd ha hb hc hab hac hbc]
    refine Submodule.span_le.2 ?_
    rintro z ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, polar_comm, map_sub]
    exact sub_eq_zero.2 ((mem_contact.1 (hF hu).2).trans (mem_contact.1 (hF hu).1).symm)
  obtain ⟨z, hz⟩ : ∃ z, polar d z ≠ 0 := by
    by_contra! h
    exact hd (eq_zero_of_forall_polar_eq_zero h)
  refine ⟨polar (x' - x) z / polar d z, eq_add_of_sub_eq' (sub_eq_zero.1
    (eq_zero_of_forall_polar_eq_zero fun y => ?_))⟩
  have hy : y - (polar d y / polar d z) • z ∈ LinearMap.ker (polar d) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hz, sub_self]
  have := LinearMap.mem_ker.1 (hle hy)
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, this]
  field_simp
  ring

include hnull in
/-- **A facet has one cell on the other side.** -/
theorem IsVertex.eq_of_facet {x y d : Space} (hx : IsVertex S x) (hy : IsVertex S y) (hd : d ≠ 0)
    (hpos : ∀ a ∈ contact S x, 0 ≤ S.value a d)
    (hthree : 3 ≤ {a ∈ contact S x | S.value a d = 0}.ncard) {t : ℝ}
    (hxt : IsVertex S (x + t • d)) (ht : 0 < t)
    (hsub : {a ∈ contact S x | S.value a d = 0} ⊆ contact S y) (hne : y ≠ x) :
    y = x + t • d := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    (Set.two_lt_ncard_iff (hx.1.finite_contact.subset (sep_subset _ _))).1 hthree
  obtain ⟨s, rfl⟩ := exists_eq_add_smul hd hnull (fun u hu => ⟨hu.1, hsub hu⟩) (fun u hu => hu.2)
    ha hb hc hab hac hbc
  -- a vertex has a site in contact at which the direction is not zero
  have hsite : ∀ z, IsVertex S z → ∃ e ∈ contact S z, S.value e d ≠ 0 := fun z hz => by
    by_contra! h
    refine hd (eq_zero_of_forall_polar_eq_zero fun w => LinearMap.mem_ker.1 ?_)
    refine Submodule.span_le.2 ?_ (hz.2.symm ▸ Submodule.mem_top : w ∈ Submodule.span ℝ _)
    rintro _ ⟨e, he, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, polar_comm]
    exact h e he
  have key : ∀ r u : ℝ, IsVertex S (x + r • d) → IsSupport S (x + u • d) →
      ∀ e ∈ contact S (x + r • d), 0 ≤ (u - r) * S.value e d := fun r u _ hu e he => by
    have h1 := hu e
    rw [mem_contact, map_add, map_smul, smul_eq_mul] at he
    rw [map_add, map_smul, smul_eq_mul] at h1
    linarith
  have hx0 : IsVertex S (x + (0 : ℝ) • d) := by rwa [zero_smul, add_zero]
  have hs0 : 0 ≤ s := by
    obtain ⟨e, he, hed⟩ := hsite x hx
    have := key 0 s hx0 hy.1 e (by rwa [zero_smul, add_zero])
    nlinarith [lt_of_le_of_ne (hpos e he) (Ne.symm hed)]
  have hs : 0 < s := hs0.lt_of_ne fun h => hne (by rw [← h, zero_smul, add_zero])
  obtain ⟨e, he, hed⟩ := hsite _ hy
  obtain ⟨e', he', hed'⟩ := hsite _ hxt
  have h1 := key s 0 hy hx0.1 e he
  have h2 := key s t hy hxt.1 e he
  have h3 := key t 0 hxt hx0.1 e' he'
  have h4 := key t s hxt hy.1 e' he'
  have h5 : S.value e d < 0 := lt_of_le_of_ne (by nlinarith) hed
  have h6 : S.value e' d < 0 := lt_of_le_of_ne (by nlinarith) hed'
  rw [show s = t by nlinarith]

/-- **Two cells with three common sites are separated by a hyperplane through them.** -/
theorem IsVertex.exists_separating {x x' : Space} (hx : IsVertex S x) (hx' : IsVertex S x')
    (hne : x ≠ x') :
    x' - x ≠ 0 ∧ (∀ a ∈ contact S x, 0 ≤ S.value a (x' - x)) ∧
      (∀ a ∈ contact S x', S.value a (x' - x) ≤ 0) ∧
      {a ∈ contact S x | S.value a (x' - x) = 0} = contact S x ∩ contact S x' := by
  refine ⟨sub_ne_zero.2 hne.symm, fun a ha => ?_, fun a ha => ?_, Set.ext fun a => ?_⟩
  · rw [map_sub, mem_contact.1 ha, sub_nonneg]
    exact hx'.1 a
  · rw [map_sub, mem_contact.1 ha, sub_nonpos]
    exact hx.1 a
  · refine and_congr_right fun ha => ?_
    rw [map_sub, mem_contact.1 ha, sub_eq_zero, mem_contact]

/-- The value at a point of the cone over a cell is the least value of the supporting vectors. -/
theorem IsSupport.polar_le_of_combination {x x' : Space} (hx' : IsSupport S x') (s : Finset ι)
    (hs : ∀ a ∈ s, a ∈ contact S x) (c : ι → ℝ) (hc : ∀ a ∈ s, 0 ≤ c a) :
    polar x (∑ a ∈ s, c a • S.site a) ≤ polar x' (∑ a ∈ s, c a • S.site a) :=
  (polar_eq_sum s hs c).le.trans (hx'.sum_le_polar s hc)

/-- **Only finitely many cells meet a compact set of the open cone.** -/
theorem finite_isVertex_meeting {D : Set Space} (hD : IsCompact D) (hDf : D ⊆ future) :
    {x | IsVertex S x ∧ ∃ (s : Finset ι) (c : ι → ℝ), (∀ a ∈ s, a ∈ contact S x) ∧
      (∀ a ∈ s, 0 ≤ c a) ∧ ∑ a ∈ s, c a • S.site a ∈ D}.Finite := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  obtain ⟨m, hm, hmle⟩ := exists_le_value (S := S) (hDf hy₀)
  set x₀ := m⁻¹ • y₀
  have hx₀ : IsSupport S x₀ := fun a => by
    simp only [x₀, map_smul, smul_eq_mul]
    rw [le_inv_mul_iff₀ hm, mul_one]
    exact hmle a
  obtain ⟨M, hM⟩ := hD.exists_bound_of_continuousOn (continuous_polar x₀).continuousOn
  let u : Space := (1, 1, 0)
  have hu : u ∈ future := ⟨one_pos, by simp [u, quad]⟩
  -- a fixed multiple of `u` below all points of `D`
  obtain ⟨δ, hδ, hδD⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ D, y - δ • u ∈ causal := by
    have hopen : IsOpen {p : ℝ × Space | p.2 - p.1 • u ∈ future} :=
      isOpen_future.preimage (by fun_prop)
    obtain ⟨U, V, hU, -, h0, hDV, hUV⟩ := generalized_tube_lemma isCompact_singleton hD hopen
      (fun p hp => by
        obtain ⟨h1, h2⟩ := hp
        rw [mem_singleton_iff] at h1
        show p.2 - p.1 • u ∈ future
        rw [h1, zero_smul, sub_zero]
        exact hDf h2)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 (h0 rfl)
    refine ⟨ε / 2, half_pos hε, fun y hy =>
      future_subset_causal (@hUV (ε / 2, y) ⟨?_, hDV hy⟩)⟩
    exact hball (by rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]; linarith)
  set K := {x | x ∈ causal ∧ polar u x ≤ M / δ} ∩ {x | IsSupport S x}
  have hK : IsCompact K := (isCompact_polar_le hu _).inter_right isClosed_isSupport
  have hfin := S.finite_le K hK (fun x hx => hx.2.mem_future) 1
  refine Set.Finite.of_finite_image (f := contact S) (hfin.finite_subsets.subset ?_)
    fun x hx x' _ h => hx.1.eq_of_contact_subset h.le
  rintro _ ⟨x, ⟨hx, s, c, hs, hc, hy⟩, rfl⟩ a ha
  have hxc := future_subset_causal hx.1.mem_future
  refine ⟨x, ⟨⟨hxc, (le_div_iff₀ hδ).2 ?_⟩, hx.1⟩, (mem_contact.1 ha).le⟩
  have h1 := polar_nonneg hxc (hδD _ hy)
  rw [map_sub, map_smul, smul_eq_mul, polar_comm x u] at h1
  have h2 : polar x₀ (∑ a ∈ s, c a • S.site a) ≤ M := (le_abs_self _).trans (hM _ hy)
  linarith [hx₀.polar_le_of_combination (x := x) s hs c hc]

section Action

variable {G : Type*} [Group G] [MulAction G ι] (ρ : S.Action G)

/-- The supporting vectors are invariant under the group. -/
theorem isSupport_rep (g : G) {x : Space} (hx : IsSupport S x) : IsSupport S (ρ.rep g x) :=
  fun a => by
    rw [← smul_inv_smul g a, ρ.value_rep]
    exact hx _

/-- The contact sets move with the vectors. -/
theorem contact_rep (g : G) (x : Space) : contact S (ρ.rep g x) = g • contact S x := by
  ext a
  rw [mem_smul_set_iff_inv_smul_mem, mem_contact, mem_contact]
  conv_lhs => rw [← smul_inv_smul g a, ρ.value_rep]

/-- The vertices are invariant under the group. -/
theorem isVertex_rep (g : G) {x : Space} (hx : IsVertex S x) : IsVertex S (ρ.rep g x) := by
  refine ⟨isSupport_rep ρ g hx.1, ?_⟩
  rw [contact_rep]
  have e : S.site '' (g • contact S x) = ρ.rep g '' (S.site '' contact S x) := by
    rw [← Set.image_smul, image_image, image_image]
    exact image_congr fun a _ => (ρ.rep_site g a).symm
  rw [e, Submodule.span_image, hx.2, Submodule.map_top, LinearMap.range_eq_top]
  intro z
  refine ⟨ρ.rep g⁻¹ z, ?_⟩
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-- The contact set of a vertex is the set of minimisers. -/
theorem IsVertex.coe_minimisers {x : Space} (hx : IsVertex S x) :
    (S.minimisers x : Set ι) = contact S x := by
  have hne : (contact S x).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    have := hx.2
    rw [h, image_empty, Submodule.span_empty] at this
    exact (bot_ne_top (α := Submodule ℝ Space)) this
  obtain ⟨b, hb⟩ := hne
  ext a
  rw [Finset.mem_coe, S.mem_minimisers hx.1.mem_future]
  refine ⟨fun h => le_antisymm ((h b).trans (mem_contact.1 hb).le) (hx.1 a), fun h t => ?_⟩
  exact (mem_contact.1 h).le.trans (hx.1 t)

/-- A vertex has at least four sites in contact. -/
theorem IsVertex.four_le_card {x : Space} (hx : IsVertex S x) :
    4 ≤ (contact S x).ncard := by
  classical
  have := hx.2
  rw [← hx.1.finite_contact.coe_toFinset, ← Finset.coe_image] at this
  have h := finrank_span_finset_le_card (R := ℝ) (hx.1.finite_contact.toFinset.image S.site)
  rw [Set.finrank, this, finrank_top, finrank_space] at h
  rw [Set.ncard_eq_toFinset_card _ hx.1.finite_contact]
  exact h.trans Finset.card_image_le

include ρ in
/-- **Finitely many cells up to symmetry.** -/
theorem exists_finset_forall_vertex :
    ∃ F : Finset ι, ∀ x, IsVertex S x → ∃ g : G, g • contact S x ⊆ F := by
  classical
  obtain ⟨F, hF⟩ := ρ.exists_finset_forall_exists_smul_subset
  refine ⟨F, fun x hx => ?_⟩
  have h4 := hx.four_le_card
  rw [← hx.coe_minimisers, ncard_coe_finset] at h4
  obtain ⟨g, hg⟩ := hF _ (S.isCell_minimisers hx.1.mem_future) (by omega)
  refine ⟨g, ?_⟩
  rw [← hx.coe_minimisers, ← Finset.coe_smul_finset]
  exact Finset.coe_subset.2 hg

include ρ in
/-- Only the identity maps a cell, or a set of at least two of its sites, to itself. -/
theorem eq_one_of_smul_eq {x : Space} (hx : IsSupport S x) {A : Set ι}
    (hA : A ⊆ contact S x) (htwo : A.Nontrivial) {g : G} (hg : g • A = A) : g = 1 := by
  classical
  have hfin := hx.finite_contact.subset hA
  refine ρ.eq_one_of_smul_eq (A := hfin.toFinset) ?_ ?_
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact (Set.one_lt_ncard hfin).2 htwo
  · exact Finset.coe_injective (by rw [Finset.coe_smul_finset, hfin.coe_toFinset, hg])

end Action

end SpineCalculus.EpsteinPenner
