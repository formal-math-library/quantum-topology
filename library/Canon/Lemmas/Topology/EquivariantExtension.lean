/-
Equivariant extension of continuous maps on a covering space.
-/
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.TietzeExtension

/-!
# Equivariant extension

Let a group act on `X` as the deck group of a covering of a compact Hausdorff space, and let `Y` be
an absolute extensor with an action of a subgroup `H`.  An `H`-equivariant map into `Y` from a
closed invariant subset of `X` extends to an `H`-equivariant map on `X`: finitely many compact sets
and their translates cover `X`, the translates of each one being disjoint, and the map is extended
over one translate for each orbit of `H`.

## Main results

* `IsQuotientCoveringMap.exists_finset_pieces`
* `IsQuotientCoveringMap.exists_isCompact_forall_mem_smul`
* `IsQuotientCoveringMap.exists_equivariant_extension`
* `IsQuotientCoveringMap.exists_extension_of_isClosedEmbedding`
-/

universe u

open Set Topology Pointwise

variable {Γ : Type*} {X : Type u} {N E : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [TopologicalSpace N] {p : X → N}

/-- Finitely many compact sets, each with disjoint and locally finite translates, cover the total
space of a covering of a compact space together with their translates. -/
theorem IsQuotientCoveringMap.exists_finset_pieces [T2Space N] [CompactSpace N]
    [LocallyCompactSpace X] (hp : IsQuotientCoveringMap p Γ) :
    ∃ t : Finset (Set X), (∀ W ∈ t, IsCompact W ∧ (∀ g : Γ, (g • W ∩ W).Nonempty → g = 1) ∧
      LocallyFinite fun g : Γ => g • W) ∧ ∀ x, ∃ W ∈ t, ∃ g : Γ, x ∈ g • W := by
  have := hp.toContinuousConstSMul
  choose U hU hdisj using hp.disjoint
  choose W hW hWU hWc using fun x => local_compact_nhds (interior_mem_nhds.2 (hU x))
  choose σ hσ using hp.surjective
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun y => p '' W (σ y)) fun y => by
    have := hp.isCoveringMap.isOpenMap.image_mem_nhds (hW (σ y))
    rwa [hσ] at this
  classical
  refine ⟨s.image fun y => W (σ y), ?_, fun x => ?_⟩
  · simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro y _
    have hd : ∀ g : Γ, (g • W (σ y) ∩ interior (U (σ y))).Nonempty → g = 1 := fun g hg =>
      hdisj _ g (hg.mono (inter_subset_inter (image_mono ((hWU _).trans interior_subset))
        interior_subset))
    refine ⟨hWc _, fun g hg => hd g (hg.mono (inter_subset_inter_right _ (hWU _))), fun x => ?_⟩
    by_cases hx : p x ∈ p '' W (σ y)
    · obtain ⟨w, hw, hwx⟩ := hx
      obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hwx.symm
      refine ⟨g • interior (U (σ y)), (isOpen_interior.smul g).mem_nhds
        (smul_mem_smul_set (hWU _ hw)), (finite_singleton g).subset fun γ hγ => ?_⟩
      refine (inv_mul_eq_one.1 (hd (g⁻¹ * γ) ?_)).symm
      rwa [← smul_set_nonempty (a := g), smul_set_inter, smul_smul, mul_inv_cancel_left]
    · refine ⟨p ⁻¹' (p '' W (σ y))ᶜ, (((hWc _).image hp.continuous).isClosed.isOpen_compl.preimage
        hp.continuous).mem_nhds hx, finite_empty.subset ?_⟩
      rintro γ ⟨_, ⟨w, hw, rfl⟩, hγ⟩
      exact hγ ⟨w, hw, (hp.map_smul γ).symm⟩
  · obtain ⟨y, hy, w, hw, hwx⟩ := mem_iUnion₂.1 (hs.ge (mem_univ (p x)))
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 hwx.symm
    exact ⟨_, Finset.mem_image_of_mem _ hy, g, w, hw, hg⟩

/-- The translates of a compact set cover the total space of a covering of a compact space. -/
theorem IsQuotientCoveringMap.exists_isCompact_forall_mem_smul [T2Space N] [CompactSpace N]
    [LocallyCompactSpace X] (hp : IsQuotientCoveringMap p Γ) :
    ∃ K : Set X, IsCompact K ∧ ∀ x, ∃ g : Γ, x ∈ g • K := by
  obtain ⟨t, ht, h⟩ := hp.exists_finset_pieces
  refine ⟨⋃ W ∈ t, W, t.isCompact_biUnion fun W hW => (ht W hW).1, fun x => ?_⟩
  obtain ⟨W, hW, g, hg⟩ := h x
  exact ⟨g, smul_set_mono (subset_biUnion_of_mem (u := id) hW) hg⟩

/-- The extension over the translates of one piece. -/
private theorem exists_extension_piece [ContinuousConstSMul Γ X] [NormalSpace X]
    [TopologicalSpace E] [MulAction Γ E] [ContinuousConstSMul Γ E] {W : Set X} (hWc : IsClosed W)
    (hWd : ∀ g : Γ, (g • W ∩ W).Nonempty → g = 1) (hWl : LocallyFinite fun g : Γ => g • W)
    (H : Subgroup Γ) {Z : Set X} {Y : Set E} [TietzeExtension.{u} Y] (hZ : IsClosed Z)
    (hZH : ∀ h ∈ H, ∀ x ∈ Z, h • x ∈ Z) (hYH : ∀ h ∈ H, ∀ y ∈ Y, h • y ∈ Y) {f : X → E}
    (hf : ContinuousOn f Z) (hfY : MapsTo f Z Y) (hfH : ∀ h ∈ H, ∀ x ∈ Z, f (h • x) = h • f x) :
    ∃ g : X → E, ContinuousOn g (Z ∪ ⋃ γ : Γ, γ • W) ∧ MapsTo g (Z ∪ ⋃ γ : Γ, γ • W) Y ∧
      (∀ h ∈ H, ∀ x ∈ Z ∪ ⋃ γ : Γ, γ • W, g (h • x) = h • g x) ∧ EqOn g f Z := by
  classical
  have hWγ : ∀ γ : Γ, IsClosed (γ • W) := fun γ => hWc.smul γ
  -- representatives of the orbits of the subgroup
  let r : Γ → Γ := fun γ => (Quotient.mk (QuotientGroup.rightRel H) γ).out
  have hr : ∀ γ, γ * (r γ)⁻¹ ∈ H := fun γ => QuotientGroup.rightRel_apply.1 (Quotient.mk_out γ)
  have hrh : ∀ h ∈ H, ∀ γ, r (h * γ) = r γ := fun h hh γ =>
    congrArg Quotient.out (Quotient.sound (QuotientGroup.rightRel_apply.2 (by simpa using hh)))
  -- the extensions over the representatives
  have hext : ∀ ρ : Γ, ∃ e : C(X, Y), ∀ x ∈ Z ∩ ρ • W, (e x : E) = f x := fun ρ => by
    obtain ⟨e, he⟩ := ContinuousMap.exists_restrict_eq (hZ.inter (hWγ ρ))
      (⟨fun x => ⟨f x, hfY x.2.1⟩, ((hf.mono inter_subset_left).domRestrict).subtype_mk _⟩ :
        C(↥(Z ∩ ρ • W), Y))
    exact ⟨e, fun x hx => congrArg Subtype.val (DFunLike.congr_fun he ⟨x, hx⟩)⟩
  choose e he using hext
  let k : Γ → X → E := fun γ x => (γ * (r γ)⁻¹) • (e (r γ) ((γ * (r γ)⁻¹)⁻¹ • x) : E)
  have hkc : ∀ γ, Continuous (k γ) := fun γ => by
    have := (e (r γ)).continuous
    fun_prop
  have hkf : ∀ γ, ∀ x ∈ Z ∩ γ • W, k γ x = f x := fun γ x hx => by
    have h1 := inv_mem (hr γ)
    have h2 : (γ * (r γ)⁻¹)⁻¹ • x ∈ Z ∩ r γ • W := ⟨hZH _ h1 x hx.1, by
      obtain ⟨w, hw, rfl⟩ := hx.2
      exact ⟨w, hw, by simp [smul_smul]⟩⟩
    show _ • (e (r γ) _ : E) = _
    rw [he _ _ h2, hfH _ h1 x hx.1, smul_inv_smul]
  have huniq : ∀ {γ γ' : Γ} {x}, x ∈ γ • W → x ∈ γ' • W → γ = γ' := fun {γ γ' x} h h' => by
    have := hWd (γ'⁻¹ * γ) ⟨γ'⁻¹ • x, ?_, ?_⟩
    · exact (inv_mul_eq_one.1 this).symm
    · rw [mul_smul]
      exact smul_mem_smul_set h
    · exact mem_smul_set_iff_inv_smul_mem.1 h'
  let g : X → E := fun x => if x ∈ Z then f x else if h : ∃ γ : Γ, x ∈ γ • W then k h.choose x
    else f x
  have hgZ : EqOn g f Z := fun x hx => if_pos hx
  have hgk : ∀ γ : Γ, EqOn g (k γ) (γ • W) := fun γ x hx => by
    by_cases hxZ : x ∈ Z
    · rw [hgZ hxZ, hkf γ x ⟨hxZ, hx⟩]
    · have h : ∃ γ : Γ, x ∈ γ • W := ⟨γ, hx⟩
      show (if _ then _ else _) = _
      rw [if_neg hxZ, dif_pos h, huniq h.choose_spec hx]
  refine ⟨g, ?_, ?_, ?_, hgZ⟩
  · exact (hf.congr hgZ).union_of_isClosed (hWl.continuousOn_iUnion hWγ fun γ =>
      (hkc γ).continuousOn.congr (hgk γ)) hZ (hWl.isClosed_iUnion hWγ)
  · rintro x (hx | hx)
    · exact hgZ hx ▸ hfY hx
    · obtain ⟨γ, hγ⟩ := mem_iUnion.1 hx
      exact hgk γ hγ ▸ hYH _ (hr γ) _ (e _ _).2
  · rintro h hh x (hx | hx)
    · rw [hgZ hx, hgZ (hZH h hh x hx), hfH h hh x hx]
    · obtain ⟨γ, hγ⟩ := mem_iUnion.1 hx
      have hγ' : h • x ∈ (h * γ) • W := by
        rw [mul_smul]
        exact smul_mem_smul_set hγ
      rw [hgk γ hγ, hgk _ hγ']
      simp only [k, hrh h hh, mul_smul, mul_inv_rev, inv_smul_smul]

/-- **Equivariant extension.**  An equivariant map into an absolute extensor extends from a closed
invariant subset to the whole total space of a covering of a compact Hausdorff space. -/
theorem IsQuotientCoveringMap.exists_equivariant_extension [T2Space N] [CompactSpace N]
    [LocallyCompactSpace X] [NormalSpace X] [T2Space X] (hp : IsQuotientCoveringMap p Γ)
    [TopologicalSpace E] [MulAction Γ E] [ContinuousConstSMul Γ E]
    (H : Subgroup Γ) {Z : Set X} {Y : Set E} [TietzeExtension.{u} Y] (hZ : IsClosed Z)
    (hZH : ∀ h ∈ H, ∀ x ∈ Z, h • x ∈ Z) (hYH : ∀ h ∈ H, ∀ y ∈ Y, h • y ∈ Y) {f : X → E}
    (hf : ContinuousOn f Z) (hfY : MapsTo f Z Y) (hfH : ∀ h ∈ H, ∀ x ∈ Z, f (h • x) = h • f x) :
    ∃ g : C(X, E), (∀ x, g x ∈ Y) ∧ (∀ h ∈ H, ∀ x, g (h • x) = h • g x) ∧ EqOn g f Z := by
  classical
  have := hp.toContinuousConstSMul
  obtain ⟨t, ht, hcov⟩ := hp.exists_finset_pieces
  suffices h : ∀ s ⊆ t, ∃ g : X → E, ContinuousOn g (Z ∪ ⋃ W ∈ s, ⋃ γ : Γ, γ • W) ∧
      MapsTo g (Z ∪ ⋃ W ∈ s, ⋃ γ : Γ, γ • W) Y ∧
      (∀ h ∈ H, ∀ x ∈ Z ∪ ⋃ W ∈ s, ⋃ γ : Γ, γ • W, g (h • x) = h • g x) ∧ EqOn g f Z by
    obtain ⟨g, hg, hgY, hgH, hgZ⟩ := h t subset_rfl
    have huniv : ∀ x, x ∈ Z ∪ ⋃ W ∈ t, ⋃ γ : Γ, γ • W := fun x => by
      obtain ⟨W, hW, γ, hγ⟩ := hcov x
      exact .inr (mem_biUnion hW (mem_iUnion.2 ⟨γ, hγ⟩))
    exact ⟨⟨g, continuousOn_univ.1 (hg.mono fun x _ => huniv x)⟩, fun x => hgY (huniv x),
      fun h hh x => hgH h hh x (huniv x), hgZ⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨f, by simpa using hf, by simpa using hfY, by simpa using hfH,
      eqOn_refl _ _⟩
  | insert W s hWs ih =>
    intro hs
    obtain ⟨g, hg, hgY, hgH, hgZ⟩ := ih ((Finset.subset_insert _ _).trans hs)
    obtain ⟨hWc, hWd, hWl⟩ := ht W (hs (Finset.mem_insert_self _ _))
    have hclosed : IsClosed (Z ∪ ⋃ W ∈ s, ⋃ γ : Γ, γ • W) :=
      hZ.union (s.finite_toSet.isClosed_biUnion fun V hV => by
        obtain ⟨hVc, -, hVl⟩ := ht V (hs (Finset.mem_insert_of_mem hV))
        exact hVl.isClosed_iUnion fun γ => hVc.isClosed.smul γ)
    have hinv : ∀ h ∈ H, ∀ x ∈ Z ∪ ⋃ W ∈ s, ⋃ γ : Γ, γ • W,
        h • x ∈ Z ∪ ⋃ W ∈ s, ⋃ γ : Γ, γ • W := by
      rintro h hh x (hx | hx)
      · exact .inl (hZH h hh x hx)
      · obtain ⟨V, hV, hx⟩ := mem_iUnion₂.1 hx
        obtain ⟨γ, hγ⟩ := mem_iUnion.1 hx
        exact .inr (mem_biUnion hV (mem_iUnion.2 ⟨h * γ, by
          rw [mul_smul]; exact smul_mem_smul_set hγ⟩))
    obtain ⟨g', hg', hgY', hgH', hgZ'⟩ := exists_extension_piece hWc.isClosed hWd hWl H hclosed
      hinv hYH hg hgY hgH
    have heq : Z ∪ ⋃ V ∈ insert W s, ⋃ γ : Γ, γ • V =
        (Z ∪ ⋃ W ∈ s, ⋃ γ : Γ, γ • W) ∪ ⋃ γ : Γ, γ • W := by
      rw [Finset.set_biUnion_insert, union_assoc, union_comm (⋃ γ : Γ, γ • W)]
    rw [heq]
    exact ⟨g', hg', hgY', hgH', fun x hx => (hgZ' (.inl hx)).trans (hgZ hx)⟩

/-- **Equivariant extension from a closed subspace.** -/
theorem IsQuotientCoveringMap.exists_extension_of_isClosedEmbedding [T2Space N] [CompactSpace N]
    [LocallyCompactSpace X] [NormalSpace X] [T2Space X] (hp : IsQuotientCoveringMap p Γ)
    [TopologicalSpace E] [MulAction Γ E] [ContinuousConstSMul Γ E] [TietzeExtension.{u} E]
    {A : Type*} [TopologicalSpace A] [MulAction Γ A] {i : A → X} (hi : IsClosedEmbedding i)
    (hiΓ : ∀ (γ : Γ) a, i (γ • a) = γ • i a) {f : A → E} (hf : Continuous f)
    (hfΓ : ∀ (γ : Γ) a, f (γ • a) = γ • f a) :
    ∃ g : C(X, E), (∀ (γ : Γ) x, g (γ • x) = γ • g x) ∧ ∀ a, g (i a) = f a := by
  obtain ⟨e, -⟩ := ContinuousMap.exists_restrict_eq (X := X) (Y := E) isClosed_empty
    ⟨isEmptyElim, continuous_of_const fun x => isEmptyElim x⟩
  have : TietzeExtension.{u} ↥(univ : Set E) := .of_homeo (Homeomorph.Set.univ E)
  have hext := hi.injective.extend_apply f e
  obtain ⟨g, -, hgΓ, hg⟩ := hp.exists_equivariant_extension ⊤ (Y := univ)
    (f := Function.extend i f e) hi.isClosed_range
    (fun γ _ => by rintro _ ⟨a, rfl⟩; exact ⟨γ • a, hiΓ γ a⟩) (fun _ _ _ _ => trivial)
    (image_univ ▸ hi.isInducing.continuousOn_image_iff.2
      (hf.congr fun a => (hext a).symm).continuousOn)
    (mapsTo_univ _ _) fun γ _ => by
      rintro _ ⟨a, rfl⟩
      rw [← hiΓ, hext, hext, hfΓ]
  exact ⟨g, fun γ x => hgΓ γ trivial x, fun a => (hg ⟨a, rfl⟩).trans (hext a)⟩
