/-
Homotopies between systems of loops inside a part of a space.
-/
import Canon.Lemmas.Skein.StripGraph.CellHomotopy
import Canon.Lemmas.Topology.SuperlevelComponent

/-!
# Systems of loops in a part of a space

The homotopy between two systems of loops which are cut into arcs by closed cells stays in every
part of the space that contains the cells.

## Main results

* `Skein.exists_homotopy_of_cells_subset`: the homotopy in the part.
-/

open Set Metric Topology

noncomputable section

namespace Skein

variable {F : Type*} [TopologicalSpace F] [T2Space F]

omit [T2Space F] in
/-- The components of a set are the same in a part of the space. -/
theorem preimage_connectedComponentIn {U S : Set F} (hS : S ⊆ U) (x : U) :
    connectedComponentIn (Subtype.val ⁻¹' S : Set U) x =
      Subtype.val ⁻¹' connectedComponentIn S (x : F) := by
  have h1 := IsEmbedding.subtypeVal.image_connectedComponentIn_eq (Subtype.val ⁻¹' S : Set U) x
  rw [Subtype.image_preimage_coe, inter_eq_right.2 hS] at h1
  rw [← h1, preimage_image_eq _ Subtype.val_injective]

/-- **Two systems of loops in a part of the space, cut into arcs with corresponding pairings, are
homotopic there.** -/
theorem exists_homotopy_of_cells_subset {κ : Type*} [Finite κ] {n n' : ℕ} {γ : Fin n → ℝ → F}
    {γ' : Fin n' → ℝ → F}
    (hγ : ∀ i, Continuous (γ i)) (hγp : ∀ i, Function.Periodic (γ i) 1)
    (hγi : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, t = s + k)
    (hγ' : ∀ i, Continuous (γ' i)) (hγp' : ∀ i, Function.Periodic (γ' i) 1)
    (hγi' : ∀ i j s t, γ' i s = γ' j t → i = j ∧ ∃ k : ℤ, t = s + k) {C C' : Set F}
    (hC : C = ⋃ i, range (γ i)) (hC' : C' = ⋃ i, range (γ' i)) {K₀ K P P' : κ → Set F}
    {φ : κ → ℂ → F} (hφ : ∀ k, ContinuousOn (φ k) (closedBall 0 1))
    (hinj : ∀ k, InjOn (φ k) (closedBall 0 1)) (himg : ∀ k, φ k '' closedBall 0 1 = K k)
    (hK₀ : ∀ k, IsClosed (K₀ k)) (hK₀K : ∀ k, K₀ k ⊆ K k) {π : F → ℝ → F}
    (hπ : ∀ k, ∀ p ∈ P k, ContinuousOn (π p) (Icc 0 1) ∧ MapsTo (π p) (Icc 0 1) (K k) ∧
      π p 0 = p)
    (hπP : ∀ k, (fun p => π p 1) '' P k = P' k) (hπi : InjOn (fun p => π p 1) (⋃ k, P k))
    (hPfin : ∀ k, (P k).Finite) (htwo : ∀ k, ∀ p ∈ P k, ∃ l, l ≠ k ∧ p ∈ P l)
    (hcov : C ⊆ ⋃ k, K₀ k) (hcov' : C' ⊆ ⋃ k, K k)
    (hsub : ∀ k, P k ⊆ C ∩ K₀ k) (hsub' : ∀ k, P' k ⊆ C' ∩ K k)
    (hoff : ∀ k l, k ≠ l → C ∩ K₀ k ∩ K₀ l ⊆ P k)
    (hoff' : ∀ k l, k ≠ l → C' ∩ K k ∩ K l ⊆ P' k)
    (hpair : ∀ k, ∀ x ∈ C ∩ K₀ k, ∃ a b, a ≠ b ∧
      connectedComponentIn (C ∩ K₀ k) x ∩ P k = {a, b})
    (hpair' : ∀ k, ∀ x ∈ C' ∩ K k, ∃ a b, a ≠ b ∧
      connectedComponentIn (C' ∩ K k) x ∩ P' k = {a, b})
    (hsame : ∀ k, ∀ p ∈ P k, (fun p => π p 1) '' (connectedComponentIn (C ∩ K₀ k) p ∩ P k) =
      connectedComponentIn (C' ∩ K k) (π p 1) ∩ P' k) {U : Set F} (hU : ∀ k, K k ⊆ U) :
    ∃ φ : ℝ × U → U, ContinuousOn φ (Icc 0 1 ×ˢ (Subtype.val ⁻¹' C)) ∧
      (∀ x : U, ↑x ∈ C → φ (0, x) = x) ∧
      InjOn (fun x => φ (1, x)) (Subtype.val ⁻¹' C) ∧
      (fun x => φ (1, x)) '' (Subtype.val ⁻¹' C) = Subtype.val ⁻¹' C' := by
  classical
  rcases isEmpty_or_nonempty U with hUe | ⟨⟨u⟩⟩
  · exact ⟨fun p => p.2, fun p => hUe.elim p.2, fun x => hUe.elim x, fun x => hUe.elim x,
      Subsingleton.elim _ _⟩
  set r : F → U := fun x => if h : x ∈ U then ⟨x, h⟩ else u with hr
  have hrv : ∀ x ∈ U, (r x : F) = x := fun x hx => by simp [hr, hx]
  have hrU : ∀ x : U, r x = x := fun x => by simp [hr]
  have hrc : ContinuousOn r U := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    exact continuousOn_id.congr hrv
  have hCU : C ⊆ U := hcov.trans (iUnion_subset fun k => (hK₀K k).trans (hU k))
  have hCU' : C' ⊆ U := hcov'.trans (iUnion_subset hU)
  have hγU : ∀ i t, γ i t ∈ U := fun i t => hCU (hC ▸ mem_iUnion.2 ⟨i, mem_range_self t⟩)
  have hγU' : ∀ i t, γ' i t ∈ U := fun i t => hCU' (hC' ▸ mem_iUnion.2 ⟨i, mem_range_self t⟩)
  have hl : ∀ {m : ℕ} {δ : Fin m → ℝ → F}, (∀ i t, δ i t ∈ U) → ∀ {D : Set F},
      D = ⋃ i, range (δ i) → (Subtype.val ⁻¹' D : Set U) = ⋃ i, range fun t => r (δ i t) := by
    rintro m δ hδ D rfl
    ext x
    simp only [mem_preimage, mem_iUnion, mem_range]
    exact exists_congr fun i => exists_congr fun t =>
      ⟨fun h => h ▸ hrU x, fun h => (hrv _ (hδ i t)).symm.trans (congrArg Subtype.val h)⟩
  have hPK : ∀ k, P k ⊆ K k := fun k p hp => hK₀K k (hsub k hp).2
  have hpre : ∀ {a b : F} {D : Set F}, D = {a, b} → D ⊆ U →
      (Subtype.val ⁻¹' D : Set U) = {r a, r b} := by
    rintro a b D rfl hD
    ext x
    simp only [mem_preimage, mem_insert_iff, mem_singleton_iff]
    refine or_congr ⟨fun h => h ▸ (hrU x).symm, fun h => ?_⟩
      ⟨fun h => h ▸ (hrU x).symm, fun h => ?_⟩
    · rw [h, hrv a (hD (mem_insert a {b}))]
    · rw [h, hrv b (hD (mem_insert_of_mem a rfl))]
  have hcomp : ∀ (D L : Set F), L ⊆ U → ∀ (Q : Set F) (x : U),
      connectedComponentIn ((Subtype.val ⁻¹' D : Set U) ∩ Subtype.val ⁻¹' L) x ∩
        Subtype.val ⁻¹' Q = Subtype.val ⁻¹' (connectedComponentIn (D ∩ L) x ∩ Q) :=
    fun D L hL Q x => by
      rw [← preimage_inter, preimage_connectedComponentIn (inter_subset_right.trans hL),
        preimage_inter]
  refine exists_homotopy_of_cells (γ := fun i t => r (γ i t)) (γ' := fun i t => r (γ' i t))
    (K₀ := fun k => Subtype.val ⁻¹' K₀ k) (K := fun k => Subtype.val ⁻¹' K k)
    (P := fun k => Subtype.val ⁻¹' P k) (P' := fun k => Subtype.val ⁻¹' P' k)
    (φ := fun k z => r (φ k z)) (π := fun p t => r (π p t))
    (fun i => hrc.comp_continuous (hγ i) (hγU i)) (fun i t => congrArg r (hγp i t))
    (fun i j s t h => hγi i j s t ?_)
    (fun i => hrc.comp_continuous (hγ' i) (hγU' i)) (fun i t => congrArg r (hγp' i t))
    (fun i j s t h => hγi' i j s t ?_) (hl hγU hC) (hl hγU' hC')
    (fun k => hrc.comp (hφ k) fun z hz => hU k (himg k ▸ mem_image_of_mem _ hz))
    (fun k z hz w hw h => hinj k hz hw ?_) (fun k => ?_)
    (fun k => (hK₀ k).preimage continuous_subtype_val) (fun k x hx => hK₀K k hx)
    (fun k p hp => ?_) (fun k => ?_) (fun p hp q hq h => ?_)
    (fun k => (hPfin k).preimage Subtype.val_injective.injOn) (fun k p hp => htwo k p hp)
    (fun x hx => ?_) (fun x hx => ?_) (fun k x hx => hsub k hx) (fun k x hx => hsub' k hx)
    (fun k l hkl x hx => hoff k l hkl hx) (fun k l hkl x hx => hoff' k l hkl hx)
    (fun k x hx => ?_) (fun k x hx => ?_) fun k p hp => ?_
  · rw [← hrv _ (hγU i s), ← hrv _ (hγU j t), show r (γ i s) = r (γ j t) from h]
  · rw [← hrv _ (hγU' i s), ← hrv _ (hγU' j t), show r (γ' i s) = r (γ' j t) from h]
  · have h1 : ∀ z ∈ closedBall (0 : ℂ) 1, φ k z ∈ U := fun z hz =>
      hU k (himg k ▸ mem_image_of_mem _ hz)
    rw [← hrv _ (h1 z hz), ← hrv _ (h1 w hw), show r (φ k z) = r (φ k w) from h]
  · ext x
    rw [mem_preimage, ← himg k]
    refine exists_congr fun z => and_congr_right fun hz => ?_
    have h1 : φ k z ∈ U := hU k (himg k ▸ mem_image_of_mem _ hz)
    exact ⟨fun h => h ▸ (hrv _ h1).symm, fun h => (congrArg r h).trans (hrU x)⟩
  · obtain ⟨h1, h2, h3⟩ := hπ k p hp
    refine ⟨hrc.comp h1 fun t ht => hU k (h2 ht), fun t ht => ?_, (congrArg r h3).trans (hrU p)⟩
    show (r (π p t) : F) ∈ K k
    rw [hrv _ (hU k (h2 ht))]
    exact h2 ht
  · have h1 : ∀ p ∈ P k, π p 1 ∈ U := fun p hp =>
      hU k ((hπ k p hp).2.1 (right_mem_Icc.2 zero_le_one))
    ext x
    rw [mem_preimage, ← hπP k]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (hrv _ (h1 p hp)).symm⟩
    · rintro ⟨p, hp, hpx⟩
      exact ⟨⟨p, hU k (hPK k hp)⟩, hp, (congrArg r hpx).trans (hrU x)⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    obtain ⟨l, hl'⟩ := mem_iUnion.1 hq
    have h1 : ∀ k, ∀ p ∈ P k, π p 1 ∈ U := fun k p hp =>
      hU k ((hπ k p hp).2.1 (right_mem_Icc.2 zero_le_one))
    refine Subtype.ext (hπi (mem_iUnion.2 ⟨k, hk⟩) (mem_iUnion.2 ⟨l, hl'⟩) ?_)
    show π p 1 = π q 1
    rw [← hrv _ (h1 k p hk), ← hrv _ (h1 l q hl'), show r (π p 1) = r (π q 1) from h]
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hx)
    exact mem_iUnion.2 ⟨k, hk⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov' hx)
    exact mem_iUnion.2 ⟨k, hk⟩
  · obtain ⟨a, b, hab, h1⟩ := hpair k x hx
    have h2 : ({a, b} : Set F) ⊆ U := h1 ▸ inter_subset_right.trans ((hPK k).trans (hU k))
    refine ⟨r a, r b, fun h => hab ?_, ?_⟩
    · rw [← hrv a (h2 (mem_insert a {b})), ← hrv b (h2 (mem_insert_of_mem a rfl)), h]
    · rw [hcomp C (K₀ k) ((hK₀K k).trans (hU k)) (P k) x, hpre h1 (h1 ▸ h2)]
  · obtain ⟨a, b, hab, h1⟩ := hpair' k x hx
    have h2 : ({a, b} : Set F) ⊆ U := h1 ▸ inter_subset_right.trans fun y hy =>
      hU k (hsub' k hy).2
    refine ⟨r a, r b, fun h => hab ?_, ?_⟩
    · rw [← hrv a (h2 (mem_insert a {b})), ← hrv b (h2 (mem_insert_of_mem a rfl)), h]
    · rw [hcomp C' (K k) (hU k) (P' k) x, hpre h1 (h1 ▸ h2)]
  · have h1 := hsame k p hp
    have h2 : π p 1 ∈ U := hU k ((hπ k p hp).2.1 (right_mem_Icc.2 zero_le_one))
    show (fun p : U => r (π p 1)) '' _ = connectedComponentIn _ (r (π p 1)) ∩ _
    rw [hcomp C (K₀ k) ((hK₀K k).trans (hU k)) (P k) p, hcomp C' (K k) (hU k) (P' k), hrv _ h2,
      ← h1]
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, (hrv _ (hU k ((hπ k q hq.2).2.1 (right_mem_Icc.2 zero_le_one)))).symm⟩
    · rintro ⟨q, hq, hqx⟩
      exact ⟨⟨q, hU k (hPK k hq.2)⟩, hq, (congrArg r hqx).trans (hrU x)⟩

end Skein
