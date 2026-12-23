/-
The Teichmüller TQFTs are the `*`-functors with the value `F_ℏ` on one tetrahedron.
-/
import Canon.Lemmas.Analysis.TemperateDistribution.Unique
import Canon.Lemmas.QuantumTeichmuller.Categroid.PairedComposition
import Canon.Lemmas.QuantumTeichmuller.Categroid.StarFunctor
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Values

/-!
# Teichmüller TQFTs are functors of categroids

## Main results

* `QuantumTeichmuller.isTeichmullerTQFT_iff_isStarFunctor`
-/

noncomputable section

open TemperateDistribution
open scoped ComplexConjugate Real SchwartzMap

namespace QuantumTeichmuller

open OrderedTriangulation

variable {b : ℂ} {Q : ℝ}
  {G : (X : OrderedTriangulation) → X.Shape → ℝ → 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ}

/-- Teichmüller TQFTs are `*`-functors. -/
theorem IsTeichmullerTQFT.isStarFunctor (hG : IsTeichmullerTQFT b G) (hQ : 0 < Q)
    (hb : b + b⁻¹ = (Q : ℂ)) : IsStarFunctor b G := by
  have hF : ∀ {X : OrderedTriangulation} (α : X.Shape) (ℓ : ℝ), X.IsAdmissible →
      ∀ φ, G X α ℓ φ = levelPhase Q ℓ * α.partitionFunction b φ := fun α ℓ hX φ => by
    rw [← leveledPartitionFunction_eq hb]
    exact (isTeichmullerTQFT_iff_eq_leveledPartitionFunction hQ hb).1 hG _ α ℓ hX φ
  obtain ⟨htet, hgauge, hmove, -, -, hstar⟩ := hG
  refine ⟨fun X α ℓ hc h0 => (htet X α ℓ hc h0).2, hgauge, fun X Y α β ℓ e B hX hY h => ?_,
    fun X Y α β ℓ ℓ' B hX hY h => ?_,
    fun X₁ X₂ Y α₁ α₂ β ℓ₁ ℓ₂ E₁ E₂ E hX₁ hX₂ hY ⟨e, h, hm, hE⟩ => ?_,
    fun X Y α β ℓ E₁ E hX hY ⟨e, h, hm, hE⟩ => ?_, fun X α ℓ E E' hX hE φ ψ hψ => ?_⟩
  · ext φ
    obtain ⟨ψ, hψ, h1⟩ := reindex_apply B (G Y β ℓ) φ
    exact h1.trans (hmove X Y α β ℓ ℓ B hX hY (.inl ⟨rfl, e, h⟩) φ ψ hψ)
  · ext φ
    obtain ⟨ψ, hψ, h1⟩ := reindex_apply B (G Y β ℓ') φ
    exact h1.trans (hmove X Y α β ℓ ℓ' B hX hY (.inr h) φ ψ hψ)
  · exact h.isComposite_of_disjointUnion hQ hb hX₁.isNondegenerate hX₂.isNondegenerate
      hY.isNondegenerate E₁ E₂ E hE hm _ _ (hF α₁ ℓ₁ hX₁) (hF α₂ ℓ₂ hX₂)
      fun φ => by rw [hF β _ hY, levelPhase_add]
  · exact h.isComposite_identity hQ hb hX.isNondegenerate hY.isNondegenerate E₁ E hE hm _
      (hF α ℓ hX) (hF β ℓ hY)
  · obtain ⟨φ', hφ', h1⟩ := reindex_apply E' (G X.reverse α.reverse (-ℓ)) φ
    obtain ⟨ψ', hψ', h2⟩ := reindex_apply E (G X α ℓ) ψ
    rw [h1, h2]
    refine hstar X α ℓ hX φ' ψ' fun x => ?_
    rw [hψ', hψ]
    exact congrArg conj ((congrArg φ (funext fun i =>
      congrArg x (Subtype.ext (hE i).symm))).trans (hφ' x).symm)

/-- The partition functions of an admissible leveled shaped triangulation as a distribution. -/
theorem exists_levelPhase_smul (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) {X : OrderedTriangulation}
    (hX : X.IsAdmissible) (α : X.Shape) (c : ℂ) : ∃ Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ,
      ∀ φ, Z φ = c * α.partitionFunction b φ := by
  obtain ⟨Z, hZ⟩ := α.exists_clm_of_isNondegenerate hQ hb hX.isNondegenerate
  exact ⟨c • Z, fun φ => by rw [smul_apply, smul_eq_mul, hZ]⟩

/-- A triangulation without tetrahedra has one distribution up to a factor. -/
theorem exists_eq_mul_partitionFunction (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    {X : OrderedTriangulation} (hX : IsEmpty X.Tet) (α : X.Shape)
    (A : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ) : ∃ c, ∀ φ, A φ = c * α.partitionFunction b φ := by
  have hX' : ∀ s, X.partner s = s := fun s => isEmptyElim s.1
  have : IsEmpty X.BoundaryFace := ⟨fun s => isEmptyElim s.1.1⟩
  obtain ⟨Z, hZ⟩ := exists_levelPhase_smul hQ hb (isAdmissible_of_partner_eq hX') α 1
  obtain ⟨φ₀, hφ₀⟩ := Shape.exists_partitionFunction_ne_zero hX' hQ hb α
  rw [← one_mul (α.partitionFunction b φ₀), ← hZ] at hφ₀
  have h0 : φ₀ 0 ≠ 0 := fun h => hφ₀ (by
    rw [show φ₀ = 0 from DFunLike.ext _ _ fun x => by rw [Subsingleton.elim x 0, h]; rfl, map_zero])
  refine ⟨A φ₀ / Z φ₀, fun φ => ?_⟩
  have h1 : φ = (φ 0 / φ₀ 0) • φ₀ := DFunLike.ext _ _ fun x => by
    rw [Subsingleton.elim x 0, smul_apply, smul_eq_mul, div_mul_cancel₀ _ h0]
  rw [← one_mul (α.partitionFunction b φ), ← hZ, h1, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  field_simp

/-- Nothing is glued in a disjoint union. -/
theorem isGluingAlong_disjointUnion {X Y : OrderedTriangulation} (α : X.Shape) (β : Y.Shape) :
    (α.disjointUnion β).IsGluingAlong (α.disjointUnion β)
      (fun i => boundaryFaceSum X Y (.inl (Equiv.sumEmpty X.BoundaryFace Empty (.inr i))))
      (fun i => boundaryFaceSum X Y (.inr (Equiv.emptySum Empty Y.BoundaryFace (.inl i))))
      (boundaryFaceSum X Y) (fun j => boundaryFaceSum X Y (Sum.map
        (fun i => Equiv.sumEmpty X.BoundaryFace Empty (.inl i))
        (fun i => Equiv.emptySum Empty Y.BoundaryFace (.inr i)) j)) := by
  refine ⟨Equiv.refl _, ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun i => i.elim, ?_⟩
  rintro (j | j) <;> rfl

/-- The boundary faces of what is glued: those of the gluing and the two ends of the seams. -/
theorem OrderedTriangulation.Shape.IsGluing.bijective_boundaryFace {X Y : OrderedTriangulation}
    {α : X.Shape} {β : Y.Shape} {e : X.Tet ≃ Y.Tet} (h : α.IsGluing β e) :
    Function.Bijective (Sum.elim h.boundaryFace (Sum.elim h.seamSource h.seamTarget)) := by
  have hr : ∀ (r : Y.BoundaryFace) (s : X.BoundaryFace), h.boundaryFace r = s →
      Y.partner (e s.1.1, s.1.2) = (e s.1.1, s.1.2) := by
    rintro r s rfl
    simp [boundaryFace, r.2]
  have ht : ∀ d : h.Seam, Y.partner (e (h.seamTarget d).1.1, (h.seamTarget d).1.2) ≠
      (e (h.seamTarget d).1.1, (h.seamTarget d).1.2) := fun d => by
    change Y.partner (e (h.mate d.1).1, (h.mate d.1).2) ≠ (e (h.mate d.1).1, (h.mate d.1).2)
    rw [h.e_mate, Y.partner_involutive]
    exact d.2.2.2.symm
  have hst : ∀ d d' : h.Seam, h.seamSource d ≠ h.seamTarget d' := fun d d' hd => by
    have h1 := h.sideSign_mate d'.2.2.2
    rw [← show d.1 = h.mate d'.1 from congrArg Subtype.val hd, d.2.2.1, d'.2.2.1] at h1
    exact absurd h1 (by decide)
  refine ⟨?_, fun s => ?_⟩
  · rintro (r | d | d) (r' | d' | d') hd
    · refine congrArg Sum.inl (Subtype.ext (Prod.ext (e.symm.injective ?_) ?_))
      exacts [congrArg (fun s => s.1.1) hd, congrArg (fun s => s.1.2) hd]
    · exact absurd (hr _ _ hd) d'.2.2.2
    · exact absurd (hr _ _ hd) (ht d')
    · exact absurd (hr _ _ hd.symm) d.2.2.2
    · obtain rfl : d = d' := Subtype.ext (congrArg Subtype.val hd :)
      rfl
    · exact absurd hd (hst d d')
    · exact absurd (hr _ _ hd.symm) (ht d)
    · exact absurd hd.symm (hst d' d)
    · obtain rfl : d = d' := Subtype.ext (by
        rw [← h.mate_mate d.1, ← h.mate_mate d'.1]
        exact congrArg h.mate (congrArg Subtype.val hd :))
      rfl
  · rcases h.boundaryFace_cases s with ⟨r, hr⟩ | ⟨d, hd⟩ | ⟨d, hd⟩
    exacts [⟨.inl r, hr⟩, ⟨.inr (.inl d), hd⟩, ⟨.inr (.inr d), hd⟩]

namespace IsStarFunctor

variable (hG : IsStarFunctor b G) (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
include hG hQ hb

/-- The value on a disjoint union, a composite over the empty set. -/
theorem apply_disjointUnion {X Y : OrderedTriangulation} (hX : X.IsAdmissible)
    (hY : Y.IsAdmissible) {α : X.Shape} {β : Y.Shape} {ℓ ℓ' : ℝ} {c c' : ℂ}
    (h : ∀ φ, G X α ℓ φ = c * α.partitionFunction b φ)
    (h' : ∀ φ, G Y β ℓ' φ = c' * β.partitionFunction b φ)
    (χ : 𝓢((X.disjointUnion Y).BoundaryFace → ℝ, ℂ)) :
    G (X.disjointUnion Y) (α.disjointUnion β) (ℓ + ℓ') χ =
      c * c' * (α.disjointUnion β).partitionFunction b χ := by
  have hXY := hX.disjointUnion hY
  obtain ⟨Z, hZ⟩ := exists_levelPhase_smul hQ hb hXY (α.disjointUnion β) (c * c')
  have h1 := hG.isComposite X Y _ α β _ ℓ ℓ' _ _ _ hX hY hXY (isGluingAlong_disjointUnion α β)
  obtain ⟨e, hg, hm, hE⟩ := isGluingAlong_disjointUnion α β
  have h2 := hg.isComposite_of_disjointUnion hQ hb hX.isNondegenerate hY.isNondegenerate
    hXY.isNondegenerate _ _ _ hE hm c c' h h' hZ
  rw [reindex_injective _ (h1.unique h2), hZ]

/-- The value on a gluing, a composite with an identity. -/
theorem apply_of_isGluing {X Y : OrderedTriangulation} {α : X.Shape} {β : Y.Shape}
    {e : X.Tet ≃ Y.Tet} (h : α.IsGluing β e) (hX : X.IsAdmissible) (hY : Y.IsAdmissible) {ℓ : ℝ}
    {c : ℂ} (h' : ∀ φ, G X α ℓ φ = c * α.partitionFunction b φ) (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) :
    G Y β ℓ φ = c * β.partitionFunction b φ := by
  obtain ⟨Z, hZ⟩ := exists_levelPhase_smul hQ hb hY β c
  let E := Equiv.ofBijective _ h.bijective_boundaryFace
  have h1 := hG.isComposite_identity X Y α β ℓ E (Equiv.refl _) hX hY
    ⟨_, h, fun _ => rfl, fun _ => rfl⟩
  have h2 := h.isComposite_identity hQ hb hX.isNondegenerate hY.isNondegenerate E (Equiv.refl _)
    (fun _ => rfl) (fun _ => rfl) c h' hZ
  rw [reindex_injective _ (h1.unique h2), hZ]

/-- **A `*`-functor is determined** by the value on one tetrahedron. -/
theorem apply_eq {X : OrderedTriangulation} (hX : X.IsAdmissible) (α : X.Shape) (ℓ : ℝ)
    (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) :
    G X α ℓ φ = levelPhase Q ℓ * α.partitionFunction b φ := by
  have hcut : ∀ (n : ℕ) (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ),
      (∀ s, X.partner s = s) → Fintype.card X.Tet = n →
      ∀ φ, G X α ℓ φ = levelPhase Q ℓ * α.partitionFunction b φ := by
    refine forall_of_forall_boundary (fun X α ℓ hX => ?_) (fun X α ℓ hc h0 φ => ?_)
      (fun X Y α β ℓ e B hX hY h hYv φ => ?_) fun X Y α β ℓ ℓ' hX hY h h' χ => ?_
    · -- the empty triangulation next to one tetrahedron
      have hX' : ∀ s, X.partner s = s := fun s => isEmptyElim s.1
      obtain ⟨c, hc⟩ := exists_eq_mul_partitionFunction hQ hb hX α (G X α ℓ)
      let T := unglued Unit fun _ => 1
      let τ : T.Shape := ⟨fun _ _ => π / 3, fun _ _ => by positivity,
        fun _ => by rw [Fin.sum_univ_three]; ring⟩
      have hT : ∀ s, T.partner s = s := fun _ => rfl
      have hTv : ∀ φ, G T τ 0 φ = levelPhase Q 0 * τ.partitionFunction b φ := fun φ => by
        rw [hG.apply_tetrahedron T τ 0 rfl hT, leveledPartitionFunction_eq hb]
      have hXT := partner_disjointUnion_of_forall_boundary hX' hT
      obtain ⟨χ, hχ⟩ := Shape.exists_partitionFunction_ne_zero hXT hQ hb (α.disjointUnion τ)
      have h1 := hG.apply_disjointUnion hQ hb (isAdmissible_of_partner_eq hX')
        (isAdmissible_of_partner_eq hT) hc hTv χ
      have h2 : Fintype.card (X.disjointUnion T).Tet = 1 := by
        change Fintype.card (X.Tet ⊕ Unit) = 1
        simp
      rw [hG.apply_tetrahedron _ _ _ h2 hXT, leveledPartitionFunction_eq hb, levelPhase_add] at h1
      rwa [mul_right_cancel₀ (levelPhase_ne_zero 0) (mul_right_cancel₀ hχ h1)]
    · rw [hG.apply_tetrahedron X α ℓ hc h0, leveledPartitionFunction_eq hb]
    · obtain ⟨ψ, hψ, h1⟩ := reindex_apply B (G Y β ℓ) φ
      rw [← hG.reindex_of_isIsomorphism X Y α β ℓ e B hX hY h, h1, hYv,
        Shape.partitionFunction_of_isIsomorphism h hY.isNondegenerate.1 ψ]
      simp only [hψ, Equiv.symm_apply_apply]
    · rw [hG.apply_disjointUnion hQ hb hX hY h h', levelPhase_add]
  -- every triangulation is glued from its tetrahedra
  let X₀ := unglued X.Tet fun t => X.sign t
  let α₀ : X₀.Shape := ungluedShape α X.Tet id
  have hX₀ : X₀.IsAdmissible := isAdmissible_of_partner_eq fun _ => rfl
  have h : α₀.IsGluing α (Equiv.refl X.Tet) := ⟨fun _ => ⟨rfl, rfl⟩, fun _ hs => absurd rfl hs⟩
  exact hG.apply_of_isGluing hQ hb h hX₀ hX (hcut _ X₀ α₀ ℓ (fun _ => rfl) rfl) φ

end IsStarFunctor

/-- **Teichmüller TQFTs are the `*`-functors** of categroids, from admissible leveled shaped
triangulations to temperate distributions, with the value `F_ℏ` on one tetrahedron. -/
theorem isTeichmullerTQFT_iff_isStarFunctor (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) :
    IsTeichmullerTQFT b G ↔ IsStarFunctor b G :=
  ⟨fun hG => hG.isStarFunctor hQ hb, fun hG =>
    (isTeichmullerTQFT_iff_eq_leveledPartitionFunction hQ hb).2 fun X α ℓ hX φ => by
      rw [hG.apply_eq hQ hb hX, leveledPartitionFunction_eq hb]⟩

end QuantumTeichmuller

end
