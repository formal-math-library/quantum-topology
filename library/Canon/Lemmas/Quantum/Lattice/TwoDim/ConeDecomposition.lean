/-
Automorphisms decomposed along the two cuts.
-/
import Canon.Lemmas.Quantum.Lattice.TwoDim.BlockDiagonal
import Canon.Lemmas.Quantum.Lattice.TwoDim.ConeGeometry
import Canon.Lemmas.Quantum.Lattice.TwoDim.Frame

/-!
# Decompositions along the two cuts

An automorphism that is block diagonal for the pieces, followed by one block diagonal for the
strips and the identity outside them, gives a splitting of the blocks.  A product vector of an
irreducible representation makes the composite a frame for the halves of narrow cones, and if
both parts commute with a symmetry, what remains outside the inner cone commutes with the
half-plane symmetry.

## Main results

* `Quantum.Lattice.IsConePair.exists_isSplitting`.
* `Quantum.Lattice.IsConePair.isConeFrame`.
* `Quantum.Lattice.IsConePair.exists_outer_factor`.
-/

open scoped InnerProductSpace

universe u

namespace Quantum.Lattice

variable {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι}

/-- The automorphism `τ` is block diagonal for the pieces of the cuts at slope `s`, and `σ` for
their strips, being the identity outside them. -/
structure IsConePair (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (s : ℝ) (σ τ : A ≃⋆ₐ[ℂ] A) :
    Prop where
  /-- The slope is positive. -/
  pos : 0 < s
  /-- The part of the pieces. -/
  pieces : hι.IsBlockDiagonal (conePiece s) τ
  /-- The part of the strips. -/
  strips : hι.IsBlockDiagonal (coneStrip s) σ
  /-- Outside the strips the second part is the identity. -/
  outside : ∀ a ∈ hι.regionAlgebra (coneStrip s (.inr (.inr ()))), σ a = a

namespace IsConePair

variable {s : ℝ} {σ τ : A ≃⋆ₐ[ℂ] A} (h : IsConePair hι s σ τ)
include h

/-- The strip part preserves every set that each strip is inside or avoids. -/
theorem strips_mem_blockPreserving {S : Set (Fin 2 → ℤ)}
    (hS : ∀ i : Fin 4 ⊕ Fin 4, coneStrip s (i.map id Sum.inl) ⊆ S ∨
      Disjoint (coneStrip s (i.map id Sum.inl)) S) : σ ∈ hι.blockPreserving S := by
  classical
  set O := coneStrip s (.inr (.inr ()))
  -- refine the outside by `S`
  let P : Fin 4 ⊕ Fin 4 ⊕ Bool → Set (Fin 2 → ℤ)
    | .inl i => coneStrip s (.inl i)
    | .inr (.inl i) => coneStrip s (.inr (.inl i))
    | .inr (.inr b) => if b then O ∩ S else O \ S
  have hcov : ⋃ i, P i = Set.univ := Set.eq_univ_of_forall fun p => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (iUnion_coneStrip (s := s) ▸ Set.mem_univ p :
      p ∈ ⋃ i, coneStrip s i)
    rcases i with i | i | i
    · exact Set.mem_iUnion.2 ⟨.inl i, hi⟩
    · exact Set.mem_iUnion.2 ⟨.inr (.inl i), hi⟩
    · by_cases hp : p ∈ S
      · exact Set.mem_iUnion.2 ⟨.inr (.inr true), hi, hp⟩
      · exact Set.mem_iUnion.2 ⟨.inr (.inr false), hi, hp⟩
  have hP : hι.IsBlockDiagonal P σ := ⟨hcov, fun i => by
    rcases i with i | i | i
    · exact h.strips.exists_part (.inl i)
    · exact h.strips.exists_part (.inr (.inl i))
    · refine ⟨1, one_mem _, fun a ha => h.outside a (hι.regionAlgebra_mono ?_ ha)⟩
      cases i
      · exact Set.sdiff_subset
      · exact Set.inter_subset_left⟩
  refine hP.mem_blockPreserving fun i => ?_
  rcases i with i | i | i
  · exact hS (.inl i)
  · exact hS (.inr i)
  · cases i
    · exact Or.inr (Set.disjoint_sdiff_left)
    · exact Or.inl Set.inter_subset_right

/-- The strip part is supported outside the innermost cone. -/
theorem strips_mem_supportedAut : σ ∈ hι.supportedAut (slopeCone (s / 4))ᶜ := by
  refine ⟨fun a ha => ?_, h.strips_mem_blockPreserving fun i =>
    Or.inl (coneStrip_subset_or_disjoint h.pos i).2.subset_compl_right⟩
  rw [compl_compl] at ha
  refine h.outside a (hι.regionAlgebra_mono (fun p hp => ?_) ha)
  rintro (hp' | hp')
  · exact hp'.2 hp
  · exact hp'.2 (slopeCone_mono (by linarith [h.pos]) hp)

/-- **The splitting of the blocks.** -/
theorem exists_isSplitting : ∃ τL τR, ConeBlocks.IsSplitting hι (coneBlocks h.pos) σ τ τL τR := by
  have hp := conePiece_subset_or_disjoint h.pos
  have hpiece : ∀ S, (∀ i, conePiece s i ⊆ S ∨ Disjoint (conePiece s i) S) →
      τ ∈ hι.blockPreserving S := fun S hS => h.pieces.mem_blockPreserving hS
  have hstrip := fun i => (coneStrip_subset_or_disjoint h.pos i).1
  obtain ⟨τL, hτL, heL⟩ := h.pieces.exists_part (.inl 0)
  obtain ⟨τR, hτR, heR⟩ := h.pieces.exists_part (.inl 1)
  exact ⟨τL, τR,
    h.strips_mem_blockPreserving fun i => hstrip i _ (by simp),
    h.strips_mem_blockPreserving fun i => hstrip i _ (by simp),
    h.strips_mem_blockPreserving fun i => hstrip i _ (by simp),
    hpiece _ fun i => hp i _ (by simp),
    hpiece _ fun i => hp i _ (by simp),
    hpiece _ fun i => hp i _ (by simp),
    hpiece _ fun i => hp i _ (by simp),
    ⟨hpiece _ fun i => hp i _ (by simp), hpiece _ fun i => hp i _ (by simp)⟩,
    ⟨hpiece _ fun i => hp i _ (by simp), hpiece _ fun i => hp i _ (by simp)⟩,
    hτL, hτR, heL, heR⟩

/-- **The factor outside the inner cone.** The composite is the product of an automorphism fixing
the innermost cone, preserving the left half plane, and two of the halves of the inner cone; the
first commutes with the half-plane part of a symmetry that commutes with `τ`. -/
theorem exists_outer_factor : ∃ Θ τL τR, τL ∈ hι.supportedAut (slopeCone (s / 2) ∩ leftHalf) ∧
    τR ∈ hι.supportedAut (slopeCone (s / 2) ∩ rightHalf) ∧ Θ ∈ hι.supportedAut (slopeCone (s / 2))ᶜ ∧
    Θ * (τL * τR) = τ ∧ ∀ b bU : A ≃⋆ₐ[ℂ] A, b ∈ hι.regionPreserving →
      bU ∈ hι.regionPreserving → Commute τ b →
      (∀ a ∈ hι.regionAlgebra upperHalf, bU a = b a) →
      (∀ a ∈ hι.regionAlgebra lowerHalf, bU a = a) → Commute Θ bU := by
  have hp := conePiece_subset_or_disjoint h.pos
  obtain ⟨τL, hτL, heL⟩ := h.pieces.exists_part (.inl 0)
  obtain ⟨τR, hτR, heR⟩ := h.pieces.exists_part (.inl 1)
  set K := (slopeCone (s / 2))ᶜ
  have hτK : τ ∈ hι.blockPreserving K :=
    h.pieces.mem_blockPreserving fun i => hp i _ (by simp [K])
  have hdK : ∀ S : Set (Fin 2 → ℤ), Disjoint (slopeCone (s / 2) ∩ S) K := fun S =>
    Set.disjoint_left.2 fun p hp hp' => hp' hp.1
  have hd : Disjoint (slopeCone (s / 2) ∩ leftHalf) (slopeCone (s / 2) ∩ rightHalf) :=
    Set.disjoint_left.2 fun p hl hr => (mem_halves p).1.1 hr.2 hl.2
  have hc := hι.commute_of_supportedAut hτL hτR hd
  set Θ := τ * (τL * τR)⁻¹
  have hfix : ∀ a ∈ hι.regionAlgebra (slopeCone (s / 2)), Θ a = a := fun a ha => by
    have he : slopeCone (s / 2) = (slopeCone (s / 2) ∩ leftHalf) ∪ (slopeCone (s / 2) ∩ rightHalf) := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_union, (mem_halves p).1]
      tauto
    rw [he] at ha
    refine hι.apply_eq_union (Θ : A →⋆ₐ[ℂ] A) (StarAlgHom.id ℂ A) (fun b hb => ?_)
      (fun b hb => ?_) ha
    · show τ ((τL * τR)⁻¹ b) = b
      rw [mul_inv_rev, hc.inv_inv.symm.eq, StarAlgEquiv.mul_apply,
        hι.apply_eq_self_of_disjoint (inv_mem hτR) hd.symm hb]
      exact (heL _ (hτL.2 b hb).2).trans (τL.apply_symm_apply b)
    · show τ ((τL * τR)⁻¹ b) = b
      rw [mul_inv_rev, StarAlgEquiv.mul_apply,
        hι.apply_eq_self_of_disjoint (inv_mem hτL) hd hb]
      exact (heR _ (hτR.2 b hb).2).trans (τR.apply_symm_apply b)
  have hΘK : Θ ∈ hι.supportedAut K := ⟨by rw [compl_compl]; exact hfix,
    (mul_mem hτK (inv_mem (mul_mem (hι.mem_blockPreserving_of_disjoint hτL (hdK _))
      (hι.mem_blockPreserving_of_disjoint hτR (hdK _)))) : Θ ∈ hι.blockPreserving K)⟩
  refine ⟨Θ, τL, τR, hτL, hτR, hΘK, inv_mul_cancel_right _ _,
    fun b bU hb hbU hτb hU hD => ?_⟩
  -- the parts of the halves commute with the symmetry
  have hpart : ∀ {S : Set (Fin 2 → ℤ)} {t : A ≃⋆ₐ[ℂ] A}, t ∈ hι.supportedAut S →
      (∀ a ∈ hι.regionAlgebra S, τ a = t a) → Commute t b := fun {S t} ht he => by
    refine StarAlgEquiv.ext fun a => DFunLike.congr_fun (hι.eq_of_eqOn_regionAlgebra (Γ := S)
      (f := ((t * b : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A)) (g := ((b * t : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A))
      (fun c hc => ?_) fun c hc => ?_) a
    · show t (b c) = b (t c)
      rw [← he _ (hb S c hc).1, ← he c hc]
      exact DFunLike.congr_fun hτb.eq c
    · show t (b c) = b (t c)
      rw [ht.1 c hc, ht.1 _ (hb Sᶜ c hc).1]
  have hΘb : Commute Θ b :=
    hτb.mul_left ((hpart hτL heL).mul_left (hpart hτR heR)).inv_left
  have hhalf : Θ ∈ hι.blockPreserving upperHalf ∧ Θ ∈ hι.blockPreserving lowerHalf := by
    classical
    have hP : ∀ i, Θ ∈ hι.blockPreserving (conePiece s (.inr i)) := fun i =>
      mul_mem (h.pieces.mem_blockPreserving_part _) (inv_mem (mul_mem
        (hι.mem_blockPreserving_of_disjoint hτL (by
          rcases i with i | i
          · exact Set.disjoint_left.2 fun p hp hp' => hp'.1.2 hp.1
          · exact Set.disjoint_left.2 fun p hp hp' =>
              hp'.1 (slopeCone_mono (by linarith [h.pos]) hp.1)))
        (hι.mem_blockPreserving_of_disjoint hτR (by
          rcases i with i | i
          · exact Set.disjoint_left.2 fun p hp hp' => hp'.1.2 hp.1
          · exact Set.disjoint_left.2 fun p hp hp' =>
              hp'.1 (slopeCone_mono (by linarith [h.pos]) hp.1)))))
    have hdiag : hι.IsBlockDiagonal (conePiece s) Θ := ⟨iUnion_conePiece, fun i => by
      rcases i with i | i
      · refine ⟨1, one_mem _, fun a ha => hfix a (hι.regionAlgebra_mono ?_ ha)⟩
        exact Set.inter_subset_left
      · obtain ⟨t, ht, he⟩ := h.pieces.exists_part (.inr i)
        refine ⟨t, ht, fun a ha => ?_⟩
        show τ ((τL * τR)⁻¹ a) = t a
        rw [show (τL * τR)⁻¹ a = a from hι.apply_eq_self_of_disjoint (inv_mem (mul_mem
            (hι.supportedAut_mono Set.inter_subset_left hτL)
            (hι.supportedAut_mono Set.inter_subset_left hτR))) (by
          rcases i with i | i
          · exact Set.disjoint_left.2 fun p hp hp' => hp'.1.2 hp
          · exact Set.disjoint_left.2 fun p hp hp' =>
              hp'.1 (slopeCone_mono (by linarith [h.pos]) hp)) ha]
        exact he a ha⟩
    -- the inner slopeCone is fixed, so its two halves may be cut by the horizontal axis
    let Q : Bool × (Fin 2 ⊕ Fin 4 ⊕ Fin 2) → Set (Fin 2 → ℤ) := fun x =>
      conePiece s x.2 ∩ if x.1 then upperHalf else lowerHalf
    have hQ : hι.IsBlockDiagonal Q Θ := ⟨Set.eq_univ_of_forall fun p => by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (iUnion_conePiece (s := s) ▸ Set.mem_univ p :
          p ∈ ⋃ i, conePiece s i)
        by_cases hy : p ∈ upperHalf
        · exact Set.mem_iUnion.2 ⟨(true, i), hi, hy⟩
        · exact Set.mem_iUnion.2 ⟨(false, i), hi, (mem_halves p).2.2 hy⟩, fun ⟨c, i⟩ => by
      rcases i with i | i
      · exact ⟨1, one_mem _, fun a ha => hfix a (hι.regionAlgebra_mono
          (fun p hp => hp.1.1) ha)⟩
      · obtain ⟨t, ht, he⟩ := hdiag.exists_part (.inr i)
        by_cases hne : (conePiece s (.inr i) ∩ if c then upperHalf else lowerHalf).Nonempty
        · -- a piece outside the inner slopeCone that meets a half plane lies in it
          have hsub : conePiece s (.inr i) ⊆ if c then upperHalf else lowerHalf := by
            obtain ⟨q, hq, hq'⟩ := hne
            intro p hp
            have := (conePiece_agree h.pos hp hq).2.2.2 (by
              rcases i with i | i
              · exact hp.1.2
              · exact fun h' => hp.1 (slopeCone_mono (by linarith [h.pos]) h'))
            cases c
            · exact (mem_halves p).2.2 fun h' => (mem_halves q).2.1 hq' (this.1 h')
            · exact this.2 hq'
          refine ⟨t, ?_, fun a ha => he a (hι.regionAlgebra_mono Set.inter_subset_left ha)⟩
          exact hι.supportedAut_mono (Set.subset_inter subset_rfl hsub) ht
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          refine ⟨1, one_mem _, fun a ha => hfix a (hι.regionAlgebra_mono ?_ ha)⟩
          show conePiece s (.inr i) ∩ _ ⊆ _
          rw [hne]
          exact Set.empty_subset _⟩
    refine ⟨hQ.mem_blockPreserving fun ⟨c, i⟩ => ?_, hQ.mem_blockPreserving fun ⟨c, i⟩ => ?_⟩
    · cases c
      · exact Or.inr (Set.disjoint_left.2 fun p hp => (mem_halves p).2.1 hp.2)
      · exact Or.inl Set.inter_subset_right
    · cases c
      · exact Or.inl Set.inter_subset_right
      · exact Or.inr (Set.disjoint_left.2 fun p hp hp' => (mem_halves p).2.1 hp' hp.2)
  refine StarAlgEquiv.ext fun a => DFunLike.congr_fun (hι.eq_of_eqOn_regionAlgebra
    (Γ := upperHalf) (f := ((Θ * bU : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A))
    (g := ((bU * Θ : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A)) (fun c hc => ?_) fun c hc => ?_) a
  · show Θ (bU c) = bU (Θ c)
    rw [hU c hc, hU _ (hhalf.1 c hc).1]
    exact DFunLike.congr_fun hΘb.eq c
  · replace hc : c ∈ hι.regionAlgebra lowerHalf :=
      hι.regionAlgebra_mono (fun p hp => (mem_halves p).2.2 hp) hc
    show Θ (bU c) = bU (Θ c)
    rw [hD c hc, hD _ (hhalf.2 c hc).1]

/-- The strip part commutes with the half-plane part of a symmetry that commutes with it. -/
theorem commute_strips {b bU : A ≃⋆ₐ[ℂ] A}
    (hbU : bU ∈ hι.regionPreserving) (hσb : Commute σ b)
    (hU : ∀ a ∈ hι.regionAlgebra upperHalf, bU a = b a)
    (hD : ∀ a ∈ hι.regionAlgebra lowerHalf, bU a = a) : Commute σ bU := by
  refine h.strips.commute fun i a ha => ?_
  have side : ∀ j : Fin 4, quadrant j ⊆ upperHalf ∨ quadrant j ⊆ lowerHalf := fun j => by
    fin_cases j
    · exact Or.inl Set.inter_subset_left
    · exact Or.inl Set.inter_subset_left
    · exact Or.inr Set.inter_subset_left
    · exact Or.inr Set.inter_subset_left
  have hmem := (h.strips.mem_blockPreserving_part i a ha).1
  have main : coneStrip s i ⊆ upperHalf ∨ coneStrip s i ⊆ lowerHalf → σ (bU a) = bU (σ a) := by
    rintro (hs | hs)
    · rw [hU a (hι.regionAlgebra_mono hs ha), hU _ (hι.regionAlgebra_mono hs hmem)]
      exact DFunLike.congr_fun hσb.eq a
    · rw [hD a (hι.regionAlgebra_mono hs ha), hD _ (hι.regionAlgebra_mono hs hmem)]
  rcases i with i | i | i
  · exact main ((side i).imp (Set.inter_subset_right.trans ·) (Set.inter_subset_right.trans ·))
  · exact main ((side i).imp (Set.inter_subset_right.trans ·) (Set.inter_subset_right.trans ·))
  · rw [h.outside a ha, h.outside _ (hbU _ a ha).1]

/-- **A product vector gives a frame.** -/
theorem isConeFrame {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π₀ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : π₀.IsIrreducibleRep) {Ω : H} (hΩ : ‖Ω‖ = 1)
    (hprod : ∀ Γ : Set (Fin 2 → ℤ), ∀ a ∈ hι.regionAlgebra Γ, ∀ b ∈ hι.regionAlgebra Γᶜ,
      ⟪Ω, π₀ (a * b) Ω⟫_ℂ = ⟪Ω, π₀ a Ω⟫_ℂ * ⟪Ω, π₀ b Ω⟫_ℂ)
    {θ : ℝ} (hθ : θ ≤ s / 2) :
    IsConeFrame hι (π₀.comp ((σ * τ : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A))
      (slopeCone θ ∩ leftHalf) (slopeCone θ ∩ rightHalf) := by
  obtain ⟨Θ, τL, τR, hτL, hτR, hΘ, hΘeq, -⟩ := h.exists_outer_factor
  have hirr : (π₀.comp ((σ * τ : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A)).IsIrreducibleRep :=
    ⟨hπ.1, fun T hT hinv => hπ.2 T hT fun b x hx => by
      have h' := hinv ((σ * τ).symm b) x hx
      change π₀ ((σ * τ) ((σ * τ).symm b)) x ∈ T at h'
      rwa [StarAlgEquiv.apply_symm_apply] at h'⟩
  have hout : ∀ {S : Set (Fin 2 → ℤ)}, S ⊆ slopeCone θ → ∀ f ∈ hι.supportedAut S, Commute Θ f :=
    fun hS f hf => hι.commute_of_supportedAut hΘ hf
      (Set.disjoint_left.2 fun p hp hp' => hp (slopeCone_mono hθ (hS hp')))
  have hl : σ * (τL * τR) ∈ hι.blockPreserving leftHalf ∧
      σ * (τL * τR) ∈ hι.blockPreserving leftHalfᶜ := by
    refine ⟨mul_mem (h.strips_mem_blockPreserving
        fun i => (coneStrip_subset_or_disjoint h.pos i).1 _ (by simp))
      (mul_mem (hι.mem_blockPreserving_of_subset hτL Set.inter_subset_right)
        (hι.mem_blockPreserving_of_disjoint hτR
          (Set.disjoint_left.2 fun p hp => (mem_halves p).1.1 hp.2))),
      mul_mem (h.strips_mem_blockPreserving
        fun i => (coneStrip_subset_or_disjoint h.pos i).1 _ (by simp))
      (mul_mem (hι.mem_blockPreserving_of_disjoint hτL
          (Set.disjoint_left.2 fun p hp hp' => hp' hp.2))
        (hι.mem_blockPreserving_of_subset hτR fun p hp => (mem_halves p).1.1 hp.2))⟩
  refine IsConeFrame.of_product_vector hirr (Θ := Θ) (S := leftHalfᶜ)
    (fun p hp => (mem_halves p).1.1 hp.2) (fun p hp hp' => hp' hp.2)
    (hout Set.inter_subset_left) (hout Set.inter_subset_left) hΩ fun a ha b hb => ?_
  rw [compl_compl] at hb
  have hC : Commute Θ (τL * τR) :=
    (hι.commute_of_supportedAut hΘ hτL (Set.disjoint_left.2 fun p hp hp' => hp hp'.1)).mul_right
      (hι.commute_of_supportedAut hΘ hτR (Set.disjoint_left.2 fun p hp hp' => hp hp'.1))
  have key : ∀ x, (σ * τ) (Θ.symm x) = (σ * (τL * τR)) x := fun x => by
    show σ (τ (Θ.symm x)) = σ ((τL * τR) x)
    rw [← hΘeq, hC.eq, StarAlgEquiv.mul_apply, StarAlgEquiv.apply_symm_apply]
  show ⟪Ω, π₀ ((σ * τ) (Θ.symm (b * a))) Ω⟫_ℂ =
    ⟪Ω, π₀ ((σ * τ) (Θ.symm b)) Ω⟫_ℂ * ⟪Ω, π₀ ((σ * τ) (Θ.symm a)) Ω⟫_ℂ
  simp only [key, map_mul (σ * (τL * τR))]
  exact hprod leftHalf _ (hl.1 b hb).1 _ (hl.2 a ha).1

end IsConePair

end Quantum.Lattice
