import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.SlabDiffeo
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.StraightExistence

/-!
# Bordisms with diffeomorphic slabs are equivalent

Two bordisms embedded straight between the times `0` and `1`, with the same ends, are equivalent
when their images are diffeomorphic slabs: the diffeomorphism of the slabs moves nothing near the
two times, so it carries the germs of the collars to each other.

## Main results

* `Canon.Bordism.isEquivalent_of_areSlabDiffeomorphic`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

open Canon.Manifold (halfLineCoord halfLineCoord_nonneg continuous_halfLineCoord)

variable {d R : ℕ} {M N : ClosedManifold d} {W V : UnorientedBordism M N}
  {a : M.carrier → ℕ → ℝ} {b : N.carrier → ℕ → ℝ} {η η' : ℝ}
  {ι : W.carrier → (ℕ → ℝ) × ℝ} {κ : V.carrier → (ℕ → ℝ) × ℝ}

/-- A point of the unit slab in `ℝ^R`, read in `ℝ^∞` times the times. -/
private def unitPlace (e : (Fin R → ℝ) × (Fin 1 → ℝ)) : (ℕ → ℝ) × ℝ :=
  (extendByZero e.1, e.2 0)

/-- The coordinates in the unit slab of a point of `ℝ^∞` times the times. -/
private def unitCoord (R : ℕ) (q : (ℕ → ℝ) × ℝ) : (Fin R → ℝ) × (Fin 1 → ℝ) :=
  ((truncate R q).1, fun _ ↦ q.2)

private theorem unitPlace_unitCoord {q : (ℕ → ℝ) × ℝ} (hq : ∀ j, R ≤ j → q.1 j = 0) :
    unitPlace (unitCoord R q) = q := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  by_cases hj : j < R
  · simp [unitPlace, unitCoord, extendByZero, truncate, hj]
  · simp [unitPlace, unitCoord, extendByZero, hj, hq j (not_lt.1 hj)]

private theorem unitCoord_unitPlace (e : (Fin R → ℝ) × (Fin 1 → ℝ)) :
    unitCoord R (unitPlace e) = e := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
  · simp [unitPlace, unitCoord, extendByZero, truncate]
  · rw [Subsingleton.elim i 0]
    rfl

/-- A map into the image of a straight embedding is a smooth map into the bordism if it is one
into the slab. -/
private theorem contMDiff_of_unitPlace_eq (hκ : IsStraight V a b 0 1 η' κ)
    {φ : W.carrier → V.carrier}
    {g : W.carrier → (Fin R → ℝ) × (Fin 1 → ℝ)}
    (hg : ContMDiff (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × (Fin 1 → ℝ)) ∞ g)
    (h : ∀ w, κ (φ w) = unitPlace (g w)) : ContMDiff (collarModel d) (collarModel d) ∞ φ := by
  obtain ⟨S, -, hS⟩ := hκ.exists_isSmoothEmbedding
  let L : (Fin R → ℝ) × (Fin 1 → ℝ) → (Fin S → ℝ) × ℝ := fun e ↦ truncate S (unitPlace e)
  have hL : ContDiff ℝ ∞ L := by
    refine ContDiff.prodMk (contDiff_pi.2 fun j ↦ ?_) (by unfold unitPlace; fun_prop)
    by_cases hj : (j : ℕ) < R
    · simp only [unitPlace, extendByZero, hj, dif_pos]
      fun_prop
    · simp only [unitPlace, extendByZero, hj, dif_neg, not_false_eq_true]
      exact contDiff_const
  have hcomp : ContMDiff (collarModel d) 𝓘(ℝ, (Fin S → ℝ) × ℝ) ∞
      ((fun v ↦ ((fun j : Fin S ↦ (κ v).1 j), (κ v).2)) ∘ φ) :=
    (hL.contMDiff.comp hg).congr fun w ↦ congrArg (truncate S) (h w)
  exact (ContMDiff.iff_comp_isImmersion hS.isImmersion).2
    ⟨hS.isEmbedding.continuous_iff.2 hcomp.continuous, hcomp⟩

/-- Straight embeddings between the times `0` and `1` with diffeomorphic slabs as images are
embeddings of equivalent bordisms. -/
theorem isEquivalent_of_areSlabDiffeomorphic (h : IsStraight W a b 0 1 η ι)
    (h' : IsStraight V a b 0 1 η' κ) (hi : IsImmersedIn W R ι) (hi' : IsImmersedIn V R κ)
    {X Y : Set ((Fin R → ℝ) × (Fin 1 → ℝ))}
    (hX : ∀ e : (Fin R → ℝ) × (Fin 1 → ℝ),
      (extendByZero e.1, e.2 0) ∈ range ι ↔ e.2 0 ∈ Icc (0 : ℝ) 1 ∧ e ∈ X)
    (hY : ∀ e : (Fin R → ℝ) × (Fin 1 → ℝ),
      (extendByZero e.1, e.2 0) ∈ range κ ↔ e.2 0 ∈ Icc (0 : ℝ) 1 ∧ e ∈ Y)
    (hXY : AreSlabDiffeomorphic X Y) : W.IsEquivalent V := by
  obtain ⟨Θ, δ, hδ, hΘ, hΘ', hsrc, himage, hfix, -⟩ := hXY
  let u : W.carrier → (Fin R → ℝ) × (Fin 1 → ℝ) := fun w ↦ unitCoord R (ι w)
  let v : V.carrier → (Fin R → ℝ) × (Fin 1 → ℝ) := fun z ↦ unitCoord R (κ z)
  have hu : ∀ w, u w ∈ X ∩ {e | e.2 0 ∈ Icc (0 : ℝ) 1} := fun w ↦
    ((hX (u w)).1 ⟨w, (unitPlace_unitCoord (hi.eq_zero w)).symm⟩).symm
  have hv : ∀ z, v z ∈ Y ∩ {e | e.2 0 ∈ Icc (0 : ℝ) 1} := fun z ↦
    ((hY (v z)).1 ⟨z, (unitPlace_unitCoord (hi'.eq_zero z)).symm⟩).symm
  have hsmooth : ∀ {Z : UnorientedBordism M N} {f : Z.carrier → (ℕ → ℝ) × ℝ},
      IsImmersedIn Z R f → ContMDiff (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × (Fin 1 → ℝ)) ∞
        fun z ↦ unitCoord R (f z) := fun {Z f} hf ↦ by
    have hc : ContDiff ℝ ∞ fun q : (Fin R → ℝ) × ℝ ↦ (q.1, fun _ : Fin 1 ↦ q.2) := by fun_prop
    exact hc.contMDiff.comp hf.contMDiff
  have hφ : ∀ w, ∃ z, κ z = unitPlace (Θ (u w)) := fun w ↦ by
    obtain ⟨hY', ht⟩ := himage.le (mem_image_of_mem Θ (hu w))
    exact (hY _).2 ⟨ht, hY'⟩
  have hψ : ∀ z, v z ∈ Θ.target ∧ ∃ w, ι w = unitPlace (Θ.symm (v z)) := fun z ↦ by
    obtain ⟨e, he, hez⟩ := himage.ge (hv z)
    rw [← hez]
    refine ⟨Θ.map_source (hsrc he), ?_⟩
    rw [Θ.left_inv (hsrc he)]
    exact (hX _).2 he.symm
  choose φ hφ using hφ
  choose hvt ψ hψ using hψ
  have hφs : ContMDiff (collarModel d) (collarModel d) ∞ φ := contMDiff_of_unitPlace_eq h'
    (hΘ.contMDiffOn.comp_contMDiff (hsmooth hi) fun w ↦ hsrc (hu w)) hφ
  have hψs : ContMDiff (collarModel d) (collarModel d) ∞ ψ := contMDiff_of_unitPlace_eq h
    (hΘ'.contMDiffOn.comp_contMDiff (hsmooth hi') hvt) hψ
  have hψφ : LeftInverse ψ φ := fun w ↦ h.injective (by
    rw [hψ, show v (φ w) = Θ (u w) from (congrArg _ (hφ w)).trans (unitCoord_unitPlace _),
      Θ.left_inv (hsrc (hu w))]
    exact unitPlace_unitCoord (hi.eq_zero w))
  have hφψ : RightInverse ψ φ := fun z ↦ h'.injective (by
    rw [hφ, show u (ψ z) = Θ.symm (v z) from (congrArg _ (hψ z)).trans (unitCoord_unitPlace _),
      Θ.right_inv (hvt z)]
    exact unitPlace_unitCoord (hi'.eq_zero z))
  -- near either time nothing is moved, and both embeddings run straight along the collars
  have hgerm : ∀ {Z : ClosedManifold d} {j : Z.Collar → W.carrier} {j' : Z.Collar → V.carrier}
      {e : Z.carrier → ℕ → ℝ} {t₀ σ : ℝ},
      (∀ p : Z.Collar, halfLineCoord p.2 < η → ι (j p) = (e p.1, t₀ + σ * halfLineCoord p.2)) →
      (∀ p : Z.Collar, halfLineCoord p.2 < η' → κ (j' p) = (e p.1, t₀ + σ * halfLineCoord p.2)) →
      (∀ t, 0 ≤ t → t < δ → t₀ + σ * t ≤ δ ∨ 1 - δ ≤ t₀ + σ * t) →
      ∀ x, φ ∘ j =ᶠ[𝓝 (x, 0)] j' := by
    intro Z j j' e t₀ σ hj hj' hband x
    filter_upwards [(isOpen_Iio.preimage (continuous_halfLineCoord.comp
      continuous_snd)).mem_nhds (show halfLineCoord ((x, 0) : Z.Collar).2 < min (min η η') δ by
        simpa using lt_min (lt_min h.pos h'.pos) hδ)] with p hp
    simp only [mem_preimage, comp_apply, mem_Iio, lt_min_iff] at hp
    refine h'.injective ?_
    show κ (φ (j p)) = κ (j' p)
    rw [hφ, hfix _ (hu _) (by
      simpa [u, unitCoord, hj p hp.1.1] using hband _ (halfLineCoord_nonneg _) hp.2),
      unitPlace_unitCoord (hi.eq_zero _), hj p hp.1.1, hj' p hp.1.2]
  exact ⟨⟨⟨φ, ψ, hψφ, hφψ⟩, hφs, hψs⟩,
    hgerm (t₀ := 0) (σ := 1) (fun p hp ↦ by rw [h.straight_in p hp, one_mul])
      (fun p hp ↦ by rw [h'.straight_in p hp, one_mul]) fun t _ ht ↦ .inl (by linarith),
    hgerm (t₀ := 1) (σ := -1)
      (fun p hp ↦ by rw [h.straight_out p hp, neg_one_mul, sub_eq_add_neg])
      (fun p hp ↦ by rw [h'.straight_out p hp, neg_one_mul, sub_eq_add_neg])
      fun t _ ht ↦ .inr (by linarith)⟩

end Canon.Bordism
