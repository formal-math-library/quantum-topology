import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Basic

/-!
# The half twists of a word along a collar

Above each level of a word the collar is turned by the half twist of the tube of its band. The
composite is the identity below the word, is the inverse of the composite twist above it, and is a
diffeomorphism off the cores, which are the only places where it is not smooth.

## Main definitions

* `raise C k`: the collar moved up by `k`;
* `halfTurn C b k`: the half twist of the tube of a band at level `k`;
* `wordTurn C k w`: the composite of the half twists of a word from level `k` on.

## Main results

* `wordTurn_apply_of_lt`, `wordTurn_apply_of_gt`: the composite below and above the word;
* `wordTurn_regular`: it is an orientation-preserving local diffeomorphism off the cores.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

open Link (tubeCover surjective_tubeCover)
open RegluingTwist (halfTwist levelTwist lowerRegion upperRegion halfTwist_of_notMem_lower
  halfTwist_of_notMem_upper)

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
  {C : F × ℝ → A}

/-- The collar moved up by `k`. -/
def raise (C : F × ℝ → A) (k : ℝ) (z : F × ℝ) : A := C (z.1, k + z.2)

/-- A collar moved up is a collar. -/
theorem IsCollar.raise (hC : IsCollar C) (k : ℝ) : IsCollar (raise C k) := by
  let P : (F × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯ (F × ℝ) :=
    (Diffeomorph.refl (𝓡 2) F ∞).prodCongr
      { toEquiv := Equiv.addLeft k
        contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
        contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
  refine ⟨fun z => (P.isLocalDiffeomorph z).comp _ _ (hC.isLocalDiffeomorph _),
    hC.injective.comp P.injective, fun a => ?_⟩
  have e : Canon.raise C k '' (univ ×ˢ Ici a) = C '' (univ ×ˢ Ici (k + a)) := by
    ext y
    constructor
    · rintro ⟨⟨p, s⟩, ⟨-, hs : a ≤ s⟩, rfl⟩
      exact ⟨(p, k + s), ⟨mem_univ _, show k + a ≤ k + s by linarith⟩, rfl⟩
    · rintro ⟨⟨p, s⟩, ⟨-, hs : k + a ≤ s⟩, rfl⟩
      exact ⟨(p, s - k), ⟨mem_univ _, show a ≤ s - k by linarith⟩, by simp [Canon.raise]⟩
  exact e ▸ hC.isClosed_ends _

variable (b : SignedBand F) (k : ℕ)

/-- The half twist of the tube of a band at level `k`, against the sense of the band. -/
def halfTurn (C : F × ℝ → A) (b : SignedBand F) (k : ℕ) : A → A :=
  fibreTurn (bandTube (raise C k) b.band) (halfTwist (-b.sign))

/-- The composite of the half twists of a word, its first letter at level `k`. -/
def wordTurn (C : F × ℝ → A) : ℕ → List (SignedBand F) → A → A
  | _, [] => id
  | k, b :: w => halfTurn C b k ∘ wordTurn C (k + 1) w

variable (hC : IsCollar C)
include hC

/-- The tube of a band at a level is an open embedding. -/
theorem IsCollar.isOpenEmbedding_bandTube :
    IsOpenEmbedding (bandTube (Canon.raise C k) b.band) :=
  IsLocalHomeomorph.isOpenEmbedding_of_injective
    (isLocalDiffeomorph_bandTube (hC.raise _) b.isAnnularBand).isLocalHomeomorph
    (injective_bandTube (hC.raise _) b.isAnnularBand)

/-- The part of the tube where the half twist moves is closed. -/
theorem IsCollar.isClosed_bandTube_lowerRegion [T2Space F] :
    IsClosed (bandTube (Canon.raise C k) b.band '' (univ ×ˢ lowerRegion)) := by
  have e : lowerRegion =
      {x : ℂ | x.re ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∧ x.im ∈ Ici (-(1 / 2) : ℝ)} := by
    ext x
    simp [lowerRegion, abs_le]
  rw [e, image_bandTube b.isAnnularBand]
  exact (hC.raise _).isClosed_image ((b.isAnnularBand.isCompact_image _ _).isClosed.prod
    isClosed_Ici) fun q hq => ⟨mem_univ _, hq.2⟩

/-- Below its level the half twist is the identity. -/
theorem halfTurn_of_notMem {a : A} (ha : a ∉ C '' (univ ×ˢ Ici ((k : ℝ) - 1 / 2))) :
    halfTurn C b k a = a := by
  refine fibreTurn_eq_self (injective_bandTube (hC.raise _) b.isAnnularBand)
    (fun x hx => halfTwist_of_notMem_lower (-b.sign) hx) ?_
  rintro ⟨q, ⟨-, -, hq : -(1 / 2) ≤ q.2.im⟩, rfl⟩
  obtain ⟨p, rfl⟩ := surjective_tubeCover q
  refine ha ⟨(b.band (p.1, p.2.re), k + p.2.im), ⟨mem_univ _, ?_⟩,
    (bandTube_tubeCover (C := Canon.raise C k) b.isAnnularBand p).symm⟩
  change (k : ℝ) - 1 / 2 ≤ k + p.2.im
  change -(1 / 2) ≤ p.2.im at hq
  linarith

/-- A unit above its level the half twist is the twist against the sense of the band. -/
theorem halfTurn_apply_of_gt [T2Space F] {p : F} {t : ℝ} (ht : k + 1 < t) :
    halfTurn C b k (C (p, t)) = C (b.inverse.twist p, t) := by
  have hinj := injective_bandTube (hC.raise (k : ℝ)) b.isAnnularBand
  have e : C (p, t) = Canon.raise C k (p, t - k) := by simp [Canon.raise]
  have h : fibreTurn (bandTube (Canon.raise C k) b.band) (levelTwist (-b.sign)) (C (p, t)) =
      C (b.inverse.twist p, t) := by
    rw [e, fibreTurn_bandTube (hC.raise _) b.isAnnularBand]
    simp only [Canon.raise, add_sub_cancel]
    rfl
  rw [← h]
  by_cases hr : C (p, t) ∈ range (bandTube (Canon.raise C k) b.band)
  · obtain ⟨q, hq⟩ := hr
    obtain ⟨q, rfl⟩ := surjective_tubeCover q
    have hs : (k : ℝ) + q.2.im = t :=
      congrArg Prod.snd
        (hC.injective ((bandTube_tubeCover (C := Canon.raise C k) b.isAnnularBand q).symm.trans hq))
    rw [← hq, halfTurn, fibreTurn_apply hinj, fibreTurn_apply hinj,
      halfTwist_of_notMem_upper (-b.sign) fun hu => ?_]
    have : q.2.im ≤ 1 := hu.2
    linarith
  · rw [halfTurn, fibreTurn_of_notMem hr, fibreTurn_of_notMem hr]

/-- The half twist keeps each level. -/
theorem exists_halfTurn_apply (p : F) (t : ℝ) : ∃ q, halfTurn C b k (C (p, t)) = C (q, t) := by
  by_cases hr : C (p, t) ∈ range (bandTube (Canon.raise C k) b.band)
  · obtain ⟨q, hq⟩ := hr
    obtain ⟨⟨u, x⟩, rfl⟩ := surjective_tubeCover q
    have hs : (k : ℝ) + x.im = t :=
      congrArg Prod.snd
        (hC.injective
          ((bandTube_tubeCover (C := Canon.raise C k) b.isAnnularBand (u, x)).symm.trans hq))
    obtain ⟨⟨u', x'⟩, hu⟩ :=
      surjective_tubeCover ((tubeCover (u, x)).1 * halfTwist (-b.sign) x, x)
    obtain rfl : x' = x := congrArg Prod.snd hu
    refine ⟨b.band (u', x'.re), ?_⟩
    rw [← hq, halfTurn, fibreTurn_apply (injective_bandTube (hC.raise _) b.isAnnularBand)]
    change bandTube _ _ ((tubeCover (u, x')).1 * halfTwist (-b.sign) x', x') = _
    rw [← hu, bandTube_tubeCover b.isAnnularBand, Canon.raise, hs]
  · exact ⟨p, fibreTurn_of_notMem hr⟩

/-- The half twist is a bijection. -/
theorem bijective_halfTurn : Bijective (halfTurn C b k) := by
  have hinj := injective_bandTube (hC.raise (k : ℝ)) b.isAnnularBand
  refine bijective_iff_has_inverse.2 ⟨fibreTurn (bandTube (Canon.raise C k) b.band)
    (halfTwist (-b.sign))⁻¹, fun a => ?_, fun a => ?_⟩
  · rw [halfTurn, fibreTurn_fibreTurn hinj, mul_inv_cancel, fibreTurn_one hinj]
  · rw [halfTurn, fibreTurn_fibreTurn hinj, inv_mul_cancel, fibreTurn_one hinj]

/-- Off its core the half twist is a local diffeomorphism preserving orientations. -/
theorem halfTurn_regular [T2Space F] [IsManifold (𝓡 3) ∞ A] (o : ManifoldOrientation (𝓡 3) A)
    {a : A}
    (ha : a ∉ C '' (b.core.range ×ˢ {(k : ℝ)})) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (halfTurn C b k) a ∧
      PreservesOrientationAt o o (halfTurn C b k) a := by
  have he := hC.isOpenEmbedding_bandTube b k
  have hl := isLocalDiffeomorph_bandTube (hC.raise (k : ℝ)) b.isAnnularBand
  have hm : ∀ q, bandTube (Canon.raise C k) b.band q = a → q.2 ∈ ({0}ᶜ : Set ℂ) := by
    rintro q rfl (h0 : q.2 = 0)
    obtain ⟨⟨u, x⟩, rfl⟩ := surjective_tubeCover q
    obtain rfl : x = 0 := h0
    refine ha ⟨(b.band (u, 0), k), ⟨⟨u, rfl⟩, rfl⟩, ?_⟩
    rw [bandTube_tubeCover b.isAnnularBand]
    simp [Canon.raise]
  refine ⟨isLocalDiffeomorphAt_fibreTurn he hl (hC.isClosed_bandTube_lowerRegion b k)
    (fun x hx => halfTwist_of_notMem_lower (-b.sign) hx) isOpen_compl_singleton
    (RegluingTwist.contMDiffOn_halfTwist _) hm,
    preservesOrientationAt_fibreTurn he hl (hC.isClosed_bandTube_lowerRegion b k)
      (fun x hx => halfTwist_of_notMem_lower (-b.sign) hx) isOpen_compl_singleton
      (RegluingTwist.contMDiffOn_halfTwist _) o
      (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 0).2
      ⟨1, by simp, fun h => by simp [lowerRegion] at h; norm_num at h⟩ hm⟩

omit b

/-- The composite is a bijection. -/
theorem bijective_wordTurn : ∀ (k : ℕ) (w : List (SignedBand F)), Bijective (wordTurn C k w)
  | _, [] => bijective_id
  | k, b :: w => (bijective_halfTurn b k hC).comp (bijective_wordTurn (k + 1) w)

omit hC [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A] in
/-- The composite of a joined word. -/
theorem wordTurn_append : ∀ (k : ℕ) (v w : List (SignedBand F)),
    wordTurn C k (v ++ w) = wordTurn C k v ∘ wordTurn C (k + v.length) w
  | k, [], w => by simp [wordTurn]
  | k, b :: v, w => by
    rw [List.cons_append, wordTurn, wordTurn, wordTurn_append (k + 1) v w, comp_assoc,
      List.length_cons, show k + 1 + v.length = k + (v.length + 1) by ring]

/-- Below the word the composite is the identity. -/
theorem wordTurn_of_notMem : ∀ (k : ℕ) (w : List (SignedBand F)) {a : A},
    a ∉ C '' (univ ×ˢ Ici ((k : ℝ) - 1 / 2)) → wordTurn C k w a = a
  | _, [], _, _ => rfl
  | k, b :: w, a, ha => by
    have h : a ∉ C '' (univ ×ˢ Ici (((k + 1 : ℕ) : ℝ) - 1 / 2)) := fun h =>
      ha (image_mono (Set.prod_mono Subset.rfl (Ici_subset_Ici.2 (by push_cast; linarith))) h)
    rw [wordTurn, comp_apply, wordTurn_of_notMem (k + 1) w h, halfTurn_of_notMem b k hC ha]

/-- Below the word the composite fixes the collar. -/
theorem wordTurn_apply_of_lt (k : ℕ) (w : List (SignedBand F)) {p : F} {t : ℝ}
    (ht : t < k - 1 / 2) : wordTurn C k w (C (p, t)) = C (p, t) := by
  refine wordTurn_of_notMem hC k w fun h => ?_
  rw [hC.injective.mem_set_image] at h
  exact absurd ht (not_lt.2 h.2)

/-- The composite keeps each level. -/
theorem exists_wordTurn_apply : ∀ (k : ℕ) (w : List (SignedBand F)) (p : F) (t : ℝ),
    ∃ q, wordTurn C k w (C (p, t)) = C (q, t)
  | _, [], p, _ => ⟨p, rfl⟩
  | k, b :: w, p, t => by
    obtain ⟨q, hq⟩ := exists_wordTurn_apply (k + 1) w p t
    simpa [wordTurn, hq] using exists_halfTurn_apply b k hC q t

/-- Above the word the composite is the inverse of the composite twist. -/
theorem wordTurn_apply_of_gt [T2Space F] : ∀ (k : ℕ) (w : List (SignedBand F)) {p : F} {t : ℝ},
    (k : ℝ) + w.length < t →
      wordTurn C k w (C (p, t)) = C ((TwistWord.toDiffeomorph w).symm p, t)
  | _, [], _, _, _ => rfl
  | k, b :: w, p, t, ht => by
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ht
    have h := wordTurn_apply_of_gt (k + 1) w (p := p) (t := t) (by push_cast; linarith)
    rw [wordTurn, comp_apply, h, halfTurn_apply_of_gt b k hC (by
      linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)])]
    rfl

/-- Off the cores the composite is a local diffeomorphism preserving orientations. -/
theorem wordTurn_regular [T2Space F] [IsManifold (𝓡 3) ∞ A] (o : ManifoldOrientation (𝓡 3) A) :
    ∀ (k : ℕ) (w : List (SignedBand F)) {a : A},
      (∀ i : Fin w.length, a ∉ C '' (w[i].core.range ×ˢ {(k : ℝ) + (i : ℕ)})) →
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (wordTurn C k w) a ∧
          PreservesOrientationAt o o (wordTurn C k w) a
  | _, [], a, _ => ⟨(Diffeomorph.refl (𝓡 3) A ∞).isLocalDiffeomorph a, preservesOrientationAt_id a⟩
  | k, b :: w, a, ha => by
    obtain ⟨hl, ho⟩ := wordTurn_regular o (k + 1) w (a := a) fun i h => ha i.succ (by
      simpa [add_assoc, add_comm (1 : ℝ)] using h)
    have hb : wordTurn C (k + 1) w a ∉ C '' (b.core.range ×ˢ {(k : ℝ)}) := by
      rintro ⟨⟨p, t⟩, ⟨hp, rfl : t = k⟩, e⟩
      have h := wordTurn_apply_of_lt hC (k + 1) w (p := p) (t := k) (by push_cast; linarith)
      obtain rfl : a = C (p, k) :=
        (bijective_wordTurn hC (k + 1) w).1 (e.symm.trans h.symm)
      exact ha ⟨0, by simp⟩ ⟨(p, k), ⟨hp, by simp⟩, rfl⟩
    obtain ⟨hl', ho'⟩ := halfTurn_regular b k hC o hb
    exact ⟨hl.comp _ _ hl',
      ho'.comp ho (hl'.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))⟩

end Canon
