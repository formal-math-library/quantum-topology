/-
Parametrisations of relative framed links with the same core points.
-/
import Canon.Lemmas.Skein.Fibred.ChartFamily
import Canon.Lemmas.Skein.RelFibred.CoreMatching
import Canon.Lemmas.Skein.RelFibred.Junction

/-!
# Parametrisations of relative framed links with the same core points

Let `(b, a)` and `(b', a')` parametrise two relative framed links with the same set of core
points (`Skein.relCoreSet`): the two links are framings of one system of closed curves and
arcs.  The centre lines of the two parametrisations correspond to each other
(`Skein.IsRelLinkParam.exists_equiv_of_relCoreSet_eq`).  If moreover the rectangles of both
links are collared by the same maps near their ends, the second link has a parametrisation with
the centre lines of the first, parametrised in the same way, and the same rectangles near the
ends (`Skein.IsRelLinkParam.exists_isRelLinkParam_of_relCoreSet_eq`):

* the closed bands are read in the parameters of the closed curves of the first link
  (`Skein.Fibred.exists_bands_of_iUnion_range_eq`);
* a rectangle whose centre line is a centre line of the first link run through backwards is
  turned by a half turn of the parameter rectangle (`Skein.IsRelLinkParam.rectFlip`);
* two embedded arcs with one image which agree near their ends differ by an increasing
  diffeomorphism, the identity near the ends (`Skein.RelFibred.exists_arc_reparam`), and the
  rectangle is read through it (`Skein.IsRelLinkParam.of_rectMaps`).

The collars are any maps `κ i` with different base points, for instance the collars of
rectangles collared at charts of a surface.

## Main results

* `Skein.IsRelLinkParam.of_bandSet_eq`: other closed bands with the same union.
* `Skein.IsRelLinkParam.exists_rectFlip_eq_of_centreLine_image_eq`: collared rectangles with the
  same centre line agree on their collars, up to the direction.
* `Skein.IsRelLinkParam.exists_isRelLinkParam_of_relCoreSet_eq`: the parametrisation of the
  second link with the centre lines of the first.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {n m n' m' : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
  {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}

/-- **Other closed bands with the same union.**  The closed bands of a parametrised relative
framed link can be replaced by any family of bands sweeping out the same set. -/
theorem IsRelLinkParam.of_bandSet_eq (h : IsRelLinkParam I N ξ b a) {β : Fin n' → ℝ × ℝ → W}
    (hβ : IsBandFamily I β) (hset : bandSet β = bandSet b) : IsRelLinkParam I N ξ β a := by
  have key : ∀ i s t, |t| ≤ 1 → ∃ i' s' t', |t'| ≤ 1 ∧ b i' (s', t') = β i (s, t) := by
    intro i s t ht
    have h1 : β i (s, t) ∈ bandSet b := by
      rw [← hset]
      exact ⟨i, s, t, ht, rfl⟩
    exact h1
  refine ⟨hβ, fun i s t ht => ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun i j s t ht p hp => ?_,
    h.2.2.2.2.2.2⟩
  · obtain ⟨i', s', t', ht', heq⟩ := key i s t ht
    rw [← heq]
    exact h.2.1 i' s' t' ht'
  · obtain ⟨i', s', t', ht', heq⟩ := key i s t ht
    rw [← heq]
    exact h.2.2.2.2.2.1 i' j s' t' ht' p hp

/-- **Collared rectangles with the same centre line.**  Let two rectangles of two parametrised
relative framed links have centre lines with the same image, and let both be collared by maps
`κ i` with different base points.  Then on the collars the second rectangle is the first, or it
is the first run through backwards. -/
theorem IsRelLinkParam.exists_rectFlip_eq_of_centreLine_image_eq (h : IsRelLinkParam I N ξ b a)
    (h' : IsRelLinkParam I N ξ b' a') {κ : Fin k → ℝ × ℝ → W} {δ : ℝ} (hδ : 0 < δ)
    (hκ0 : ∀ i i', κ i (0, 0) = κ i' (0, 0) → i = i') {j : Fin m} {j' : Fin m'}
    (hκ : ∃ i i', ∀ σ ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
      a j (σ, t) = κ i (σ, -t) ∧ a j (1 - σ, t) = κ i' (σ, t))
    (hκ' : ∃ i i', ∀ σ ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
      a' j' (σ, t) = κ i (σ, -t) ∧ a' j' (1 - σ, t) = κ i' (σ, t))
    (himg : (fun s : ℝ => a' j' (s, 0)) '' Icc (0 : ℝ) 1 ⊆
      (fun s : ℝ => a j (s, 0)) '' Icc (0 : ℝ) 1) :
    ∃ r : Bool, ∀ σ ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
      a' j' (KRel.rectFlip r (σ, t)) = a j (σ, t) ∧
        a' j' (KRel.rectFlip r (1 - σ, t)) = a j (1 - σ, t) := by
  obtain ⟨i, i', hi⟩ := hκ
  obtain ⟨i₁, i₁', hi₁⟩ := hκ'
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hneg : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → -t ∈ Icc (-1 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h0δ : (0 : ℝ) ∈ Icc (0 : ℝ) δ := ⟨le_rfl, hδ.le⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, ((s, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun s hs => ⟨hs, hz⟩
  -- the ends of the two centre lines
  have e0 : a j (0, 0) = κ i (0, 0) := by
    rw [(hi 0 h0δ 0 hz).1, neg_zero]
  have e1 : a j (1, 0) = κ i' (0, 0) := by
    have h2 := (hi 0 h0δ 0 hz).2
    rwa [sub_zero] at h2
  have e0' : a' j' (0, 0) = κ i₁ (0, 0) := by
    rw [(hi₁ 0 h0δ 0 hz).1, neg_zero]
  have e1' : a' j' (1, 0) = κ i₁' (0, 0) := by
    have h2 := (hi₁ 0 h0δ 0 hz).2
    rwa [sub_zero] at h2
  -- an end of the second centre line is an end of the first
  have key : ∀ s ∈ Icc (0 : ℝ) 1, s = 0 ∨ s = 1 →
      a' j' (s, 0) = a j (0, 0) ∨ a' j' (s, 0) = a j (1, 0) := by
    intro s hs hs01
    obtain ⟨u, hu, hus⟩ := himg (mem_image_of_mem _ hs)
    have hus' : a j (u, 0) = a' j' (s, 0) := hus
    have hB : a j (u, 0) ∈ regionBoundary I N := by
      rw [hus']
      exact (h'.2.2.2.2.2.2.1 j' _ (hline s hs)).2.2 hs01
    rcases (h.2.2.2.2.2.2.1 j _ (hline u hu)).2.1 hB with hu0 | hu1
    · have hu0' : u = 0 := hu0
      exact Or.inl (by rw [← hus', hu0'])
    · have hu1' : u = 1 := hu1
      exact Or.inr (by rw [← hus', hu1'])
  have hne : a' j' (0, 0) ≠ a' j' (1, 0) := fun heq =>
    zero_ne_one (congrArg Prod.fst
      (h'.2.2.2.2.1 j' j' _ (hline 0 h0) _ (hline 1 h1) heq).2)
  rcases key 0 h0 (Or.inl rfl) with hc | hc
  · -- the same direction
    have hc1 : a' j' (1, 0) = a j (1, 0) :=
      (key 1 h1 (Or.inr rfl)).resolve_left fun h2 => hne (hc.trans h2.symm)
    have hi0 : i₁ = i := hκ0 _ _ (e0'.symm.trans (hc.trans e0))
    have hi1 : i₁' = i' := hκ0 _ _ (e1'.symm.trans (hc1.trans e1))
    subst hi0 hi1
    refine ⟨false, fun σ hσ t ht => ?_⟩
    rw [KRel.rectFlip_false, KRel.rectFlip_false]
    exact ⟨((hi₁ σ hσ t ht).1).trans ((hi σ hσ t ht).1).symm,
      ((hi₁ σ hσ t ht).2).trans ((hi σ hσ t ht).2).symm⟩
  · -- opposite directions
    have hc1 : a' j' (1, 0) = a j (0, 0) :=
      (key 1 h1 (Or.inr rfl)).resolve_right fun h2 => hne (hc.trans h2.symm)
    have hi0 : i₁ = i' := hκ0 _ _ (e0'.symm.trans (hc.trans e1))
    have hi1 : i₁' = i := hκ0 _ _ (e1'.symm.trans (hc1.trans e0))
    subst hi0 hi1
    refine ⟨true, fun σ hσ t ht => ?_⟩
    rw [KRel.rectFlip_true, KRel.rectFlip_true]
    refine ⟨((hi₁ σ hσ (-t) (hneg ht)).2).trans ((hi σ hσ t ht).1).symm, ?_⟩
    have h2 := (hi₁ σ hσ (-t) (hneg ht)).1
    rw [neg_neg] at h2
    change a' j' (1 - (1 - σ), -t) = a j (1 - σ, t)
    rw [sub_sub_cancel]
    exact h2.trans ((hi σ hσ t ht).2).symm

/-- **(U-match) Parametrisations with the same cores.**  Let two parametrised relative framed
links have the same set of core points, and let their rectangles be collared by the same maps
`κ i` near their ends.  Then the second link has a parametrisation, by as many closed bands and
rectangles as the first, with the same centre lines as the first and the same rectangles near
the ends. -/
theorem IsRelLinkParam.exists_isRelLinkParam_of_relCoreSet_eq {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) (h' : IsRelLinkParam I N ξ b' a')
    (hcore : relCoreSet b' a' = relCoreSet b a) {κ : Fin k → ℝ × ℝ → W} {δ : ℝ} (hδ : 0 < δ)
    (hκ0 : ∀ i i', κ i (0, 0) = κ i' (0, 0) → i = i')
    (hκ : ∀ j, ∃ i i', ∀ σ ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
      a j (σ, t) = κ i (σ, -t) ∧ a j (1 - σ, t) = κ i' (σ, t))
    (hκ' : ∀ j, ∃ i i', ∀ σ ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
      a' j (σ, t) = κ i (σ, -t) ∧ a' j (1 - σ, t) = κ i' (σ, t)) :
    ∃ (b'' : Fin n → ℝ × ℝ → W) (a'' : Fin m → ℝ × ℝ → W) (δ' : ℝ), 0 < δ' ∧
      IsRelLinkParam I N ξ b'' a'' ∧ bandSet b'' ∪ arcSet a'' = bandSet b' ∪ arcSet a' ∧
      (∀ i s, b'' i (s, 0) = b i (s, 0)) ∧
      (∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, a'' j (σ, 0) = a j (σ, 0)) ∧
      ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, σ ≤ δ' ∨ 1 - δ' ≤ σ → ∀ t ∈ Icc (-1 : ℝ) 1,
        a'' j (σ, t) = a j (σ, t) := by
  obtain ⟨σc, τ, hσc, hτ⟩ := h.exists_equiv_of_relCoreSet_eq h' hcore.symm
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the size of the collars on which the changes of parameter are the identity
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min δ (1 / 4) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    exact lt_min hδ (by norm_num)
  have hη' : η < 1 / 2 := by
    rw [hηdef]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hηδ : η ≤ δ := by
    rw [hηdef]
    exact min_le_left _ _
  -- the closed bands of the second link in the parameters of the first
  have hU : (⋃ i, range fun s : ℝ => b' i (s, 0)) = ⋃ i, range fun s : ℝ => b i (s, 0) := by
    refine subset_antisymm (iUnion_subset fun i' => ?_) (iUnion_subset fun i => ?_)
    · have h1 := hσc (σc.symm i')
      rw [σc.apply_symm_apply] at h1
      rw [← h1]
      exact subset_iUnion (fun i => range fun s : ℝ => b i (s, 0)) (σc.symm i')
    · rw [hσc i]
      exact subset_iUnion (fun i => range fun s : ℝ => b' i (s, 0)) (σc i)
  obtain ⟨b'', hb'', hset, hcoreb⟩ := Fibred.exists_bands_of_iUnion_range_eq
    (Fibred.isCoreSystem_of_isBandFamily h'.1) (Fibred.isCoreSystem_of_isBandFamily h.1) hU h'.1
    fun _ _ => rfl
  -- the rectangles of the second link, run through in the direction of those of the first
  have hflip : ∀ j, ∃ r : Bool, ∀ σ ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
      a' (τ j) (KRel.rectFlip r (σ, t)) = a j (σ, t) ∧
        a' (τ j) (KRel.rectFlip r (1 - σ, t)) = a j (1 - σ, t) := fun j =>
    h.exists_rectFlip_eq_of_centreLine_image_eq h' hδ hκ0 (hκ j) (hκ' (τ j)) (hτ j).ge
  choose r hr using hflip
  set a₁ : Fin m' → ℝ × ℝ → W := fun j' p => a' j' (KRel.rectFlip (r (τ.symm j')) p) with ha₁
  have h₁ : IsRelLinkParam I N ξ b' a₁ := h'.rectFlip fun j' => r (τ.symm j')
  have ha₁τ : ∀ j p, a₁ (τ j) p = a' (τ j) (KRel.rectFlip (r j) p) := fun j p => by
    simp only [ha₁, τ.symm_apply_apply]
  have hcol : ∀ j, ∀ σ ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
      a₁ (τ j) (σ, t) = a j (σ, t) ∧ a₁ (τ j) (1 - σ, t) = a j (1 - σ, t) :=
    fun j σ hσ t ht => by
      rw [ha₁τ, ha₁τ]
      exact hr j σ hσ t ht
  have himg : ∀ j, (fun s : ℝ => a j (s, 0)) '' Icc (0 : ℝ) 1 =
      (fun s : ℝ => a₁ (τ j) (s, 0)) '' Icc (0 : ℝ) 1 := by
    intro j
    rw [hτ j]
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      cases hrj : r j
      · exact ⟨s, hs, by simp only [ha₁τ, hrj, KRel.rectFlip_false]⟩
      · exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by
          simp only [ha₁τ, hrj, KRel.rectFlip_true, sub_sub_cancel, neg_zero]⟩
    · rintro ⟨s, hs, rfl⟩
      cases hrj : r j
      · exact ⟨s, hs, by simp only [ha₁τ, hrj, KRel.rectFlip_false]⟩
      · exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by
          simp only [ha₁τ, hrj, KRel.rectFlip_true, neg_zero]⟩
  -- the centre lines of the second link in the parameters of those of the first
  have hinjc : ∀ {n₀ m₀ : ℕ} {b₀ : Fin n₀ → ℝ × ℝ → W} {a₀ : Fin m₀ → ℝ × ℝ → W},
      IsRelLinkParam I N ξ b₀ a₀ → ∀ j₀, InjOn (fun s : ℝ => a₀ j₀ (s, 0)) (Icc (0 : ℝ) 1) := by
    intro n₀ m₀ b₀ a₀ h₀ j₀ s hs s' hs' heq
    exact congrArg Prod.fst (h₀.2.2.2.2.1 j₀ j₀ (s, 0) ⟨hs, hz⟩ (s', 0) ⟨hs', hz⟩ heq).2
  have hρex : ∀ j, ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ s, 0 < deriv ρ s) ∧
      (∀ s, s ≤ η / 2 ∨ 1 - η / 2 ≤ s → ρ s = s) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ρ s ∈ Icc (0 : ℝ) 1 ∧ a₁ (τ j) (ρ s, 0) = a j (s, 0) := fun j =>
    RelFibred.exists_arc_reparam hη hη' (h.continuousOn_arcCore j)
      (h₁.continuousOn_arcCore (τ j)) (hinjc h j) (hinjc h₁ (τ j)) (himg j)
      (fun s hs => h.contMDiffAt_arcCore j hs) (fun s hs => h₁.contMDiffAt_arcCore (τ j) hs)
      (fun s hs => h.injective_mfderiv_arcCore j hs)
      (fun s hs => h₁.injective_mfderiv_arcCore (τ j) hs)
      fun s hs => hcol j s ⟨hs.1, hs.2.trans hηδ⟩ 0 hz
  choose ρ hρs hρpos hρid hρ using hρex
  have hρ0 : ∀ j, ρ j 0 = 0 := fun j => hρid j 0 (Or.inl (by linarith))
  have hρ1 : ∀ j, ρ j 1 = 1 := fun j => hρid j 1 (Or.inr (by linarith))
  set a'' : Fin m → ℝ × ℝ → W := fun j p => a₁ (τ j) (ρ j p.1, p.2) with ha''
  have h₂ : IsRelLinkParam I N ξ b' a'' := by
    refine h₁.of_rectMaps (σ := id) τ injective_id h'.1.1 (fun i => ?_)
      (ρ := fun j p => (ρ j p.1, p.2))
      (fun j => ((hρs j).comp contDiff_fst).prodMk contDiff_snd)
      (fun j p hp => ⟨(hρ j p.1 hp.1).1, hp.2⟩) (fun j p _ p' _ heq => ?_)
      (fun j p _ => ?_) (fun j p _ hp01 => ?_) fun j p _ => rfl
    · have h1 := h'.1.isAnnulusIn_thinBand i one_pos le_rfl
      rwa [thinBand_one] at h1
    · have e : ρ j p.1 = ρ j p'.1 ∧ p.2 = p'.2 := Prod.mk.inj heq
      exact Prod.ext ((strictMono_of_deriv_pos (hρpos j)).injective e.1) e.2
    · have hρd : HasDerivAt (ρ j) (deriv (ρ j) p.1) p.1 :=
        ((hρs j).differentiable (by simp) p.1).hasDerivAt
      have hd : HasFDerivAt (fun q : ℝ × ℝ => (ρ j q.1, q.2))
          ((deriv (ρ j) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
        (hρd.comp_hasFDerivAt p hasFDerivAt_fst).prodMk hasFDerivAt_snd
      rw [hd.fderiv]
      intro x x' hxx
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hxx
      have e1' : deriv (ρ j) p.1 * x.1 = deriv (ρ j) p.1 * x'.1 := e1
      exact Prod.ext (mul_left_cancel₀ (hρpos j p.1).ne' e1') e2
    · rcases hp01 with h3 | h3
      · exact Prod.ext (by change ρ j p.1 = p.1; rw [h3, hρ0]) rfl
      · exact Prod.ext (by change ρ j p.1 = p.1; rw [h3, hρ1]) rfl
  -- the rectangles sweep out the same set
  have harc : arcSet a'' = arcSet a' := by
    rw [← arcSet_rectFlip a' fun j' => r (τ.symm j')]
    ext x
    constructor
    · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
      have h3 := (hρ j s ⟨hs0, hs1⟩).1
      exact ⟨τ j, ρ j s, t, h3.1, h3.2, ht, rfl⟩
    · rintro ⟨j', s, t, hs0, hs1, ht, rfl⟩
      have hivt : Icc (ρ (τ.symm j') 0) (ρ (τ.symm j') 1) ⊆ ρ (τ.symm j') '' Icc (0 : ℝ) 1 :=
        intermediate_value_Icc zero_le_one (hρs (τ.symm j')).continuous.continuousOn
      rw [hρ0, hρ1] at hivt
      obtain ⟨u, hu, hus⟩ := hivt ⟨hs0, hs1⟩
      refine ⟨τ.symm j', u, t, hu.1, hu.2, ht, ?_⟩
      simp only [ha'', ha₁, hus, τ.apply_symm_apply]
  refine ⟨b'', a'', η / 2, by positivity, h₂.of_bandSet_eq hb'' hset, by rw [hset, harc],
    hcoreb, fun j s hs => (hρ j s hs).2, fun j s hs hsη t ht => ?_⟩
  have h3 : ρ j s = s := hρid j s hsη
  change a₁ (τ j) (ρ j s, t) = a j (s, t)
  rw [h3]
  rcases hsη with h4 | h4
  · exact (hcol j s ⟨hs.1, by linarith⟩ t ht).1
  · have h5 := (hcol j (1 - s) ⟨by linarith [hs.2], by linarith⟩ t ht).2
    rwa [sub_sub_cancel] at h5

end Skein
