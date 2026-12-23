import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.SplicedKnot
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.WindowPair

/-!
# The exchanged knot in its two forms

A high and a low disc of a vertical knot without common end give a knot with one maximum below
the level and one minimum above it in place of the two arcs; with one common end they give a
knot with monotone height there.

## Main results

* `Canon.ThinPosition.exists_pair_knot`, `Canon.ThinPosition.exists_joined_knot`
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon.ThinPosition

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {K : Knot} {r y₀ δ : ℝ} {R : E3 ≃ₗᵢ[ℝ] E3} {c : ℝ → ℂ} {L : ℝ → ℝ}
  (hcurve : ∀ t, K.curve t = levelChart R (c t, L t)) (hc : ContDiff ℝ ∞ c)
  (hcp : Periodic c 1) (hL : ContDiff ℝ ∞ L) (hLp : Periodic L 1) (hy : levelHeight y₀ = r)
  (hδ : 0 < δ) (hvert : ∀ t, |L t - y₀| ≤ δ → deriv L t ≠ 0 ∧ deriv c t = 0)
  {D D' : LevelDisc K r} (hDD : D.disc ∩ D'.disc ⊆ D.ends ∩ D'.ends)
  (htarget : ∀ x ∈ Icc (-1 : ℝ) 1, D.arc x ∈ (levelChart R).target)
  (htarget' : ∀ x ∈ Icc (-1 : ℝ) 1, D'.arc x ∈ (levelChart R).target)

include hcurve in
lemma sphereCurve_eq_chartMap (t : ℝ) : sphereCurve K t = chartMap R (c t, L t) :=
  congrArg toSphereThree (hcurve t)

include hcurve hc hcp hL hLp hy hδ hvert hDD htarget htarget' in
/-- The knot exchanged along two discs with one common end has monotone height in one window. -/
theorem exists_joined_knot {p q s : ℝ} (hpq : p < q) (hqs : q < s) (hs1 : s < p + 1)
    (hp : L p = y₀) (hq : L q = y₀) (hs : L s = y₀) (hd : 0 < deriv L p * deriv L s)
    (hopen : D.beta \ D.ends = sphereCurve K '' Ioo p q)
    (hends : D.ends = {sphereCurve K p, sphereCurve K q})
    (hopen' : D'.beta \ D'.ends = sphereCurve K '' Ioo q s)
    (hends' : D'.ends = {sphereCurve K q, sphereCurve K s}) :
    ∃ W : Splice c L y₀ δ, W.fst = p ∧ W.snd = s ∧
      ∃ K' : Knot, AreAmbientIsotopic K.1.sphereImage K'.1.sphereImage ∧
        (∀ t, K'.curve t ≠ 0) ∧
        (∀ t ∈ Ioo W.lo W.hi, deriv W.profile t ≠ 0 ∧
          height K' =ᶠ[𝓝 t] fun u => levelHeight (W.profile u)) ∧
        ∀ t : ℝ, (∀ k : ℤ, t + k ∉ Ioo W.lo W.hi) → height K' =ᶠ[𝓝 t] height K := by
  have hscc : ∀ t, L t = y₀ → sphereCurve K t = chartMap R (c t, y₀) := fun t ht => by
    rw [sphereCurve_eq_chartMap hcurve, ht]
  obtain ⟨A, U, hU, hAU, hA, hAi, hA0, hA1, hAimg⟩ :=
    D.exists_chartArc hy htarget (p := c p) (q := c q) (by rw [hends, hscc p hp, hscc q hq])
  obtain ⟨A', U', hU', hAU', hA', hAi', hA0', hA1', hAimg'⟩ :=
    D'.exists_chartArc hy htarget' (p := c q) (q := c s) (by rw [hends', hscc q hq, hscc s hs])
  have hmeet : A '' Icc (-1) 1 ∩ A' '' Icc (-1) 1 ⊆ {c q} := by
    rintro z ⟨hz, hz'⟩
    have h1 := D.alpha_subset_disc (hAimg.subset ⟨z, hz, rfl⟩)
    have h2 := D'.alpha_subset_disc (hAimg'.subset ⟨z, hz', rfl⟩)
    obtain ⟨e, e'⟩ := hDD ⟨h1, h2⟩
    rw [hends] at e
    rw [hends'] at e'
    have hinj : ∀ t, L t = y₀ → chartMap R (z, y₀) = sphereCurve K t → z = c t := fun t ht h =>
      congrArg Prod.fst ((isOpenEmbedding_chartMap R).injective (h.trans (hscc t ht)))
    rcases e with e | e
    · rcases e' with e' | e'
      · exact absurd (eq_of_sphereCurve_eq (e.symm.trans e')
          (abs_lt.2 ⟨by linarith, by linarith⟩)) hpq.ne
      · exact absurd (eq_of_sphereCurve_eq (e.symm.trans e')
          (abs_lt.2 ⟨by linarith, by linarith⟩)) (hpq.trans hqs).ne
    · exact hinj q hq e
  obtain ⟨W, hfst, hsnd, hmid, hmono⟩ := exists_splice_joined hc hL hLp hδ hvert hpq hqs hs1 hp hs
    hd hU hAU hA hAi hA0 hA1 hU' hAU' hA' hAi' hA0' hA1' hmeet
  obtain ⟨K', hiso, hne, hin, hout⟩ := exists_spliced_knot hcurve hc hcp hy hδ hvert D D' hDD
    hopen hopen' hends hends' (fun _ : Unit => W) (fun _ _ _ _ _ _ => rfl)
    (fun i j h => absurd (Subsingleton.elim i j) h)
    (by rw [iUnion_const, hmid, image_union, hAimg, hAimg'])
    (fun t ht => ⟨(), 0, by
      simp only [Int.cast_zero, add_zero, hfst, hsnd]
      rcases ht with ht | ht
      · exact ⟨ht.1, ht.2.trans hqs⟩
      · exact ⟨hpq.trans ht.1, ht.2⟩⟩)
    (fun _ t ht => by
      rw [hfst, hsnd] at ht
      rcases lt_trichotomy t q with h | h | h
      · exact Or.inl (Or.inl (hopen ▸ mem_image_of_mem _ ⟨ht.1, h⟩))
      · exact Or.inr (hends ▸ Or.inr (h ▸ rfl))
      · exact Or.inl (Or.inr (hopen' ▸ mem_image_of_mem _ ⟨h, ht.2⟩)))
    (fun t ht => ⟨(), 0, by
      have h1 := W.lo_lt_fst
      have h2 := W.snd_lt_hi
      rw [hfst] at h1
      rw [hsnd] at h2
      simp only [Int.cast_zero, add_zero]
      simp only [mem_insert_iff, mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> constructor <;> linarith⟩)
  exact ⟨W, hfst, hsnd, K', hiso, hne,
    fun t ht => ⟨hmono t (Ioo_subset_Icc_self ht), hin () t ht⟩,
    fun t ht => hout t fun _ k => ht k⟩

include hcurve hc hcp hL hLp hy hδ hvert hDD htarget htarget' in
/-- The knot exchanged along two discs without common end has one extremum in each window. -/
theorem exists_pair_knot {a b a' b' : ℝ} (hab : a < b) (hba' : b < a') (hab' : a' < b')
    (hb' : b' < a + 1) (ha : L a = y₀) (hb : L b = y₀) (ha' : L a' = y₀) (hbb' : L b' = y₀)
    (hhigh : ∀ t ∈ Ioo a b, y₀ < L t) (hlow : ∀ t ∈ Ioo a' b', L t < y₀)
    (hopen : D.beta \ D.ends = sphereCurve K '' Ioo a b)
    (hends : D.ends = {sphereCurve K a, sphereCurve K b})
    (hopen' : D'.beta \ D'.ends = sphereCurve K '' Ioo a' b')
    (hends' : D'.ends = {sphereCurve K a', sphereCurve K b'}) :
    ∃ W W' : Splice c L y₀ δ,
      (W.fst = a ∧ W.snd = b ∧ L W.lo = y₀ - δ ∧ L W.hi = y₀ - δ ∧
        L '' Icc W.lo a = Icc (y₀ - δ) y₀ ∧ L '' Icc b W.hi = Icc (y₀ - δ) y₀ ∧
        (∀ t ∈ Icc W.lo W.hi, W.profile t < y₀) ∧
        ∃ m ∈ Ioo W.lo W.hi, deriv W.profile m = 0 ∧ deriv (deriv W.profile) m ≠ 0 ∧
          ∀ t ∈ Icc W.lo W.hi, t ≠ m → deriv W.profile t ≠ 0) ∧
      (W'.fst = a' ∧ W'.snd = b' ∧ L W'.lo = y₀ + δ ∧ L W'.hi = y₀ + δ ∧
        L '' Icc W'.lo a' = Icc y₀ (y₀ + δ) ∧ L '' Icc b' W'.hi = Icc y₀ (y₀ + δ) ∧
        (∀ t ∈ Icc W'.lo W'.hi, y₀ < W'.profile t) ∧
        ∃ m ∈ Ioo W'.lo W'.hi, deriv W'.profile m = 0 ∧ deriv (deriv W'.profile) m ≠ 0 ∧
          ∀ t ∈ Icc W'.lo W'.hi, t ≠ m → deriv W'.profile t ≠ 0) ∧
      (∀ (k : ℤ), ∀ t ∈ Icc W.lo W.hi, t + k ∉ Icc W'.lo W'.hi) ∧
      ∃ K' : Knot, AreAmbientIsotopic K.1.sphereImage K'.1.sphereImage ∧
        (∀ t, K'.curve t ≠ 0) ∧
        (∀ t ∈ Ioo W.lo W.hi, height K' =ᶠ[𝓝 t] fun u => levelHeight (W.profile u)) ∧
        (∀ t ∈ Ioo W'.lo W'.hi, height K' =ᶠ[𝓝 t] fun u => levelHeight (W'.profile u)) ∧
        ∀ t : ℝ, (∀ k : ℤ, t + k ∉ Ioo W.lo W.hi) → (∀ k : ℤ, t + k ∉ Ioo W'.lo W'.hi) →
          height K' =ᶠ[𝓝 t] height K := by
  have hscc : ∀ t, L t = y₀ → sphereCurve K t = chartMap R (c t, y₀) := fun t ht => by
    rw [sphereCurve_eq_chartMap hcurve, ht]
  obtain ⟨A, U, hU, hAU, hA, hAi, hA0, hA1, hAimg⟩ :=
    D.exists_chartArc hy htarget (p := c a) (q := c b) (by rw [hends, hscc a ha, hscc b hb])
  obtain ⟨A', U', hU', hAU', hA', hAi', hA0', hA1', hAimg'⟩ :=
    D'.exists_chartArc hy htarget' (p := c a') (q := c b')
      (by rw [hends', hscc a' ha', hscc b' hbb'])
  obtain ⟨W, W', ⟨hfst, hsnd, hmid, hrest⟩, ⟨hfst', hsnd', hmid', hrest'⟩, hsep⟩ :=
    exists_splice_pair hc hL hLp hδ hvert hab hba' hab' hb' ha hb ha' hbb' hhigh hlow
      hU hAU hA hAi hA0 hA1 hU' hAU' hA' hAi' hA0' hA1'
  have hdisj : Disjoint W.mid W'.mid := by
    rw [hmid, hmid', disjoint_left]
    intro z hz hz'
    obtain ⟨e, e'⟩ := hDD ⟨D.alpha_subset_disc (hAimg.subset ⟨z, hz, rfl⟩),
      D'.alpha_subset_disc (hAimg'.subset ⟨z, hz', rfl⟩)⟩
    rw [hends] at e
    rw [hends'] at e'
    rcases e with e | e <;> rcases e' with e' | e'
    all_goals have := eq_of_sphereCurve_eq (e.symm.trans e') (abs_lt.2 ⟨by linarith, by linarith⟩)
    all_goals linarith
  let V : Bool → Splice c L y₀ δ := fun i => bif i then W else W'
  obtain ⟨K', hiso, hne, hin, hout⟩ := exists_spliced_knot hcurve hc hcp hy hδ hvert D D' hDD
    hopen hopen' hends hends' V
    (fun i j k t ht ht' => by
      rcases i <;> rcases j
      · rfl
      · exact absurd (show (t + k) + ((-k : ℤ) : ℝ) ∈ Icc W'.lo W'.hi by
          push_cast; rw [add_neg_cancel_right]; exact ht) (hsep (-k) _ ht')
      · exact absurd ht' (hsep k t ht)
      · rfl)
    (fun i j hij => by
      rcases i <;> rcases j
      · exact absurd rfl hij
      · exact hdisj.symm
      · exact hdisj
      · exact absurd rfl hij)
    (by rw [show (⋃ i, (V i).mid) = (V true).mid ∪ (V false).mid from union_eq_iUnion.symm ▸ (iUnion_congr fun i => by cases i <;> rfl), image_union]; simp only [V, cond_true, cond_false]; rw [hmid, hmid', hAimg, hAimg'])
    (fun t ht => by
      rcases ht with ht | ht
      · exact ⟨true, 0, by simpa [V, hfst, hsnd] using ht⟩
      · exact ⟨false, 0, by simpa [V, hfst', hsnd'] using ht⟩)
    (fun i t ht => by
      rcases i
      · exact Or.inl (Or.inr (hopen' ▸ mem_image_of_mem _ (by simpa [V, hfst', hsnd'] using ht)))
      · exact Or.inl (Or.inl (hopen ▸ mem_image_of_mem _ (by simpa [V, hfst, hsnd] using ht))))
    (fun t ht => by
      simp only [mem_insert_iff, mem_singleton_iff] at ht
      have h1 := W.lo_lt_fst
      have h2 := W.snd_lt_hi
      have h3 := W'.lo_lt_fst
      have h4 := W'.snd_lt_hi
      rw [hfst] at h1
      rw [hsnd] at h2
      rw [hfst'] at h3
      rw [hsnd'] at h4
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨true, 0, by simp [V]; constructor <;> linarith⟩
      · exact ⟨true, 0, by simp [V]; constructor <;> linarith⟩
      · exact ⟨false, 0, by simp [V]; constructor <;> linarith⟩
      · exact ⟨false, 0, by simp [V]; constructor <;> linarith⟩)
  exact ⟨W, W', ⟨hfst, hsnd, hrest⟩, ⟨hfst', hsnd', hrest'⟩, hsep, K', hiso, hne,
    fun t ht => hin true t ht, fun t ht => hin false t ht,
    fun t ht ht' => hout t fun i k => by rcases i <;> [exact ht' k; exact ht k]⟩

end Canon.ThinPosition

end
