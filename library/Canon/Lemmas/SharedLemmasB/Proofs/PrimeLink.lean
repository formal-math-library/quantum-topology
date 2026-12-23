import Canon.Bridge.Proofs.Knot.ConnectedSum
import Canon.Bridge.Proofs.Knot.PrimeLink

/-!
# Prime links in period one

A link of `ℝ³` is prime in period one exactly when it has a component and represents a prime link
of the sphere: the two notions differ in the empty link alone. The decompositions of the two
notions are cut along the plane `x = 0` in different ways: in the one both summands follow the unit
circle near the plane, in the other each is closed by some arc of the plane `z = 0`. The one keeps
the orientations of the components and the other does not, so the decompositions of a link are
compared with those of every reorientation of it.

## Main results

* `SharedLemmasB.exists_isPlaneSum_reorient`: a decomposition stays one in period one, for every
  choice of orientations.
* `SharedLemmasB.isPrime_toPeriodOne_iff`: the two notions of a prime link.
-/

noncomputable section

open Real Set
open scoped Manifold

namespace SharedLemmasB

open Knot

variable {n₁ n₂ n : ℕ}

private theorem cos_flip (b : Bool) (t : ℝ) : cos (Link.flip b t) = cos t := by
  cases b
  · rfl
  · exact cos_neg t

private theorem cos_two_pi_mul_eq_zero_iff (s : ℝ) :
    s ∈ Ico (0 : ℝ) 1 ∧ cos (2 * π * s) = 0 ↔ s = 1 / 4 ∨ s = 3 / 4 := by
  rw [cos_eq_zero_iff]
  constructor
  · rintro ⟨⟨hs0, hs1⟩, k, hk⟩
    have hs : s = (2 * k + 1) / 4 := by
      field_simp at hk ⊢
      linear_combination hk
    rw [hs] at hs0 hs1 ⊢
    have h3 : (-1 : ℤ) < k := by
      have : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
      exact_mod_cast this
    have h4 : k < 2 := by
      have : (k : ℝ) < (2 : ℤ) := by push_cast; linarith
      exact_mod_cast this
    interval_cases k <;> norm_num
  · rintro (rfl | rfl)
    · exact ⟨⟨by norm_num, by norm_num⟩, 0, by push_cast; ring⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, 1, by push_cast; ring⟩

/-- A link is closed up in the plane `z = 0` to another if it has its components on one side of the
plane `x = 0`, except that one of them follows one of the other where `0 < ρ cos t` and stays in
the plane `z = 0` elsewhere. -/
theorem isPlanarClosure_toPeriodOne {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {ρ : ℝ} {i₁ : Fin n₁} {i : Fin n}
    (hagree : ∀ t, 0 < ρ * cos t → L₁ i₁ t = L i t)
    (hplane : ∀ t, ρ * cos t ≤ 0 → ρ * (L₁ i₁ t) 0 ≤ 0 ∧ (L₁ i₁ t) 2 = 0)
    (hside : ∀ t, 0 < ρ * (L i t) 0 ↔ 0 < ρ * cos t) (hne : ∃ t, 0 < ρ * cos t)
    (h₁ : ∀ j, j ≠ i₁ → (∀ t, 0 < ρ * (L₁ j t) 0) ∧ ∃ j', j' ≠ i ∧ L j' = L₁ j)
    (h : ∀ j', j' ≠ i → (∃ j, j ≠ i₁ ∧ L₁ j = L j') ∨ ∀ t, ρ * (L j' t) 0 ≤ 0) :
    Canon.Link.IsPlanarClosure ρ L₁.toPeriodOne L.toPeriodOne := by
  have hside₁ (t : ℝ) : 0 < ρ * (L₁ i₁ t) 0 ↔ 0 < ρ * cos t := by
    refine ⟨fun ht => not_le.1 fun hle => (hplane t hle).1.not_gt ht, fun ht => ?_⟩
    rw [hagree t ht]
    exact (hside t).2 ht
  -- a component of `L` on the side is locally one of `L₁`
  have key (b : Fin n) (t : ℝ) (ht : 0 < ρ * (L b t) 0) :
      ∃ a, ∀ᶠ u in nhds t, L₁ a u = L b u := by
    rcases eq_or_ne b i with rfl | hb
    · exact ⟨i₁, Filter.eventually_of_mem ((isOpen_lt continuous_const (by fun_prop :
        Continuous fun u : ℝ => ρ * cos u)).mem_nhds ((hside t).1 ht)) hagree⟩
    · rcases h b hb with ⟨j, -, hj⟩ | h'
      · exact ⟨j, .of_forall fun u => congrFun hj u⟩
      · exact absurd ht (h' t).not_gt
  refine ⟨?_, fun a b s t heq ht => ?_, fun a s hs => ?_, fun a => ?_⟩
  · rw [Link.image_toPeriodOne, Link.image_toPeriodOne]
    ext p
    simp only [Link.carrier, mem_inter_iff, mem_iUnion, mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨j, t, rfl⟩, hp⟩
      rcases eq_or_ne j i₁ with rfl | hj
      · exact ⟨⟨i, t, (hagree t ((hside₁ t).1 hp)).symm⟩, hp⟩
      · obtain ⟨-, j', -, hj'⟩ := h₁ j hj
        exact ⟨⟨j', t, congrFun hj' t⟩, hp⟩
    · rintro ⟨⟨j, t, rfl⟩, hp⟩
      obtain ⟨a, ha⟩ := key j t hp
      exact ⟨⟨a, t, ha.self_of_nhds⟩, hp⟩
  · obtain ⟨a', ha'⟩ := key b (2 * π * t) ht
    have hloc : (fun u => L₁ a' (2 * π * u)) =ᶠ[nhds t] fun u => L b (2 * π * u) :=
      (continuous_const_mul (2 * π)).continuousAt.eventually ha'
    have heq' : L₁.toPeriodOne.curve a s = L₁.toPeriodOne.curve a' t :=
      heq.trans hloc.self_of_nhds.symm
    obtain ⟨rfl, k, hk⟩ := L₁.toPeriodOne.eq_imp _ _ _ _ heq'
    have hper : (L₁.toPeriodOne.curve a).Periodic (k : ℝ) := by
      simpa using (L₁.toPeriodOne.periodic a).int_mul k
    refine ⟨1, one_pos, ?_⟩
    rw [one_smul]
    refine hloc.deriv_eq.symm.trans ?_
    change deriv (L₁.toPeriodOne.curve a) t = _
    rw [hk, ← deriv_comp_add_const]
    exact congrArg (fun f => deriv f s) (funext hper)
  · rcases eq_or_ne a i₁ with rfl | ha
    · exact (hplane _ (not_lt.1 fun hlt => hs.not_gt ((hside₁ _).2 hlt))).2
    · exact absurd ((h₁ a ha).1 (2 * π * s)) hs.not_gt
  · have hp : (2 * π) ≠ 0 := by positivity
    rcases eq_or_ne a i₁ with rfl | ha
    · obtain ⟨t, ht⟩ := hne
      refine ⟨t / (2 * π), ?_⟩
      change 0 < ρ * (L₁ a (2 * π * (t / (2 * π)))) 0
      rw [mul_div_cancel₀ _ hp]
      exact (hside₁ t).2 ht
    · exact ⟨0, (h₁ a ha).1 _⟩

/-- In the position of `isPlanarClosure_toPeriodOne`, for every choice of orientations of the
second link there is one of the first with which it stays a closure. -/
theorem exists_isPlanarClosure_reorient {l₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    {l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {ρ : ℝ} {i₁ : Fin n₁} {i : Fin n}
    (hagree : ∀ t, 0 < ρ * cos t → l₁ i₁ t = l i t)
    (hplane : ∀ t, ρ * cos t ≤ 0 → ρ * (l₁ i₁ t) 0 ≤ 0 ∧ (l₁ i₁ t) 2 = 0)
    (hside : ∀ t, 0 < ρ * (l i t) 0 ↔ 0 < ρ * cos t) (hne : ∃ t, 0 < ρ * cos t)
    (h₁ : ∀ j, j ≠ i₁ → (∀ t, 0 < ρ * (l₁ j t) 0) ∧ ∃ j', j' ≠ i ∧ l j' = l₁ j)
    (h : ∀ j', j' ≠ i → (∃ j, j ≠ i₁ ∧ l₁ j = l j') ∨ ∀ t, ρ * (l j' t) 0 ≤ 0)
    (ε : Fin n → Bool) :
    ∃ ε₁, Canon.Link.IsPlanarClosure ρ (l₁.reorient ε₁).toPeriodOne
      (l.reorient ε).toPeriodOne := by
  have hf (j : Fin n₁) : ∃ j', (j = i₁ → j' = i) ∧ (j ≠ i₁ → j' ≠ i ∧ l j' = l₁ j) := by
    by_cases hj : j = i₁
    · exact ⟨i, fun _ => rfl, fun hj' => absurd hj hj'⟩
    · obtain ⟨-, j', hj'⟩ := h₁ j hj
      exact ⟨j', fun h' => absurd h' hj, fun _ => hj'⟩
  choose f hi hf using hf
  refine ⟨fun j => ε (f j), isPlanarClosure_toPeriodOne (i₁ := i₁) (i := i) (fun t ht => ?_)
    (fun t ht => hplane _ (by rwa [cos_flip])) (fun t => ?_) hne
    (fun j hj => ⟨fun t => (h₁ j hj).1 _, f j, (hf j hj).1, funext fun t => congrFun (hf j hj).2 _⟩)
    fun j hj => ?_⟩
  · change l₁ i₁ (Link.flip (ε (f i₁)) t) = l i (Link.flip (ε i) t)
    rw [hi i₁ rfl]
    exact hagree _ (by rwa [cos_flip])
  · rw [← cos_flip (ε i)]
    exact hside _
  · refine (h j hj).imp (fun ⟨j', hj', he⟩ => ⟨j', hj', funext fun t => ?_⟩) fun h' t => h' _
    change l₁ j' (Link.flip (ε (f j')) t) = l j (Link.flip (ε j) t)
    rw [(l.injective (congrFun ((hf j' hj').2.trans he) 0)).1, he]

/-- Links in the position of a connected sum are a plane sum in period one, for every choice of
orientations of the sum. -/
theorem exists_isPlaneSum_reorient {l₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    {l₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂} {l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {i₁ : Fin n₁} {i₂ : Fin n₂} {i : Fin n} (hpos : IsSumPosition (l₁ i₁) (l₂ i₂) (l i))
    (h₁ : ∀ j, j ≠ i₁ → (∀ t, (l₁ j t) 0 < 0) ∧ ∃ j', j' ≠ i ∧ l j' = l₁ j)
    (h₂ : ∀ j, j ≠ i₂ → (∀ t, 0 < (l₂ j t) 0) ∧ ∃ j', j' ≠ i ∧ l j' = l₂ j)
    (h : ∀ j', j' ≠ i → (∃ j, j ≠ i₁ ∧ l₁ j = l j') ∨ ∃ j, j ≠ i₂ ∧ l₂ j = l j')
    (ε : Fin n → Bool) :
    ∃ ε₁ ε₂, Canon.Link.IsPlaneSum (l₁.reorient ε₁).toPeriodOne (l₂.reorient ε₂).toPeriodOne
      (l.reorient ε).toPeriodOne := by
  obtain ⟨⟨c, hc, hcirc₁, -⟩, ⟨d, hd, hcirc₂, -⟩, hk₂, hk₁⟩ := id hpos
  have hother (j : Fin n) (hj : j ≠ i) (t : ℝ) : (l j t) 0 ≠ 0 := by
    rcases h j hj with ⟨j', hj', he⟩ | ⟨j', hj', he⟩
    · exact he ▸ ((h₁ j' hj').1 t).ne
    · exact he ▸ ((h₂ j' hj').1 t).ne'
  obtain ⟨ε₁, hε₁⟩ := exists_isPlanarClosure_reorient (ρ := -1) (i₁ := i₁) (i := i)
    (fun t ht => (hk₁ t (by linarith)).symm)
    (fun t ht => by simpa [hcirc₁ t (by linarith)] using ht)
    (fun t => by simpa using hpos.coord_zero_neg_iff t) ⟨π, by simp⟩
    (fun j hj => ⟨fun t => by simpa using (h₁ j hj).1 t, (h₁ j hj).2⟩)
    (fun j hj => (h j hj).imp_right fun ⟨j', hj', he⟩ t => by
      simpa [← he] using ((h₂ j' hj').1 t).le) ε
  obtain ⟨ε₂, hε₂⟩ := exists_isPlanarClosure_reorient (ρ := 1) (i₁ := i₂) (i := i)
    (fun t ht => (hk₂ t (by linarith)).symm)
    (fun t ht => by simpa [hcirc₂ t (by linarith)] using ht)
    (fun t => by simpa using hpos.coord_zero_pos_iff t) ⟨0, by simp⟩
    (fun j hj => ⟨fun t => by simpa using (h₂ j hj).1 t, (h₂ j hj).2⟩)
    (fun j hj => (h j hj).symm.imp_right fun ⟨j', hj', he⟩ t => by
      simpa [← he] using ((h₁ j' hj').1 t).le) ε
  refine ⟨ε₁, ε₂, ?_, fun j s hs => ?_, hε₁, hε₂⟩
  · have hset : {p : Fin n × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧
        (l.reorient ε).toPeriodOne.curve p.1 p.2 0 = 0} = {(i, 1 / 4), (i, 3 / 4)} := by
      ext ⟨j, s⟩
      change s ∈ Ico (0 : ℝ) 1 ∧ (l j (Link.flip (ε j) (2 * π * s))) 0 = 0 ↔ _
      rcases eq_or_ne j i with rfl | hj
      · rw [hpos.coord_zero_eq_zero_iff, cos_flip, cos_two_pi_mul_eq_zero_iff]
        simp
      · simp [hother j hj, hj]
    refine (congrArg Set.ncard hset).trans ?_
    exact ncard_pair fun he => absurd (congrArg Prod.snd he) (by norm_num)
  · obtain rfl : j = i := by
      by_contra hj
      exact hother j hj _ hs
    have hcos : cos (2 * π * s) = 0 := by
      rw [← cos_flip (ε j)]
      exact (hpos.coord_zero_eq_zero_iff _).1 hs
    have hloc : (fun u => (l j (Link.flip (ε j) (2 * π * u))) 0) =ᶠ[nhds s]
        fun u => cos (2 * π * u) := by
      have hopen : IsOpen {u : ℝ | c < cos (2 * π * u) ∧ cos (2 * π * u) < d} :=
        (isOpen_lt continuous_const (by fun_prop : Continuous fun u : ℝ => cos (2 * π * u))).inter
          (isOpen_lt (by fun_prop : Continuous fun u : ℝ => cos (2 * π * u)) continuous_const)
      refine Filter.eventually_of_mem (hopen.mem_nhds ⟨by linarith, by linarith⟩) fun u hu => ?_
      have hu' := cos_flip (ε j) (2 * π * u)
      rcases le_total (cos (2 * π * u)) 0 with hle | hle
      · simp [hk₁ _ (hu'.trans_le hle), hcirc₁ _ (hu.1.trans_eq hu'.symm), hu']
      · simp [hk₂ _ (hle.trans_eq hu'.symm), hcirc₂ _ (hu'.trans_lt hu.2), hu']
    change deriv (fun u => (l j (Link.flip (ε j) (2 * π * u))) 0) s ≠ 0
    rw [hloc.deriv_eq, (((hasDerivAt_id' s).const_mul (2 * π)).cos).deriv]
    have hsin : sin (2 * π * s) ≠ 0 := fun h0 => by
      simpa [hcos, h0] using sin_sq_add_cos_sq (2 * π * s)
    simp [hsin, pi_ne_zero]

/-- A link of `ℝ³` is prime in period one exactly when it has a component and represents a prime
link of the sphere. -/
theorem isPrime_toPeriodOne_iff {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    L.toPeriodOne.IsPrime ↔ n ≠ 0 ∧ L.toSphere.IsPrime := by
  refine ⟨fun hL => ⟨hL.1, ?_, fun m₁ m₂ L₁ L₂ l hl hsum => ?_⟩,
    fun ⟨hn, hL⟩ => Link.isPrime_toPeriodOne hn hL (.refl _)⟩
  · rintro ⟨h1, h2, htriv⟩
    refine hL.2.1 ⟨Link.isUnlink_toPeriodOne_iff.2 (Link.unorientedEquivalent_toSphere_iff.1 htriv),
      ?_⟩
    rw [Link.toPeriodOne_numComponents]
    omega
  · obtain ⟨τ, ε, hiso⟩ := Link.unorientedEquivalent_toSphere_iff.1 hl
    obtain ⟨l₁, l₂, l', i₁, i₂, i, h₁, h₂, h₀, hpos, hr, hr', hall⟩ := hsum
    obtain ⟨ε₁, ε₂, hplane⟩ :=
      exists_isPlaneSum_reorient hpos hr hr' hall fun j => ε (τ.symm j)
    have hequiv : (l'.reorient fun j => ε (τ.symm j)).Equivalent L :=
      ⟨τ, ((h₀.reorient _).reindex τ).trans (Link.reindex_reorient l τ ε ▸ hiso)⟩
    have hunknot {m : ℕ} {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {δ : Fin m → Bool}
        (hK : (K.reorient δ).toPeriodOne.IsUnknot) :
        m = 1 ∧ K.UnorientedEquivalent (trivialLink m) := by
      obtain ⟨r, e, -⟩ := id hK
      obtain rfl : m = 1 := Fin.equiv_iff_eq.1 ⟨e⟩
      exact ⟨rfl,
        (Link.unorientedEquivalent_reorient K δ).trans (Link.isUnlink_toPeriodOne_iff.1 hK)⟩
    exact (hL.2.2 _ _ ⟨_, _, _, Link.isIsotopic_toPeriodOne (h₁.reorient ε₁).symm,
      Link.isIsotopic_toPeriodOne (h₂.reorient ε₂).symm,
      (Link.isIsotopic_toPeriodOne_iff_equivalent.2 hequiv).symm, hplane⟩).imp hunknot hunknot

end SharedLemmasB

end
