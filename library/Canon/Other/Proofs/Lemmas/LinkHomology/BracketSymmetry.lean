import Canon.Other.Proofs.Lemmas.LinkHomology.BracketEquivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.DifferentialSquared
import Canon.Other.Proofs.Lemmas.LinkHomology.SlotMatch
import Canon.Other.Proofs.LinkHomology.Khovanov.MorseMoves

/-!
# The bracket of a renumbered diagram and of a mirror image

Renumbering the crossings changes the differential of the bracket by signs only. Rotating every
crossing by one slot exchanges the smoothings, and the bracket becomes the transposed complex
with the bidegrees reversed.
-/

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator

variable {R : Type*} [CommRing R] {D D' : UnorientedDiagram}

variable (R) in
/-- Reindexing chains along a bijection of generators, with signs. -/
noncomputable def signedReindex (G : KhovanovGenerator D ≃ KhovanovGenerator D')
    (w : KhovanovGenerator D → ℕ) :
    (KhovanovGenerator D → R) ≃ₗ[R] (KhovanovGenerator D' → R) where
  toFun v g := (-1) ^ w (G.symm g) * v (G.symm g)
  map_add' u v := funext fun g => mul_add _ _ _
  map_smul' r v := funext fun g => by simp [mul_left_comm]
  invFun v g := (-1) ^ w g * v (G g)
  left_inv v := funext fun g => by simp [← mul_assoc, ← pow_add]
  right_inv v := funext fun g => by simp [← mul_assoc, ← pow_add]

theorem signedReindex_apply (G : KhovanovGenerator D ≃ KhovanovGenerator D')
    (w : KhovanovGenerator D → ℕ) (v : KhovanovGenerator D → R) (g : KhovanovGenerator D) :
    signedReindex R G w v (G g) = (-1) ^ w g * v g := by
  simp [signedReindex]

theorem map_signedReindex_supportedChains (G : KhovanovGenerator D ≃ KhovanovGenerator D')
    (w : KhovanovGenerator D → ℕ) {P : KhovanovGenerator D → Prop}
    {Q : KhovanovGenerator D' → Prop} (h : ∀ g, Q (G g) ↔ P g) :
    (supportedChains R D P).map (signedReindex R G w).toLinearMap = supportedChains R D' Q := by
  refine le_antisymm ?_ fun v hv => ?_
  · rintro _ ⟨v, hv, rfl⟩ g hg
    obtain ⟨g, rfl⟩ := G.surjective g
    show signedReindex R G w v (G g) = 0
    rw [signedReindex_apply, hv g fun hP => hg ((h g).2 hP), mul_zero]
  · refine ⟨(signedReindex R G w).symm v, fun g hg => ?_, LinearEquiv.apply_symm_apply _ v⟩
    show (-1 : R) ^ w g * v (G g) = 0
    rw [hv _ fun hQ => hg ((h g).1 hQ), mul_zero]

theorem signedReindex_intertwines (G : KhovanovGenerator D ≃ KhovanovGenerator D')
    (w : KhovanovGenerator D → ℕ)
    {S : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D → R)}
    {S' : (KhovanovGenerator D' → R) →ₗ[R] (KhovanovGenerator D' → R)}
    (h : ∀ g k, S' (Pi.single (G g) 1) (G k) = (-1) ^ (w g + w k) * S (Pi.single g 1) k)
    (v : KhovanovGenerator D → R) :
    signedReindex R G w (S v) = S' (signedReindex R G w v) := by
  refine eqOn_supportedChains (P := fun _ => True) (T := (signedReindex R G w).toLinearMap ∘ₗ S)
    (T' := S' ∘ₗ (signedReindex R G w).toLinearMap) (fun g _ => funext fun k' => ?_)
    (fun _ hg => absurd trivial hg)
  obtain ⟨k, rfl⟩ := G.surjective k'
  have hsingle : signedReindex R G w (Pi.single g 1) = (-1 : R) ^ w g • Pi.single (G g) 1 := by
    funext x'
    obtain ⟨x, rfl⟩ := G.surjective x'
    by_cases hx : x = g
    · subst hx
      simp [signedReindex_apply]
    · simp [signedReindex_apply, hx]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, signedReindex_apply, hsingle, map_smul,
    Pi.smul_apply, h, smul_eq_mul, ← mul_assoc, ← pow_add]
  exact congrArg (· * _) (neg_one_pow_congr (by simp [← add_assoc, ← two_mul, parity_simps]))

namespace SlotMatch

variable (M : SlotMatch D D')

theorem even_inversionsOn_insert {a : Fin D.numCrossings} {B : Finset (Fin D.numCrossings)}
    (ha : a ∉ B) :
    Even (inversionsOn M.crossing B + inversionsOn M.crossing (insert a B) +
      (B.filter fun b => a < b).card +
      ((B.map M.crossing.toEmbedding).filter fun b => M.crossing a < b).card) := by
  have h1 : ((B.map M.crossing.toEmbedding).filter fun b => M.crossing a < b).card =
      ∑ y ∈ B, if M.crossing a < M.crossing y then 1 else 0 := by
    rw [Finset.card_filter, Finset.sum_map]
    rfl
  rw [h1, Finset.card_filter]
  simp only [inversionsOn, Finset.sum_insert ha, lt_self_iff_false, false_and, if_false,
    zero_add, Finset.sum_add_distrib]
  rw [show ∀ s u v x y : ℕ, s + (u + (v + s)) + x + y = 2 * s + (u + v + x + y) by intros; ring]
  refine (even_two_mul _).add ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.even_sum _ fun y hy => ?_
  have hay : a ≠ y := fun e => ha (e ▸ hy)
  rcases lt_or_gt_of_ne hay with h | h <;>
    rcases lt_or_gt_of_ne (M.crossing.injective.ne hay) with h' | h' <;>
    simp [h, h', h.not_gt, h'.not_gt]

/-- The differential of a renumbered diagram is the same up to signs. -/
theorem differentialCoeff_of_not_flips (h t : R) (hf : M.flips = false) (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) (g k : KhovanovGenerator D) :
    differentialCoeff h t (M.generatorEquiv (Equiv.refl _) g)
        (M.generatorEquiv (Equiv.refl _) k) =
      (-1) ^ (inversionsOn M.crossing g.state + inversionsOn M.crossing k.state) *
        differentialCoeff h t g k := by
  rw [differentialCoeff, differentialCoeff, Finset.mul_sum]
  refine (Fintype.sum_equiv M.crossing _ _ fun a => ?_).symm
  simp only [generatorEquiv_state]
  have hmap : ∀ B, M.stateEquiv B = B.map M.crossing.toEmbedding := fun B => by
    simp [stateEquiv, hf]
  by_cases hc : a ∉ g.state ∧ k.state = insert a g.state
  swap
  · rw [if_neg hc, mul_zero]
    refine (if_neg ?_).symm
    rintro ⟨ha, hk⟩
    refine hc ⟨fun h' => ha (((M.mem_stateEquiv _ a).2 ⟨fun _ => hf, fun _ => h'⟩)),
      M.stateEquiv.injective (hk.trans ?_)⟩
    simp [hmap, Finset.map_insert]
  obtain ⟨ha, hk⟩ := hc
  rw [if_pos ⟨ha, hk⟩]
  refine Eq.trans ?_ (if_pos ⟨by simp [hmap, ha], by simp [hmap, hk, Finset.map_insert]⟩).symm
  rw [M.edgeCoeff_of_not_flips h t hf hD hD' ha hk, hmap, hk, ← mul_assoc, ← pow_add]
  refine congrArg (· * _) (neg_one_pow_congr ?_)
  simpa [parity_simps] using M.even_inversionsOn_insert ha

/-- The crossings that are later than those of a state, counted with multiplicity. -/
def laterCount (B : Finset (Fin D.numCrossings)) : ℕ :=
  ∑ b ∈ B, (Finset.univ.filter fun c => b < c).card

/-- The differential of a diagram with exchanged smoothings is the transpose up to signs. -/
theorem differentialCoeff_of_flips {t : R} (hf : M.flips = true) (hmono : StrictMono M.crossing)
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) (g k : KhovanovGenerator D) :
    differentialCoeff 0 t (M.generatorEquiv exchangeLabel g)
        (M.generatorEquiv exchangeLabel k) =
      (-1) ^ (laterCount g.state + laterCount k.state) * differentialCoeff 0 t k g := by
  rw [differentialCoeff, differentialCoeff, Finset.mul_sum]
  refine (Fintype.sum_equiv M.crossing _ _ fun a => ?_).symm
  simp only [generatorEquiv_state]
  have hmem : ∀ B, M.crossing a ∈ M.stateEquiv B ↔ a ∉ B := fun B => by
    simp [M.mem_stateEquiv, hf]
  by_cases hc : a ∉ k.state ∧ g.state = insert a k.state
  swap
  · rw [if_neg hc, mul_zero]
    refine (if_neg ?_).symm
    rintro ⟨ha, hk⟩
    have hag : a ∈ g.state := by_contra fun h' => ha ((hmem _).2 h')
    have hak : a ∉ k.state := (hmem _).1 (hk ▸ Finset.mem_insert_self _ _)
    refine hc ⟨hak, Finset.ext fun c => ?_⟩
    have h := Finset.ext_iff.1 hk (M.crossing c)
    by_cases hca : c = a
    · subst hca
      simp [hag]
    · simp [M.mem_stateEquiv, hf, hca] at h ⊢
      tauto
  obtain ⟨ha, hk⟩ := hc
  have hins : M.stateEquiv k.state = insert (M.crossing a) (M.stateEquiv g.state) := by
    ext c'
    obtain ⟨c, rfl⟩ := M.crossing.surjective c'
    rw [Finset.mem_insert, M.crossing.injective.eq_iff]
    by_cases hca : c = a <;> simp [M.mem_stateEquiv, hf, hk, hca, ha]
  rw [if_pos ⟨ha, hk⟩]
  refine Eq.trans ?_ (if_pos ⟨by simp [hmem, hk], hins⟩).symm
  rw [M.edgeCoeff_of_flips hf hD hD' ha hk, ← mul_assoc, ← pow_add]
  refine congrArg (· * _) (neg_one_pow_congr ?_)
  have hcount : ((M.stateEquiv g.state).filter fun b => M.crossing a < b) =
      (Finset.univ.filter fun b => a < b ∧ b ∉ g.state).map M.crossing.toEmbedding := by
    ext c'
    obtain ⟨c, rfl⟩ := M.crossing.surjective c'
    simp [M.mem_stateEquiv, hf, hmono.lt_iff_lt, and_comm]
  have hsplit : (k.state.filter fun b => a < b).card +
      (Finset.univ.filter fun b => a < b ∧ b ∉ g.state).card =
      (Finset.univ.filter fun b => a < b).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext b
      simp [hk]
      by_cases hb : b ∈ k.state <;> simp [hb]
      exact fun h' => h'.ne'
    · simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and, hk]
      exact fun b hb h' => h'.2 (Finset.mem_insert_of_mem hb.1)
  rw [hcount, Finset.card_map, laterCount, laterCount]
  rw [show ∑ b ∈ g.state, (Finset.univ.filter fun c => b < c).card =
    (Finset.univ.filter fun c => a < c).card +
      ∑ b ∈ k.state, (Finset.univ.filter fun c => b < c).card by rw [hk, Finset.sum_insert ha],
    ← hsplit]
  simp only [parity_simps]
  tauto

/-- Brackets of matched diagrams without exchanged smoothings are equivalent. -/
theorem bracketEquivalent (hf : M.flips = false) (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    BracketEquivalent R D D' := by
  let G := M.generatorEquiv (Equiv.refl _)
  let U := signedReindex R G fun g => inversionsOn M.crossing g.state
  have hdeg : ∀ g, (G g).bracketHeight = g.bracketHeight ∧
      (G g).bracketDegree = g.bracketDegree := fun g => by
    have hc : (G g).state.card = g.state.card := by
      simp [G, generatorEquiv_state, stateEquiv, hf]
    exact ⟨congrArg _ hc, congrArg₂ (· + ·) (M.sum_degree_label _ g) (congrArg _ hc)⟩
  have hmap : ∀ p, (bracketChains R D p).map U.toLinearMap = bracketChains R D' p := fun p =>
    map_signedReindex_supportedChains _ _ fun g => by rw [(hdeg g).1, (hdeg g).2]
  have hUd : ∀ v, U (bracketDifferential R D 0 0 v) = bracketDifferential R D' 0 0 (U v) :=
    signedReindex_intertwines _ _ fun g k => by
      rw [bracketDifferential_single, bracketDifferential_single]
      exact M.differentialCoeff_of_not_flips 0 0 hf hD hD' g k
  refine .of_inverse U.toLinearMap U.symm.toLinearMap (fun g => ?_) (fun g => ?_)
    (LinearMap.ext hUd) (LinearMap.ext U.symm_apply_apply) (LinearMap.ext U.apply_symm_apply)
  · rw [add_zero, ← hmap]
    exact Submodule.mem_map_of_mem (single_mem_supportedChains ⟨rfl, rfl⟩ 1)
  · have hg := single_mem_supportedChains (R := R) (P := fun x : KhovanovGenerator D' =>
      x.bracketHeight = (g.bracketHeight, g.bracketDegree).1 ∧
      x.bracketDegree = (g.bracketHeight, g.bracketDegree).2) ⟨rfl, rfl⟩ 1
    rw [neg_zero, add_zero]
    change Pi.single g 1 ∈ bracketChains R D' (g.bracketHeight, g.bracketDegree) at hg
    rw [← hmap] at hg
    obtain ⟨v, hv, he⟩ := hg
    rw [← he]
    simpa using hv

/-- The bracket of a diagram with exchanged smoothings is the transposed complex. -/
theorem exists_transpose (hf : M.flips = true) (hmono : StrictMono M.crossing) (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) :
    ∃ U : (KhovanovGenerator D → R) ≃ₗ[R] (KhovanovGenerator D' → R),
      (∀ p, (bracketChains R D p).map U.toLinearMap =
        bracketChains R D' (((D.numCrossings : ℤ), (D.numCrossings : ℤ)) - p)) ∧
      ∀ v, U (transposeMap (bracketDifferential R D 0 0) v) =
        bracketDifferential R D' 0 0 (U v) := by
  let G := M.generatorEquiv exchangeLabel
  have hdeg : ∀ g, (G g).bracketHeight = D.numCrossings - g.bracketHeight ∧
      (G g).bracketDegree = D.numCrossings - g.bracketDegree := fun g => by
    have hc : ((G g).state.card : ℤ) = D.numCrossings - g.state.card := by
      have hle : g.state.card ≤ D.numCrossings := by simpa using g.state.card_le_univ
      have : D'.numCrossings = D.numCrossings := by simpa using (Fintype.card_congr M.crossing).symm
      simp [G, generatorEquiv_state, stateEquiv, hf, Finset.card_compl, this, Nat.cast_sub hle]
    refine ⟨hc, ?_⟩
    simp only [bracketDegree, G, M.sum_degree_label, exchangeLabel_degree,
      Finset.sum_neg_distrib] at hc ⊢
    omega
  refine ⟨signedReindex R G fun g => laterCount g.state, fun p => ?_,
    signedReindex_intertwines _ _ fun g k => ?_⟩
  · exact map_signedReindex_supportedChains _ _ fun g => by
      rw [(hdeg g).1, (hdeg g).2]
      simp only [Prod.fst_sub, Prod.snd_sub]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> omega
  · rw [bracketDifferential_single, transposeMap_single, bracketDifferential_single]
    exact M.differentialCoeff_of_flips hf hmono hD hD' g k

end SlotMatch

end Canon.LinkHomology
