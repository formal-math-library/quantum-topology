/-
The norms of the pieces are together at most the simplicial volume.
-/
import Canon.Lemmas.Covering.DeckLifts
import Canon.Lemmas.SingularHomology.Bounded.Straightening
import Canon.Manifold3.GromovNorm.Proofs.Additivity.CutCycle
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Duality
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Lifts
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Setting
import Canon.Manifold3.GromovNorm.Proofs.Additivity.UpperBound
import Canon.Manifold3.GromovNorm.Proofs.SmallBoundary.Finite

/-!
# The pieces bound the simplicial volume from below

Let `M` be cut along tori. In a lift `W` of a piece a number below the volume with small boundary
of the piece gives a cocycle at the labels seen from `W`. Moved over the deck group these live on
all quadruples of points of the covering, and at most one of them is non-zero on each quadruple.
Their sum is a relative cocycle of norm one on `M`, and its value on a fundamental chain cut
along the tori is the sum of the values in the pieces.

## Main results

* `Manifold3.Additivity.exists_piece_cocycle`: the cocycle of one lift.
* `Manifold3.Additivity.exists_total_cocycle`: the sum over the lifts.
* `Manifold3.Additivity.tsum_smallBoundaryVolume_le_simplicialVolume`: the inequality.
-/

noncomputable section

open Set Topology Function TopManifold SingularSubdivision TupleCochain Finsupp
open Manifold3.GromovThurston
open scoped Pointwise

universe u

namespace Manifold3.Additivity

variable {E M : Type u} [TopologicalSpace E] [TopologicalSpace M] {p : C(E, M)} {S N A : Set M}
  {c : S × ℝ → M} (hp : IsNormCover p S A)

/-- An invariant function of tuples is a cochain on the base, at the vertices of a lift. -/
theorem exists_cochain_vertexTuple [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hcov : IsCoveringMap p) (hs : Surjective p) {n : ℕ} (Φ : (Fin (n + 1) → E) → ℝ)
    (hΦ : ∀ (g : deckTransformations p) v, Φ (fun i => g • v i) = Φ v) :
    ∃ F : C(Splx n, M) → ℝ, (∀ τ, F (p.comp τ) = Φ (vertexTuple τ)) ∧
      (coboundary E n Φ = 0 → ∀ σ, cobdry M n F σ = 0) := by
  have hl : ∀ {m : ℕ} (σ : C(Splx m, M)), ∃ τ : C(Splx m, E), p.comp τ = σ := fun σ => by
    obtain ⟨e, he⟩ := hs (σ (stdSimplex.vertex 0))
    obtain ⟨τ, -, hτ⟩ := hcov.exists_lift_simplex σ (stdSimplex.vertex 0) he
    exact ⟨τ, ContinuousMap.ext hτ⟩
  choose lift hlift using fun σ : C(Splx n, M) => hl σ
  have hF : ∀ τ, Φ (vertexTuple (lift (p.comp τ))) = Φ (vertexTuple τ) := fun τ => by
    have hpτ : ∀ t, p (τ t) = p (lift (p.comp τ) t) := fun t =>
      (DFunLike.congr_fun (hlift (p.comp τ)) t).symm
    obtain ⟨g, hg₀, -⟩ := hcov.existsUnique_deck (hpτ (stdSimplex.vertex 0))
    have : PreconnectedSpace (Splx n) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
    have hg : ∀ t, g • τ t = lift (p.comp τ) t := congrFun (hcov.eq_of_comp_eq
      ((g : E ≃ₜ E).continuous.comp τ.continuous) (lift (p.comp τ)).continuous
      (funext fun t => (deck_apply p g (τ t)).trans (hpτ t)) _ hg₀)
    refine Eq.trans ?_ (hΦ g (vertexTuple τ))
    exact congrArg Φ (funext fun i => (hg _).symm)
  refine ⟨fun σ => Φ (vertexTuple (lift σ)), hF, fun h σ => ?_⟩
  obtain ⟨τ, rfl⟩ := hl σ
  refine Eq.trans ?_ (congrFun h (vertexTuple τ))
  rw [coboundary_apply]
  exact Finset.sum_congr rfl fun i _ => by
    dsimp only
    rw [ContinuousMap.comp_assoc, hF, vertexTuple_comp_face]

/-- A translate of a lift of a piece is a lift. -/
theorem smul_piece_eq (g : deckTransformations p) {w : E} (hw : p w ∈ N) :
    g • connectedComponentIn (p ⁻¹' N) w = connectedComponentIn (p ⁻¹' N) (g • w) :=
  image_piece_eq (deck_apply p g) N hw

/-- A deck transformation that carries a point of a lift into the lift keeps the lift. -/
theorem smul_piece_eq_self {g : deckTransformations p} {w x : E}
    (hx : x ∈ connectedComponentIn (p ⁻¹' N) w)
    (hgx : g • x ∈ connectedComponentIn (p ⁻¹' N) w) :
    g • connectedComponentIn (p ⁻¹' N) w = connectedComponentIn (p ⁻¹' N) w := by
  rw [connectedComponentIn_eq hx] at hgx ⊢
  rw [smul_piece_eq (N := N) g (connectedComponentIn_subset (p ⁻¹' N) w hx)]
  exact (connectedComponentIn_eq hgx).symm

/-- A translate has the same image. -/
theorem image_smul_set (g : deckTransformations p) (W : Set E) :
    p '' (g • W) = p '' W := by
  rw [smul_eq_image, image_image]
  exact image_congr fun e _ => deck_apply p g e

/-- A simplex in a piece lifts to each lift of the piece. -/
theorem exists_lift_piece [LocallyPathConnectedSpace N] (hcov : IsCoveringMap p) {w : E}
    (hw : p w ∈ N) {P : Set M}
    (hP : connectedComponentIn N (p w) = P) {n : ℕ} (σ : C(Splx n, P)) :
    ∃ τ : C(Splx n, E), range τ ⊆ connectedComponentIn (p ⁻¹' N) w ∧ ∀ t, p (τ t) = σ t := by
  obtain ⟨e, he, hpe⟩ := ((image_piece hcov hw).trans hP).superset
    (σ (stdSimplex.vertex 0)).2
  obtain ⟨τ, h₀, hτ⟩ := hcov.exists_lift_simplex
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(P, M)).comp σ) (stdSimplex.vertex 0) hpe
  refine ⟨τ, subset_piece (isPreconnected_range τ.continuous) ?_ ⟨_, h₀⟩ he, hτ⟩
  rintro _ ⟨t, rfl⟩
  rw [hτ]
  exact connectedComponentIn_subset N (p w) (hP ▸ (σ t).2)

variable (hc : IsOpenEmbedding c) (hc0 : ∀ s : S, c (s, 0) = s)
  (hcl : IsClosed (c '' {q | q.2 ∈ Icc (-1 : ℝ) 1}))
  (hN : N = (c '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) (hA : Disjoint A (range c))
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

include hc hc0 hcl hN in
/-- **Equivariance of the labels seen from lifts.** -/
theorem smul_sideLabel (hcov : IsCoveringMap p) (g : deckTransformations p) {w : E}
    (hw : p w ∈ N) (x : E) :
    g • CutSides.sideLabel (p ⁻¹' A) (connectedComponentIn (p ⁻¹' N) w) x =
      CutSides.sideLabel (p ⁻¹' A) (g • connectedComponentIn (p ⁻¹' N) w) (g • x) := by
  rw [smul_piece_eq g hw]
  exact image_sideLabel_eq hcov hc hc0 hcl hN (deck_apply p g) hw x

include hp hc hc0 hcl hN hA in
/-- **The cocycle of a lift of a piece.** A bounded cocycle of a piece is, up to the coboundary of
a bounded cochain, an invariant cocycle at the labels seen from a lift, which vanishes when two
labels are equal. -/
theorem exists_piece_cocycle [NormalSpace E] [LocallyPathConnectedSpace N]
    (htor : ∀ y ∈ S, IsPi1Injective (connectedComponentIn S y) ∧
      Nonempty (↥(connectedComponentIn S y) ≃ₜ Circle × Circle))
    {w : E} (hw : p w ∈ N) {P : Set M} (hP : connectedComponentIn N (p w) = P)
    {f : C(Splx 3, P) → ℝ} (hf : ∀ σ, cobdry P 3 f σ = 0) (hf1 : ∀ σ, |f σ| ≤ 1) :
    ∃ Ψ : (Fin 4 → E) → ℝ, (∀ v, |Ψ v| ≤ 1) ∧ coboundary E 3 Ψ = 0 ∧
      (∀ g : deckTransformations p,
        g • connectedComponentIn (p ⁻¹' N) w = connectedComponentIn (p ⁻¹' N) w →
          ∀ v, Ψ (fun i => g • v i) = Ψ v) ∧
      (∀ v, ¬ Injective (fun i =>
        CutSides.sideLabel (p ⁻¹' A) (connectedComponentIn (p ⁻¹' N) w) (v i)) → Ψ v = 0) ∧
      ∃ b : C(Splx 2, P) → ℝ, (∃ B, ∀ σ, |b σ| ≤ B) ∧
        ∀ (τ : C(Splx 3, E)) (σ : C(Splx 3, P)), range τ ⊆ connectedComponentIn (p ⁻¹' N) w →
          (∀ t, p (τ t) = σ t) → f σ - Ψ (vertexTuple τ) = cobdry P 2 b σ := by
  set W := connectedComponentIn (p ⁻¹' N) w with hW
  let H : Subgroup (deckTransformations p) := MulAction.stabilizer (deckTransformations p) W
  have hH : ∀ g : H, (g : deckTransformations p) • W = W := fun g => g.2
  have hHW : ∀ (g : H) (x : W), (g : deckTransformations p) • (x : E) ∈ W := fun g x =>
    (hH g).subset (Set.smul_mem_smul_set x.2)
  let _ : MulAction H W :=
    { smul := fun g x => ⟨(g : deckTransformations p) • (x : E), hHW g x⟩
      one_smul := fun x => Subtype.ext (one_smul _ _)
      mul_smul := fun g g' x => Subtype.ext (mul_smul _ _ _) }
  have : ContinuousConstSMul H W :=
    ⟨fun g => ((((g : deckTransformations p) : E ≃ₜ E).continuous.comp
      continuous_subtype_val).subtype_mk _)⟩
  let L : Set (Set E) := range fun x => CutSides.sideLabel (p ⁻¹' A) W x
  have hlab : ∀ (g : H) (x : E), (g : deckTransformations p) • CutSides.sideLabel (p ⁻¹' A) W x =
      CutSides.sideLabel (p ⁻¹' A) W ((g : deckTransformations p) • x) := fun g x => by
    rw [hW, smul_sideLabel hc hc0 hcl hN hp.isCoveringMap _ hw, ← hW, hH g]
  let _ : MulAction H L :=
    { smul := fun g s => ⟨(g : deckTransformations p) • (s : Set E), by
        obtain ⟨x, hx⟩ := s.2
        exact ⟨_, (hlab g x).symm.trans (congrArg _ hx)⟩⟩
      one_smul := fun s => Subtype.ext (one_smul _ _)
      mul_smul := fun g g' s => Subtype.ext (mul_smul _ _ _) }
  let lab : E → L := fun x => ⟨_, x, rfl⟩
  have hlab' : ∀ (g : H) (x : E), lab ((g : deckTransformations p) • x) = g • lab x :=
    fun g x => Subtype.ext (hlab g x).symm
  obtain ⟨-, r, hr, hrW, hrfix⟩ :=
    piece_isRetractOf hp.isCoveringMap hc hc0 hcl hN htor hw
  let ι : C(W, E) := ⟨Subtype.val, continuous_subtype_val⟩
  let r' : C(E, W) :=
    ⟨fun x => ⟨r x, hrW (mem_univ x)⟩, (continuousOn_univ.1 hr).subtype_mk _⟩
  have hri : ∀ x, r' (ι x) = x := fun x => Subtype.ext (hrfix x.2)
  have hWP : p '' W = P := (image_piece hp.isCoveringMap hw).trans hP
  let q : C(W, P) :=
    ⟨fun x => ⟨p x, hWP.subset ⟨x, x.2, rfl⟩⟩, (by fun_prop : Continuous _)⟩
  have : Nonempty W := ⟨⟨w, mem_connectedComponentIn hw⟩⟩
  have hmean : ∀ s : L, HasInvariantMean ↥(MulAction.stabilizer H s) := fun s => by
    refine hasInvariantMean_of_forall_commute _ fun a ha a' ha' => Subtype.ext ?_
    obtain ⟨s, x, hx⟩ := s
    dsimp only at hx
    have hfix : ∀ a ∈ MulAction.stabilizer H (⟨s, x, hx⟩ : L),
        (a : deckTransformations p) • s = s := fun a ha => congrArg Subtype.val ha
    show (a : deckTransformations p) * a' = a' * a
    rcases sideLabel_stabiliser hp.isCoveringMap hc hc0 hcl hN hA hw x with h | ⟨T, hT, e, he, h⟩
    · have h1 : ∀ a ∈ MulAction.stabilizer H (⟨s, x, hx⟩ : L),
          (a : deckTransformations p) = 1 := fun a ha => hp.deck_eq_one _ x (by
        have := hfix a ha
        rwa [← hx, hW, h, Set.smul_set_singleton, singleton_eq_singleton_iff] at this)
      rw [h1 a ha, h1 a' ha']
    · exact hp.commute T hT e he _ _
        (h _ (deck_apply p _) (hH a) (by rw [← smul_eq_image, ← hW, hx]; exact hfix a ha))
        (h _ (deck_apply p _) (hH a') (by rw [← smul_eq_image, ← hW, hx]; exact hfix a' ha'))
  obtain ⟨Φ, hΦ1, hΦ, hΦinv, hΦalt, b, hb, hfb⟩ :=
    exists_label_cocycle (G := H) q (hp.fillings.of_retract ι r' hri)
      (hp.cocyclesVanish.of_retract ι r' hri)
      (fun g x h => Subtype.ext (hp.deck_eq_one _ x (congrArg Subtype.val h)))
      (fun g x => Subtype.ext (deck_apply p g x))
      (fun σ => by
        obtain ⟨τ, hτW, hτ⟩ := exists_lift_piece hp.isCoveringMap hw hP σ
        exact ⟨⟨fun t => ⟨τ t, hτW ⟨t, rfl⟩⟩, τ.continuous.subtype_mk _⟩,
          ContinuousMap.ext fun t => Subtype.ext (hτ t)⟩)
      (fun {n} τ τ' h => by
        obtain ⟨g, hg⟩ := hp.exists_unique_lift (ι.comp τ) (ι.comp τ')
          (ContinuousMap.ext fun t => congrArg Subtype.val (DFunLike.congr_fun h t))
        refine ⟨⟨g, ?_⟩, ContinuousMap.ext fun t => Subtype.ext (DFunLike.congr_fun hg t)⟩
        refine smul_piece_eq_self (τ (stdSimplex.vertex 0)).2 ?_
        have h0 : (τ' (stdSimplex.vertex 0) : E) = g • (τ (stdSimplex.vertex 0) : E) :=
          DFunLike.congr_fun hg _
        exact h0 ▸ (τ' (stdSimplex.vertex 0)).2)
      (fun x => lab x) (fun g x => hlab' g x)
      hmean hf hf1
  refine ⟨fun v => Φ fun i => lab (v i), fun v => hΦ1 _, funext fun v => ?_, fun g hg v => ?_,
    fun v hv => ?_, b, hb, fun τ σ hτW hτ => ?_⟩
  · exact (coboundary_comp lab Φ v).symm.trans (congrFun hΦ (lab ∘ v))
  · refine Eq.trans (congrArg Φ (funext fun i => ?_)) (hΦinv ⟨g, hg⟩ fun i => lab (v i))
    exact hlab' ⟨g, hg⟩ (v i)
  · simp only [Injective, not_forall] at hv
    obtain ⟨i, j, hij, hne⟩ := hv
    exact hΦalt _ i j hne (Subtype.ext hij)
  · let τ' : C(Splx 3, W) := ⟨fun t => ⟨τ t, hτW ⟨t, rfl⟩⟩, τ.continuous.subtype_mk _⟩
    have hσ : q.comp τ' = σ := ContinuousMap.ext fun t => Subtype.ext (hτ t)
    exact hσ ▸ hfb τ'

include hc hc0 hcl hN in
/-- **The sum over the lifts.** Cocycles of lifts of different pieces that vanish when two labels
are equal sum up, over all translates of the lifts, to an invariant cocycle of norm one.  It is
zero when two points have one label seen from every lift, and if the cocycles read the labels
only, so does the sum. -/
theorem exists_total_cocycle (hcov : IsCoveringMap p) [LocallyPathConnectedSpace N] {ι : Type*}
    (w : ι → E) (hw : ∀ i, p (w i) ∈ N)
    (hinj : Injective fun i => connectedComponentIn N (p (w i))) (Ψ : ι → (Fin 4 → E) → ℝ)
    (hΨ1 : ∀ i v, |Ψ i v| ≤ 1) (hΨ : ∀ i, coboundary E 3 (Ψ i) = 0)
    (hΨinv : ∀ i (g : deckTransformations p),
      g • connectedComponentIn (p ⁻¹' N) (w i) = connectedComponentIn (p ⁻¹' N) (w i) →
        ∀ v, Ψ i (fun k => g • v k) = Ψ i v)
    (hΨ0 : ∀ i v, ¬ Injective (fun k =>
      CutSides.sideLabel (p ⁻¹' A) (connectedComponentIn (p ⁻¹' N) (w i)) (v k)) → Ψ i v = 0) :
    ∃ Φ : (Fin 4 → E) → ℝ, (∀ v, |Φ v| ≤ 1) ∧ coboundary E 3 Φ = 0 ∧
      (∀ (g : deckTransformations p) v, Φ (fun k => g • v k) = Φ v) ∧
      (∀ i v, (∀ k, v k ∈ connectedComponentIn (p ⁻¹' N) (w i)) → Φ v = Ψ i v) ∧
      (∀ v k l, k ≠ l → (∀ x, p x ∈ N →
        CutSides.sideLabel (p ⁻¹' A) (connectedComponentIn (p ⁻¹' N) x) (v k) =
          CutSides.sideLabel (p ⁻¹' A) (connectedComponentIn (p ⁻¹' N) x) (v l)) → Φ v = 0) ∧
      ((∀ i v u, (∀ k, CutSides.sideLabel (p ⁻¹' A) (connectedComponentIn (p ⁻¹' N) (w i)) (v k) =
          CutSides.sideLabel (p ⁻¹' A) (connectedComponentIn (p ⁻¹' N) (w i)) (u k)) →
            Ψ i v = Ψ i u) →
        ∀ v u, (∀ x, p x ∈ N → ∀ k,
          CutSides.sideLabel (p ⁻¹' A) (connectedComponentIn (p ⁻¹' N) x) (v k) =
            CutSides.sideLabel (p ⁻¹' A) (connectedComponentIn (p ⁻¹' N) x) (u k)) →
          Φ v = Φ u) := by
  classical
  let W₀ : ι → Set E := fun i => connectedComponentIn (p ⁻¹' N) (w i)
  let J := {W : Set E // ∃ (i : ι) (g : deckTransformations p), g • W₀ i = W}
  choose idx trans htrans using fun W : J => W.2
  have hJ : ∀ W : J, ∃ x, p x ∈ N ∧ (W : Set E) = connectedComponentIn (p ⁻¹' N) x := fun W =>
    ⟨trans W • w (idx W), by rw [deck_apply]; exact hw _,
      (htrans W).symm.trans (smul_piece_eq _ (hw _))⟩
  let ψ : J → (Fin 4 → E) → ℝ := fun W v => Ψ (idx W) fun k => (trans W)⁻¹ • v k
  have hψ : ∀ (W : J) i (g : deckTransformations p), g • W₀ i = W →
      ∀ v, ψ W v = Ψ i fun k => g⁻¹ • v k := by
    intro W i g hg v
    have h := (hg.trans (htrans W).symm)
    obtain rfl : i = idx W := hinj (by
      have hp' := congrArg (p '' ·) h
      simp only [image_smul_set] at hp'
      exact (image_piece hcov (hw i)).symm.trans (hp'.trans (image_piece hcov (hw _))))
    have hs : ((trans W)⁻¹ * g) • W₀ (idx W) = W₀ (idx W) := by
      rw [mul_smul, h, inv_smul_smul]
    refine Eq.trans ?_ (hΨinv _ _ hs fun k => g⁻¹ • v k)
    exact congrArg (Ψ (idx W)) (funext fun k => (congrArg (fun x => (trans W)⁻¹ • x)
      (smul_inv_smul g (v k))).symm.trans (mul_smul _ g _).symm)
  have hlab : ∀ (W : J) v, ψ W v ≠ 0 →
      Injective fun k => CutSides.sideLabel (p ⁻¹' A) (W : Set E) (v k) := by
    intro W v hv
    have h := not_imp_comm.1 (hΨ0 _ _) hv
    intro k l hkl
    refine h ?_
    refine smul_left_cancel (trans W) ?_
    rw [smul_sideLabel hc hc0 hcl hN hcov _ (hw _), smul_sideLabel hc hc0 hcl hN hcov _ (hw _),
      smul_inv_smul, smul_inv_smul, htrans W]
    exact hkl
  have hone : ∀ v W W', ψ W v ≠ 0 → ψ W' v ≠ 0 → W = W' := fun v W W' h h' =>
    Subtype.ext (subsingleton_lifts_injective_sideLabel hcov hc hc0 hcl hN v
      ⟨hJ W, hlab W v h⟩ ⟨hJ W', hlab W' v h'⟩)
  have hfin : ∀ v, (support fun W => ψ W v).Finite := fun v =>
    Set.Subsingleton.finite fun W h W' h' => hone v W W' h h'
  refine ⟨fun v => ∑ᶠ W, ψ W v, fun v => ?_, funext fun v => ?_, fun g v => ?_,
    fun i v hv => ?_, fun v k l hkl hv => ?_, fun hΨlab v u h => ?_⟩
  · by_cases h : ∃ W, ψ W v ≠ 0
    · obtain ⟨W, hW⟩ := h
      dsimp only
      rw [finsum_eq_single _ W fun W' hne => not_not.1 fun h' => hne (hone v W' W h' hW)]
      exact hΨ1 _ _
    · push Not at h
      simp [finsum_eq_zero_of_forall_eq_zero h]
  · rw [coboundary_apply]
    simp only [mul_finsum' _ _ (hfin _)]
    rw [← finsum_sum_comm _ _ fun i _ => (hfin _).subset (support_mul_subset_right _ _)]
    refine finsum_eq_zero_of_forall_eq_zero fun W => ?_
    have h := congrFun (hΨ (idx W)) fun k => (trans W)⁻¹ • v k
    rw [coboundary_apply] at h
    exact h
  · let e : J → J := fun W => ⟨g • (W : Set E), idx W, g * trans W,
      by rw [mul_smul, htrans]⟩
    refine (finsum_eq_of_bijective e ⟨fun W W' h =>
      Subtype.ext (smul_left_cancel g (congrArg Subtype.val h)), fun W =>
        ⟨⟨g⁻¹ • (W : Set E), idx W, g⁻¹ * trans W, by rw [mul_smul, htrans]⟩,
          Subtype.ext (smul_inv_smul g (W : Set E))⟩⟩ fun W => ?_).symm
    rw [hψ (e W) (idx W) (g * trans W) (by rw [mul_smul, htrans])]
    exact congrArg (Ψ (idx W)) (funext fun k => by
      rw [mul_inv_rev]
      exact (congrArg ((trans W)⁻¹ • ·) (inv_smul_smul g (v k))).symm.trans (mul_smul _ _ _).symm)
  · let W : J := ⟨W₀ i, i, 1, one_smul _ _⟩
    have hother : ∀ W' : J, W' ≠ W → ψ W' v = 0 := by
      intro W' hne
      by_contra h'
      obtain ⟨x, hx, hW'⟩ := hJ W'
      refine absurd ((hlab W' v h') (a₁ := 0) (a₂ := 1) ?_) (by decide)
      show CutSides.sideLabel _ (W' : Set E) (v 0) = CutSides.sideLabel _ (W' : Set E) (v 1)
      rw [hW']
      exact sideLabel_eq_of_lift hcov hc hc0 hcl hN hx
        (fun h => hne (Subtype.ext (hW'.trans h))) (hv 0) (hv 1)
    dsimp only
    rw [finsum_eq_single _ W hother, hψ W i 1 (one_smul _ _)]
    simp
  · refine finsum_eq_zero_of_forall_eq_zero fun W => ?_
    by_contra h'
    obtain ⟨x, hx, hW⟩ := hJ W
    refine hkl (hlab W v h' ?_)
    show CutSides.sideLabel _ (W : Set E) (v k) = CutSides.sideLabel _ (W : Set E) (v l)
    rw [hW]
    exact hv x hx
  · refine finsum_congr fun W => hΨlab _ _ _ fun k => ?_
    obtain ⟨x, hx, hW⟩ := hJ W
    refine smul_left_cancel (trans W) ?_
    rw [smul_sideLabel hc hc0 hcl hN hcov _ (hw _), smul_sideLabel hc hc0 hcl hN hcov _ (hw _),
      smul_inv_smul, smul_inv_smul, htrans W, hW]
    exact h x hx k

include hp hc hc0 hcl hN in
/-- **The pieces bound the simplicial volume from below**: for a manifold cut along injective
tori the simplicial volumes with small boundary of the pieces sum to at most the simplicial
volume. -/
theorem tsum_smallBoundaryVolume_le_simplicialVolume [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [NormalSpace E] (hM : IsTopologicalManifold (2 + 1) M)
    (hbd : HasToroidalBoundary M) (hAM : A = manifoldBoundary (2 + 1) M) {k : ℕ}
    (eS : S ≃ₜ Fin k × (Circle × Circle))
    (htor : ∀ y ∈ S, IsPi1Injective (connectedComponentIn S y) ∧
      Nonempty (↥(connectedComponentIn S y) ≃ₜ Circle × Circle))
    (μ : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) M)ᶜ)
    (ν : ∀ P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
      ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) ↥(P : Set M))ᶜ) :
    ∑' P, smallBoundaryVolume (ν P) ≤ ENNReal.ofReal (simplicialVolume μ) := by
  classical
  subst hAM
  have hNS : IsCutAlong S N := ⟨c, hc, hc0, hcl, hN⟩
  obtain ⟨hfinite, hpieces⟩ := cutPieces_of_isCutAlong hM hbd eS hNS
  let _ : Fintype {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x} := hfinite.fintype
  obtain ⟨hNc, hNm, -, -⟩ := cut_isManifold hM hbd eS hNS
  have : CompactSpace N := isCompact_iff_compactSpace.1 hNc.isCompact
  have := hNm.locallyPathConnectedSpace
  let A := manifoldBoundary (2 + 1) M
  have := hM.locallyPathConnectedSpace
  have hAc : IsClosed A :=
    isClosed_boundary_of_forall_exists_chart fun y => hM.exists_halfSpace_chart y
  have hA : Disjoint A (range c) := disjoint_left.2 fun _ ha ⟨q, hq⟩ =>
    notMem_boundary_band eS hc q (hq ▸ ha)
  obtain ⟨z, hz, hzμ⟩ := exists_fundamental_chain hM μ
  obtain ⟨wc, v, b, heq, hv, hwc⟩ := exists_cut_chain hM hbd eS hc hc0 hcl hN _ rfl μ z hz hzμ
  choose hwb ν' hν' using hwc
  have hcompact : ∀ P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
      CompactSpace ↥(P : Set M) := fun P => (hpieces P P.2).1
  have hconn : ∀ P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
      ConnectedSpace ↥(P : Set M) := by
    rintro ⟨_, x, hx, rfl⟩
    exact isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx)
  have hvol : ∀ P, smallBoundaryVolume (ν P) = smallBoundaryVolume (ν' P) := fun P => by
    have := hcompact P
    have := hconn P
    exact smallBoundaryVolume_congr (hpieces P P.2).2.1 (Homeomorph.refl _) (hpieces P P.2).2.1
      (ν P) (ν' P)
  have hne : ∀ P, smallBoundaryVolume (ν' P) ≠ ⊤ := fun P => by
    have := hcompact P
    exact SmallBoundary.smallBoundaryVolume_ne_top (hpieces P P.2).2.1 (hpieces P P.2).2.2.1 _
  -- a point over each piece
  have hsurj : ∀ x : M, ∃ e, p e = x := fun x => by
    obtain ⟨τ, hτ⟩ := hp.exists_lift (ContinuousMap.const (Splx 0) x)
    exact ⟨_, DFunLike.congr_fun hτ (stdSimplex.vertex 0)⟩
  have hpt : ∀ P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
      ∃ e, p e ∈ N ∧ connectedComponentIn N (p e) = P := fun P => by
    obtain ⟨x, hx, hP⟩ := P.2
    obtain ⟨e, rfl⟩ := hsurj x
    exact ⟨e, hx, hP.symm⟩
  choose w hwN hwP using hpt
  have hinjw : Injective fun P => connectedComponentIn N (p (w P)) := fun P Q h =>
    Subtype.ext ((hwP P).symm.trans (h.trans (hwP Q)))
  rw [tsum_fintype]
  simp only [hvol]
  have hV0 : 0 ≤ simplicialVolume μ := by
    simpa [linearCombination_apply] using linearCombination_le_simplicialVolume hM hz hzμ
      (F := fun _ => 0) (fun _ => by simp [cobdry]) (fun _ => by simp) fun _ _ => rfl
  rw [ENNReal.le_ofReal_iff_toReal_le (ENNReal.sum_ne_top.2 fun P _ => hne P) hV0,
    ENNReal.toReal_sum fun P _ => hne P]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set m : ℕ := Fintype.card {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x}
  set ε := δ / (m + 1) with hεdef
  have hε : 0 < ε := div_pos hδ (by positivity)
  let t := fun P => max ((smallBoundaryVolume (ν' P)).toReal - ε) 0
  -- the cocycles of the pieces
  have key : ∀ P, ∃ Ψ : (Fin 4 → E) → ℝ, (∀ u, |Ψ u| ≤ 1) ∧ coboundary E 3 Ψ = 0 ∧
      (∀ g : deckTransformations p,
        g • connectedComponentIn (p ⁻¹' N) (w P) = connectedComponentIn (p ⁻¹' N) (w P) →
          ∀ u, Ψ (fun i => g • u i) = Ψ u) ∧
      (∀ u, ¬ Injective (fun i =>
        CutSides.sideLabel (p ⁻¹' A) (connectedComponentIn (p ⁻¹' N) (w P)) (u i)) → Ψ u = 0) ∧
      ∀ F : C(Splx 3, ↥(P : Set M)) → ℝ,
        (∀ (τ : C(Splx 3, E)) σ, range τ ⊆ connectedComponentIn (p ⁻¹' N) (w P) →
          (∀ s, p (τ s) = σ s) → F σ = Ψ (vertexTuple τ)) →
        (∀ σ : C(Splx 3, ↥(P : Set M)), range σ ⊆ manifoldBoundary (2 + 1) ↥(P : Set M) →
          F σ = 0) →
        t P ≤ linearCombination ℤ F (wc P) := by
    intro P
    have := hcompact P
    have := hconn P
    by_cases ht : (smallBoundaryVolume (ν' P)).toReal ≤ ε
    · refine ⟨0, fun _ => by simp, map_zero _, fun _ _ _ => rfl, fun _ _ => rfl,
        fun F hF _ => ?_⟩
      have hF0 : F = fun _ => 0 := funext fun σ => by
        obtain ⟨τ, hτW, hτ⟩ := exists_lift_piece hp.isCoveringMap (hwN P) (hwP P) σ
        exact hF τ σ hτW hτ
      rw [show t P = 0 from max_eq_right (by linarith), hF0]
      simp [linearCombination_apply]
    · have htP : t P = (smallBoundaryVolume (ν' P)).toReal - ε := max_eq_left (by linarith)
      obtain ⟨f, hf1, hf, hdual⟩ := exists_cocycle_of_lt (hpieces P P.2).2.1 (hwb P) (hν' P)
        (hne P) (t := t P) ((ENNReal.ofReal_lt_iff_lt_toReal
          (show 0 ≤ t P from le_max_right _ _) (hne P)).2 (by rw [htP]; linarith))
      obtain ⟨Ψ, hΨ1, hΨ, hΨinv, hΨ0, b', hb', hfb⟩ :=
        exists_piece_cocycle hp hc hc0 hcl hN hA htor (hwN P) (hwP P) hf hf1
      refine ⟨Ψ, hΨ1, hΨ, hΨinv, hΨ0, fun F hF hFB => hdual F b' hb' (fun σ => ?_) hFB⟩
      obtain ⟨τ, hτW, hτ⟩ := exists_lift_piece hp.isCoveringMap (hwN P) (hwP P) σ
      rw [hF τ σ hτW hτ]
      exact hfb τ σ hτW hτ
  choose Ψ hΨ1 hΨ hΨinv hΨ0 hΨle using key
  obtain ⟨Φ, hΦ1, hΦ, hΦinv, hΦP, hΦ0, -⟩ :=
    exists_total_cocycle hc hc0 hcl hN hp.isCoveringMap w hwN hinjw Ψ hΨ1 hΨ hΨinv hΨ0
  obtain ⟨F, hF, hFc⟩ := exists_cochain_vertexTuple hp.isCoveringMap hsurj Φ hΦinv
  -- it vanishes on the simplices in the boundary and in the slab
  have hF0 : ∀ σ : C(Splx 3, M),
      (∀ s, σ s ∈ A ∪ c '' {q | q.2 ∈ Icc (-1 : ℝ) 1}) → F σ = 0 := by
    intro σ hσ
    obtain ⟨τ, rfl⟩ := hp.exists_lift σ
    rw [hF]
    have : PreconnectedSpace (Splx 3) := by
      exact Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (3 + 1))).isPreconnected
    refine hΦ0 _ 0 1 (by decide) fun x hx => ?_
    exact sideLabel_eq_of_isPreconnected hp.isCoveringMap hc hc0 hcl hN hA hAc hx
      (isPreconnected_range τ.continuous) (by rintro _ ⟨s, rfl⟩; exact hσ s) (mem_range_self _)
      (mem_range_self _)
  have hFv : linearCombination ℤ F v = 0 := by
    rw [linearCombination_apply]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    simp only
    rw [hF0 σ fun s => (hv σ hσ).imp (fun h => h ⟨s, rfl⟩) (fun h => h ⟨s, rfl⟩), smul_zero]
  have hsum : linearCombination ℤ F z =
      ∑ P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x}, linearCombination ℤ
      (fun σ => F ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(P : Set M), M)).comp σ))
        (wc P) := by
    rw [heq, map_add, map_add, map_sum, hFv, add_zero, ← linearCombination_cobdry,
      show cobdry M (2 + 1) F = 0 from funext (hFc hΦ), linearCombination_zero,
      LinearMap.zero_apply, add_zero]
    exact Finset.sum_congr rfl fun P _ => by
      rw [push, lmapDomain_apply, linearCombination_mapDomain]
      rfl
  have hle : ∑ P, t P ≤ simplicialVolume μ := by
    refine le_trans ?_ (linearCombination_le_simplicialVolume hM hz hzμ (hFc hΦ)
      (fun σ => ?_) fun σ hσ => hF0 σ fun s => Or.inl (hσ ⟨s, rfl⟩))
    · rw [hsum]
      refine Finset.sum_le_sum fun P _ => hΨle P _ (fun τ σ hτW hτ => ?_) fun σ hσ => hF0 _ ?_
      · refine Eq.trans ?_ (hΦP P (vertexTuple τ) fun i => hτW ⟨_, rfl⟩)
        exact (congrArg F (ContinuousMap.ext fun s => (hτ s).symm)).trans (hF τ)
      · intro s
        obtain ⟨P, x, hx, rfl⟩ := P
        exact mem_boundary_or_slab_of_mem_boundary_piece hcl hN _ (hσ ⟨s, rfl⟩)
    · obtain ⟨τ, rfl⟩ := hp.exists_lift σ
      rw [hF]
      exact hΦ1 _
  have hsub : ∑ P, (smallBoundaryVolume (ν' P)).toReal ≤ ∑ P, t P + (m : ℝ) * ε := by
    refine (Finset.sum_le_sum (g := fun P => t P + ε) fun P _ => ?_).trans_eq ?_
    · have := le_max_left ((smallBoundaryVolume (ν' P)).toReal - ε) 0
      simp only [t]
      linarith
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmε : (m : ℝ) * ε ≤ δ := by
    rw [hεdef, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end Manifold3.Additivity
