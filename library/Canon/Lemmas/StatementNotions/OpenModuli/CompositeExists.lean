/-
Existence of the family of surfaces glued from two others.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.CompositeOfPieces
import Canon.Lemmas.StatementNotions.OpenModuli.GluedCarrier

/-!
# Gluing families of surfaces

Two families of surfaces over an extended simplex can be glued along the outgoing collars of the
first and the incoming collars of the second.

The outer parts of these collars do not depend on the parameter, so the surfaces are glued there
once and for all.  The two families are then embedded in the glued surface by maps that differ from
the inclusions on the moving parts of the collars.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.exists_isComposite`
* `StatementNotions.OpenModuli.SurfaceFamily.exists_isComposite_eq`
-/

open Set Filter Topology Function Manifold TopologicalSpace
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

section Extend

variable {n : ℕ} {M W : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]

/-- A map of a surface can be changed along finitely many families of strips, if it is kept outside
a closed part of them. -/
theorem exists_changed_along_strips {κ : Type*} [Finite κ]
    {c : κ → ExtendedSimplex n → halfAnnulus → M} (hc : ∀ k, IsEmbeddingFamily (c k))
    (hne : ∀ k k', k ≠ k' → ∀ b z z', c k b z ≠ c k' b z') {A : Set halfAnnulus}
    (hA : ∀ k, IsClosed {q : ExtendedSimplex n × M | ∃ z ∈ A, c k q.1 z = q.2}) {f : M → W}
    (hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f) {g : κ → ExtendedSimplex n → halfAnnulus → W}
    (hg : ∀ k, IsEmbeddingFamily (g k)) (hgf : ∀ k b, ∀ z ∉ A, g k b z = f (c k b z)) :
    ∃ i : ExtendedSimplex n → M → W, IsLocalDiffeomorph ((𝓡 n).prod (𝓡∂ 2))
        ((𝓡 n).prod (𝓡∂ 2)) ∞ (fun q : ExtendedSimplex n × M => (q.1, i q.1 q.2)) ∧
      (∀ k b z, i b (c k b z) = g k b z) ∧ ∀ b x, (∀ k, ∀ z ∈ A, c k b z ≠ x) → i b x = f x := by
  have key : ∀ b x, ∃ w, (∀ k z, c k b z = x → g k b z = w) ∧
      ((∀ k, ∀ z ∈ A, c k b z ≠ x) → w = f x) := fun b x => by
    by_cases h : ∃ k z, c k b z = x
    · obtain ⟨k, z, rfl⟩ := h
      refine ⟨g k b z, fun k' z' e => ?_, fun h => hgf k b z fun hz => h k z hz rfl⟩
      obtain rfl : k' = k := by_contra fun hk => hne k' k hk b _ _ e
      rw [(hc k').injective b e]
    · push Not at h
      exact ⟨f x, fun k z e => (h k z e).elim, fun _ => rfl⟩
  choose i hic hif using key
  refine ⟨i, fun ⟨b, x⟩ => ?_, fun k b z => (hic b _ k z rfl).symm, hif⟩
  by_cases h : ∃ k z, c k b z = x
  · obtain ⟨k, z, rfl⟩ := h
    exact isLocalDiffeomorphAt_of_eventually_comp_eq (w := (b, z))
      (ψ := fun q : ExtendedSimplex n × M => (q.1, i q.1 q.2)) ((hc k).isLocalDiffeomorph (b, z))
      ((hg k).isLocalDiffeomorph (b, z))
      (.of_forall fun q => Prod.ext rfl (hic q.1 _ k q.2 rfl).symm)
  · push Not at h
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (((Diffeomorph.refl (𝓡 n) (ExtendedSimplex n) ∞).isLocalDiffeomorph b).prodMap (hf x)) ?_
    have hcl := isClosed_iUnion_of_finite hA
    filter_upwards [hcl.isOpen_compl.mem_nhds (x := (b, x)) fun hx => by
      obtain ⟨k, z, -, e⟩ := mem_iUnion.1 hx
      exact h k z e] with q hq
    exact Prod.ext rfl (hif q.1 q.2 fun k z hz e => hq (mem_iUnion.2 ⟨k, z, hz, e⟩)).symm

end Extend

namespace SurfaceFamily

variable {L : Type u} {α β γ : OpenClosedBoundary L} {n : ℕ}

/-- The part of the outgoing collars of radius greater than `4` does not move. -/
theorem outgoing_eq (X : SurfaceFamily α β n) (k : Fin β.numOpen) (b b' : ExtendedSimplex n)
    {z : halfAnnulus} (hz : 4 < radius z) : X.outgoing k b z = X.outgoing k b' z :=
  (X.isCollar_outgoing k).eq_of_mem b b' hz

/-- The part of the incoming collars of radius less than `2` does not move. -/
theorem incoming_eq (X : SurfaceFamily α β n) (k : Fin α.numOpen) (b b' : ExtendedSimplex n)
    {z : halfAnnulus} (hz : radius z < 2) : X.incoming k b z = X.incoming k b' z :=
  (X.isCollar_incoming k).eq_of_mem b b' hz

/-- Two families of surfaces can be glued so that they do not move in the glued surface away from
the seams. -/
theorem exists_isComposite_eq (X : SurfaceFamily α β n) (Y : SurfaceFamily β γ n) :
    ∃ (Z : SurfaceFamily α γ n) (i : _) (j : _), IsComposite X Y Z i j ∧
      (∃ f : X.carrier → Z.carrier, ∀ b x,
        (∀ k z, 2 ≤ radius z → X.outgoing k b z ≠ x) → i b x = f x) ∧
      ∃ g : Y.carrier → Z.carrier, ∀ b y,
        (∀ k z, radius z ≤ 4 → Y.incoming k b z ≠ y) → j b y = g y := by
  have b₀ : ExtendedSimplex n := Classical.arbitrary _
  obtain ⟨W, _, _, _, _, f, g, hf, hfi, hg, hgi, hfg, h⟩ := exists_gluing X Y b₀
  obtain ⟨p, q, hp, hpi, hq, hqi, hu, hp2, hq4, hpq⟩ := exists_neck
  have hX := fun k => (X.isCollar_outgoing k).isEmbeddingFamily
  have hY := fun k => (Y.isCollar_incoming k).isEmbeddingFamily
  have h4 : ∀ z w : halfAnnulus, z.1.1 = (4 : ℝ) • w.1.1 → 4 < radius z ∧ radius w < 2 := by
    intro z w e
    have h1 : radius z = 4 * radius w := by
      rw [radius, e, norm_smul, Real.norm_of_nonneg (by norm_num), radius]
    have h2 : 1 < radius w := w.2.1
    have h3 : radius z < 8 := z.2.2
    exact ⟨by linarith, by linarith⟩
  have hb : ∀ b x y, f x = g y ↔ ∃ k, ∃ z w : halfAnnulus, z.1.1 = (4 : ℝ) • w.1.1 ∧
      X.outgoing k b z = x ∧ Y.incoming k b w = y := fun b x y => by
    rw [h]
    refine exists_congr fun k => exists_congr fun z => exists_congr fun w => ?_
    refine and_congr_right fun e => ?_
    rw [X.outgoing_eq k b₀ b (h4 z w e).1, Y.incoming_eq k b₀ b (h4 z w e).2]
  have key : ∀ k, ∃ N : ExtendedSimplex n → halfAnnulus → W, IsEmbeddingFamily N ∧
      (∀ b z, N b (p z) = f (X.outgoing k b z)) ∧ ∀ b w, N b (q w) = g (Y.incoming k b w) :=
    fun k => (IsEmbeddingFamily.const n hp hpi).exists_desc (.const n hq hqi) (fun _ => hu)
      ((IsEmbeddingFamily.const n hf hfi).comp (hX k))
      ((IsEmbeddingFamily.const n hg hgi).comp (hY k))
      fun b z w => by
        rw [hpq, hb b]
        refine ⟨fun e => ⟨k, z, w, e, rfl, rfl⟩, fun ⟨k', z', w', e, e1, e2⟩ => ?_⟩
        obtain rfl : k' = k := by_contra fun hk => X.outgoing_ne k' k hk b _ _ e1
        rwa [← (hX k').injective b e1, ← (hY k').injective b e2]
  choose N hN hNp hNq using key
  have hN1 : ∀ k b u x, N k b u = f x → ∃ z, p z = u ∧ X.outgoing k b z = x := fun k b u x e => by
    rcases hu u with ⟨z, rfl⟩ | ⟨w, rfl⟩
    · exact ⟨z, rfl, hfi ((hNp k b z).symm.trans e)⟩
    · obtain ⟨k', z', w', e0, e1, e2⟩ := (hb b _ _).1 (e.symm.trans (hNq k b w))
      obtain rfl : k' = k := by_contra fun hk => Y.incoming_ne k' k hk b _ _ e2
      obtain rfl := (hY k').injective b e2
      exact ⟨z', (hpq _ _).2 e0, e1⟩
  have hN2 : ∀ k b u y, N k b u = g y → ∃ w, q w = u ∧ Y.incoming k b w = y := fun k b u x e => by
    rcases hu u with ⟨z, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨k', z', w', e0, e1, e2⟩ := (hb b _ _).1 ((hNp k b z).symm.trans e)
      obtain rfl : k' = k := by_contra fun hk => X.outgoing_ne k' k hk b _ _ e1
      obtain rfl := (hX k').injective b e1
      exact ⟨w', ((hpq _ _).2 e0).symm, e2⟩
    · exact ⟨w, rfl, hgi ((hNq k b w).symm.trans e)⟩
  have hNi : ∀ k k' b u u', N k b u = N k' b u' → k = k' ∧ u = u' := fun k k' b u u' e => by
    rcases hu u with ⟨z, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨z', rfl, e'⟩ := hN1 k' b u' _ (e.symm.trans (hNp k b z))
      obtain rfl : k' = k := by_contra fun hk => X.outgoing_ne k' k hk b _ _ e'
      exact ⟨rfl, by rw [(hX k').injective b e']⟩
    · obtain ⟨w', rfl, e'⟩ := hN2 k' b u' _ (e.symm.trans (hNq k b w))
      obtain rfl : k' = k := by_contra fun hk => Y.incoming_ne k' k hk b _ _ e'
      exact ⟨rfl, by rw [(hY k').injective b e']⟩
  obtain ⟨i, hi, hiN, hif⟩ := exists_changed_along_strips hX X.outgoing_ne
    (fun k => X.isClosed_outgoing k one_lt_two) hf hN fun k b z hz => by
      rw [← hNp, hp2 z (not_le.1 hz).le]
  obtain ⟨j, hj, hjN, hjg⟩ := exists_changed_along_strips hY Y.incoming_ne
    (fun k => Y.isClosed_incoming k (by norm_num : (4 : ℝ) < 8)) hg hN fun k b z hz => by
      rw [← hNq, hq4 z (not_le.1 hz).le]
  have hif' : ∀ b x, (∀ k z, X.outgoing k b z ≠ x) → i b x = f x := fun b x h =>
    hif b x fun k z _ => h k z
  have hjg' : ∀ b y, (∀ k z, Y.incoming k b z ≠ y) → j b y = g y := fun b y h =>
    hjg b y fun k z _ => h k z
  have hix : ∀ b x k u, i b x = N k b u → X.outgoing k b u = x := fun b x k u e => by
    by_cases hx : ∃ k z, X.outgoing k b z = x
    · obtain ⟨k', z, rfl⟩ := hx
      obtain ⟨rfl, rfl⟩ := hNi _ _ _ _ _ ((hiN k' b z).symm.trans e)
      rfl
    · push Not at hx
      obtain ⟨z, -, hz⟩ := hN1 k b u x (e.symm.trans (hif' b x hx))
      exact (hx k z hz).elim
  have hjy : ∀ b y k u, j b y = N k b u → Y.incoming k b u = y := fun b y k u e => by
    by_cases hy : ∃ k z, Y.incoming k b z = y
    · obtain ⟨k', z, rfl⟩ := hy
      obtain ⟨rfl, rfl⟩ := hNi _ _ _ _ _ ((hjN k' b z).symm.trans e)
      rfl
    · push Not at hy
      obtain ⟨z, -, hz⟩ := hN2 k b u y (e.symm.trans (hjg' b y hy))
      exact (hy k z hz).elim
  suffices h : ∃ Z : SurfaceFamily α γ n, Z.carrier = W ∧ ∃ F : W → Z.carrier,
      IsComposite X Y Z (fun b => F ∘ i b) fun b => F ∘ j b by
    obtain ⟨Z, -, F, hF⟩ := h
    exact ⟨Z, _, _, hF, ⟨F ∘ f, fun b x h => congrArg F (hif b x h)⟩,
      ⟨F ∘ g, fun b y h => congrArg F (hjg b y h)⟩⟩
  refine exists_isComposite_of_pieces ⟨fun b x x' e => ?_, hi⟩ ⟨fun b y y' e => ?_, hj⟩
    (fun b w => ?_) (fun b x y => ⟨fun e => ?_, ?_⟩) (fun k b b' z hz => ?_) fun k b b' z hz => ?_
  · by_cases hx : ∃ k z, X.outgoing k b z = x
    · obtain ⟨k, z, rfl⟩ := hx
      exact hix b x' k z (e.symm.trans (hiN k b z))
    by_cases hx' : ∃ k z, X.outgoing k b z = x'
    · obtain ⟨k, z, rfl⟩ := hx'
      exact (hix b x k z (e.trans (hiN k b z))).symm
    push Not at hx hx'
    exact hfi ((hif' b x hx).symm.trans (e.trans (hif' b x' hx')))
  · by_cases hy : ∃ k z, Y.incoming k b z = y
    · obtain ⟨k, z, rfl⟩ := hy
      exact hjy b y' k z (e.symm.trans (hjN k b z))
    by_cases hy' : ∃ k z, Y.incoming k b z = y'
    · obtain ⟨k, z, rfl⟩ := hy'
      exact (hjy b y k z (e.trans (hjN k b z))).symm
    push Not at hy hy'
    exact hgi ((hjg' b y hy).symm.trans (e.trans (hjg' b y' hy')))
  · rcases hfg w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · by_cases hx : ∃ k z, X.outgoing k b z = x
      · obtain ⟨k, z, rfl⟩ := hx
        exact .inl ⟨X.outgoing k b (p z), (hiN k b _).trans (hNp k b z)⟩
      · push Not at hx
        exact .inl ⟨x, hif' b x hx⟩
    · by_cases hy : ∃ k z, Y.incoming k b z = y
      · obtain ⟨k, z, rfl⟩ := hy
        exact .inr ⟨Y.incoming k b (q z), (hjN k b _).trans (hNq k b z)⟩
      · push Not at hy
        exact .inr ⟨y, hjg' b y hy⟩
  · by_cases hy : ∃ k z, Y.incoming k b z = y
    · obtain ⟨k, z, rfl⟩ := hy
      exact ⟨k, z, hix b x k z (e.trans (hjN k b z)), rfl⟩
    push Not at hy
    rw [hjg' b y hy] at e
    by_cases hx : ∃ k z, X.outgoing k b z = x
    · obtain ⟨k, z, rfl⟩ := hx
      obtain ⟨w, -, hw⟩ := hN2 k b z y ((hiN k b z).symm.trans e)
      exact (hy k w hw).elim
    push Not at hx
    obtain ⟨k, z, w, -, hz, -⟩ := (hb b x y).1 ((hif' b x hx).symm.trans e)
    exact (hx k z hz).elim
  · rintro ⟨k, z, rfl, rfl⟩
    exact (hiN k b z).trans (hjN k b z).symm
  · have h1 : ∀ b, i b (X.incoming k b z) = f (X.incoming k b z) := fun b =>
      hif b _ fun m u hu e => not_lt.2 (X.radius_le_radius k m b z u e.symm) (hz.trans_le hu)
    rw [h1, h1, X.incoming_eq k b b' hz]
  · have h1 : ∀ b, j b (Y.outgoing k b z) = g (Y.outgoing k b z) := fun b =>
      hjg b _ fun m u hu e => not_lt.2 (Y.radius_le_radius m k b u z e) (lt_of_le_of_lt hu hz)
    rw [h1, h1, Y.outgoing_eq k b b' hz]

/-- Two families of surfaces can be glued. -/
theorem exists_isComposite (X : SurfaceFamily α β n) (Y : SurfaceFamily β γ n) :
    ∃ (Z : SurfaceFamily α γ n) (i : _) (j : _), IsComposite X Y Z i j := by
  obtain ⟨Z, i, j, h, -⟩ := exists_isComposite_eq X Y
  exact ⟨Z, i, j, h⟩

end SurfaceFamily

end StatementNotions.OpenModuli

end
