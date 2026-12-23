/-
Products of powers of orientations.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.RelativeLines
import Canon.StatementNotions.OpenModuli.SurfaceChains

/-!
# Products of powers of orientations

The isomorphism of the determinant lines of a glued surface takes powers of orientations of the
pieces to powers of the glued orientation.

## Main results

* `StatementNotions.OpenModuli.OpenClosedFamily.relativeEquiv_apply_tmul`
-/

open AlgebraicTopology ChainFactorization DetCohomology Function Module Set TensorProduct

universe u v

namespace StatementNotions.OpenModuli

section Pairs

variable {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z] {A : Set S}
  {B : Set T} {C : Set Z} {K : Type v} [CommRing K] {d : ℤ} {f : C(S, Z)} {g : C(T, Z)}

theorem IsPairGluing.eq_smul_power (h : IsPairGluing A B C f g) (a : Res (relCoboundary A))
    (b : Res (relCoboundary B)) (c : Res (relCoboundary C)) {o : PairOrientation A}
    {o' : PairOrientation B} {o'' : PairOrientation C} (H : PairOrientation.IsGlued f g o o' o'')
    {s : pairLine K d A} {s' : pairLine K d B} {s'' : pairLine K d C}
    (hs : ∀ p q r t e x x' y y' z z', IsAdapted f g p q r t e x x' y y' z z' →
      s''.1 _ _ z z' = (d * (t * (q + e))).negOnePow • (s'.1 _ _ y y' * s.1 _ _ x x')) {r r' : K}
    (hr : s = r • o.power K d) (hr' : s' = r' • o'.power K d) :
    s'' = (r' * r) • o''.power K d := by
  obtain ⟨p, q, k, t, e, x, x', y, y', z, z', hx⟩ := h.exists_isAdapted a b c
  subst hr hr'
  refine linePower.ext_apply z z' ((hs _ _ _ _ _ _ _ _ _ _ _ hx).trans ?_)
  exact (PairOrientation.mul_power_eq ((h.apply_eq_of_isGlued a b c H hx).trans
    (mul_right_comm _ _ _)) r' r _ (by push_cast; rfl)).symm

/-- The products of multiples of powers of glued orientations do not depend on the choice of the
orientations of the pieces. -/
theorem PairOrientation.IsGlued.exists_smul_power_eq {o p : PairOrientation A}
    {o' p' : PairOrientation B} {q : PairOrientation C} (H : IsGlued f g p p' q)
    (ho : o = p ∨ o = -p) (ho' : o' = p' ∨ o' = -p') {m n m' n' : ℕ}
    (b : Basis (Fin m) ℤ (relativeCohomology ℤ S ℤ A 0))
    (c : Basis (Fin n) ℤ (relativeCohomology ℤ S ℤ A 1))
    (b' : Basis (Fin m') ℤ (relativeCohomology ℤ T ℤ B 0))
    (c' : Basis (Fin n') ℤ (relativeCohomology ℤ T ℤ B 1)) {r s r' s' : K}
    (hr : s • p.power K d = r • o.power K d) (hr' : s' • p'.power K d = r' • o'.power K d) :
    ∃ o'', IsGlued f g o o' o'' ∧ (s' * s) • q.power K d = (r' * r) • o''.power K d := by
  obtain ⟨q, H, h⟩ : ∃ q', IsGlued f g o p' q' ∧
      (s' * s) • q.power K d = (s' * r) • q'.power K d := by
    rcases ho with rfl | rfl
    · exact ⟨q, H, by rw [eq_of_smul_power_eq hr b c]⟩
    · rw [power_neg, smul_smul] at hr
      exact ⟨-q, H.neg_left, by
        rw [eq_of_smul_power_eq hr b c, power_neg, smul_smul, mul_assoc]⟩
  rw [h]
  rcases ho' with rfl | rfl
  · exact ⟨q, H, by rw [eq_of_smul_power_eq hr' b' c']⟩
  · rw [power_neg, smul_smul] at hr'
    exact ⟨-q, H.neg_right, by
      rw [eq_of_smul_power_eq hr' b' c', power_neg, smul_smul, mul_right_comm]⟩

end Pairs

namespace OpenClosedFamily

variable {L K : Type u} [CommRing K] {d : ℤ} {n : ℕ} {α α' β β' γ γ' : OpenBoundary L}
  {X : OpenClosedFamily α.1 α'.1 n} {Y : OpenClosedFamily β.1 β'.1 n}
  {Z : OpenClosedFamily γ.1 γ'.1 n}

theorem relativeEquiv_apply_tmul
    {f : C(ExtendedSimplex n × X.carrier, ExtendedSimplex n × Z.carrier)}
    {g : C(ExtendedSimplex n × Y.carrier, ExtendedSimplex n × Z.carrier)}
    (h : IsPairGluing X.outgoingPart Y.outgoingPart Z.outgoingPart f g)
    {φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart} (hφ : surfaceLine.IsGluing f g φ)
    {o : PairOrientation X.outgoingPart} {o' : PairOrientation Y.outgoingPart}
    {o'' : PairOrientation Z.outgoingPart} (H : PairOrientation.IsGlued f g o o' o'')
    {s : surfaceLine K d X.outgoingPart} {s' : surfaceLine K d Y.outgoingPart} {r r' : K}
    (hs : X.relativeEquiv s = r • o.power K d) (hs' : Y.relativeEquiv s' = r' • o'.power K d) :
    Z.relativeEquiv (φ (s' ⊗ₜ s)) = (r' * r) • o''.power K d :=
  h.eq_smul_power X.nonempty_res.some Y.nonempty_res.some Z.nonempty_res.some H
    (fun _ _ _ _ _ _ _ _ _ _ _ hx => hφ _ _ _ _ _ _ _ _ _ _ _ hx s s' _ _ _
      (isRelative_iff.2 rfl) (isRelative_iff.2 rfl) (isRelative_iff.2 rfl)) hs hs'

theorem relativeEquiv_apply_tmul_of_isGlued {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} {hi : X.IsEmbedding Z i}
    {hj : Y.IsEmbedding Z j} (h : IsPairGluing X.outgoingPart Y.outgoingPart Z.outgoingPart
      (totalMap hi.1.1) (totalMap hj.1.1))
    {φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart}
    (hφ : surfaceLine.IsGluing (totalMap hi.1.1) (totalMap hj.1.1) φ) {o : X.toOpen.DetOrientation}
    {o' : Y.toOpen.DetOrientation} {o'' : Z.toOpen.DetOrientation}
    (H : SurfaceFamily.IsGlued i j o o' o'') {s : surfaceLine K d X.outgoingPart}
    {s' : surfaceLine K d Y.outgoingPart} {r r' : K} (hs : X.relativeEquiv s = r • o.power K d)
    (hs' : Y.relativeEquiv s' = r' • o'.power K d) :
    Z.relativeEquiv (φ (s' ⊗ₜ s)) = (r' * r) • o''.power K d := by
  obtain ⟨f, g, hf, hg, H⟩ := H
  obtain rfl : f = totalMap hi.1.1 := ContinuousMap.ext hf
  obtain rfl : g = totalMap hj.1.1 := ContinuousMap.ext hg
  exact relativeEquiv_apply_tmul h hφ H hs hs'

theorem IsComposite.relativeEquiv_lineEquiv {Y : OpenClosedFamily α'.1 γ'.1 n}
    {Z : OpenClosedFamily α.1 γ'.1 n} {i j} (h : IsComposite X Y Z i j)
    {o : X.toOpen.DetOrientation} {o' : Y.toOpen.DetOrientation} {o'' : Z.toOpen.DetOrientation}
    (H : SurfaceFamily.IsGlued i j o o' o'') {s : surfaceLine K d X.outgoingPart}
    {s' : surfaceLine K d Y.outgoingPart} {r r' : K} (hs : X.relativeEquiv s = r • o.power K d)
    (hs' : Y.relativeEquiv s' = r' • o'.power K d) :
    Z.relativeEquiv (h.lineEquiv K d (s' ⊗ₜ s)) = (r' * r) • o''.power K d :=
  relativeEquiv_apply_tmul_of_isGlued (hi := h.left) (hj := h.right)
    (isComposite_toOpen_iff.2 h).isPairGluing (h.existsUnique_isGluing K d).choose_spec.1 H hs hs'

theorem IsUnion.relativeEquiv_lineEquiv {Z : OpenClosedFamily (β.union α).1 (β'.union α').1 n} {i j}
    (h : IsUnion Y X Z j i) {o : X.toOpen.DetOrientation} {o' : Y.toOpen.DetOrientation}
    {o'' : SurfaceFamily.DetOrientation (toOpen (α := β.union α) (β := β'.union α') Z)}
    (H : SurfaceFamily.IsGlued i j o o' o'') {s : surfaceLine K d X.outgoingPart}
    {s' : surfaceLine K d Y.outgoingPart} {r r' : K} (hs : X.relativeEquiv s = r • o.power K d)
    (hs' : Y.relativeEquiv s' = r' • o'.power K d) :
    Z.relativeEquiv (h.lineEquiv K d (s' ⊗ₜ s)) = (r' * r) • o''.power K d :=
  relativeEquiv_apply_tmul_of_isGlued (γ := β.union α) (γ' := β'.union α') (hi := h.right)
    (hj := h.left) (isUnion_toOpen_iff.2 h).isPairGluing (h.existsUnique_isGluing K d).choose_spec.1
    H hs hs'

end OpenClosedFamily

end StatementNotions.OpenModuli
