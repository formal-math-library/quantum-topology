import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.AuxiliaryEdgeValue
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.SetupReadings

/-!
# The boundaries of the weighted fundamental cycle at the auxiliary circle of a setup

The carried circles of a setup carry no triangle, so at an edge of the carried knot
the fundamental cycle weighted by linking values of the link with the knot has as boundary the
incidence of the head for the knot, and nothing for a component off its tube.

## Main results

* `Canon.Link.IsShiftedSetup.card_le_two`
* `Canon.Link.IsShiftedSetup.weightedChain_weightedChain_auxiliary`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Real
open Canon.SolidTorusCore
open Canon.BasedChainComplex (weightedChain)

namespace Canon

namespace Link.IsShiftedSetup

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)] [Fintype (Σ n, Cell M n)]
  [Fintype (Cell M 3)] [DecidableEq (Cell M 2)]
  {o : ManifoldOrientation (𝓡 3) M} {L U : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {δ : Fin L.numComponents → ℝ}
  {τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {T : SmoothTriangulation 3 M}
  {Q : Fin L.numComponents ⊕ Fin U.numComponents → Finset (Fin T.numVertices)}
  {f : Fin L.numComponents ⊕ Fin U.numComponents → C(ℝ, ℂ)}
  {d : Fin L.numComponents ⊕ Fin U.numComponents → ℝ × ℝ → ℂ} {h g : M ≃ₜ M}
  {cell : (Σ n, Cell M n) ≃ {s // s ∈ T.complex.faces}}

omit [CompactSpace M] [ConnectedSpace M] [Fintype (Cell M 3)] [DecidableEq (Cell M 2)] in
/-- In a setup the subcomplexes of the carried cores and of the link have no triangle. -/
theorem card_le_two (S : IsShiftedSetup δ ψ σ τU T Q f d h g)
    (gl : L.IsSurgeryGluing o τ ψ fun i q => σ i (q.1, squeeze (δ i) q.2))
    (hcell : ∀ a, (cell a).1.card = a.1 + 1 ∧
      RelCWComplex.openCell a.1 a.2 = T.openSimplexImage (cell a).1)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
    (hsC : s ⊆ Finset.univ.biUnion Q) : s.card ≤ 2 := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨a, ha⟩ := S.exists_subset s hs hsC
  have hd := isLocalDiffeomorphAt_coresLinkTubes gl S.isOpenTubeFamily
    S.notMem_sphereImage a
  have hc : Continuous fun t : ℝ => h (coresLinkTubes δ ψ σ τU a (t, 0)) :=
    h.continuous.comp ((continuous_iff_continuousAt.2 fun p =>
      (hd p).contMDiffAt.continuousAt).comp (continuous_id.prodMk continuous_const))
  obtain ⟨c, hc'⟩ := exists_circleMap_of_periodic hc fun t => congrArg h
    (coresLinkTubes_periodic gl S.isOpenTubeFamily a t 0)
  have hsurj : ∀ z : Circle, ∃ t : ℝ, Circle.exp (2 * π * t) = z := fun z =>
    ⟨Complex.arg z / (2 * π), by rw [show 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z by
      field_simp, Circle.exp_arg]⟩
  have hinj : Injective c := fun z w e => by
    obtain ⟨t, rfl⟩ := hsurj z
    obtain ⟨u, rfl⟩ := hsurj w
    rw [hc', hc'] at e
    obtain ⟨-, -, m, hm⟩ := S.eq_imp a a _ _ (h.injective e)
    simp only at hm
    rw [hm, mul_add, show 2 * π * (m : ℝ) = (m : ℝ) * (2 * π) by ring, Circle.exp_add,
      Circle.exp_int_mul_two_pi, mul_one]
  have hr : range c = T.simplex (Q a) := by
    have : range c = h '' range (fun t : ℝ => coresLinkTubes δ ψ σ τU a (t, 0)) := by
      refine Subset.antisymm (range_subset_iff.2 fun z => ?_) ?_
      · obtain ⟨t, rfl⟩ := hsurj z
        exact ⟨_, ⟨t, rfl⟩, (hc' t).symm⟩
      · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨_, hc' t⟩
    rw [this]
    rcases a with i | j
    · simp only [coresLinkTubes, Sum.elim_inl, squeeze_zero, S.image_core]
    · simp only [coresLinkTubes, Sum.elim_inr, S.isOpenTubeFamily.core, S.image_link]
  obtain ⟨hdeg, -⟩ := SmoothTriangulation.exists_circle_edges hcell hinj hr
  obtain ⟨b, hb⟩ := cell.surjective ⟨s, hs⟩
  have h₁ := hdeg b (by rw [hb]; exact ha)
  have h₂ := (hcell b).1
  rw [hb] at h₂
  simp at *; omega

/-- The boundary of the weighted fundamental cycle at an edge of the knot. -/
theorem weightedChain_weightedChain_auxiliary (S : IsShiftedSetup δ ψ σ τU T Q f d h g)
    (u : Fin U.numComponents)
    (gl : L.IsSurgeryGluing o τ ψ fun i q => σ i (q.1, squeeze (δ i) q.2))
    (hcell : ∀ a, (cell a).1.card = a.1 + 1 ∧
      RelCWComplex.openCell a.1 a.2 = T.openSimplexImage (cell a).1)
    {nz : Cell M 3 → ℤ}
    (hcyc : ∀ G, ∑ t, ∑ k : Fin 4, (if (T.toTriangulation.isSimplicialCells cell hcell).facet t k
      = G then (-1) ^ (k : ℕ) * nz t else 0) = 0)
    (hfund : IsFundamentalCycle o (∑ t, nz t •
      ((T.toTriangulation.isSimplicialCells cell hcell).simplexOf t).toChain))
    {μ : (Σ n, Cell M n) → ℝ} (hμn : ∀ t, μ ⟨3, t⟩ = nz t) (hμ : ∀ a, μ a ≠ 0 → a.1 = 3)
    {C : Finset (Fin T.numVertices)}
    (hQC : ∀ a, Q a ⊆ C) (hCface : ∀ t ∈ T.complex.faces, t ⊆ C → ∃ a, t ⊆ Q a)
    {L₂ : Link} (hL₂ : L.sphereImage ⊆ L₂.sphereImage)
    (e : ↥(L₂.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ) (he : ∀ q, (e q : M) = h (ψ q))
    {Φ : Fin L.numComponents ⊕ Fin U.numComponents → C(ℝ × ℂ, M)}
    (hΦ : ∀ a, (∀ p, Φ a p = h (coresLinkTubes δ ψ σ τU a p)) ∧
      (∀ (p : ℝ × ℂ) (k : ℤ), Φ a (p.1 + k, p.2) = Φ a p) ∧ IsOpenMap (Φ a) ∧
      (∀ p q, Φ a p = Φ a q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k) ∧
      range (fun t : ℝ => Φ a (t, 0)) = T.simplex (Q a) ∧ T.simplex (Q a) ⊆ range (Φ a) ∧
      IsOpen (range (Φ a)) ∧ (∀ p : ℝ × ℂ, p.2 ≠ 0 → Φ a p ∉ T.simplex C))
    {W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L₂.numComponents → ℤ}
    {θ : ↥(T.simplex C)ᶜ → Fin L₂.numComponents → ℤ}
    (hW : ∀ s ∈ T.complex.faces, ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
      (∀ t, (γ t : M) ∈ T.simplex s) → ∀ j,
        W x y j = -L₂.linkingCocycle j (Hurewicz.pathSimplex (γ.map e.symm.continuous)) +
          θ y j - θ x j)
    {pt : {s // s ∈ T.complex.faces} → ↥(T.simplex C)ᶜ}
    (hpt : ∀ b : Σ n, Cell M n, ¬(cell b).1 ⊆ C →
      T.weights (pt (cell b)) = simplexBarycentre (cell b).1)
    {j : Fin L₂.numComponents} {w : (Σ n, Cell M n) → (Σ n, Cell M n) → ℝ}
    (hw : ∀ r t, ¬(cell r).1 ⊆ C → (cell r).1 ⊆ (cell t).1 →
      w r t = ((-W (pt (cell t)) (pt (cell r))) j : ℤ))
    {v v' x : Σ n, Cell M n} (hv : v.1 = 0) (hv' : v'.1 = 0) (hx : x.1 = 1)
    (hne : (cell v).1 ≠ (cell v').1) (hvx : (cell v).1 ⊆ (cell x).1)
    (hvx' : (cell v').1 ⊆ (cell x).1) (hxu : (cell x).1 ⊆ Q (Sum.inr u)) {a b : ℝ} (hab : a < b)
    (ha : h (ψ (toSphereThree (U.curve u a))) = cellCenter v.1 v.2)
    (hb : h (ψ (toSphereThree (U.curve u b))) = cellCenter v'.1 v'.2)
    (hseg : ∀ t ∈ Icc a b, h (ψ (toSphereThree (U.curve u t))) ∈ T.simplex (cell x).1) :
    (L₂.curve j = U.curve u →
      weightedChain (fun r t => simplexIncidence (cell r).1 (cell t).1) 1
        (weightedChain (fun r t => simplexIncidence (cell r).1 (cell t).1) w μ) x =
          simplexIncidence (cell v').1 (cell x).1) ∧
    ((∀ p s, L₂.curve j s ≠ τU u p) →
      weightedChain (fun r t => simplexIncidence (cell r).1 (cell t).1) 1
        (weightedChain (fun r t => simplexIncidence (cell r).1 (cell t).1) w μ) x = 0) := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hfc : Injective fun r : Σ n, Cell M n => (cell r).1 :=
    Subtype.val_injective.comp cell.injective
  have hC2 : ∀ r, (cell r).1 ⊆ C → (cell r).1.card ≤ 2 := fun r hr => by
    obtain ⟨a, ha⟩ := hCface _ (cell r).2 hr
    exact S.card_le_two gl hcell (cell r).2
      (ha.trans (Finset.subset_biUnion_of_mem Q (Finset.mem_univ a)))
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 ((hcell v).1.trans (by rw [hv]))
  obtain ⟨p', hp'⟩ := Finset.card_eq_one.1 ((hcell v').1.trans (by rw [hv']))
  have hpp : p ≠ p' := fun e' => hne (by rw [hp, hp', e'])
  have htp : (cell x).1 = {p, p'} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · exact Finset.insert_subset (hvx (hp ▸ Finset.mem_singleton_self p))
        (hp' ▸ hvx')
    · rw [(hcell x).1, hx, Finset.card_pair hpp]
  have hΦ0 : ∀ t : ℝ, Φ (Sum.inr u) (t, 0) = h (ψ (toSphereThree (U.curve u t))) := fun t => by
    rw [(hΦ _).1]
    simp only [coresLinkTubes, Sum.elim_inr, S.isOpenTubeFamily.core]
  have hmem : ∀ (b : Σ n, Cell M n), cellCenter b.1 b.2 ∈ T.simplex (cell b).1 := fun b =>
    (SmoothTriangulation.cellCenter_mem_simplex_iff hcell _ b).2 subset_rfl
  have hw' : ∀ r t, (cell r).1 ⊆ (cell t).1 → ¬(cell r).1 ⊆ C →
      ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
        (T.homeo.symm x : Fin T.numVertices → ℝ) = simplexBarycentre (cell t).1 →
        (T.homeo.symm y : Fin T.numVertices → ℝ) = simplexBarycentre (cell r).1 →
        (∀ l : unitInterval, (γ l : M) ∈ T.simplex (cell t).1) →
          w r t = ((L₂.linkingCocycle j (Hurewicz.pathSimplex (γ.map e.symm.continuous)) +
            (-θ y j - -θ x j) : ℤ) : ℝ) := fun r t hrt hr z y γ hz hy hγ => by
    have hinj : ∀ (z : ↥(T.simplex C)ᶜ) (b : Σ n, Cell M n), ¬(cell b).1 ⊆ C →
        (T.homeo.symm z : Fin T.numVertices → ℝ) = simplexBarycentre (cell b).1 →
          z = pt (cell b) := fun z b hb hz =>
      Subtype.ext (T.homeo.symm.injective (Subtype.ext (hz.trans (hpt b hb).symm)))
    have hez := hinj z t (fun h' => hr (hrt.trans h')) hz
    have hey := hinj y r hr hy
    rw [hw r t hr hrt, ← hez, ← hey, Pi.neg_apply, hW _ (cell t).2 z y γ hγ j]
    push_cast
    ring
  have hpa : Φ (Sum.inr u) (a, 0) ∈ T.simplex {p} := by rw [hΦ0, ha, ← hp]; exact hmem v
  have hpb : Φ (Sum.inr u) (b, 0) ∈ T.simplex {p'} := by rw [hΦ0, hb, ← hp']; exact hmem v'
  rw [hp']
  refine ⟨gl.weightedChain_weightedChain_eq_incidence_of_auxiliary S.isOpenTubeFamily
      (S.notMem_sphereImage u) S.homotopic T (T.toTriangulation.isSimplicialCells cell hcell)
      hcyc hfund hfc (fun k a => ⟨⟨k, a⟩, rfl⟩) (fun r => ⟨r.1, r.2, rfl⟩) (fun r s => rfl)
      (fun t r e' => by rw [hfc (a₁ := r) (a₂ := ⟨3, t⟩) e', hμn])
      (fun r h0 => by rw [(hcell r).1, hμ r h0]) (hQC (Sum.inr u)) hC2 hL₂ e he
      (fun p => (hΦ (Sum.inr u)).1 p) (hΦ _).2.1 (hΦ _).2.2.1 (hΦ _).2.2.2.1
      (hΦ _).2.2.2.2.2.2.2 (hΦ _).2.2.2.2.1 (fun z => -θ z j) hw' hxu hpp htp hab hpa hpb
      fun t ht => hΦ0 t ▸ hseg t ht,
    gl.weightedChain_weightedChain_eq_zero_of_auxiliary S.isOpenTubeFamily
      (S.notMem_sphereImage u) S.homotopic T (T.toTriangulation.isSimplicialCells cell hcell)
      hcyc hfund hfc (fun k a => ⟨⟨k, a⟩, rfl⟩) (fun r => ⟨r.1, r.2, rfl⟩) (fun r s => rfl)
      (fun t r e' => by rw [hfc (a₁ := r) (a₂ := ⟨3, t⟩) e', hμn])
      (fun r h0 => by rw [(hcell r).1, hμ r h0]) (hQC (Sum.inr u)) hC2 hL₂ e he
      (fun p => (hΦ (Sum.inr u)).1 p) (hΦ _).2.1 (hΦ _).2.2.1 (hΦ _).2.2.2.1
      (hΦ _).2.2.2.2.2.2.2 (hΦ _).2.2.2.2.1 (fun z => -θ z j) hw' hxu hpp htp hab hpa hpb
      fun t ht => hΦ0 t ▸ hseg t ht⟩

end Link.IsShiftedSetup

end Canon

end
