import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShiftedSetup
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.AuxiliarySetup
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.CircleEdges
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.CoreEdgeLinking
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.CoreLinking
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.PositiveSetup
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.SetupBoundaries

/-!
# The data of the sign theorem at the cores of a surgery

At a setup of a surgery with a further component that links every component once, the linking
values of a component less the entry of the linking matrix times those of the further component
extend over each carried core, winding once round the core of the component and not round the
others, and the boundary of the surface of the further component runs back along each core once.
The tubes are made positive first, so no orientation of them is asked.

## Main results

* `Canon.SpatialFramedLink.exists_setupCoreData`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Real
open Canon.BasedChainComplex (weighted weightedChain)
open Canon.SolidTorusCore

namespace Canon

namespace SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)]
  {T : SmoothTriangulation 3 M} {o : ManifoldOrientation (𝓡 3) M} {L : SpatialFramedLink}
  {U : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : SphereThree → M} {σ : Fin L.numComponents → ℝ × ℂ → M} {δ : Fin L.numComponents → ℝ}
  {τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Q : Fin L.numComponents ⊕ Fin U.numComponents → Finset (Fin T.numVertices)}
  {f : Fin L.numComponents ⊕ Fin U.numComponents → C(ℝ, ℂ)}
  {d : Fin L.numComponents ⊕ Fin U.numComponents → ℝ × ℝ → ℂ} {h g : M ≃ₜ M}

open Classical in
/-- **The data of the sign theorem at a carried core.** The weights are linking values between
the barycentres, changed by a potential that vanishes at the further component. -/
theorem exists_setupCoreData (S : Link.IsShiftedSetup δ ψ σ τU T Q f d h g)
    (hτ₀ : L.toLink.HasTubeFramings τ L.framingNumber)
    (g₀ : L.toLink.IsSurgeryGluing o τ ψ σ)
    (cell : (Σ n, Cell M n) ≃ {s // s ∈ T.complex.faces})
    (hcell : ∀ a, (cell a).1.card = a.1 + 1 ∧
      RelCWComplex.openCell a.1 a.2 = T.openSimplexImage (cell a).1)
    [Fintype (Σ n, Cell M n)] [Fintype (Cell M 3)] [DecidableEq (Cell M 2)]
    {C : Finset (Fin T.numVertices)} (hC : Finset.univ.biUnion Q = C)
    {L₂ : Link} (hsub : L.toLink.sphereImage ⊆ L₂.sphereImage)
    (e₂ : ↥(L₂.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ) (he₂ : ∀ q, (e₂ q : M) = h (ψ q))
    {a b : Fin L.numComponents} {i j : Fin L₂.numComponents} (hi : L₂.curve i = L.curve a)
    (hj : ∀ l, ∃ hd : AreDisjointLoops (L.curve l) (L₂.curve j), Canon.linkingNumber hd = 1)
    {W₂ : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L₂.numComponents → ℤ}
    {θ₂ : ↥(T.simplex C)ᶜ → Fin L₂.numComponents → ℤ}
    (hW₂ : ∀ s ∈ T.complex.faces, ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
      (∀ t, (γ t : M) ∈ T.simplex s) → ∀ l, W₂ x y l =
        -L₂.linkingCocycle l (Hurewicz.pathSimplex (γ.map e₂.symm.continuous)) +
          θ₂ y l - θ₂ x l)
    (hθj : ∀ x, θ₂ x j = 0)
    {pt₂ : {s // s ∈ T.complex.faces} → ↥(T.simplex C)ᶜ}
    (hpt₂ : ∀ c : Σ n, Cell M n, ¬(cell c).1 ⊆ C →
      T.weights (pt₂ (cell c)) = simplexBarycentre (cell c).1)
    {nz : Cell M 3 → ℤ}
    (hcyc : ∀ G, ∑ t, ∑ k : Fin 4, (if (T.toTriangulation.isSimplicialCells cell hcell).facet t k
      = G then (-1) ^ (k : ℕ) * nz t else 0) = 0)
    (hfund : IsFundamentalCycle o (∑ t, nz t •
      ((T.toTriangulation.isSimplicialCells cell hcell).simplexOf t).toChain))
    {μ : (Σ n, Cell M n) → ℝ} (hμn : ∀ t, μ ⟨3, t⟩ = nz t) (hμ : ∀ a, μ a ≠ 0 → a.1 = 3)
    (gi gj : (Σ n, Cell M n) → (Σ n, Cell M n) → ℝ)
    (hgi : ∀ r t, ¬(cell r).1 ⊆ C → simplexIncidence (cell r).1 (cell t).1 ≠ 0 →
      gi r t = ((-W₂ (pt₂ (cell t)) (pt₂ (cell r))) i : ℤ))
    (hgj : ∀ r t, ¬(cell r).1 ⊆ C → simplexIncidence (cell r).1 (cell t).1 ≠ 0 →
      gj r t = ((-W₂ (pt₂ (cell t)) (pt₂ (cell r))) j : ℤ)) :
    let dd : (Σ n, Cell M n) → (Σ n, Cell M n) → ℤ := fun r t =>
      simplexIncidence (cell r).1 (cell t).1
    let V : Finset (Σ n, Cell M n) :=
      Finset.univ.filter fun x => x.1 = 0 ∧ (cell x).1 ⊆ Q (Sum.inl b)
    ∃ (k : ℝ) (w : (Σ n, Cell M n) → (Σ n, Cell M n) → ℝ)
      (p : (Σ n, Cell M n) → ℝ) (q : (Σ n, Cell M n) → ℝ),
      (∀ t, ¬(cell t).1 ⊆ C → q t = 0) ∧
      (∀ x t t' s, x ∈ V → dd x t ≠ 0 → dd t s ≠ 0 → dd x t' ≠ 0 → dd t' s ≠ 0 →
        w x t + w t s = w x t' + w t' s) ∧
      (∀ x t s, x ∈ V → dd x t ≠ 0 → ¬(cell t).1 ⊆ C → dd t s ≠ 0 →
        gi t s + k * gj t s = w t s + (p s - p t)) ∧
      (∀ t, t.1 = 1 → (∃ x ∈ V, dd x t ≠ 0) →
        weightedChain dd 1 (weightedChain dd gj μ) t = -1 * q t) ∧
      ∑ x ∈ V, ∑ t with t.1 = 1, weighted dd w x t * q t = if a = b then 1 else 0 := by
  intro dd V
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hs := T.toTriangulation.isSimplicialCells cell hcell
  -- positive tubes
  obtain ⟨ε, τ', σ', -, hτ', g', hpos, -, hinj', hr', hrange⟩ :=
    g₀.exists_positiveSetup hτ₀ S.eq_imp
  obtain ⟨Φ, hΦ⟩ := exists_carriedTubes
    (Link.isLocalDiffeomorphAt_coresLinkTubes (g'.shrink S.pos) S.isOpenTubeFamily
      S.notMem_sphereImage)
    (Link.coresLinkTubes_periodic (g'.shrink S.pos) S.isOpenTubeFamily) hinj' h
    (A := fun a => T.simplex (Q a)) fun a => by
      rcases a with l | l
      · simp only [Link.coresLinkTubes, Sum.elim_inl, squeeze_zero, hr', S.image_core]
      · simp only [Link.coresLinkTubes, Sum.elim_inr, S.isOpenTubeFamily.core, S.image_link]
  obtain ⟨hΦb, hper, hopen, hinjb, hcore, -, -, hoff⟩ := hΦ (Sum.inl b)
  have hC' : T.simplex C = ⋃ a, T.simplex (Q a) := hC ▸ S.simplex_biUnion
  have hoffC : ∀ p : ℝ × ℂ, p.2 ≠ 0 → Φ (Sum.inl b) p ∉ T.simplex C := fun p hp =>
    hC' ▸ hoff p hp
  have hQC : Q (Sum.inl b) ⊆ C := hC ▸ Finset.subset_biUnion_of_mem Q (Finset.mem_univ _)
  have hcard : ∀ r : {s // s ∈ T.complex.faces}, r.1 ⊆ C → r.1.card ≤ 2 := fun r hr =>
    S.card_le_two (g₀.shrink S.pos) hcell r.2 (hC ▸ hr)
  have hstar : ∀ s : {s // s ∈ T.complex.faces}, (∃ v ∈ s.1, v ∈ Q (Sum.inl b)) →
      T.simplex s.1 ⊆ range (Φ (Sum.inl b)) := fun s ⟨v, hv, hvQ⟩ => by
    have hne : (T.simplex s.1 ∩ T.simplex (Q (Sum.inl b))).Nonempty := by
      have hm : ∀ r : Finset (Fin T.numVertices), v ∈ r → Pi.single v (1 : ℝ) ∈ closedSimplex r :=
        fun r hr => ⟨single_mem_stdSimplex ℝ v, fun w hw =>
          Pi.single_eq_of_ne (fun e : w = v => hw (e ▸ hr)) 1⟩
      let y : geometricRealization T.complex :=
        ⟨Pi.single v 1, mem_iUnion₂.2 ⟨s.1, s.2, hm _ hv⟩⟩
      exact ⟨T.homeo y, ⟨y, hm _ hv, rfl⟩, ⟨y, hm _ hvQ, rfl⟩⟩
    refine (S.star_subset _ _ s.2 hne).trans ?_
    rw [← hrange, ← range_comp]
    exact range_subset_iff.2 fun p => ⟨p, hΦb p⟩
  have hsymm : ∀ (t u r : ℝ) (y : ↥(T.simplex C)ᶜ), 0 < r →
      (y : M) = h (σ' b (t, r * unitPoint u)) →
        (e₂.symm y : SphereThree) = toSphereThree (τ' b (u, r * unitPoint t)) :=
    fun t u r y hr hy => g'.coe_symm_eq_tubePoint hsub e₂ he₂ hr hy
  -- the weights without their potential
  let df : {s // s ∈ T.complex.faces} → {s // s ∈ T.complex.faces} → ℤ := fun r s =>
    simplexIncidence r.1 s.1
  let G : Fin L₂.numComponents → {s // s ∈ T.complex.faces} → {s // s ∈ T.complex.faces} → ℝ :=
    fun l r s => ((-W₂ (pt₂ s) (pt₂ r) l + θ₂ (pt₂ r) l - θ₂ (pt₂ s) l : ℤ) : ℝ)
  have hw : ∀ r : {s // s ∈ T.complex.faces}, ¬r.1 ⊆ C →
      T.weights (pt₂ r) = simplexBarycentre r.1 := fun r hr => by
    obtain ⟨c, rfl⟩ := cell.surjective r
    exact hpt₂ c hr
  have hbary : ∀ (r : {s // s ∈ T.complex.faces}), ¬r.1 ⊆ C →
      ∀ (z : geometricRealization T.complex) (x : ↥(T.simplex C)ᶜ),
        (z : Fin T.numVertices → ℝ) = simplexBarycentre r.1 → (x : M) = T.homeo z → x = pt₂ r :=
    fun r hr z x hz hx => Subtype.ext (by
      rw [hx, ← T.homeo.apply_symm_apply (pt₂ r : M)]
      exact congrArg T.homeo (Subtype.ext (hz.trans (hw r hr).symm)))
  have hG : ∀ l, ∀ r s : {s // s ∈ T.complex.faces}, r.1 ⊆ s.1 → ¬r.1 ⊆ C →
      ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
        (x : M) = T.homeo ⟨simplexBarycentre s.1, mem_iUnion₂.2 ⟨s.1, s.2,
          (simplexBarycentre_mem_openSimplex (T.complex.isRelLowerSet_faces s.2).1).1⟩⟩ →
        (y : M) = T.homeo ⟨simplexBarycentre r.1, mem_iUnion₂.2 ⟨r.1, r.2,
          (simplexBarycentre_mem_openSimplex (T.complex.isRelLowerSet_faces r.2).1).1⟩⟩ →
        (∀ t : unitInterval, (γ t : M) ∈ T.simplex s.1) →
          G l r s = (L₂.linkingCocycle l (Hurewicz.pathSimplex
            (γ.map e₂.symm.continuous)) : ℝ) := by
    intro l r s hrs hr x y γ hx hy hγ
    obtain rfl := hbary s (fun hsC => hr (hrs.trans hsC)) _ x rfl hx
    obtain rfl := hbary r hr _ y rfl hy
    simp only [G, hW₂ s.1 s.2 _ _ γ hγ l]
    congr 1
    ring
  have hsub' : ∀ r s, df r s ≠ 0 → r.1 ⊆ s.1 := fun r s h0 => by
    obtain ⟨v, -, e'⟩ := exists_erase_of_simplexIncidence_ne_zero h0
    exact e' ▸ Finset.erase_subset _ _
  have hedge : ∀ (t : {s // s ∈ T.complex.faces}) v w, v < w → t.1 = {v, w} →
      (∀ x : {s // s ∈ T.complex.faces}, x.1 = {w} → df x t = 1) ∧
        ∀ x : {s // s ∈ T.complex.faces}, x.1 = {v} → df x t = -1 := by
    intro t v w hvw ht
    constructor <;> intro x hx <;> simp only [df, ht, hx]
    · have h' := simplexIncidence_erase (s := ({v, w} : Finset (Fin T.numVertices))) (w := v)
        (by simp)
      rwa [show ({v, w} : Finset (Fin T.numVertices)).erase v = {w} by ext; simp; grind,
        show ({v, w} : Finset (Fin T.numVertices)).filter (· < v) = ∅ by ext; simp; grind,
        Finset.card_empty, pow_zero] at h'
    · have h' := simplexIncidence_erase (s := ({v, w} : Finset (Fin T.numVertices))) (w := w)
        (by simp)
      rwa [show ({v, w} : Finset (Fin T.numVertices)).erase w = {v} by ext; simp; grind,
        show ({v, w} : Finset (Fin T.numVertices)).filter (· < w) = {v} by ext; simp; grind,
        Finset.card_singleton, pow_one] at h'
  have : Fintype {s // s ∈ T.complex.faces} := Fintype.ofEquiv _ cell
  obtain ⟨u, φ, E, hE₁, hu, hext, hE₀, hE, hsum⟩ := exists_coreLinkExtension hτ' (a := a) (b := b)
    (hpos b 0) (S.pos b) h T (d := df) hsub' hedge hQC e₂ hΦb hper hopen hinjb hoffC hcore hstar
    hsymm hi hj G hG
  -- back to the cells
  have hnum : ∀ (d' : {s // s ∈ T.complex.faces} → {s // s ∈ T.complex.faces} → ℤ)
      (g' : {s // s ∈ T.complex.faces} → {s // s ∈ T.complex.faces} → ℝ)
      (m : {s // s ∈ T.complex.faces} → ℝ) (r : Σ n, Cell M n),
      weightedChain (fun r t => d' (cell r) (cell t)) (fun r t => g' (cell r) (cell t))
        (m ∘ cell) r = weightedChain d' g' m (cell r) := fun d' g' m r => by
    simp only [weightedChain, weighted, comp_apply]
    exact cell.sum_comp fun s => (d' (cell r) s : ℝ) * g' (cell r) s * m s
  have hchain : ∀ (g₁ g₂ : (Σ n, Cell M n) → (Σ n, Cell M n) → ℝ) (m : (Σ n, Cell M n) → ℝ) r,
      (∀ t, dd r t ≠ 0 → m t ≠ 0 → g₁ r t = g₂ r t) →
        weightedChain dd g₁ m r = weightedChain dd g₂ m r := fun g₁ g₂ m r hg => by
    simp only [weightedChain, weighted]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hd0 : dd r t = 0
    · simp [hd0]
    by_cases hm : m t = 0
    · simp [hm]
    · rw [hg t hd0 hm]
  have hdeg : ∀ r t, dd r t ≠ 0 → t.1 = r.1 + 1 := fun r t h0 => by
    obtain ⟨v, hv, hvr⟩ := exists_erase_of_simplexIncidence_ne_zero h0
    have := congrArg Finset.card hvr
    rw [Finset.card_erase_of_mem hv, (hcell r).1, (hcell t).1] at this
    omega
  have hV : ∀ x, x ∈ V → (cell x).1.card = 1 ∧ (cell x).1 ⊆ Q (Sum.inl b) := fun x hx => by
    obtain ⟨-, h0, hxQ⟩ := Finset.mem_filter.1 hx
    exact ⟨by rw [(hcell x).1, h0], hxQ⟩
  refine ⟨((-L.linkingMatrix b a : ℤ) : ℝ), fun r t => u (cell r) (cell t),
    fun r => φ (cell r) + θ₂ (pt₂ (cell r)) i +
      ((-L.linkingMatrix b a : ℤ) : ℝ) * θ₂ (pt₂ (cell r)) j,
    fun r => E (cell r), fun t ht => hE₁ _ ht, fun x t t' s hx => hu _ _ _ _ (hV x hx).1
        (hV x hx).2,
    fun x t s hx hxt htC hts => ?_, fun t ht ⟨x, hx, hxt⟩ => ?_, ?_⟩
  · have h' := hext (cell x) (cell t) (cell s) (hV x hx).2 hxt htC hts
    simp only [G] at h'
    rw [hgi t s htC hts, hgj t s htC hts]
    simp only [Pi.neg_apply]
    push_cast at h' ⊢
    linear_combination h'
  · let m : {s // s ∈ T.complex.faces} → ℝ := μ ∘ cell.symm
    have hm : ∀ r, m (cell r) = μ r := fun r => by simp [m]
    have key := weightedChain_weightedChain_eq_neg_of_linking g' (hpos b) (S.pos b) S.homotopic T
      hs hcyc hfund (d := df) (fun _ _ => rfl) (μ := m) (fun t r hr => by
        obtain rfl : r = cell ⟨3, t⟩ := Subtype.ext hr
        rw [hm, hμn])
      (fun r hr => by
        obtain ⟨c, rfl⟩ := cell.surjective r
        rw [hm] at hr
        rw [(hcell c).1, hμ c hr])
      hQC hcard e₂ hΦb hper hopen hinjb hoffC hcore hstar hsymm (hj b) (g := G j) (hG j) hE₀ hE
      (t := cell t) (by rw [(hcell t).1, ht]) ⟨cell x, (hV x hx).1, (hV x hx).2, hxt⟩
    rw [neg_one_mul, ← key, ← hnum]
    simp only [weightedChain, weighted, comp_apply, df]
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hd0 : dd t F = 0
    · simp [hd0, dd] at hd0 ⊢
    have hF : ¬(cell F).1 ⊆ C := fun hFC => by
      have := hcard (cell F) hFC
      have := hdeg t F hd0
      rw [(hcell F).1] at *
      omega
    congr 1
    refine Eq.trans ?_ (hnum df (G j) m F)
    rw [show m ∘ cell = μ from funext hm]
    refine hchain _ _ μ F fun s hd' _ => ?_
    simp only [G, hθj, add_zero, sub_zero]
    rw [hgj F s hF hd']
    rfl
  · rw [← hsum]
    refine Finset.sum_equiv cell (fun x => ?_) fun x _ =>
      Finset.sum_equiv cell (fun t => ?_) fun t _ => rfl
    · simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, (hcell x).1]
      exact and_congr_left' (by omega)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hcell t).1]
      omega

end SpatialFramedLink

end Canon

end
