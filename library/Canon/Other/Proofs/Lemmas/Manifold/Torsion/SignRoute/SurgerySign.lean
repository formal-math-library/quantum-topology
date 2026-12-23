import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExteriorValues
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.AuxiliaryLink
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.AuxiliarySetup
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.AuxiliaryWeights
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.OffLinkSign
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.SetupBoundaries
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.SetupReadings
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.SurgeryHext

/-!
# The signed torsion off the cores of a surgery

At a setup of a surgery with a knot that links every component once, the sign of the real torsion
of the cells off the carried cores times their torsion twisted by the linking values is, on a
dense set, `(-1)` to the number of components times one monomial times the Alexander–Conway
function of the link.

## Main results

* `Canon.SpatialFramedLink.exists_exponent_sign_mul_torsion_off_cores`
-/

noncomputable section

open Set Function Filter Topology Complex
open scoped Manifold ContDiff Real
open Canon.BasedChainComplex (IsSquareZero twist ofFaces offComplex offChain coreSum weightedChain)
open Canon.SolidTorusCore

namespace Canon.SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)]
  {T T' : SmoothTriangulation 3 M} {o : ManifoldOrientation (𝓡 3) M} {L : SpatialFramedLink}
  {U : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : SphereThree → M} {σ : Fin L.numComponents → ℝ × ℂ → M} {δ : Fin L.numComponents → ℝ}
  {τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Q : Fin L.numComponents ⊕ Fin U.numComponents → Finset (Fin T.numVertices)}
  {f : Fin L.numComponents ⊕ Fin U.numComponents → C(ℝ, ℂ)}
  {d : Fin L.numComponents ⊕ Fin U.numComponents → ℝ × ℝ → ℂ} {h g : M ≃ₜ M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)}
  {fA : (Fin L.numComponents → ℂ) → ℂ}

open Classical in
/-- **The signed torsion off the cores.** -/
theorem exists_exponent_sign_mul_torsion_off_cores (hT : T.IsBarycentricCellStructure)
    (hFl : T.IsFlagSubdivision T' F) {N : ℕ} (hn : L.numComponents = N + 1)
    (S : Link.IsShiftedSetup δ ψ σ τU T Q f d h g) (hU : U.numComponents = 1)
    (hlk : ∀ j i, ∃ hd : AreDisjointLoops (U.curve j) (L.curve i), Canon.linkingNumber hd = 1)
    (hτ₀ : L.toLink.HasTubeFramings τ L.framingNumber)
    (g₀ : L.toLink.IsSurgeryGluing o τ ψ σ)
    (gl : L.toLink.IsSurgeryGluing o (fun i q => τ i (q.1, squeeze (δ i) q.2)) ψ
      (fun i q => σ i (q.1, squeeze (δ i) q.2)))
    (hfA : L.toLink.IsAlexanderConwayFunction fA)
    (cell : (Σ n, Cell M n) ≃ {s // s ∈ T.complex.faces})
    (hcell : ∀ b, (cell b).1.card = b.1 + 1 ∧
      RelCWComplex.openCell b.1 b.2 = T.openSimplexImage (cell b).1)
    [Fintype (Σ n, Cell M n)] [Fintype (Cell M 3)] [DecidableEq (Cell M 2)]
    {C : Finset (Fin T.numVertices)} (hCdef : C = Finset.univ.biUnion fun i => Q (Sum.inl i))
    {φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hφ : IsIsotopicToIdIn (𝓡 3) (T.simplex C)ᶜ φ)
    (e : ↥(L.toLink.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ)
    (he : ∀ q, (e q : M) = φ (g (ψ q)))
    {θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    {W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ →
      Fin L.numComponents → ℤ}
    (hW : ∀ s ∈ T.complex.faces, ∀ (z w : ↥(T.simplex C)ᶜ) (γ : Path z w),
      (∀ l, (γ l : M) ∈ T.simplex s) → ∀ i, W z w i =
        -L.toLink.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) +
          θ w i - θ z i)
    {pt : {s // s ∈ T.complex.faces} → ↥(T.simplex C)ᶜ}
    (hpt : ∀ b : Σ n, Cell M n, ¬(cell b).1 ⊆ C →
      (pt (cell b) : M) = cellCenter b.1 b.2)
    {nz : Cell M 3 → ℤ}
    (hcyc : ∀ G, ∑ t, ∑ k : Fin 4, (if (T.toTriangulation.isSimplicialCells cell hcell).facet t k
      = G then (-1) ^ (k : ℕ) * nz t else 0) = 0)
    (hfund : IsFundamentalCycle o (∑ t, nz t •
      ((T.toTriangulation.isSimplicialCells cell hcell).simplexOf t).toChain))
    {μ : (Σ n, Cell M n) → ℝ} (hμn : ∀ t, μ ⟨3, t⟩ = nz t) (hμ : ∀ a, μ a ≠ 0 → a.1 = 3)
    (hR : IsSquareZero (fun b : Subtype (fun a : Σ n, Cell M n =>
        ¬(cell a).1 ⊆ C) => b.1.1)
      fun r t => ((((fun r t => simplexIncidence (cell r).1 (cell t).1)) r.1 t.1 : ℤ) : ℝ))
    (hbQ : (offComplex (d := ((fun r t => simplexIncidence (cell r).1 (cell t).1)))
        hR).HomologyBasis)
    (b₀ : (offComplex (d := ((fun r t => simplexIncidence (cell r).1 (cell t).1))) hR).betti 0 = 0)
    (b₁ : (offComplex (d := ((fun r t => simplexIncidence (cell r).1 (cell t).1))) hR).betti 1 = N)
    (b₂ : (offComplex (d := ((fun r t => simplexIncidence (cell r).1 (cell t).1))) hR).betti 2 = N
        + 1)
    (b₃ : (offComplex (d := ((fun r t => simplexIncidence (cell r).1 (cell t).1))) hR).betti 3 = 1)
    (arc : Fin N → (Σ n, Cell M n) → ℝ)
    (harc : ∀ a r, ¬(cell r).1 ⊆ C → r.1 = 0 →
      weightedChain ((fun r t => simplexIncidence (cell r).1 (cell t).1)) 1
        (arc a) r = 0)
    (hone : ∀ (a : Fin N) (b : Fin (N + 1)), coreSum (fun a : Σ n, Cell M n => a.1)
      ((fun r t => simplexIncidence (cell r).1 (cell t).1))
      (Finset.univ.filter fun x => x.1 = 0 ∧ (cell x).1 ⊆ Q (Sum.inl (b.cast hn.symm))) (arc a) =
        (if b = a.castSucc then 1 else 0) - if b = Fin.last N then 1 else 0)
    (z : ∀ i, Fin ((offComplex (d := ((fun r t => simplexIncidence (cell r).1 (cell t).1)))
        hR).betti i) →
      (offComplex (d := ((fun r t => simplexIncidence (cell r).1 (cell t).1))) hR).cycles i)
    (hz : ∀ i j, (offComplex (d := ((fun r t => simplexIncidence (cell r).1 (cell t).1)))
        hR).homologyMk i (z i j) = hbQ i j)
    (z₁ : ∀ j, (z 1 j).1 = offChain (d := ((fun r t => simplexIncidence (cell r).1 (cell t).1))) hR
        1 (arc (j.cast b₁)))
    (G : Fin (N + 1) → (Σ n, Cell M n) → (Σ n, Cell M n) → ℝ)
    (hG : ∀ b r t, ¬(cell r).1 ⊆ C →
      simplexIncidence (cell r).1 (cell t).1 ≠ 0 →
        G b r t = ((-W (pt (cell t)) (pt (cell r))) (b.cast hn.symm) : ℤ))
    (z₂ : ∀ j, (z 2 j).1 = offChain (d := ((fun r t => simplexIncidence (cell r).1 (cell t).1))) hR
        2
      (weightedChain ((fun r t => simplexIncidence (cell r).1 (cell t).1))
        (G (j.cast b₂)) μ))
    (z₃ : ∀ j, (z 3 j).1 = offChain (d := ((fun r t => simplexIncidence (cell r).1 (cell t).1))) hR
        3 μ) :
    ∃ D : Set (Fin L.numComponents → ℂ), Dense D ∧ ∃ k' : Fin L.numComponents → ℤ,
      ∀ v ∈ D, (∀ i, exp (2 * v i) ≠ 1) →
      ∀ (hq : IsSquareZero
        (fun b : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C} => b.1.1)
        (twist (fun r t => simplexIncidence (cell r.1).1 (cell t.1).1)
          fun r t => exponentChar v (-W (pt (cell t.1)) (pt (cell r.1))) : _ → _ → ℂ))
        (hF : (ofFaces _ _ hq).IsAcyclic),
        ((SignType.sign ((offComplex (d := ((fun r t => simplexIncidence (cell r).1 (cell t).1)))
            hR).signRefinedTorsion hbQ) : ℤ) : ℂ) *
            hF.torsion =
          (-1) ^ L.numComponents * exp (∑ i, (k' i : ℂ) * v i) * fA v := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let u : Fin U.numComponents := ⟨0, hU ▸ Nat.one_pos⟩
  have hu : ∀ j : Fin U.numComponents, j = u := fun j => Fin.ext (by
    have := j.isLt; simp only [u]; omega)
  let dd : (Σ n, Cell M n) → (Σ n, Cell M n) → ℤ := fun r t =>
    simplexIncidence (cell r).1 (cell t).1
  have hs := T.toTriangulation.isSimplicialCells cell hcell
  -- the vertices of the cores and of the circle
  obtain ⟨hTC, hsubC, hC₂', hC, honly, hsplit', hUoff'⟩ := S.subcomplexes hU hCdef u
  let QU := Q (Sum.inr u)
  let C₂ := C ∪ QU
  have hsplit : ∀ b : Σ n, Cell M n, ¬(cell b).1 ⊆ C₂ ↔
      ¬(cell b).1 ⊆ C ∧ ¬(cell b).1 ⊆ QU := fun b => hsplit' _ (cell b).2
  have hUoff : ∀ b : Σ n, Cell M n, (cell b).1 ⊆ QU → ¬(cell b).1 ⊆ C :=
    fun b => hUoff' _ (cell b).2
  -- incidences
  have hdeg : ∀ r t, dd r t ≠ 0 → t.1 = r.1 + 1 ∧ (cell r).1 ⊆ (cell t).1 := fun r t h0 => by
    obtain ⟨v, hv, hvr⟩ := exists_erase_of_simplexIncidence_ne_zero h0
    refine ⟨?_, hvr ▸ Finset.erase_subset _ _⟩
    have := congrArg Finset.card hvr
    rw [Finset.card_erase_of_mem hv, (hcell r).1, (hcell t).1] at this
    omega
  have hup : ∀ r t, ¬(cell r).1 ⊆ C → dd r t ≠ 0 → ¬(cell t).1 ⊆ C :=
    fun r t hr h0 ht => hr ((hdeg r t h0).2.trans ht)
  have hup₂ : ∀ r t, ¬(cell r).1 ⊆ C₂ → dd r t ≠ 0 → ¬(cell t).1 ⊆ C₂ :=
    fun r t hr h0 ht => hr ((hdeg r t h0).2.trans ht)
  have hd : IsSquareZero (fun a : Σ n, Cell M n => a.1) dd := hs.isSquareZero_simplexIncidence
  -- the two readings of the exterior
  have hreading := S.exists_reading hU gl hTC hφ he hW
  obtain ⟨E, θE, hE, hWE⟩ := hreading
  -- the link with the knot
  have haux := Link.exists_auxiliaryLink hn u (hlk u) hfA
  obtain ⟨L₂, hn₂, f₂, gf, hcur, hlast, himg, hf₂, hgfc, hgf0, hline, htorres⟩ := haux
  have hUimg : U.sphereImage = toSphereThree '' range (U.curve u) := by
    rw [Link.sphereImage]
    refine congrArg _ (Subset.antisymm (iUnion_subset fun j => hu j ▸ subset_rfl)
      (subset_iUnion (fun j => range (U.curve j)) u))
  have hS₂ : T.simplex C₂ = ⋃ a, T.simplex (Q a) := by
    rw [← S.simplex_biUnion]; exact congrArg _ hC₂'.symm
  have htubes := gl.exists_setupTubes S.isOpenTubeFamily S.notMem_sphereImage
    S.eq_imp h (A := fun a => T.simplex (Q a)) S.image_core S.image_link (C := T.simplex C₂)
    hS₂ (K := L₂.sphereImage) (by rw [himg, hUimg])
  obtain ⟨e₂, Tb, he₂, hTb⟩ := htubes
  let ι₂ : Fin L.numComponents → Fin L₂.numComponents := fun i =>
    (i.cast hn).castSucc.cast hn₂.symm
  have hι₂ : ∀ i, L₂.curve (ι₂ i) = L.curve i := fun i => hcur (i.cast hn)
  have hvals := SmoothTriangulation.exists_linkingValues_sublink
    (C := C) (C' := C₂) (ι := ι₂)
    (fun i j hij => by simpa [ι₂] using hij) hι₂ Finset.subset_union_left E e₂
    (fun q => (hE _).trans (he₂ q).symm) hWE
  obtain ⟨W₂, θ₂, hW₂, hθ₂, hWW₂⟩ := hvals
  have hcentres := SmoothTriangulation.exists_centres_off hT cell hcell
    (e₂ ⟨SphereThree.northPole, L₂.northPole_notMem_sphereImage⟩) (C := C₂)
  obtain ⟨pt₂, hpt₂, hpt₂m⟩ := hcentres
  -- the weights
  let gw : Fin (N + 2) → (Σ n, Cell M n) → (Σ n, Cell M n) → ℝ := Fin.lastCases
    (fun r t => ((-W₂ (pt₂ (cell t)) (pt₂ (cell r))) ((Fin.last (N + 1)).cast hn₂.symm) : ℤ))
    fun a r t => ((-W (pt (cell t)) (pt (cell r))) (a.cast hn.symm) : ℤ)
  have hgw : ∀ (a : Fin (N + 1)) r t,
      gw a.castSucc r t = ((-W (pt (cell t)) (pt (cell r))) (a.cast hn.symm) : ℤ) :=
    fun a r t => by simp [gw]
  have hgw₂ : ∀ i r t, ¬(cell r).1 ⊆ C₂ → (cell r).1 ⊆ (cell t).1 →
      gw i r t = ((-W₂ (pt₂ (cell t)) (pt₂ (cell r))) (i.cast hn₂.symm) : ℤ) :=
    fun i r t hr hrt => by
      induction i using Fin.lastCases with
      | last => simp [gw]
      | cast a =>
        have ht : ¬(cell t).1 ⊆ C₂ := fun h' => hr (hrt.trans h')
        rw [hgw]
        simp only [Pi.neg_apply]
        rw [← hWW₂ _ (cell t).2 (pt₂ (cell t)) (pt₂ (cell r)) _ _ (hpt₂m _ ht)
          ((Triangulation.mem_simplex_iff_weights _).2 (closedSimplex_mono hrt
            ((Triangulation.mem_simplex_iff_weights _).1 (hpt₂m _ hr))))
          ((hpt t ((hsplit t).1 ht).1).trans (hpt₂ t ht).1.symm)
          ((hpt r ((hsplit r).1 hr).1).trans (hpt₂ r hr).1.symm)]
        rfl
  have hcells := hFl.exists_sign_torsion_cells o cell hcell hn₂ e₂ hW₂ hpt₂m
    (fun i r t hr h0 => hgw₂ i r t hr (hdeg r t h0).2) hf₂.1
  obtain ⟨hg, ε, v, hgen⟩ := hcells
  -- the circle
  have hcircle := S.exists_auxiliaryCircle u gl hcell hTC hUoff E hE hWE hpt
  obtain ⟨hUdeg, tail, next, e₀, η, ca, cb, hnext, hdU, hη, hedge, hlink⟩ := hcircle
  let At : Fin (N + 1) → ℤ := fun a =>
    ∑ x, (-W (pt (cell x.1.1)) (pt (cell (tail x).1.1))) (a.cast hn.symm)
  have hAt : ∀ a, ∑ x, gw a.castSucc (tail x).1.1 x.1.1 = At a := fun a => by
    simp only [At, hgw, Int.cast_sum]
  have hwind : ∀ a : Fin (N + 1), ∑ x, gw a.castSucc (tail (next x)).1.1 x.1.1 = At a + 1 :=
    fun a => by
      have hl := hlk u (a.cast hn.symm)
      obtain ⟨hd', hd1⟩ := hl
      have h1 := (hlink (a.cast hn.symm) hd').trans hd1
      rw [Finset.sum_congr rfl fun x _ => hgw a _ _, ← Int.cast_sum]
      refine (congrArg Int.cast (a₂ := At a + 1) ?_).trans
        ((Int.cast_add _ _).trans (congrArg _ Int.cast_one))
      simp only [At, Pi.neg_apply, Finset.sum_neg_distrib, Finset.sum_sub_distrib] at h1 ⊢
      omega
  -- the boundaries of the surfaces on the circle
  have hbdry : ∀ (i : Fin (N + 2))
      (x : {s : {s : Σ n, Cell M n // (cell s).1 ⊆ QU} // s.1.1 = 1}),
      (L₂.curve (i.cast hn₂.symm) = U.curve u →
        weightedChain dd 1 (weightedChain dd (gw i) μ) x.1.1 = ((η x : ℤ) : ℝ)) ∧
      ((∀ p s, L₂.curve (i.cast hn₂.symm) s ≠ τU u p) →
        weightedChain dd 1 (weightedChain dd (gw i) μ) x.1.1 = 0) := fun i x => by
    have hne : (cell (tail x).1.1).1 ≠ (cell (tail (next x)).1.1).1 := fun h' => by
      have h1 := hη x
      have hv : tail (next x) = tail x :=
        Subtype.ext (Subtype.ext (cell.injective (Subtype.ext h'.symm)))
      exact (η x).ne_zero
        (h1.trans ((hdU _ x).trans (by rw [if_pos rfl, if_pos hv.symm, sub_self])))
    obtain ⟨hab, ha, hb, hseg, hta, htb⟩ := hedge x
    rw [hη x]
    exact S.weightedChain_weightedChain_auxiliary u gl hcell hcyc hfund hμn hμ
      (fun a => hC₂'.le.trans' (Finset.subset_biUnion_of_mem Q (Finset.mem_univ a)))
      (fun t ht h' => S.exists_subset t ht (h'.trans hC₂'.ge))
      (himg.ge.trans' subset_union_left) e₂ he₂ hTb hW₂ (fun b hb => (hpt₂ b hb).2)
      (hgw₂ i) (tail x).2 (tail (next x)).2 x.2 hne hta htb x.1.2 hab ha hb hseg
  have hsurfU : ∀ (a : Fin (N + 1)) r, (cell r).1 ⊆ QU → r.1 = 1 →
      weightedChain dd 1 (weightedChain dd (gw a.castSucc) μ) r = 0 :=
    fun a r hr h1 => (hbdry a.castSucc ⟨⟨r, hr⟩, h1⟩).2 fun p s e' =>
      S.notMem_sphereImage u p (e' ▸ hcur a ▸ mem_image_of_mem _ (mem_iUnion.2 ⟨_, s, rfl⟩))
  have hcoreU : ∀ x : {s : {s : Σ n, Cell M n // (cell s).1 ⊆ QU} // s.1.1 = 1},
      weightedChain dd 1 (weightedChain dd (gw (Fin.last (N + 1))) μ) x.1.1 =
        ((η x : ℤ) : ℝ) := fun x => (hbdry _ x).1 hlast
  let V : Fin (N + 1) → Finset (Σ n, Cell M n) := fun b =>
    Finset.univ.filter fun x => x.1 = 0 ∧ (cell x).1 ⊆ Q (Sum.inl (b.cast hn.symm))
  have hext : ∀ a b : Fin (N + 1), ∃ (k : ℝ) (w : (Σ n, Cell M n) → (Σ n, Cell M n) → ℝ)
      (p : (Σ n, Cell M n) → ℝ) (q : (Σ n, Cell M n) → ℝ),
      (∀ t, ¬(cell t).1 ⊆ C₂ → q t = 0) ∧
      (∀ x t t' s, x ∈ V b → dd x t ≠ 0 → dd t s ≠ 0 → dd x t' ≠ 0 → dd t' s ≠ 0 →
        w x t + w t s = w x t' + w t' s) ∧
      (∀ x t s, x ∈ V b → dd x t ≠ 0 → ¬(cell t).1 ⊆ C₂ → dd t s ≠ 0 →
        gw a.castSucc t s + k * gw (Fin.last (N + 1)) t s = w t s + (p s - p t)) ∧
      (∀ t, t.1 = 1 → (∃ x ∈ V b, dd x t ≠ 0) →
        weightedChain dd 1 (weightedChain dd (gw (Fin.last (N + 1))) μ) t = -1 * q t) ∧
      ∑ x ∈ V b, ∑ t with t.1 = 1, BasedChainComplex.weighted dd w x t * q t =
        if a = b then 1 else 0 := fun a b => by
    have hj : ∀ l, ∃ hd : AreDisjointLoops (L.curve l)
        (L₂.curve ((Fin.last (N + 1)).cast hn₂.symm)), Canon.linkingNumber hd = 1 := fun l => by
      have hl := hlk u l
      obtain ⟨hd', hd1⟩ := hl
      rw [hlast]
      exact ⟨hd'.symm, by rw [linkingNumber_comm hd', hd1]⟩
    have hdata := exists_setupCoreData S hτ₀ g₀ cell hcell hC₂' (himg.ge.trans' subset_union_left)
      e₂ he₂ (a := a.cast hn.symm) (b := b.cast hn.symm) (hcur a) hj hW₂
      (hθ₂ _ fun ⟨i, hi⟩ => by simp [ι₂, Fin.ext_iff] at hi; omega) (fun c hc => (hpt₂ c hc).2)
      hcyc hfund hμn hμ (gw a.castSucc) (gw (Fin.last (N + 1)))
      (fun r t hr h0 => hgw₂ _ r t hr (hdeg r t h0).2)
      (fun r t hr h0 => hgw₂ _ r t hr (hdeg r t h0).2)
    obtain ⟨k, w, p, q, h1, h2, h3, h4, h5⟩ := hdata
    exact ⟨k, w, p, q, h1, h2, h3, h4,
      h5.trans (if_congr (Fin.cast_injective hn.symm).eq_iff rfl rfl)⟩
  have haug : ∀ t : Σ n, Cell M n, t.1 = 1 → ∑ x with x.1 = 0, dd x t = 0 :=
    fun t ht => SmoothTriangulation.sum_vertices_simplexIncidence o hcell t
  have hGgw : ∀ b r, ¬(cell r).1 ⊆ C →
      weightedChain dd (G b) μ r = weightedChain dd (gw b.castSucc) μ r :=
    fun b r hr => Finset.sum_congr rfl fun t _ => by
      simp only [BasedChainComplex.weighted]
      by_cases h0 : dd r t = 0
      · simp [h0]
      · rw [hG b r t hr h0, hgw]
  have hfinal := BasedChainComplex.exists_exponent_sign_mul_torsion_eq_off_link
    (off := fun a : Σ n, Cell M n => ¬(cell a).1 ⊆ C) (onU := fun a => (cell a).1 ⊆ QU)
    (off' := fun a => ¬(cell a).1 ⊆ C₂) hd (fun r t h0 => (hdeg r t h0).1)
    (fun s => not_lt.1 fun h3 => (isEmpty_cell_of_three_lt (M := M) h3).false s.2) haug hUoff hsplit
    (fun r t ht h0 => (hdeg r t h0).2.trans ht) hUdeg hup hup₂ V
    (fun b x hx => ⟨(Finset.mem_filter.1 hx).2.1, not_not.2 ((Finset.mem_filter.1 hx).2.2.trans
      (hsubC _))⟩)
    (fun x hx hxC => by
      obtain ⟨i, hi⟩ := hC _ (cell x).2 (not_not.1 hxC)
      refine ⟨i.cast hn, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, by simpa using hi⟩,
        fun b hb => ?_⟩
      have := honly _ _ _ (cell x).2 hi (Finset.mem_filter.1 hb).2.2
      simpa using congrArg (Fin.cast hn) (Sum.inl_injective this).symm)
    (fun b t ht htC => by
      obtain ⟨i, hi⟩ := hC _ (cell t).2 (not_not.1 htC)
      by_cases hib : i = b.cast hn.symm
      · subst hib
        refine (Finset.sum_subset (Finset.monotone_filter_right _ fun x _ hx => hx.1)
          fun x hx hxV => ?_).trans (haug t ht)
        by_contra h0
        exact hxV (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2,
          (hdeg x t h0).2.trans hi⟩)
      · refine Finset.sum_eq_zero fun x hx => by_contra fun h0 => hib ?_
        exact Sum.inl_injective (honly _ _ _ (cell x).2 ((hdeg x t h0).2.trans hi)
          (Finset.mem_filter.1 hx).2.2))
    tail next hnext e₀ η hdU gw hg At hAt hwind
    μ hμ (SmoothTriangulation.sum_simplexIncidence_mul_eq_zero hcell hcyc hμn hμ) hsurfU hcoreU hext
        hbQ b₀ b₁ b₂ b₃
    arc harc hone z hz z₁ (fun j => (z₂ j).trans
      (funext fun l => hGgw _ _ (BasedChainComplex.faceEquiv _ 2 l).1.2)) z₃
    (f := fun w => f₂ (w ∘ Fin.cast hn₂))
    ((hf₂.continuous_of_ne_one (by omega)).comp (continuous_pi fun _ => continuous_apply _))
    (fun u hu hA => hgen u hu _ hA) hgfc hgf0 hline
    (f₀ := fun w => fA (w ∘ Fin.cast hn)) htorres
    (fun r t a => (-W (pt (cell t)) (pt (cell r))) (a.cast hn.symm))
    (fun a r s _ _ => hgw a r s)
  obtain ⟨k, hk⟩ := hfinal
  refine ⟨{v | exp (2 * ∑ i, v i) ≠ 1}, ?_, fun i => k (i.cast hn), fun w hw hwi hq hF => ?_⟩
  · let c : (Fin L.numComponents → ℂ) ≃ₜ (Fin (N + 1) → ℂ) :=
      { toFun := fun w a => w (a.cast hn.symm)
        invFun := fun w i => w (i.cast hn)
        left_inv := fun w => funext fun i => congrArg w (by simp)
        right_inv := fun w => funext fun a => congrArg w (by simp)
        continuous_toFun := continuous_pi fun _ => continuous_apply _
        continuous_invFun := continuous_pi fun _ => continuous_apply _ }
    convert (BasedChainComplex.dense_exp_two_mul_sum_ne_one N).preimage c.isOpenMap using 1
    ext w
    simp only [mem_preimage, mem_ofPred_eq]
    rw [← (finCongr hn.symm).sum_comp w]
    rfl
  have hsum' : ∀ F' : Fin L.numComponents → ℂ, ∑ i : Fin (N + 1), F' (i.cast hn.symm) = ∑ i, F' i :=
    fun F' => (finCongr hn.symm).sum_comp F'
  have heq : (twist (fun r t : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C} => dd r.1 t.1)
      fun r t => exponentChar (fun a => w (a.cast hn.symm))
        (fun a => (-W (pt (cell t.1)) (pt (cell r.1))) (a.cast hn.symm)) : _ → _ → ℂ) =
      twist (fun r t => dd r.1 t.1)
        fun r t => exponentChar w (-W (pt (cell t.1)) (pt (cell r.1))) := by
    refine funext₂ fun r t => ?_
    simp only [twist, coe_exponentChar]
    rw [hsum' fun i => ((-W (pt (cell t.1)) (pt (cell r.1))) i : ℂ) * w i]
  have key : ∀ (A : _ → _ → ℂ) (hA : IsSquareZero
      (fun b : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C} => b.1.1) A)
        (hAc : (ofFaces _ A hA).IsAcyclic),
      A = (twist (fun r t => dd r.1 t.1)
        fun r t => exponentChar (fun a => w (a.cast hn.symm))
          (fun a => (-W (pt (cell t.1)) (pt (cell r.1))) (a.cast hn.symm)) : _ → _ → ℂ) →
      ((SignType.sign ((offComplex (d := dd) hR).signRefinedTorsion hbQ) : ℤ) : ℂ) * hAc.torsion =
        (-1) ^ (N + 1) * exp (∑ i, (k i : ℂ) * w (i.cast hn.symm)) *
          fA ((fun a => w (a.cast hn.symm)) ∘ Fin.cast hn) := by
    rintro A hA hAc rfl
    exact hk _ (by rw [mem_ofPred_eq, hsum' w]; exact hw) (fun i => hwi _) hA hAc
  rw [key _ hq hF heq.symm, ← hsum' fun i => (k (i.cast hn) : ℂ) * w i,
    show ((-1 : ℂ)) ^ L.numComponents = (-1) ^ (N + 1) by rw [hn]]
  simp [Function.comp_def]

end Canon.SpatialFramedLink

end
