import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoresTorsion
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LinkingExponents
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignedMonomial
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.CellsInSimplex

/-!
# The signed torsion of the cells off the circles of a cut

When the circles of a cut of a triangulated manifold are full subcomplexes, the cells off them are
the simplices that are not inside their vertices. Let the faces off them, twisted by values `W`,
have with one sign the monomial of `k` times a function as torsion, and with the sign of the real
torsion a known sign and some monomial on a dense set. At a character that takes the loops of the
facets to those values changed by the coboundary of a gauge `A`, the cut then has the known sign
times the monomial of `k + 2 Σ ± A` times the function as signed torsion of its other cells.

## Main results

* `Canon.EulerSpider.CircleCut.isRight_split_iff`
* `Canon.EulerSpider.CircleCut.exists_signedTorsion_eq_exp_mul`
-/

noncomputable section

open Set Topology Complex
open scoped Manifold
open Canon.BasedChainComplex (IsSquareZero twist ofFaces monomialEquiv mapHomologyBasis faceEquiv)
open Canon.CellularChainComplex (realAugmentation)

namespace Canon.EulerSpider.CircleCut

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)]
  {T : SmoothTriangulation 3 M} (cell : (Σ n, Cell M n) ≃ {s // s ∈ T.complex.faces})
  (hcell : ∀ a, (cell a).1.card = a.1 + 1 ∧
    RelCWComplex.openCell a.1 a.2 = T.openSimplexImage (cell a).1)
  {x : M} {s : EulerSpider M x} {m : ℕ} {δ : Fin m → C(Circle, M)} (K : s.CircleCut δ)
  {Q : Fin m → Finset (Fin T.numVertices)} {C : Finset (Fin T.numVertices)}

include hcell in
/-- The cells of a cut off its circles are those of the simplices not inside their vertices. -/
theorem isRight_split_iff (hQ : ∀ i, range (δ i) = T.simplex (Q i))
    (hC : ∀ t ∈ T.complex.faces, t ⊆ C ↔ ∃ i, t ⊆ Q i) (i : ℕ)
    (j : Fin (K.complex.complex.rank i)) :
    (K.split i j).isRight ↔ ¬(cell ⟨i, K.complex.order i j⟩).1 ⊆ C := by
  rw [← Sum.not_isLeft, not_iff_not, K.isLeft_split_iff, hC _ (cell ⟨i, K.complex.order i j⟩).2]
  refine exists_congr fun k => ?_
  rw [hQ k]
  have hb := simplexBarycentre_mem_openSimplex
    (T.complex.isRelLowerSet_faces (cell ⟨i, K.complex.order i j⟩).2).1
  refine ⟨fun h v hv => ?_, fun h => ?_⟩
  · rw [(hcell ⟨i, K.complex.order i j⟩).2] at h
    obtain ⟨z, hz, hzb⟩ := h ⟨⟨_, Set.mem_iUnion₂.2
      ⟨_, (cell ⟨i, K.complex.order i j⟩).2, hb.1⟩⟩, hb, rfl⟩
    obtain rfl := T.homeo.injective hzb
    by_contra hvQ
    exact (hb.2 v hv).ne' (hz.2 v hvQ)
  · rw [(hcell ⟨i, K.complex.order i j⟩).2]
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, closedSimplex_mono h hw.1, rfl⟩

include hcell in
omit [T2Space M] [RelCWComplex.Finite (univ : Set M)] in
/-- The monomial of the simplices off the vertices, read on the cells, with one sign. -/
private theorem exists_sign_cells_eq_monomial [Fintype (Σ n, Cell M n)]
    [Fintype {a : Σ n, Cell M n // ¬(cell a).1 ⊆ C}]
    [Fintype {t : {s // s ∈ T.complex.faces} // ¬t.1 ⊆ C}] {n : ℕ}
    (W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin n → ℤ)
    (pt : {s // s ∈ T.complex.faces} → ↥(T.simplex C)ᶜ) {f : (Fin n → ℂ) → ℂ} {k : Fin n → ℤ}
    (hA : ∃ ε : ℤˣ, ∀ u : Fin n → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
      ∀ hq : IsSquareZero (fun t : {t : {s // s ∈ T.complex.faces} // ¬t.1 ⊆ C} => t.1.1.card - 1)
        fun r t => (twist (fun r t : {s // s ∈ T.complex.faces} => simplexIncidence r.1 t.1)
          (fun r t => exponentChar u (-W (pt t) (pt r))) r.1 t.1 : ℂ),
      ((ofFaces _ _ hq).IsAcyclic ↔ f u ≠ 0) ∧ ∀ hF : (ofFaces _ _ hq).IsAcyclic,
        hF.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (k i : ℂ) * u i) * f u)
    (hq : ∀ u : Fin n → ℂ, IsSquareZero (fun a : {a : Σ n, Cell M n // ¬(cell a).1 ⊆ C} => a.1.1)
      (twist (fun r t => simplexIncidence (cell r.1).1 (cell t.1).1)
        fun r t => exponentChar u (-W (pt (cell t.1)) (pt (cell r.1))) : _ → _ → ℂ)) :
    ∃ ε : ℤˣ, ∀ u ∈ {u : Fin n → ℂ | ∀ i, exp (2 * u i) ≠ 1},
      ((ofFaces _ _ (hq u)).IsAcyclic ↔ f u ≠ 0) ∧ ∀ hac : (ofFaces _ _ (hq u)).IsAcyclic,
        hac.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (k i : ℂ) * u i) * f u := by
  obtain ⟨ε, hA⟩ := hA
  have hdeg : ∀ a : Σ n, Cell M n, (cell a).1.card - 1 = a.1 := fun a => by
    rw [(hcell a).1, Nat.add_sub_cancel]
  let φ₀ : {a : Σ n, Cell M n // ¬(cell a).1 ⊆ C} ≃
      {t : {s // s ∈ T.complex.faces} // ¬t.1 ⊆ C} := cell.subtypeEquiv fun _ => Iff.rfl
  obtain ⟨ε', hε'⟩ := BasedChainComplex.exists_sign_forall_torsion_ofFaces_equiv (F := ℂ)
    (deg := fun t : {t : {s // s ∈ T.complex.faces} // ¬t.1 ⊆ C} => t.1.1.card - 1)
    (deg' := fun a : {a : Σ n, Cell M n // ¬(cell a).1 ⊆ C} => a.1.1) φ₀.symm fun t => by
      obtain ⟨a, rfl⟩ := φ₀.surjective t
      rw [φ₀.symm_apply_apply]
      exact (hdeg a.1).symm
  refine ⟨ε' * ε, fun u hu => ?_⟩
  have hq' : IsSquareZero
      (fun t : {t : {s // s ∈ T.complex.faces} // ¬t.1 ⊆ C} => t.1.1.card - 1)
      fun r t => (twist (fun r t : {s // s ∈ T.complex.faces} => simplexIncidence r.1 t.1)
        (fun r t => exponentChar u (-W (pt t) (pt r))) r.1 t.1 : ℂ) := fun r t h => by
    obtain ⟨r, rfl⟩ := φ₀.surjective r
    obtain ⟨t, rfl⟩ := φ₀.surjective t
    simp only [φ₀, Equiv.subtypeEquiv_apply, hdeg] at h ⊢
    refine Eq.trans (Finset.sum_equiv φ₀ (fun q => ?_) fun q _ => rfl).symm (hq u r t h)
    simp only [φ₀, Equiv.subtypeEquiv_apply, Finset.mem_filter, Finset.mem_univ, true_and, hdeg]
  obtain ⟨hiff, heq⟩ := hε' _ _ hq' (hq u) fun r t => by
    obtain ⟨r, rfl⟩ := φ₀.surjective r
    obtain ⟨t, rfl⟩ := φ₀.surjective t
    rw [φ₀.symm_apply_apply, φ₀.symm_apply_apply]
    rfl
  obtain ⟨h₁, h₂⟩ := hA u hu hq'
  refine ⟨hiff.symm.trans h₁, fun hac => ?_⟩
  rw [heq (hiff.2 hac) hac, h₂ (hiff.2 hac)]
  push_cast
  ring

include hcell in
open Classical in
/-- **The signed torsion of the cells off the circles of a cut.** -/
theorem exists_signedTorsion_eq_exp_mul [Fintype (Σ n, Cell M n)]
    (hQ : ∀ i, range (δ i) = T.simplex (Q i))
    (hC : ∀ t ∈ T.complex.faces, t ⊆ C ↔ ∃ i, t ⊆ Q i) {μ : ∀ n, Cell M n → ℤˣ}
    (hμ : ∀ l (a : Cell M (l + 1)) (b : Cell M l), cellIncidence a b =
      (μ l b : ℤ) * (μ (l + 1) a : ℤ) * simplexIncidence (cell ⟨l, b⟩).1 (cell ⟨l + 1, a⟩).1) :
    let d : {a : Σ n, Cell M n // ¬(cell a).1 ⊆ C} → {a : Σ n, Cell M n // ¬(cell a).1 ⊆ C} → ℤ :=
      fun r t => simplexIncidence (cell r.1).1 (cell t.1).1
    let η : ∀ i, Fin (K.restPart.rank i) → ℤˣ := fun i k =>
      μ i (K.complex.order i ((K.split i).symm (.inr k)))
    ∃ (hR : IsSquareZero (fun a : {a : Σ n, Cell M n // ¬(cell a).1 ⊆ C} => a.1.1)
        fun r t => (d r t : ℝ))
      (π : ∀ i, Fin ((K.restPart.baseChange realAugmentation).rank i) ≃
        Fin ((ofFaces _ _ hR).rank i))
      (he : ∀ i y, (ofFaces _ _ hR).d i (monomialEquiv π η (i + 1) y) =
        monomialEquiv π η i ((K.restPart.baseChange realAugmentation).d i y)),
      (∀ i k, (faceEquiv (fun a : {a : Σ n, Cell M n // ¬(cell a).1 ⊆ C} => a.1.1) i
          (π i k)).1.1 = ⟨i, K.complex.order i ((K.split i).symm (.inr k))⟩) ∧
      ∀ (hbQ : (K.restPart.baseChange realAugmentation).HomologyBasis)
        (hb' : (ofFaces _ _ hR).HomologyBasis),
        0 < ∏ i ∈ Finset.range (K.restPart.length + 1),
          (mapHomologyBasis _ he hbQ i).det (hb' i) →
        ∀ {n : ℕ} (φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup M x)) →+* ℂ)
          (u₀ : Fin n → ℂ) (W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin n → ℤ)
          (pt : {s // s ∈ T.complex.faces} → ↥(T.simplex C)ᶜ)
          (A : (Σ n, Cell M n) → Fin n → ℤ),
          (∀ {r t s : {s // s ∈ T.complex.faces}}, ¬r.1 ⊆ C → r.1 ⊆ t.1 → t.1 ⊆ s.1 →
            W (pt s) (pt t) + W (pt t) (pt r) = W (pt s) (pt r)) →
          (∀ l (b : Cell M l) (a : Cell M (l + 1)), ¬(cell ⟨l, b⟩).1 ⊆ C →
            (cell ⟨l, b⟩).1 ⊆ (cell ⟨l + 1, a⟩).1 →
            ∀ γ : Path (cellCenter (l + 1) a) (cellCenter l b),
              range γ ⊆ RelCWComplex.closedCell (l + 1) a →
                φ (MonoidAlgebra.of ℤ _ (Abelianization.of (FundamentalGroup.fromPath
                  (((s.arc ⟨l + 1, a⟩).trans (Path.Homotopic.Quotient.mk γ)).trans
                    (s.arc ⟨l, b⟩).symm)))) =
                (exponentChar u₀ (-W (pt (cell ⟨l + 1, a⟩)) (pt (cell ⟨l, b⟩)) +
                  A ⟨l + 1, a⟩ - A ⟨l, b⟩) : ℂ)) →
          ∀ {f : (Fin n → ℂ) → ℂ} (k : Fin n → ℤ),
            ContinuousOn f {u | ∀ i, exp (2 * u i) ≠ 1} →
          (∃ ε : ℤˣ, ∀ u : Fin n → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
            ∀ hq : IsSquareZero
              (fun t : {t : {s // s ∈ T.complex.faces} // ¬t.1 ⊆ C} => t.1.1.card - 1)
              fun r t => (twist (fun r t : {s // s ∈ T.complex.faces} => simplexIncidence r.1 t.1)
                (fun r t => exponentChar u (-W (pt t) (pt r))) r.1 t.1 : ℂ),
            ((ofFaces _ _ hq).IsAcyclic ↔ f u ≠ 0) ∧ ∀ hF : (ofFaces _ _ hq).IsAcyclic,
              hF.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (k i : ℂ) * u i) * f u) →
          ∀ (D : Set (Fin n → ℂ)) (δ₀ : ℂ), Dense D →
          (∃ k' : Fin n → ℤ, ∀ u ∈ D, (∀ i, exp (2 * u i) ≠ 1) →
            ∀ (hq : IsSquareZero (fun a : {a : Σ n, Cell M n // ¬(cell a).1 ⊆ C} => a.1.1)
              (twist d fun r t => exponentChar u (-W (pt (cell t.1)) (pt (cell r.1))) : _ → _ → ℂ))
              (hF : (ofFaces _ _ hq).IsAcyclic),
              ((SignType.sign ((ofFaces _ _ hR).signRefinedTorsion hb') : ℤ) : ℂ) * hF.torsion =
                δ₀ * exp (∑ i, (k' i : ℂ) * u i) * f u) →
          (∀ i, exp (2 * u₀ i) ≠ 1) →
          (¬(K.restPart.baseChange φ).IsAcyclic ∧ f u₀ = 0) ∨
            ∃ hQ' : (K.restPart.baseChange φ).IsAcyclic,
              ((SignType.sign ((K.restPart.baseChange realAugmentation).signRefinedTorsion hbQ) :
                ℤ) : ℂ) * hQ'.torsion = δ₀ * exp (∑ i, ((k + 2 •
                  ∑ a : {a : Σ n, Cell M n // ¬(cell a).1 ⊆ C}, (-1 : ℤ) ^ a.1.1 • A a.1) i : ℂ) *
                    u₀ i) * f u₀ := by
  intro d η
  have hs := T.toTriangulation.isSimplicialCells cell hcell
  obtain ⟨hR, π, he, hπ, hblock⟩ := K.complex.exists_sign_mul_torsion_block_eq hs K.base s.arc
    K.center_eq K.split K.submatrix_differential (fun a => ¬(cell a).1 ⊆ C)
    (K.isRight_split_iff cell hcell hQ hC) hμ
  simp only [K.orientation_eq, one_mul] at he hblock
  refine ⟨hR, π, he, hπ, fun hbQ hb' hpos {n} φ u₀ W pt A hadd hloop {f} k hf hA D δ₀ hD hB
    hu₀ => ?_⟩
  obtain ⟨k', hB⟩ := hB
  have hup : ∀ {r t : Σ n, Cell M n}, simplexIncidence (cell r).1 (cell t).1 ≠ 0 →
      (cell r).1 ⊆ (cell t).1 := fun h => by
    obtain ⟨v, -, e⟩ := exists_erase_of_simplexIncidence_ne_zero h
    exact e ▸ Finset.erase_subset _ _
  have hq : ∀ u : Fin n → ℂ, IsSquareZero (fun a : {a : Σ n, Cell M n // ¬(cell a).1 ⊆ C} => a.1.1)
      (twist d fun r t => exponentChar u (-W (pt (cell t.1)) (pt (cell r.1))) : _ → _ → ℂ) :=
    fun u => (hs.isSquareZero_simplexIncidence.restrict (p := fun a => ¬(cell a).1 ⊆ C)
      fun r t _ hr _ h _ => fun ht => hr ((hup h).trans ht)).twist
      fun r t t' q h₁ h₂ h₁' h₂' => by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
          ← neg_add_rev, ← neg_add_rev, hadd r.2 (hup h₁) (hup h₂), hadd r.2 (hup h₁') (hup h₂')]
  let Acy : (Fin n → ℂ) → Prop := fun u => (ofFaces _ _ (hq u)).IsAcyclic
  let τ : (Fin n → ℂ) → ℂ := fun u =>
    if h : Acy u then BasedChainComplex.IsAcyclic.torsion h else 0
  obtain ⟨ε', hcells⟩ := exists_sign_cells_eq_monomial cell hcell W pt hA hq
  obtain ⟨hiff, hτ⟩ := hblock φ (exponentChar u₀)
    (fun r t => -W (pt (cell t)) (pt (cell r))) A
    (fun l b a hb _ hba γ hγ => hloop l b a hb hba γ hγ) (hq u₀)
  exact exists_mul_eq_mul_exp_add (Acy := Acy) (T := τ) hf hD
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (BasedChainComplex.torsion_ne_zero hb'))
    (fun u hu => ⟨(hcells u hu).1, fun hac => (dif_pos hac).trans ((hcells u hu).2 hac)⟩)
    (fun u huD hu hac => (congrArg _ (dif_pos hac)).trans (hB u huD hu (hq u) hac))
    hu₀ hiff fun hQ' => (hτ hbQ hb' hpos hQ' (hiff.1 hQ')).trans
      (congrArg (fun z => _ * (_ * z)) (dif_pos (hiff.1 hQ')).symm)

end Canon.EulerSpider.CircleCut

end
