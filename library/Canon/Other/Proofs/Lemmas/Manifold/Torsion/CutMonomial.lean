import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CarriedCores
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CircleCutSign
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CutGauge

/-!
# The signed torsion of a cut of a surgery along its cores

A surgery is cut along full subcomplexes whose complement is that of the link, the arcs of the
cut from one point of space to the centres of the cells off them. When the simplices off the
cores, twisted by linking values, have with one sign the monomial of `k` times a function as
torsion, and with the sign of the real torsion `(-1) ^ m` and some monomial on a dense set, then
at a class with meridian lifts `a` the other cells of the cut have as signed torsion `(-1) ^ m`
times the monomial of `k - 2` the sweep of the signed sum of the arcs, times that function.

## Main results

* `Canon.SpatialFramedLink.IsMeridianLift.exists_circleCut_signedTorsion_eq`
-/

noncomputable section

open Set Topology Complex
open scoped Manifold ContDiff Real
open Canon.BasedChainComplex (IsSquareZero twist ofFaces monomialEquiv mapHomologyBasis faceEquiv)
open Canon.CellularChainComplex (realAugmentation)
open Canon.FieldDegree

namespace Canon.SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [IsManifold (𝓡 3) ∞ M] [CWComplex (univ : Set M)]
  [RelCWComplex.Finite (univ : Set M)]
  {T : SmoothTriangulation 3 M} (cell : (Σ n, Cell M n) ≃ {s // s ∈ T.complex.faces})
  (hcell : ∀ a, (cell a).1.card = a.1 + 1 ∧
    RelCWComplex.openCell a.1 a.2 = T.openSimplexImage (cell a).1)
  {C : Finset (Fin T.numVertices)} {o : ManifoldOrientation (𝓡 3) M} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}

include hcell in
open Classical in
/-- **The signed torsion of a cut of a surgery along its cores.** -/
theorem IsMeridianLift.exists_circleCut_signedTorsion_eq [Fintype (Σ n, Cell M n)]
    {cl : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {a : Fin F.numComponents → ℂ} (ha : F.IsMeridianLift ψ cl a)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) (ha' : ∀ i, ∀ j : ℤ, a i ≠ 2 * j)
    (e : ↥(F.toLink.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ)
    (hι : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(T.simplex C)ᶜ, M)).Homotopic
      (g.exteriorMap.comp ⟨e.symm, e.symm.continuous⟩))
    {x : M} {y₀ : ↥F.toLink.complement} (hx : (e (F.toLink.complementMap y₀) : M) = x)
    {s : EulerSpider M x} {m : ℕ} {δ : Fin m → C(Circle, M)} (K : s.CircleCut δ)
    {Q : Fin m → Finset (Fin T.numVertices)} (hQ : ∀ i, range (δ i) = T.simplex (Q i))
    (hC : ∀ t ∈ T.complex.faces, t ⊆ C ↔ ∃ i, t ⊆ Q i) {μ : ∀ n, Cell M n → ℤˣ}
    (hμ : ∀ l (b : Cell M (l + 1)) (d : Cell M l), cellIncidence b d =
      (μ l d : ℤ) * (μ (l + 1) b : ℤ) * simplexIncidence (cell ⟨l, d⟩).1 (cell ⟨l + 1, b⟩).1) :
    let d : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C} → {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C} → ℤ :=
      fun r t => simplexIncidence (cell r.1).1 (cell t.1).1
    let η : ∀ i, Fin (K.restPart.rank i) → ℤˣ := fun i k =>
      μ i (K.complex.order i ((K.split i).symm (.inr k)))
    ∃ (hR : IsSquareZero (fun b : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C} => b.1.1)
        fun r t => (d r t : ℝ))
      (π' : ∀ i, Fin ((K.restPart.baseChange realAugmentation).rank i) ≃
        Fin ((ofFaces _ _ hR).rank i))
      (he : ∀ i y, (ofFaces _ _ hR).d i (monomialEquiv π' η (i + 1) y) =
        monomialEquiv π' η i ((K.restPart.baseChange realAugmentation).d i y)),
      (∀ i k, (faceEquiv (fun b : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C} => b.1.1) i
          (π' i k)).1.1 = ⟨i, K.complex.order i ((K.split i).symm (.inr k))⟩) ∧
      ∀ (hbQ : (K.restPart.baseChange realAugmentation).HomologyBasis)
        (hb' : (ofFaces _ _ hR).HomologyBasis),
        0 < ∏ i ∈ Finset.range (K.restPart.length + 1),
          (mapHomologyBasis _ he hbQ i).det (hb' i) →
        ∀ (W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin F.numComponents → ℤ)
          (θ : ↥(T.simplex C)ᶜ → Fin F.numComponents → ℤ),
          (∀ t ∈ T.complex.faces, ∀ (z w : ↥(T.simplex C)ᶜ) (γ : Path z w),
            (∀ l, (γ l : M) ∈ T.simplex t) → ∀ i, W z w i =
              -F.toLink.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) +
                θ w i - θ z i) →
        ∀ {A V : Fin F.numComponents → Set (EuclideanSpace ℝ (Fin 3))}
          {S : Fin F.numComponents → singularChains (EuclideanSpace ℝ (Fin 3)) 2},
          (∀ {z w : ↥F.toLink.complement} (r : Path z w) (i),
            (z : EuclideanSpace ℝ (Fin 3)) ∉ A i → (w : EuclideanSpace ℝ (Fin 3)) ∉ A i →
            (∀ l, (r l : EuclideanSpace ℝ (Fin 3)) ∉ V i) →
            sweepDegree (S i) (pushChain (subtypeInclusion F.toLink.complement) 1
              (SingularSimplex.toChain (Hurewicz.pathSimplex r))) =
              -F.toLink.linkingCocycle i
                  (Hurewicz.pathSimplex (r.map F.toLink.complementMap.continuous)) +
                (θ (e (F.toLink.complementMap w)) i - θ (e (F.toLink.complementMap z)) i)) →
        ∀ (pt : {t // t ∈ T.complex.faces} → ↥(T.simplex C)ᶜ)
          (hpt : ∀ b : Σ n, Cell M n, ¬(cell b).1 ⊆ C → (pt (cell b) : M) = cellCenter b.1 b.2),
          (∑ b : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C}, (-1 : ℤ) ^ b.1.1 = 0) →
        ∀ (e₀ : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C} → ↥F.toLink.complement)
          (hend : ∀ b, e (F.toLink.complementMap (e₀ b)) = pt (cell b.1))
          (r : ∀ b, Path y₀ (e₀ b)),
          (∀ b, s.arc b.1 = Path.Homotopic.Quotient.mk (((r b).map
            (continuous_subtype_val.comp (e.continuous.comp
              F.toLink.complementMap.continuous))).cast
                hx.symm ((hpt b.1 b.2).symm.trans (congrArg Subtype.val (hend b).symm)))) →
          (∀ i, (y₀ : EuclideanSpace ℝ (Fin 3)) ∉ A i) →
          (∀ i b, (e₀ b : EuclideanSpace ℝ (Fin 3)) ∉ A i) →
          (∀ i b l, (r b l : EuclideanSpace ℝ (Fin 3)) ∉ V i) →
        ∀ {f : (Fin F.numComponents → ℂ) → ℂ} (k : Fin F.numComponents → ℤ),
          ContinuousOn f {u | ∀ i, exp (2 * u i) ≠ 1} →
          (∃ ε : ℤˣ, ∀ u : Fin F.numComponents → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
            ∀ hq : IsSquareZero
              (fun t : {t : {t // t ∈ T.complex.faces} // ¬t.1 ⊆ C} => t.1.1.card - 1)
              fun r t => (twist (fun r t : {t // t ∈ T.complex.faces} => simplexIncidence r.1 t.1)
                (fun r t => exponentChar u (-W (pt t) (pt r))) r.1 t.1 : ℂ),
            ((ofFaces _ _ hq).IsAcyclic ↔ f u ≠ 0) ∧ ∀ hF : (ofFaces _ _ hq).IsAcyclic,
              hF.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (k i : ℂ) * u i) * f u) →
        ∀ (D : Set (Fin F.numComponents → ℂ)), Dense D →
          (∃ k' : Fin F.numComponents → ℤ, ∀ u ∈ D, (∀ i, exp (2 * u i) ≠ 1) →
            ∀ (hq : IsSquareZero (fun b : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C} => b.1.1)
              (twist d fun r t => exponentChar u (-W (pt (cell t.1)) (pt (cell r.1))) : _ → _ → ℂ))
              (hF : (ofFaces _ _ hq).IsAcyclic),
              ((SignType.sign ((ofFaces _ _ hR).signRefinedTorsion hb') : ℤ) : ℂ) * hF.torsion =
                (-1) ^ F.numComponents * exp (∑ i, (k' i : ℂ) * u i) * f u) →
          let φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup M x)) →+* ℂ :=
            phaseCharacter (cl.comp (hurewiczHom x))
          let k₀ : Fin F.numComponents → ℤ := fun i => k i - 2 * sweepDegree (S i)
            (∑ b : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C}, (-1 : ℤ) ^ b.1.1 •
              pushChain (subtypeInclusion F.toLink.complement) 1
                (SingularSimplex.toChain (Hurewicz.pathSimplex (r b))))
          (¬(K.restPart.baseChange φ).IsAcyclic ∧ f (fun i => π * I * a i / 2) = 0) ∨
            ∃ hQ' : (K.restPart.baseChange φ).IsAcyclic,
              ((SignType.sign ((K.restPart.baseChange realAugmentation).signRefinedTorsion hbQ) :
                ℤ) : ℂ) * hQ'.torsion = (-1) ^ F.numComponents *
                  (∏ j, exp ((k₀ j : ℂ) * (π * I * a j / 2))) * f (fun i => π * I * a i / 2) := by
  subst hx
  intro d η
  obtain ⟨hR, π', he, hπ, hcut⟩ := K.exists_signedTorsion_eq_exp_mul cell hcell hQ hC hμ
  refine ⟨hR, π', he, hπ, fun hbQ hb' hpos W θ hW {A V S} hθ pt hpt hsum e₀ hend r harcs hy₀ heA
    havoid {f} k hf hA D hD hB => ?_⟩
  obtain ⟨c, hloop, hc⟩ := ha.exists_gauge_simplices cell hcell hτ g e hι W θ hW hθ pt hpt hsum
    hend r s.arc harcs hy₀ heA havoid
  have hmem : ∀ {r t : {t // t ∈ T.complex.faces}}, ¬r.1 ⊆ C → r.1 ⊆ t.1 →
      (pt r : M) ∈ T.simplex t.1 := fun {r t} hr hrt => by
    obtain ⟨b, rfl⟩ := cell.surjective r
    rw [hpt b hr]
    obtain ⟨z, hz, hzq⟩ := (hcell b).2.subset (cellCenter_mem_openCell b)
    exact ⟨z, closedSimplex_mono hrt hz.1, hzq⟩
  have hu : ∀ i, exp (2 * (fun i => π * I * a i / 2) i) ≠ 1 := fun i => by
    rw [show 2 * (π * I * a i / 2) = π * I * a i by ring]
    exact exp_pi_mul_I_mul_ne_one (ha' i)
  refine Or.imp_right ?_ (hcut hbQ hb' hpos _ (fun i => π * I * a i / 2) W pt c
    (fun {p t q} hp hpt' htq => SmoothTriangulation.IsFlagSubdivision.linkingValues_add hW q.2
      (hmem (fun h => hp (hpt'.trans (htq.trans h))) subset_rfl)
      (hmem (fun h => hp (hpt'.trans h)) htq) (hmem hp (hpt'.trans htq)))
    hloop k hf hA D ((-1) ^ F.numComponents) hD hB hu)
  rintro ⟨hQ', h⟩
  refine ⟨hQ', h.trans ?_⟩
  rw [hc, exp_sum]
  refine congrArg (fun z => _ * z * _) (Finset.prod_congr rfl fun i _ => congrArg exp ?_)
  simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Pi.ofNat_apply, smul_neg, nsmul_eq_mul,
    Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul, Nat.cast_ofNat, Int.cast_ofNat]
  ring

end Canon.SpatialFramedLink

end
