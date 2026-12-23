/-
Tangent families are detected on the smooth curves of large genus.
-/
import Canon.Lemmas.StableMappingClass.Recon.Detection.Star
import Canon.Lemmas.StableMappingClass.Recon.Detection.StarGraph
import Canon.Lemmas.StableMappingClass.Recon.Detection.StarPullback
import Canon.Lemmas.StableMappingClass.Recon.Detection.StarSystem

/-!
# Detection of tangent families

A tangent family which vanishes on the smooth curves of all large genera vanishes in every type
with a mark, when the numbers it is tangent at can be capped.  By induction on `3 g + n` glue at a
mark a component of large genus `G` with one more mark: on the strata with a larger centre the
family pulls back to zero, as their other vertices are smaller, so on the stratum of that gluing
it is a multiple of the Euler class, which no non-zero class of the glued vertex is.

The Euler classes of the star strata enter through the hypothesis `HasStarEulerClasses`.

## Main definitions

* `StableMappingClass.Recon.HasStarEulerClasses M`: in each degree and large genus the star
  strata have Euler classes which are no zero divisors there.

## Main results

* `StableMappingClass.Recon.IsTangentFamily.eq_zero_of_vanishesStably`: the detection.
-/

open AlgebraicTopology Set DirectSum ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

/-- In each degree `K`, from some central genus on, every star stratum has an Euler class,
vanishing on a given open set off the closed stratum, which is no zero divisor up to degree `K`
and, for one edge from the centre, divides no class of degree at most `K` of the other vertex. -/
def HasStarEulerClasses (M : ModuliIntersectionData.{1}) : Prop :=
  ∀ K, ∃ G₁, ∀ G, G₁ ≤ G → ∀ (g n : ℕ) (Γ : StableGraph g n) (q : Fin n), IsStarGraph Γ G q →
    ∀ W, IsOpen W → Disjoint W (range (M.glueGraph Γ)) →
      ∃ E, HasEulerClass (starMap M Γ q) W Γ.numEdges E ∧
        (∀ j, j + 2 * Γ.numEdges ≤ K → IsInjectiveMulAt E j) ∧
        (Γ.numVertices = 2 → Γ.numEdges = 1 → ∀ v, v ≠ Γ.legVertex q → ∀ i ≤ K,
          ∀ x, IsPureDegree i x → ∀ z, IsPureDegree (i - 2) z →
            ComplexCohomology.pullback (starProjection M Γ q v) x = E * z → x = 0)

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {η : LinearMap.BilinForm ℂ V} {hη : η.Nondegenerate}
  {w : ∀ _g n : ℕ, (Fin n → V) → ℂ} {q : ℕ}
  {Δ : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n))}

/-- A vertex other than the centre has a positive valence. -/
theorem one_le_valence_of_ne {g n : ℕ} (Γ : StableGraph g n) {v v' : Fin Γ.numVertices}
    (h : v ≠ v') : 1 ≤ Γ.valence v := by
  obtain ⟨k, b, hb⟩ := exists_endVertex_eq Γ h
  exact hb ▸ List.length_pos_of_mem (inr_mem_slots Γ k b)

/-- **Detection.** -/
theorem IsTangentFamily.eq_zero_of_vanishesStably (hM : M.IsDeligneMumford)
    (hE : HasStarEulerClasses M) (hD : IsTangentFamily η hη w q Δ)
    (hcap : IsCappingNondegenerate η hη w) (hst : TangentVanishesStably M Δ)
    (g n : ℕ) (hn : 1 ≤ n) (h : 2 < 2 * g + n) (v : Fin n → V) : Δ g n v = 0 := by
  obtain ⟨N, hN⟩ : ∃ N, 3 * g + n = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing g n with
  | _ N ih =>
    obtain ⟨G₀, hG₀⟩ := hst
    obtain ⟨G₁, hG₁⟩ := hE (q + 2 * (3 * g + n))
    obtain ⟨G, hG, hG0, hG1⟩ : ∃ G, 1 ≤ G ∧ G₀ ≤ G ∧ G₁ ≤ G := ⟨G₀ + G₁ + 1, by omega⟩
    obtain ⟨Γ₀, v₀, k₀, hΓ₀, hV, hE₀, hdim, hv₀, hgv, hvv, hgc, hvc, -, -⟩ :=
      exists_twoVertexStar hn h hG
    set p : Fin n := ⟨n - 1, by omega⟩
    have hs : 2 < 2 * (g + G) + n := by omega
    have := t2Space_of_isDeligneMumford hM
    have := small_space hM (g + G) n
    have hinjE : ∀ (Γ : {Γ : StableGraph (g + G) n // IsStarGraph Γ G p}) W, IsOpen W →
        Disjoint W (range (M.glueGraph Γ.1)) →
        ∃ E, HasEulerClass (starMap M Γ.1 p) W Γ.1.numEdges E ∧ IsInjectiveMulAt E 0 ∧
          (∀ l, 2 * Γ.1.numEdges + l = q → IsInjectiveMulAt E l) ∧
          (Γ.1.numVertices = 2 → Γ.1.numEdges = 1 → ∀ v, v ≠ Γ.1.legVertex p → ∀ x,
            IsPureDegree q x → ∀ z, IsPureDegree (q - 2 * Γ.1.numEdges) z →
            ComplexCohomology.pullback (starProjection M Γ.1 p v) x = E * z → x = 0) :=
      fun Γ W hW hdisj => by
        obtain ⟨E, hEc, hEj, hEv⟩ := hG₁ G hG1 (g + G) n Γ.1 p Γ.2 W hW hdisj
        have := Γ.2.numEdges_le
        refine ⟨E, hEc, hEj 0 (by omega), fun l hl => hEj l (by omega),
          fun hV hE1 v hv x hx z hz => hEv hV hE1 v hv q (by omega) x hx z (by rwa [hE1] at hz)⟩
    have hstable : ∀ (Γ : {Γ : StableGraph (g + G) n // IsStarGraph Γ G p}) (u : _ → V),
        ComplexCohomology.pullback (smoothInclusion M (Γ.1.genus (Γ.1.legVertex p))
          (Γ.1.valence (Γ.1.legVertex p))) (Δ _ _ u) = 0 := fun Γ u =>
      hG₀ _ (hG0.trans Γ.2.genus_le) _ one_le_valence_centre u
    have hrest : ∀ Γ : {Γ : StableGraph (g + G) n // IsStarGraph Γ G p},
        starDim Γ₀ p < starDim Γ.1 p → ∀ v, v ≠ Γ.1.legVertex p →
          ∀ u, Δ (Γ.1.genus v) (Γ.1.valence v) u = 0 := fun Γ hlt v hv u =>
      ih _ (hN ▸ (Γ.2.genus_valence_le hG hv).2.2 (by rw [← hdim]; exact hlt))
        _ _ (one_le_valence_of_ne Γ.1 hv) (Γ.1.two_lt_valence v) u rfl
    have key : ∀ u', Δ (Γ₀.genus v₀) (Γ₀.valence v₀) u' = 0 := fun u' => by
      obtain ⟨u, hu⟩ := exists_pullback_starMap_eq hM hD hcap hV hE₀ hv₀ (hG.trans hgc.ge) hvc
        (hstable ⟨Γ₀, hΓ₀⟩) u'
      obtain ⟨E, z, hQ, hz, hmul⟩ := (isStrataSystem_starMap hM (g + G) n G p).exists_mul
        (fun Γ => exists_starGroup hM Γ.2)
        (fun Γ x hx U hU => exists_nhd_preimage_starMap_subset hM Γ.2 hx hU)
        (fun Γ => isAcyclicAt_starDomain hM) (hD.isPureDegree (g + G) n hs u) ⟨Γ₀, hΓ₀⟩
        (Q := fun E => ∀ x, IsPureDegree q x → ∀ z, IsPureDegree (q - 2 * Γ₀.numEdges) z →
          ComplexCohomology.pullback (starProjection M Γ₀ p v₀) x = E * z → x = 0)
        (fun W hW hd => (hinjE ⟨Γ₀, hΓ₀⟩ W hW hd).imp fun E h =>
          ⟨h.1, h.2.1, h.2.2.2 hV hE₀ v₀ hv₀⟩)
        (fun Γ _ W hW hd => (hinjE Γ W hW hd).imp fun E h => ⟨h.1, h.2.1, h.2.2.1⟩)
        (fun Γ hlt => pullback_starMap_eq_zero hM hD (hrest Γ hlt) (hstable Γ) u)
      exact hQ _ (hD.isPureDegree _ _ (Γ₀.two_lt_valence v₀) u') z hz (hu.symm.trans hmul)
    rw [hgv, hvv] at key
    exact key v

end StableMappingClass.Recon
