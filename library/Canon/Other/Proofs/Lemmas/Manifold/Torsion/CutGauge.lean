import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Potential
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ArcExponent
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExteriorFlags

/-!
# The gauge of the arcs at the simplices off a subcomplex

Let the complement of a subcomplex be that of the link of a surgery, and let arcs in space run to
the barycentres of the simplices off it. At the phase character the loop of a facet has the value
of minus the linking values between the barycentres changed by the coboundary of a gauge. When the
potential of the values is that of Seifert chains, the signed sum of the gauge is minus the sweep
of the signed sum of the arcs.

## Main results

* `Canon.Link.IsSurgeryGluing.homotopic_exteriorMap`
* `Canon.SpatialFramedLink.IsMeridianLift.exists_gauge_simplices`
-/

noncomputable section

open Set Topology Complex
open scoped Manifold ContDiff Real
open Canon.FieldDegree

namespace Canon

/-- A copy of the complement of the link in a surgery, carried from the exterior map by a map
homotopic to the identity, is homotopic to the exterior map. -/
theorem Link.IsSurgeryGluing.homotopic_exteriorMap {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o τ ψ σ) {Y : Type}
    [TopologicalSpace Y] (e : ↥(L.sphereImage)ᶜ ≃ₜ Y) (ι : C(Y, M)) {h : C(M, M)}
    (hh : h.Homotopic (ContinuousMap.id M)) (he : ∀ q, ι (e q) = h (ψ q.1)) :
    ι.Homotopic (g.exteriorMap.comp ⟨e.symm, e.symm.continuous⟩) := by
  have hι : ι = h.comp (g.exteriorMap.comp ⟨e.symm, e.symm.continuous⟩) :=
    ContinuousMap.ext fun y => (congrArg ι (e.apply_symm_apply y)).symm.trans (he (e.symm y))
  exact hι ▸ hh.comp (ContinuousMap.Homotopic.refl _)

namespace SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [IsManifold (𝓡 3) ∞ M] [CWComplex (univ : Set M)]
  {T : SmoothTriangulation 3 M} (cell : (Σ n, Cell M n) ≃ {s // s ∈ T.complex.faces})
  (hcell : ∀ a, (cell a).1.card = a.1 + 1 ∧
    RelCWComplex.openCell a.1 a.2 = T.openSimplexImage (cell a).1)
  {C : Finset (Fin T.numVertices)} {o : ManifoldOrientation (𝓡 3) M} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}

include hcell in
/-- **The gauge of the arcs at the simplices off a subcomplex.** The loops of the facets have at
the phase character the values of minus `W` between the barycentres changed by the coboundary of
a gauge, whose signed sum is minus the sweep of the signed sum of the arcs. -/
theorem IsMeridianLift.exists_gauge_simplices
    {cl : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {a : Fin F.numComponents → ℂ} (ha : F.IsMeridianLift ψ cl a)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (e : ↥(F.toLink.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ)
    (hι : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(T.simplex C)ᶜ, M)).Homotopic
      (g.exteriorMap.comp ⟨e.symm, e.symm.continuous⟩))
    (W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin F.numComponents → ℤ)
    (θ : ↥(T.simplex C)ᶜ → Fin F.numComponents → ℤ)
    (hW : ∀ s ∈ T.complex.faces, ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
      (∀ t, (γ t : M) ∈ T.simplex s) →
      ∀ i, W x y i = -F.toLink.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) +
        θ y i - θ x i)
    {A V : Fin F.numComponents → Set (EuclideanSpace ℝ (Fin 3))}
        {S : Fin F.numComponents → singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hθ : ∀ {z w : ↥F.toLink.complement} (r : Path z w) (i),
      (z : (EuclideanSpace ℝ (Fin 3))) ∉ A i → (w : (EuclideanSpace ℝ (Fin 3))) ∉ A i →
          (∀ t, (r t : (EuclideanSpace ℝ (Fin 3))) ∉ V i) →
        sweepDegree (S i) (pushChain (subtypeInclusion F.toLink.complement) 1
          (SingularSimplex.toChain (Hurewicz.pathSimplex r))) =
          -F.toLink.linkingCocycle i
              (Hurewicz.pathSimplex (r.map F.toLink.complementMap.continuous)) +
            (θ (e (F.toLink.complementMap w)) i - θ (e (F.toLink.complementMap z)) i))
    (pt : {s // s ∈ T.complex.faces} → ↥(T.simplex C)ᶜ)
    (hpt : ∀ b : Σ n, Cell M n, ¬(cell b).1 ⊆ C → (pt (cell b) : M) = cellCenter b.1 b.2)
    [Fintype {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C}]
    (hsum : ∑ b : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C}, (-1 : ℤ) ^ b.1.1 = 0)
    {y₀ : ↥F.toLink.complement} {e₀ : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C} → ↥F.toLink.complement}
    (hend : ∀ b, e (F.toLink.complementMap (e₀ b)) = pt (cell b.1))
    (r : ∀ b, Path y₀ (e₀ b))
    (arcs : ∀ b : Σ n, Cell M n,
      Path.Homotopic.Quotient (e (F.toLink.complementMap y₀) : M) (cellCenter b.1 b.2))
    (harcs : ∀ b, arcs b.1 = Path.Homotopic.Quotient.mk (((r b).map
      (continuous_subtype_val.comp (e.continuous.comp F.toLink.complementMap.continuous))).cast
        rfl ((hpt b.1 b.2).symm.trans (congrArg Subtype.val (hend b).symm))))
    (hy₀ : ∀ i, (y₀ : (EuclideanSpace ℝ (Fin 3))) ∉ A i)
        (heA : ∀ i b, (e₀ b : (EuclideanSpace ℝ (Fin 3))) ∉ A i)
    (havoid : ∀ i b t, (r b t : (EuclideanSpace ℝ (Fin 3))) ∉ V i) :
    ∃ c : (Σ n, Cell M n) → Fin F.numComponents → ℤ,
      (∀ l (b : Cell M l) (d : Cell M (l + 1)), ¬(cell ⟨l, b⟩).1 ⊆ C →
        (cell ⟨l, b⟩).1 ⊆ (cell ⟨l + 1, d⟩).1 →
        ∀ γ : Path (cellCenter (l + 1) d) (cellCenter l b),
          range γ ⊆ RelCWComplex.closedCell (l + 1) d →
            phaseCharacter (cl.comp (hurewiczHom (e (F.toLink.complementMap y₀) : M)))
              (MonoidAlgebra.of ℤ _ (Abelianization.of (FundamentalGroup.fromPath
                (((arcs ⟨l + 1, d⟩).trans (Path.Homotopic.Quotient.mk γ)).trans
                  (arcs ⟨l, b⟩).symm)))) =
            (exponentChar (fun i => π * I * a i / 2)
              (-W (pt (cell ⟨l + 1, d⟩)) (pt (cell ⟨l, b⟩)) + c ⟨l + 1, d⟩ - c ⟨l, b⟩) : ℂ)) ∧
      (∑ b : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C}, (-1 : ℤ) ^ b.1.1 • c b.1) =
        -fun i => sweepDegree (S i)
          (∑ b : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C}, (-1 : ℤ) ^ b.1.1 •
            pushChain (subtypeInclusion F.toLink.complement) 1
              (SingularSimplex.toChain (Hurewicz.pathSimplex (r b)))) := by
  classical
  let k : C(↥F.toLink.complement, ↥(T.simplex C)ᶜ) :=
    ⟨fun z => e (F.toLink.complementMap z),
      e.continuous.comp F.toLink.complementMap.continuous⟩
  let j : C(↥(T.simplex C)ᶜ, ↥(F.toLink.sphereImage)ᶜ) := ⟨e.symm, e.symm.continuous⟩
  have hlink : ∀ b i, F.toLink.linkingCocycle i
      (Hurewicz.pathSimplex (((r b).map k.continuous).map j.continuous)) =
      F.toLink.linkingCocycle i
        (Hurewicz.pathSimplex ((r b).map F.toLink.complementMap.continuous)) := fun b i =>
    congrArg (F.toLink.linkingCocycle i) (ContinuousMap.ext fun t => by
      simp [Hurewicz.pathSimplex, j, k])
  let c : (Σ n, Cell M n) → Fin F.numComponents → ℤ := fun b => if hb : ¬(cell b).1 ⊆ C then
    (fun i => F.toLink.linkingCocycle i
      (Hurewicz.pathSimplex (((r ⟨b, hb⟩).map k.continuous).map j.continuous))) -
        θ (k (e₀ ⟨b, hb⟩)) else 0
  have hs := T.toTriangulation.isSimplicialCells cell hcell
  refine ⟨c, fun l b d hb hbd γ hγ => ?_, funext fun i => ?_⟩
  · have hd : ¬(cell ⟨l + 1, d⟩).1 ⊆ C := fun h => hb (hbd.trans h)
    let sb : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C} := ⟨⟨l, b⟩, hb⟩
    let sd : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C} := ⟨⟨l + 1, d⟩, hd⟩
    have hcen : ∀ q : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C},
        (cell q.1).1 ⊆ (cell sd.1).1 → (k (e₀ q) : M) ∈ T.simplex (cell sd.1).1 := fun q hq => by
      show (e (F.toLink.complementMap (e₀ q)) : M) ∈ _
      rw [hend, hpt _ q.2]
      obtain ⟨z, hz, hzq⟩ := (hcell q.1).2.subset (cellCenter_mem_openCell q.1)
      exact ⟨z, closedSimplex_mono hq hz.1, hzq⟩
    let R : Set ↥(T.simplex C)ᶜ := {y | (y : M) ∈ T.simplex (cell sd.1).1}
    have hyR : k (e₀ sd) ∈ R := hcen sd subset_rfl
    have hzR : k (e₀ sb) ∈ R := hcen sb hbd
    obtain ⟨γ', hγ'⟩ := SmoothTriangulation.IsFlagSubdivision.exists_path_off
      (cell sd.1).2 hyR hzR
    have hadd : ∀ y ∈ R, ∀ z ∈ R, ∀ w ∈ R, W y z + W z w = W y w := fun y hy z hz w hw =>
      SmoothTriangulation.IsFlagSubdivision.linkingValues_add hW (cell sd.1).2 hy hz hw
    have hW₀ : ∀ y ∈ R, W y y = 0 := fun y hy =>
      add_left_cancel ((hadd y hy y hy y hy).trans (add_zero _).symm)
    have hsub : T.simplex (cell sd.1).1 ⊆ RelCWComplex.closedCell (l + 1) d := by
      rintro _ ⟨z, hz, rfl⟩
      refine hs.injective.mem_set_image.1 ?_
      rw [hs.image_closedCell]
      simpa using hz
    have hhom : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk
        ((γ'.map continuous_subtype_val).cast
          ((hpt _ hd).symm.trans (congrArg Subtype.val (hend sd).symm))
          ((hpt _ hb).symm.trans (congrArg Subtype.val (hend sb).symm))) :=
      PathClass.eq_of_range_subset (hs.isSimplyConnected_closedCell d) hγ <| by
        rintro _ ⟨t, rfl⟩
        exact hsub (hγ' t)
    have hloop := ha.phaseCharacter_loop_eq_exponentChar hτ g hι (R := R) (W := W) (θ := θ)
      (fun {y z} δ hδ => hW _ (cell sd.1).2 y z δ fun t => hδ ⟨t, rfl⟩) hadd
      ((r sd).map k.continuous) γ' ((r sb).map k.continuous)
      (range_subset_iff.2 hγ') hyR hzR
    rw [hW₀ _ hyR, hW₀ _ hzR, sub_zero, sub_zero] at hloop
    have hcls : ((arcs sd.1).trans (Path.Homotopic.Quotient.mk γ)).trans (arcs sb.1).symm =
        ((Path.Homotopic.Quotient.mk (((r sd).map k.continuous).map continuous_subtype_val)).trans
          (Path.Homotopic.Quotient.mk (γ'.map continuous_subtype_val))).trans
            (Path.Homotopic.Quotient.mk
              (((r sb).map k.continuous).map continuous_subtype_val)).symm := by
      rw [hhom, harcs sd, harcs sb]
      simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
      refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
      simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe,
        Function.comp_apply]
      rfl
    rw [← hend sd, ← hend sb]
    simp only [c, dif_pos hd, dif_pos hb]
    exact (congrArg (fun q => phaseCharacter
      (cl.comp (hurewiczHom (e (F.toLink.complementMap y₀) : M))) (MonoidAlgebra.of ℤ _
        (Abelianization.of (FundamentalGroup.fromPath q)))) hcls).trans hloop
  · refine Eq.trans ?_ (F.toLink.sum_arcValue_eq_neg_sweep (j := j) (sweepDegree (S i)) i
      (fun z => θ z i) (fun b : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C} => (-1 : ℤ) ^ b.1.1) hsum
      (fun b => k (e₀ b)) (fun b => (r b).map k.continuous)
      (fun b => pushChain (subtypeInclusion F.toLink.complement) 1
        (SingularSimplex.toChain (Hurewicz.pathSimplex (r b)))) fun b => ?_)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [c, dif_pos b.2, Pi.sub_apply]
    · rw [hlink]
      exact hθ (r b) i (hy₀ i) (heA i b) (havoid i b)

end SpatialFramedLink

end Canon

end
