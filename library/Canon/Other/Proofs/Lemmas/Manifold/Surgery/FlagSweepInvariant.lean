import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreShiftInvariant
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ChainSimplices

/-!
# The invariants of a shifted singular field as sums over flags

Read in space, the collar shift of the singular field of a triangulation and its turn have a
difference of invariants made of the sweeps of the segments from the faces to the flags, when the
collar shifts of the two fields of the subdivision along flags have equal degrees on the spanning
chains.

## Main results

* `Canon.SmoothTriangulation.IsShiftRegions.fieldInvariant_sub_turned_eq_flagSweep`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.SmoothTriangulation.IsShiftRegions

open FieldDegree Link

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  [Nonempty M] [T2Space M]
  {T T' : SmoothTriangulation 3 M} {C : Finset (Fin T.numVertices)}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)}
  {A B : Finset (Fin T.numVertices) → Set M} {θ : ℝ} {χ : C(M, ℝ)} {ε : ℝ}
  {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}

open Classical in
/-- With minus the linking values of segments in simplices as the sweeps of the spanning chains,
the difference of the two invariants is the exponent of the flags less twice the sweep of the arcs
to the faces. -/
theorem fieldInvariant_sub_turned_eq_flagSweep (hR : T.IsShiftRegions T' C F A B θ χ ε)
    (hτ : L.IsOpenTubeFamily τ) (hs : ∀ i, tubeSign (τ i) ≠ 0) {f : (EuclideanSpace ℝ (Fin 3)) → M}
    {D : Finset (Fin T'.numVertices)} (hD : D = Finset.univ.filter fun v => ¬F v ⊆ C)
    (hf : ∀ x ∈ L.complement, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (hinj : InjOn f L.complement) {q₀ : M}
    (hq₀ : ∀ s ∈ T.complex.faces, ¬s ⊆ C → q₀ ∉ A s ∪ B s)
    (hcore : f '' L.complement = {q | 0 < T'.offWeight D q} \ {q₀})
    {e : ℝ} (he : 0 < e) (he4 : 4 * e < ε) {b R : ∀ q : M, TangentSpace (𝓡 3) q}
    (hb : ContinuousOn (fun q => (⟨q, b q⟩ : TangentBundle (𝓡 3) M))
      {q | 0 < T'.offWeight D q})
    (hR' : ContinuousOn (fun q => (⟨q, R q⟩ : TangentBundle (𝓡 3) M))
      {q | 0 < T'.offWeight D q})
    (hbR : ∀ q, 0 < T'.offWeight D q → T'.offWeight D q < 4 * e → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • b q + s • R q ≠ 0 ∧ (1 - s) • R q + s • T'.pushField (scaleOff D) q ≠ 0)
    (hcollar : ∀ x ∈ thinCollar τ (3 / 4), T'.offWeight D (f x) ≤ e)
    (hcol : EqOn (pullVector f b) (collarField τ) (thinCollar τ (3 / 4)))
    {S cb : Fin L.numComponents → singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    {AS : Fin L.numComponents → Set (EuclideanSpace ℝ (Fin 3))}
    (hAS : ∀ i, AS i ⊆ L.complement \ {x | f x ∈ T'.barycentres})
    (hS : ∀ i, S i ∈ chainsWithin (AS i) 2)
    (hSK : ∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S i) ∈ chainsWithin
        (thinCollar τ (1 / 4)) 1)
    (hcb : ∀ i, cb i ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hcbS : ∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (cb i) =
      fieldPush (collarField τ) 1 (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S i)))
    (hdeg : ∀ i, sphereDegree
        (fieldPush (pullVector f (T'.coreShift D e b R T'.stiefelField)) 2 (S i) - cb i) =
      sphereDegree (fieldPush (FieldDegree.turnedField (pullVector f (T'.coreShift D e b R fun q =>
          -T.mixField T' (fun v => simplexBarycentre (F v)) (-1) (χ q) q))
        (collarRadial τ) (turnWeight τ)) 2 (S i) - cb i))
    {W : M → M → Fin L.numComponents → ℤ}
    (hW : ∀ s ∈ T.complex.faces, ∀ {z w : ↥L.complement} (p : Path z w),
      (∀ l, f (p l) ∈ T.simplex s) → ∀ i, (z : (EuclideanSpace ℝ (Fin 3))) ∉ AS i →
          (w : (EuclideanSpace ℝ (Fin 3))) ∉ AS i →
        (∀ l, (p l : (EuclideanSpace ℝ (Fin 3))) ∉ thinCollar τ (1 / 4)) →
          sweepDegree (S i) (pushChain (subtypeInclusion L.complement) 1
            (SingularSimplex.toChain (Hurewicz.pathSimplex p))) = W (f z) (f w) i)
    {dE : {s // s ∈ T.complex.faces} → {s // s ∈ T.complex.faces} → ℤ}
    {oE : {s // s ∈ T.complex.faces} → ℤ}
    (hE : IsExactAbove (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
      (fun s => s.1.card - 1) 3 dE oE)
    {y₀ : ↥L.complement}
    [Fintype {s : {s // s ∈ T.complex.faces} // ¬s.1 ⊆ C}]
    (hsum : ∑ s : {s : {s // s ∈ T.complex.faces} // ¬s.1 ⊆ C}, (-1 : ℤ) ^ (s.1.1.card - 1) = 0)
    (e₀ : {s : {s // s ∈ T.complex.faces} // ¬s.1 ⊆ C} → ↥L.complement)
    (hend : ∀ s, f (e₀ s) = T.extend (simplexBarycentre s.1.1))
    (r : ∀ s, Path y₀ (e₀ s)) (hr : ∀ s l, (r s l : (EuclideanSpace ℝ (Fin 3))) ∉ thinCollar τ
        (1 / 4))
    (i : Fin L.numComponents) :
    let ξ : singularChains (EuclideanSpace ℝ (Fin 3)) 1 := ∑ s, (-1 : ℤ) ^ (s.1.1.card - 1) •
      pushChain (subtypeInclusion L.complement) 1
        (SingularSimplex.toChain (Hurewicz.pathSimplex (r s)))
    let bf : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
        (fun s => ¬s.1 ⊆ C) 3 → M := fun φ =>
      T'.extend (simplexBarycentre (EndingFlag.simplexOf F φ))
    fieldInvariant (pullVector f (T'.coreShift D e b R T.stiefelField)) (S i) (cb i) ξ -
        fieldInvariant (FieldDegree.turnedField
          (pullVector f (T'.coreShift D e b R T.stiefelField)) (collarRadial τ) (turnWeight τ))
          (S i) (cb i) (-ξ) =
      (-(∑ φ : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
            (fun s => ¬s.1 ⊆ C) 3,
          (-1 : ℤ) ^ φ.deg • W (T.extend (simplexBarycentre φ.last.1)) (bf φ)) +
        ∑ φ : {φ : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
            (fun s => ¬s.1 ⊆ C) 3 // ¬φ.first.1 ⊆ C},
          (-1 : ℤ) ^ φ.1.deg • W (T.extend (simplexBarycentre φ.1.first.1)) (bf φ.1)) i -
        2 * sweepDegree (S i) ξ := by
  intro ξ bf
  let pt : {s // s ∈ T.complex.faces} → (EuclideanSpace ℝ (Fin 3)) := fun s =>
    if hsC : ¬s.1 ⊆ C then (e₀ ⟨s, hsC⟩ : (EuclideanSpace ℝ (Fin 3))) else 0
  have hptC : ∀ s : {s : {s // s ∈ T.complex.faces} // ¬s.1 ⊆ C}, pt s.1 = e₀ s := fun s =>
    dif_pos s.2
  have hη : ξ ∈ chainsOf fun σ : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1 => ∀ t, σ t ∉
      thinCollar τ (1 / 4) := by
    refine sum_mem fun s _ => zsmul_mem ?_ _
    rw [pushChain_toChain]
    exact toChain_mem_chainsOf fun t => hr s _
  have hbd : ∀ {z w : ↥L.complement} (p : Path z w),
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 (pushChain (subtypeInclusion L.complement) 1
        (SingularSimplex.toChain (Hurewicz.pathSimplex p))) =
        pointChain (w : (EuclideanSpace ℝ (Fin 3))) - pointChain (z : (EuclideanSpace ℝ (Fin 3)))
            := fun {z w} p => by
    rw [pushChain_toChain, show (subtypeInclusion L.complement).comp (Hurewicz.pathSimplex p) =
      Canon.pathSimplex ((subtypeInclusion L.complement).comp p.toContinuousMap) from
        ContinuousMap.ext fun _ => rfl, singularBoundary_pathSimplex]
    simp [pointChain, subtypeInclusion]
  have hη₀ : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 ξ = ∑ s ∈ Finset.univ.filter
      (fun s : {s // s ∈ T.complex.faces} => ¬s.1 ⊆ C),
      (-1 : ℤ) ^ (s.1.card - 1) • pointChain (pt s) := by
    rw [Finset.sum_subtype (F := inferInstance) (p := fun s : {s // s ∈ T.complex.faces} =>
      ¬s.1 ⊆ C) _ (by simp) fun s => (-1 : ℤ) ^ (s.1.card - 1) • pointChain (pt s)]
    simp only [ξ, map_sum, map_zsmul, hbd, zsmul_sub, Finset.sum_sub_distrib, hptC]
    rw [sub_eq_self]
    exact (map_sum (zmultiplesHom _ (pointChain (y₀ : (EuclideanSpace ℝ (Fin 3))))) _ _).symm.trans
      (by simp [hsum])
  have hbar : ∀ s ∈ T.complex.faces, T.extend (simplexBarycentre s) ∈ T'.barycentres :=
      fun s hs => by
    obtain ⟨v, rfl⟩ := hR.linear.exists_vertex hs
    have h := T'.extend_simplexBarycentre_mem_barycentres (T'.complex.singleton_mem v)
    rw [extend_simplexBarycentre_eq hR.linear.exists_linear (T'.complex.singleton_mem v)] at h
    simpa [simplexBarycentre] using h
  have hbarT : T.barycentres ⊆ T'.barycentres := by
    rintro _ ⟨x, ⟨s, hs, hx⟩, rfl⟩
    rw [← T.extend_apply x, hx]
    exact hbar s hs
  have key := hR.fieldInvariant_coreShift_sub_eq_flagSweep
    (face := fun s : {s // s ∈ T.complex.faces} => s.1) (dim := fun s => s.1.card - 1)
    (Subset.antisymm (range_subset_iff.2 hR.linear.face_mem)
      fun s hs => hR.linear.exists_vertex hs)
    (fun σ hne hch => hR.linear.mem_faces_iff.2 ⟨hne, hch⟩) Subtype.val_injective
    (fun s => ⟨fun ⟨r, e'⟩ => e' ▸ r.2, fun h' => ⟨⟨s, h'⟩, rfl⟩⟩)
    (fun s => (Nat.succ_pred_eq_of_pos
      (Finset.card_pos.2 (T.complex.isRelLowerSet_faces s.2).1)).symm)
    hE hτ hs hD hf hinj hq₀ hcore he he4 hb hR' hbR hcollar hcol (pt := pt)
    (fun s hsC => by rw [hptC ⟨s, hsC⟩]; exact ⟨(e₀ _).2, hend _⟩) hη hη₀ (S := S) (cb := cb)
    (fun j => chainsWithin_mono
      (fun x hx => (⟨(hAS j hx).1, fun h' => (hAS j hx).2 (hbarT h'), (hAS j hx).2⟩ :
        x ∈ L.complement ∧ f x ∉ T.barycentres ∧ f x ∉ T'.barycentres)) (hS j))
    hSK hcb hcbS hdeg (W := W)
    (fun j s hsf hsC γ hAB ⟨t, ht, hγt⟩ h0 h1 => by
      have hmem : ∀ l, γ l ∈ L.complement := fun l => hAB.elim (fun h => (h l).1) fun h => (h l).1
      have hoff : ∀ l, ε ≤ T'.offWeight D (f (γ l)) := fun l => hD ▸ hAB.elim
        (fun h => hR.parts.le_offWeight s hsf hsC _ (h l).2)
        fun h => hR.hybridParts.le_offWeight s hsf hsC _ (h l).2
      let p : Path (⟨γ 0, hmem 0⟩ : ↥L.complement) ⟨γ 1, hmem 1⟩ :=
        ⟨⟨fun l => ⟨γ l, hmem l⟩, γ.continuous.subtype_mk _⟩, rfl, rfl⟩
      have e : pushChain (subtypeInclusion L.complement) 1
          (SingularSimplex.toChain (Hurewicz.pathSimplex p)) =
            (Canon.pathSimplex γ).toChain := by
        rw [pushChain_toChain]
        rfl
      rw [← e]
      refine hW t ht p hγt j (fun h => (hAS j h).2 ?_) (fun h => (hAS j h).2 h1) fun l h' => ?_
      · change f (γ 0) ∈ T'.barycentres
        exact h0 ▸ hbar s hsf
      · linarith [hoff l, hcollar (γ l) (thinCollar_mono (by norm_num) h')])
  dsimp only at key
  have h := congrFun key i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at h ⊢
  linarith

end Canon.SmoothTriangulation.IsShiftRegions

end
