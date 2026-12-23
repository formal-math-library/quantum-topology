/-
The pairing map of a representative edge.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.CellPairs
import Canon.Lemmas.Kleinian.Gluing.Pairing.Domain
import Canon.Lemmas.Kleinian.Gluing.Pairing.FlagComplex
import Canon.Lemmas.Kleinian.Gluing.Pairing.FlagOrientation
import Canon.Lemmas.Kleinian.Gluing.Pairing.FrameSymmetry
import Canon.Lemmas.Kleinian.Gluing.Pairing.Matching
import Canon.Lemmas.Manifold3.Pattern.Step.CellOrbits
import Canon.Lemmas.Manifold3.Pattern.Step.Centres
import Canon.Lemmas.Manifold3.Pattern.Step.FacesOrientation

/-!
# The pairing map of an edge

The bent surfaces of the two sides of a representative edge have one pattern and reversed
orientations, and with equivariant centres their subdivisions are matched.  Finitely many cells
up to the symmetries of the edge give one factor of comparison, so the discs of the edge and of its
partner are paired by an equivariant reversing quasiconformal map with such an inverse.

## Main results

* `Manifold3.Pattern.TreeOfPieces.Representatives.exists_pairing_map`: the pairing map.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open Set Hyperbolic Hyperbolic.UpperHalfSpace CoxeterExtension Kleinian.Gluing

noncomputable section

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  {𝒯 : TreeOfPieces G D σ V K N} (hD : IsInvariant G D)
  (R : ∀ x, Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))

namespace Representatives

variable {I J : Type} (r : 𝒯.Representatives I J) (j : J)

/-- A symmetry of an edge is conjugated by the crossing element to one of its partner. -/
theorem exists_conj_symmetry {γ : MulAction.stabilizer G (r.vert (r.piece j))}
    (hγ : (γ : G) • (r.edge j).2 = (r.edge j).2) :
    ∃ γ' : MulAction.stabilizer G (r.vert (r.piece (r.τ j))),
      (γ' : G) = (r.move j)⁻¹ * γ * r.move j ∧
        (γ' : G) • (r.edge (r.τ j)).2 = (r.edge (r.τ j)).2 := by
  have hx : ((r.move j)⁻¹ * (γ : G) * r.move j) • r.vert (r.piece (r.τ j)) =
      r.vert (r.piece (r.τ j)) := by
    rw [mul_smul, mul_smul, r.move_smul_vert, hγ, inv_smul_eq_iff, r.move_smul_vert]
  refine ⟨⟨_, hx⟩, rfl, ?_⟩
  show ((r.move j)⁻¹ * (γ : G) * r.move j) • _ = _
  rw [mul_smul, mul_smul, r.move_smul_snd, show (γ : G) • r.vert (r.piece j) = _ from γ.2,
    inv_smul_eq_iff, r.move_smul_snd]

/-- The transfer carries the symmetries of an edge to those of its partner. -/
theorem edgeTransfer_mem_edgeSymmetries (h : r.edgeStab R j)
    (hh : (h : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) ∈
      𝒯.edgeSymmetries (R (r.vert (r.piece j))) (r.edge j).2) :
    (r.edgeTransfer hD R j h : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) ∈
      𝒯.edgeSymmetries (R (r.vert (r.piece (r.τ j)))) (r.edge (r.τ j)).2 := by
  obtain ⟨γ, hγ, e⟩ := hh
  obtain ⟨γ', hγ', hfix⟩ := r.exists_conj_symmetry j (γ := γ) hγ
  rw [r.edgeTransfer_φ hD R j h γ γ' e hγ']
  exact ⟨γ', hfix, rfl⟩

open Classical in
/-- **The pairing map of an edge.** -/
theorem exists_pairing_map :
    ∃ f g : OnePoint ℂ → OnePoint ℂ,
      MapsTo f (r.discs R j) (r.discs R (r.τ j)) ∧ MapsTo g (r.discs R (r.τ j)) (r.discs R j) ∧
      InvOn g f (r.discs R j) (r.discs R (r.τ j)) ∧
      (ContinuousOn f (r.discs R j) ∧ IsReversingQuasiconformalOn f (r.discs R j)) ∧
      (ContinuousOn g (r.discs R (r.τ j)) ∧ IsReversingQuasiconformalOn g (r.discs R (r.τ j))) ∧
      ∀ (h : r.edgeStab R j), ∀ x ∈ r.discs R j,
        f (sphereMap (h : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) x) =
          sphereMap (r.edgeTransfer hD R j h :
            Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (f x) := by
  set x := r.vert (r.piece j)
  set y := (r.edge j).2
  set x' := r.vert (r.piece (r.τ j))
  set y' := (r.edge (r.τ j)).2
  obtain ⟨C, hC, hCnull, hCframe⟩ := 𝒯.exists_centres x (R x)
  obtain ⟨C', hC', hCnull', hCframe'⟩ := 𝒯.exists_centres x' (R x')
  have hA := 𝒯.isForgottenClass_edgeFaces (R x) y
  have hA' := 𝒯.isForgottenClass_edgeFaces (R x') y'
  have hmem : ∀ i, (r.facesEquiv R j i).1 ∈ 𝒯.edgeFaces x' y' ↔ i.1 ∈ 𝒯.edgeFaces x y :=
    fun i => facesEquiv_mem_edgeFaces_iff R (r.adj_vert j) (r.adj_vert (r.τ j))
      (r.move_smul_vert j) (r.move_smul_snd j) i
  set P := (R x).walls.restrict (classPlanes R x y)
  set P' := ((R x').walls.restrict (classPlanes R x' y')).comap (r.facesEquiv R j)
    (r.facesEquiv R j).injective
  set A : Set (classPlanes R x y) := Subtype.val ⁻¹' 𝒯.edgeFaces x y
  set c₁ : classPlanes R x y → Fin 4 → ℝ := fun i => C i.1
  set c₂ : classPlanes R x y → Fin 4 → ℝ := fun i => C' (r.facesEquiv R j i).1
  have hF : Pairing.IsMatchedFrames P P' A c₁ c₂ :=
    r.isMatchedFrames R j (hCframe y) (hCframe' y')
      (fun a ha => hCnull a (hA.notMem a ha)) fun a ha => hCnull' a (hA'.notMem a ha)
  have hL := hF.left.isComplex_flagCells
  have hR := hF.right.isComplex_flagCells
  have hm := hF.isMatched_midCells hL hR (hF.left.isComplex_midCells hL)
    (hF.right.isComplex_midCells hR)
  have hcells := hF.cells_eq.2
  obtain ⟨u, v, w, hu, huv, hvw, hwu⟩ := exists_triangle_classPlanes R (r.adj_vert j)
  -- the symmetries of the edge
  have hsym : ∀ γ : MulAction.stabilizer G x, (γ : G) • y = y →
      ∀ τ : classPlanes R x y ≃ classPlanes R x y, (∀ i, (τ i).1 = γ • i.1) →
      ∀ γ' : MulAction.stabilizer G x', (γ' : G) = (r.move j)⁻¹ * γ * r.move j →
      Pairing.IsComplexSymmetry P A (Pairing.midCells P A) (Pairing.midPos P c₁) ((R x).φ γ) τ
          (Equiv.finsetCongr (Equiv.sumCongr τ τ.finsetCongr)) ∧
        Pairing.IsComplexSymmetry P' A (Pairing.midCells P A) (Pairing.midPos P' c₂) ((R x').φ γ')
          τ (Equiv.finsetCongr (Equiv.sumCongr τ τ.finsetCongr)) := by
    intro γ hγ τ hτ γ' hγ'
    have hτA : ∀ i, τ i ∈ A ↔ i ∈ A := fun i => by
      show (τ i).1 ∈ 𝒯.edgeFaces x y ↔ _
      rw [hτ]
      exact 𝒯.smul_mem_edgeFaces_iff hγ i.1
    have he : ∀ i, (r.facesEquiv R j (τ i)).1 = γ' • (r.facesEquiv R j i).1 := fun i =>
      facesEquiv_smul R (r.adj_vert j) (r.adj_vert (r.τ j)) (r.move_smul_vert j)
        (r.move_smul_snd j) hγ hγ' i (τ i) (hτ i)
    refine ⟨Pairing.isComplexSymmetry_midCells (fun i p => ?_) hτA fun n _ => ?_, ?_⟩
    · show ((R x).wall (τ i).1).value _ = ((R x).wall i.1).value p
      rw [hτ]
      exact (R x).value_smul γ i.1 p
    · show C (τ n).1 = _
      rw [hτ]
      exact hC γ n.1
    rw [hcells]
    refine Pairing.isComplexSymmetry_midCells (fun i p => ?_) hτA fun n _ => ?_
    · show ((R x').wall (r.facesEquiv R j (τ i)).1).value _ =
        ((R x').wall (r.facesEquiv R j i).1).value p
      rw [he]
      exact (R x').value_smul γ' _ p
    · show C' (r.facesEquiv R j (τ n)).1 = _
      rw [he]
      exact hC' γ' _
  -- one factor of comparison
  obtain ⟨Q, hQ, hQfin, hQrep⟩ := 𝒯.exists_finite_midCells_edgeFaces (R x) y
  obtain ⟨L, hLQ⟩ : ∃ L, ∀ q ∈ Q, Pairing.Comparable L
      (Pairing.cellForm (Pairing.midPos P c₁)) (Pairing.cellForm (Pairing.midPos P' c₂))
      (Pairing.coords {q}) := by
    refine (hQfin.eventually_all.2 fun q hq => ?_ : ∀ᶠ L in Filter.atTop, ∀ q ∈ Q, _).exists
    obtain ⟨Lq, hLq⟩ := hF.exists_comparable_midCell hm (hQ hq)
    exact (Filter.eventually_ge_atTop Lq).mono fun L hL => hLq.mono hL
  have hcomp : ∀ c ∈ Pairing.midCells P A, Pairing.Comparable L
      (Pairing.cellForm (Pairing.midPos P c₁)) (Pairing.cellForm (Pairing.midPos P' c₂))
      (Pairing.coords {c}) := by
    intro c hc
    obtain ⟨γ, hγ, τ, hτ, hcQ⟩ := hQrep c hc
    obtain ⟨γ', hγ', -⟩ := r.exists_conj_symmetry j (γ := γ) hγ
    obtain ⟨h₁, h₂⟩ := hsym γ hγ τ hτ γ' hγ'
    set T := Equiv.finsetCongr (Equiv.sumCongr τ τ.finsetCongr)
    have hback : ∀ {Q' : RightAngledWalls (classPlanes R x y)}
        {p : Finset (classPlanes R x y ⊕ Finset (classPlanes R x y)) → Fin 4 → ℝ}
        {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace},
        Pairing.IsComplexSymmetry Q' A (Pairing.midCells P A) p g τ T →
        ∀ v ∈ c.map T.toEmbedding, p (T.symm v) =
          ((lorentzMap g).symm : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (p v) := by
      intro Q' p g hg v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
      simp [hg.pos_eq c hc u hu]
    have hiso : ∀ g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace, ∀ a b : Fin 4 → ℝ,
        lorentz (((lorentzMap g).symm : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) a)
          (((lorentzMap g).symm : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) b) = lorentz a b := fun g a b => by
      conv_rhs => rw [← (lorentzMap g).apply_symm_apply a, ← (lorentzMap g).apply_symm_apply b,
        lorentz_lorentzMap]
      rfl
    have h := Pairing.comparable_map (hLQ _ hcQ) T.symm (hiso ((R x).φ γ)) (hiso ((R x').φ γ'))
      (hback h₁) (hback h₂)
    rwa [Finset.map_map, show T.toEmbedding.trans T.symm.toEmbedding =
      Function.Embedding.refl _ from Function.Embedding.ext T.symm_apply_apply,
      Finset.map_refl] at h
  -- the maps
  refine Pairing.exists_pairing hA (R x).walls_isLocallyFinite (R x).walls_isPermutedBy
    (𝒯.isPermutedBy_keptFaces _) hA' (R x').walls_isLocallyFinite (R x').walls_isPermutedBy
    (𝒯.isPermutedBy_keptFaces _) (r.edgeTransfer hD R j)
    (r.edgeTransfer_mem_orientationPreserving_iff hD R j) (fun h => ⟨fun hh => ?_,
      r.edgeTransfer_mem_edgeSymmetries hD R j h⟩) (r.facesEquiv R j) hmem
    (fun h i hi hh => ?_) hm hF.left.isPosed_midCells (hcells ▸ hF.right.isPosed_midCells) hcomp
    (fun k hk hY M hMA hM hMY => hF.exists_isPair_midCells
      (fun n s t hf c hc => hF.isReversedPair_midPos (r.vol4_mul_neg R j)
        (fun a ha b hb => reflTransGen_classPlanes R ha hb) hu huv hvw hwu hf hc)
      hk hY M hMA hM hMY) fun h hh => ?_
  · have := r.edgeTransfer_mem_edgeSymmetries hD R _ _ hh
    rw [r.edgeTransfer_edgeTransfer hD R j h, r.τ_τ] at this
    exact this
  · obtain ⟨k, hk⟩ := (i.2.resolve_left hi).1
    exact r.edgeTransfer_refl_facesEquiv R hD j h i hk hh.symm
  · obtain ⟨γ, hγ, hφ⟩ := hh
    obtain ⟨γ', hγ', -⟩ := r.exists_conj_symmetry j (γ := γ) hγ
    let τ : classPlanes R x y ≃ classPlanes R x y := (MulAction.toPerm γ).subtypeEquiv fun a =>
      (𝒯.smul_mem_union_orthogonalPlanes (R x) hγ a).symm
    rw [← hφ, r.edgeTransfer_φ hD R j h γ γ' hφ hγ']
    exact ⟨τ, _, hsym γ hγ τ (fun i => rfl) γ' hγ'⟩

end Representatives

end Manifold3.Pattern.TreeOfPieces

end
