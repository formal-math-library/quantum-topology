/-
Markings of Heegaard splittings in which the second handlebody is standard.
-/
import Canon.Gauge.AsymptoticExpansion.Proofs.Semiclassical.StateSpace.ModelMarking
import Canon.Lemmas.Links2.Proofs.StandardSurface.HoledDisc
import Canon.Lemmas.Walker.Assembly.HasWords
import Canon.Lemmas.Walker.Assembly.Slopes
import Canon.Lemmas.Walker.Assembly.SurfaceGenerates
import Canon.Lemmas.Walker.Assembly.Words
import Canon.Lemmas.Walker.Proofs.Marking.Exists

/-!
# Markings with a standard second handlebody

Every Heegaard splitting of an oriented rational homology sphere has a marking in which the second
generators of the handles of the surface die in the second handlebody, and the first ones become
free generators there.

## Main results

* `ComparisonTheorems.Walker.exists_standardGenerators`
* `ComparisonTheorems.Walker.exists_hasWords`
-/

open Set Topology
open scoped Manifold ContDiff ComplexConjugate commutatorElement
open Casson.IsCassonOrientation
open Canon.SurfaceWord (orientableWord)
open FundamentalGroup (RepresentsLoop)

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ}

variable {X M : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace M] [T2Space M]
  {U V : Set X} {H₁ H₂ : Set M}

/-- The inclusion of the Heegaard surface in the first handlebody. -/
private abbrev inclFst (U V : Set X) : C(↥(U ∩ V), ↥U) :=
  ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩

/-- The inclusion of the Heegaard surface in the second handlebody. -/
private abbrev inclSnd (U V : Set X) : C(↥(U ∩ V), ↥V) :=
  ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩

/-- Standard generators of the group of a Heegaard surface of which the second ones die in the first
handlebody go to such generators for the second handlebody of another splitting. -/
theorem exists_standardGenerators_of (hU : Manifold3.IsHeegaardSplitting g U V)
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) {z₀ : ↥(U ∩ V)}
    {a b : Fin g → FundamentalGroup ↥(U ∩ V) z₀}
    (hab : Canon.CharacterVariety.IsStandardSurfaceGenerators a b)
    (e₀ : FreeGroup (Fin g) ≃* FundamentalGroup ↥U (inclFst U V z₀))
    (h : ∀ i, FundamentalGroup.map (inclFst U V) z₀ (a i) = e₀ (FreeGroup.of i) ∧
      FundamentalGroup.map (inclFst U V) z₀ (b i) = 1) :
    ∃ (z : ↥(H₁ ∩ H₂)) (a b : Fin g → FundamentalGroup ↥(H₁ ∩ H₂) z)
      (e : FreeGroup (Fin g) ≃* FundamentalGroup ↥H₂ (inclSnd H₁ H₂ z)),
      Canon.CharacterVariety.IsStandardSurfaceGenerators a b ∧ ∀ i,
        FundamentalGroup.map (inclSnd H₁ H₂) z (a i) = e (FreeGroup.of i) ∧
        FundamentalGroup.map (inclSnd H₁ H₂) z (b i) = 1 := by
  obtain ⟨e₁, he₁⟩ := hU.exists_homeomorph_fst
  obtain ⟨e₂, he₂⟩ := hs.exists_homeomorph_snd
  let E := e₁.trans e₂.symm
  have hE : ∀ x, (E x : M) ∈ H₁ ↔ (x : X) ∈ V := fun x => by
    rw [he₁, he₂]
    simp [E]
  let Es : ↥(U ∩ V) ≃ₜ ↥(H₁ ∩ H₂) :=
    { toFun := fun x => ⟨E ⟨x, x.2.1⟩, (hE _).2 x.2.2, (E _).2⟩
      invFun := fun y => ⟨E.symm ⟨y, y.2.2⟩, (E.symm _).2, (hE _).1 (by simpa using y.2.1)⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hmap : ∀ u, FundamentalGroup.map (inclSnd H₁ H₂) (Es z₀)
      (FundamentalGroup.map (Es : C(↥(U ∩ V), ↥(H₁ ∩ H₂))) z₀ u) =
        FundamentalGroup.map (E : C(↥U, ↥H₂)) (inclFst U V z₀)
          (FundamentalGroup.map (inclFst U V) z₀ u) := fun u => by
    induction u using Path.Homotopic.Quotient.ind with | mk γ => rfl
  refine ⟨Es z₀, _, _, e₀.trans (MulEquiv.ofBijective (FundamentalGroup.map (E : C(↥U, ↥H₂)) _)
    (FundamentalGroup.map_homeomorph_bijective E _)),
    hab.map (FundamentalGroup.map_homeomorph_bijective Es z₀), fun i => ⟨?_, ?_⟩⟩
  · exact (hmap _).trans (congrArg _ (h i).1)
  · exact (hmap _).trans ((congrArg _ (h i).2).trans (map_one _))

/-- The group of the Heegaard surface has standard generators of which the second ones die in the
second handlebody, while the first ones become free generators there. -/
theorem exists_standardGenerators (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) :
    ∃ (z : ↥(H₁ ∩ H₂)) (a b : Fin g → FundamentalGroup ↥(H₁ ∩ H₂) z)
      (e : FreeGroup (Fin g) ≃* FundamentalGroup ↥H₂ (inclSnd H₁ H₂ z)),
      Canon.CharacterVariety.IsStandardSurfaceGenerators a b ∧ ∀ i,
        FundamentalGroup.map (inclSnd H₁ H₂) z (a i) = e (FreeGroup.of i) ∧
        FundamentalGroup.map (inclSnd H₁ H₂) z (b i) = 1 := by
  obtain ⟨s⟩ := Canon.exists_layeredSetting g
  obtain ⟨m, hm⟩ := ConjectureProofs.Semiclassical.exists_isSphereMarking s
  exact exists_standardGenerators_of (Bridge.isHeegaardSplitting_iff_other.2 m.splitting) hs
    m.generators m.freeLeft fun i => ⟨(MulEquiv.symm_apply_eq _).1 (hm i).1,
      ((MulEquiv.symm_apply_eq _).1 (hm i).2.1).trans (map_one _)⟩

/-- An automorphism of the free group that takes the word of the surface to its inverse, and the
second generators of the handles to their inverses, in the opposite order. -/
theorem exists_reversal (g : ℕ) :
    ∃ τ : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2),
      τ (orientableWord g) = (orientableWord g)⁻¹ ∧ ∀ i : Fin g,
        τ (FreeGroup.of (i, 0)) = FreeGroup.of (i.rev, 1) * FreeGroup.of (i.rev, 0) *
          (FreeGroup.of (i.rev, 1))⁻¹ ∧
        τ (FreeGroup.of (i, 1)) = (FreeGroup.of (i.rev, 1))⁻¹ := by
  let f : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2) := FreeGroup.lift fun j =>
    ![FreeGroup.of (j.1.rev, 1) * FreeGroup.of (j.1.rev, 0) * (FreeGroup.of (j.1.rev, 1))⁻¹,
      (FreeGroup.of (j.1.rev, 1))⁻¹] j.2
  have hf : f.comp f = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun ⟨i, k⟩ => by
    fin_cases k <;> simp [f, mul_assoc]
  refine ⟨MonoidHom.toMulEquiv f f hf hf, ?_, fun i => ⟨?_, ?_⟩⟩
  · show f _ = _
    rw [orientableWord, map_list_prod, List.map_ofFn, List.prod_inv_reverse, List.map_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    have hr : ((⟨i, by simpa using h₁⟩ : Fin g).rev : Fin g) =
        ⟨g - 1 - i, by simp at h₁; omega⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
    simp [f, commutatorElement_def, hr, mul_assoc]
  · show f (FreeGroup.of (i, 0)) = _
    simp [f]
  · show f (FreeGroup.of (i, 1)) = _
    simp [f]

section Oriented

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {H₁ H₂ : Set M} {x₀ : M}

/-- Standard generators of the group of the Heegaard surface lift to free generators of the group of
the punctured surface in which the boundary circle is the word of the surface, perhaps after a
change by an automorphism that inverts this word. -/
theorem hasBoundaryBasis_or [ConnectedSpace M] (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (o : Manifold.Orientation (𝓡 3) M) (hg : 0 < g) {z : ↥(H₁ ∩ H₂)}
    {a b : Fin g → FundamentalGroup ↥(H₁ ∩ H₂) z}
    (hab : Canon.CharacterVariety.IsStandardSurfaceGenerators a b)
    {τ : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2)}
    (hτ : τ (orientableWord g) = (orientableWord g)⁻¹) :
    (Bridge.HasBoundaryBasis o H₁ H₂ fun j : Fin g × Fin 2 => ![a j.1, b j.1] j.2) ∨
      Bridge.HasBoundaryBasis o H₁ H₂ fun j : Fin g × Fin 2 =>
        FreeGroup.lift (fun j => ![a j.1, b j.1] j.2) (τ (FreeGroup.of j)) := by
  have hs' := Bridge.isHeegaardSplitting_iff_other.1 hs
  have : ConnectedSpace ↥(H₁ ∩ H₂) := isConnected_iff_connectedSpace.1 hs'.isConnected_inter
  obtain ⟨y, f, hf, h0, x, θ, c, hR, hgen⟩ := Bridge.exists_puncturedBasis
    (Canon.CassonHeegaard.isClosedTopologicalManifold_inter o.toOther hs')
    (Canon.CassonHeegaard.isOrientableManifold_inter o.toOther hs') hg hab
  obtain ⟨φ, h, hφ0⟩ := Canon.CassonHeegaard.exists_isSideChart o.toOther hs' y.2
  have hy : h.plane 0 = y := Subtype.ext ((Bridge.coe_plane_zero h).trans hφ0)
  have hb : Bridge.boundaryPlane h 0 = y := by simpa [Bridge.boundaryPlane] using hy
  subst hb
  rcases Canon.SurfaceOrientation.isPositiveAt_or_conj
    (Canon.CassonHeegaard.sideOrientation o.toOther hs') hf with hp | hp
  · refine .inr ⟨φ, h, x, τ.trans θ, c, ?_, fun j => ?_⟩
    · refine (Bridge.representsLoop_boundaryPlane_iff h hy rfl).2 ?_
      rw [MulEquiv.trans_apply, hτ, map_inv, inv_inv]
      exact hR.of_homotopic (Bridge.homotopic_planeCircle_of_isPositiveAt h.isOpenEmbedding_plane
        hf hy h0 (h.isPositiveAt_plane hs' 0) (hp 0))
    · refine DFunLike.congr_fun (FreeGroup.ext_hom ((FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(({Bridge.boundaryPlane h 0}ᶜ : Set _), _))
        x).comp θ.toMonoidHom)
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath c).toMonoidHom.comp
          (FreeGroup.lift fun j : Fin g × Fin 2 => ![a j.1, b j.1] j.2)) fun j => ?_)
        (τ (FreeGroup.of j))
      exact (hgen j).trans (congrArg _ FreeGroup.lift_apply_of.symm)
  · refine .inl ⟨φ, h, x, θ, c, ?_, hgen⟩
    have hf' : IsOpenEmbedding (f ∘ conj) :=
      hf.comp Complex.conjLIE.toHomeomorph.isOpenEmbedding
    refine (Bridge.representsLoop_boundaryPlane_iff h hy rfl).2 ?_
    exact (hR.inv fun z => Bridge.planeCircle_conj hf hf' h0 z).of_homotopic
      (Bridge.homotopic_planeCircle_of_isPositiveAt h.isOpenEmbedding_plane hf' hy _
        (h.isPositiveAt_plane hs' 0) (hp 0))

/-- Every Heegaard splitting of an oriented rational homology sphere has a marking in which the
second generators of the handles of the surface die in the second handlebody and the first ones are
the free generators there. -/
theorem exists_isMarking_standard (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (o : Manifold.Orientation (𝓡 3) M)
    (hx₀ : x₀ ∈ H₁ ∩ H₂) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ)
      (ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ)))
      (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩))
      (x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩))
      (x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)),
      IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂ ∧ ∀ i,
        FundamentalGroup.map ⟨Set.inclusion fun _ hy => hy.1.2,
          continuous_inclusion fun _ hy => hy.1.2⟩ ⟨x₀, hψ⟩ (evenTerms c i) = x₂ i ∧
        FundamentalGroup.map ⟨Set.inclusion fun _ hy => hy.1.2,
          continuous_inclusion fun _ hy => hy.1.2⟩ ⟨x₀, hψ⟩ (oddTerms c i) = 1 := by
  rcases g.eq_zero_or_pos with rfl | hg
  · obtain ⟨ψ, hψ, ℓ, c, x₁, x₂, hm⟩ := exists_isMarking hM hs o hx₀
    exact ⟨ψ, hψ, ℓ, c, x₁, x₂, hm, fun i => i.elim0⟩
  have := hs.connectedSpace
  have hs' := Bridge.isHeegaardSplitting_iff_other.1 hs
  obtain ⟨z, v, e, hv, he⟩ : ∃ (z : ↥(H₁ ∩ H₂)) (v : Fin g × Fin 2 → FundamentalGroup _ z)
      (e : FreeGroup (Fin g) ≃* FundamentalGroup ↥H₂ (inclSnd H₁ H₂ z)),
      Bridge.HasBoundaryBasis o H₁ H₂ v ∧ ∀ i,
        FundamentalGroup.map (inclSnd H₁ H₂) z (v (i, 0)) = e (FreeGroup.of i) ∧
        FundamentalGroup.map (inclSnd H₁ H₂) z (v (i, 1)) = 1 := by
    obtain ⟨z, a, b, e, hab, he⟩ := exists_standardGenerators hs
    obtain ⟨τ, hτ, hτ'⟩ := exists_reversal g
    rcases hasBoundaryBasis_or hs o hg hab hτ with h | h
    · exact ⟨z, _, e, h, he⟩
    · refine ⟨z, _, (FreeGroup.freeGroupCongr Fin.revPerm).trans e, h, fun i => ⟨?_, ?_⟩⟩
      · simp only [hτ', map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
          Matrix.cons_val_one, he, inv_one, mul_one, one_mul, MulEquiv.trans_apply,
          FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, Fin.revPerm_apply]
      · simp only [hτ', map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
          Matrix.cons_val_one, he, inv_one]
  obtain ⟨ψ, hψ, ℓ, θ, C, hd, hℓ, hR, hgen⟩ := hv.exists_puncturedSurface hs' x₀ hx₀
  obtain ⟨-, -, -, -, hsurj, -⟩ := Casson.exists_freeGroupBasis_puncturedSurface hs hg hd hψ
  obtain ⟨e₁⟩ := hs'.isHandlebody_left.nonempty_mulEquiv_freeGroup (⟨x₀, hx₀.1⟩ : ↥H₁)
  let T := FundamentalGroup.fundamentalGroupMulEquivOfPath (C.map (inclSnd H₁ H₂).continuous)
  let x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) := ⟨(e.trans T).symm⟩
  have hx₂ : ∀ i, x₂ i = T (e (FreeGroup.of i)) := fun i => rfl
  let J : C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂)) :=
    ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩
  have hJ : ∀ u j, FundamentalGroup.map J ⟨x₀, hψ⟩ u =
      FundamentalGroup.fundamentalGroupMulEquivOfPath C (v j) →
      FundamentalGroup.map (⟨Set.inclusion fun _ hy => hy.1.2,
        continuous_inclusion fun _ hy => hy.1.2⟩ : C(↥(puncturedSurface H₁ H₂ ψ), ↥H₂)) ⟨x₀, hψ⟩ u =
        T (FundamentalGroup.map (inclSnd H₁ H₂) z (v j)) := fun u j h =>
    (FundamentalGroup.map_comp_apply (inclSnd H₁ H₂) J _ u).trans ((congrArg _ h).trans
      (FundamentalGroup.map_fundamentalGroupMulEquivOfPath _ C _))
  let i₁ : C(↥(H₁ ∩ H₂), ↥H₁) :=
    ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩
  obtain ⟨x₁, hpos⟩ := Casson.exists_isPositiveBasis hg (Bridge.pairBasis θ) ⟨e₁.symm⟩ x₂
    (FundamentalGroup.map
      (⟨Set.inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ :
        C(↥(puncturedSurface H₁ H₂ ψ), ↥H₁)) ⟨x₀, hψ⟩)
    (FundamentalGroup.map
      (⟨Set.inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ :
        C(↥(puncturedSurface H₁ H₂ ψ), ↥H₂)) ⟨x₀, hψ⟩) fun f₁ f₂ hf => by
      refine eq_one_of_comp_eq hM hs hx₀ f₁ f₂ (MonoidHom.ext fun α => ?_)
      obtain ⟨β, rfl⟩ := hsurj α
      refine ((congrArg f₁ ?_).trans (DFunLike.congr_fun hf β)).trans (congrArg f₂ ?_)
      · exact (FundamentalGroup.map_comp_apply i₁ J ⟨x₀, hψ⟩ β).symm
      · exact FundamentalGroup.map_comp_apply (inclSnd H₁ H₂) J ⟨x₀, hψ⟩ β
  refine ⟨ψ, hψ, ℓ, Bridge.pairBasis θ, x₁, x₂, ⟨hd, hℓ, ?_, hpos⟩, fun i => ⟨?_, ?_⟩⟩
  · rw [fromPath_symm_polygonLoop, Bridge.commutatorWord_pairBasis]
    exact hR
  · rw [evenTerms, Bridge.pairBasis_apply, Bridge.pairIdx_even]
    exact (hJ _ _ (hgen _)).trans (congrArg T (he i).1)
  · rw [oddTerms, Bridge.pairBasis_apply, Bridge.pairIdx_odd]
    exact (hJ _ _ (hgen _)).trans ((congrArg T (he i).2).trans (map_one T))

/-- **A marking in which the second handlebody is standard.**  Every Heegaard splitting of an
oriented rational homology sphere has words of which those of the second handlebody are
`a_i ↦ x_i`, `b_i ↦ 1`. -/
theorem exists_hasWords (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (o : Manifold.Orientation (𝓡 3) M) :
    ∃ W : WordPair g, HasWords o H₁ H₂ W.u (slopeWord fun _ => (1, 0)) := by
  obtain ⟨x₀, hx₀⟩ := hs.inter_nonempty
  obtain ⟨ψ, hψ, ℓ, c, x₁, x₂, hm, hc⟩ := exists_isMarking_standard hM hs o hx₀
  obtain ⟨W, hu, -⟩ := exists_wordPair (Bridge.isStandardGenerators_of_isMarking hs hm)
    (surjective_map_inter_left hs ⟨x₀, hx₀⟩) (surjective_map_inter_right hs ⟨x₀, hx₀⟩) x₁ x₂
  refine ⟨W, x₀, hx₀, ψ, hψ, ℓ, c, x₁, x₂, hm, fun k => ?_, fun k => ?_⟩
  · exact (congrArg x₁.repr (FundamentalGroup.map_comp_apply
      ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩
      ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ _ _)).trans (hu k)
  · obtain ⟨⟨i, e⟩, rfl⟩ := (Casson.pairPlace g).surjective k
    have h := hc i
    rw [Casson.evenTerms_eq, Casson.oddTerms_eq] at h
    fin_cases e
    · exact (congrArg x₂.repr h.1).trans (by simp [slopeWord])
    · exact (congrArg x₂.repr h.2).trans (by simp [slopeWord])

end Oriented

end ComparisonTheorems.Walker
