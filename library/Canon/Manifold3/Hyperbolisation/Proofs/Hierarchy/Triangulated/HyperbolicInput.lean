/-
Lifted surfaces of a normal cut are hyperbolic.
-/
import Canon.Bridge.Proofs.Manifold3.CutSurfaceComplexity
import Canon.Bridge.Proofs.TorusTheorem.Homology.Deck
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Manifold3.Hierarchy.Proofs.WitnessInjective
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerStep

/-!
# Hyperbolicity of the surfaces of a tower

A connected surface meets every lift of each of its points in each of its lifted components, so a
rim that leaves the cusp part gives three points of the patterned part on every lifted surface.
Otherwise two loops of the surface without commuting powers give deck transformations without
commuting powers that keep a lifted surface, by injectivity.  A surface with boundary and group
not cyclic has two such loops, as its group is free of rank at least two.

## Main results

* `Manifold3.Hyperbolisation.exists_deck_of_loop`: loops in a set keep its lifted component.
* `Manifold3.Hyperbolisation.exists_hyperbolicPoints`: the input of a normal cut.
* `Manifold3.Hyperbolisation.exists_hyperbolicPoints_of_not_isCyclic`: it, from the group alone.
-/

noncomputable section

open Set Topology TopManifold Geometry Geometry.SimplicialComplex
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Pointwise

namespace Manifold3.Hyperbolisation

/-- A loop in a set at the image of a point is the class of a deck transformation that keeps the
component of the point over the set, and different classes have different deck transformations. -/
theorem exists_deck_of_loop {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X}
    [LocallyPathConnectedSpace W] (hp : Canon.IsUniversalCover p) {B : Set X} {e : W} (he : p e ∈ B)
    (g : FundamentalGroup B ⟨p e, he⟩) :
    ∃ δ : Canon.deckTransformations p,
      δ • connectedComponentIn (p ⁻¹' B) e = connectedComponentIn (p ⁻¹' B) e ∧
      TorusTheorem.deckLoopEquiv hp e δ =
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) ⟨p e, he⟩ g)⁻¹ := by
  induction g using Path.Homotopic.Quotient.ind with | mk γ => ?_
  have := hp.simplyConnectedSpace
  have cov := hp.isCoveringMap
  set η : Path (p e) (p e) := γ.map continuous_subtype_val
  set Γ := cov.liftPath η e η.source
  have hΓ : ∀ t, p (Γ t) = η t := fun t => congrFun (cov.liftPath_lifts ..) t
  obtain ⟨δ, hδ⟩ := Canon.exists_deckTransformation_apply_eq cov
    (show p (Γ 1) = p e from (hΓ 1).trans η.target)
  let Γ' : Path e (δ • e) := ⟨Γ, cov.liftPath_zero .., hδ.symm⟩
  refine ⟨δ, ?_, ?_⟩
  · have himg := δ.1.image_connectedComponentIn (show e ∈ p ⁻¹' B from he)
    have hpre : δ.1 '' (p ⁻¹' B) = p ⁻¹' B := by
      rw [δ.1.image_eq_preimage_symm]
      ext y
      simp only [mem_preimage]
      rw [← δ.2, δ.1.apply_symm_apply]
    rw [hpre] at himg
    have hsub : range Γ' ⊆ connectedComponentIn (p ⁻¹' B) e :=
      (isPreconnected_range Γ'.continuous).subset_connectedComponentIn ⟨0, Γ'.source⟩ (by
        rintro _ ⟨t, rfl⟩
        exact show p (Γ t) ∈ B from (hΓ t).symm ▸ (γ t).2)
    exact himg.trans (connectedComponentIn_eq (hsub ⟨1, Γ'.target⟩)).symm
  · rw [TorusTheorem.deckLoopEquiv_apply, Canon.IsUniversalCover.deckLoop, hp.pathClass_eq Γ']
    refine congrArg (fun r : FundamentalGroup X (p e) => r⁻¹) ?_
    rw [← Path.Homotopic.Quotient.mk_cast]
    exact congrArg qmk (Path.ext (funext hΓ))

variable {E : Type} [NormedAddCommGroup E] {A S C : Set E}

/-- **Lifted surfaces are hyperbolic.** If the rim of a connected surface leaves the cusp part, or
the group of the surface has two elements without commuting powers, then the surface has the
finitely many patterned points that a normal cut asks for. -/
theorem exists_hyperbolicPoints (hM : IsTopologicalManifold 3 A) (hSA : S ⊆ A)
    (hw : IsTopologicalHaken.IsWitness (Subtype.val ⁻¹' S : Set A)) (hconn : IsConnected S)
    (hC : IsClosed C)
    (h : ¬ S ∩ setBoundary A ⊆ C ∨ ∃ (x : (Subtype.val ⁻¹' S : Set A))
      (a b : FundamentalGroup _ x), ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → ¬ Commute (a ^ m) (b ^ n)) :
    ∃ V : Set E, V.Finite ∧ V ⊆ S ∩ outerBoundary A C ∧
      ∀ (W : Type) [TopologicalSpace W] (p : W → A), Canon.IsUniversalCover p →
        ∀ e : W, (p e : E) ∈ S →
          let Q := connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) e
          (∃ a b : Canon.deckTransformations p, a • Q = Q ∧ b • Q = Q ∧
            ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → ¬ Commute (a ^ m) (b ^ n)) ∨
          3 ≤ (Q ∩ p ⁻¹' (Subtype.val ⁻¹' V)).encard := by
  have hinj := NormalSurfaces.Haken.Hierarchy.isPi1Injective_of_isWitness hM hw
  set S₁ : Set A := Subtype.val ⁻¹' S
  have hS₁ : IsConnected S₁ := by
    obtain ⟨z, hz⟩ := hconn.nonempty
    refine ⟨⟨⟨z, hSA hz⟩, hz⟩, IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hSA]
    exact hconn.isPreconnected
  have hSm : IsTopologicalManifold 2 S₁ := hw.2.2.2.1
  have : ConnectedSpace S₁ := isConnected_iff_connectedSpace.1 hS₁
  have := hSm.toOther.locallyPathConnectedSpace
  have : PathConnectedSpace S₁ := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  rcases h with h | ⟨x, a, b, hab⟩
  · obtain ⟨z, hz, hzC⟩ := not_subset.1 h
    have hinf : ((S ∩ setBoundary A) \ C).Infinite := fun hfin => by
      have hcl : z ∈ closure (((S ∩ setBoundary A) \ C) \ {z}) := by
        refine closure_mono ?_ (hC.isOpen_compl.inter_closure
          ⟨hzC, mem_closure_rim_diff_finite hw.1 hz finite_empty⟩)
        rintro w ⟨hwC, hw, hwz⟩
        exact ⟨⟨hw, hwC⟩, fun h => hwz (.inr h)⟩
      exact (closure_minimal subset_rfl hfin.sdiff.isClosed hcl).2 rfl
    obtain ⟨V, hV, hVfin, hV3⟩ := hinf.exists_subset_ncard_eq 3
    refine ⟨V, hVfin, fun v hv => ⟨(hV hv).1.1, subset_closure ⟨(hV hv).1.2, (hV hv).2⟩⟩,
      fun W _ p hp e he => .inr ?_⟩
    have hsub : V ⊆ (fun w => (p w : E)) ''
        (connectedComponentIn (p ⁻¹' S₁) e ∩ p ⁻¹' (Subtype.val ⁻¹' V)) := fun v hv => by
      let γ := PathConnectedSpace.somePath (⟨p e, he⟩ : S₁) ⟨⟨v, hSA (hV hv).1.1⟩, (hV hv).1.1⟩
      set η : Path (p e) (⟨v, hSA (hV hv).1.1⟩ : A) := γ.map continuous_subtype_val
      set Γ := hp.isCoveringMap.liftPath η e η.source
      have hΓ : ∀ t, p (Γ t) = η t := fun t => congrFun (hp.isCoveringMap.liftPath_lifts ..) t
      have h1 : (p (Γ 1) : E) = v := congrArg Subtype.val ((hΓ 1).trans η.target)
      refine ⟨Γ 1, ⟨(isPreconnected_range Γ.continuous).subset_connectedComponentIn
        ⟨0, hp.isCoveringMap.liftPath_zero ..⟩ (by
          rintro _ ⟨t, rfl⟩
          exact show p (Γ t) ∈ S₁ from (hΓ t).symm ▸ (γ t).2) ⟨1, rfl⟩,
        show (p (Γ 1) : E) ∈ V from h1.symm ▸ hv⟩, h1⟩
    calc (3 : ℕ∞) = V.encard := by rw [← hVfin.cast_ncard_eq, hV3]; rfl
      _ ≤ _ := (encard_le_encard hsub).trans (encard_image_le _ _)
  · refine ⟨∅, finite_empty, empty_subset _, fun W _ p hp e he => .inl ?_⟩
    have := hM.toOther.locallyPathConnectedSpace
    have := hp.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace
    let φ := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
      (x₀ := x) (x₁ := (⟨p e, he⟩ : S₁))
    obtain ⟨α, hα, hαe⟩ := exists_deck_of_loop hp he (φ a)
    obtain ⟨β, hβ, hβe⟩ := exists_deck_of_loop hp he (φ b)
    refine ⟨α, β, hα, hβ, fun m n hm hn hcomm => hab m n hm hn ?_⟩
    have h1 := hcomm.map (TorusTheorem.deckLoopEquiv hp e).toMonoidHom
    simp only [MulEquiv.coe_toMonoidHom, map_pow, hαe, hβe, inv_pow] at h1
    rw [Commute.inv_inv_iff] at h1
    refine Commute.of_map (f := φ) φ.injective ?_
    rw [map_pow, map_pow]
    exact Commute.of_map (hinj ⟨p e, he⟩) (by simpa only [map_pow] using h1)

/-- A free group of rank at least two has two elements without commuting powers. -/
theorem exists_not_commute_freeGroup {n : ℕ} (hn : 2 ≤ n) :
    ∃ a b : FreeGroup (Fin n), ∀ i j : ℕ, i ≠ 0 → j ≠ 0 → ¬ Commute (a ^ i) (b ^ j) := by
  let U : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let L : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  have hU : ∀ i : ℕ, ((U ^ i : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![1, (i : ℤ); 0, 1] := fun i => by
    induction i with
    | zero => simp [Matrix.one_fin_two]
    | succ i ih => rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]; simp [U, add_comm]
  have hL : ∀ i : ℕ, ((L ^ i : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (i : ℤ), 1] := fun i => by
    induction i with
    | zero => simp [Matrix.one_fin_two]
    | succ i ih => rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]; simp [L]
  let φ : FreeGroup (Fin n) →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    FreeGroup.lift fun k => if (k : ℕ) = 0 then U else L
  refine ⟨.of ⟨0, by omega⟩, .of ⟨1, by omega⟩, fun i j hi hj h => ?_⟩
  have h' : U ^ i * L ^ j = L ^ j * U ^ i := by simpa [φ] using (h.map φ).eq
  have h00 := congrArg
    (fun M : Matrix.SpecialLinearGroup (Fin 2) ℤ => (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h'
  simp only [Matrix.SpecialLinearGroup.coe_mul, hU, hL] at h00
  simp at h00
  omega

/-- **A surface with boundary whose group is not cyclic is hyperbolic** wherever its rim lies. -/
theorem exists_hyperbolicPoints_of_not_isCyclic (hor : Canon.IsOrientableManifold 3 A)
    (hSA : S ⊆ A) (hw : IsTopologicalHaken.IsWitness (Subtype.val ⁻¹' S : Set A))
    (hconn : IsConnected S) (hC : IsClosed C) (hA : IsCompact A)
    (c : (Subtype.val ⁻¹' S : Set A) × ℝ → A) (hc : IsOpenEmbedding c)
    (hb : (S ∩ setBoundary A).Nonempty) {x : (Subtype.val ⁻¹' S : Set A)}
    (hcyc : ¬ IsCyclic (FundamentalGroup _ x)) :
    ∃ V : Set E, V.Finite ∧ V ⊆ S ∩ outerBoundary A C ∧
      ∀ (W : Type) [TopologicalSpace W] (p : W → A), Canon.IsUniversalCover p →
        ∀ e : W, (p e : E) ∈ S →
          let Q := connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) e
          (∃ a b : Canon.deckTransformations p, a • Q = Q ∧ b • Q = Q ∧
            ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → ¬ Commute (a ^ m) (b ^ n)) ∨
          3 ≤ (Q ∩ p ⁻¹' (Subtype.val ⁻¹' V)).encard := by
  have hM : IsTopologicalManifold 3 A := .ofOther hor.1
  refine exists_hyperbolicPoints hM hSA hw hconn hC (.inr ⟨x, ?_⟩)
  let S₁ : Set A := Subtype.val ⁻¹' S
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have : CompactSpace S₁ := isCompact_iff_compactSpace.1 hw.2.2.2.2.2.1.isCompact
  have : ConnectedSpace S₁ := by
    refine isConnected_iff_connectedSpace.1 ⟨⟨x, x.2⟩,
      IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hSA]
    exact hconn.isPreconnected
  have hSm : IsTopologicalManifold 2 S₁ := hw.2.2.2.1
  have hSo : Canon.IsOrientableManifold 2 S₁ :=
    Canon.isOrientableManifold_two_of_prod_real hSm.toOther (hor.of_isOpenEmbedding hc)
  obtain ⟨g, b, hty, -, hfree⟩ := hSo.exists_isSurfaceOfType x
  have hbpos : 0 < b := by
    obtain ⟨e⟩ := hty.boundaryComponents
    obtain ⟨z, hz, y, hy, rfl⟩ := hb
    have hyb : (⟨y, hz⟩ : S₁) ∈ Canon.manifoldBoundary 2 S₁ := by
      rw [← boundary_eq_other_of_other hSm.toOther]
      exact (hw.1.mem_boundary_subtype_iff _).2 hy
    exact Fin.pos (e (ConnectedComponents.mk ⟨_, hyb⟩))
  obtain ⟨d⟩ := hfree hbpos
  have hn : 2 ≤ 2 * g + b - 1 := by
    by_contra! hlt
    refine hcyc ?_
    have : Subsingleton (Fin (2 * g + b - 1)) := Fin.subsingleton_iff_le_one.2 (by omega)
    rcases isEmpty_or_nonempty (Fin (2 * g + b - 1)) with h | ⟨⟨k⟩⟩
    · exact d.isCyclic.2 inferInstance
    · refine d.isCyclic.2 (isCyclic_iff_exists_zpowers_eq_top.2 ⟨.of k, ?_⟩)
      rw [Subgroup.zpowers_eq_closure, ← FreeGroup.closure_range_of]
      congr 1
      exact Set.ext fun z => ⟨fun hz => hz ▸ ⟨k, rfl⟩,
        fun ⟨i, hi⟩ => hi ▸ congrArg FreeGroup.of (Subsingleton.elim i k)⟩
  obtain ⟨a, b', hab⟩ := exists_not_commute_freeGroup hn
  refine ⟨d.symm a, d.symm b', fun i j hi hj h => hab i j hi hj ?_⟩
  simpa using h.map d.toMonoidHom

end Manifold3.Hyperbolisation
