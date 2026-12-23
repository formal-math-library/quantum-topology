/-
Isotopies of the boundary of a three-manifold extended inwards.
-/
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.SimplyConnectedFour.Position.PathDrag
import Canon.Lemmas.Sutured.Decomposition.Move

/-!
# Motions of the boundary

An isotopy of the boundary surface of a compact three-manifold which moves only points of a
compact set is run in a collar of the boundary and switched off with growing depth.  So it extends
to an isotopy of the manifold supported in any open set that contains the moving points.  In
particular a point of a connected open piece of the boundary is dragged to any other one.

## Main results

* `Sutured.GoodSurface.exists_extend_boundaryIsotopy`: the extension.
* `Sutured.GoodSurface.exists_boundaryDrag`: two points of a connected open piece of the boundary.
* `Sutured.SuturedManifold.isPreservingIsotopy_of_boundary`: a criterion on the boundary alone.
* `Sutured.GoodSurface.exists_preservingDrag`: dragging by an isotopy that keeps the parts.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function
open Manifold (IsSupportedIn halfLineMk halfLineCoord halfLineCoord_nonneg halfLineMk_coord
  halfLineCoord_mk_of_nonneg contMDiff_halfLineCoord continuous_halfLineMk)

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]

attribute [local instance] boundaryCharts isManifold_boundaryCharts

namespace GoodSurface

/-- An isotopy of the boundary which moves only points of a compact set inside the open set `O`
extends to an isotopy of the manifold supported in `O`. -/
theorem exists_extend_boundaryIsotopy
    {g : ℝ → (𝓡∂ 3).boundary M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (𝓡∂ 3).boundary M} {O : Set M} (hO : IsOpen O)
    (hg : IsSupportedIn (Subtype.val ⁻¹' O) g) :
    ∃ G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M, IsSupportedIn O G ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun p : ℝ × M => (G p.1).symm p.2) ∧
      ∀ s (x : (𝓡∂ 3).boundary M), G s x = g s x := by
  obtain ⟨hgs, hg0, K, hK, hKO, hfix⟩ := hg
  rcases isEmpty_or_nonempty ((𝓡∂ 3).boundary M) with hB | hB
  · exact ⟨fun _ => Diffeomorph.refl _ _ _, IsSupportedIn.refl O, contMDiff_snd,
      fun _ x => isEmptyElim x⟩
  have hgi : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × (𝓡∂ 3).boundary M => (g p.1).symm p.2 := fun p =>
    Manifold.contMDiffAt_symm_family hgs BoundarylessManifold.isInteriorPoint
  have hfix' : ∀ s, ∀ x ∉ K, (g s).symm x = x := fun s x hx => by
    conv_lhs => rw [← hfix s x hx]
    exact (g s).symm_apply_apply x
  obtain ⟨c, hc, hco, hc0, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
  -- a thin layer over the compact set lies in the open set
  obtain ⟨u, v, hu, -, hu0, hKv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := halfLineMk 0)) hK (hO.preimage hco.continuous) (by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      obtain rfl : t = halfLineMk 0 := ht
      show c (halfLineMk 0, x) ∈ O
      rw [hc0]
      exact hKO hx)
  obtain ⟨ε, hε, hεu⟩ := Manifold.exists_halfLineCoord_lt_subset hu (hu0 rfl)
  set ρ : EuclideanHalfSpace 1 → ℝ := fun r => Real.smoothTransition (2 - 3 / ε * halfLineCoord r)
    with hρ
  have hρs : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ ρ :=
    Real.smoothTransition.contDiff.contMDiff.comp
      ((contDiff_const.sub (contDiff_const.mul contDiff_id)).contMDiff.comp
        contMDiff_halfLineCoord)
  have hρ0 : ρ (halfLineMk 0) = 1 := by
    simp only [hρ, halfLineCoord_mk_of_nonneg le_rfl, mul_zero, sub_zero]
    exact Real.smoothTransition.one_of_one_le one_le_two
  have hρout : ∀ r, 2 * ε / 3 ≤ halfLineCoord r → ρ r = 0 := fun r hr => by
    refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith
  set C : Set (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) :=
    (halfLineMk '' Icc 0 (2 * ε / 3)) ×ˢ K with hC
  have hCc : IsCompact C := (isCompact_Icc.image continuous_halfLineMk).prod hK
  have hout : ∀ (h : ℝ → (𝓡∂ 3).boundary M → (𝓡∂ 3).boundary M), (∀ x, h 0 x = x) →
      (∀ s, ∀ x ∉ K, h s x = x) → ∀ s, ∀ a ∉ C, (a.1, h (ρ a.1 * s) a.2) = a := by
    intro h h0 hh s a ha
    refine Prod.ext rfl ?_
    by_cases hx : a.2 ∈ K
    · have hr : 2 * ε / 3 ≤ halfLineCoord a.1 := le_of_not_gt fun hlt => ha
        ⟨⟨halfLineCoord a.1, ⟨halfLineCoord_nonneg _, hlt.le⟩, halfLineMk_coord _⟩, hx⟩
      show h (ρ a.1 * s) a.2 = a.2
      rw [hρout _ hr, zero_mul, h0]
    · exact hh _ _ hx
  have hsm : ∀ h : ℝ → (𝓡∂ 3).boundary M → (𝓡∂ 3).boundary M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun p : ℝ × (𝓡∂ 3).boundary M => h p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 2))) ((𝓡∂ 1).prod (𝓡 2)) ∞
        fun p : ℝ × (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) =>
          (p.2.1, h (ρ p.2.1 * p.1) p.2.2) := fun h hh => by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 2))) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) => ρ p.2.1 * p.1 :=
      (hρs.comp (contMDiff_fst.comp contMDiff_snd)).mul contMDiff_fst
    exact (contMDiff_fst.comp contMDiff_snd).prodMk
      (hh.comp (h1.prodMk (contMDiff_snd.comp contMDiff_snd)))
  have hg0' : ∀ x, (g 0).symm x = x := fun x => by
    conv_lhs => rw [← hg0 x]
    exact (g 0).symm_apply_apply x
  let _ : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 2)))
      (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) := prodChartedSpace _ _ _ _
  obtain ⟨G, hG, hG0, hGc, hGfix⟩ := Manifold.exists_diffeomorph_family_implant hco.injective hc
    hCc (k := fun s a => (a.1, g (ρ a.1 * s) a.2)) (l := fun s a => (a.1, (g (ρ a.1 * s)).symm a.2))
    (hsm (fun t x => g t x) hgs) (hsm (fun t x => (g t).symm x) hgi)
    (fun s a => Prod.ext rfl ((g _).apply_symm_apply _))
    (fun s a => Prod.ext rfl ((g _).symm_apply_apply _))
    (fun a => Prod.ext rfl (by rw [mul_zero, hg0]))
    (hout (fun t x => g t x) hg0 hfix)
  obtain ⟨G', hG', -, hG'c, hG'fix⟩ := Manifold.exists_diffeomorph_family_implant hco.injective hc
    hCc (k := fun s a => (a.1, (g (ρ a.1 * s)).symm a.2)) (l := fun s a => (a.1, g (ρ a.1 * s) a.2))
    (hsm (fun t x => (g t).symm x) hgi) (hsm (fun t x => g t x) hgs)
    (fun s a => Prod.ext rfl ((g _).symm_apply_apply _))
    (fun s a => Prod.ext rfl ((g _).apply_symm_apply _))
    (fun a => Prod.ext rfl (by rw [mul_zero, hg0']))
    (hout (fun t x => (g t).symm x) hg0' hfix')
  refine ⟨G, ⟨hG, hG0, c '' C, hCc.image hco.continuous, ?_, hGfix⟩, hG'.congr fun p => ?_,
    fun s x => ?_⟩
  · rintro _ ⟨⟨r, x⟩, ⟨⟨t, ht, rfl⟩, hx⟩, rfl⟩
    refine huv (a := (halfLineMk t, x)) ⟨hεu _ ?_, hKv hx⟩
    rw [halfLineCoord_mk_of_nonneg ht.1]
    linarith [ht.2]
  · refine (G p.1).injective ?_
    show G p.1 ((G p.1).symm p.2) = G p.1 (G' p.1 p.2)
    rw [(G p.1).apply_symm_apply]
    by_cases h : p.2 ∈ c '' C
    · obtain ⟨a, -, ha⟩ := h
      rw [← ha, hG'c, hGc]
      exact congrArg c (Prod.ext rfl ((g _).apply_symm_apply _).symm)
    · rw [hG'fix _ _ h, hGfix _ _ h]
  · rw [← hc0 x, hGc, ← hc0 (g s x)]
    simp only [hρ0, one_mul]

/-- Two points of a connected open piece `W` of the boundary are carried one to the other by an
isotopy supported in any open set that contains `W`, which fixes the rest of the boundary and
keeps `W`. -/
theorem exists_boundaryDrag {W : Set ((𝓡∂ 3).boundary M)} (hW : IsOpen W)
    (hWc : IsPreconnected W) {a b : (𝓡∂ 3).boundary M} (ha : a ∈ W) (hb : b ∈ W) {O : Set M}
    (hO : IsOpen O) (hWO : Subtype.val '' W ⊆ O) :
    ∃ G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M, IsSupportedIn O G ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun p : ℝ × M => (G p.1).symm p.2) ∧
      G 1 (a : M) = b ∧ (∀ s, ∀ x ∉ W, G s (x : M) = x) ∧
      ∀ s, ∀ x ∈ W, ∃ y ∈ W, G s (x : M) = y := by
  have : LocallyPathConnectedSpace ((𝓡∂ 3).boundary M) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have hpath : IsPathConnected W := (hW.isConnected_iff_isPathConnected).1 ⟨⟨a, ha⟩, hWc⟩
  obtain ⟨g, hg, hgb, -⟩ := Manifold.exists_isSupportedIn_track_homotopic (I := 𝓡 2) hW
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
    (hpath.joinedIn a ha b hb).joined_subtype.somePath
  obtain ⟨hgs, hg0, K, hK, hKW, hfix⟩ := id hg
  obtain ⟨G, hG, hGi, hGg⟩ := exists_extend_boundaryIsotopy hO (g := g)
    ⟨hgs, hg0, K, hK, fun x hx => hWO (mem_image_of_mem _ (hKW hx)), hfix⟩
  refine ⟨G, hG, hGi, ?_, fun s x hx => ?_, fun s x hx => ⟨g s x, hg.mem s hx, hGg s x⟩⟩
  · rw [hGg]
    exact congrArg Subtype.val hgb
  · rw [hGg, hg.eq_of_notMem s hx]

end GoodSurface

namespace SuturedManifold

variable {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o)

/-- An isotopy whose stages respect `R₊`, `R₋` and the annuli on the boundary keeps them. -/
theorem isPreservingIsotopy_of_boundary {G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun p : ℝ × M => G p.1 p.2)
    (hGi : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun p : ℝ × M => (G p.1).symm p.2)
    (h0 : ∀ x, G 0 x = x)
    (h : ∀ u, ∀ x ∈ (𝓡∂ 3).boundary M, (G u x ∈ γ.rPlus ↔ x ∈ γ.rPlus) ∧
      (G u x ∈ γ.rMinus ↔ x ∈ γ.rMinus) ∧ (G u x ∈ γ.annuli ↔ x ∈ γ.annuli)) :
    γ.IsPreservingIsotopy G := by
  have hP : γ.rPlus ⊆ (𝓡∂ 3).boundary M := by
    rw [γ.boundary_eq]
    exact fun y hy => .inl (.inl (.inl hy))
  have hM : γ.rMinus ⊆ (𝓡∂ 3).boundary M := by
    rw [γ.boundary_eq]
    exact fun y hy => .inl (.inl (.inr hy))
  have hA : γ.annuli ⊆ (𝓡∂ 3).boundary M :=
    iUnion_subset fun i => (image_subset_range _ _).trans (γ.collar_subset i)
  have hb : ∀ u x, G u x ∈ (𝓡∂ 3).boundary M ↔ x ∈ (𝓡∂ 3).boundary M := fun u x =>
    Set.ext_iff.1 ((G u).preimage_boundary (n := ∞) (by simp)) x
  have key : ∀ A ⊆ (𝓡∂ 3).boundary M,
      (∀ u, ∀ x ∈ (𝓡∂ 3).boundary M, (G u x ∈ A ↔ x ∈ A)) → ∀ u x, G u x ∈ A ↔ x ∈ A :=
    fun A hA hAx u x => by
      by_cases hx : x ∈ (𝓡∂ 3).boundary M
      · exact hAx u x hx
      · exact iff_of_false (fun h' => hx ((hb u x).1 (hA h'))) fun h' => hx (hA h')
  exact ⟨hG, hGi, h0, key _ hP fun u x hx => (h u x hx).1, key _ hM fun u x hx => (h u x hx).2.1,
    key _ hA fun u x hx => (h u x hx).2.2⟩

end SuturedManifold

namespace GoodSurface

variable {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o)

/-- A point of a connected open piece of the boundary that lies wholly inside or outside each of
`R₊`, `R₋` and the annuli is dragged to any other one by a preserving isotopy supported near the
piece. -/
theorem exists_preservingDrag {W : Set ((𝓡∂ 3).boundary M)} (hW : IsOpen W)
    (hWc : IsPreconnected W)
    (hpart : ∀ A ∈ ({γ.rPlus, γ.rMinus, γ.annuli} : Set (Set M)), ∀ x ∈ W, ∀ y ∈ W,
      (x : M) ∈ A → (y : M) ∈ A)
    {a b : (𝓡∂ 3).boundary M} (ha : a ∈ W) (hb : b ∈ W) {O : Set M} (hO : IsOpen O)
    (hWO : Subtype.val '' W ⊆ O) :
    ∃ G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M, γ.IsPreservingIsotopy G ∧ IsSupportedIn O G ∧
      G 1 (a : M) = b ∧ ∀ s, ∀ x ∉ W, G s (x : M) = x := by
  obtain ⟨G, hG, hGi, hab, hfix, hmem⟩ := exists_boundaryDrag hW hWc ha hb hO hWO
  refine ⟨G, γ.isPreservingIsotopy_of_boundary hG.1 hGi hG.2.1 fun u x hx => ?_, hG, hab, hfix⟩
  have key : ∀ A ∈ ({γ.rPlus, γ.rMinus, γ.annuli} : Set (Set M)), G u x ∈ A ↔ x ∈ A :=
    fun A hA => by
      by_cases hxW : (⟨x, hx⟩ : (𝓡∂ 3).boundary M) ∈ W
      · obtain ⟨y, hy, hxy⟩ := hmem u _ hxW
        change G u x = (y : M) at hxy
        rw [hxy]
        exact ⟨hpart A hA y hy _ hxW, hpart A hA _ hxW y hy⟩
      · exact iff_of_eq (congrArg (· ∈ A) (hfix u _ hxW))
  exact ⟨key _ (by simp), key _ (by simp), key _ (by simp)⟩

end GoodSurface

end Sutured
