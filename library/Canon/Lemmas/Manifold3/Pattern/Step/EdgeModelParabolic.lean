/-
The disc of an edge of an atoroidal tree of pieces has no accidental parabolics.
-/
import Canon.Lemmas.Hyperbolic.Reflection.WallTransport
import Canon.Lemmas.Kleinian.Tile.ModelPeripheral
import Canon.Lemmas.Manifold3.Pattern.Step.ParabolicCuspidal
import Canon.Lemmas.Manifold3.Pattern.Step.Tiles

/-!
# No accidental parabolics of an edge disc

In a realisation of the child at a vertex, a parabolic element of the group of the filled domain of
an edge is cuspidal in the child.  So in an atoroidal tree of pieces a power of it is, up to
conjugation in that group, a power of a symmetry of a new face of the edge or of the product of the
reflections in two kept faces orthogonal to one.  Both preserve the cap of that face, so the
element is not hyperbolic in the Riemann model of the filled domain.

## Main results

* `Manifold3.Pattern.TreeOfPieces.exists_preserves_cap_of_isParabolic`: the peripheral element.
* `Manifold3.Pattern.TreeOfPieces.sq_trace_le_four_of_isParabolic_edge`: no accidental parabolic.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open CoxeterExtension Set Hyperbolic Kleinian.Jordan Kleinian.Uniformisation
open scoped MatrixGroups OnePoint

noncomputable section

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  (𝒯 : TreeOfPieces G D σ V K N) (hD : IsInvariant G D) (hat : 𝒯.IsAtoroidal hD)
  (R : ∀ x, Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))
include hD hat

/-- A parabolic element of the group of an edge disc has, as an isometry, a nonzero power that is
a power of an element of that group preserving a cap in the disc. -/
theorem exists_preserves_cap_of_isParabolic {x y : V} (hxy : 𝒯.T.Adj x y) {A : SL(2, ℂ)}
    (hA : A ∈ ((R x).walls.tileStab (𝒯.keptFaces x) (𝒯.edgeFaces x y)
      (𝒯.edgeSymmetries (R x) y)).comap moebius)
    (hpar : (A : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) :
    ∃ (B : SL(2, ℂ)) (u : Wall) (a b : ℤ),
      B ∈ ((R x).walls.tileStab (𝒯.keptFaces x) (𝒯.edgeFaces x y)
        (𝒯.edgeSymmetries (R x) y)).comap moebius ∧
      (∀ w, moebiusAtInfinity B w ∈ u.cap ↔ w ∈ u.cap) ∧
      u.cap ⊆ (R x).walls.filledDomain (𝒯.keptFaces x) (𝒯.edgeFaces x y)
        (𝒯.edgeSymmetries (R x) y) ∧
      a ≠ 0 ∧ b ≠ 0 ∧ moebius A ^ a = moebius B ^ b := by
  set T := (R x).walls.tileStab (𝒯.keptFaces x) (𝒯.edgeFaces x y) (𝒯.edgeSymmetries (R x) y)
  have hT := 𝒯.map_keptHom_keptEdgeGroup R hxy
  have hE := 𝒯.map_keptToParent_keptEdgeGroup hD x y
  obtain ⟨z, hzE, hz⟩ : moebius A ∈ (𝒯.keptEdgeGroup x y).map (𝒯.keptHom R x) := hT ▸ hA
  have hinf : ¬ IsOfFinOrder (𝒯.keptToParent hD x z) := fun hfin => by
    obtain ⟨n, hn, hzn⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    rw [← map_pow] at hzn
    have h1 : moebius (A ^ n) = 1 := by
      rw [map_pow, ← hz, ← map_pow, (injective_iff_map_eq_one _).1
        (𝒯.keptToParent_injective hD x) _ hzn, map_one]
    have h2 : A ^ (n * 2) = 1 := by
      rw [pow_mul]
      rcases (moebius_eq_one_iff _).1 h1 with e | e <;> simp [e]
    have h3 := Matrix.GeneralLinearGroup.IsParabolic.pow
      (g := Matrix.SpecialLinearGroup.toGL A) hpar (Nat.mul_ne_zero hn.ne' two_ne_zero)
    rw [← map_pow, h2, map_one] at h3
    exact h3.1 ⟨1, by simp⟩
  obtain ⟨c, r, a, b, hc, ha, hb, he, hcase⟩ := hat.noAccidental (x, y) _ hxy
    (hE ▸ Subgroup.mem_map_of_mem _ hzE) hinf (𝒯.isCuspidal_of_isParabolic hD (R x) hz.symm hpar)
  obtain ⟨c₀, hc₀, rfl⟩ : c ∈ (𝒯.keptEdgeGroup x y).map (𝒯.keptToParent hD x) := hE ▸ hc
  -- the peripheral element and the cap it preserves
  obtain ⟨r₀, n, hn, hr₀, hr, heven, hpres⟩ : ∃ (r₀ : Ext (𝒯.isInvariant_keptGraph x)) (n : N)
      (hn : 𝒯.edge n = (x, y)), r₀ ∈ 𝒯.keptEdgeGroup x y ∧ 𝒯.keptToParent hD x r₀ = r ∧
        orientationSign (𝒯.keptHom R x r₀) = 1 ∧
        ∀ w, sphereMap (𝒯.keptHom R x r₀) w ∈
            ((R x).wall ⟨.inr n, congrArg Prod.fst hn⟩).cap ↔
          w ∈ ((R x).wall ⟨.inr n, congrArg Prod.fst hn⟩).cap := by
    rcases hcase with ⟨γ, n, hn, hγx, hγy, hγn, rfl⟩ |
      ⟨n, k, k', hn, -, hkn, hk'n, -, rfl⟩
    · refine ⟨incl (𝒯.isInvariant_keptGraph x) ⟨γ, hγx⟩, n, hn, ?_, by simp, ?_, fun w => ?_⟩
      · exact Subgroup.mem_sup_left (Subgroup.mem_map_of_mem _
          (Subgroup.mem_subgroupOf.2 hγy))
      · rw [keptHom_incl]
        exact orientationSign_eq_one_iff.2 ((R x).orientation ⟨_, rfl⟩)
      · set g : MulAction.stabilizer G x := ⟨γ, hγx⟩
        set a₀ : 𝒯.Child x := ⟨.inr n, congrArg Prod.fst hn⟩
        have hfix : g • a₀ = a₀ := Subtype.ext (by
          show Sum.map ((g : G) • ·) ((g : G) • ·) (Sum.inr n) = Sum.inr n
          exact congrArg Sum.inr hγn)
        rw [keptHom_incl]
        refine Wall.sphereMap_mem_cap_iff (fun p => ?_) w
        have := (R x).value_smul g a₀ p
        rwa [hfix] at this
    · have hside : ∀ {k : K}, 𝒯.D'.Adj (.inl k) (.inr n) →
          ∃ hk : 𝒯.kv k = x, 𝒯.old k ∈ 𝒯.parentFaces y := fun {k} h => by
        have hk : 𝒯.kv k = x := (𝒯.adj'_vertex h).trans (congrArg Prod.fst hn)
        obtain ⟨k₁, hk₁, e⟩ :=
          (𝒯.cross_iff k y (hk ▸ hxy)).2 ⟨n, hn.trans (Prod.ext hk.symm rfl), h⟩
        exact ⟨hk, k₁, hk₁, e⟩
      have horth : ∀ {k : K} (hk : 𝒯.kv k = x), 𝒯.D'.Adj (.inl k) (.inr n) →
          ((R x).wall (𝒯.keptFace x ⟨k, hk⟩)).inner
            ((R x).wall ⟨.inr n, congrArg Prod.fst hn⟩) = 0 := fun hk h =>
        (R x).inner_eq_zero _ _ h
      obtain ⟨hk, hky⟩ := hside hkn
      obtain ⟨hk', hk'y⟩ := hside hk'n
      refine ⟨gen (𝒯.isInvariant_keptGraph x) ⟨k, hk⟩ *
          gen (𝒯.isInvariant_keptGraph x) ⟨k', hk'⟩, n, hn, ?_, by simp, ?_, fun w => ?_⟩
      · exact mul_mem (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨_, hky, rfl⟩))
          (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨_, hk'y, rfl⟩))
      · simp [Wall.orientationSign_refl]
      · rw [map_mul, keptHom_gen, keptHom_gen, sphereMap_mul,
          Wall.sphereMap_refl_mem_cap_iff (horth hk hkn),
          Wall.sphereMap_refl_mem_cap_iff (horth hk' hk'n)]
  -- back by the conjugation
  set g := 𝒯.keptHom R x c₀
  set ρ := 𝒯.keptHom R x r₀
  have hg : g ∈ T := hT.le (Subgroup.mem_map_of_mem _ hc₀)
  have hρ : ρ ∈ T := hT.le (Subgroup.mem_map_of_mem _ hr₀)
  have hzr : g * moebius A ^ a * g⁻¹ = ρ ^ b := by
    rw [← hr, ← map_zpow, ← map_inv, ← map_mul, ← map_mul, ← map_zpow] at he
    simp only [g, ρ, ← hz, ← map_zpow, ← map_inv, ← map_mul]
    exact congrArg _ (𝒯.keptToParent_injective hD x he)
  obtain ⟨B, hB⟩ : g⁻¹ * ρ * g ∈ orientationPreserving := by
    rw [← orientationSign_eq_one_iff, map_mul, map_mul, map_inv, heven, mul_one, inv_mul_cancel]
  obtain ⟨u, hu⟩ := Wall.exists_value_apply_eq g⁻¹ ((R x).wall ⟨.inr n, congrArg Prod.fst hn⟩)
  refine ⟨B, u, a, b, ?_, fun w => ?_, ?_, ha, hb, ?_⟩
  · rw [Subgroup.mem_comap, hB]
    exact mul_mem (mul_mem (inv_mem hg) hρ) hg
  · obtain ⟨v, rfl⟩ : ∃ v, sphereMap g⁻¹ v = w := ⟨sphereMap g w, sphereMap_inv_apply g w⟩
    rw [← sphereMap_moebius, hB, sphereMap_mul, sphereMap_mul, sphereMap_apply_inv,
      Wall.sphereMap_mem_cap_iff hu, Wall.sphereMap_mem_cap_iff hu]
    exact hpres v
  · rw [Wall.cap_eq_image_of_value_apply_eq hu,
      ← RightAngledWalls.sphereMap_image_filledDomain (inv_mem hg)]
    refine image_mono fun w hw => RightAngledWalls.tileDomain_subset_filledDomain
      (RightAngledWalls.caps_subset_tileDomain (mem_iUnion₂.2 ⟨_, ⟨n, rfl, hn⟩, hw⟩))
  · rw [hB, show g⁻¹ * ρ * g = MulAut.conj g⁻¹ ρ by simp, ← map_zpow (MulAut.conj g⁻¹),
      ← hzr]
    simp [mul_assoc]

/-- **No accidental parabolic in the model of an edge disc.**  A parabolic element of the group of
the filled domain of an edge is not hyperbolic in the Riemann model of the domain. -/
theorem sq_trace_le_four_of_isParabolic_edge {x y : V} (hxy : 𝒯.T.Adj x y)
    {φ : OnePoint ℂ → OnePoint ℂ} {h : ℂ → ℂ} {m : SL(2, ℂ)}
    (hd : DifferentiableOn ℂ h {z | 0 < z.im}) (hi : InjOn h {z | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z)
    (himg : φ '' upperSphere =
      (R x).walls.filledDomain (𝒯.keptFaces x) (𝒯.edgeFaces x y) (𝒯.edgeSymmetries (R x) y))
    (p : modelGroup φ (((R x).walls.tileStab (𝒯.keptFaces x) (𝒯.edgeFaces x y)
      (𝒯.edgeSymmetries (R x) y)).comap moebius))
    (hpar : (modelRight φ _ p : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) :
    (p.1.1 0 0 + p.1.1 1 1) ^ 2 ≤ 4 := by
  obtain ⟨B, u, a, b, hB, hu, hcap, ha, hb, he⟩ :=
    𝒯.exists_preserves_cap_of_isParabolic hD hat R hxy p.2.1 hpar
  exact Kleinian.Tile.sq_trace_le_four_of_zpow_eq hd hi hφ himg
    (fun c hc w hw => (RightAngledWalls.moebiusAtInfinity_image_filledDomain hc).subset
      (mem_image_of_mem _ hw))
    p hpar hB hu hcap ha hb he

end Manifold3.Pattern.TreeOfPieces

end
