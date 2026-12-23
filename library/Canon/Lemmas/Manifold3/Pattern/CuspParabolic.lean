/-
Cuspidal elements are not loxodromic in realisations of the children.
-/
import Canon.Lemmas.Kleinian.Gluing.LoxodromicAxis
import Canon.Lemmas.Manifold3.Pattern.KeptFaces
import Canon.Lemmas.Manifold3.Pattern.RealisationGroup

/-!
# Cuspidal elements in realisations

In a discrete group of isometries that is virtually torsion-free and orientation-preserving the
centraliser of a loxodromic element is virtually cyclic.  So no free abelian subgroup of rank two
of the reflection group of a realisation holds a power of an element whose image is loxodromic, and
the image of a cuspidal element in a realisation of the child is not loxodromic.

## Main results

* `Manifold3.Pattern.Realisation.not_isLoxodromic_of_pow_mem_range`
* `Manifold3.Pattern.TreeOfPieces.IsCuspidal.not_isLoxodromic`
* `Manifold3.Pattern.TreeOfPieces.IsAtoroidal.keptToParent_notMem_range`: what loxodromic elements
  of the children contribute to the gluing theorem.
-/

open Function Hyperbolic Kleinian.Gluing

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

namespace Manifold3.Pattern

variable {G F : Type} [Group G] [MulAction G F] {D : SimpleGraph F} {s : F → F → F → SignType}

/-- An element with a nonzero power in a free abelian subgroup of rank two has no loxodromic
image. -/
theorem Realisation.not_isLoxodromic_of_pow_mem_range (R : Realisation G D s)
    (hD : CoxeterExtension.IsInvariant G D) {C : Type} [Finite C] (c : F → C)
    (hc : ∀ (g : G) (x : F), c (g • x) = c x) (hne : ∀ x y, D.Adj x y → c x ≠ c y)
    (htf : ∀ (g : G) (k : ℕ), k ≠ 0 → g ^ k = 1 → g = 1)
    {f : Multiplicative (ℤ × ℤ) →* CoxeterExtension.Ext hD} (hf : Injective f)
    {z : CoxeterExtension.Ext hD} {n : ℕ} (hn : n ≠ 0) (hz : z ^ n ∈ f.range) :
    ¬ IsLoxodromic (R.extHom hD z) := by
  intro hlox
  obtain ⟨q, hq⟩ := hz
  obtain ⟨N, _, hfin, hN⟩ := R.exists_normal_finiteIndex hD c hc hne htf
    (Γ := (R.extHom hD).range) (R.range_extHom hD).le
  set Γ := N.map ((R.extHom hD).range).subtype
  have hΓ : DiscreteTopology (Γ.comap moebius) := R.discreteTopology_comap
    ((Subgroup.map_subtype_le N).trans (R.range_extHom hD).le)
  have hgood : ∀ g ∈ Γ, g ∈ orientationPreserving ∧ (IsOfFinOrder g → g = 1) := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨(hN g hg).1, fun h => ?_⟩
    rw [Subgroup.coe_subtype, Submonoid.isOfFinOrder_coe] at h
    simp [(hN g hg).2 h]
  set m := N.index
  have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hfin.index_ne_zero
  have hmem : ∀ w, R.extHom hD (w ^ m) ∈ Γ := fun w => by
    refine ⟨⟨R.extHom hD w, w, rfl⟩ ^ m, ?_, by simp [m]⟩
    exact N.pow_index_mem _
  set φ : Multiplicative (ℤ × ℤ) →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) := (R.extHom hD).comp f
  have hφ : Injective φ := (R.extHom_injective hD).comp hf
  have hr : IsLoxodromic (φ (q ^ m)) := by
    have := (hlox.zpow (Int.natCast_ne_zero.2 hn)).zpow hm
    rwa [zpow_natCast, zpow_natCast, ← map_pow, ← hq, ← map_pow, ← map_pow] at this
  obtain ⟨r, -, -, -, hgen⟩ := hr.exists_generator_commute hΓ hgood
    (by simpa [φ] using hmem (f q))
  have hpow : ∀ p, ∃ k : ℤ, φ (p ^ m) = r ^ k := fun p =>
    hgen _ (by simpa [φ] using hmem (f p)) ((Commute.all _ _).map φ)
  obtain ⟨a, ha⟩ := hpow (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
  obtain ⟨b, hb⟩ := hpow (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ))
  have h1 : φ ((Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) ^ m) ^ b *
      (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ) ^ m) ^ (-a)) = 1 := by
    rw [map_mul, map_zpow, map_zpow, ha, hb, ← zpow_mul, ← zpow_mul, ← zpow_add]
    simp [mul_comm a b]
  have h2 := congrArg Multiplicative.toAdd (hφ (h1.trans (map_one φ).symm))
  simp [Prod.ext_iff] at h2
  refine hfin.index_ne_zero ?_
  have h3 : φ (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) ^ m) = 1 := by rw [ha, h2.2.resolve_right hfin.index_ne_zero, zpow_zero]
  simpa [m] using congrArg (fun x => (Multiplicative.toAdd x).1) (hφ (h3.trans (map_one φ).symm))

namespace TreeOfPieces

variable {V K N : Type} [MulAction G V] [MulAction G K] [MulAction G N]
  (𝒯 : TreeOfPieces G D s V K N) {hD : CoxeterExtension.IsInvariant G D}

/-- A cuspidal element of a vertex group has no loxodromic image in a realisation of the child. -/
theorem IsCuspidal.not_isLoxodromic {x : V}
    (R : Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))
    {z : CoxeterExtension.Ext (𝒯.isInvariant_keptGraph x)}
    (h : 𝒯.IsCuspidal hD x (𝒯.keptToParent hD x z)) :
    ¬ IsLoxodromic (R.extHom (𝒯.isInvariant_childGraph x) (𝒯.keptToChild x z)) := by
  obtain ⟨l, hl, H, n, hn, ⟨e⟩, hmem⟩ := h
  set w := (l.map (Sum.elim (fun g => CoxeterExtension.incl (𝒯.isInvariant_keptGraph x) g)
    fun k => CoxeterExtension.gen (𝒯.isInvariant_keptGraph x) k)).prod
  have hw : w = z := 𝒯.keptToParent_injective hD x (by
    rw [← hl, map_list_prod, List.map_map]
    congr 2
    funext a
    cases a <;> simp)
  obtain ⟨nc, col, hne, hc⟩ := 𝒯.exists_colouring
  refine R.not_isLoxodromic_of_pow_mem_range (𝒯.isInvariant_childGraph x)
    (fun a : 𝒯.Child x => col a.1) (fun g a => hc (g : G) a.1) (fun a b h => hne a.1 b.1 h)
    (fun g k hk hg => Subtype.ext
      (𝒯.torsionFree (g : G) k hk (by simpa using congrArg Subtype.val hg)))
    (f := H.subtype.comp e.symm.toMonoidHom) (H.subtype_injective.comp e.symm.injective) hn ?_
  refine ⟨e ⟨_, hmem⟩, ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
    Subgroup.coe_subtype]
  rw [← hw, map_list_prod, List.map_map]
  congr 3
  funext a
  cases a <;> simp

/-- In an atoroidal tree of pieces no free abelian subgroup of rank two of the parent holds an
element of a vertex group with loxodromic image in a realisation of the child. -/
theorem IsAtoroidal.keptToParent_notMem_range (hat : 𝒯.IsAtoroidal hD)
    {f : Multiplicative (ℤ × ℤ) →* CoxeterExtension.Ext hD} (hf : Injective f) {x : V}
    (R : Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))
    {z : CoxeterExtension.Ext (𝒯.isInvariant_keptGraph x)}
    (hz : IsLoxodromic (R.extHom (𝒯.isInvariant_childGraph x) (𝒯.keptToChild x z))) :
    𝒯.keptToParent hD x z ∉ f.range := fun hmem =>
  IsCuspidal.not_isLoxodromic 𝒯 R
    (hat.cuspidal f hf x _ (fun h1 => by
      obtain rfl : z = 1 := 𝒯.keptToParent_injective hD x (h1.trans (map_one _).symm)
      exact hz.zpow_ne_one one_ne_zero (by simp))
      hmem ((𝒯.range_keptToParent hD x).le ⟨z, rfl⟩)) hz

end TreeOfPieces

end Manifold3.Pattern

end
