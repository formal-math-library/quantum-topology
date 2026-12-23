/-
Diffeomorphisms isotopic to the identity and open embeddings.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.IsotopyGroup
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Diffeomorphisms isotopic to the identity of an open part

Let `j : N → M` be an open embedding and `K` a neighbourhood of the complement of its range. The
diffeomorphisms of `M` isotopic to the identity relative to `K` are those of `N` isotopic to the
identity relative to the preimage of `K`.

## Main definitions and results

* `StatementNotions.OpenModuli.SmoothGroup.HasExtensions`: families given on the boundary hyperplanes
  of an extended simplex extend.
* `StatementNotions.OpenModuli.exists_equiv_isotopyGroup`: the two groups.
* `StatementNotions.OpenModuli.hasExtensions_preimage_iff`.
-/

open Set Function Topology Manifold HigherBord
open StableMappingClass.EarleEells StableMappingClass.Classifying
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

namespace SmoothGroup

variable {G G' : Type*} [Group G] [Group G'] {𝒢 : SmoothGroup G} {𝒢' : SmoothGroup G'}

/-- Families given on the boundary hyperplanes of an extended simplex extend. -/
def HasExtensions (𝒢 : SmoothGroup G) : Prop :=
  ∀ (l : ℕ) (g : ExtSimplex (l + 1) → G),
    (∀ j : Fin (l + 2), 𝒢.IsSimplex fun s => g (ExtSimplex.map j.succAbove s)) →
    ∃ f, 𝒢.IsSimplex f ∧ ∀ (j : Fin (l + 2)) (s : ExtSimplex (l + 1)), s.1 j = 0 → f s = g s

/-- Extensions are transported along bijections that preserve smooth families. -/
theorem HasExtensions.of_equiv (h : 𝒢.HasExtensions) (e : G ≃ G')
    (he : ∀ (l : ℕ) (f : (Fin (l + 1) → ℝ) → G), 𝒢.IsFamily f ↔ 𝒢'.IsFamily fun v => e (f v)) :
    𝒢'.HasExtensions := fun l g hg => by
  obtain ⟨f, hf, hfg⟩ := h l (fun s => e.symm (g s)) fun j => (he _ _).2 (by
    simpa only [e.apply_symm_apply] using (show 𝒢'.IsFamily _ from hg j))
  exact ⟨fun s => e (f s), (he _ _).1 hf, fun j s hs =>
    (congrArg e (hfg j s hs)).trans (e.apply_symm_apply _)⟩

end SmoothGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {j : N → M} {K : Set M}

omit [T2Space M] in
/-- An isotopy that starts at the identity preserves the components. -/
theorem toFun_mem_connectedComponent (F : Move I ℝ M) (h0 : ∀ x, F.toFun (0, x) = x) (t : ℝ)
    (x : M) : F.toFun (t, x) ∈ connectedComponent x := by
  have hc : Continuous fun t : ℝ => F.toFun (t, x) :=
    F.contMDiff_toFun.continuous.comp (continuous_id.prodMk continuous_const)
  have h := (isPreconnected_range hc).subset_connectedComponent (mem_range_self 0)
    (mem_range_self t)
  rwa [h0] at h

omit [T2Space M] in
/-- A family that fixes a neighbourhood of the complement of an open part restricts to this part. -/
theorem exists_restrict_of_fixes (hinj : Injective j) (hj : IsLocalDiffeomorph J I ∞ j)
    (hK : (range j)ᶜ ⊆ interior K) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : Move I P M) (hF : ∀ p, ∀ x ∈ K, F.toFun (p, x) = x) :
    ∃ G : Move J P N, ∀ p y, j (G.toFun (p, y)) = F.toFun (p, j y) := by
  obtain ⟨C, hC, hFC⟩ := F.exists_support
  obtain ⟨G, hG, -⟩ := F.exists_restrict hinj hj (hC.inter_right isOpen_interior.isClosed_compl)
    (fun x hx => not_not.1 fun h => hx.2 (hK h)) fun p x hx => by
      by_cases h : x ∈ C
      · exact hF p x (interior_subset (not_not.1 fun h' => hx ⟨h, h'⟩))
      · exact hFC p x h
  exact ⟨G, hG⟩

/-- **Diffeomorphisms isotopic to the identity relative to a neighbourhood of the complement of an
open part** are those of the part. -/
theorem exists_equiv_isotopyGroup (hinj : Injective j) (hj : IsLocalDiffeomorph J I ∞ j)
    (hK : (range j)ᶜ ⊆ interior K) :
    ∃ e : isotopyGroup J (j ⁻¹' K) ≃ isotopyGroup I K,
      (∀ φ y, (e φ : Equiv.Perm M) (j y) = j ((φ : Equiv.Perm N) y)) ∧
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V → isotopyGroup J (j ⁻¹' K)),
        (smoothIsotopyGroup J (j ⁻¹' K)).IsFamily f ↔
          (smoothIsotopyGroup I K).IsFamily fun v => e (f v) := by
  let j' : N ↪ M := ⟨j, hinj⟩
  have hout : ∀ x ∉ range j, x ∈ K := fun x hx => interior_subset (hK hx)
  have himp : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (G : Move J V N),
      ∃ F : Move I V M, ∀ (φ : Equiv.Perm N) v, (∀ y, G.toFun (v, y) = φ y) →
        ∀ x, F.toFun (v, x) = φ.viaEmbedding j' x := by
    intro V _ _ G
    obtain ⟨F, hF, hF', -⟩ := G.exists_implant (I := I) hinj hj
    refine ⟨F, fun φ v h x => ?_⟩
    by_cases hx : x ∈ range j
    · obtain ⟨y, rfl⟩ := hx
      rw [hF, h]
      exact (φ.viaEmbedding_apply j' y).symm
    · rw [hF' v x hx]
      exact (φ.viaEmbedding_apply_of_notMem j' x hx).symm
  have hfix : ∀ φ : Equiv.Perm N, (∀ y ∈ j ⁻¹' K, φ y = y) → ∀ x ∈ K, φ.viaEmbedding j' x = x := by
    intro φ h x hx
    by_cases hxj : x ∈ range j
    · obtain ⟨y, rfl⟩ := hxj
      exact (φ.viaEmbedding_apply j' y).trans (congrArg j (h y hx))
    · exact φ.viaEmbedding_apply_of_notMem j' x hxj
  have hmem : ∀ φ : isotopyGroup J (j ⁻¹' K),
      (φ : Equiv.Perm N).viaEmbedding j' ∈ isotopyGroup I K := by
    rintro ⟨φ, G, hG0, hG1, hGK⟩
    obtain ⟨F, hF⟩ := himp G
    refine ⟨F, fun x => (hF 1 0 hG0 x).trans ?_, hF φ 1 hG1, fun t x hx => ?_⟩
    · exact DFunLike.congr_fun (map_one (Equiv.Perm.viaEmbeddingHom j')) x
    · let φt : Equiv.Perm N := ⟨fun y => G.toFun (t, y), fun y => G.invFun (t, y), G.left_inv t,
        G.right_inv t⟩
      exact (hF φt t (fun _ => rfl) x).trans (hfix φt (hGK t) x hx)
  let e : isotopyGroup J (j ⁻¹' K) ≃ isotopyGroup I K :=
    Equiv.ofBijective (fun φ => ⟨_, hmem φ⟩) ⟨fun φ φ' h => Subtype.ext
      (Equiv.Perm.viaEmbeddingHom_injective j' (congrArg Subtype.val h)), by
        rintro ⟨ψ, F, hF0, hF1, hFK⟩
        obtain ⟨G, hG⟩ := exists_restrict_of_fixes hinj hj hK F hFK
        refine ⟨⟨_, mem_isotopyGroup G (fun t y hy => hinj ((hG t y).trans (hFK t _ hy))) (v₀ := 0)
          (fun y => hinj ((hG 0 y).trans (hF0 _))) 1⟩, Subtype.ext (Equiv.ext fun x => ?_)⟩
        by_cases hx : x ∈ range j
        · obtain ⟨y, rfl⟩ := hx
          exact (Equiv.Perm.viaEmbedding_apply _ j' y).trans ((hG 1 y).trans (hF1 _))
        · exact (Equiv.Perm.viaEmbedding_apply_of_notMem _ j' x hx).trans
            ((hFK 1 x (hout x hx)).symm.trans (hF1 x))⟩
  have he : ∀ φ y, (e φ : Equiv.Perm M) (j y) = j ((φ : Equiv.Perm N) y) := fun φ y =>
    Equiv.Perm.viaEmbedding_apply _ j' y
  refine ⟨e, he, fun {V} _ _ f => ⟨fun ⟨G, hG⟩ => ?_, fun ⟨F, hF⟩ => ?_⟩⟩
  · obtain ⟨F, hF⟩ := himp G
    exact ⟨F, fun v x => hF _ v (hG v) x⟩
  · obtain ⟨G, hG⟩ := exists_restrict_of_fixes hinj hj hK F fun v x hx =>
      (hF v x).trans (isotopyGroup_apply_eq (e (f v)).2 hx)
    exact ⟨G, fun v y => hinj ((hG v y).trans ((hF v _).trans (he _ _)))⟩

/-- Families extend over the open part if and only if they do over the manifold. -/
theorem hasExtensions_preimage_iff (hinj : Injective j) (hj : IsLocalDiffeomorph J I ∞ j)
    (hK : (range j)ᶜ ⊆ interior K) : (smoothIsotopyGroup J (j ⁻¹' K)).HasExtensions ↔
      (smoothIsotopyGroup I K).HasExtensions := by
  obtain ⟨e, -, he⟩ := exists_equiv_isotopyGroup hinj hj hK
  exact ⟨fun h => h.of_equiv e fun l f => he f, fun h => h.of_equiv e.symm fun l f => by
    rw [he]
    simp only [e.apply_symm_apply]⟩

end StatementNotions.OpenModuli
