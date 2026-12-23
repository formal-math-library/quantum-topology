import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Companion
import Canon.Lemmas.Supplements.PresentableMorita.Duals.SideBySide

/-!
# Composition with a conjoint is restriction

Let `Φ` be a Segal family, for instance bimodules over the algebras of a presentably monoidal
infinity-category, and let `K` be the conjoint of a morphism `v` of objects.  An arrow `N` with end
the target of `v` can be composed with `K`, and it can be restricted along `v`, if its ends can be
moved.  We show that the two results agree as soon as a functor `ev` on the arrows, such as the
underlying object of a bimodule, inverts the Cartesian morphisms and is conservative on the arrows
between two given objects.

A square of `Φ` is a morphism between triangles.  The lifting property of a Segal family
builds morphisms of triangles, and triangles of them, from their first edge and last face; the
triangle, the square and the homotopy that belong to a conjoint then give the two morphisms between
the composite and the restriction.

## Main results

* `Supplements.IsSegalFamily.exists_edge`: morphisms of simplices with given first edge, last
  face and ends.
* `Supplements.IsSegalFamily.exists_twoSimplex`: triangles of morphisms of triangles.
* `Supplements.Companion.exists_factorisations`: the comparison of the composite and the
  restriction in the homotopy category.
* `Supplements.Companion.isInvertibleEdge_longEdge`: the morphism from the composite with a
  conjoint to the arrow keeps the underlying object.
* `Supplements.Companion.exists_isInvertibleEdge_conjoint`: the composite with a conjoint is the
  restriction.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat SSet

noncomputable section

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}}

/-- **Triangles of morphisms of triangles**: three morphisms of triangles with matching ends form a
triangle if their first and last edges do. -/
theorem IsSegalFamily.exists_twoSimplex (hΦ : IsSegalFamily Φ) {x y z : Φ _⦋2⦌ _⦋1⦌}
    (h₀ : (Φ _⦋2⦌).δ 0 x = (Φ _⦋2⦌).δ 1 y) (h₁ : (Φ _⦋2⦌).δ 1 x = (Φ _⦋2⦌).δ 1 z)
    (h₂ : (Φ _⦋2⦌).δ 0 y = (Φ _⦋2⦌).δ 0 z) (a b : Φ _⦋1⦌ _⦋2⦌)
    (hab : (Φ.δ 0).app _ a = (Φ.δ 1).app _ b)
    (ha : ∀ j, (Φ _⦋1⦌).δ j a = (Φ.δ 2).app _ (![y, z, x] j))
    (hb : ∀ j, (Φ _⦋1⦌).δ j b = (Φ.δ 0).app _ (![y, z, x] j)) :
    ∃ w : Φ _⦋2⦌ _⦋2⦌, ∀ j, (Φ _⦋2⦌).δ j w = ![y, z, x] j := by
  obtain ⟨f, hf⟩ := boundary.exists_desc (n := 0) (fun j => yonedaEquiv.symm (![y, z, x] j)) (by
    intro j k hjk
    apply yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    fin_cases j <;> fin_cases k <;>
      first | (exact absurd hjk (by decide)) | (exact h₂) | (exact h₀.symm) | (exact h₁.symm))
  have e : Φ.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = Φ.δ 1 :=
    congrArg (fun t => Φ.map (Quiver.Hom.op t)) (by decide)
  obtain ⟨w, hw, -⟩ := hΦ.exists_extension ∂Δ[2].ι f (yonedaEquiv.symm a) (yonedaEquiv.symm b)
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hab, e])
    (boundary.hom_ext fun j => by
      rw [reassoc_of% hf, boundary.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, ha]
      exact (yonedaEquiv_symm_comp _ _).trans (congrArg _ (ConcreteCategory.congr_hom
        (NatTrans.congr_app firstEdge_zero _) _)))
    (boundary.hom_ext fun j => by
      rw [reassoc_of% hf, boundary.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hb]
      exact yonedaEquiv_symm_comp _ _)
  refine ⟨yonedaEquiv w, fun j => ?_⟩
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, hw, hf]
  exact Equiv.apply_symm_apply _ _

/-- The long edge of the composite of an arrow and an identity is the arrow. -/
theorem longEdge_σ_one {m : SimplexCategoryᵒᵖ} (y : (Φ _⦋1⦌).obj m) :
    (Φ.δ 1).app m ((Φ.σ 1).app m y) = y :=
  app_map_map_eq_self (f := SimplexCategory.δ 1) (g := SimplexCategory.σ 1) (by decide) y

namespace Companion

variable {v : Φ _⦋0⦌ _⦋1⦌} (K : Companion 0 v)

/-- The morphism from the identity to a conjoint. -/
abbrev cellFrom : Φ _⦋1⦌ _⦋1⦌ :=
  (Φ _⦋1⦌).δ 2 K.triangle

/-- The morphism from a conjoint to the identity. -/
abbrev cellTo : Φ _⦋1⦌ _⦋1⦌ :=
  (Φ _⦋1⦌).δ 0 K.triangle

/-- The last edges of the square of a conjoint. -/
theorem δ_two_square : (Φ.δ 2).app _ K.square = K.cellTo :=
  K.square_last

/-- The first edges of the square of a conjoint. -/
theorem δ_zero_square : (Φ.δ 0).app _ K.square = K.cellFrom :=
  K.square_first

/-- The morphism to the identity starts at the conjoint. -/
theorem source_cellTo : (Φ _⦋1⦌).δ 1 K.cellTo = K.arrow := by
  rw [← δ_two_square, ← δ_naturality_apply, K.square_source]
  exact app_map_map_eq_self (f := SimplexCategory.δ 2) (g := SimplexCategory.σ 1) (by decide) _

/-- The morphism from the identity ends at the conjoint. -/
theorem target_cellFrom : (Φ _⦋1⦌).δ 0 K.cellFrom = K.arrow := by
  rw [← δ_zero_square, ← δ_naturality_apply, K.square_target]
  exact app_map_map_eq_self (f := SimplexCategory.δ 0) (g := SimplexCategory.σ 0) (by decide) _

/-- The morphism to the identity is constant on the first objects. -/
theorem source_end_cellTo : (Φ.δ 1).app _ K.cellTo = (Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).δ 0 v) := by
  have h : (Φ.δ 1).app _ K.triangle = (Φ _⦋0⦌).σ 1 v := K.end_rev_triangle
  rw [δ_naturality_apply, h]
  exact δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl v

/-- The morphism to the identity is `v` on the last objects. -/
theorem target_end_cellTo : (Φ.δ 0).app _ K.cellTo = v := by
  have h : (Φ.δ 0).app _ K.triangle = (Φ _⦋0⦌).σ 0 v := K.end_triangle
  rw [δ_naturality_apply, h]
  exact δ_comp_σ_self_apply (i := 0) v

/-- The morphism from the identity is `v` on the first objects. -/
theorem source_end_cellFrom : (Φ.δ 1).app _ K.cellFrom = v := by
  have h : (Φ.δ 1).app _ K.triangle = (Φ _⦋0⦌).σ 1 v := K.end_rev_triangle
  rw [δ_naturality_apply, h]
  exact δ_comp_σ_succ_apply (i := 1) v

/-- The morphism from the identity is constant on the last objects. -/
theorem target_end_cellFrom : (Φ.δ 0).app _ K.cellFrom = (Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).δ 1 v) := by
  have h : (Φ.δ 0).app _ K.triangle = (Φ _⦋0⦌).σ 0 v := K.end_triangle
  rw [δ_naturality_apply, h]
  exact δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) v

/-- A conjoint starts at the target of `v`. -/
theorem source_arrow : (Φ.δ 1).app _ K.arrow = (Φ _⦋0⦌).δ 0 v := by
  rw [← source_cellTo, δ_naturality_apply, source_end_cellTo]
  exact δ_comp_σ_succ_apply (i := 0) _

/-- A conjoint ends at the source of `v`. -/
theorem target_arrow : (Φ.δ 0).app _ K.arrow = (Φ _⦋0⦌).δ 1 v := by
  rw [← target_cellFrom, δ_naturality_apply, target_end_cellFrom]
  exact δ_comp_σ_self_apply (i := 0) _

include K in
/-- **Composition with a conjoint**: for a composite `P` of an arrow `N` and the conjoint there are
a morphism `E` from `P` to the composite of `N` and the identity, and a morphism `H` to `P` from the
composite of the long edge of `P` and the identity.  On long edges, `H` is homotopic to the
identity. -/
theorem exists_cells (hΦ : IsSegalFamily Φ) (P : Φ _⦋2⦌ _⦋0⦌) (hP : (Φ.δ 0).app _ P = K.arrow) :
    ∃ E H : Φ _⦋2⦌ _⦋1⦌,
      ((Φ _⦋2⦌).δ 1 E = P ∧ (Φ _⦋2⦌).δ 0 E = (Φ.σ 1).app _ ((Φ.δ 2).app _ P) ∧
        (Φ.δ 2).app _ E = (Φ _⦋1⦌).σ 0 ((Φ.δ 2).app _ P) ∧ (Φ.δ 0).app _ E = K.cellTo) ∧
      ((Φ _⦋2⦌).δ 1 H = (Φ.σ 1).app _ ((Φ.δ 1).app _ P) ∧ (Φ _⦋2⦌).δ 0 H = P ∧
        (Φ.δ 2).app _ H = (Φ.δ 1).app _ E ∧ (Φ.δ 0).app _ H = K.cellFrom) ∧
      ∃ s : Φ _⦋1⦌ _⦋2⦌, (Φ _⦋1⦌).δ 2 s = (Φ.δ 1).app _ H ∧
        (Φ _⦋1⦌).δ 0 s = (Φ _⦋1⦌).σ 0 ((Φ.δ 1).app _ P) ∧
          (Φ _⦋1⦌).δ 1 s = (Φ _⦋1⦌).σ 0 ((Φ.δ 1).app _ P) := by
  have hN : (Φ.δ 0).app _ ((Φ.δ 2).app _ P) = (Φ _⦋0⦌).δ 0 v := by
    rw [← K.source_arrow, ← hP]
    exact app_map_map_eq (by decide) P
  obtain ⟨Θ, h₁, h₀, hf, hl⟩ := hΦ.exists_edge (k := 1) ((Φ.σ 2).app _ P) ((Φ.σ 1).app _ P)
    ((Φ _⦋1⦌).σ 0 ((Φ.δ 2).app _ P)) K.square
    (by
      rw [σ_naturality_apply, hN, ← K.source_end_cellTo, ← K.δ_two_square]
      exact app_map_map (by decide) K.square)
    ((δ_comp_σ_succ_apply (i := 0) _).trans (app_map_map (f := SimplexCategory.mkOfLe 0 1 _)
      (g := SimplexCategory.σ 2) (by decide) P).symm)
    ((δ_comp_σ_self_apply (i := 0) _).trans (app_map_map (f := SimplexCategory.mkOfLe 0 1 _)
      (g := SimplexCategory.σ 1) (by decide) P).symm)
    (K.square_source.trans (by
      rw [← hP]
      exact app_map_map_eq (by decide) P))
    (K.square_target.trans (by
      rw [← hP]
      exact app_map_map_eq (by decide) P))
  obtain ⟨w, hw⟩ := hΦ.exists_twoSimplex (x := (Φ.δ 2).app _ Θ) (y := (Φ _⦋2⦌).σ 0 P)
    (z := (Φ _⦋2⦌).σ 0 P)
    (by
      rw [← δ_naturality_apply, h₀]
      exact (app_map_map_eq_self (f := SimplexCategory.δ 2) (g := SimplexCategory.σ 1) (by decide)
        P).trans (δ_comp_σ_succ_apply (i := 0) P).symm)
    (by
      rw [← δ_naturality_apply, h₁]
      exact (app_map_map_eq_self (f := SimplexCategory.δ 2) (g := SimplexCategory.σ 2) (by decide)
        P).trans (δ_comp_σ_succ_apply (i := 0) P).symm)
    rfl ((Φ _⦋1⦌).σ 0 ((Φ _⦋1⦌).σ 0 ((Φ.δ 2).app _ P))) K.homotopy
    (by
      rw [σ_naturality_apply, σ_naturality_apply, hN, ← K.source_arrow]
      exact (K.end_homotopy 1).symm)
    (fun j => by
      fin_cases j
      · exact (δ_comp_σ_self_apply (i := 0) _).trans (σ_naturality_apply _ _ _).symm
      · exact (δ_comp_σ_succ_apply (i := 0) _).trans (σ_naturality_apply _ _ _).symm
      · exact ((δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans (congrArg _
          (δ_comp_σ_succ_apply (i := 0) _))).trans (((app_map_map (by decide) Θ).trans hf).symm))
    (fun j => by
      fin_cases j
      · exact K.homotopy_last.trans ((congrArg _ hP.symm).trans (σ_naturality_apply _ _ _).symm)
      · exact K.homotopy_long.trans ((congrArg _ hP.symm).trans (σ_naturality_apply _ _ _).symm)
      · exact K.homotopy_first.trans ((congrArg _ hl.symm).trans (app_map_map_eq (by decide) Θ)))
  refine ⟨(Φ.δ 3).app _ Θ, (Φ.δ 1).app _ Θ, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    (Φ.δ 1).app _ w, ?_, ?_, ?_⟩
  · rw [← δ_naturality_apply, h₁]
    exact app_map_map_eq_self (f := SimplexCategory.δ 3) (g := SimplexCategory.σ 2) (by decide) P
  · rw [← δ_naturality_apply, h₀]
    exact app_map_map_eq (by decide) P
  · exact (app_map_map (by decide) Θ).trans hf
  · rw [← K.δ_two_square, ← hl]
    exact app_map_map_eq (by decide) Θ
  · rw [← δ_naturality_apply, h₁]
    exact app_map_map_eq (by decide) P
  · rw [← δ_naturality_apply, h₀]
    exact app_map_map_eq_self (f := SimplexCategory.δ 1) (g := SimplexCategory.σ 1) (by decide) P
  · exact app_map_map_eq (by decide) Θ
  · rw [← K.δ_zero_square, ← hl]
    exact app_map_map_eq (by decide) Θ
  · rw [← δ_naturality_apply, hw]
    exact app_map_map_eq (by decide) Θ
  · rw [← δ_naturality_apply, hw]
    exact σ_naturality_apply _ _ _
  · rw [← δ_naturality_apply, hw]
    exact σ_naturality_apply _ _ _

/-- The morphism from the identity starts at the identity. -/
theorem source_cellFrom : (Φ _⦋1⦌).δ 1 K.cellFrom = (Φ.σ 0).app _ ((Φ _⦋0⦌).δ 1 v) := by
  rw [δ_naturality_apply, ← K.triangle_long]
  exact δ_comp_δ_apply (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl K.triangle

/-- The class of an edge with given ends in the homotopy category. -/
local notation "cls" => fun e => SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.toTruncated e)

/-- **The composite and the restriction**: let `c` be the morphism to `N` from its composite `p`
with the conjoint, and let `ψ` be a Cartesian morphism to `N` from its restriction `N'` along `v`.
Then `c` factors through `ψ`, and `ψ` through `c`, and the first factor has the second as a
retraction. -/
theorem exists_factorisations (hΦ : IsSegalFamily Φ) {p N N' : Φ _⦋1⦌ _⦋0⦌} (ψ : Edge N' N)
    (hψ : SSet.IsCartesianEdge (segalFamilyEnds Φ) ψ.edge) (hψ₀ : (Φ.δ 0).app _ ψ.edge = v)
    (hψ₁ : (Φ.δ 1).app _ ψ.edge = (Φ _⦋0⦌).σ 0 ((Φ.δ 1).app _ N)) (c : Edge p N)
    (E : Φ _⦋2⦌ _⦋1⦌) (hc : (Φ.δ 1).app _ E = c.edge) (h₀ : (Φ.δ 0).app _ E = K.cellTo)
    (h₂ : (Φ.δ 2).app _ E = (Φ _⦋1⦌).σ 0 N) (hE : (Φ _⦋2⦌).δ 0 E = (Φ.σ 1).app _ N) :
    ∃ (e : Edge p N') (g : Edge N' p),
      (segalFamilyEnds Φ).app _ e.edge = (Φ _⦋0⦌ ⊗ Φ _⦋0⦌ : SSet.{u}).σ 0
      ((segalFamilyEnds Φ).app _ p) ∧
      cls e ≫ cls ψ = cls c ∧ cls g ≫ cls c = cls ψ ∧ cls e ≫ cls g = 𝟙 _ := by
  obtain ⟨P, hPE⟩ : ∃ P, (Φ _⦋2⦌).δ 1 E = P := ⟨_, rfl⟩
  have hP : (Φ.δ 0).app _ P = K.arrow := by
    rw [← hPE, δ_naturality_apply, h₀, K.source_cellTo]
  have hPN : (Φ.δ 2).app _ P = N := by
    rw [← hPE, δ_naturality_apply, h₂]
    exact δ_comp_σ_succ_apply (i := 0) _
  have hp : (Φ.δ 1).app _ P = p := by
    rw [← hPE, δ_naturality_apply, hc, c.src_eq]
  obtain ⟨E', H, ⟨hE₁, hE₀, hE₂, hE₃⟩, ⟨hH₁, hH₀, hH₂, hH₃⟩, s, hs₂, hs₀, hs₁⟩ :=
    K.exists_cells hΦ P hP
  rw [hPN] at hE₀ hE₂
  rw [hp] at hH₁ hs₀ hs₁
  have hN' : (Φ.δ 0).app _ N' = (Φ _⦋0⦌).δ 1 v := by
    rw [← hψ₀, ← δ_naturality_apply, ψ.src_eq]
  -- the morphism of triangles over the Cartesian edge
  obtain ⟨G, hG₁, hG₀, hG₂, hG₃⟩ := hΦ.exists_edge (k := 0) ((Φ.σ 1).app _ N') P ψ.edge K.cellFrom
    (hψ₀.trans (K.source_end_cellFrom.symm.trans
      (congrArg (fun t => (Φ.map (Quiver.Hom.op t)).app _ K.cellFrom) (by decide))))
    (ψ.src_eq.trans (app_map_map_eq_self (f := SimplexCategory.mkOfLe 0 1 _)
      (g := SimplexCategory.σ 1) (by decide) N').symm)
    (ψ.tgt_eq.trans (hPN.symm.trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app firstEdge_zero _) P).symm))
    (by
      rw [K.source_cellFrom, ← hN']
      exact app_map_map_eq (by decide) N')
    (K.target_cellFrom.trans hP.symm)
  have hG₂' : (Φ.δ 2).app _ G = ψ.edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app firstEdge_zero _) G).symm.trans hG₂
  -- the restriction followed by the composition
  obtain ⟨w₁, hw₁⟩ := hΦ.exists_twoSimplex (x := G) (y := E) (z := (Φ.σ 1).app _ ψ.edge)
    (hG₀.trans hPE.symm)
    (by rw [hG₁, ← δ_naturality_apply, ψ.src_eq])
    (by rw [hE, ← δ_naturality_apply, ψ.tgt_eq])
    ((Φ _⦋1⦌).σ 1 ψ.edge) K.triangle
    (by
      rw [σ_naturality_apply, hψ₀]
      exact K.end_rev_triangle.symm)
    (fun j => by
      fin_cases j
      · exact (δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).trans
          ((congrArg _ ψ.tgt_eq).trans h₂.symm)
      · exact (δ_comp_σ_self_apply (i := 1) _).trans
          (app_map_map_eq_self (f := SimplexCategory.δ 2) (g := SimplexCategory.σ 1)
            (by decide) _).symm
      · exact (δ_comp_σ_succ_apply (i := 1) _).trans hG₂'.symm)
    (fun j => by
      fin_cases j
      · exact h₀.symm
      · exact K.triangle_long.trans ((congrArg _ hψ₀.symm).trans
          (app_map_map_eq (by decide) ψ.edge))
      · exact hG₃.symm)
  -- the composition followed by the restriction
  have hc' : (Φ _⦋1⦌).δ 0 ((Φ.δ 1).app _ E') = N := by
    rw [← δ_naturality_apply, hE₀, longEdge_σ_one]
  obtain ⟨t, ht₀, ht₁, ht⟩ := IsCartesianEdge.exists_two_simplex hψ ((Φ.δ 1).app _ E')
    (hc'.trans ψ.tgt_eq.symm) ((Φ _⦋0⦌ ⊗ Φ _⦋0⦌ : SSet.{u}).σ 0 ((segalFamilyEnds Φ).app _ ψ.edge))
    (δ_comp_σ_self_apply (i := 0) _) ((δ_comp_σ_succ_apply (i := 0) _).trans (Prod.ext
      (hψ₁.trans ((σ_naturality_apply _ _ _).symm.trans ((congrArg _ hE₂.symm).trans
        (app_map_map_eq (by decide) E')))) (hψ₀.trans (K.target_end_cellTo.symm.trans
          ((congrArg _ hE₃.symm).trans (app_map_map_eq (by decide) E'))))))
  have ht' : (Φ.δ 0).app _ t = (Φ _⦋0⦌).σ 0 v := (congrArg Prod.snd ht).trans (congrArg _ hψ₀)
  have he₀ : (Φ _⦋1⦌).δ 0 ((Φ _⦋1⦌).δ 2 t) = N' :=
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) t).trans
      ((congrArg _ ht₀).trans ψ.src_eq)
  have he₁ : (Φ _⦋1⦌).δ 1 ((Φ _⦋1⦌).δ 2 t) = p := by
    rw [← hp, ← hE₁, δ_naturality_apply, ← ht₁]
    exact δ_comp_δ_apply (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl t
  have he : (Φ.δ 0).app _ ((Φ _⦋1⦌).δ 2 t) = (Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).δ 1 v) := by
    rw [δ_naturality_apply, ht']
    exact δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) v
  obtain ⟨w₂, hw₂⟩ := hΦ.exists_twoSimplex (x := (Φ.σ 1).app _ ((Φ _⦋1⦌).δ 2 t)) (y := G) (z := H)
    (by rw [← δ_naturality_apply, he₀, hG₁]) (by rw [← δ_naturality_apply, he₁, hH₁])
    (hG₀.trans hH₀.symm) t ((Φ _⦋1⦌).σ 0 K.cellFrom)
    (by
      rw [ht', σ_naturality_apply, K.source_end_cellFrom])
    (fun j => by
      fin_cases j
      · exact ht₀.trans hG₂'.symm
      · exact ht₁.trans hH₂.symm
      · exact (app_map_map_eq_self (f := SimplexCategory.δ 2) (g := SimplexCategory.σ 1)
          (by decide) _).symm)
    (fun j => by
      fin_cases j
      · exact (δ_comp_σ_self_apply (i := 0) _).trans hG₃.symm
      · exact (δ_comp_σ_succ_apply (i := 0) _).trans hH₃.symm
      · exact (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans
          ((congrArg _ K.source_cellFrom).trans ((σ_naturality_apply _ _ _).symm.trans
            ((congrArg _ he.symm).trans (app_map_map_eq (f := SimplexCategory.σ 0)
              (g := SimplexCategory.δ 0) (by decide) ((Φ _⦋1⦌).δ 2 t))))))
  -- the two morphisms from the composite are homotopic
  obtain ⟨w₃, hw₃⟩ := hΦ.exists_twoSimplex (x := (Φ _⦋2⦌).σ 0 P) (y := E) (z := E')
    ((δ_comp_σ_self_apply (i := 0) _).trans hPE.symm)
    ((δ_comp_σ_succ_apply (i := 0) _).trans hE₁.symm) (hE.trans hE₀.symm)
    ((Φ _⦋1⦌).σ 0 ((Φ _⦋1⦌).σ 0 N)) ((Φ _⦋1⦌).σ 0 K.cellTo)
    (by
      have hN : (Φ.δ 0).app _ N = (Φ _⦋0⦌).δ 0 v := by
        rw [← ψ.tgt_eq, δ_naturality_apply, hψ₀]
      rw [σ_naturality_apply, σ_naturality_apply, σ_naturality_apply, K.source_end_cellTo, hN])
    (fun j => by
      fin_cases j
      · exact (δ_comp_σ_self_apply (i := 0) _).trans h₂.symm
      · exact (δ_comp_σ_succ_apply (i := 0) _).trans hE₂.symm
      · exact ((δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans (congrArg _
          ((δ_comp_σ_succ_apply (i := 0) _).trans hPN.symm))).trans (σ_naturality_apply _ _ _).symm)
    (fun j => by
      fin_cases j
      · exact (δ_comp_σ_self_apply (i := 0) _).trans h₀.symm
      · exact (δ_comp_σ_succ_apply (i := 0) _).trans hE₃.symm
      · exact ((δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans (congrArg _
          (K.source_cellTo.trans hP.symm))).trans (σ_naturality_apply _ _ _).symm)
  let e : Edge p N' := Edge.mk ((Φ _⦋1⦌).δ 2 t) he₁ he₀
  let g : Edge N' p := Edge.mk ((Φ.δ 1).app _ G) (by rw [← δ_naturality_apply, hG₁, longEdge_σ_one])
    (by rw [← δ_naturality_apply, hG₀, hp])
  let c' : Edge p N := Edge.mk ((Φ.δ 1).app _ E') (by rw [← δ_naturality_apply, hE₁, hp]) hc'
  let x : Edge p p := Edge.mk ((Φ.δ 1).app _ H) (by rw [← δ_naturality_apply, hH₁, longEdge_σ_one])
    (by rw [← δ_naturality_apply, hH₀, hp])
  -- the triangles in the homotopy category
  have key {a b d : Φ _⦋1⦌ _⦋0⦌} {f : Edge a b} {f' : Edge b d} {f'' : Edge a d}
      (T : f.CompStruct f' f'') : cls f ≫ cls f' = cls f'' :=
    Truncated.HomotopyCategory.homMk_comp_homMk T.toTruncated
  have hid (a : Φ _⦋1⦌ _⦋0⦌) : cls (Edge.id a) = 𝟙 _ := Truncated.HomotopyCategory.homMk_id _
  have hcc : cls c' = cls c := by
    have := key (f := Edge.id p) (f' := c) (f'' := c') (Edge.CompStruct.mk ((Φ.δ 1).app _ w₃)
      (by rw [← δ_naturality_apply, hw₃]
          exact (σ_naturality_apply _ _ _).trans (congrArg _ hp))
      (by rw [← δ_naturality_apply, hw₃]
          exact hc)
      (by rw [← δ_naturality_apply, hw₃]
          rfl))
    rw [← this, hid, Category.id_comp]
  refine ⟨e, g, ?_, ?_, ?_, ?_⟩
  · have h : (segalFamilyEnds Φ).app _ ((Φ _⦋1⦌).δ 2 t) = (Φ _⦋0⦌ ⊗ Φ _⦋0⦌ : SSet.{u}).σ 0
        ((Φ _⦋0⦌ ⊗ Φ _⦋0⦌ : SSet.{u}).δ 1 ((segalFamilyEnds Φ).app _ ψ.edge)) := by
      rw [δ_naturality_apply, ht]
      exact δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) _
    refine h.trans (congrArg _ ?_)
    rw [← he₁, δ_naturality_apply, h]
    exact (δ_comp_σ_succ_apply (i := 0) _).symm
  · rw [← hcc]
    exact key (Edge.CompStruct.mk t rfl ht₀ ht₁)
  · exact key (Edge.CompStruct.mk ((Φ.δ 1).app _ w₁)
      (by rw [← δ_naturality_apply, hw₁]
          rfl)
      (by rw [← δ_naturality_apply, hw₁]
          exact hc)
      (by rw [← δ_naturality_apply, hw₁]
          exact longEdge_σ_one _))
  · have h := key (f := x) (f' := Edge.id p) (f'' := Edge.id p) (Edge.CompStruct.mk s hs₂ hs₀ hs₁)
    rw [hid, Category.comp_id] at h
    rw [← h]
    exact key (Edge.CompStruct.mk ((Φ.δ 1).app _ w₂)
      (by rw [← δ_naturality_apply, hw₂]
          exact longEdge_σ_one _)
      (by rw [← δ_naturality_apply, hw₂]
          rfl)
      (by rw [← δ_naturality_apply, hw₂]
          rfl))

/-- If the underlying objects of arrows, given by `ev`, do not change under restriction, they do not
change under composition with a conjoint. -/
theorem exists_isInvertibleEdge_map (hΦ : IsSegalFamily Φ) {U : SSet.{u}} [Quasicategory U]
    (ev : Φ _⦋1⦌ ⟶ U) {p N N' : Φ _⦋1⦌ _⦋0⦌} (ψ : Edge N' N)
    (hψ : SSet.IsCartesianEdge (segalFamilyEnds Φ) ψ.edge) (hev : IsInvertibleEdge (ψ.map ev))
    (hψ₀ : (Φ.δ 0).app _ ψ.edge = v)
    (hψ₁ : (Φ.δ 1).app _ ψ.edge = (Φ _⦋0⦌).σ 0 ((Φ.δ 1).app _ N)) (c : Edge p N)
    (E : Φ _⦋2⦌ _⦋1⦌) (hc : (Φ.δ 1).app _ E = c.edge) (h₀ : (Φ.δ 0).app _ E = K.cellTo)
    (h₂ : (Φ.δ 2).app _ E = (Φ _⦋1⦌).σ 0 N) (hE : (Φ _⦋2⦌).δ 0 E = (Φ.σ 1).app _ N) :
    IsInvertibleEdge (c.map ev) ∧ ∃ e : Edge p N', IsInvertibleEdge (e.map ev) ∧
      (segalFamilyEnds Φ).app _ e.edge = (Φ _⦋0⦌ ⊗ Φ _⦋0⦌ : SSet.{u}).σ 0
      ((segalFamilyEnds Φ).app _ p) := by
  obtain ⟨e, g, he, h₁, h₂, h₃⟩ := K.exists_factorisations hΦ ψ hψ hψ₀ hψ₁ c E hc h₀ h₂ hE
  let M := Truncated.mapHomotopyCategory ((truncation 2).map ev)
  have : IsIso (M.map (cls ψ)) := (CoreKan.isInvertibleEdge_iff_isIso _).1 hev
  have h₁' : M.map (cls e) ≫ M.map (cls ψ) = M.map (cls c) := by rw [← M.map_comp, h₁]
  have h₂' : M.map (cls g) ≫ M.map (cls c) = M.map (cls ψ) := by rw [← M.map_comp, h₂]
  have h₃' : M.map (cls e) ≫ M.map (cls g) = 𝟙 _ := by rw [← M.map_comp, h₃, M.map_id]
  have hc' : IsIso (M.map (cls c)) := ⟨inv (M.map (cls ψ)) ≫ M.map (cls g),
    by rw [← h₁', Category.assoc, IsIso.hom_inv_id_assoc, h₃'],
    by rw [Category.assoc, h₂', IsIso.inv_hom_id]⟩
  have he' : IsIso (M.map (cls e)) := by
    rw [(IsIso.eq_comp_inv _).2 h₁']
    infer_instance
  exact ⟨(CoreKan.isInvertibleEdge_iff_isIso _).2 hc', e,
    (CoreKan.isInvertibleEdge_iff_isIso _).2 he', he⟩

/-- **The morphism from the composite of an arrow and a conjoint to the arrow** does not change the
underlying object. -/
theorem isInvertibleEdge_longEdge (hΦ : IsSegalFamily Φ)
    (h : InfinityCat.IsCartesianFibration (segalFamilyEnds Φ))
    {U : SSet.{u}} [Quasicategory U] (ev : Φ _⦋1⦌ ⟶ U)
    (hev : ∀ ψ : Φ _⦋1⦌ _⦋1⦌, SSet.IsCartesianEdge (segalFamilyEnds Φ) ψ →
      IsInvertibleEdge (Edge.mk' (ev.app _ ψ)))
    (N : Φ _⦋1⦌ _⦋0⦌) (E : Φ _⦋2⦌ _⦋1⦌) (h₀ : (Φ.δ 0).app _ E = K.cellTo)
    (h₂ : (Φ.δ 2).app _ E = (Φ _⦋1⦌).σ 0 N) (hE : (Φ _⦋2⦌).δ 0 E = (Φ.σ 1).app _ N) :
    IsInvertibleEdge (Edge.mk' (ev.app _ ((Φ.δ 1).app _ E))) := by
  have hN : (Φ _⦋0⦌).δ 0 v = (Φ.δ 0).app _ N := by
    have h' : (Φ _⦋0⦌).σ 0 ((Φ.δ 0).app _ N) = (Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).δ 0 v) := by
      rw [← K.source_end_cellTo, ← h₀, ← σ_naturality_apply, ← h₂]
      exact app_map_map_eq (by decide) E
    exact (δ_comp_σ_self_apply (i := 0) _).symm.trans
      ((congrArg ((Φ _⦋0⦌).δ 0) h'.symm).trans (δ_comp_σ_self_apply (i := 0) _))
  obtain ⟨ψ, hψN, hψe, hψ⟩ := h.2 N ((Φ _⦋0⦌).σ 0 ((Φ.δ 1).app _ N), v)
    (Prod.ext (δ_comp_σ_self_apply (i := 0) _) hN)
  rw [← isCartesianEdge_iff_isCoCartesianEdge_op] at hψ
  refine isInvertibleEdge_of_edge_eq ?_ (K.exists_isInvertibleEdge_map hΦ ev
    (Edge.mk ψ rfl hψN) hψ (isInvertibleEdge_of_edge_eq ?_ (hev ψ hψ)) (congrArg Prod.snd hψe)
    (congrArg Prod.fst hψe) (Edge.mk ((Φ.δ 1).app _ E) rfl (by
      rw [← δ_naturality_apply, hE, longEdge_σ_one]))
    E rfl h₀ h₂ hE).1
  · rfl
  · rfl

/-- **Restriction at the last end is composition with the conjoint.** -/
theorem exists_isInvertibleEdge_conjoint (hΦ : IsSegalFamily Φ) {U : SSet.{u}} [Quasicategory U]
    (ev : Φ _⦋1⦌ ⟶ U) (hev : ∀ a b, IsConservative ((arrowsBetween Φ a b).ι ≫ ev))
    (hev' : ∀ ψ : Φ _⦋1⦌ _⦋1⦌, SSet.IsCartesianEdge (segalFamilyEnds Φ) ψ →
      IsInvertibleEdge (Edge.mk' (ev.app _ ψ)))
    (ψ : Φ _⦋1⦌ _⦋1⦌) (hψ : SSet.IsCartesianEdge (segalFamilyEnds Φ) ψ)
    (hψ₁ : (Φ.δ 1).app _ ψ = (Φ _⦋0⦌).σ 0 ((Φ.δ 1).app _ ((Φ _⦋1⦌).δ 0 ψ)))
    (hψ₀ : (Φ.δ 0).app _ ψ = v) (P : Φ _⦋2⦌ _⦋0⦌) (hP₂ : (Φ.δ 2).app _ P = (Φ _⦋1⦌).δ 0 ψ)
    (hP₀ : (Φ.δ 0).app _ P = K.arrow) :
    ∃ e : Edge ((Φ.δ 1).app _ P) ((Φ _⦋1⦌).δ 1 ψ), IsInvertibleEdge e := by
  obtain ⟨E, -, ⟨hE₁, hE₀, hE₂, hE₃⟩, -⟩ := K.exists_cells hΦ P hP₀
  rw [hP₂] at hE₀ hE₂
  obtain ⟨-, e, he, he'⟩ := K.exists_isInvertibleEdge_map hΦ ev (Edge.mk' ψ) hψ
    (by
      refine isInvertibleEdge_of_edge_eq ?_ (hev' ψ hψ)
      rfl) hψ₀ hψ₁
    (Edge.mk ((Φ.δ 1).app _ E) (by rw [← δ_naturality_apply, hE₁]) (by
      rw [← δ_naturality_apply, hE₀, longEdge_σ_one]))
    E rfl hE₃ hE₂ hE₀
  let a := (Φ.δ 1).app _ ((Φ.δ 1).app _ P)
  let b := (Φ.δ 0).app _ ((Φ.δ 1).app _ P)
  let e' : (arrowsBetween Φ a b : SSet.{u}) _⦋1⦌ :=
    ⟨e.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) he'⟩
  have h' : IsInvertibleEdge (Edge.mk' e') := hev a b _ (by
    refine isInvertibleEdge_of_edge_eq ?_ he
    rfl)
  refine ⟨e, ?_⟩
  refine isInvertibleEdge_of_edge_eq ?_ (h'.map (arrowsBetween Φ a b).ι)
  rfl

end Companion

end Supplements

end
