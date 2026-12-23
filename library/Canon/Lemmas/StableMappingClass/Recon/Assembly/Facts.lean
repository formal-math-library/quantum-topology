/-
The facts about the moduli spaces used for the reconstruction.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.VertexIntegrals

/-!
# Facts about the moduli spaces used for reconstruction

The reconstruction of semisimple theories uses the moduli spaces through the following facts:
the integrals pair perfectly, every component meets the boundary, the gluing map of the graph
without edges is the identity, push-forwards from the other graphs vanish on the smooth curves
and, in large genus, the classes `ψ₁^k`, `ψ₂^k`, `κ_k` are independent on the smooth curves with two
points.

## Main definitions

* `StableMappingClass.Recon.smoothInclusion M g n`: the inclusion of the smooth curves.
* `StableMappingClass.Recon.IntersectionFacts M`: the facts about integrals and gluing maps.
* `StableMappingClass.Recon.HasIndependentClasses M`: the independence in large genus.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

/-- The inclusion of the smooth curves, the complement of the boundary. -/
def smoothInclusion (M : ModuliIntersectionData.{1}) (g n : ℕ) :
    C(((M.toModularGluingData.boundary g n)ᶜ : Set (M.space g n)), M.space g n) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- **The facts**: integrals are multiplicative, vanish off the top degree and pair perfectly,
every component but the point `M(0, 3)` meets the boundary, the unstable spaces are empty, the
gluing map of a graph without edges is the identity and push-forwards from graphs with edges
vanish on the smooth curves. -/
structure IntersectionFacts (M : ModuliIntersectionData.{1}) : Prop extends IntegralFacts M where
  eq_zero_of_integral_mul : ∀ g n, 2 < 2 * g + n → ∀ x : ComplexCohomology (M.space g n),
    (∀ y, M.integral g n (x * y) = 0) → x = 0
  stable_of_nonempty : ∀ g n, Nonempty (M.space g n) → 2 < 2 * g + n
  exists_boundary_joined : ∀ g n, 3 < 3 * g + n → ∀ x : M.space g n,
    ∃ y ∈ M.toModularGluingData.boundary g n, Joined y x
  subsingleton_zero_three : Subsingleton (M.space 0 3)
  glueGraph_of_noEdge : ∀ g n (Γ : StableGraph g n), Γ.numEdges = 0 →
    ∀ x, HEq (M.glueGraph Γ x) (x ⟨0, Γ.numVertices_pos⟩)
  pullback_smoothInclusion_eq_zero : ∀ g n (Γ : StableGraph g n), Γ.numEdges ≠ 0 → ∀ α β,
    IsPushforward (M.glueGraph Γ) (M.productIntegral Γ.genus Γ.valence) (M.integral g n) α β →
      ComplexCohomology.pullback (smoothInclusion M g n) β = 0

/-- **Independence in large genus**: for every `k ≥ 1` there is a genus `G ≥ k` in which, on the
smooth curves with two points, `ψ₁^k` is no combination of `ψ₂^k` and `κ_k`. -/
def HasIndependentClasses (M : ModuliIntersectionData.{1}) : Prop :=
  ∀ k, 1 ≤ k → ∃ (G : ℕ) (h : 2 < 2 * G + 2), k ≤ G ∧ ∃ κ,
    IsPushforward (M.forget h) (M.integral G 3) (M.integral G 2)
        (M.psiClass (Fin.last 2) ^ (k + 1)) κ ∧
      ∀ a b c : ℂ, ComplexCohomology.pullback (smoothInclusion M G 2)
        (a • M.psiClass (0 : Fin 2) ^ k + b • M.psiClass (1 : Fin 2) ^ k + c • κ) = 0 → a = 0

end StableMappingClass.Recon
