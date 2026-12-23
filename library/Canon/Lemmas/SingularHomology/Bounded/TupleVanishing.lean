/-
Vanishing of bounded invariant cocycles of a covering along covers with amenable images.
-/
import Canon.Lemmas.AlgebraicTopology.SimplexLift
import Canon.Lemmas.SingularHomology.Bounded.SmallCycles
import Canon.Lemmas.SingularHomology.Bounded.TupleDescent
import Mathlib.Analysis.Convex.PathConnected

/-!
# The vanishing theorem for covers with amenable images

Let `p : P → X` be the quotient map of a free properly discontinuous action and `F` a bounded
invariant cocycle on 4-tuples of points of `P`, evaluated on a singular simplex at the vertices of
a lift.  Let finitely many open sets cover `X`, the preimage of each being a union of disjoint open
translates with amenable stabilisers, no four of them meeting and no three meeting in `A`.  If `F`
vanishes on the tuples with two entries joined in the preimage of `A`, it kills every chain of
dimension three whose boundary lies in `A`.

Route: Gromov's vanishing theorem, in the form of a descent along the sheets for functions on
tuples, which needs only amenable images of the members of the cover.

## Main results

* `SingularSubdivision.linearCombination_vertices_eq_zero_of_sheets`: the vanishing.
-/

noncomputable section

open groupCohomology Set Topology

namespace SingularSubdivision

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]

/-- The tuple of the vertices of a singular simplex. -/
def vertexTuple {n : ℕ} (ρ : C(Splx n, P)) : Fin (n + 1) → P := fun i => ρ (stdSimplex.vertex i)

theorem vertexTuple_comp_face {n : ℕ} (ρ : C(Splx (n + 1), P)) (i : Fin (n + 2)) :
    vertexTuple (ρ.comp (face n i)) = vertexTuple ρ ∘ i.succAbove :=
  funext fun j => congrArg ρ (stdSimplex.map_vertex i.succAbove j)

variable {p : P → X} {Γ : Type*} [Group Γ] [MulAction Γ P]

/-- An invariant function at the vertices of lifts turns coboundaries of tuples into
coboundaries of cochains. -/
theorem cobdry_vertexTuple (hp : IsQuotientCoveringMap p Γ) {n : ℕ} {F : (Fin (n + 1) → P) → ℝ}
    (hF : ∀ (g : Γ) x, F (g • x) = F x) {liftF : C(Splx n, X) → C(Splx n, P)}
    (hliftF : ∀ σ t, p (liftF σ t) = σ t) (σ : C(Splx (n + 1), X)) (ρ : C(Splx (n + 1), P))
    (hρ : ∀ t, p (ρ t) = σ t) :
    cobdry X n (fun τ => F (vertexTuple (liftF τ))) σ = tupleCoboundary F (vertexTuple ρ) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨g, hg⟩ := hp.exists_smul_eq_of_stdSimplex_lifts (F := ρ.comp (face n i))
    (F' := liftF (σ.comp (face n i))) fun t => by
      rw [hliftF]
      exact (hρ _).symm
  have : vertexTuple (liftF (σ.comp (face n i))) = g • (vertexTuple ρ ∘ i.succAbove) := by
    rw [← vertexTuple_comp_face]
    exact funext fun j => hg _
  simp only [this, hF, zsmul_eq_mul]
  norm_num

/-- **The vanishing theorem for covers with amenable images**, for the cocycles that depend only
on the vertices of lifts. -/
theorem linearCombination_vertices_eq_zero_of_sheets (hp : IsQuotientCoveringMap p Γ)
    {A : Set X} {R : P → P → Prop} (hR : ∀ x y, JoinedIn (p ⁻¹' A) x y → R x y)
    {ι : Type*} [LinearOrder ι] [Fintype ι] (U : ι → Set X) (hU : ∀ a, IsOpen (U a))
    (hcover : ⋃ a, U a = univ) (𝒮 : ι → Set (Set P)) (hS : ∀ a, IsAmenableSheets Γ (𝒮 a))
    (hopen : ∀ a, ∀ s ∈ 𝒮 a, IsOpen s) (hunion : ∀ a, ⋃₀ 𝒮 a = p ⁻¹' U a)
    (h₄ : ∀ a b c d, b < a → c < b → d < c → U a ∩ U b ∩ U c ∩ U d = ∅)
    (hA : ∀ a b c, b < a → c < b → U a ∩ U b ∩ U c ∩ A = ∅)
    (F : (Fin 4 → P) → ℝ) (hF : IsBoundedInvariant Γ R F)
    (hcyc : ∀ x, tupleCoboundary F x = 0)
    (liftF : C(Splx 3, X) → C(Splx 3, P)) (hliftF : ∀ σ t, p (liftF σ t) = σ t)
    (c : SChain X 3) (hc : ∀ τ ∈ (sbdry X 2 c).support, range τ ⊆ A) :
    Finsupp.linearCombination ℤ (fun σ => F (vertexTuple (liftF σ))) c = 0 := by
  classical
  obtain ⟨G, hGinv, hGA, hGF⟩ := exists_tupleCoboundary_eq_of_isInSheet (Z := p ⁻¹' A) 𝒮 hS
    (fun a b c d h1 h2 h3 v va vb vc vd => by
      rw [hunion] at va vb vc vd
      exact notMem_empty (p v) (h₄ a b c d h1 h2 h3 ▸ ⟨⟨⟨va, vb⟩, vc⟩, vd⟩))
    (fun a b c h1 h2 v hv va vb vc => by
      rw [hunion] at va vb vc
      exact notMem_empty (p v) (hA a b c h1 h2 ▸ ⟨⟨⟨va, vb⟩, vc⟩, hv⟩))
    F hF hcyc
  have hex : ∀ {n : ℕ} (σ : C(Splx n, X)), ∃ ρ : C(Splx n, P), ∀ t, p (ρ t) = σ t := fun σ =>
    hp.isCoveringMap.exists_stdSimplex_lift hp.surjective σ
  choose lift₂ hlift₂ using fun τ : C(Splx 2, X) => hex τ
  have hpath : ∀ {n : ℕ}, IsPathConnected (univ : Set (Splx n)) := fun {n} => by
    have : PathConnectedSpace (Splx n) := isPathConnected_iff_pathConnectedSpace.1
      ((convex_stdSimplex ℝ (Fin (n + 1))).isPathConnected
        ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 1))).2⟩)
    exact isPathConnected_univ
  -- a simplex in `A` has pairwise related vertices in the preimage
  have hAR : ∀ {n : ℕ} (σ : C(Splx n, X)) (ρ : C(Splx n, P)), (∀ t, p (ρ t) = σ t) →
      range σ ⊆ A → (∀ i, vertexTuple ρ i ∈ p ⁻¹' A) ∧
        ∀ i j, R (vertexTuple ρ i) (vertexTuple ρ j) := by
    intro n σ ρ hρ hσ
    have hsub : range ρ ⊆ p ⁻¹' A := by
      rintro _ ⟨t, rfl⟩
      exact hσ ⟨t, (hρ t).symm⟩
    refine ⟨fun i => hsub ⟨_, rfl⟩, fun i j => hR _ _ (JoinedIn.mono ?_ hsub)⟩
    have himg := (hpath (n := n)).image ρ.continuous
    rw [image_univ] at himg
    exact himg.joinedIn _ ⟨_, rfl⟩ _ ⟨_, rfl⟩
  refine linearCombination_eq_zero_of_isSmall (𝒰 := range U) (B := A)
    (G := fun τ => G (vertexTuple (lift₂ τ))) ?_ ?_ ?_ ?_ ?_ c hc
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hcover.symm.subset (mem_univ x))
    exact mem_biUnion (mem_range_self a) (by rwa [(hU a).interior_eq])
  · exact fun σ hσ => hF.eq_zero _ ⟨0, 1, by decide, (hAR σ _ (hliftF σ) hσ).2 0 1⟩
  · intro σ
    obtain ⟨ρ, hρ⟩ := hex σ
    rw [cobdry_vertexTuple hp hF.map_smul hliftF σ ρ hρ, hcyc]
  · intro σ hσ
    exact hGA _ (hAR σ _ (hlift₂ σ) hσ).1 (hAR σ _ (hlift₂ σ) hσ).2
  rintro σ ⟨_, ⟨a, rfl⟩, hσ⟩
  rw [cobdry_vertexTuple hp hGinv hlift₂ σ _ (hliftF σ)]
  refine hGF _ ⟨a, ?_⟩
  -- the lift lies in one sheet
  have hsub : range (liftF σ) ⊆ ⋃₀ 𝒮 a := by
    rintro _ ⟨t, rfl⟩
    rw [hunion]
    exact hσ ⟨t, (hliftF σ t).symm⟩
  obtain ⟨s, hs, hv⟩ := hsub ⟨stdSimplex.vertex 0, rfl⟩
  refine ⟨s, hs, fun i => ?_⟩
  have hconn :=
    (hpath (n := 3)).isConnected.isPreconnected.image _ (liftF σ).continuous.continuousOn
  rw [image_univ] at hconn
  refine hconn.subset_left_of_subset_union (hopen a s hs)
    (isOpen_sUnion fun t (ht : t ∈ 𝒮 a \ {s}) => hopen a t ht.1)
    (disjoint_sUnion_right.2 fun t ht => disjoint_left.2 fun x hxs hxt =>
      ht.2 ((hS a).eq_of_mem s hs t ht.1 x hxs hxt).symm)
    (fun x hx => ?_) 
    ⟨liftF σ (stdSimplex.vertex 0), mem_range_self (stdSimplex.vertex 0), hv⟩
    (mem_range_self (stdSimplex.vertex i))
  obtain ⟨t, ht, hxt⟩ := hsub hx
  by_cases h : t = s
  · exact Or.inl (h ▸ hxt)
  · exact Or.inr ⟨t, ⟨ht, h⟩, hxt⟩

end SingularSubdivision
