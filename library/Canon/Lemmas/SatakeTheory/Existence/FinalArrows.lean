import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FinalUnique
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalTransport
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Maps of families from final arrows

Let `F : M ⟶ N` and `T : R ⟶ N` be maps over `S`, with `M` and `R` coCartesian fibrations, such
that `F` carries coCartesian edges to coCartesian edges of `N`.  An arrow `F m ⟶ T r` that is final
among those in its fibre is final among all vertical arrows.  So if there is one for each `r`, the
sources are the values of a map `R ⟶ M` over `S`: a right adjoint of `F` relative to `S`, defined
only on the values of `T` (compare Lurie, *Higher algebra*, Proposition 7.3.2.6).  It keeps a
coCartesian edge when the transport of the final arrow along it is final.

## Main results

* `SatakeTheory.exists_lift_square_of_first`: squares with one coCartesian side.
* `SatakeTheory.exists_transport_of_sources`: transport of vertical arrows.
* `SatakeTheory.isFinalOver_of_sources`: final arrows from those in the fibres.
* `SatakeTheory.exists_section_of_final`: the map.
* `SatakeTheory.isCoCartesianEdge_source_of_final`: its coCartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.vertArrows

noncomputable section

namespace SatakeTheory

variable {C M N R S T T₀ : SSet.{u}}

/-- From the end `0`: a square lifts when two sides, the square over a subobject and the end are
given, and the first of the sides is coCartesian. -/
theorem exists_lift_square_of_first {q : C ⟶ S} [InnerFibration q] (i : T₀ ⟶ T) [Mono i]
    (u : Fin 2 → (Δ[1] ⊗ T ⟶ C)) (c : Δ[1] ⊗ (Δ[1] ⊗ T₀) ⟶ C) (a : Δ[1] ⊗ T ⟶ C)
    (w : Δ[1] ⊗ (Δ[1] ⊗ T) ⟶ S)
    (hc : ∀ ε, (Δ[1] : SSet.{u}) ◁ endIncl ε T₀ ≫ c = (Δ[1] : SSet.{u}) ◁ i ≫ u ε)
    (hua : ∀ ε, endIncl 0 T ≫ u ε = endIncl ε T ≫ a)
    (hca : endIncl 0 _ ≫ c = (Δ[1] : SSet.{u}) ◁ i ≫ a)
    (hu : ∀ ε, u ε ≫ q = (Δ[1] : SSet.{u}) ◁ endIncl ε T ≫ w)
    (hcq : c ≫ q = (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ i) ≫ w)
    (haq : a ≫ q = endIncl 0 _ ≫ w)
    (hedge : ∀ k, IsCoCartesianEdge q (cylinderEdge (u 0) k)) :
    ∃ H : Δ[1] ⊗ (Δ[1] ⊗ T) ⟶ C, H ≫ q = w ∧
      (∀ ε, (Δ[1] : SSet.{u}) ◁ endIncl ε T ≫ H = u ε) ∧
        (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ i) ≫ H = c ∧ endIncl 0 _ ≫ H = a := by
  obtain ⟨g, hgu, hgc, hgq⟩ := exists_square_desc i u c q w hc hu hcq
  have hvert : ∀ b : (Δ[1] ⊗ T : SSet.{u}) _⦋0⦌, b ∈ (endsUnion i).obj (op ⦋0⦌) := fun b => by
    obtain ⟨ε, k, rfl⟩ := exists_endIncl_app_eq b
    exact ((endsUnion.ofEnd i ε).app _ k).2
  obtain ⟨H, hHA, hHa, hHq⟩ := exists_lift_homotopy_zero (p := q) (endsUnion i) hvert g a w
    (endsUnion.hom_ext _ (fun ε => by
      rw [endIncl_naturality_assoc, hgu, ← Category.assoc _ (endsUnion i).ι, endsUnion.ofEnd_ι,
        hua])
      (by
      rw [endIncl_naturality_assoc, hgc, ← Category.assoc _ (endsUnion i).ι,
        endsUnion.ofCylinder_ι, hca]))
    hgq haq
    (fun n b _ hb => by
      let k := T.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b.2
      have hfirst : stdSimplex.asOrderHom b.1 0 = 0 := by
        by_contra h
        have h₁ := Fin.eq_one_of_ne_zero _ h
        refine hb (Or.inl (Or.inr ⟨b.2, Prod.ext (asOrderHom_injective fun l => ?_) rfl⟩))
        exact (Fin.eq_one_of_ne_zero _ fun h₀ => h (le_antisymm
          (h₀ ▸ (stdSimplex.asOrderHom b.1).monotone (Fin.zero_le l)) (Fin.zero_le _))).symm
      have e : (⟨(Δ[1] ⊗ T : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b,
          hvert _⟩ : (endsUnion i : SSet.{u}) _⦋0⦌) = (endsUnion.ofEnd i 0).app _ k :=
        Subtype.ext (Prod.ext (asOrderHom_injective fun _ => hfirst) rfl :
          (Δ[1] ⊗ T : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b =
            (endIncl 0 T).app _ k)
      refine (congrArg (fun z => IsCoCartesianEdge q (cylinderEdge g z)) e).mpr ?_
      rw [← cylinderEdge_whiskerLeft, hgu]
      exact hedge k)
  refine ⟨H, hHq, fun ε => ?_, ?_, hHa⟩
  · rw [← endsUnion.ofEnd_ι i ε, whiskerLeft_comp_assoc, hHA, hgu]
  · rw [← endsUnion.ofCylinder_ι i, whiskerLeft_comp_assoc, hHA, hgc]

variable {q : N ⟶ S} {F : M ⟶ N} {G : R ⟶ N}

/-- Vertical arrows are transported along given transports of their two objects, when that of the
source is coCartesian. -/
theorem exists_transport_of_sources [InnerFibration q] {A K : SSet.{u}} (i : A ⟶ K) [Mono i]
    (a : K ⟶ vertArrows q F G) {H : Δ[1] ⊗ K ⟶ S} {g : Δ[1] ⊗ A ⟶ vertArrows q F G}
    (x₀ : Δ[1] ⊗ K ⟶ M) (x₁ : Δ[1] ⊗ K ⟶ R) (hx₀q : x₀ ≫ F ≫ q = H) (hx₁q : x₁ ≫ G ≫ q = H)
    (hg : g ≫ π₀ q F G ≫ F ≫ q = (Δ[1] : SSet.{u}) ◁ i ≫ H)
    (hx₀i : (Δ[1] : SSet.{u}) ◁ i ≫ x₀ = g ≫ π₀ q F G)
    (hx₁i : (Δ[1] : SSet.{u}) ◁ i ≫ x₁ = g ≫ π₁ q F G)
    (hx₀a : endIncl 0 K ≫ x₀ = a ≫ π₀ q F G) (hx₁a : endIncl 0 K ≫ x₁ = a ≫ π₁ q F G)
    (hg₀ : endIncl 0 A ≫ g = i ≫ a)
    (hx₀k : ∀ k, IsCoCartesianEdge q (F.app _ (cylinderEdge x₀ k))) :
    ∃ m : Δ[1] ⊗ K ⟶ vertArrows q F G, m ≫ π₀ q F G = x₀ ∧ m ≫ π₁ q F G = x₁ ∧
      (Δ[1] : SSet.{u}) ◁ i ≫ m = g ∧ endIncl 0 K ≫ m = a := by
  have hH : endIncl 0 K ≫ H = a ≫ π₀ q F G ≫ F ≫ q := by rw [← hx₀q, reassoc_of% hx₀a]
  obtain ⟨L, hLq, hLe, hLc, hLa⟩ := exists_lift_square_of_first (q := q) i
    ![x₀ ≫ F, x₁ ≫ G] (squareSwap A ≫ arrow g) (arrow a)
    ((Δ[1] : SSet.{u}) ◁ snd _ _ ≫ H)
    (fun ε => by
      rw [← Category.assoc, whiskerLeft_endIncl_squareSwap]
      match ε with
      | 0 =>
        change _ = _ ≫ x₀ ≫ F
        rw [endIncl_zero_arrow, reassoc_of% hx₀i]
      | 1 =>
        change _ = _ ≫ x₁ ≫ G
        rw [endIncl_one_arrow, reassoc_of% hx₁i])
    (fun ε => by
      match ε with
      | 0 =>
        change endIncl 0 _ ≫ x₀ ≫ F = _
        rw [endIncl_zero_arrow, reassoc_of% hx₀a]
      | 1 =>
        change endIncl 0 _ ≫ x₁ ≫ G = _
        rw [endIncl_one_arrow, reassoc_of% hx₁a])
    (by rw [← Category.assoc, endIncl_squareSwap, ← arrow_comp, ← arrow_comp, hg₀])
    (fun ε => by
      rw [← whiskerLeft_comp_assoc, lift_snd, whiskerLeft_id, Category.id_comp]
      match ε with
      | 0 =>
        change (x₀ ≫ F) ≫ q = H
        rw [Category.assoc, hx₀q]
      | 1 =>
        change (x₁ ≫ G) ≫ q = H
        rw [Category.assoc, hx₁q])
    (by
      rw [← whiskerLeft_comp_assoc, whiskerLeft_snd, whiskerLeft_comp_assoc, Category.assoc,
        arrow_comp_proj, hg]
      simp only [← Category.assoc]
      refine congrArg (· ≫ H) ?_
      refine congrArg (· ≫ (Δ[1] : SSet.{u}) ◁ i) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp)
    (by rw [← endIncl_naturality_assoc, hH, arrow_comp_proj])
    (fun k => by
      change IsCoCartesianEdge q (cylinderEdge (x₀ ≫ F) k)
      rw [cylinderEdge_comp]
      exact hx₀k k)
  obtain ⟨m, hm₀, hm₁, hma⟩ := exists_lift (q := q) (f₀ := F) (f₁ := G) x₀ x₁
    (squareSwap K ≫ L) (by rw [← Category.assoc, endIncl_squareSwap, hLe 0]; rfl)
    (by rw [← Category.assoc, endIncl_squareSwap, hLe 1]; rfl)
    (by
      rw [hx₀q, Category.assoc, hLq]
      simp only [← Category.assoc]
      refine congrArg (· ≫ H) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp)
  refine ⟨m, hm₀, hm₁, vertArrows.hom_ext ?_ ?_ ?_, vertArrows.hom_ext ?_ ?_ ?_⟩
  · rw [Category.assoc, hm₀, hx₀i]
  · rw [Category.assoc, hm₁, hx₁i]
  · rw [arrow_comp, hma, ← Category.assoc, squareSwap_naturality, Category.assoc, hLc,
      ← Category.assoc, squareSwap_squareSwap, Category.id_comp]
  · rw [Category.assoc, hm₀, hx₀a]
  · rw [Category.assoc, hm₁, hx₁a]
  · rw [arrow_comp, hma, ← Category.assoc, whiskerLeft_endIncl_squareSwap, hLa]

/-- Vertical arrows are transported when both their objects are, the source along edges with
coCartesian images. -/
theorem hasForwardTransport_of_sources [InnerFibration q] (hM : IsCoCartesianFibration (F ≫ q))
    (hR : IsCoCartesianFibration (G ≫ q))
    (hF : ∀ e, IsCoCartesianEdge (F ≫ q) e → IsCoCartesianEdge q (F.app _ e)) :
    HasForwardTransport (π₁ q F G ≫ G ≫ q)
      (IsTransportEdge (IsCoCartesianEdge (F ≫ q)) (IsCoCartesianEdge (G ≫ q))) := by
  rw [π₁_comp_eq]
  intro A K i _ a H g hH hg hg₀ hk
  obtain ⟨x₀, hx₀q, hx₀i, hx₀a, hx₀k⟩ := hM.hasForwardTransport i (a ≫ π₀ q F G) H (g ≫ π₀ q F G)
    (by rw [hH, Category.assoc]) (by rw [← hg, Category.assoc])
    (by rw [← Category.assoc, hg₀, Category.assoc])
    (fun k => by rw [cylinderEdge_comp]; exact (hk k).1)
  obtain ⟨x₁, hx₁q, hx₁i, hx₁a, hx₁k⟩ := hR.hasForwardTransport i (a ≫ π₁ q F G) H (g ≫ π₁ q F G)
    (by rw [hH, Category.assoc, π₁_comp_proj])
    (by rw [← hg, Category.assoc, π₁_comp_proj])
    (by rw [← Category.assoc, hg₀, Category.assoc])
    (fun k => by rw [cylinderEdge_comp]; exact (hk k).2)
  obtain ⟨m, hm₀, hm₁, hmi, hma⟩ := exists_transport_of_sources i a x₀ x₁ hx₀q hx₁q hg hx₀i
    hx₁i hx₀a hx₁a hg₀ fun k => hF _ (hx₀k k)
  refine ⟨m, by rw [← Category.assoc, hm₀, hx₀q], hmi, hma, fun k => ⟨?_, ?_⟩⟩
  · rw [← cylinderEdge_comp, hm₀]
    exact hx₀k k
  · rw [← cylinderEdge_comp, hm₁]
    exact hx₁k k

/-- **Final arrows from those in the fibres.** -/
theorem isFinalOver_of_sources [Quasicategory S] [InnerFibration q]
    (hM : IsCoCartesianFibration (F ≫ q)) (hR : IsCoCartesianFibration (G ≫ q))
    (hF : ∀ e, IsCoCartesianEdge (F ≫ q) e → IsCoCartesianEdge q (F.app _ e))
    {z : (vertArrows q F G) _⦋0⦌} (hz : IsFibrewiseFinalOver (π₁ q F G) (G ≫ q) z) :
    IsFinalOver (π₁ q F G) z := by
  have := hM.1
  have := hR.1
  have := quasicategory_of_innerFibration (G ≫ q)
  have := innerFibration_π₁ (q := q) (f₀ := F) (f₁ := G)
  exact isFinalOver_of_isFibrewiseFinalOver (hasForwardTransport_of_sources hM hR hF)
    hR.hasForwardTransport
    (fun w => ⟨by rw [σ_naturality_apply]; exact isCoCartesianEdge_σ_zero' hM.1 _,
      by rw [σ_naturality_apply]; exact isCoCartesianEdge_σ_zero' hR.1 _⟩)
    (fun _ h => h.2) hz

/-- **A map of families from final arrows**: if each value of `G` has a final arrow from a value
of `F` in its fibre, these arrows are the values of a family. -/
theorem exists_section_of_final [Quasicategory S] [InnerFibration q]
    (hM : IsCoCartesianFibration (F ≫ q)) (hR : IsCoCartesianFibration (G ≫ q))
    (hF : ∀ e, IsCoCartesianEdge (F ≫ q) e → IsCoCartesianEdge q (F.app _ e))
    (hfin : ∀ r : R _⦋0⦌, ∃ z, (π₁ q F G).app _ z = r ∧
      IsFibrewiseFinalOver (π₁ q F G) (G ≫ q) z) :
    ∃ σ : R ⟶ vertArrows q F G, σ ≫ π₁ q F G = 𝟙 R ∧
      ∀ r, IsFinalOver (π₁ q F G) (σ.app _ r) := by
  choose z hz hzf using hfin
  have hzf := fun r => isFinalOver_of_sources hM hR hF (hzf r)
  obtain ⟨σ, hσ, hσπ⟩ := IsFinalOver.exists_extension_vertices z (𝟙 R) hz fun _ b _ => hzf _
  exact ⟨σ, hσπ, fun r => hσ r ▸ hzf r⟩

/-- Of two families of final arrows with the same targets, the sources move along coCartesian
edges together. -/
theorem isCoCartesianEdge_source_of_final [Quasicategory S] [InnerFibration q]
    (hM : InnerFibration (F ≫ q)) (hR : InnerFibration (G ≫ q)) {K : SSet.{u}}
    {σ τ : K ⟶ vertArrows q F G} (h : σ ≫ π₁ q F G = τ ≫ π₁ q F G)
    (hσ : ∀ k, IsFinalOver (π₁ q F G) (σ.app _ k)) (hτ : ∀ k, IsFinalOver (π₁ q F G) (τ.app _ k))
    (e : K _⦋1⦌) (he : IsCoCartesianEdge (F ≫ q) ((σ ≫ π₀ q F G).app _ e)) :
    IsCoCartesianEdge (F ≫ q) ((τ ≫ π₀ q F G).app _ e) := by
  have := quasicategory_of_innerFibration (F ≫ q)
  have := quasicategory_of_innerFibration (G ≫ q)
  have := innerFibration_π₁ (q := q) (f₀ := F) (f₁ := G)
  obtain ⟨t, t₀, t₁, -, ht⟩ :=
    (areNaturallyEquivalentOver_of_isFinalOver h hσ hτ).exists_invertibleTransformation
  have := isCoCartesianEdge_app_end hM (t ≫ π₀ q F G) e
    (by rw [← Category.assoc, t₀]; exact he) fun k => ?_
  · rwa [← Category.assoc, t₁] at this
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact isCoCartesianEdge_of_isInvertibleEdge hM ((Edge.mk' _).map (π₀ q F G))
      ((isInvertibleEdge_iff_edge _).1 ((ht k).map (π₀ q F G)))

end SatakeTheory
