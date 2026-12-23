import Canon.Lemmas.RefinedNotions.StringNet.Cap

/-!
# When the map to the string nets with marked points is bijective

The string nets with one leg at every boundary circle map to the string nets with marked points. The
way back is given by a sequence of maps of graphs. Each of them is right only for graphs that are
simple enough near the marked points, and every graph is so for almost all members of the sequence.

## Main results

* `RefinedNotions.StringNet.IsFilling.bijective_forwardMap_of_eventually`: such a sequence is enough.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set Filter
open BordismPresentation.StringNet BordismPresentation.StringNets Published5.StringNet
open scoped Manifold

universe w s t v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [Linear k C] [PivotalCategoryB C] {S : Type s} [TopologicalSpace S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {T : Type t} [TopologicalSpace T]
  [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type}
  [Fintype A] {c : Collars σ A} {τ : SurfaceOrientation T} {ι : S → T} {h : A → ℂ → T} {Y : A → C}
  {W : A → CircleValue C}

/-- **A way back in the limit** is enough for the isomorphism. -/
theorem IsFilling.bijective_forwardMap_of_eventually (H : IsFilling c τ ι h)
    (hW : ∀ a, (W a).points = [(1 / 2, Y a)])
    (F : ℕ → MarkedGraph τ (range fun a => h a squareCentre) (ray h) (fun a => (Y a)ᘁ) →
      SpaceWithLegs k σ c.interior (c.value W))
    (hnull : ∀ (n : ℕ) (x : Fin n → k)
      (G : Fin n → MarkedGraph τ (range fun a => h a squareCentre) (ray h) fun a => (Y a)ᘁ)
      (L : List (Leg C)) (g : ℂ → T) (y : Fin n → (𝟙_ C ⟶ legsObj L)),
      IsEmbeddedDisc τ (range fun a => h a squareCentre)ᶜ g →
      (∀ i, HasValue (G i).1.toGraphData g unitSquare L (y i)) →
      (∀ i j, (G i).1.AgreeOutside (G j).1.toGraphData (g '' unitSquare)) →
      ∑ i, x i • y i = 0 → ∀ᶠ m in atTop, ∑ i, x i • F m (G i) = 0)
    (hmk : ∀ Γ, ∀ᶠ m in atTop, F m (H.capped hW Γ) = SpaceWithLegs.mk k Γ)
    (hrange : ∀ G, markedMk k G ∈ LinearMap.range (H.forwardMap k hW)) :
    Function.Bijective (H.forwardMap k hW) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    have hx : Finsupp.lmapDomain k k (H.capped hW) x ∈ markedNull k τ
        (range fun a => h a squareCentre) (ray h) fun a => (Y a)ᘁ :=
      (Submodule.Quotient.mk_eq_zero _).1 hx
    have h0 : ∀ᶠ m in atTop,
        Finsupp.linearCombination k (F m) (Finsupp.lmapDomain k k (H.capped hW) x) = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨n, x, G, L, g, y, hg, hy, ha, hs, rfl⟩
        filter_upwards [hnull n x G L g y hg hy ha hs] with m hm
        simpa using hm
      · simp
      · intro x y _ _ hx hy
        filter_upwards [hx, hy] with m hx hy
        rw [map_add, hx, hy, add_zero]
      · intro r x _ hx
        filter_upwards [hx] with m hx
        rw [map_smul, hx, smul_zero]
    have h1 : ∀ᶠ m in atTop, ∀ Γ ∈ x.support, F m (H.capped hW Γ) = SpaceWithLegs.mk k Γ :=
      (x.support.eventually_all).2 fun Γ _ => hmk Γ
    obtain ⟨m, h0, h1⟩ := (h0.and h1).exists
    rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain,
      Finsupp.linearCombination_apply, Finsupp.sum] at h0
    refine Eq.trans ?_ h0
    conv_lhs => rw [← x.sum_single, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun Γ hΓ => ?_
    rw [Function.comp_apply, h1 Γ hΓ, ← Finsupp.smul_single_one, map_smul]
    rfl
  · refine LinearMap.range_eq_top.1 (top_le_iff.1 fun y _ => ?_)
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    induction y using Finsupp.induction_linear with
    | zero =>
      rw [map_zero]
      exact zero_mem _
    | add x y hx hy =>
      rw [map_add]
      exact add_mem (hx trivial) (hy trivial)
    | single G r =>
      rw [← Finsupp.smul_single_one, map_smul]
      exact Submodule.smul_mem _ r (hrange G)

end RefinedNotions.StringNet
