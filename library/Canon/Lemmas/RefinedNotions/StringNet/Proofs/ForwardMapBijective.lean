import Canon.Lemmas.RefinedNotions.StringNet.Cleaning
import Canon.Lemmas.RefinedNotions.StringNet.ForwardBijective
import Canon.Lemmas.RefinedNotions.StringNet.Proofs.CappedUncapped
import Canon.Lemmas.RefinedNotions.StringNet.Proofs.UncappedCapped

/-!
# String nets with one leg at every boundary circle and string nets with marked points

A disc is glued to every boundary circle of a surface. The string nets of the surface with one leg
at every circle are the string nets of the surface with the discs that leave the centres of the
discs.

## Main results

* `RefinedNotions.StringNet.IsFilling.forwardMap_bijective`: the isomorphism.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set Filter
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

universe w s t v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [Linear k C] [PivotalCategoryB C] {S : Type s} [TopologicalSpace S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {T : Type t} [TopologicalSpace T]
  [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type}
  [Fintype A] {c : Collars σ A} {τ : SurfaceOrientation T} {ι : S → T} {h : A → ℂ → T} {Y : A → C}
  {W : A → CircleValue C}

namespace IsFilling

variable (H : IsFilling c τ ι h) (hW : ∀ a, (W a).points = [(1 / 2, Y a)])

open scoped Classical in
/-- **The string nets with one leg at every boundary circle** are the string nets with marked
points. -/
theorem forwardMap_bijective (hC : IsUnitCentral C) : Function.Bijective (H.forwardMap k hW) := by
  have := τ.t2Space
  -- changes of the height that push more and more away from the marked points
  choose f hf hid hle hpos using fun n : ℕ => exists_lift (-n)
  choose s t hid using hid
  have hev : ∀ m : ℝ, ∀ᶠ n in atTop, 0 < f n m := fun m => by
    filter_upwards [eventually_ge_atTop ⌈-m⌉₊] with n hn
    exact (hpos n).trans_le ((f n).monotone (by linarith [Nat.ceil_le.1 hn]))
  -- the graphs after these changes
  have hP : (range fun a => ray h a 0) = range fun a => h a squareCentre := by simp_rw [ray_zero]
  have key : ∀ P : Set T, (range fun a => ray h a 0) = P → ∀ (n : ℕ)
      (G : MarkedGraph τ P (ray h) fun a => (Y a)ᘁ),
      ∃ G' : MarkedGraph τ P (ray h) fun a => (Y a)ᘁ,
        G'.1.toGraphData = mapData (fill ι (c.shift (f n))) G.1.toGraphData ∧
          markedMk k G' = markedMk k G := by
    rintro _ rfl n G
    exact H.exists_markedMk_eq hC (fun _ => (hf n).hasPieces) (fun _ => hid n) (ray_zero h) G
  choose G' hG' hmk using key _ hP
  have hclean : ∀ G, ∀ᶠ n in atTop, IsClean h (G' n G).1.toGraphData := fun G => by
    obtain ⟨m, hm⟩ := H.exists_isClean G
    filter_upwards [hev m] with n hn
    rw [hG']
    exact hm _ hn
  refine H.bijective_forwardMap_of_eventually hW (fun n G =>
    if hG : IsClean h (G' n G).1.toGraphData then SpaceWithLegs.mk k (H.uncapped hW (G' n G) hG)
    else 0) (fun l x G L g y hg hy ha h0 => ?_) (fun Γ => ?_) fun G => ?_
  · obtain ⟨m, hm⟩ := H.exists_disjoint
      (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hg)).isClosed
      (disjoint_left.2 fun z ⟨w, hw, e⟩ => e ▸ hg.mapsTo hw)
    filter_upwards [eventually_all.2 fun i => hclean (G i), hev m] with n h1 h2
    obtain ⟨e, he, hee, -⟩ := keeps_heightMap (c := c) hC H.isSurfaceEmbedding H.range_eq.subset
      (hP ▸ isLocalIn_markedClass (k := k) (V := fun a => (Y a)ᘁ) (finite_range _)
        fun a => mem_range_self a) (fun _ => (hf n).hasPieces) fun _ => hid n
    simp only [dif_pos (h1 _)]
    refine H.sum_uncapped hW k h1 (g := e ∘ g) ((he.disc hg).mono (subset_univ _)) (fun a => ?_)
      (fun i => ?_) (fun i j => ?_) h0
    · rw [image_comp, hee]
      exact hm _ h2 a
    · rw [hG', ← hee]
      exact HasValue.mapData e.injective (hy i)
    · rw [image_comp, hG', hG', ← hee]
      exact AgreeOutside.mapData (ha i j)
  · filter_upwards [hclean (H.capped hW Γ), hev (-2)] with n h1 h2
    rw [dif_pos h1]
    exact H.mk_uncapped_capped hW (hf n) (hle n) h2 (hG' n _) h1 hC
  · obtain ⟨n, hn⟩ := (hclean G).exists
    exact ⟨SpaceWithLegs.mk k (H.uncapped hW (G' n G) hn), (H.forwardMap_mk k hW _).trans
      ((H.markedMk_capped_uncapped hW _ hn hC).trans (hmk n G))⟩

end IsFilling

end RefinedNotions.StringNet
