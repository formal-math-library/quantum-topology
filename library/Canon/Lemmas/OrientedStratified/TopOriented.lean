/-
The orientation of the strata of top dimension.
-/
import Canon.AlgebraicTopology.TQFT.Defect.LocalModels
import Canon.Lemmas.OrientedStratified.Interior

/-!
# The orientation of the strata of top dimension

* `OrientedStratified.Stratification.isTopOriented_of_forall`: the condition is local.
* `OrientedStratified.Stratification.TopOrientedAt.map`, `.prodHalf`, `.rev`: it passes along
  isomorphisms, products with the half line and reversal.
-/

noncomputable section

namespace OrientedStratified.Stratification

open Set Filter Topology TopologicalSpace SignedModel

/-- At a point some chart of the top stratum is the restriction of an oriented chart. -/
def TopOrientedAt {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X : Type} [TopologicalSpace X]
    (S : Stratification C n X) (x : X) : Prop :=
  ∀ hx : x ∈ S.stratum n, ∃ e ∈ (S.strataAtlas n).charts, (⟨x, hx⟩ : S.stratum n) ∈ e.source ∧
    ∃ d ∈ S.orientation.charts, x ∈ d.source ∧ ∀ᶠ y : S.stratum n in 𝓝 ⟨x, hx⟩, d y = e y

/-- The pointwise condition gives the orientation of the top strata. -/
theorem isTopOriented_of_forall {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X : Type} [TopologicalSpace X]
    {S : Stratification C n X} (h : ∀ x, TopOrientedAt S x) : S.IsTopOriented := by
  intro e' he' x hx'
  obtain ⟨e, he, hx, d, hd, hdx, hde⟩ := h x.1 x.2
  have hτ := (S.strataAtlas n).compatible e he e' he'
  refine ⟨d.trans (e.symm.trans e'), MaximalAtlas.trans_mem S.orientation hd
    (smoothGroupoid_le_degreeGroupoid hτ), ⟨hdx, ?_, ?_⟩, ?_⟩
  · show d x ∈ e.target
    rw [hde.self_of_nhds]
    exact e.map_source hx
  · show e.symm (d x) ∈ e'.source
    rw [hde.self_of_nhds, e.left_inv hx]
    exact hx'
  · filter_upwards [hde, e.open_source.mem_nhds hx] with y hy hy'
    show e' (e.symm (d y)) = e' y
    rw [hy, e.left_inv hy']

/-- Isomorphisms carry the top orientation along. -/
theorem TopOrientedAt.map {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {S : Stratification C n X} {S' : Stratification C n Y} {f : X → Y} {x : X}
    (hf : S.IsOrientedIsoAt S' f x) (h : TopOrientedAt S x) : TopOrientedAt S' (f x) := by
  intro hy
  have hxs : x ∈ S.stratum n := (mem_stratum_iff hf.2.1.self_of_nhds n).1 hy
  obtain ⟨e, he, hx, d, hd, hdx, hde⟩ := h hxs
  obtain ⟨φ, hφ, c, hc, c', hc', hxc, hm, heq⟩ := hf.2.2 n hxs
  obtain ⟨b, hb, b', hb', hxb, hm', heq'⟩ := hf.1
  -- the charts of the target that correspond to `e` and `d`
  let e₂ := c'.trans (c.symm.trans e)
  let d₂ := b'.trans (b.symm.trans d)
  have hφx : φ ⟨x, hxs⟩ = (⟨f x, hy⟩ : S'.stratum n) := Subtype.ext hφ.self_of_nhds
  have hv : ∀ y ∈ c.source, c.symm (c' (φ y)) = y := fun y hy => by
    rw [show c' (φ y) = c y from heq hy, c.left_inv hy]
  have hw : ∀ y ∈ b.source, b.symm (b' (f y)) = y := fun y hy => by
    rw [show b' (f y) = b y from heq' hy, b.left_inv hy]
  refine ⟨e₂, MaximalAtlas.trans_mem _ hc' ((S.strataAtlas n).compatible c hc e he),
    ⟨hφx ▸ hm hxc, ?_, ?_⟩, d₂, MaximalAtlas.trans_mem _ hb' (S.orientation.compatible b hb d hd),
    ⟨hm' hxb, ?_, ?_⟩, ?_⟩
  · show c' _ ∈ c.target
    rw [← hφx, show c' (φ _) = c _ from heq hxc]
    exact c.map_source hxc
  · show c.symm (c' _) ∈ e.source
    rw [← hφx, hv _ hxc]
    exact hx
  · show b' (f x) ∈ b.target
    rw [show b' (f x) = b x from heq' hxb]
    exact b.map_source hxb
  · show b.symm (b' (f x)) ∈ d.source
    rw [hw x hxb]
    exact hdx
  · obtain ⟨ψ, hψ, hψx, hright, -⟩ :=
      MaximalAtlas.IsIsoAt.exists_inverse (⟨c, hc, c', hc', hxc, hm, heq⟩ :
        (S.strataAtlas n).IsIsoAt (S'.strataAtlas n) φ ⟨x, hxs⟩)
    rw [hφx] at hψ hψx hright
    have ht : Tendsto ψ (𝓝 (⟨f x, hy⟩ : S'.stratum n)) (𝓝 ⟨x, hxs⟩) := by
      simpa only [ContinuousAt, hψx] using hψ.continuousAt
    filter_upwards [hright, ht.eventually ((hφ.and hde).and
      ((c.open_source.eventually_mem hxc).and (continuous_subtype_val.continuousAt.eventually
        (b.open_source.eventually_mem hxb))))] with y hy hy'
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hy'
    have h5 : (y : Y) = f (ψ y : X) := by rw [← h1, hy]
    show d (b.symm (b' (y : Y))) = e (c.symm (c' y))
    rw [h5, hw _ h4, h2]
    conv_rhs => rw [← hy, hv _ h3]

/-- The product with the half line keeps the top orientation. -/
theorem TopOrientedAt.prodHalf {n : ℕ} {X : Type} [TopologicalSpace X]
    {S : Stratification fullSpace n X} {x : X} (h : TopOrientedAt S x) (t : (Ici 0 : Set ℝ)) :
    TopOrientedAt S.prodHalf (x, t) := by
  intro hp
  obtain ⟨e, he, hx, d, hd, hdx, hde⟩ := h (mem_stratumOf_prodSkeleton.1 hp)
  let ψ := prodStratumHomeomorph S.skeleton (Ici 0) n
  let A := (S.strataAtlas n).prod (Ici 0) (G' := smoothGroupoid (lastIn n (Ici (0 : ℝ))))
    fun _ => liftPartial_mem_smoothGroupoid (Ici 0)
  refine ⟨ψ.toOpenPartialHomeomorph.trans (MaximalAtlas.prodChart (Ici 0) e), ?_,
    ⟨trivial, ⟨hx, trivial⟩, trivial⟩, MaximalAtlas.prodChart (Ici 0) d,
    MaximalAtlas.prodChart_mem_prod (G' := degreeGroupoid (lastIn n (Ici (0 : ℝ)))) S.orientation
      (fun _ => liftPartial_mem_degreeGroupoid (Ici 0)) hd, ⟨⟨hdx, trivial⟩, trivial⟩, ?_⟩
  · show _ ∈ (A.comap ψ ψ.isLocalHomeomorph).charts
    unfold MaximalAtlas.comap
    exact MaximalAtlas.subset_generate _ _ ⟨_,
      MaximalAtlas.prodChart_mem_prod (S.strataAtlas n) _ he, fun q hq => hq.2, fun q _ => rfl⟩
  · filter_upwards [(continuous_fst.comp ψ.continuous).continuousAt.eventually hde] with y hy
    show (prodModel n (Ici 0)) (d y.1.1, y.1.2) = (prodModel n (Ici 0)) (e (ψ y).1, (ψ y).2)
    rw [show d y.1.1 = e (ψ y).1 from hy]
    rfl

/-- Reversing all orientations keeps the top orientation. -/
theorem TopOrientedAt.rev {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X : Type} [TopologicalSpace X]
    {S : Stratification C n X} {x : X} (h : TopOrientedAt S x) : TopOrientedAt S.rev x := by
  intro hx
  obtain ⟨e, he, hxe, d, hd, hdx, hde⟩ := h hx
  exact ⟨_, MaximalAtlas.trans_mem_push _ _ rfl rev_mem_smoothGroupoid he,
    ⟨hxe, trivial⟩, _,
    MaximalAtlas.trans_mem_push _ _ rfl rev_mem_degreeGroupoid hd,
    ⟨hdx, trivial⟩, hde.mono fun y hy => congrArg (fun q => (mulSign (-1)) q) hy⟩

/-- The condition holds at each point. -/
theorem IsTopOriented.topOrientedAt {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X : Type}
    [TopologicalSpace X] {S : Stratification C n X} (h : S.IsTopOriented) (x : X) :
    TopOrientedAt S x := fun hx =>
  let ⟨e, he, hxe⟩ := (S.strataAtlas n).exists_mem_source ⟨x, hx⟩
  ⟨e, he, hxe, h e he _ hxe⟩

/-- The condition at the image of a point gives it at the point. -/
theorem TopOrientedAt.of_map {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {S : Stratification C n X}
    {S' : Stratification C n Y} {f : X → Y} {x : X} (hf : S.IsOrientedIsoAt S' f x)
    (h : TopOrientedAt S' (f x)) : TopOrientedAt S x := by
  obtain ⟨φ, hφ, hφx, -, -⟩ := hf.exists_inverse
  exact hφx ▸ h.map hφ

end OrientedStratified.Stratification

end
