/-
One-point compactifications and their smash products.
-/
import Canon.Topology.Constructions.SmashProduct
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Smashing two one-point compactifications

Suppose that `A` and `B` are Hausdorff, that `C` is locally compact Hausdorff, and that
`g : A × B ≃ₜ C` is a homeomorphism.  With infinity as the base point of every one-point
compactification, `g` extends to a homeomorphism between the smash product of those of `A` and
`B` and that of `C`.  The extension respects homeomorphisms of `A`, `B` and `C` that are
compatible with `g`.

## Main definitions

* `OnePoint.prodExt g`: the extension of `g : A × B → C` to pairs of points of the one-point
  compactifications which is `∞` as soon as one coordinate is.
* `OnePoint.smashEquiv g`, `OnePoint.smashHomeomorph g`: the resulting bijection, respectively
  homeomorphism, from the smash product to the one-point compactification of `C`.
-/

open Filter Topology Set

namespace OnePoint

variable {A B C : Type*}

/-- The extension of `g : A × B → C` to pairs of points of the one-point compactifications:
it equals `g` where both coordinates are finite, and `∞` elsewhere. -/
def prodExt (g : A × B → C) (w : OnePoint A × OnePoint B) :
    OnePoint C :=
  w.1.elim ∞ fun a => w.2.elim ∞ fun b => (g (a, b) : OnePoint C)

/-- The extension `prodExt g` restricts to `g` on finite points. -/
@[simp]
theorem prodExt_coe (g : A × B → C) (a : A) (b : B) :
    prodExt g ((a : OnePoint A), (b : OnePoint B)) =
      (g (a, b) : OnePoint C) :=
  rfl

/-- The value of `prodExt g` is `∞` at each pair with an infinite coordinate. -/
theorem prodExt_of_eq_infty (g : A × B → C)
    {w : OnePoint A × OnePoint B} (hw : w.1 = ∞ ∨ w.2 = ∞) :
    prodExt g w = ∞ := by
  obtain ⟨u, v⟩ := w
  cases u using OnePoint.rec with
  | infty => rfl
  | coe a =>
    cases v using OnePoint.rec with
    | infty => rfl
    | coe b => exact False.elim (hw.elim (coe_ne_infty a) (coe_ne_infty b))

/-- The value of `prodExt g` is `∞` only at pairs with an infinite coordinate. -/
theorem prodExt_eq_infty_iff (g : A × B → C)
    {w : OnePoint A × OnePoint B} :
    prodExt g w = ∞ ↔ w.1 = ∞ ∨ w.2 = ∞ := by
  refine ⟨fun hg => ?_, prodExt_of_eq_infty g⟩
  obtain ⟨u, v⟩ := w
  cases u using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe a =>
    cases v using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe b => exact False.elim (coe_ne_infty (g (a, b)) hg)

/-- A pair with an infinite coordinate is collapsed to the base point of the smash product. -/
theorem smashMk_eq_base_of_eq_infty {u : OnePoint A} {v : OnePoint B}
    (huv : u = ∞ ∨ v = ∞) :
    SmashProduct.mk (∞ : OnePoint A) (∞ : OnePoint B) u v =
      SmashProduct.base ∞ ∞ :=
  Quot.sound ⟨huv, Or.inr rfl⟩

/-- The bijection from the smash product of the one-point compactifications of `A` and `B` to
the one-point compactification of `C` that comes from a bijection `g : A × B ≃ C`.  Classes of
finite pairs are mapped by `g`, and the base point is mapped to `∞`. -/
def smashEquiv (g : A × B ≃ C) :
    SmashProduct (∞ : OnePoint A) (∞ : OnePoint B) ≃
      OnePoint C where
  toFun :=
    Quot.lift (prodExt g) fun _ _ hr => by
      exact (prodExt_of_eq_infty g hr.1).trans (prodExt_of_eq_infty g hr.2).symm
  invFun z := z.elim (SmashProduct.base ∞ ∞) fun c =>
    SmashProduct.mk ∞ ∞ ((g.symm c).1 : OnePoint A) ((g.symm c).2 : OnePoint B)
  left_inv := by
    rintro ⟨u, v⟩
    cases u using OnePoint.rec with
    | infty =>
      exact (smashMk_eq_base_of_eq_infty (u := (∞ : OnePoint A)) (v := v) (Or.inl rfl)).symm
    | coe a =>
      cases v using OnePoint.rec with
      | infty =>
        exact (smashMk_eq_base_of_eq_infty (u := (a : OnePoint A)) (v := (∞ : OnePoint B))
          (Or.inr rfl)).symm
      | coe b =>
        exact congrArg (fun q : A × B => SmashProduct.mk (∞ : OnePoint A) (∞ : OnePoint B)
          (q.1 : OnePoint A) (q.2 : OnePoint B)) (g.symm_apply_apply (a, b))
  right_inv := by
    intro z
    cases z using OnePoint.rec with
    | infty => rfl
    | coe c => exact congrArg (fun d : C => (d : OnePoint C)) (g.apply_symm_apply c)

variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

/-- If `A` and `B` are Hausdorff and `g : A × B ≃ₜ C` is a homeomorphism, then its extension
`prodExt g` is continuous. -/
theorem continuous_prodExt [T2Space A] [T2Space B]
    (g : A × B ≃ₜ C) : Continuous (prodExt g) := by
  -- First the pairs with an infinite coordinate.
  have far : ∀ w : OnePoint A × OnePoint B, (w.1 = ∞ ∨ w.2 = ∞) →
      ContinuousAt (prodExt g) w := by
    intro w hw
    rw [ContinuousAt, prodExt_of_eq_infty g hw, hasBasis_nhds_infty.tendsto_right_iff]
    rintro Q ⟨-, hQ⟩
    -- The two projections of the preimage of `Q` lie in compact sets `L` and `M`.
    obtain ⟨L, hL, hQL⟩ : ∃ L : Set A, IsCompact L ∧ ∀ a b, g (a, b) ∈ Q → a ∈ L :=
      ⟨_, hQ.image (continuous_fst.comp g.symm.continuous), fun a b hab =>
        ⟨g (a, b), hab, congrArg Prod.fst (g.symm_apply_apply (a, b))⟩⟩
    obtain ⟨M, hM, hQM⟩ : ∃ M : Set B, IsCompact M ∧ ∀ a b, g (a, b) ∈ Q → b ∈ M :=
      ⟨_, hQ.image (continuous_snd.comp g.symm.continuous), fun a b hab =>
        ⟨g (a, b), hab, congrArg Prod.snd (g.symm_apply_apply (a, b))⟩⟩
    have avoid : ∀ᶠ q in 𝓝 w, q.1 ∉ ((↑) '' L : Set (OnePoint A)) ∨
        q.2 ∉ ((↑) '' M : Set (OnePoint B)) := by
      rcases hw with hu | hv
      · have hN : ((↑) '' L : Set (OnePoint A))ᶜ ∈ 𝓝 w.1 := by
          rw [hu]
          exact (isOpen_compl_image_coe.2 ⟨hL.isClosed, hL⟩).mem_nhds infty_notMem_image_coe
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hN] with q hq
        exact Or.inl hq
      · have hN : ((↑) '' M : Set (OnePoint B))ᶜ ∈ 𝓝 w.2 := by
          rw [hv]
          exact (isOpen_compl_image_coe.2 ⟨hM.isClosed, hM⟩).mem_nhds infty_notMem_image_coe
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hN] with q hq
        exact Or.inr hq
    filter_upwards [avoid] with ⟨u, v⟩ huv
    cases u using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe a =>
      cases v using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe b =>
        refine Or.inl ⟨g (a, b), fun hab => ?_, rfl⟩
        rcases huv with hu | hv
        · exact hu ⟨a, hQL a b hab, rfl⟩
        · exact hv ⟨b, hQM a b hab, rfl⟩
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨u, v⟩
  cases u using OnePoint.rec with
  | infty => exact far _ (Or.inl rfl)
  | coe a =>
    cases v using OnePoint.rec with
    | infty => exact far _ (Or.inr rfl)
    | coe b =>
      -- Neighbourhoods of a finite pair come from neighbourhoods in `A × B`.
      have hnhds : 𝓝 ((a : OnePoint A), (b : OnePoint B)) =
          map (fun q : A × B => ((q.1 : OnePoint A), (q.2 : OnePoint B))) (𝓝 (a, b)) := by
        rw [nhds_prod_eq, nhds_prod_eq, nhds_coe_eq, nhds_coe_eq, prod_map_map_eq]
      rw [ContinuousAt, hnhds, tendsto_map'_iff]
      exact (continuous_coe.comp g.continuous).tendsto (a, b)

/-- The smash product of two one-point compactifications is a quotient of their product, hence
compact whenever the product is. -/
instance [CompactSpace (OnePoint A × OnePoint B)] : CompactSpace
    (SmashProduct (∞ : OnePoint A) (∞ : OnePoint B)) :=
  inferInstanceAs <| CompactSpace (Quot _)

/-- The homeomorphism from the smash product of the one-point compactifications of `A` and `B`
to the one-point compactification of `C` that comes from a homeomorphism `g : A × B ≃ₜ C`.  Here
all three spaces are Hausdorff and `C` is locally compact. -/
def smashHomeomorph [T2Space A] [T2Space B] [T2Space C]
    [WeaklyLocallyCompactSpace C] (g : A × B ≃ₜ C) :
    SmashProduct (∞ : OnePoint A) (∞ : OnePoint B) ≃ₜ OnePoint C :=
  Continuous.homeoOfEquivCompactToT2 (f := smashEquiv g.toEquiv) <|
    continuous_quot_lift _ <| continuous_prodExt g

section

variable [T2Space A] [T2Space B] [T2Space C]
variable [WeaklyLocallyCompactSpace C] (g : A × B ≃ₜ C)

/-- The homeomorphism `smashHomeomorph g` acts as `g` on classes of finite pairs. -/
@[simp]
theorem smashHomeomorph_mk_coe (a : A) (b : B) :
    smashHomeomorph g
        (SmashProduct.mk ∞ ∞ (a : OnePoint A) (b : OnePoint B)) =
      (g (a, b) : OnePoint C) :=
  rfl

/-- The homeomorphism `smashHomeomorph g` is induced by `prodExt g`. -/
theorem smashHomeomorph_mk (u : OnePoint A) (v : OnePoint B) :
    smashHomeomorph g (SmashProduct.mk ∞ ∞ u v) =
      prodExt g (u, v) :=
  rfl

/-- The class of a pair with an infinite coordinate is mapped to `∞` by `smashHomeomorph g`. -/
theorem smashHomeomorph_mk_of_eq_infty
    {u : OnePoint A} {v : OnePoint B} (huv : u = ∞ ∨ v = ∞) :
    smashHomeomorph g (SmashProduct.mk ∞ ∞ u v) = ∞ :=
  (smashHomeomorph_mk g u v).trans (prodExt_of_eq_infty g huv)

/-- The homeomorphism `smashHomeomorph g` preserves base points. -/
@[simp]
theorem smashHomeomorph_base :
    smashHomeomorph g (SmashProduct.base ∞ ∞) = ∞ :=
  rfl

/-- The inverse of `smashHomeomorph g` maps a finite point `c` to the class of `g.symm c`. -/
@[simp]
theorem smashHomeomorph_symm_coe (c : C) :
    (smashHomeomorph g).symm (c : OnePoint C) =
      SmashProduct.mk ∞ ∞
        ((g.symm c).1 : OnePoint A) ((g.symm c).2 : OnePoint B) :=
  rfl

/-- The inverse of `smashHomeomorph g` preserves base points as well. -/
@[simp]
theorem smashHomeomorph_symm_infty :
    (smashHomeomorph g).symm (∞ : OnePoint C) =
      SmashProduct.base ∞ ∞ :=
  rfl

/-- When `A` and `B` are locally compact Hausdorff, the pairs collapsed to the base point of the
smash product are exactly those with an infinite coordinate. -/
theorem smashMk_eq_base_iff
    [WeaklyLocallyCompactSpace A] [WeaklyLocallyCompactSpace B]
    {u : OnePoint A} {v : OnePoint B} :
    SmashProduct.mk (∞ : OnePoint A) (∞ : OnePoint B) u v =
      SmashProduct.base ∞ ∞ ↔ u = ∞ ∨ v = ∞ := by
  refine ⟨fun huv => ?_, smashMk_eq_base_of_eq_infty⟩
  have hext : prodExt (Homeomorph.refl (A × B)) (u, v) = ∞ :=
    calc
      prodExt (Homeomorph.refl (A × B)) (u, v)
        = smashHomeomorph (Homeomorph.refl (A × B)) (SmashProduct.mk ∞ ∞ u v) :=
          (smashHomeomorph_mk (Homeomorph.refl (A × B)) u v).symm
      _ = smashHomeomorph (Homeomorph.refl (A × B)) (SmashProduct.base ∞ ∞) := by rw [huv]
      _ = ∞ := smashHomeomorph_base (Homeomorph.refl (A × B))
  exact (prodExt_eq_infty_iff _).1 hext

/-- The construction `smashHomeomorph` is natural: if homeomorphisms `s`, `t` and `r` of `A`, `B`
and `C` satisfy `g (s a, t b) = r (g (a, b))` for all `a` and `b`, then the maps they induce on
the one-point compactifications satisfy the same relation with `smashHomeomorph g`. -/
theorem smashHomeomorph_equivariant
    (s : A ≃ₜ A) (t : B ≃ₜ B) (r : C ≃ₜ C)
    (hg : ∀ a b, g (s a, t b) = r (g (a, b)))
    (u : OnePoint A) (v : OnePoint B) :
    smashHomeomorph g
        (SmashProduct.mk ∞ ∞ (s.onePointCongr u) (t.onePointCongr v)) =
      r.onePointCongr
        (smashHomeomorph g (SmashProduct.mk ∞ ∞ u v)) := by
  cases u using OnePoint.rec with
  | infty => rfl
  | coe a =>
    cases v using OnePoint.rec with
    | infty => rfl
    | coe b => exact congrArg (fun c : C => (c : OnePoint C)) (hg a b)

end

end OnePoint
