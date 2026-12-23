/-
The local degree for an orientation of a real normed space that is invariant under translations.
-/
import Canon.Lemmas.LocalDegree.HomotopyToDegree
import Canon.Lemmas.LocalDegree.PuncturedHomotopy
import Canon.Lemmas.LocalDegree.Translation
import Canon.Lemmas.LocalDegree.UniqueDegree
import Canon.Published3.Manifold.LocalDegree

/-!
# The local degree and translation-invariant orientations

Let `E` be a real normed space of finite dimension `n`, oriented by the translates of one generator
of `H_n(E | 0; ℤ)`.  The local degree at `x` of a map `g : E → E` is then the integer `d` such that
`g` acts on the homology of a pair `(W, W ∖ x)`, for an open set `W` on which it takes the value
`g x` only at `x`, as `d` times the translation which carries `x` to `g x`.  So it exists and is
unique, and it is one exactly when `g` preserves orientation at `x` in the sense of
`IsOrientationPreservingAt`, that is, when near `x` it is homotopic to a translation.

## Main results

* `ComparisonTheorems.LocalDegree.hasLocalDegree_iff_map_eq_zsmul`: the local degree read off a map that
  carries the orientation.
* `ComparisonTheorems.LocalDegree.existsUnique_hasLocalDegree`: existence and uniqueness.
* `ComparisonTheorems.LocalDegree.isOrientationPreservingAt_iff_hasLocalDegree`: local degree one.
-/

open AlgebraicTopology Module Published3 Set TopManifold

universe u v

namespace ComparisonTheorems.LocalDegree

/-- Maps of local homology compose, on classes. -/
theorem map_map_apply (R : Type v) [CommRing R] {X Y Z : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)}
    (hh : ∀ x, h x = g (f x)) {x : X} {y : Y} {z : Z} (hf : MapsTo f {x}ᶜ {y}ᶜ)
    (hg : MapsTo g {y}ᶜ {z}ᶜ) (hx : MapsTo h {x}ᶜ {z}ᶜ) (n : ℕ) (α : homologyAlong R {x} n) :
    (relativeHomology.map R g (subset_univ {y}ᶜ) (subset_univ {z}ᶜ) (mapsTo_univ _ _) hg n).hom
        ((relativeHomology.map R f (subset_univ {x}ᶜ) (subset_univ {y}ᶜ) (mapsTo_univ _ _) hf
          n).hom α) =
      (relativeHomology.map R h (subset_univ {x}ᶜ) (subset_univ {z}ᶜ) (mapsTo_univ _ _) hx
        n).hom α := by
  obtain rfl : h = g.comp f := ContinuousMap.ext hh
  exact (congrArg (fun φ => φ.hom α) (relativeHomology.map_comp R f g (subset_univ {x}ᶜ)
    (subset_univ {y}ᶜ) (subset_univ {z}ᶜ) (mapsTo_univ _ _) hf (mapsTo_univ _ _) hg n)).symm

section Comparison

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T1Space M]
  {μ : ROrientation ℤ n M} {ν : ROrientation ℤ n N} {g : M → N} {τ : C(M, N)}

/-- **The local degree by comparison.**  Let `τ` carry the orientation at `x` to the orientation at
`g x`, and let `g` be continuous on an open set `W` and take the value `g x` there only at `x`.
Then the local degree of `g` at `x` is `d` exactly when `g` acts on the homology of the pair
`(W, W ∖ x)` as `d` times `τ`. -/
theorem hasLocalDegree_iff_map_eq_zsmul {W : Set M} (hW : IsOpen W) {x : W} {f t : C(W, N)}
    (hfg : ∀ y, f y = g y) (htτ : ∀ y, t y = τ y) (hf : MapsTo f {x}ᶜ {g x}ᶜ)
    (ht : MapsTo t {x}ᶜ {g x}ᶜ) (hτ : MapsTo τ {(x : M)}ᶜ {g x}ᶜ)
    (hμ : (relativeHomology.map ℤ τ (subset_univ {(x : M)}ᶜ) (subset_univ {g x}ᶜ) (mapsTo_univ _ _)
      hτ n).hom (μ.toFun x).val = (ν.toFun (g x)).val) {d : ℤ} :
    HasLocalDegree μ ν g x d ↔
      relativeHomology.map ℤ f (subset_univ {x}ᶜ) (subset_univ {g x}ᶜ) (mapsTo_univ _ _) hf n =
        d • relativeHomology.map ℤ t (subset_univ {x}ᶜ) (subset_univ {g x}ᶜ) (mapsTo_univ _ _) ht
          n := by
  let i : C(W, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : MapsTo i {x}ᶜ {(x : M)}ᶜ := fun y hy h => hy (Subtype.ext h)
  have hbij := homologyAlong.bijective_map ℤ _ hW.isOpenEmbedding_subtypeVal x n
  obtain ⟨α, hα⟩ := hbij.2 (μ.toFun x).val
  have hgen : ∀ β : homologyAlong ℤ {x} n, ∃ c : ℤ, c • α = β := fun β => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((μ.toFun x).span_eq_top ▸ Submodule.mem_top :
      (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x n).hom β ∈ _)
    refine ⟨c, hbij.1 ?_⟩
    rw [map_zsmul, hα]
    exact (int_smul_eq_zsmul _ c _).symm.trans hc
  have key : (relativeHomology.map ℤ t (subset_univ {x}ᶜ) (subset_univ {g x}ᶜ) (mapsTo_univ _ _) ht
      n).hom α = (ν.toFun (g x)).val := by
    rw [← hμ, ← hα]
    exact (map_map_apply ℤ htτ hi hτ ht n α).symm
  refine ⟨fun ⟨U, ⟨p, hp⟩, hcU, hpU, β, hU, hpx, hβ, hβ'⟩ => ?_, fun h => ?_⟩
  · dsimp only at hpx
    subst hpx
    -- both neighbourhoods are compared with their intersection
    have hO : IsOpen (Subtype.val ⁻¹' U : Set W) := hU.preimage continuous_subtype_val
    let q : (Subtype.val ⁻¹' U : Set W) := ⟨x, hp⟩
    let j : C((Subtype.val ⁻¹' U : Set W), W) := ⟨Subtype.val, continuous_subtype_val⟩
    let k : C((Subtype.val ⁻¹' U : Set W), U) := ⟨fun w => ⟨w.1, w.2⟩, by fun_prop⟩
    let l : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
    have hj : MapsTo j {q}ᶜ {x}ᶜ := fun y hy h => hy (Subtype.ext h)
    have hk : MapsTo k {q}ᶜ {⟨x, hp⟩}ᶜ := fun y hy h =>
      hy (Subtype.ext (Subtype.ext (congrArg (fun z : U => (z : M)) h)))
    have hl : MapsTo l {⟨x, hp⟩}ᶜ {(x : M)}ᶜ := fun y hy h => hy (Subtype.ext h)
    obtain ⟨γ, rfl⟩ := (homologyAlong.bijective_map ℤ _ hO.isOpenEmbedding_subtypeVal q n).2 α
    have hγ : (relativeHomology.map ℤ k (subset_univ {q}ᶜ) (subset_univ {⟨x, hp⟩}ᶜ)
        (mapsTo_univ _ _) hk n).hom γ = β :=
      (homologyAlong.bijective_map ℤ _ hU.isOpenEmbedding_subtypeVal ⟨x, hp⟩ n).1
        (((map_map_apply ℤ (h := i.comp j) (fun _ => rfl) hk hl (hi.comp hj) n γ).trans
          (map_map_apply ℤ (fun _ => rfl) hj hi (hi.comp hj) n γ).symm).trans (hα.trans hβ.symm))
    have hfα := (map_map_apply ℤ (h := f.comp j) (fun _ => rfl) hj hf (hf.comp hj) n γ).trans
      ((map_map_apply ℤ (g := ⟨U.domRestrict g, hcU⟩) (fun w => hfg w.1) hk hpU (hf.comp hj) n
        γ).symm.trans ((congrArg _ hγ).trans (hβ'.trans (congrArg (d • ·) key.symm))))
    refine ModuleCat.hom_ext (LinearMap.ext fun β => ?_)
    obtain ⟨c, rfl⟩ := hgen β
    rw [map_zsmul, map_zsmul]
    exact congrArg (c • ·) hfα
  · obtain ⟨f, hc⟩ := f
    obtain rfl : f = W.domRestrict g := funext hfg
    refine ⟨W, x, hc, hf, α, hW, rfl, hα, ?_⟩
    rw [← key]
    exact congrArg (fun φ => φ.hom α) h

end Comparison

variable {E : Type u} [NormedAddCommGroup E]

/-- The translation by `y - x` carries the translate of a class at `x` to its translate at `y`. -/
theorem map_translationMap (R : Type v) [CommRing R] {n : ℕ} (α : homologyAlong R ({0} : Set E) n)
    {x y : E} {τ : C(E, E)} (hτ : ∀ z, τ z = z + (y - x)) (h : MapsTo τ {x}ᶜ {y}ᶜ) :
    (relativeHomology.map R τ (subset_univ {x}ᶜ) (subset_univ {y}ᶜ) (mapsTo_univ _ _) h n).hom
      ((translationMap R x n).hom α) = (translationMap R y n).hom α :=
  map_map_apply R (fun z => (show z + y = z + x + (y - x) by abel).trans (hτ _).symm) _ h _ n α

variable {n : ℕ} {μ : ROrientation ℤ n E} {α : homologyAlong ℤ ({0} : Set E) n} {g : E → E}

/-- **The local degree by comparison with a translation.**  Let `E` be oriented by the translates of
a class at the origin, and let `g` be continuous on an open set `W` and take the value `g x` there
only at `x`.  Then the local degree of `g` at `x` is `d` exactly when `g` acts on the homology of
the pair `(W, W ∖ x)` as `d` times the translation which carries `x` to `g x`. -/
theorem hasLocalDegree_iff_map_eq_zsmul_translation
    (hμ : ∀ z, (μ.toFun z).val = (translationMap ℤ z n).hom α) {W : Set E} (hW : IsOpen W) {x : W}
    {f t : C(W, E)} (hfg : ∀ y, f y = g y) (ht : ∀ y : W, t y = y + (g x - x))
    (hf : MapsTo f {x}ᶜ {g x}ᶜ) (htx : MapsTo t {x}ᶜ {g x}ᶜ) {d : ℤ} :
    HasLocalDegree μ μ g x d ↔
      relativeHomology.map ℤ f (subset_univ {x}ᶜ) (subset_univ {g x}ᶜ) (mapsTo_univ _ _) hf n =
        d • relativeHomology.map ℤ t (subset_univ {x}ᶜ) (subset_univ {g x}ᶜ) (mapsTo_univ _ _) htx
          n := by
  let τ : C(E, E) := ⟨fun z => z + (g x - x), by fun_prop⟩
  have hτ : MapsTo τ {(x : E)}ᶜ {g x}ᶜ := fun z hz h => hz (by
    simpa [τ, add_sub_left_comm, sub_eq_zero] using h)
  refine hasLocalDegree_iff_map_eq_zsmul hW hfg (τ := τ) ht hf htx hτ ?_
  rw [hμ x, hμ (g x), map_translationMap ℤ α (fun _ => rfl) hτ]

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Existence and uniqueness.**  Let `E` be oriented by the translates of a class at the origin.
A map which is continuous on an open neighbourhood of `x` and takes the value `g x` there only at
`x` has exactly one local degree at `x`. -/
theorem existsUnique_hasLocalDegree (hn : finrank ℝ E = n)
    (hμ : ∀ z, (μ.toFun z).val = (translationMap ℤ z n).hom α) {W : Set E} (hW : IsOpen W) {x : E}
    (hx : x ∈ W) (hc : ContinuousOn g W) (hgx : ∀ y ∈ W, g y = g x → y = x) :
    ∃! d : ℤ, HasLocalDegree μ μ g x d := by
  subst hn
  let f : C(W, E) := ⟨W.domRestrict g, hc.domRestrict⟩
  let t : C(W, E) := ⟨fun y => y + (g x - x), by fun_prop⟩
  have hf : MapsTo f {⟨x, hx⟩}ᶜ {g x}ᶜ := fun y hy h => hy (Subtype.ext (hgx y y.2 h))
  have ht : MapsTo t {⟨x, hx⟩}ᶜ {g x}ᶜ := fun y hy h => hy (Subtype.ext (by
    simpa [t, add_sub_left_comm, sub_eq_zero] using h))
  exact (existsUnique_congr fun d => hasLocalDegree_iff_map_eq_zsmul_translation hμ hW
    (fun _ => rfl) (fun _ => rfl) hf ht).2 (existsUnique_map_eq_zsmul_map hW (fun _ => rfl) hf ht)

/-- **Homotopy and homology.**  Let `E` be oriented by the translates of a class at the origin.  A
map of `E` to itself preserves orientation at `x` exactly when its local degree there is `1`. -/
theorem isOrientationPreservingAt_iff_hasLocalDegree (hn : finrank ℝ E = n)
    (hμ : ∀ z, (μ.toFun z).val = (translationMap ℤ z n).hom α) (g : E → E) (x : E) :
    IsOrientationPreservingAt g x ↔ HasLocalDegree μ μ g x 1 := by
  subst hn
  have key {W : Set E} (hW : IsOpen W) (hx : x ∈ W) (hc : ContinuousOn g W)
      (hgx : ∀ y ∈ W, g y = g x → y = x) :
      IsOrientationPreservingAt g x ↔ HasLocalDegree μ μ g x 1 := by
    let f : C(W, E) := ⟨W.domRestrict g, hc.domRestrict⟩
    let t : C(W, E) := ⟨fun y => y + (g x - x), by fun_prop⟩
    have hf : MapsTo f {⟨x, hx⟩}ᶜ {g x}ᶜ := fun y hy h => hy (Subtype.ext (hgx y y.2 h))
    have ht : MapsTo t {⟨x, hx⟩}ᶜ {g x}ᶜ := fun y hy h => hy (Subtype.ext (by
      simpa [t, add_sub_left_comm, sub_eq_zero] using h))
    rw [hasLocalDegree_iff_map_eq_zsmul_translation hμ hW (x := ⟨x, hx⟩) (f := f) (t := t)
      (fun _ => rfl) (fun _ => rfl) hf ht, one_smul]
    exact ⟨fun h =>
      map_eq_of_isOrientationPreservingAt ℤ hW h (fun _ => rfl) (fun _ => rfl) hf ht _,
      isOrientationPreservingAt_of_map_eq hW (fun _ => rfl) (fun _ => rfl) hf ht⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨W, hW, hx, hc, hgx⟩ := exists_isOpen_of_isOrientationPreservingAt h
    exact (key hW hx hc hgx).1 h
  · obtain ⟨W, ⟨y, hy⟩, hc, hgx, -, hW, hyx, -⟩ := id h
    obtain rfl : y = x := hyx
    exact (key hW hy (continuousOn_iff_continuous_domRestrict.2 hc) fun z hz h' => by
      by_contra hne
      exact hgx (x := ⟨z, hz⟩) (fun h'' => hne (congrArg Subtype.val h'')) h').2 h

end ComparisonTheorems.LocalDegree
