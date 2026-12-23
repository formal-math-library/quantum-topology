/-
Maps that are piecewise linear on a set.
-/
import Canon.Lemmas.PiecewiseLinear.Cells
import Canon.StatementNotions.PLHomeo
import Mathlib.Topology.Algebra.ContinuousAffineMap

/-!
# Piecewise-linear maps on sets

A map of normed spaces is piecewise linear on a set if it is continuous there and takes at every
point of the set the value of one of finitely many affine maps.

## Main definitions

* `PLTopology.IsPLOn f s`: the map `f` is piecewise linear on `s`.

## Main results

* `PLTopology.isPL_iff_isPLOn`: the comparison with piecewise-linear maps between subsets.
-/

open Set Filter Topology PiecewiseLinear PLBlob

namespace PLTopology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {s t : Set E}

/-- A map is piecewise linear on a set: it is continuous and a selection among finitely many affine
maps there. -/
def IsPLOn (f : E → F) (s : Set E) : Prop := ContinuousOn f s ∧ IsAffineSelectionOn f s

/-- An affine map that is continuous is piecewise linear. -/
theorem isPLOn_affine [FiniteDimensional ℝ E] (a : E →ᵃ[ℝ] F) (s : Set E) : IsPLOn a s :=
  ⟨a.continuous_of_finiteDimensional.continuousOn, isAffineSelectionOn_affine a s⟩

theorem isPLOn_of_isLinearMap [FiniteDimensional ℝ E] {f : E → F} (hf : IsLinearMap ℝ f)
    (s : Set E) : IsPLOn f s :=
  isPLOn_affine (hf.mk' f).toAffineMap s

theorem isPLOn_continuousAffineMap (a : E →ᴬ[ℝ] F) (s : Set E) : IsPLOn a s :=
  ⟨a.continuous.continuousOn, isAffineSelectionOn_affine (a : E →ᵃ[ℝ] F) s⟩

theorem isPLOn_id (s : Set E) : IsPLOn id s :=
  ⟨continuousOn_id, isAffineSelectionOn_affine (AffineMap.id ℝ E) s⟩

theorem isPLOn_const (c : F) (s : Set E) : IsPLOn (fun _ => c) s :=
  ⟨continuousOn_const, isAffineSelectionOn_const c s⟩

theorem isPLOn_apply {ι : Type*} [Fintype ι] (i : ι) (s : Set (ι → ℝ)) :
    IsPLOn (fun x : ι → ℝ => x i) s :=
  isPLOn_of_isLinearMap (LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).isLinear s

namespace IsPLOn

variable {f f' : E → F}

theorem mono (hf : IsPLOn f s) (h : t ⊆ s) : IsPLOn f t := ⟨hf.1.mono h, hf.2.mono h⟩

theorem congr (hf : IsPLOn f s) (h : EqOn f' f s) : IsPLOn f' s :=
  ⟨hf.1.congr h, hf.2.congr fun _ hp => h hp⟩

theorem comp {g : F → G} {u : Set F} (hg : IsPLOn g u) (hf : IsPLOn f s) (h : MapsTo f s u) :
    IsPLOn (g ∘ f) s := by
  classical
  obtain ⟨A, hA⟩ := hf.2
  obtain ⟨B, hB⟩ := hg.2
  refine ⟨hg.1.comp hf.1 h, Finset.image₂ (fun b a => b.comp a) B A, fun p hp => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hA p hp
  obtain ⟨b, hb, hgb⟩ := hB (f p) (h hp)
  exact ⟨b.comp a, Finset.mem_image₂_of_mem hb ha, by
    rw [Function.comp_apply, hgb, hfa, AffineMap.comp_apply]⟩

theorem prodMk {g : E → G} (hf : IsPLOn f s) (hg : IsPLOn g s) : IsPLOn (fun x => (f x, g x)) s :=
  ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩

theorem add (hf : IsPLOn f s) (hf' : IsPLOn f' s) : IsPLOn (fun x => f x + f' x) s :=
  ⟨hf.1.add hf'.1, hf.2.add hf'.2⟩

theorem sub (hf : IsPLOn f s) (hf' : IsPLOn f' s) : IsPLOn (fun x => f x - f' x) s :=
  ⟨hf.1.sub hf'.1, hf.2.sub hf'.2⟩

theorem max {f f' : E → ℝ} (hf : IsPLOn f s) (hf' : IsPLOn f' s) :
    IsPLOn (fun x => max (f x) (f' x)) s :=
  ⟨fun x hx => Tendsto.max (hf.1 x hx) (hf'.1 x hx), hf.2.max hf'.2⟩

theorem min {f f' : E → ℝ} (hf : IsPLOn f s) (hf' : IsPLOn f' s) :
    IsPLOn (fun x => min (f x) (f' x)) s :=
  ⟨fun x hx => Tendsto.min (hf.1 x hx) (hf'.1 x hx), hf.2.min hf'.2⟩

/-- A map that is piecewise linear on two closed sets is so on their union. -/
theorem union (hs : IsClosed s) (ht : IsClosed t) (hf : IsPLOn f s) (hf' : IsPLOn f t) :
    IsPLOn f (s ∪ t) := by
  classical
  obtain ⟨A, hA⟩ := hf.2
  obtain ⟨B, hB⟩ := hf'.2
  refine ⟨hf.1.union_of_isClosed hf'.1 hs ht, A ∪ B, fun p hp => ?_⟩
  rcases hp with hp | hp
  · obtain ⟨a, ha, h⟩ := hA p hp
    exact ⟨a, Finset.mem_union_left B ha, h⟩
  · obtain ⟨b, hb, h⟩ := hB p hp
    exact ⟨b, Finset.mem_union_right A hb, h⟩

end IsPLOn

theorem isPLOn_pi {ι : Type*} [Fintype ι] {f : E → ι → ℝ} (h : ∀ i, IsPLOn (fun x => f x i) s) :
    IsPLOn f s := by
  classical
  choose hc A hA using h
  refine ⟨continuousOn_pi.2 hc, (Fintype.piFinset A).image fun a => AffineMap.pi a, fun p hp => ?_⟩
  choose a ha hfa using fun i => hA i p hp
  exact ⟨AffineMap.pi a, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 ha), funext hfa⟩

/-- The least value of finitely many piecewise-linear functions is one. -/
theorem isPLOn_inf' {ι : Type*} {t : Finset ι} (ht : t.Nonempty) {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, IsPLOn (f i) s) : IsPLOn (fun x => t.inf' ht fun i => f i x) s := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    exact ((hf a (Finset.mem_cons_self a t)).min (ih fun i hi =>
      hf i (Finset.mem_cons_of_mem hi))).congr fun x _ => Finset.inf'_cons ht _

/-- The restriction of a map to a subset is piecewise linear if and only if the map is so near every
point of the subset. -/
theorem isPL_iff_isPLOn {P : Set E} {Q : Set F} {f : P → Q} {f' : E → F}
    (hf : ∀ x : P, f' x = f x) : IsPL f ↔ ∀ x ∈ P, ∃ U ∈ 𝓝[P] x, IsPLOn f' U := by
  rw [isPL_iff]
  constructor
  · rintro ⟨hc, h⟩ x hx
    obtain ⟨u, hu, A, hA⟩ := h ⟨x, hx⟩
    refine ⟨Subtype.val '' u, mem_nhds_subtype_iff_nhdsWithin.1 (by simpa using hu), ?_, A, ?_⟩
    · have : ContinuousOn f' P := continuousOn_iff_continuous_domRestrict.2
        ((continuous_subtype_val.comp hc).congr fun y => (hf y).symm)
      exact this.mono (Subtype.coe_image_subset P u)
    · rintro _ ⟨y, hy, rfl⟩
      exact (hA y hy).imp fun a ha => ⟨ha.1, (hf y).trans ha.2⟩
  · intro h
    refine ⟨continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun x => ?_), fun x => ?_⟩
    · obtain ⟨U, hU, hc, -⟩ := h x x.2
      have := ((hc x (mem_of_mem_nhdsWithin x.2 hU)).mono_of_mem_nhdsWithin hU)
      refine ((continuousWithinAt_iff_continuousAt_domRestrict f' x.2).1 this).congr
        (.of_forall fun y => hf y)
    · obtain ⟨U, hU, -, A, hA⟩ := h x x.2
      exact ⟨_, preimage_coe_mem_nhds_subtype.2 hU, A, fun y hy => (hA y hy).imp fun a ha =>
        ⟨ha.1, (hf y).symm.trans ha.2⟩⟩

/-- A map between subsets as a map of the ambient spaces. -/
theorem exists_extension {V W : Type*} [Zero W] {P : Set V} {Q : Set W} (f : P → Q) :
    ∃ F : V → W, ∀ x : P, F x = f x :=
  ⟨Function.extend Subtype.val (fun x => (f x : W)) 0,
    fun x => Subtype.val_injective.extend_apply _ _ x⟩

end PLTopology
