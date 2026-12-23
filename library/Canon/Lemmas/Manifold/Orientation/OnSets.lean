/-
Orientations of open subsets of a manifold, and their unions.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.ShortProofs.TuraevViro.Invariance.InteriorOrientation
import Canon.Manifold.Orientation.Pullback

/-!
# Orientations of open subsets

An open subset is oriented by a family of orientations of the tangent spaces of the manifold which
is locally constant on it.  Such families can be glued without passing to the subset as a manifold.

## Main definitions and results

* `Manifold.OrientsOn I f U`: the family `f` is an orientation of `U`.
* `Manifold.exists_orientsOn_iUnion`: an increasing union of connected oriented subsets is
  orientable.
* `Manifold.exists_orientsOn_union`: so is the union of two oriented subsets with connected
  intersection.
* `Manifold.OrientsOn.nonempty_orientation`: an orientation extends over a closed set which does not
  disconnect small open sets.
-/

open Filter Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Manifold

universe u v

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable (I) in
/-- The family `f` of orientations of the tangent spaces is an orientation of the open set `U`: read
in the preferred chart at any point of `U`, it is constant near this point. -/
def OrientsOn (f : ∀ x : M, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)))
    (U : Set M) : Prop :=
  ∀ x₀ ∈ U, ∀ᶠ x in 𝓝 x₀, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀,
    (∀ v, A v = tangentCoordChange I x x₀ x v) ∧
      _root_.Orientation.map (Fin (finrank ℝ E)) A (f x) = f x₀

variable {f g : ∀ x : M, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
  {U W : Set M}

/-- An orientation of an open set depends only on its values there. -/
theorem OrientsOn.congr (h : OrientsOn I f U) (hU : IsOpen U) (hfg : ∀ x ∈ U, f x = g x) :
    OrientsOn I g U := fun x₀ hx₀ => by
  filter_upwards [h x₀ hx₀, hU.mem_nhds hx₀] with x ⟨A, hA, hAf⟩ hx
  exact ⟨A, hA, by rw [← hfg x hx, hAf, hfg x₀ hx₀]⟩

/-- The opposite orientation. -/
theorem OrientsOn.neg (h : OrientsOn I f U) : OrientsOn I (fun x => -f x) U := fun x₀ hx₀ => by
  filter_upwards [h x₀ hx₀] with x ⟨A, hA, hAf⟩
  exact ⟨A, hA, by rw [_root_.Orientation.map_neg, hAf]⟩

/-- Orientations which agree at a point agree near it. -/
theorem OrientsOn.eventually_eq (hf : OrientsOn I f U) (hg : OrientsOn I g U) {x₀ : M}
    (hx₀ : x₀ ∈ U) (h : f x₀ = g x₀) : ∀ᶠ x in 𝓝 x₀, f x = g x := by
  filter_upwards [hf x₀ hx₀, hg x₀ hx₀] with x ⟨A, hA, hAf⟩ ⟨B, hB, hBg⟩
  obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  exact (_root_.Orientation.map (Fin (finrank ℝ E)) A).injective (hAf.trans (h.trans hBg.symm))

variable [FiniteDimensional ℝ E]

/-- Two orientations of a connected set which agree at one point are equal. -/
theorem OrientsOn.eqOn (hf : OrientsOn I f U) (hg : OrientsOn I g U) (hU : IsPreconnected U) {p : M}
    (hp : p ∈ U) (h : f p = g p) : ∀ x ∈ U, f x = g x := by
  set A : Set M := {x | ∀ᶠ y in 𝓝 x, f y = g y}
  set B : Set M := {x | ∀ᶠ y in 𝓝 x, f y = -g y}
  have hA : IsOpen A := isOpen_setOfPred_eventually_nhds
  have hB : IsOpen B := isOpen_setOfPred_eventually_nhds
  have hcov : U ⊆ A ∪ B := fun x hx => by
    have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
    rcases _root_.Orientation.eq_or_eq_neg (f x) (g x) (by rw [Fintype.card_fin]; rfl) with h | h
    · exact .inl (hf.eventually_eq hg hx h)
    · exact .inr (hf.eventually_eq hg.neg hx h)
  have hAB : U ∩ (A ∩ B) = ∅ := eq_empty_of_forall_notMem fun x ⟨_, hxA, hxB⟩ =>
    Module.Ray.ne_neg_self (g x) (hxA.self_of_nhds.symm.trans hxB.self_of_nhds)
  rcases isPreconnected_iff_subset_of_disjoint.1 hU A B hA hB hcov hAB with h1 | h1
  · exact fun x hx => (h1 hx).self_of_nhds
  · exact absurd (h.symm.trans (h1 hp).self_of_nhds) (Module.Ray.ne_neg_self (g p))

/-- An orientation of a set can be chosen with given value at one point, up to the sign. -/
theorem OrientsOn.exists_eq (hf : OrientsOn I f U) {p : M}
    (w : _root_.Orientation ℝ (TangentSpace I p) (Fin (finrank ℝ E))) :
    ∃ g, OrientsOn I g U ∧ g p = w := by
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  rcases _root_.Orientation.eq_or_eq_neg (f p) w (by rw [Fintype.card_fin]; rfl) with h | h
  · exact ⟨f, hf, h⟩
  · exact ⟨_, hf.neg, (congrArg Neg.neg h).trans (neg_neg w)⟩

/-- **An increasing union of connected oriented subsets is orientable.** -/
theorem exists_orientsOn_iUnion {U : ℕ → Set M} (ho : ∀ n, IsOpen (U n)) (hm : Monotone U)
    (hc : ∀ n, IsPreconnected (U n)) (h : ∀ n, ∃ f, OrientsOn I f (U n)) :
    ∃ f, OrientsOn I f (⋃ n, U n) := by
  classical
  choose f hf using h
  rcases (⋃ n, U n).eq_empty_or_nonempty with h0 | ⟨p, hp⟩
  · exact ⟨f 0, fun x hx => absurd hx (h0 ▸ notMem_empty x)⟩
  obtain ⟨n₀, hp⟩ := mem_iUnion.1 hp
  choose g hg hgp using fun n => (hf n).exists_eq (f n₀ p)
  have hU : ∀ x ∈ ⋃ n, U n, ∃ n, n₀ ≤ n ∧ x ∈ U n := fun x hx => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact ⟨max n₀ n, le_max_left _ _, hm (le_max_right _ _) hn⟩
  have key : ∀ m n, n₀ ≤ m → m ≤ n → ∀ x ∈ U m, g m x = g n x := fun m n hm₀ hmn =>
    (hg m).eqOn (fun x hx => hg n x (hm hmn hx)) (hc m) (hm hm₀ hp) ((hgp m).trans (hgp n).symm)
  refine ⟨fun x => if hx : x ∈ ⋃ n, U n then g (hU x hx).choose x else f 0 x, fun x hx => ?_⟩
  obtain ⟨n, hn, hxn⟩ := hU x hx
  refine (hg n).congr (ho n) (fun y hy => ?_) x hxn
  have hy' : y ∈ ⋃ n, U n := mem_iUnion.2 ⟨n, hy⟩
  rw [dif_pos hy']
  obtain ⟨h1, h2⟩ := (hU y hy').choose_spec
  rcases le_total n (hU y hy').choose with h3 | h3
  · exact key _ _ hn h3 y hy
  · exact (key _ _ h1 h3 y h2).symm

/-- **Two oriented subsets with connected intersection** have an orientable union. -/
theorem exists_orientsOn_union (hU : IsOpen U) (hW : IsOpen W) (hc : IsPreconnected (U ∩ W))
    (hf : OrientsOn I f U) (hg : OrientsOn I g W) : ∃ f', OrientsOn I f' (U ∪ W) ∧
      ∀ x ∈ U, f' x = f x := by
  classical
  obtain ⟨g', hg', h⟩ : ∃ g', OrientsOn I g' W ∧ ∀ x ∈ U ∩ W, f x = g' x := by
    rcases (U ∩ W).eq_empty_or_nonempty with h0 | ⟨p, hp⟩
    · exact ⟨g, hg, fun x hx => absurd hx (h0 ▸ notMem_empty x)⟩
    · obtain ⟨g', hg', hgp⟩ := hg.exists_eq (f p)
      exact ⟨g', hg', OrientsOn.eqOn (fun x hx => hf x hx.1) (fun x hx => hg' x hx.2) hc hp
        hgp.symm⟩
  refine ⟨fun x => if x ∈ U then f x else g' x, fun x hx => ?_, fun x hx => if_pos hx⟩
  rcases hx with hx | hx
  · exact hf.congr hU (fun y hy => (if_pos hy).symm) x hx
  · refine hg'.congr hW (fun y hy => ?_) x hx
    by_cases hyU : y ∈ U
    · rw [if_pos hyU]
      exact (h y ⟨hyU, hy⟩).symm
    · rw [if_neg hyU]

/-- An orientation of an open subset as a manifold. -/
theorem exists_orientsOn (U : TopologicalSpace.Opens M) (o : Orientation I U) :
    ∃ f, OrientsOn I f (U : Set M) := by
  classical
  let F : M → _root_.Orientation ℝ E (Fin (finrank ℝ E)) := fun x =>
    if hx : x ∈ U then o.toFun ⟨x, hx⟩ else (finBasis ℝ E).orientation
  have hF : ∀ x : U, F x = o.toFun x := fun x => dif_pos x.2
  refine ⟨F, fun x₀ hx₀ => ?_⟩
  rw [← U.2.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x₀, hx₀⟩, eventually_map]
  filter_upwards [o.locally_const ⟨x₀, hx₀⟩] with x ⟨A, hA, hAo⟩
  exact ⟨A, fun v => (hA v).trans (congrArg (fun L : E →L[ℝ] E => L v)
    (tangentCoordChange_opens U x ⟨x₀, hx₀⟩)), (congrArg (_root_.Orientation.map _ A)
      (hF x)).trans (hAo.trans (hF ⟨x₀, hx₀⟩).symm)⟩

/-- A map into an oriented manifold which is a local diffeomorphism at the points of an open set
gives an orientation of this set. -/
theorem exists_orientsOn_of_isLocalDiffeomorphAt {E' H' : Type v} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M'] (o' : Orientation I' M')
    {q : M → M'}
    (hU : IsOpen U) (hq : ∀ x ∈ U, IsLocalDiffeomorphAt I I' ∞ q x) : ∃ f, OrientsOn I f U := by
  set q' : (⟨U, hU⟩ : TopologicalSpace.Opens M) → M' := fun y => q y
  have hq' : IsLocalDiffeomorph I I' ∞ q' := fun x =>
    (isLocalDiffeomorph_subtype_val _ x).comp _ _ (hq x x.2)
  have h1 : ContMDiff I I' 1 q' := hq'.contMDiff.of_le (by simp)
  have h2 : ∀ x, Bijective (mfderiv I I' q' x) := fun x =>
    ((hq' x).mfderivToContinuousLinearEquiv (by simp)).bijective
  exact exists_orientsOn ⟨U, hU⟩ (o'.comap q' h1 h2)

/-- An orientation of an open set extends over its complement if the set meets small neighbourhoods
of every point in connected sets. -/
theorem OrientsOn.nonempty_orientation (hf : OrientsOn I f U) (hU : IsOpen U)
    (h : ∀ x : M, ∀ N ∈ 𝓝 x, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧
      IsPreconnected (V ∩ U) ∧ (V ∩ U).Nonempty) : Nonempty (Orientation I M) := by
  obtain ⟨o, -⟩ := ShortProofs.TVInvariance.exists_orientation_extend (I := I) ⟨U, hU⟩ h
    { toFun := fun x => f x
      locally_const := fun x₀ => by
        have h1 := continuous_subtype_val.continuousAt.eventually (hf x₀ x₀.2)
        filter_upwards [h1] with x ⟨A, hA, hAf⟩
        refine ⟨A, fun v => ?_, hAf⟩
        rw [tangentCoordChange_opens]
        exact hA v }
  exact ⟨o⟩

end Manifold

end
