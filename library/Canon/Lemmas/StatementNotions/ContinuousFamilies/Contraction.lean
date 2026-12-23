/-
Piecewise-linear families carry the homology of the space of homeomorphisms, if the maps near the
identity can be contracted.
-/
import Canon.Lemmas.SingularHomology.RelativeHomotopyEquivalence
import Canon.Lemmas.SingularHomology.SegmentClasses
import Canon.Lemmas.StatementNotions.ContinuousFamilies.HomeoSpace
import Canon.Lemmas.StatementNotions.ContinuousFamilies.NearMaps

/-!
# Piecewise-linear families and continuous families

If the maps of a manifold near the identity have a piecewise-linear contraction, then the chains of
the piecewise-linear families of its homeomorphisms carry the homology of the space of its
piecewise-linear homeomorphisms.

## Main results

* `PLBlob.NearContraction.quasiIso_homeoChainsInclusion`: the inclusion of the chains on
  piecewise-linear families into the singular chains is a quasi-isomorphism.
-/

open CategoryTheory Function Opposite Set Simplicial Topology
open Manifold.DeRhamPeriods SingularSubdivision StatementNotions.SimplicialMonoid

universe w

noncomputable section

namespace PLBlob

variable {k : ℕ} {X : Manifold (k + 1)}

/-- Each point has small connected neighbourhoods. -/
theorem exists_smallSets_mem_nhds (x : X) {ε : ℝ} (hε : 0 < ε) : ∃ C ∈ smallSets X ε, C ∈ 𝓝 x := by
  obtain ⟨B, hB, hBx, ⟨e⟩⟩ := (X.isLocallyCube x x.2).exists_subset x.2
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x.1 (half_pos hε)))
  have hd (y : X) (hy : y.1 ∈ B) : dist y x < ε / 2 := (hB hy).2
  refine ⟨Subtype.val ⁻¹' B, ⟨?_, fun y hy z hz => ?_⟩, preimage_coe_mem_nhds_subtype.2 hBx⟩
  · have : PreconnectedSpace (cube (k + 1)) :=
      Subtype.preconnectedSpace (convex_Icc (0 : Fin (k + 1) → ℝ) 1).isPreconnected
    convert isPreconnected_range (f := fun z : cube (k + 1) =>
      (⟨e.symm z, (hB (e.symm z).2).1⟩ : X)) (by fun_prop)
    ext y
    exact ⟨fun hy => ⟨e ⟨y, hy⟩, by simp⟩, by rintro ⟨z, rfl⟩; exact (e.symm z).2⟩
  · linarith [dist_triangle_right y z x, hd y hy, hd z hz]

namespace NearContraction

variable (N : NearContraction X)

theorem singleton_mem (x : X) : {x} ∈ smallSets X N.radius :=
  ⟨isPreconnected_singleton, by simp [N.radius_pos]⟩

theorem move_self (x : X) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : N.move s x x = x :=
  N.move_mem (N.singleton_mem x) hs (mem_singleton x) (mem_singleton x)

/-- The contraction is continuous. -/
theorem continuous_move {T : Type*} [TopologicalSpace T] {s : T → ℝ} {x y : T → X}
    (hs : Continuous s) (hx : Continuous x) (hy : Continuous y) (h0 : ∀ t, s t ∈ Icc (0 : ℝ) 1)
    (h : ∀ t, IsNear N.radius (x t) (y t)) : Continuous fun t => N.move (s t) (x t) (y t) := by
  let T₀ : Set (ℝ × (Fin X.ambientDim → ℝ) × (Fin X.ambientDim → ℝ)) :=
    {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ ∃ (h₁ : z.2.1 ∈ X.carrier) (h₂ : z.2.2 ∈ X.carrier),
      IsNear N.radius (⟨_, h₁⟩ : X) ⟨_, h₂⟩}
  have h1 : IsPL fun z : T₀ => (⟨z.1.1, z.2.1⟩ : Icc (0 : ℝ) 1) :=
    isPL_of_affine (by fun_prop) AffineMap.fst fun _ => rfl
  have h2 : IsPL fun z : T₀ => (⟨z.1.2.1, z.2.2.1⟩ : X) :=
    isPL_of_affine (by fun_prop) (AffineMap.fst.comp AffineMap.snd) fun _ => rfl
  have h3 : IsPL fun z : T₀ => (⟨z.1.2.2, z.2.2.2.1⟩ : X) :=
    isPL_of_affine (by fun_prop) (AffineMap.snd.comp AffineMap.snd) fun _ => rfl
  have := (N.isPL_move h1 h2 h3 fun z => z.2.2.2.2).continuous
  exact this.comp (f := fun t => ⟨(s t, (x t).1, (y t).1), h0 t, (x t).2, (y t).2, h t⟩)
    (by fun_prop)

/-- The homeomorphism on the way from `f` to `g`. -/
def between (f g : HomeoSpace X) (h : ∀ x, IsNear N.radius (g x) (f x)) (s : Icc (0 : ℝ) 1) :
    HomeoSpace X :=
  .mk (fun x => N.move s (g x) (f x))
    (N.isPL_move (isPL_of_affine continuous_const (.const ℝ _ _) fun _ => rfl) g.isPL f.isPL h)
    (by
      have hb := N.bijective_move (f := f ∘ g.toHomeomorph.symm)
        (f.isPL.continuous.comp g.toHomeomorph.symm.continuous)
        (f.bijective.comp g.toHomeomorph.symm.bijective)
        (fun x => (congrArg f (g.toHomeomorph.symm_apply_eq.2 (g.apply_incl x).symm)).trans
          (f.apply_incl x)) (fun x => by simpa using h (g.toHomeomorph.symm x)) s.2
      exact (congrArg Bijective (funext fun x => congrArg (N.move s (g x))
        (congrArg f (g.symm_apply x).symm))).mpr (hb.comp g.toHomeomorph.bijective))
    fun x => by rw [f.apply_incl, g.apply_incl, N.move_self _ s.2]

open Classical in
/-- The homeomorphism on the way from `f` to `g`, with default values where they are not near each
other. -/
def segment (z : HomeoSpace X × HomeoSpace X × ℝ) : HomeoSpace X :=
  if h : (∀ x, IsNear N.radius (z.2.1 x) (z.1 x)) ∧ z.2.2 ∈ Icc (0 : ℝ) 1 then
    N.between z.1 z.2.1 h.1 ⟨z.2.2, h.2⟩ else if z.2.2 = 1 then z.2.1 else z.1

variable {N} in
theorem segment_apply {f g : HomeoSpace X} (h : ∀ x, IsNear N.radius (g x) (f x)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (x : X) : N.segment (f, g, s) x = N.move s (g x) (f x) := by
  rw [segment, dif_pos ⟨h, hs⟩]
  rfl

/-- The homeomorphisms that send each point to a given small set. -/
def carriers : Set (Set (HomeoSpace X)) :=
  {S | ∃ C : X → Set X, (∀ x, C x ∈ smallSets X N.radius) ∧ S = {f | ∀ x, f x ∈ C x}}

theorem isNear_of_mem_carriers {S : Set (HomeoSpace X)} (hS : S ∈ N.carriers) {f g : HomeoSpace X}
    (hf : f ∈ S) (hg : g ∈ S) (x : X) : IsNear N.radius (g x) (f x) := by
  obtain ⟨C, hC, rfl⟩ := hS
  exact ⟨C x, hC x, hg x, hf x⟩

section

variable {S : Set (HomeoSpace X)} (hS : S ∈ N.carriers) {g : HomeoSpace X} (hg : g ∈ S) {n : ℕ}
  {σ : C(Splx n, HomeoSpace X)} (hσ : range σ ⊆ S)

include hS hg hσ

theorem nearDouble_apply (t : Splx (n + 1 + n)) (x : X) :
    nearDouble N.segment (fun _ _ => .const _ g) n σ t x =
      N.move (height n t 1) (g x) (σ (fold n t) x) :=
  segment_apply (N.isNear_of_mem_carriers hS (hσ ⟨_, rfl⟩) hg)
    ⟨stdSimplex.zero_le _ _, stdSimplex.le_one _ _⟩ x

theorem continuous_nearDouble : Continuous (nearDouble N.segment (fun _ _ => .const _ g) n σ) := by
  refine HomeoSpace.continuous_iff.2 ?_
  simp only [N.nearDouble_apply hS hg hσ]
  exact N.continuous_move
    ((continuous_apply 1).comp
      (continuous_subtype_val.comp ((height n).continuous.comp continuous_fst)))
    (g.isPL.continuous.comp continuous_snd)
    ((HomeoSpace.continuous_iff.1 σ.continuous).comp
      (((fold n).continuous.comp continuous_fst).prodMk continuous_snd))
    (fun _ => ⟨stdSimplex.zero_le _ _, stdSimplex.le_one _ _⟩)
    fun z => N.isNear_of_mem_carriers hS (hσ ⟨_, rfl⟩) hg z.2

end

theorem isSegmentClass : IsSegmentClass N.carriers N.segment (HomeoSpace.families X) where
  isAffineStable _ _ σ hσ w := IsPLFamily.comp_param (f := fun t => ⇑(σ t)) hσ (isPL_affine w)
  const_mem _ f := f.isPL.isPLFamily
  apply_zero f g := by
    rw [segment]
    split_ifs with h
    · exact DFunLike.ext _ _ fun x => N.move_zero (h.1 x)
    · simp_all
    · rfl
  apply_one f g := by
    rw [segment]
    split_ifs with h
    · exact DFunLike.ext _ _ fun x => N.move_one (h.1 x)
    · rfl
    · exact absurd rfl ‹_›
  apply_mem {S} hS {f g} hf hg {s} hs := by
    have h := N.isNear_of_mem_carriers hS hf hg
    obtain ⟨C, hC, rfl⟩ := hS
    intro x
    rw [segment_apply h hs]
    exact N.move_mem (hC x) hs (hg x) (hf x)
  continuous hS _ hg _ _ hσ := N.continuous_nearDouble hS hg hσ
  mem {S} hS {g} hg {n σ} hσ hσA := by
    have hp : IsPL fun p : Splx 1 => (⟨p 1, stdSimplex.zero_le _ _, stdSimplex.le_one _ _⟩ :
        Icc (0 : ℝ) 1) :=
      isPL_of_affine (((continuous_apply 1).comp continuous_subtype_val).subtype_mk _)
        (AffineMap.proj 1) fun _ => rfl
    have hf := IsPLFamily.comp_param (f := fun t => ⇑(σ t)) hσA (isPL_affine _ : IsPL (fold n))
    have := N.isPL_move ((hp.comp (isPL_affine _ : IsPL (height n))).comp isPL_prod_fst)
      (g.isPL.comp isPL_prod_snd) hf fun z => N.isNear_of_mem_carriers hS (hσ ⟨_, rfl⟩) hg _
    rw [nearSimplex, dif_pos (N.continuous_nearDouble hS hg hσ)]
    exact (congrArg IsPL (funext fun z => N.nearDouble_apply hS hg hσ _ _)).mpr this

theorem iUnion_interior_carriers : ⋃ S ∈ N.carriers, interior S = univ := by
  refine eq_univ_of_forall fun f => ?_
  choose C hC hCx using fun x : X => exists_smallSets_mem_nhds x N.radius_pos
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := X))
    (fun x => isOpen_interior (s := C x)) fun x _ =>
      mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hCx x)⟩
  choose c hc using fun x : X => h x (mem_univ x)
  refine mem_biUnion (x := {g | ∀ x, g x ∈ C (c (f x))})
    ⟨fun x => C (c (f x)), fun x => hC _, rfl⟩ (mem_interior_iff_mem_nhds.2 ?_)
  have hcont : Continuous fun g : HomeoSpace X => g.1.1.1 :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)] with g hg x
  exact interior_subset (hc (f x) ((ContinuousMap.dist_lt_iff hδ).1 hg x))

include N in
/-- **Piecewise-linear families carry the homology.**  If the maps near the identity can be
contracted, then the inclusion of the chains on piecewise-linear families of homeomorphisms into all
singular chains is a quasi-isomorphism. -/
theorem quasiIso_homeoChainsInclusion (K : Type w) [CommRing K] :
    QuasiIso (homeoChainsInclusion K X) :=
  SingularHomology.quasiIso_chainComplexMap_of_relative
    (simplices.{0, w}.map (homeoMonoidInclusion X))
    (fun σ => let ⟨τ, hτ⟩ := (bijective_homeoMonoidInclusion_vertices X).2 σ.down
      ⟨⟨τ⟩, ULift.ext _ _ hτ⟩)
    (fun n b hb => by
      rw [← HomeoSpace.chainEquiv_mem_iff, HomeoSpace.chainEquiv_intBoundary] at hb
      obtain ⟨c, hc⟩ := N.isSegmentClass.exists_sub_sbdry_mem N.iUnion_interior_carriers hb
      refine ⟨(HomeoSpace.chainEquiv X (n + 2)).symm c, ?_⟩
      rwa [← HomeoSpace.chainEquiv_mem_iff, map_sub, HomeoSpace.chainEquiv_intBoundary,
        LinearEquiv.apply_symm_apply])
    (ModuleCat.of K K)

end NearContraction

end PLBlob

end
