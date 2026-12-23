/-
Orientations of the summands of a connected sum, from the orientation of the sum.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto
import Canon.Manifold.Orientation.Sum
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Orienting the summands of a connected sum

A manifold which is a ball together with an open part mapped into an oriented manifold by a local
diffeomorphism is oriented by that manifold, since the punctured ball is connected.  So the
summands of an unoriented connected sum of dimension at least two whose sum is oriented can be
oriented to make it an oriented connected sum.

* `Manifold.exists_orientation_of_ball_compl`: the orientation of one summand.
* `Manifold3.IsConnectedSum.exists_of_unoriented`: the oriented connected sum.
-/

open Set Filter Function Topology Module TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u v

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : Type u} [TopologicalSpace A] [T1Space A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A]
  {P : Type v} [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ, E) ∞ P]

namespace Manifold

/-- A manifold covered by a ball and by an open part with a local diffeomorphism into an oriented
manifold has an orientation for which that map preserves orientation, and so does the ball for a
suitable orientation of the model space. -/
theorem exists_orientation_of_ball_compl (hE : 1 < Module.rank ℝ E) {i : E → A} {j : A → P}
    (hi : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ i) (hinj : Injective i)
    (hj : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j {i 0}ᶜ) (oP : Orientation 𝓘(ℝ, E) P) :
    ∃ (oA : Orientation 𝓘(ℝ, E) A) (w : _root_.Orientation ℝ E (Fin (finrank ℝ E))),
      (Orientation.ofModel 𝓘(ℝ, E) w).Preserves oA i ∧
        ∀ a, a ≠ i 0 → oA.PreservesAt oP j a := by
  classical
  let U : Opens A := ⟨{i 0}ᶜ, isOpen_compl_singleton⟩
  let f : U → P := j ∘ Subtype.val
  have hval := isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, E)) (n := (∞ : WithTop ℕ∞)) U
  have hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f := fun p =>
    (hval p).comp 𝓘(ℝ, E) _ (hj ⟨p, p.2⟩)
  let oU := oP.comap f (hf.contMDiff.of_le (by simp)) fun p => (hf p).bijective_mfderiv (by simp)
  have hfU : oU.Preserves oP f := Orientation.preserves_comap oP f _ _
  have hji : ∀ v : E, v ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (j ∘ i) v := fun v hv =>
    (hi v).comp 𝓘(ℝ, E) _ (hj ⟨i v, fun h => hv (hinj h)⟩)
  -- the orientation of the model space which the punctured ball gets from the sum
  obtain ⟨w, hw⟩ : ∃ w : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
      ∀ v, v ≠ 0 → (Orientation.ofModel 𝓘(ℝ, E) w).PreservesAt oP (j ∘ i) v := by
    rcases Orientation.forall_preservesAt_or_forall_neg
      (Orientation.ofModel 𝓘(ℝ, E) (finBasis ℝ E).orientation) oP (by simp : (1 : WithTop ℕ∞) ≤ ∞)
      (isConnected_compl_singleton_of_one_lt_rank hE (0 : E)).isPreconnected
      (fun v hv => hji v hv) with h | h
    · exact ⟨_, h⟩
    · exact ⟨-(finBasis ℝ E).orientation, fun v hv => by
        rw [← Orientation.neg_ofModel]
        exact Orientation.preservesAt_neg_left_iff.2 (h v hv)⟩
  let q : U ⊕ E → A := Sum.elim Subtype.val i
  have hq : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q := by
    rintro (p | v)
    · exact isLocalDiffeomorphAt_comp_inl_iff.1 (hval p)
    · exact isLocalDiffeomorphAt_comp_inr_iff.1 (hi v)
  have hsurj : Surjective q := fun a => by
    by_cases ha : a = i 0
    · exact ⟨Sum.inr 0, ha.symm⟩
    · exact ⟨Sum.inl ⟨a, ha⟩, rfl⟩
  obtain ⟨oA, hoA, -⟩ := Orientation.existsUnique_preserves_of_isLocalDiffeomorph
    (by simp : (1 : WithTop ℕ∞) ≤ ∞) (oU.sum (Orientation.ofModel 𝓘(ℝ, E) w)) hq hsurj (by
      rintro (p | v) (p' | v') hxy
      · obtain rfl : p = p' := Subtype.ext hxy
        exact ⟨id, rfl, Eventually.of_forall fun _ => rfl, mdifferentiableAt_id,
          Orientation.preservesAt_id _ _⟩
      · have hv : v' ≠ 0 := fun h => p.2 (by rw [mem_singleton_iff, ← h]; exact hxy)
        let g : U → E := invFun i ∘ Subtype.val
        have hgp : g p = v' := by
          simp only [g, comp_apply]
          rw [show (p : A) = i v' from hxy]
          exact leftInverse_invFun hinj v'
        have hig : i ∘ g =ᶠ[𝓝 p] Subtype.val := by
          have hop : IsOpen (range i) := hi.isOpen_range
          filter_upwards [(hop.preimage continuous_subtype_val).mem_nhds
            (show (p : A) ∈ range i from ⟨v', hxy.symm⟩)] with z hz
          exact invFun_eq hz
        have hg : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g p :=
          isLocalDiffeomorphAt_of_comp_left hinj (hi _)
            (isLocalDiffeomorphAt_congr_of_eventuallyEq (hval p) hig.symm)
        have hgd := hg.mdifferentiableAt (by simp)
        refine ⟨Sum.elim (Sum.inr ∘ g) Sum.inr, congrArg Sum.inr hgp, ?_, ?_, ?_⟩
        · rw [nhds_inl, eventually_map]
          exact hig
        · refine (mdifferentiableAt_comp_inl _ p).1 ?_
          exact ((ContMDiff.inr (n := 1)).mdifferentiableAt one_ne_zero).comp p hgd
        · refine (Orientation.preservesAt_comp_inl_iff _ _ _ _ p).1 ?_
          refine (Orientation.preservesAt_inr_comp_iff _ _ _ g p).2 ?_
          refine Orientation.PreservesAt.of_comp_left (g := j ∘ i) (hw _ (hgp ▸ hv))
            ((hfU p).congr_of_eventuallyEq (hig.fun_comp j).symm)
            ((hji _ (hgp ▸ hv)).mdifferentiableAt (by simp)) hgd
      · have hv : v ≠ 0 := fun h => p'.2 (by rw [mem_singleton_iff, ← h]; exact hxy.symm)
        let σ : E → U := fun z => if h : i z ≠ i 0 then ⟨i z, h⟩ else p'
        have hσ : Subtype.val ∘ σ =ᶠ[𝓝 v] i := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hv] with z hz
          simp only [comp_apply, σ, dif_pos (hinj.ne hz)]
        have hσv : σ v = p' := Subtype.ext (hσ.self_of_nhds.trans hxy)
        have hσl : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ σ v :=
          isLocalDiffeomorphAt_of_comp_left Subtype.val_injective (hval _)
            (isLocalDiffeomorphAt_congr_of_eventuallyEq (hi v) hσ.symm)
        have hσd := hσl.mdifferentiableAt (by simp)
        refine ⟨Sum.elim Sum.inl (Sum.inl ∘ σ), congrArg Sum.inl hσv, ?_, ?_, ?_⟩
        · rw [nhds_inr, eventually_map]
          exact hσ
        · refine (mdifferentiableAt_comp_inr _ v).1 ?_
          exact ((ContMDiff.inl (n := 1)).mdifferentiableAt one_ne_zero).comp v hσd
        · refine (Orientation.preservesAt_comp_inr_iff _ _ _ _ v).1 ?_
          refine (Orientation.preservesAt_inl_comp_iff _ _ _ σ v).2 ?_
          refine Orientation.PreservesAt.of_comp_left (g := f) (hfU _)
            ((hw v hv).congr_of_eventuallyEq (hσ.fun_comp j).symm)
            ((hf _).mdifferentiableAt (by simp)) hσd
      · obtain rfl : v = v' := hinj hxy
        exact ⟨id, rfl, Eventually.of_forall fun _ => rfl, mdifferentiableAt_id,
          Orientation.preservesAt_id _ _⟩)
  refine ⟨oA, w, ((Orientation.preserves_sum_iff _ _ _ _).1 hoA).2, fun a ha => ?_⟩
  exact Orientation.PreservesAt.of_comp_right (j := (Subtype.val : U → A)) (w := ⟨a, ha⟩)
    (((Orientation.preserves_sum_iff _ _ _ _).1 hoA).1 ⟨a, ha⟩) (hfU ⟨a, ha⟩)
    ((hj ⟨a, ha⟩).mdifferentiableAt (by simp)) ((hval ⟨a, ha⟩).mdifferentiableAt (by simp))

end Manifold

namespace Manifold3

variable {B : Type*} [TopologicalSpace B] [T1Space B] [ChartedSpace E B]
  [IsManifold 𝓘(ℝ, E) ∞ B]

/-- The summands of an unoriented connected sum of dimension at least two with an oriented sum
have orientations making it an oriented connected sum. -/
theorem IsConnectedSum.exists_of_unoriented (hE : 1 < Module.rank ℝ E) {i₁ : E → A} {i₂ : E → B}
    {j₁ : A → P} {j₂ : B → P}
    (hi₁ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ i₁) (hi₁' : Injective i₁)
    (hi₂ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ i₂) (hi₂' : Injective i₂)
    (hj₁ : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j₁ {i₁ 0}ᶜ) (hj₁' : InjOn j₁ {i₁ 0}ᶜ)
    (hj₂ : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j₂ {i₂ 0}ᶜ) (hj₂' : InjOn j₂ {i₂ 0}ᶜ)
    (hcover : j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ)
    (hinter : j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ))
    (hglue : ∀ x : E, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x)))
    (oP : Manifold.Orientation 𝓘(ℝ, E) P) :
    ∃ (oA : Manifold.Orientation 𝓘(ℝ, E) A) (oB : Manifold.Orientation 𝓘(ℝ, E) B),
      IsConnectedSum oA oB oP := by
  have hnt : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hE)
  obtain ⟨oA, w, hw, hA⟩ := Manifold.exists_orientation_of_ball_compl hE hi₁ hi₁' hj₁ oP
  obtain ⟨oB, w', hw', hB⟩ := Manifold.exists_orientation_of_ball_compl hE hi₂ hi₂' hj₂ oP
  refine ⟨oA, oB, isConnectedSum_of_mapsInto hi₁ hi₁' hi₂ hi₂' ⟨w, hw, ?_⟩ hj₁ hj₁' hj₂ hj₂'
    hA hB hcover hinter hglue⟩
  rcases w'.eq_or_eq_neg w (by simp) with rfl | rfl
  · exact absurd hglue (Manifold.Orientation.not_forall_eq_comp_inversion
      (by simp : (1 : WithTop ℕ∞) ≤ ∞) hi₁ hi₁' hi₂ hi₂' hj₁ hj₂ hw hw' hA hB)
  · intro x
    refine Manifold.Orientation.preservesAt_neg_left_iff.1 ?_
    rw [Manifold.Orientation.neg_ofModel]
    exact hw' x

end Manifold3
