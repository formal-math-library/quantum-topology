/-
Families of diffeomorphisms of a capped surface fixing the discs restrict to the bordered surface.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.StableMappingClass.Gluing.Homotopy
import Canon.Lemmas.StableMappingClass.Recon.Structures.Proofs.Orbits

/-!
# Restriction to the bordered surface

A smooth family over an extended simplex of diffeomorphisms of a capped surface which preserve
orientation and fix a neighbourhood of every closed disc is the extension of a family of
diffeomorphisms of the bordered surface which are the identity near the boundary.

## Main results

* `StableMappingClass.Recon.exists_diffeoFamilies_extendedFamily_eq`: the restriction.
-/

open Set Filter Topology Function Metric HigherBord StableMappingClass.Classifying
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

open Classifying (simplexPoint simplexPoint_val)

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] {o' : Manifold.Orientation (𝓡 2) X} {n l : ℕ}
  (κ : QuantumRep.Capping S X n)

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space X] [CompactSpace X] in
/-- A disc of radius two is open in the surface. -/
theorem isOpen_disc_ball (j : Fin n) : IsOpen (κ.disc j '' ball 0 2) :=
  Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball fun z _ =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun w => κ.contMDiff_disc j w)
      (κ.bijective_mfderiv_disc j z)

variable (hκ : o.Preserves o' κ.map)

omit [CompactSpace X] in
include hκ in
/-- **Families fixing neighbourhoods of the discs restrict to the bordered surface.** -/
theorem exists_diffeoFamilies_extendedFamily_eq (Φ : ExtSimplex l → X ≃ₜ X)
    (hΦ : ContMDiff (𝓘(ℝ, Fin (l + 1) → ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun w : (Fin (l + 1) → ℝ) × X => Φ (simplexPoint w.1) w.2)
    (hΦs : ∀ s, ContMDiff (𝓡 2) (𝓡 2) ∞ (Φ s).symm)
    (ho : ∀ s, o'.Preserves o' (Φ s))
    (hfix : ∀ s j z, ‖z‖ < 2 → Φ s (κ.disc j z) = κ.disc j z) :
    ∃ a : diffeoFamilies o l, ∀ s, extendedFamily κ a s = Φ s := by
  have hsymmfix : ∀ s j z, ‖z‖ < 2 → (Φ s).symm (κ.disc j z) = κ.disc j z := fun s j z hz =>
    (Φ s).symm_apply_eq.2 (hfix s j z hz).symm
  -- the complement of the open discs is invariant
  have hinv : ∀ (F : X ≃ₜ X), (∀ j z, ‖z‖ < 2 → F (κ.disc j z) = κ.disc j z) → ∀ x : S,
      F (κ.map x) ∈ range κ.map := fun F hF x => by
    rcases κ.exists_eq_map_or_disc (F (κ.map x)) with h | ⟨j, z, hz, h⟩
    · exact h
    · have h' := hF j z (hz.trans one_lt_two)
      rw [h] at h'
      have e : κ.map x = κ.disc j z := F.injective (h'.symm.trans (h ▸ rfl))
      exact absurd (κ.one_le_norm_of_eq e) (not_le.2 hz)
  choose A hA using fun (s : ExtSimplex l) (x : S) => hinv (Φ s) (hfix s) x
  choose A' hA' using fun (s : ExtSimplex l) (x : S) => hinv (Φ s).symm (hsymmfix s) x
  have hAA' : ∀ s x, A s (A' s x) = x := fun s x => κ.injective_map (by
    rw [hA, hA', Homeomorph.apply_symm_apply])
  have hA'A : ∀ s x, A' s (A s x) = x := fun s x => κ.injective_map (by
    rw [hA', hA, Homeomorph.symm_apply_apply])
  have hem : IsClosedEmbedding κ.map := κ.isClosedEmbedding_map
  have hcont : ∀ (F : X ≃ₜ X) (B : S → S), (∀ x, κ.map (B x) = F (κ.map x)) → Continuous B :=
    fun F B h => hem.isInducing.continuous_iff.2
      ((F.continuous.comp κ.contMDiff_map.continuous).congr fun x => (h x).symm)
  let H : ExtSimplex l → S ≃ₜ S := fun s =>
    { toFun := A s
      invFun := A' s
      left_inv := hA'A s
      right_inv := hAA' s
      continuous_toFun := hcont _ _ (hA s)
      continuous_invFun := hcont _ _ (hA' s) }
  -- near the boundary the members are the identity
  obtain ⟨V, hV, hVb, hVfix⟩ : ∃ V : Set S, IsOpen V ∧ (𝓡∂ 2).boundary S ⊆ V ∧
      ∀ x ∈ V, ∀ s, A s x = x ∧ A' s x = x := by
    refine ⟨κ.map ⁻¹' ⋃ j, κ.disc j '' ball 0 2,
      (isOpen_iUnion fun j => isOpen_disc_ball κ j).preimage κ.contMDiff_map.continuous,
      fun b hb => ?_, fun x hx s => ?_⟩
    · have h : κ.map b ∈ ⋃ j, κ.disc j '' sphere 0 1 := κ.image_boundary ▸ mem_image_of_mem _ hb
      obtain ⟨j, z, hz, hzb⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨j, z, mem_ball_zero_iff.2
        ((mem_sphere_zero_iff_norm.1 hz).trans_lt one_lt_two), hzb⟩
    · obtain ⟨j, z, hz, hzx⟩ := mem_iUnion.1 hx
      rw [mem_ball_zero_iff] at hz
      exact ⟨κ.injective_map (by rw [hA, ← hzx, hfix s j z hz]),
        κ.injective_map (by rw [hA', ← hzx, hsymmfix s j z hz])⟩
  -- smoothness of maps over the maps of the surface
  have hsmooth : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (F : P × X → X)
      (B : S × P → S), ContMDiff (𝓘(ℝ, P).prod (𝓡 2)) (𝓡 2) ∞ F →
      (∀ w, κ.map (B w) = F (w.2, κ.map w.1)) → (∀ x ∈ V, ∀ p, B (x, p) = x) →
      Continuous B → (∀ w, w.1 ∉ (𝓡∂ 2).boundary S → B w ∉ (𝓡∂ 2).boundary S) →
      ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, P)) (𝓡∂ 2) ∞ B := by
    intro P _ _ F B hF hB hid hc hint w
    by_cases hw : w.1 ∈ (𝓡∂ 2).boundary S
    · refine contMDiffAt_fst.congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hV.mem_nhds (hVb hw))]
        with z hz
      exact hid _ hz _
    · have hi := hint w hw
      rw [← (𝓡∂ 2).compl_interior, notMem_compl_iff] at hi
      have hloc := isLocalDiffeomorphAt_of_interior κ.contMDiff_map κ.bijective_mfderiv_map hi
      have h1 : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, P)) (𝓡 2) ∞ (fun z => F (z.2, κ.map z.1)) w :=
        (hF _).comp w (contMDiffAt_snd.prodMk ((κ.contMDiff_map _).comp w contMDiffAt_fst))
      have h2 : ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ hloc.localInverse (F (w.2, κ.map w.1)) :=
        hB w ▸ hloc.localInverse_contMDiffAt
      refine (h2.comp w h1).congr_of_eventuallyEq ?_
      filter_upwards [hc.continuousAt.eventually hloc.localInverse_eventuallyEq_left] with z hz
      change B z = hloc.localInverse (F (z.2, κ.map z.1))
      rw [← hB z]
      exact hz.symm
  have hAint : ∀ (B B' : S → S), (∀ x, B' (B x) = x) → (∀ x ∈ V, B' x = x) →
      ∀ x, x ∉ (𝓡∂ 2).boundary S → B x ∉ (𝓡∂ 2).boundary S := fun B B' h hid x hx hb => by
    have e := hid _ (hVb hb)
    rw [h x] at e
    exact hx (e ▸ hb)
  have hsA : ∀ s, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (A s) ∧ ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (A' s) := by
    intro s
    have hΦ1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun w : ℝ × X => Φ s w.2 := by
      have h : ContMDiff (𝓡 2) (𝓡 2) ∞ fun y => Φ (simplexPoint s.1) y :=
        hΦ.comp (contMDiff_const.prodMk contMDiff_id)
      rw [simplexPoint_val] at h
      exact h.comp contMDiff_snd
    have h1 := hsmooth (P := ℝ) (fun w => Φ s w.2) (fun w => A s w.1) hΦ1 (fun w => hA s w.1)
      (fun x hx _ => (hVfix x hx s).1) ((hcont _ _ (hA s)).comp continuous_fst)
      fun w hw => hAint (A s) (A' s) (hA'A s) (fun x hx => (hVfix x hx s).2) w.1 hw
    have h2 := hsmooth (P := ℝ) (fun w => (Φ s).symm w.2) (fun w => A' s w.1)
      ((hΦs s).comp contMDiff_snd) (fun w => hA' s w.1)
      (fun x hx _ => (hVfix x hx s).2) ((hcont _ _ (hA' s)).comp continuous_fst)
      fun w hw => hAint (A' s) (A s) (hAA' s) (fun x hx => (hVfix x hx s).1) w.1 hw
    exact ⟨h1.comp (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ)))),
      h2.comp (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ))))⟩
  have hor : ∀ s, o.Preserves o (A s) := fun s x => by
    by_cases hx : x ∈ (𝓡∂ 2).boundary S
    · refine (o.preservesAt_id x).congr_of_eventuallyEq ?_
      filter_upwards [hV.mem_nhds (hVb hx)] with y hy
      exact (hVfix y hy s).1.symm
    · have hi := hAint (A s) (A' s) (hA'A s) (fun x hx => (hVfix x hx s).2) x hx
      rw [← (𝓡∂ 2).compl_interior, notMem_compl_iff] at hi
      have hloc := isLocalDiffeomorphAt_of_interior κ.contMDiff_map κ.bijective_mfderiv_map hi
      have hψ : MDifferentiableAt (𝓡 2) (𝓡∂ 2) hloc.localInverse (κ.map (A s x)) :=
        hloc.localInverse_mdifferentiableAt (by simp)
      have hli : o'.PreservesAt o hloc.localInverse (κ.map (A s x)) :=
        Manifold.Orientation.PreservesAt.of_comp_right (hκ (A s x))
          ((o.preservesAt_id _).congr_of_eventuallyEq hloc.localInverse_eventuallyEq_left.symm) hψ
          ((κ.contMDiff_map _).mdifferentiableAt (by simp))
      have hΦd : MDifferentiableAt (𝓡∂ 2) (𝓡 2) (Φ s ∘ κ.map) x := by
        have h : ContMDiff (𝓡 2) (𝓡 2) ∞ fun y => Φ (simplexPoint s.1) y :=
          hΦ.comp (contMDiff_const.prodMk contMDiff_id)
        rw [simplexPoint_val] at h
        exact ((h _).comp x (κ.contMDiff_map x)).mdifferentiableAt (by simp)
      rw [hA] at hli hψ
      refine (Manifold.Orientation.PreservesAt.comp (f := Φ s ∘ κ.map) (g := hloc.localInverse) hli
        (Manifold.Orientation.PreservesAt.comp (f := κ.map) (g := Φ s) (ho s _) (hκ x) ?_ ?_)
        hψ hΦd).congr_of_eventuallyEq ?_
      · have h : ContMDiff (𝓡 2) (𝓡 2) ∞ fun y => Φ (simplexPoint s.1) y :=
          hΦ.comp (contMDiff_const.prodMk contMDiff_id)
        rw [simplexPoint_val] at h
        exact (h _).mdifferentiableAt (by simp)
      · exact (κ.contMDiff_map x).mdifferentiableAt (by simp)
      · filter_upwards [(hcont _ _ (hA s)).continuousAt.eventually
          hloc.localInverse_eventuallyEq_left] with z hz
        change hloc.localInverse (Φ s (κ.map z)) = A s z
        rw [← hA]
        exact hz
  have hmem : ∀ s, H s ∈ nearFixing o := fun s =>
    ⟨⟨⟨⟨(hsA s).1, (hsA s).2, hor s⟩, fun b hb => (hVfix b (hVb hb) s).1⟩, image_empty _⟩,
      fun b hb => eventually_of_mem (hV.mem_nhds (hVb hb)) fun x hx => (hVfix x hx s).1⟩
  have hjoint : Continuous fun w : S × (Fin (l + 1) → ℝ) => A (simplexPoint w.2) w.1 :=
    hem.isInducing.continuous_iff.2 ((hΦ.continuous.comp (continuous_snd.prodMk
      (κ.contMDiff_map.continuous.comp continuous_fst))).congr fun w => (hA _ _).symm)
  have hf : IsDiffeoFamily o fun s => (⟨H s, hmem s⟩ : nearFixing o) := by
    refine ⟨?_, fun b hb s => ?_⟩
    · exact hsmooth (fun w => Φ (simplexPoint w.1) w.2) (fun w => A (simplexPoint w.2) w.1) hΦ
        (fun w => hA _ _) (fun x hx p => (hVfix x hx _).1) hjoint fun w hw =>
          hAint (A _) (A' _) (hA'A _) (fun x hx => (hVfix x hx _).2) w.1 hw
    · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hV.mem_nhds (hVb hb))]
        with w hw
      exact (hVfix _ hw w.2).1
  refine ⟨⟨fun s => ⟨H s, hmem s⟩, hf⟩, fun s => ?_⟩
  refine (eq_extendMap κ.injective_map (fun x => (hA s x).symm) fun q hq => ?_).symm
  rcases κ.exists_eq_map_or_disc q with ⟨x, hx⟩ | ⟨j, z, hz, rfl⟩
  · exact absurd ⟨x, hx⟩ hq
  · exact hfix s j z (hz.trans one_lt_two)

end StableMappingClass.Recon
