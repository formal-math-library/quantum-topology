/-
Circles separate planar surfaces.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Published5.HalfSpaceChart

/-!
# Circles separate planar surfaces

## Main results

* `Published5.not_isPreconnected_diff_range`: a circle in a surface that embeds in the plane separates
  the surface, if it has a point off the boundary.
-/

open Set Topology TopManifold

namespace Published5

/-- A circle in a surface that embeds in the plane separates the surface, if the surface is flat at
one of the points of the circle. -/
theorem not_isPreconnected_diff_range {X : Type*} [TopologicalSpace X] {S : Set X} {f : S → ℂ}
    (hf : Continuous f) (hinj : Function.Injective f) {γ : Circle → X} (hγ : Continuous γ)
    (hγinj : Function.Injective γ) (hS : ∀ z, γ z ∈ S) {z₀ : Circle}
    (hflat : HasFlatChartAt 3 2 S (γ z₀)) : ¬ IsPreconnected (S \ range γ) := by
  intro hpre
  let g : Circle → ℂ := fun z => f ⟨γ z, hS z⟩
  have hg : Continuous g := hf.comp (hγ.subtype_mk _)
  have hginj : Function.Injective g := fun z w h => hγinj (congrArg Subtype.val (hinj h))
  have hK := isCompact_range hg
  -- the rest of the surface lies on one side of the circle
  let T : Set S := {s | (s : X) ∉ range γ}
  have hT : IsPreconnected T := by
    refine (IsInducing.subtypeVal.isPreconnected_image).1 ?_
    have h1 : Subtype.val '' T = S \ range γ := by
      ext x
      exact ⟨fun ⟨s, hs, hsx⟩ => hsx ▸ ⟨s.2, hs⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
    rwa [h1]
  have hsub : f '' T ⊆ Jordan.inside (range g) ∪ Jordan.outside (range g) := by
    rw [Jordan.inside_union_outside]
    rintro _ ⟨s, hs, rfl⟩ ⟨z, hz⟩
    exact hs ⟨z, congrArg Subtype.val (hinj hz)⟩
  -- the surface reaches both sides near a point where it is flat
  obtain ⟨Φ, hΦ, himage⟩ := hflat
  let k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun v => vector (v 0, v 1, 0)
  have hk : Continuous k := vector.continuous.comp (by fun_prop)
  have hkplane : ∀ v, k v ∈ coordPlane 3 2 := fun v i hi => by
    have h2 : i = 2 := by
      apply Fin.ext
      have := i.2
      show (i : ℕ) = 2
      omega
    rw [h2]
    rfl
  let U : Set (EuclideanSpace ℝ (Fin 2)) := k ⁻¹' Φ.target
  have hmem : ∀ v ∈ U, Φ.symm (k v) ∈ S := fun v hv => by
    obtain ⟨y, hy, hyv⟩ := himage.ge ⟨hv, hkplane v⟩
    rw [← hyv, Φ.left_inv hy.1]
    exact hy.2
  classical
  let F : EuclideanSpace ℝ (Fin 2) → ℂ := fun v => if hv : v ∈ U then f ⟨Φ.symm (k v), hmem v hv⟩ else 0
  have hF : ∀ v (hv : v ∈ U), F v = f ⟨Φ.symm (k v), hmem v hv⟩ := fun v hv => dif_pos hv
  have hopen : IsOpen (F '' U) := by
    refine Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp) (Φ.open_target.preimage hk) ?_ ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous fun v : U => f ⟨Φ.symm (k v), hmem v v.2⟩ :=
        hf.comp (Continuous.subtype_mk (Φ.continuousOn_symm.comp_continuous
          (hk.comp continuous_subtype_val) fun v => v.2) _)
      exact h1.congr fun v => (hF v v.2).symm
    · intro v hv w hw h
      rw [hF v hv, hF w hw] at h
      have h1 := vector.injective (Φ.symm.injOn hv hw (congrArg Subtype.val (hinj h)))
      simp only [Prod.mk.injEq] at h1
      ext i
      fin_cases i
      · exact h1.1
      · exact h1.2.1
  have hmem₀ : g z₀ ∈ F '' U := by
    have h1 : Φ (γ z₀) ∈ coordPlane 3 2 := (himage.le ⟨γ z₀, ⟨hΦ, hS z₀⟩, rfl⟩).2
    have h2 : k (WithLp.toLp 2 ![Φ (γ z₀) 0, Φ (γ z₀) 1]) = Φ (γ z₀) := by
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact (h1 2 le_rfl).symm
    have h3 : WithLp.toLp 2 ![Φ (γ z₀) 0, Φ (γ z₀) 1] ∈ U := by
      show k _ ∈ Φ.target
      rw [h2]
      exact Φ.map_source hΦ
    refine ⟨_, h3, ?_⟩
    rw [hF _ h3]
    exact congrArg f (Subtype.ext ((congrArg Φ.symm h2).trans (Φ.left_inv hΦ)))
  -- so the rest meets the inside and the outside
  have hmeet : ∀ V : Set ℂ, g z₀ ∈ closure V → Disjoint V (range g) → (f '' T ∩ V).Nonempty := by
    intro V hV hVd
    obtain ⟨y, ⟨v, hv, rfl⟩, hyV⟩ := mem_closure_iff.1 hV _ hopen hmem₀
    refine ⟨F v, ?_, hyV⟩
    rw [hF v hv] at hyV ⊢
    refine ⟨_, ?_, rfl⟩
    rintro ⟨z, hz⟩
    exact hVd.le_bot ⟨hyV, ⟨z, congrArg f (Subtype.ext hz)⟩⟩
  have hin := hmeet _ (frontier_subset_closure ((Jordan.frontier_inside_range hg hginj).ge ⟨z₀, rfl⟩))
    (Jordan.disjoint_inside _)
  have hout := hmeet _ (frontier_subset_closure ((Jordan.frontier_outside_range hg hginj).ge ⟨z₀, rfl⟩))
    (Jordan.disjoint_outside _)
  obtain ⟨y, hy, hy1, hy2⟩ := (hT.image f hf.continuousOn) _ _ (Jordan.isOpen_inside hK.isClosed)
    (Jordan.isOpen_outside hK.isClosed) hsub hin hout
  exact (Jordan.disjoint_inside_outside _).le_bot ⟨hy1, hy2⟩

end Published5
