/-
Two connected open sets covering a simply connected space meet in a connected set.
-/
import Canon.Lemmas.Covering.Separation

/-!
# The middle between two sides

* `Separation.isPreconnected_inter_of_union`: if two connected open sets cover a simply connected
  space, their intersection is connected.
-/

open Set Topology VanKampen

namespace Separation

universe u

variable {X : Type u} [TopologicalSpace X]

/-- Two connected open sets covering a simply connected, locally path-connected space meet in a
connected set. -/
theorem isPreconnected_inter_of_union [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (hAc : IsPreconnected A) (hBc : IsPreconnected B)
    (hAB : A ∪ B = univ) : IsPreconnected (A ∩ B) := by
  classical
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hsub hdisj
  by_contra hcon
  simp only [not_or, not_subset] at hcon
  obtain ⟨⟨x, hx, hxu⟩, ⟨y, hy, hyv⟩⟩ := hcon
  let h : X → ℤˣ := fun z => if z ∈ u then 1 else -1
  have hΦ : IsCocycleOn A fun a b (_ : Path a b) => (1 : ℤˣ) :=
    ⟨fun _ _ _ _ => (mul_one 1).symm, fun _ _ _ _ _ => rfl⟩
  have hΨ : IsCocycleOn B fun a b (_ : Path a b) => (h a)⁻¹ * h b :=
    ⟨fun _ _ _ _ => by group, fun _ _ _ _ _ => rfl⟩
  obtain ⟨Θ, hΘ, hΘA, hΘB⟩ := exists_isCocycleOn_union_of_eq hA hB hΦ hΨ fun {a b} p hpA hpB => by
    have hp : range p ⊆ A ∩ B := by rintro _ ⟨t, rfl⟩; exact ⟨hpA t, hpB t⟩
    have he : range p ∩ (u ∩ v) = ∅ :=
      subset_eq_empty (inter_subset_inter_left _ hp) hdisj
    rcases isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_range p.continuous) u v hu hv
      (hp.trans hsub) he with hu' | hv'
    · simp [h, hu' (⟨0, p.source⟩ : a ∈ range p), hu' (⟨1, p.target⟩ : b ∈ range p)]
    · have out : ∀ z ∈ range p, z ∉ u := fun z hz hzu =>
        (eq_empty_iff_forall_notMem.1 he z) ⟨hz, hzu, hv' hz⟩
      simp [h, out a ⟨0, p.source⟩, out b ⟨1, p.target⟩]
  rw [hAB] at hΘ
  obtain ⟨w, hw⟩ := hΘ.exists_potential_of_loops fun {a} q _ => by
    have h1 := hΘ.map_eq (ContinuousMap.id X) (fun z => mem_univ z) q (Path.refl _)
    rw [congr_of_forall_eq Θ (q.map (ContinuousMap.id X).continuous) q fun _ => rfl] at h1
    rw [h1]
    exact hΘ.of_forall_eq_const (mem_univ _) _ fun _ => rfl
  obtain ⟨p, hp⟩ := (hA.isConnected_iff_isPathConnected.1 ⟨⟨x, hx.1⟩, hAc⟩).joinedIn x hx.1 y hy.1
  obtain ⟨q, hq⟩ := (hB.isConnected_iff_isPathConnected.1 ⟨⟨x, hx.2⟩, hBc⟩).joinedIn x hx.2 y hy.2
  have h1 := (hw p fun _ => mem_univ _).symm.trans (hΘA p hp)
  have h2 := ((hw q fun _ => mem_univ _).symm.trans (hΘB q hq)).symm.trans h1
  simp [h, hxu, (hsub hy).resolve_right hyv] at h2

end Separation
