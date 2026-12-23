/-
Isotopies of surfaces with boundary, punctures and marked points are smooth up to homotopy.
-/
import Canon.Bridge.Proofs.Surface.PunctureNormal.Extension
import Canon.Lemmas.Checks.Surface.Proofs.MarkedIsotopy
import Canon.Lemmas.Surface.Proofs.FilledPuncture
import Canon.Lemmas.Surface.SmoothIsotopyComap
import Canon.Lemmas.Topology.IsotopyOverPuncture

/-!
# Isotopies of surfaces of finite type

On a surface of genus `g` with `b` boundary circles and `n` punctures, let a diffeomorphism be
isotopic to the identity through homeomorphisms that fix the boundary and preserve finitely many
marked points.  Then it is smoothly isotopic to the identity.

Route: induction on the number of punctures.  A compact surface is known
(`Checks.MarkedIsotopy.smoothIsotopicThrough_one_of_isotopic`).  A puncture is filled in, the
diffeomorphism is moved near it until it extends smoothly, and the new point is marked.

## Main result

* `Surface.IsOfType.smoothIsotopicThrough_one_of_isotopic`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- **Smooth isotopies from isotopies.**  A diffeomorphism of a surface of finite type is smoothly
isotopic to the identity relative to the boundary and finitely many marked points if it is isotopic
to it through homeomorphisms that fix the boundary and preserve the marked points. -/
theorem IsOfType.smoothIsotopicThrough_one_of_isotopic {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {P : Set S} {g b n : ℕ} (hS : IsOfType S g b n)
    (hP : P.Finite) (hPi : P ⊆ (𝓡∂ 2).interior S) {f : S ≃ₜ S} (hf : f ∈ diffeoGroup o P)
    (h : Homeomorph.IsotopicThrough
      (Homeomorph.fixing ((𝓡∂ 2).boundary S) ⊓ Homeomorph.preserving P) f 1) :
    SmoothIsotopicThrough (𝓡∂ 2) (diffeoGroup o P) f 1 := by
  induction n generalizing S with
  | zero => exact Checks.MarkedIsotopy.smoothIsotopicThrough_one_of_isotopic hS hP hPi hf h
  | succ n ih =>
    obtain ⟨Y, _, _, _, oY, j, p, hY, hj, hr, hjd, hjo, hp⟩ := hS.exists_filled_puncture o
    have := hY.t2Space
    have := hY.locallyPathConnectedSpace
    have : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
    have := hS.connectedSpace
    have hje : IsOpenEmbedding j := IsOpenEmbedding.of_continuous_injective_isOpenMap
      hjd.contMDiff.continuous hj hjd.isLocalHomeomorph.isOpenMap
    have hjp : ∀ x, j x ≠ p := fun x => hr.le (mem_range_self x)
    have hpP : p ∉ j '' P := fun ⟨x, _, hx⟩ => hjp x hx
    have hPf := (hP.image j).insert p
    have hb : ∀ x, j x ∈ (𝓡∂ 2).boundary Y ↔ x ∈ (𝓡∂ 2).boundary S := fun x =>
      Set.ext_iff.1 (hjd.preimage_boundary (by simp)) x
    -- the diffeomorphism extends over the puncture
    obtain ⟨f₀, hf₀⟩ : ∃ f₀ : Y ≃ₜ Y, ∀ x, f₀ (j x) = j (f x) := by
      obtain ⟨F, hF0, hF1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
      choose k _ hk using hF
      obtain ⟨E, -, hE, -⟩ := hje.exists_isotopy_over_puncture hr (F := k)
        (t₀ := (1 : unitInterval)) (F.continuous.congr fun q => (hk q.1 q.2).symm)
        (Homeomorph.ext fun x => (hk 1 x).trans (hF1 x))
      exact ⟨E 0, fun x => (hE 0 x).trans (congrArg j ((hk 0 x).trans (hF0 x)))⟩
    obtain ⟨f', hff', F, hF, hFp, -, hFj⟩ := exists_smoothIsotopic_extension (o := oY)
      finrank_euclideanSpace_fin hp hj hr hjd hjo hf f₀ hf₀
      ((hP.image j).isClosed.isOpen_compl.mem_nhds hpP) fun x hx h => h (mem_image_of_mem j hx)
    -- the extension is isotopic to the identity with the new point marked
    have hF' : F ∈ diffeoGroup oY (insert p (j '' P)) :=
      ⟨hF.1, by
        show F '' _ = _
        rw [image_insert_eq, hFp, show F '' (j '' P) = j '' P from hF.2]⟩
    have hFi : Homeomorph.IsotopicThrough (Homeomorph.fixing ((𝓡∂ 2).boundary Y) ⊓
        Homeomorph.preserving (insert p (j '' P))) F 1 := by
      have hle : diffeoGroup o P ≤
          Homeomorph.fixing ((𝓡∂ 2).boundary S) ⊓ Homeomorph.preserving P :=
        fun m hm => ⟨hm.1.2, hm.2⟩
      refine hje.isotopicThrough_extension hr (fun k hk k' hkk' hk'p => ?_) hFj hFp
        ((hff'.isotopicThrough.of_le hle).symm.trans h)
      refine ⟨fun y hy => ?_, ?_⟩
      · obtain ⟨x, rfl⟩ := hr.ge fun e : y = p =>
          ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint y).1 hy (e ▸ hp)
        exact (hkk' x).trans (congrArg j (hk.1 x ((hb x).1 hy)))
      · show k' '' _ = _
        conv_rhs => rw [← show k '' P = P from hk.2]
        rw [image_insert_eq, hk'p, image_image, image_image]
        exact congrArg _ (image_congr fun x _ => hkk' x)
    obtain ⟨K, hK, hKs, hK0, hK1⟩ := ih hY hPf (insert_subset hp (image_subset_iff.2 fun x hx =>
      ((hjd x).isInteriorPoint_iff (by simp)).1 (hPi hx))) hF' hFi
    have hKP : ∀ t, K t '' insert p (j '' P) = insert p (j '' P) := fun t => (hK t).2
    have hKp : ∀ t, K t p = p := fun t =>
      (isPreconnected_univ.constant_of_mapsTo hPf.isDiscrete (f := fun s => K s p)
        (hKs.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, p))).continuousOn
        (fun s _ => (hKP s).le (mem_image_of_mem _ (mem_insert _ _))) (mem_univ t)
        (mem_univ 1)).trans (by rw [hK1]; rfl)
    refine hff'.trans (smoothIsotopicThrough_comap hj hjd hjo (F := K) (fun t => ⟨(hK t).1, ?_⟩)
      hKs (fun t y => ?_) (fun x => ?_) fun x => ?_)
      (contMDiff_symm_of_mem_diffeoGroup hff'.mem_right)
    · show K t '' _ = _
      rw [← insert_sdiff_self_of_notMem hpP, image_sdiff (K t).injective, image_singleton, hKp, hKP]
    · rw [hr]
      exact not_congr ⟨fun h => (K t).injective (h.trans (hKp t).symm), fun h => h ▸ hKp t⟩
    · rw [hK0, hFj]
    · rw [hK1]; rfl

end Surface
