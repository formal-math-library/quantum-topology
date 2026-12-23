/-
Diffeomorphisms of a surface with one boundary circle that keep the loops at its points.
-/
import Canon.Bridge.Proofs.Surface.ClosedModelOrientation
import Canon.Bridge.Proofs.Surface.PunctureNormal.ClosedIsotopy
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.Kernel
import Canon.Lemmas.StableMappingClass.Capping.Exactness
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.FillStep
import Canon.Lemmas.Topology.IsotopyHomeomorph
import Canon.Lemmas.StableMappingClass.Capping.Conjugation
import Canon.Lemmas.StableMappingClass.Holed.Proofs.FillingExistence
import Canon.Lemmas.Topology.IsotopyClassesConj

/-!
# Surfaces with one boundary circle

On a surface of positive genus with one boundary circle, a diffeomorphism which is the identity near
the boundary and keeps the classes of loops at boundary points is isotopic to the identity relative
to the boundary.  For genus at least two this is the injectivity of the boundary action; on a torus
with a hole the translations of the torus bring the centre of the filled hole back.

## Main results

* `StatementNotions.OpenModuli.KeepsPaths.classHom_eq_one_of_one_circle`.
-/

open Set Function Metric Topology
open StableMappingClass FundamentalGroup
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

section Torus

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- A diffeomorphism of a torus which fixes a point and is isotopic to the identity is so through
diffeomorphisms fixing the point. -/
theorem smoothIsotopicThrough_of_torus (hS : Surface.IsOfType S 1 0 0) {p : S} {f : S ≃ₜ S}
    (hf : f ∈ Surface.diffeoGroup o ({p} : Set S)) (h : Homeomorph.IsotopicThrough ⊤ f 1) :
    Surface.SmoothIsotopicThrough (𝓡∂ 2) (Surface.diffeoGroup o ({p} : Set S)) f 1 := by
  have hX := isOfType_closedModel 1
  have hb : (𝓡∂ 2).boundary S = ∅ := by
    rw [boundary_eq]
    exact eq_empty_of_forall_notMem fun x hx => hx (hS.isPlanarAt_of_closed x)
  obtain ⟨Ψ, hΨ⟩ := Surface.exists_diffeomorph_of_isOfType_punctured o
    (QuantumRep.closedModelOrientation 1) hS hX
  set G := (Ψ.toHomeomorph.symm.trans f).trans Ψ.toHomeomorph
  have hG := conj_mem_diffeoGroup_singleton Ψ ModelWithCorners.Boundaryless.boundary_eq_empty hΨ hf
  have hG1 : Homeomorph.IsotopicThrough ⊤ G 1 := by
    have h1 := h.conj_homeomorph (G' := ⊤) Ψ.toHomeomorph fun _ _ => trivial
    rwa [show Ψ.toHomeomorph.symm.trans ((1 : S ≃ₜ S).trans Ψ.toHomeomorph) = 1 from
      Homeomorph.ext fun y => Ψ.apply_symm_apply y] at h1
  obtain ⟨F, hF, hFs, hF0, hF1⟩ := (Surface.ClosedOriented.smoothIsotopicThrough_one_of_pos
    ⟨QuantumRep.closedModelOrientation 1, hX⟩ le_rfl (f := G) ⟨hG.1, image_empty _⟩ hG1).symm
  obtain ⟨T, hT, hTx, hTs, hTi⟩ := hX.exists_translations (QuantumRep.closedModelOrientation 1)
    (Or.inl ⟨rfl, rfl⟩) (Ψ p)
  have h1 := Surface.smoothIsotopicThrough_fixing_of_translations T hT hTx hTs hTi hF hFs hF0
    (by rw [hF1]; exact Surface.apply_eq_of_mem_diffeoGroup_singleton hG)
  have h2 := smoothIsotopicThrough_conj Ψ.symm hb (preserves_symm Ψ hΨ) h1
  rw [Ψ.symm_apply_apply, hF1] at h2
  convert h2 using 1
  · exact Homeomorph.ext fun x => by simp [G]
  · exact Homeomorph.ext fun x => (Ψ.symm_apply_apply x).symm

end Torus

/-- A map that fixes a point, on the loops there. -/
theorem mulEquivOfPath_map_eq {X : Type*} [TopologicalSpace X] {f : C(X, X)} {x : X} (hx : f x = x)
    (a : FundamentalGroup X x) :
    fundamentalGroupMulEquivOfPath ((Path.refl x).cast hx rfl) (map f x a) =
      fromPath (mapClass f hx hx (toPath a)) := by
  obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  have key : ∀ (z : X) (e : z = x) (r : Path z z),
      (Path.Homotopic.Quotient.mk ((Path.refl x).cast e rfl).symm).trans
        ((Path.Homotopic.Quotient.mk r).trans
          (Path.Homotopic.Quotient.mk ((Path.refl x).cast e rfl))) =
      (Path.Homotopic.Quotient.mk r).cast e.symm e.symm := by
    rintro _ rfl r
    simp
  rw [show map f x (Path.Homotopic.Quotient.mk r) =
      fromPath (Path.Homotopic.Quotient.mk (r.map f.continuous)) from rfl,
    fundamentalGroupMulEquivOfPath_mk, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans]
  exact key _ hx _

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} [T2Space S] [CompactSpace S]

/-- **Surfaces with one boundary circle.** -/
theorem KeepsPaths.classHom_eq_one_of_one_circle {g : ℕ} (hS : Surface.IsOfType S g 1 0)
    (hg : 1 ≤ g) {k : nearFixing o} (hk : KeepsPaths (k : S ≃ₜ S)) :
    DiscFilling.classHom o k = 1 := by
  have := hS.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨d, hdi, -, hdb, -⟩ := exists_boundary_circles_basis (m := 0) hS
  have hd : range (d 0) ⊆ (𝓡∂ 2).boundary S :=
    (subset_iUnion (fun k => range (d k)) 0).trans (hdb.trans boundary_eq.symm).subset
  rcases hg.eq_or_lt with rfl | hg
  · obtain ⟨S', _, _, _, o', Φ, hS', -, -⟩ :=
      DiscFilling.exists_filling o (n := 0) hS (d 0) (hdi 0) hd
    have := hS'.t2Space
    obtain ⟨c, hci, hc, hcr⟩ := Φ.exists_rimCircle
    have hcb : range c ⊆ (𝓡∂ 2).boundary S := by
      rintro x hx
      obtain ⟨y, hy, hyx⟩ := Φ.image_boundary.ge (Or.inr (hcr.le (mem_image_of_mem _ hx)))
      rwa [← Φ.injective_map hyx]
    have hc1 := hcb (mem_range_self 1)
    have hkc := k.2.1.1.2 _ hc1
    -- the extension is isotopic to the identity
    have hx : ((Φ.extend k : S' ≃ₜ S') : C(S', S')) (Φ.mapC (c 1)) = Φ.mapC (c 1) :=
      (Φ.extend_map k _).trans (congrArg Φ.map hkc)
    have hiso := smoothIsotopicThrough_of_torus hS' (o := o') (p := Φ.centre)
      (f := (Φ.extend k : S' ≃ₜ S')) ⟨(Φ.extend k).2.1, by
        show (Φ.extend k : S' ≃ₜ S') '' {Φ.centre} = {Φ.centre}
        rw [image_singleton, Φ.extend_centre]⟩
      (hS'.isotopicThrough_one_of_conj le_rfl _ ((Path.refl (Φ.mapC (c 1))).cast hx rfl) 1
        fun a => by
          obtain ⟨P, rfl⟩ := exists_mapClass_mapC_eq Φ (toPath a)
          refine (mulEquivOfPath_map_eq hx _).trans (Eq.trans (congrArg fromPath
            ((mapClass_extend_mapC Φ k hkc hkc hx hx P).trans (congrArg _ (hk hc1 hc1 _ _ P))))
            (DFunLike.congr_fun (map_one MulAut.conj) _).symm))
    -- what is left is a swirl about the disc, which conjugates
    obtain ⟨n, t, ht, hkt⟩ := Φ.exists_classHom_eq_swirl hiso
    have hcentre : circleClass c ^ n ∈ Subgroup.center (FundamentalGroup S (c 1)) := by
      refine Subgroup.mem_center_iff.2 fun a => ?_
      have h1 := (DiscFilling.mapOfEq_swirl_rim ht c hc (t.2.1.1.2 _ hc1) a).symm.trans
        ((mapOfEq_eq_mapClass _ _ a).trans (congrArg fromPath
          ((mapClass_eq_of_classHom_eq hkt hc1 hc1 (toPath a)).symm.trans
            (hk hc1 hc1 _ _ (toPath a)))))
      exact (mul_inv_eq_iff_eq_mul.1 h1).symm
    rw [hS.center_fundamentalGroup_eq_bot (by omega) (c 1), Subgroup.mem_bot] at hcentre
    obtain rfl := eq_zero_of_circleClass_zpow (m := 0) hS (Or.inl one_ne_zero) hci hcb hcentre
    have ht1 : t = 1 := Subtype.ext (Homeomorph.ext fun x => Φ.injective_map (by
      rw [ht x, Int.cast_zero, swirl_zero Φ.injective_disc]
      rfl))
    rw [hkt, ht1, map_one]
  · have hx₀ := hd (mem_range_self 1)
    refine injective_boundaryAction hS hg hx₀ (Eq.trans (MulEquiv.ext fun a => ?_) (map_one _).symm)
    exact (mapOfEq_eq_mapClass _ (k.2.1.1.2 _ hx₀) a).trans
      (congrArg fromPath (hk hx₀ hx₀ _ _ (toPath a)))

end StatementNotions.OpenModuli
