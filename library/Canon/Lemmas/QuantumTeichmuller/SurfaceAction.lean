/-
The symmetries of a Farey set act on its triangulations as the homeomorphisms of the surface act on
isotopy classes.
-/
import Canon.Lemmas.Checks.FareySet.IsotopyClass
import Canon.QuantumTeichmuller.ModularGroupoid

/-!
# The image of a triangulation under a mapping class

`FareySet.IdealTriangulation.map` moves the pairs of cusps of a triangulation by a symmetry of the
Farey set.  On the surface this is the image of an ideal triangulation under a homeomorphism.

* `FareySet.IdealTriangulation.exists_equiv_isotopyClass_map`: the bijection of the isotopy classes
  of ideal triangulations of the surface with the triangulations of the Farey set takes the image
  under a homeomorphism to the image under the action of its lifts.
-/

open Filter Topology Set

namespace FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {X : Type*} [TopologicalSpace X] [MulAction G X] [SimplyConnectedSpace X]
  {p : X → S} {cusp : C → Filter X} {ι κ : Type*}

/-- **The image under a mapping class.**  The isotopy classes of ideal triangulations of the surface
`S`, with edges indexed by `ι`, are in bijection with the triangulations of the Farey set: the class
of `mu` goes to the one in which a pair `s` of cusps has the index `i` exactly when a lift of the
edge `i` of `mu` joins the two cusps.  If a lift of the homeomorphism `φ` of `S` moves the cusps by
`Φ`, the class of the image of `mu` under `φ` goes to the image under `Φ`. -/
theorem exists_equiv_isotopyClass_map (T : IdealTriangulation G p cusp κ) :
    ∃ e : Quot (fun mu mu' : Σ n, Surface.IdealTriangulation S (Fin n) ι =>
        mu.2.IsIsotopic mu'.2 (Equiv.refl ι)) ≃ IdealTriangulation G p cusp ι,
      (∀ (φ : S ≃ₜ S) (Φ : orderNormalizer G C), (∃ Ψ : X ≃ₜ X, (∀ x, p (Ψ x) = φ (p x)) ∧
          ∀ c, Filter.map Ψ (cusp c) = cusp ((Φ : Equiv.Perm C) c)) →
        ∀ n (mu : Surface.IdealTriangulation S (Fin n) ι),
          e (Quot.mk _ ⟨n, mu.congr φ⟩) = IdealTriangulation.map Φ (e (Quot.mk _ ⟨n, mu⟩))) ∧
      ∀ mu s i, (e (Quot.mk _ mu)).label s = some i ↔ ∃ (w : Ioo (0 : ℝ) 1 → X) (a b : C),
        s = s(a, b) ∧ Continuous w ∧ Function.Injective (p ∘ w) ∧ range (p ∘ w) = mu.2.edgeSet i ∧
          Tendsto w (comap Subtype.val (𝓝 0)) (cusp a) ∧
          Tendsto w (comap Subtype.val (𝓝 1)) (cusp b) := by
  obtain ⟨e, he⟩ := Checks.FareySet.exists_equiv_isotopyClass (ι := ι) T
  refine ⟨e, ?_, he⟩
  rintro φ Φ ⟨Ψ, hΨ, hΦ⟩ n mu
  have hΨ' : ∀ x, p (Ψ.symm x) = φ.symm (p x) := fun x => by
    rw [φ.eq_symm_apply, ← hΨ, Ψ.apply_symm_apply]
  have hΦ' : ∀ c, Filter.map Ψ.symm (cusp c) = cusp ((Φ : Equiv.Perm C).symm c) := fun c => by
    conv_lhs => rw [← (Φ : Equiv.Perm C).apply_symm_apply c, ← hΦ, Filter.map_map,
      Homeomorph.symm_comp_self, Filter.map_id]
  refine ext_label_iff fun s i => (he _ s i).trans (Iff.trans ?_
    (he ⟨n, mu⟩ (Sym2.map ((Φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) s) i).symm)
  constructor
  · rintro ⟨w, a, b, rfl, hw, hi, hr, h0, h1⟩
    have hpw : p ∘ Ψ.symm ∘ w = φ.symm ∘ p ∘ w := funext fun t => hΨ' (w t)
    refine ⟨Ψ.symm ∘ w, _, _, rfl, Ψ.symm.continuous.comp hw, ?_, ?_,
      (tendsto_map'_iff.1 (tendsto_map.comp h0)).mono_right (hΦ' a).le, ?_⟩
    · rw [hpw]
      exact φ.symm.injective.comp hi
    · rw [hpw, range_comp, hr, Surface.IdealTriangulation.congr_edgeSet]
      exact φ.toEquiv.symm_image_image _
    · exact (tendsto_map.comp h1).mono_right (hΦ' b).le
  · rintro ⟨w, a, b, hs, hw, hi, hr, h0, h1⟩
    have hpw : p ∘ Ψ ∘ w = φ ∘ p ∘ w := funext fun t => hΨ (w t)
    refine ⟨Ψ ∘ w, (Φ : Equiv.Perm C) a, (Φ : Equiv.Perm C) b, ?_, Ψ.continuous.comp hw, ?_, ?_,
      (tendsto_map.comp h0).mono_right (hΦ a).le, (tendsto_map.comp h1).mono_right (hΦ b).le⟩
    · have := congrArg (Sym2.map (Φ : Equiv.Perm C)) hs
      rwa [orderNormalizer.map_map_inv] at this
    · rw [hpw]
      exact φ.injective.comp hi
    · rw [hpw, range_comp, hr, Surface.IdealTriangulation.congr_edgeSet]

end FareySet.IdealTriangulation
