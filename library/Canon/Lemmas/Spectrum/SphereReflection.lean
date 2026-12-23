import Canon.AlgebraicTopology.Spectrum.ZTwoActionSpace
import Canon.Lemmas.AlgebraicTopology.BasedSpaceSpectrum
import Canon.Lemmas.Spectrum.SphereEndomorphisms

/-!
# The self homotopy equivalences of the sphere spectrum

The reflection of a line is an involution of the sphere spectrum of degree `-1`, and every self
homotopy equivalence is joined to the identity or to this reflection, but not to both: the monoid
`hAut(S)` has the components `ℤ/2`.

## Main definitions and results

* `CoordinateFree.sphereSpectrum.reflection`: the involution `v ↦ -v` of `S^V`.
* `CoordinateFree.sphereSpectrum.exists_involution`: `π_0 hAut(S) = ℤ/2`.
-/

universe u

open CategoryTheory OnePoint Topology Module
open scoped unitInterval Topology.Homotopy
open DeltaGeneratedQuillen (loopMap)

noncomputable section

namespace CoordinateFree

namespace Spectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}
  {X Y : Spectrum.{u, u} A}

/-- A homotopy is the same as a map out of the cylinder. -/
theorem homotopic_iff {f g : X ⟶ Y} : Homotopic f g ↔ Spectrum.homotopic A f g := by
  refine ⟨fun ⟨h, h₀, h₁, hc⟩ => ⟨?_⟩, fun ⟨H⟩ => ?_⟩
  · exact
      { map := fun V => ⟨_, hc V⟩
        map_base := fun V t => (h t).hom.map_base V
        map_structureMap := fun V W e t p => (h t).hom.map_structureMap V W e p
        map_zero := fun V x => congrArg (fun q : X ⟶ Y => q.hom.map V x) h₀
        map_one := fun V x => congrArg (fun q : X ⟶ Y => q.hom.map V x) h₁ }
  · refine ⟨fun t => ObjectProperty.homMk
      { map := fun V => (H.map V).curry t
        map_base := fun V => H.map_base V t
        map_structureMap := fun V W e p => H.map_structureMap V W e t p }, ?_, ?_,
      fun V => (H.map V).continuous⟩
    · exact ObjectProperty.hom_ext _
        (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext (H.map_zero V)))
    · exact ObjectProperty.hom_ext _
        (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext (H.map_one V)))

/-- Homotopic self homotopy equivalences are joined by a path. -/
theorem HomotopyAut.joined_of_homotopic {f g : HomotopyAut X} (h : Homotopic f.1 g.1) :
    Joined f g := by
  obtain ⟨h, h₀, h₁, hc⟩ := h
  have hf (t : I) : Homotopic (h t) f.1 :=
    .symm ⟨fun s => h (s * t), (congrArg h (zero_mul t)).trans h₀, congrArg h (one_mul t),
      fun V => (hc V).comp ((continuous_fst.mul continuous_const).prodMk continuous_snd)⟩
  obtain ⟨k, hk, hk'⟩ := f.2
  exact ⟨{
    toFun := fun t =>
      ⟨h t, k, ((hf t).comp (.refl k)).trans hk, ((Homotopic.refl k).comp (hf t)).trans hk'⟩
    continuous_toFun := Continuous.subtype_mk (continuous_induced_rng.2 (continuous_induced_rng.2
      (continuous_pi fun V => (ContinuousMap.curry ⟨_, hc V⟩).continuous))) _
    source' := Subtype.ext h₀
    target' := Subtype.ext h₁ }⟩

end Spectrum

namespace sphereSpectrum

open Spectrum (HomotopyAut)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

variable (V : (IndexingSet.univ : IndexingSet U))

/-- The involution of the sphere spectrum given by `v ↦ -v` on `S^V`. -/
def reflection : full U ⟶ full U :=
  ofPoint ((pointHomeomorph (full U) V).symm ⟨((unit U).map V).comp
    ⟨(Homeomorph.neg ↥V.1).onePointCongr, Homeomorph.continuous _⟩, (unit U).map_base V⟩)

theorem reflection_unit (v : OnePoint ↥V.1) :
    (reflection V).hom.map V ((unit U).map V v) = (unit U).map V (OnePoint.map Neg.neg v) := by
  rw [← pointHomeomorph_point, reflection, point_ofPoint, Homeomorph.apply_symm_apply]
  rfl

theorem reflection_comp_reflection : reflection V ≫ reflection V = 𝟙 _ := by
  refine hom_ext ((pointHomeomorph _ V).injective (Subtype.ext (ContinuousMap.ext fun v => ?_)))
  rw [pointHomeomorph_point, pointHomeomorph_point]
  refine (congrArg ((reflection V).hom.map V) (reflection_unit V v)).trans
    ((reflection_unit V _).trans (congrArg ((unit U).map V) ?_))
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v => exact congrArg OnePoint.some (neg_neg v)

variable {V} [IsUniverse U]

/-- The reflection of a line has degree `-1`. -/
theorem degree_reflection {ℓ : Ω^ (Fin (0 + 1)) (OnePoint ↥V.1) ∞} (hℓ : GenLoop.IsCollapse ℓ)
    (h : ∀ u, ℓ (fun i => σ (u i)) = OnePoint.map Neg.neg (ℓ u)) :
    degree hℓ (reflection V) = -1 := by
  rw [degree_eq_iff, zpow_neg_one]
  refine Eq.trans (congrArg GenLoop.homotopyClass (GenLoop.ext _ _ fun u => ?_))
    (GenLoop.homotopyClass_symmAt 0 (loopMap ((unit U).map V) ((unit U).map_base V) 1 ℓ))
  refine (reflection_unit V (ℓ u)).trans (congrArg ((unit U).map V) ((h u).symm.trans ?_))
  refine congrArg ℓ (funext fun i => ?_)
  rw [@Subsingleton.elim (Fin 1) _ i 0]
  exact (if_pos rfl).symm

/-- **The components of `hAut(S)` are `ℤ/2`.** -/
theorem exists_involution :
    ∃ s : HomotopyAut (full U), s * s = 1 ∧ ¬ Joined s 1 ∧ ∀ f, Joined f 1 ∨ Joined f s := by
  obtain ⟨W, hW⟩ := IndexingSet.exists_lt (zeroLevel U)
  obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt hW
  let V : (IndexingSet.univ : IndexingSet U) :=
    ⟨ℝ ∙ x, show FiniteDimensional ℝ ↥(ℝ ∙ x) from inferInstance⟩
  obtain ⟨ℓ, hℓ, hn⟩ := GenLoop.exists_isCollapse_onePoint (E := V.1) (d := 0)
    (finrank_span_singleton fun h => hx (h ▸ zero_mem _))
  have hr := degree_reflection hℓ hn
  have key {f g : HomotopyAut (full U)} (h : degree hℓ f.1 = degree hℓ g.1) : Joined f g :=
    HomotopyAut.joined_of_homotopic
      (Spectrum.homotopic_iff.2 ((degree_eq_degree_iff hℓ _ _).1 h))
  let s : HomotopyAut (full U) :=
    ⟨reflection V, reflection V, by rw [reflection_comp_reflection]; exact .refl _,
      by rw [reflection_comp_reflection]; exact .refl _⟩
  refine ⟨s, Subtype.ext (reflection_comp_reflection V), fun ⟨γ⟩ => ?_, fun f => ?_⟩
  · have hc : Continuous fun f : HomotopyAut (full U) => point f.1 :=
      (Spectrum.continuous_hom_apply (zeroLevel U) _).comp continuous_subtype_val
    have h := (degree_eq_degree_iff hℓ _ _).2 ((homotopic_iff_joined s.1 (𝟙 _)).2 ⟨γ.map hc⟩)
    exact absurd (hr.symm.trans (h.trans (degree_id hℓ))) (by decide)
  · obtain ⟨k, hk, -⟩ := f.2
    have h : degree hℓ f.1 * degree hℓ k = 1 := by
      rw [← degree_comp, ← degree_id hℓ, degree_eq_degree_iff]
      exact Spectrum.homotopic_iff.1 hk
    obtain h | h := Int.eq_one_or_neg_one_of_mul_eq_one h
    exacts [.inl (key (h.trans (degree_id hℓ).symm)), .inr (key (h.trans hr.symm))]

end sphereSpectrum

end CoordinateFree

end
