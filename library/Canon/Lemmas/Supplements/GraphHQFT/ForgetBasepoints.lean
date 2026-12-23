/-
Coloured surfaces for the trivial group without their base points.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Colours
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Sum
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation
import Canon.Lemmas.Supplements.GraphHQFT.MoveBasepoints

/-!
# Forgetting the base points of a coloured surface

Over a one-point space and for the trivial group a coloured surface is a surface with coloured
marked points and base points.  The latter can be forgotten: a diffeomorphism of two such surfaces
that respects everything else is homotopic to an isomorphism.

## Main results

* `Supplements.GraphHQFT.exists_isoOnto_homotopic`.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT FurtherTheory.GraphHQFT Set Topology
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {M N : ColouredSurface S φ}

/-- A diffeomorphism carries a set with one point in every component to such a set. -/
theorem existsUnique_mem_image {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (g : M ≃ₜ N)
    {B : Set M} (h : ∀ m, ∃! p, p ∈ B ∧ p ∈ connectedComponent m) (n : N) :
    ∃! p, p ∈ g '' B ∧ p ∈ connectedComponent n := by
  have hc (q : M) : g q ∈ connectedComponent n ↔ q ∈ connectedComponent (g.symm n) := by
    have e := g.image_connectedComponentIn (mem_univ (g.symm n))
    rw [image_univ, g.surjective.range_eq, connectedComponentIn_univ, connectedComponentIn_univ,
      g.apply_symm_apply] at e
    rw [← e, g.injective.mem_set_image]
  obtain ⟨p, ⟨hp, hpn⟩, hu⟩ := h (g.symm n)
  refine ⟨g p, ⟨mem_image_of_mem _ hp, (hc p).2 hpn⟩, ?_⟩
  rintro _ ⟨⟨q, hq, rfl⟩, hqn⟩
  exact congrArg g (hu q ⟨hq, (hc q).1 hqn⟩)

/-- Over a one-point space a surface carries only one class of maps. -/
theorem eq_mapClass [Subsingleton X] (M : MarkedSurface X x)
    (c : BasedMap.HomotopyClass X x ↥M.marksᶜ (Subtype.val ⁻¹' M.basepoints)) : c = M.mapClass := by
  obtain ⟨f, hf⟩ := Quotient.exists_rep M.mapClass
  obtain ⟨g, rfl⟩ := Quotient.exists_rep c
  rw [← hf]
  exact congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))

/-- Let the group be trivial and the space a point.  An orientation preserving diffeomorphism of
coloured surfaces that carries marked points to marked points, with their directions, signs and
colours, but not the base points, is homotopic to an isomorphism of coloured surfaces. -/
theorem exists_isoOnto_homotopic [Subsingleton G] [Subsingleton X] (g : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.M)
    (ho : M.orientation.IsPreserving N.orientation g) (hm : ∀ m, g m ∈ N.marks ↔ m ∈ M.marks)
    (hd : ∀ a : M.marks, SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) g (a : M.M) (M.direction a).someVector)
      (N.direction ⟨g a, (hm a).2 a.2⟩).someVector)
    (hs : ∀ a : M.marks, N.sign ⟨g a, (hm a).2 a.2⟩ = M.sign a)
    (hc : ∀ (a : M.marks) {p : M.Point} {q : N.Point} (γ : M.Track p a)
      (γ' : N.Track q ⟨g a, (hm a).2 a.2⟩), Nonempty (M.colour γ ≅ N.colour γ')) :
    ∃ F : M.IsoOnto N univ, (⟨g, g.continuous⟩ : C(M.M, N.M)).Homotopic
      ⟨F.toFun, F.isLocalDiffeomorph.contMDiff.continuous⟩ := by
  have hB : Disjoint N.marks (g '' M.basepoints) := by
    refine disjoint_left.2 ?_
    rintro _ hq ⟨p, hp, rfl⟩
    exact disjoint_left.1 M.disjoint_marks ((hm p).1 hq) hp
  obtain ⟨f, hf, hfA, hfo, -, hfh, -⟩ := exists_diffeomorph_image_basepoints one_lt_two
    N.orientation.toOrientation N.finite_marks hB N.disjoint_marks
    (existsUnique_mem_image g.toHomeomorph M.existsUnique_basepoint) N.existsUnique_basepoint
  have hfa (a : N.M) (ha : a ∈ N.marks) : f a = a := (hfA a ha).self_of_nhds
  have hga (a : M.marks) : f (g a) = g a := hfa _ ((hm a).2 a.2)
  have hfm (m : M.M) : f (g m) ∈ N.marks ↔ m ∈ M.marks :=
    ⟨fun h => (hm m).1 ((f.injective (hfa _ h) : f (g m) = g m) ▸ h),
      fun h => (hga ⟨m, h⟩).symm ▸ (hm m).2 h⟩
  have hmark (a : M.marks) : (⟨f (g a), (hfm a).2 a.2⟩ : N.marks) = ⟨g a, (hm a).2 a.2⟩ :=
    Subtype.ext (hga a)
  let F : M.toMarkedSurface.IsoOnto N.toMarkedSurface univ :=
    { toFun := g.trans f
      isLocalDiffeomorph := (g.trans f).isLocalDiffeomorph
      injective := (g.trans f).injective
      range_eq := (g.trans f).surjective.range_eq
      isPreserving := ((N.orientation.isPreserving_iff_preservesAt N.orientation).2
        (hfo N.orientation.toOrientation)).comp ho (f.mdifferentiable (by simp))
          (g.mdifferentiable (by simp))
      mem_basepoints := fun m => by
        have hi : Function.Injective (f ∘ g) := f.injective.comp g.injective
        change (f ∘ g) m ∈ N.basepoints ↔ _
        rw [← hf, ← image_comp, hi.mem_set_image]
      mem_marks := hfm
      direction_eq := fun a => by
        let dir (b : N.marks) : EuclideanSpace ℝ (Fin 2) := (N.direction b).someVector
        have e : mfderiv (𝓡 2) (𝓡 2) (g.trans f) (a : M.M) = mfderiv (𝓡 2) (𝓡 2) g (a : M.M) :=
          Filter.EventuallyEq.mfderiv_eq
            ((g.continuous.tendsto (a : M.M)).eventually (hfA _ ((hm a).2 a.2)))
        have h : SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) g (a : M.M) (M.direction a).someVector :
          EuclideanSpace ℝ (Fin 2)) (dir ⟨g a, (hm a).2 a.2⟩) := hd a
        rw [← hmark a] at h
        exact e ▸ h
      sign_eq := fun a => (congrArg N.sign (hmark a)).trans (hs a)
      mapClass_comp := eq_mapClass _ _ }
  choose p t using fun a => M.exists_track a
  refine ⟨.ofTracks F (fun a => (t a).some) fun a => ?_,
    .comp hfh (.refl (⟨g, g.continuous⟩ : C(M.M, N.M)))⟩
  have h := hc a (q := F.point (p a)) (t a).some
  rw [← hmark a] at h
  exact (h _).some

end Supplements.GraphHQFT

end
