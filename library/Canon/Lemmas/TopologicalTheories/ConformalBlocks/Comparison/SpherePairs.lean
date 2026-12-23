/-
Pairs of labelled spheres glued at a point of each: points, morphisms and non-zero spaces.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.ClusterExtension
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.ComponentExtension
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.RankZero
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereComparison

/-!
# Pairs of labelled spheres

The points of two labelled spheres glued at a point of each, the morphisms between labelled
spheres with the same labels, and the spaces of the glued sphere which are not zero.

## Main results

* `FarTopology.ConformalBlocks.card_points_of_pair`: the number of points after glueing.
* `FarTopology.ConformalBlocks.exists_hom_of_equiv`: spheres with the same labels are isomorphic.
* `FarTopology.ConformalBlocks.exists_hom_of_isBoxy`: the case of spheres of boxes.
* `FarTopology.ConformalBlocks.nontrivial_of_pair`,
  `FarTopology.ConformalBlocks.nontrivial_of_pair_disc`: spaces which are not zero.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ] {A B Z : Labeled Λ} {a : A.toMarkedSurface.points}
  {b : B.toMarkedSurface.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2)
      (sumInl A.toMarkedSurface B.toMarkedSurface a :
        (A.toMarkedSurface.union B.toMarkedSurface).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2)
      (sumInr A.toMarkedSurface B.toMarkedSurface b :
        (A.toMarkedSurface.union B.toMarkedSurface).surface.carrier))}
  {G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ b) c
    Z.toMarkedSurface}

/-- A point of the glued surface lies over a point of one of the two surfaces other than the
glued ones, with its label. -/
theorem IsPairLabelling.point_cases (h : IsPairLabelling G) (y : Z.toMarkedSurface.points) :
    (∃ x, x ≠ a ∧ G.collapse y = Sum.inl x.1 ∧ Z.label y = A.label x) ∨
      ∃ x, x ≠ b ∧ G.collapse y = Sum.inr x.1 ∧ Z.label y = B.label x := by
  obtain ⟨hys, hyS⟩ := (G.mem_points_iff y).1 y.2
  have hmem := G.bijOn_collapse.mapsTo hys
  have hl : Z.label y = (A.sum B).label ⟨G.collapse y, hyS⟩ := h.label_eq y _ rfl
  generalize G.collapse y = s at hyS hmem hl
  rcases s with u | u
  · exact Or.inl ⟨⟨u, Finset.inl_mem_disjSum.1 hyS⟩, fun e => hmem
      (Or.inl (congrArg Sum.inl (congrArg Subtype.val e))), rfl, hl⟩
  · exact Or.inr ⟨⟨u, Finset.inr_mem_disjSum.1 hyS⟩, fun e => hmem
      (Or.inr (congrArg Sum.inr (congrArg Subtype.val e))), rfl, hl⟩

/-- Two points over one point are equal. -/
theorem IsPairLabelling.point_ext (_ : IsPairLabelling G) {y y' : Z.toMarkedSurface.points}
    (h : G.collapse y = G.collapse y') : y = y' :=
  Subtype.ext (G.bijOn_collapse.injOn ((G.mem_points_iff y.1).1 y.2).1
    ((G.mem_points_iff y'.1).1 y'.2).1 h)

/-- **The number of points after glueing.** -/
theorem card_points_of_pair (h : IsPairLabelling G) :
    Z.toMarkedSurface.points.card + 2 =
      A.toMarkedSurface.points.card + B.toMarkedSurface.points.card := by
  classical
  let g : {x : A.toMarkedSurface.points // x ≠ a} ⊕ {x : B.toMarkedSurface.points // x ≠ b} →
      Z.toMarkedSurface.points :=
    Sum.elim (fun x => (h.exists_point_inl x.2).choose) fun x => (h.exists_point_inr x.2).choose
  have hg : ∀ s, G.collapse (g s) = Sum.map (fun x => x.1.1) (fun x => x.1.1) s :=
    Sum.rec (fun x => (h.exists_point_inl x.2).choose_spec.1)
      fun x => (h.exists_point_inr x.2).choose_spec.1
  have hbij : Function.Bijective g := by
    refine ⟨fun s t e => ?_, fun y => ?_⟩
    · refine (Subtype.val_injective.comp Subtype.val_injective).sumMap
        (Subtype.val_injective.comp Subtype.val_injective) ?_
      exact (hg s).symm.trans ((congrArg (fun z => G.collapse (z : _).1) e).trans (hg t))
    · rcases h.point_cases y with ⟨x, hx, he, -⟩ | ⟨x, hx, he, -⟩
      · exact ⟨.inl ⟨x, hx⟩, h.point_ext ((hg _).trans he.symm)⟩
      · exact ⟨.inr ⟨x, hx⟩, h.point_ext ((hg _).trans he.symm)⟩
  have e := Fintype.card_congr (Equiv.ofBijective g hbij)
  simp only [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Fintype.card_coe] at e
  have := Finset.card_pos.2 ⟨_, a.2⟩
  have := Finset.card_pos.2 ⟨_, b.2⟩
  omega

variable {β : Λ}

/-- Boxes glued to boxes and one more point give a sphere of boxes with that point. -/
theorem IsPairLabelling.isBoxy (h : IsPairLabelling G) (hZ : IsSphere Z.toMarkedSurface)
    (hA : ∀ x, x ≠ a → A.label x = β) {i : B.toMarkedSurface.points}
    (hB : ∀ x, x ≠ b → x ≠ i → B.label x = β) {y : Z.toMarkedSurface.points}
    (hy : G.collapse y = Sum.inr i.1) : IsBoxy β Z y := by
  refine ⟨hZ, fun z hz => ?_⟩
  rcases h.point_cases z with ⟨x, hx, -, hl⟩ | ⟨x, hx, he, hl⟩
  · exact hl.trans (hA x hx)
  · exact hl.trans (hB x hx fun e => hz (h.point_ext (he.trans (e ▸ hy.symm))))

/-- Boxes and one more point glued to boxes give a sphere of boxes with that point. -/
theorem IsPairLabelling.isBoxy_left (h : IsPairLabelling G) (hZ : IsSphere Z.toMarkedSurface)
    {i : A.toMarkedSurface.points} (hA : ∀ x, x ≠ a → x ≠ i → A.label x = β)
    (hB : ∀ x, x ≠ b → B.label x = β) {y : Z.toMarkedSurface.points}
    (hy : G.collapse y = Sum.inl i.1) : IsBoxy β Z y := by
  refine ⟨hZ, fun z hz => ?_⟩
  rcases h.point_cases z with ⟨x, hx, he, hl⟩ | ⟨x, hx, -, hl⟩
  · exact hl.trans (hA x hx fun e => hz (h.point_ext (he.trans (e ▸ hy.symm))))
  · exact hl.trans (hB x hx)

/-- Boxes glued to boxes give boxes. -/
theorem IsPairLabelling.isAllBox (h : IsPairLabelling G) (hZ : IsSphere Z.toMarkedSurface)
    (hA : ∀ x, x ≠ a → A.label x = β) (hB : ∀ x, x ≠ b → B.label x = β) : IsAllBox β Z := by
  refine ⟨hZ, fun z => ?_⟩
  rcases h.point_cases z with ⟨x, hx, -, hl⟩ | ⟨x, hx, -, hl⟩
  · exact hl.trans (hA x hx)
  · exact hl.trans (hB x hx)

omit [LabelSet Λ] in
/-- A morphism carries the label of a point along. -/
theorem MapsPoint.label_eq {X Y : Labeled Λ} {f : X ⟶ Y} {x : X.toMarkedSurface.points}
    {y : Y.toMarkedSurface.points} (h : MapsPoint f x y) : Y.label y = X.label x := by
  obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  rw [← f.preservesLabels φ hφ x]
  exact congrArg Y.label (Subtype.ext (h φ hφ).symm)

omit [LabelSet Λ] in
/-- **Spheres with the same labels are isomorphic**, with any matching of their points. -/
theorem exists_hom_of_equiv {X Y : Labeled Λ} (hX : IsSphere X.toMarkedSurface)
    (hY : IsSphere Y.toMarkedSurface) (e : X.toMarkedSurface.points ≃ Y.toMarkedSurface.points)
    (he : ∀ x, Y.label (e x) = X.label x) : ∃ f : X ⟶ Y, ∀ x, MapsPoint f x (e x) := by
  classical
  let eX := (Fintype.equivFin X.toMarkedSurface.points).symm
  have := hX.1
  have := hY.1
  obtain ⟨f₁, hf₁⟩ := exists_markedDiffeo_standardSphere hX.2 _ eX
  obtain ⟨f₂, hf₂⟩ := exists_markedDiffeo_standardSphere hY.2 _ (eX.trans e)
  let φ : Morphism.MarkedDiffeo X.toMarkedSurface Y.toMarkedSurface :=
    ⟨f₁.1.trans f₂.1.symm, f₁.2.trans f₂.2.symm⟩
  have hφ : ∀ x : X.toMarkedSurface.points, φ.1 x = (e x).1 := fun x => by
    obtain ⟨j, rfl⟩ := eX.surjective x
    show f₂.1.symm (f₁.1 (eX j)) = _
    rw [hf₁ j, ← hf₂ j]
    exact f₂.1.symm_apply_apply _
  exact ⟨⟨⟨Quot.mk _ φ, 0⟩, Morphism.preservesLabels_of_mk φ rfl fun x =>
    (congrArg Y.label (Subtype.ext (hφ x))).trans (he x)⟩,
    fun x => mapsPoint_of_mk φ rfl (hφ x)⟩

omit [LabelSet Λ] in
/-- **Spheres of boxes of one size with the same further label are isomorphic.** -/
theorem exists_hom_of_isBoxy {X Y : Labeled Λ} {x : X.toMarkedSurface.points}
    {y : Y.toMarkedSurface.points} (hX : IsBoxy β X x) (hY : IsBoxy β Y y)
    (hl : Y.label y = X.label x)
    (hc : X.toMarkedSurface.points.card = Y.toMarkedSurface.points.card) :
    ∃ f : X ⟶ Y, MapsPoint f x y := by
  classical
  let e₀ := Finset.equivOfCardEq hc
  let e := e₀.trans (Equiv.swap (e₀ x) y)
  have he : e x = y := Equiv.swap_apply_left _ _
  obtain ⟨f, hf⟩ := exists_hom_of_equiv hX.1 hY.1 e fun z => by
    by_cases hz : z = x
    · rw [hz, he, hl]
    · rw [hX.2 z hz, hY.2 _ fun h => hz (e.injective (h.trans he.symm))]
  exact ⟨f, he ▸ hf x⟩

variable [Finite Λ] {V : BordismB.ModularFunctor Λ}

/-- **A glueing of spaces which are not zero is not zero.** -/
theorem nontrivial_of_pair (h : IsPairLabelling G) [Nontrivial (V.obj A)]
    [Nontrivial (V.obj B)] : Nontrivial (V.obj Z) :=
  (surjective_pairComponent (V := V) h).nontrivial

omit [LabelSet Λ] [Finite Λ] in
/-- The point of a disc. -/
theorem eq_standardNumbering_one (x : (standardSphere 1).points) :
    x = standardNumbering 1 0 := by
  obtain ⟨j, rfl⟩ := (standardNumbering 1).surjective x
  rw [Subsingleton.elim j 0]

/-- **Capping keeps zero spaces zero**: the disc with the label of the unit glued to a surface
gives a space which is zero only with that of the surface. -/
theorem nontrivial_of_pair_disc {X Z : Labeled Λ} {q : X.toMarkedSurface.points} {c : _}
    {G : ((standardLabeled fun _ : Fin 1 => (LabelSet.one : Λ)).toMarkedSurface.union
        X.toMarkedSurface).Glueing (sumInl _ _ (standardNumbering 1 0)) (sumInr _ _ q) c
      Z.toMarkedSurface} (h : IsPairLabelling G) [Nontrivial (V.obj Z)] :
    Nontrivial (V.obj X) := by
  by_contra hX
  rw [not_nontrivial_iff_subsingleton] at hX
  obtain ⟨z, hz⟩ := exists_ne (0 : V.obj Z)
  refine hz (eq_zero_of_pairComponent h fun μ => ?_)
  by_cases hμ : μ = (LabelSet.one : Λ)
  · subst hμ
    refine of_relabel_self h (fun la lb h' => pairComponent V h' z = 0 →
      pairComponent V (h.relabel LabelSet.one) z = 0) (fun e => e) ?_
    have : Subsingleton (V.obj (Labeled.mk X.toMarkedSurface X.label)) := hX
    exact Subsingleton.elim _ _
  · have hl : (relabel (standardLabeled fun _ : Fin 1 => (LabelSet.one : Λ))
        (standardNumbering 1 0) μ).label (standardNumbering 1 0) = μ := relabel_label_self _ _ _
    have h0 := (V.finrank_sphere_one (standardPoints 1) (standardRay 1)
      (relabel (standardLabeled fun _ : Fin 1 => (LabelSet.one : Λ)) (standardNumbering 1 0)
        μ).label (standardNumbering 1 0) eq_standardNumbering_one).2 (hl.trans_ne hμ)
    have : Subsingleton (V.obj (relabel (standardLabeled fun _ : Fin 1 => (LabelSet.one : Λ))
        (standardNumbering 1 0) μ)) := (Module.finrank_zero_iff (R := ℂ)
      (M := V.obj (Labeled.mk (markedSphere (standardPoints 1) (standardRay 1)) _))).1 h0
    exact Subsingleton.elim _ _

end FarTopology.ConformalBlocks
