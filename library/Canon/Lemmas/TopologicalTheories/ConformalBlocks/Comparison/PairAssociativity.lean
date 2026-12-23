/-
The components along two glueings of three surfaces agree.
-/
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.GlueingHomeomorph
import Canon.Lemmas.Bordism.MarkedMorphismLaws
import Canon.Lemmas.Bordism.SphereTorus.PlaneRay
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.GlueingUnionRight
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PairComponent
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SourceTransport
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.UnitLabel

/-!
# Components of three surfaces in a line

Three surfaces `C`, `A`, `B` are glued in a line in two orders.  When the two orders collapse the
twice glued surface in the same way, the two iterated components of a vector agree: each of them
is one component of the disjoint union of the three surfaces, where the glueing isomorphisms of
the two orders are compared.

## Main results

* `FarTopology.ConformalBlocks.map_pairComponent_unionIso_left`,
  `FarTopology.ConformalBlocks.map_pairComponent_unionIso_right`: a component beside a surface.
* `FarTopology.ConformalBlocks.pairComponent_assoc_of_doubleCut`,
  `FarTopology.ConformalBlocks.pairComponent_assoc_of_collapse`: the two iterated components.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface BordismB.SphereTorus AlgebraicTopology
  Set Filter
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

/-- A disjoint union of surfaces without first cohomology has none. -/
theorem subsingleton_cohomology_union (S T : MarkedSurface)
    [Subsingleton (singularCohomologyB ℤ S.surface.carrier ℤ 1)]
    [Subsingleton (singularCohomologyB ℤ T.surface.carrier ℤ 1)] :
    Subsingleton (singularCohomologyB ℤ (S.union T).surface.carrier ℤ 1) :=
  subsingleton_of_forall_eq 0 fun a =>
    singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero
      (X := S.surface.carrier) (Y := T.surface.carrier) ℤ ℤ 1 a (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- A point of the seam is a limit of points off the seam whose collapses tend to the first
point of the glueing. -/
theorem exists_tendsto_collapse_of_mem_seam (G : S.Glueing p q c S') {y : S'.surface.carrier}
    (hy : y ∈ range G.seam) :
    ∃ f : ℝ → S'.surface.carrier, Tendsto f (𝓝[>] 0) (𝓝 y) ∧
      (∀ᶠ r in 𝓝[>] (0 : ℝ), f r ∉ range G.seam) ∧
      Tendsto (fun r => G.collapse (f r)) (𝓝[>] 0) (𝓝 (p : S.surface.carrier)) := by
  obtain ⟨u, rfl⟩ := hy
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, hA, -, -, -, -, hΨ, hΨ0, hpos, -⟩ := G.exists_polar
  obtain ⟨θ, hθ⟩ := exists_planeRay_eq (Module.Ray.map A.symm u)
  have hu : Module.Ray.map A (planeRay θ) = u := by
    rw [hθ]
    induction u using Module.Ray.ind with
    | h v hv => simp only [Module.Ray.map_apply]; congr 1; exact A.apply_symm_apply v
  refine ⟨fun r => Ψ (r, θ), ?_, ?_, ?_⟩
  · have h0 : Ψ (0, θ) = G.seam u := (hΨ0 θ).trans (congrArg G.seam hu)
    rw [← h0]
    exact ((hΨ θ).contMDiffAt.continuousAt).tendsto.comp
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
  · have h := tendsto_inv_smul_extChartAt_sub (hP.mdifferentiableAt (by simp)) hP0 hA
      (f := fun r => P (polar r θ)) (ρ := id) (ϑ := fun _ => θ) (θ₀ := θ)
      (l := 𝓝[>] (0 : ℝ)) tendsto_id tendsto_const_nhds (Eventually.of_forall fun _ => rfl)
    have hne : (A (polar 1 θ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 =>
      polar_one_ne_zero θ (A.injective (h0.trans A.map_zero.symm))
    filter_upwards [h.eventually_ne hne, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε),
      self_mem_nhdsWithin] with r hr hrε hr0 hmem
    refine hr ?_
    rw [(hpos r θ hr0 hrε).symm.trans ((G.mem_range_seam_iff _).1 hmem), sub_self, smul_zero]
    rfl
  · have hlim : Tendsto (fun r : ℝ => P (polar r θ)) (𝓝[>] 0) (𝓝 (p : S.surface.carrier)) := by
      rw [← hP0]
      exact (hP.continuous.tendsto 0).comp (tendsto_polar_zero
        (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds)
    refine hlim.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε), self_mem_nhdsWithin]
      with r hrε hr0
    exact (hpos r θ hr0 hrε).symm

variable {Λ : Type} [LabelSet Λ]

/-- The labels of a glued surface are read off those of the surface which is glued. -/
theorem eq_of_label_eq (G : S.Glueing p q c S') {l l' : S'.points → Λ} {μ : Λ}
    (h : ∀ x, G.label l μ x = G.label l' μ x) : l = l' := funext fun y => by
  have hx := ((G.mem_points_iff y).1 y.2).2
  rw [← G.label_collapse l μ y ⟨_, hx⟩ rfl, ← G.label_collapse l' μ y ⟨_, hx⟩ rfl]
  exact h _

/-- The labels of a glueing beside another surface, the glued surface first. -/
theorem label_union_left {T : MarkedSurface} {c' : _}
    {G : S.Glueing p q c S'}
    {G₁ : (S.union T).Glueing (S.sumInl T p) (S.sumInl T q) c' (S'.union T)}
    (hG₁ : ∀ y, G₁.collapse y = Sum.map G.collapse id y) {l : S'.points → Λ} {m : T.points → Λ}
    {μ : Λ} {k : S.points → Λ} (hk : ∀ x, G.label l μ x = k x) (x : (S.union T).points) :
    G₁.label ((Labeled.mk S' l).sum (Labeled.mk T m)).label μ x =
      ((Labeled.mk S k).sum (Labeled.mk T m)).label x := by
  obtain ⟨(a | b), h⟩ := x
  · refine Eq.trans ?_ (hk ⟨a, Finset.inl_mem_disjSum.1 h⟩)
    change G₁.label _ μ (S.sumInl T ⟨a, Finset.inl_mem_disjSum.1 h⟩) = _
    generalize (⟨a, Finset.inl_mem_disjSum.1 h⟩ : S.points) = z
    by_cases h1 : z = p
    · subst h1
      exact (G₁.label_left _ _).trans (G.label_left _ _).symm
    by_cases h2 : z = q
    · subst h2
      exact (G₁.label_right _ _).trans (G.label_right _ _).symm
    obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq z h1 h2
    refine Eq.trans ?_ (G.label_collapse l μ y z hy).symm
    exact G₁.label_collapse _ μ (S'.sumInl T y) (S.sumInl T z)
      ((hG₁ _).trans (congrArg Sum.inl hy))
  · exact G₁.label_collapse _ μ (S'.sumInr T ⟨b, Finset.inr_mem_disjSum.1 h⟩)
      (S.sumInr T ⟨b, Finset.inr_mem_disjSum.1 h⟩) (hG₁ (Sum.inr b))

/-- The labels of a glueing beside another surface, the glued surface second. -/
theorem label_union_right {T : MarkedSurface} {c' : _}
    {G : S.Glueing p q c S'}
    {G₁ : (T.union S).Glueing (T.sumInr S p) (T.sumInr S q) c' (T.union S')}
    (hG₁ : ∀ y, G₁.collapse y = Sum.map id G.collapse y) {l : S'.points → Λ} {m : T.points → Λ}
    {μ : Λ} {k : S.points → Λ} (hk : ∀ x, G.label l μ x = k x) (x : (T.union S).points) :
    G₁.label ((Labeled.mk T m).sum (Labeled.mk S' l)).label μ x =
      ((Labeled.mk T m).sum (Labeled.mk S k)).label x := by
  obtain ⟨(b | a), h⟩ := x
  · exact G₁.label_collapse _ μ (T.sumInl S' ⟨b, Finset.inl_mem_disjSum.1 h⟩)
      (T.sumInl S ⟨b, Finset.inl_mem_disjSum.1 h⟩) (hG₁ (Sum.inl b))
  · refine Eq.trans ?_ (hk ⟨a, Finset.inr_mem_disjSum.1 h⟩)
    change G₁.label _ μ (T.sumInr S ⟨a, Finset.inr_mem_disjSum.1 h⟩) = _
    generalize (⟨a, Finset.inr_mem_disjSum.1 h⟩ : S.points) = z
    by_cases h1 : z = p
    · subst h1
      exact (G₁.label_left _ _).trans (G.label_left _ _).symm
    by_cases h2 : z = q
    · subst h2
      exact (G₁.label_right _ _).trans (G.label_right _ _).symm
    obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq z h1 h2
    refine Eq.trans ?_ (G.label_collapse l μ y z hy).symm
    exact G₁.label_collapse _ μ (T.sumInr S' y) (T.sumInr S z)
      ((hG₁ _).trans (congrArg Sum.inr hy))

omit [LabelSet Λ] in
/-- The identities of two surfaces make the identity of their union. -/
theorem sum_id_id (S T : MarkedSurface) :
    Morphism.sum (Morphism.id S) (Morphism.id T) = Morphism.id (S.union T) := by
  refine Morphism.ext (congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext ?_))) rfl
  rintro (a | b) <;> rfl

variable [Finite Λ] {V : BordismB.ModularFunctor Λ}

/-- Identities act the same, whatever the labellings. -/
theorem map_congr_toMorphism {X Y : Labeled Λ} {f g : X ⟶ Y}
    (h : f.toMorphism = g.toMorphism) (x : V.obj X) : V.map f x = V.map g x := by
  rw [Labeled.Hom.ext h]

/-- The glueing isomorphism commutes with a change of labels by the identity. -/
theorem glueIso_map_idHom (G : S.Glueing p q c S') {l l' : S'.points → Λ}
    (j : Labeled.mk S' l ⟶ Labeled.mk S' l') (hj : j.toMorphism = Morphism.id S') (μ : Λ)
    (x : V.obj (Labeled.mk S' l)) :
    ∃ j' : Labeled.mk S (G.label l μ) ⟶ Labeled.mk S (G.label l' μ),
      j'.toMorphism = Morphism.id S ∧
        V.glueIso G l' (V.map j x) μ = V.map j' (V.glueIso G l x μ) := by
  have hg : G.IsGluedMorphism G (Morphism.id S) j.toMorphism := hj ▸ G.isGluedMorphism_id
  let f : ∀ ν, Labeled.mk S (G.label l ν) ⟶ Labeled.mk S (G.label l' ν) := fun ν =>
    ⟨Morphism.id S, preservesLabels_of_isGluedMorphism hg j.preservesLabels ν⟩
  exact ⟨f μ, rfl, V.glueIso_map G G l l' j f (fun _ => hg) x μ⟩

section Beside

variable {X Y Z T : Labeled Λ} {x : X.toMarkedSurface.points} {y : Y.toMarkedSurface.points}
  {c₀ : Module.RaySpace (TangentSpace (𝓡 2)
      (sumInl X.toMarkedSurface Y.toMarkedSurface x :
        (X.toMarkedSurface.union Y.toMarkedSurface).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2)
      (sumInr X.toMarkedSurface Y.toMarkedSurface y :
        (X.toMarkedSurface.union Y.toMarkedSurface).surface.carrier))}
  {G : (X.toMarkedSurface.union Y.toMarkedSurface).Glueing (sumInl _ _ x) (sumInr _ _ y) c₀
    Z.toMarkedSurface}

/-- The component read through any identity onto the union, at an equal label. -/
theorem pairComponent_eq_of_eq (h : IsPairLabelling G) {ν : Λ} (e : X.label x = ν)
    (j : Labeled.mk _ (G.label Z.label ν) ⟶ X.sum Y) (hj : j.toMorphism = Morphism.id _)
    (z : V.obj Z) :
    pairComponent V h z = V.unionIso X Y (V.map j (V.glueIso G Z.label z ν)) := by
  subst e
  obtain rfl : j = pairHom h := Labeled.Hom.ext hj
  rfl

/-- **A component beside another surface**, the glued surface first. -/
theorem map_pairComponent_unionIso_left (h : IsPairLabelling G) {c' : _}
    (G₁ : ((X.toMarkedSurface.union Y.toMarkedSurface).union T.toMarkedSurface).Glueing
      (sumInl _ _ (sumInl _ _ x)) (sumInl _ _ (sumInr _ _ y)) c'
      (Z.toMarkedSurface.union T.toMarkedSurface))
    (hG₁ : ∀ w, G₁.collapse w = Sum.map G.collapse id w) (z : V.obj (Z.sum T)) :
    ∃ E : Labeled.mk _ (G₁.label (Z.sum T).label (X.label x)) ⟶ (X.sum Y).sum T,
      E.toMorphism = Morphism.id _ ∧
      TensorProduct.map (pairComponent V h) LinearMap.id (V.unionIso Z T z) =
        TensorProduct.map (V.unionIso X Y).toLinearMap LinearMap.id
          (V.unionIso (X.sum Y) T (V.map E (V.glueIso G₁ (Z.sum T).label z (X.label x)))) := by
  let ι : ∀ μ, Labeled.mk _ (G₁.label ((Labeled.mk Z.toMarkedSurface Z.label).sum
      (Labeled.mk T.toMarkedSurface T.label)).label μ) ⟶
      (Labeled.mk _ (G.label Z.label μ)).sum (Labeled.mk T.toMarkedSurface T.label) := fun μ =>
    idHom (funext fun w => label_union_left hG₁ (fun _ => rfl) w)
  let hs : (Labeled.mk _ (G.label Z.label (X.label x))).sum T ⟶ (X.sum Y).sum T :=
    ⟨_, preservesLabels_sum (pairHom h) (𝟙 T)⟩
  refine ⟨ι (X.label x) ≫ hs, ?_, ?_⟩
  · show (Morphism.sum (Morphism.id _) (Morphism.id _)).comp (Morphism.id _) = _
    rw [sum_id_id]
    exact Morphism.comp_id _
  have e := V.glueIso_sum_left G G₁ Z.label T.label ι (fun _ => rfl) hG₁ z (X.label x)
  have hmap := V.unionIso_map (pairHom h) (𝟙 T) hs rfl
    (V.map (ι (X.label x)) (V.glueIso G₁ (Z.sum T).label z (X.label x)))
  have hpc : pairComponent V h = ((V.unionIso X Y).toLinearMap ∘ₗ (V.map (pairHom h)).hom.hom) ∘ₗ
      (DirectSum.component ℂ Λ _ (X.label x) ∘ₗ (V.glueIso G Z.label).toLinearMap) := rfl
  rw [hpc]
  rw [V.map_id] at hmap
  refine Eq.trans ?_ (congrArg (TensorProduct.map (V.unionIso X Y).toLinearMap LinearMap.id)
    ((congrArg (V.unionIso (X.sum Y) T) (map_comp_apply V _ _ _)).trans hmap)).symm
  refine Eq.trans ?_ (TensorProduct.map_map _ _ _ _ _).symm
  refine Eq.trans ?_ (congrArg _ e.symm)
  refine Eq.trans ?_ (TensorProduct.map_map _ _ _ _ _).symm
  rfl

/-- **A component beside another surface**, the glued surface second. -/
theorem map_pairComponent_unionIso_right (h : IsPairLabelling G) {c' : _}
    (G₁ : (T.toMarkedSurface.union (X.toMarkedSurface.union Y.toMarkedSurface)).Glueing
      (sumInr _ _ (sumInl _ _ x)) (sumInr _ _ (sumInr _ _ y)) c'
      (T.toMarkedSurface.union Z.toMarkedSurface))
    (hG₁ : ∀ w, G₁.collapse w = Sum.map id G.collapse w) (z : V.obj (T.sum Z)) :
    ∃ E : Labeled.mk _ (G₁.label (T.sum Z).label (X.label x)) ⟶ T.sum (X.sum Y),
      E.toMorphism = Morphism.id _ ∧
      TensorProduct.map LinearMap.id (pairComponent V h) (V.unionIso T Z z) =
        TensorProduct.map LinearMap.id (V.unionIso X Y).toLinearMap
          (V.unionIso T (X.sum Y) (V.map E (V.glueIso G₁ (T.sum Z).label z (X.label x)))) := by
  let ι : ∀ μ, Labeled.mk _ (G₁.label ((Labeled.mk T.toMarkedSurface T.label).sum
      (Labeled.mk Z.toMarkedSurface Z.label)).label μ) ⟶
      (Labeled.mk T.toMarkedSurface T.label).sum (Labeled.mk _ (G.label Z.label μ)) := fun μ =>
    idHom (funext fun w => label_union_right hG₁ (fun _ => rfl) w)
  let hs : T.sum (Labeled.mk _ (G.label Z.label (X.label x))) ⟶ T.sum (X.sum Y) :=
    ⟨_, preservesLabels_sum (𝟙 T) (pairHom h)⟩
  refine ⟨ι (X.label x) ≫ hs, ?_, ?_⟩
  · show (Morphism.sum (Morphism.id _) (Morphism.id _)).comp (Morphism.id _) = _
    rw [sum_id_id]
    exact Morphism.comp_id _
  have e := V.glueIso_sum_right G G₁ Z.label T.label ι (fun _ => rfl) hG₁ z (X.label x)
  have hmap := V.unionIso_map (𝟙 T) (pairHom h) hs rfl
    (V.map (ι (X.label x)) (V.glueIso G₁ (T.sum Z).label z (X.label x)))
  have hpc : pairComponent V h = ((V.unionIso X Y).toLinearMap ∘ₗ (V.map (pairHom h)).hom.hom) ∘ₗ
      (DirectSum.component ℂ Λ _ (X.label x) ∘ₗ (V.glueIso G Z.label).toLinearMap) := rfl
  rw [hpc]
  rw [V.map_id] at hmap
  refine Eq.trans ?_ (congrArg (TensorProduct.map LinearMap.id (V.unionIso X Y).toLinearMap)
    ((congrArg (V.unionIso T (X.sum Y)) (map_comp_apply V _ _ _)).trans hmap)).symm
  refine Eq.trans ?_ (TensorProduct.map_map _ _ _ _ _).symm
  refine Eq.trans ?_ (congrArg _ e.symm)
  refine Eq.trans ?_ (TensorProduct.map_map _ _ _ _ _).symm
  rfl

end Beside

section Line

variable {C A B AB CA Z : Labeled Λ} {p : C.toMarkedSurface.points}
  {j a : A.toMarkedSurface.points} {b : B.toMarkedSurface.points}
  {a' : CA.toMarkedSurface.points} {j' : AB.toMarkedSurface.points}
  {c₁ : _} {G : (C.toMarkedSurface.union A.toMarkedSurface).Glueing
    (sumInl _ _ p) (sumInr _ _ j) c₁ CA.toMarkedSurface}
  {d : _} {H : (A.toMarkedSurface.union B.toMarkedSurface).Glueing
    (sumInl _ _ a) (sumInr _ _ b) d AB.toMarkedSurface}
  {c₂ : _} {G' : (C.toMarkedSurface.union AB.toMarkedSurface).Glueing
    (sumInl _ _ p) (sumInr _ _ j') c₂ Z.toMarkedSurface}
  {d₁ : _} {H' : (CA.toMarkedSurface.union B.toMarkedSurface).Glueing
    (sumInl _ _ a') (sumInr _ _ b) d₁ Z.toMarkedSurface}

/-- **The iterated components of a line agree**, for glueings whose collapses agree wherever the
first order of collapsing is defined. -/
theorem pairComponent_assoc_of_doubleCut
    [Subsingleton (singularCohomologyB ℤ C.toMarkedSurface.surface.carrier ℤ 1)]
    [Subsingleton (singularCohomologyB ℤ AB.toMarkedSurface.surface.carrier ℤ 1)]
    (h : IsPairLabelling G) (k : IsPairLabelling H) (h' : IsPairLabelling G')
    (k' : IsPairLabelling H') (ha' : G.collapse a' = Sum.inr a.1)
    (hj' : H.collapse j' = Sum.inl j.1)
    (hcomm : ∀ y ∉ range H'.seam, H'.collapse y ∉ Sum.inl '' range G.seam →
      Equiv.sumAssoc _ _ _ (Sum.map G.collapse id (H'.collapse y)) =
        Sum.map id H.collapse (G'.collapse y))
    (U : BordismB.ModularFunctor Λ) (z : U.obj Z) :
    TensorProduct.assoc ℂ _ _ _ (TensorProduct.map (pairComponent U h) LinearMap.id
        (pairComponent U k' z)) =
      TensorProduct.map LinearMap.id (pairComponent U k) (pairComponent U h' z) := by
  have := subsingleton_cohomology_union C.toMarkedSurface AB.toMarkedSurface
  obtain ⟨_, G₁, hG₁⟩ := exists_glueing_union G B.toMarkedSurface
  obtain ⟨_, G₂', hG₂'⟩ := exists_glueing_union_right (T := C.toMarkedSurface) H
  let σ : Morphism.MarkedDiffeo
      ((C.toMarkedSurface.union A.toMarkedSurface).union B.toMarkedSurface)
      (C.toMarkedSurface.union (A.toMarkedSurface.union B.toMarkedSurface)) :=
    ⟨ClosedOrientedManifold.sumAssoc _ _ _, isMarkedDiffeo_sumAssoc _ _ _⟩
  obtain ⟨a₀, b₀, _, G₂, ha₀, hb₀, hG₂⟩ :=
    exists_glueing_of_source_markedDiffeo G₂' ⟨σ.1.symm, σ.2.symm⟩
  obtain rfl : a₀ = sumInl _ _ (sumInr _ _ a) := Subtype.ext ha₀.symm
  obtain rfl : b₀ = sumInr _ _ b := Subtype.ext hb₀.symm
  have hσ : ∀ w, σ.1 (G₂.collapse w) = G₂'.collapse w := fun w => by
    rw [hG₂]
    exact σ.1.apply_symm_apply _
  have hseam : ∀ w, w ∈ range G₁.seam ↔ w ∈ Sum.inl '' range G.seam := fun w => by
    refine (G₁.mem_range_seam_iff w).trans ((Iff.of_eq (congrArg (· = _) (hG₁ w))).trans ?_)
    rcases w with w | w
    · refine Iff.trans ⟨fun e => Sum.inl_injective e, congrArg Sum.inl⟩ ?_
      exact (G.mem_range_seam_iff w).symm.trans Sum.inl_injective.mem_set_image.symm
    · exact iff_of_false Sum.inr_ne_inl fun ⟨_, _, e⟩ => Sum.inl_ne_inr e
  set μ := C.label p
  set ν := A.label a
  set l := Z.label
  -- the labels and the identities between them
  have hν : CA.label a' = ν := (G.label_collapse _ μ a' (sumInr _ _ a) ha').symm.trans (h _)
  have hμν : ∀ w, H'.label l ν w = (CA.sum B).label w := hν ▸ k'
  let j₁ : Labeled.mk _ (H'.label l ν) ⟶ CA.sum B := idHom (funext hμν)
  let j₂ : Labeled.mk _ (G'.label l μ) ⟶ C.sum AB := idHom (funext h')
  rw [pairComponent_eq_of_eq k' hν j₁ rfl, pairComponent_eq_of_eq h' rfl j₂ rfl]
  set t₁ := U.glueIso H' l z ν
  set t₂ := U.glueIso G' l z μ
  obtain ⟨E₁, hE₁, e₁⟩ := map_pairComponent_unionIso_left h G₁ hG₁ (U.map j₁ t₁)
  obtain ⟨E₂, hE₂, e₂⟩ := map_pairComponent_unionIso_right k G₂' hG₂' (U.map j₂ t₂)
  obtain ⟨j₁', hj₁', e₁'⟩ := glueIso_map_idHom (V := U) G₁ j₁ rfl μ t₁
  -- the bracket moved
  have hglued : G₂.IsGluedMorphism G₂' ⟨Quot.mk _ σ, 0⟩ j₂.toMorphism :=
    ⟨rfl, σ, ⟨_, Morphism.isMarkedDiffeo_refl _⟩, rfl, rfl, rfl, rfl, fun w _ => (hσ w).symm⟩
  let F : ∀ ν, Labeled.mk _ (G₂.label (G'.label l μ) ν) ⟶
      Labeled.mk _ (G₂'.label (C.sum AB).label ν) := fun ν =>
    ⟨⟨Quot.mk _ σ, 0⟩, preservesLabels_of_isGluedMorphism hglued j₂.preservesLabels ν⟩
  have e₂' : U.glueIso G₂' (C.sum AB).label (U.map j₂ t₂) ν =
      U.map (F ν) (U.glueIso G₂ (G'.label l μ) t₂ ν) :=
    U.glueIso_map G₂ G₂' _ _ j₂ F (fun _ => hglued) t₂ ν
  -- the two orders of glueing
  have ha : G₁.collapse (sumInl _ _ a').1 = (sumInl _ _ (sumInr _ _ a)).1 :=
    (hG₁ _).trans (congrArg Sum.inl ha')
  have hb : G₁.collapse (sumInr _ _ b).1 = (sumInr _ _ b).1 := hG₁ _
  have hp : G₂.collapse (sumInl _ _ p).1 = (sumInl _ _ (sumInl _ _ p)).1 :=
    σ.1.injective ((hσ _).trans (hG₂' _))
  have hq : G₂.collapse (sumInr _ _ j').1 = (sumInl _ _ (sumInr _ _ j)).1 :=
    σ.1.injective ((hσ _).trans ((hG₂' _).trans (congrArg Sum.inr hj')))
  have hG : ∀ y ∉ range H'.seam, H'.collapse y ∉ range G₁.seam →
      G₁.collapse (H'.collapse y) = G₂.collapse (G'.collapse y) := fun y hy hy' => by
    refine σ.1.injective (((congrArg σ.1 (hG₁ _)).trans ?_).trans (hσ _).symm)
    rw [hG₂']
    exact hcomm y hy fun e => hy' ((hseam _).2 e)
  have hlab := label_label_eq_of_doubleCut G₁ H' G₂ G' ha hb hp hq hG l
  let ι : ∀ μ ν, Labeled.mk _ (G₁.label (H'.label l ν) μ) ⟶
      Labeled.mk _ (G₂.label (G'.label l μ) ν) := fun μ ν => idHom (funext (hlab μ ν))
  have hc : U.map (ι μ ν) (U.glueIso G₁ (H'.label l ν) t₁ μ) =
      U.glueIso G₂ (G'.label l μ) t₂ ν :=
    U.glueIso_comm G₁ H' G₂ G' l ι (fun _ _ => rfl) ha hb hp hq hG z μ ν
  rw [e₁, e₂, U.unionIso_assoc]
  refine congrArg (fun w => TensorProduct.map LinearMap.id (U.unionIso A B).toLinearMap
    (U.unionIso C (A.sum B) w)) ?_
  refine (congrArg (fun w => U.map (Labeled.sumAssoc C A B) (U.map E₁ w)) e₁').trans ?_
  refine Eq.trans ?_ (congrArg (fun w => U.map E₂ w)
    (e₂'.trans (congrArg (fun w => U.map (F ν) w) hc.symm))).symm
  refine (congrArg (fun w => U.map (Labeled.sumAssoc C A B) w) (map_comp_apply U _ _ _).symm).trans
    ((map_comp_apply U _ _ _).symm.trans ?_)
  refine Eq.trans ?_ ((congrArg (fun w => U.map E₂ w) (map_comp_apply U _ _ _)).symm.trans
    (map_comp_apply U _ _ _).symm).symm
  refine map_congr_toMorphism ?_ _
  show Morphism.comp ⟨Quot.mk _ σ, 0⟩ (E₁.toMorphism.comp j₁'.toMorphism) =
    E₂.toMorphism.comp (Morphism.comp ⟨Quot.mk _ σ, 0⟩ (Morphism.id _))
  rw [hE₁, hj₁', hE₂]
  exact (congrArg _ (Morphism.comp_id _)).trans (Morphism.id_comp _).symm

/-- **The iterated components of a line agree**, for glueings whose collapses agree off the two
seams of the twice glued surface. -/
theorem pairComponent_assoc_of_collapse
    [Subsingleton (singularCohomologyB ℤ C.toMarkedSurface.surface.carrier ℤ 1)]
    [Subsingleton (singularCohomologyB ℤ AB.toMarkedSurface.surface.carrier ℤ 1)]
    (h : IsPairLabelling G) (k : IsPairLabelling H) (h' : IsPairLabelling G')
    (k' : IsPairLabelling H') (ha' : G.collapse a' = Sum.inr a.1)
    (hj' : H.collapse j' = Sum.inl j.1)
    (hcomm : ∀ y, y ∉ range H'.seam → y ∉ range G'.seam →
      Equiv.sumAssoc _ _ _ (Sum.map G.collapse id (H'.collapse y)) =
        Sum.map id H.collapse (G'.collapse y))
    (U : BordismB.ModularFunctor Λ) (z : U.obj Z) :
    TensorProduct.assoc ℂ _ _ _ (TensorProduct.map (pairComponent U h) LinearMap.id
        (pairComponent U k' z)) =
      TensorProduct.map LinearMap.id (pairComponent U k) (pairComponent U h' z) := by
  refine pairComponent_assoc_of_doubleCut h k h' k' ha' hj' (fun y hy hy' => hcomm y hy
    fun hseam => hy' ?_) U z
  -- where the seam of the second order is met, the first order collapses onto its seam
  obtain ⟨f, hf, hoff, hlim⟩ := exists_tendsto_collapse_of_mem_seam G' hseam
  have hH : ContinuousAt (fun w => Equiv.sumAssoc _ _ _ (Sum.map G.collapse id (H'.collapse w)))
      y := by
    refine (ClosedOrientedManifold.sumAssoc C.toMarkedSurface.surface A.toMarkedSurface.surface
      B.toMarkedSurface.surface).continuous.continuousAt.comp ?_
    refine ContinuousAt.comp (g := Sum.map G.collapse id) ?_
      (H'.contMDiffAt_collapse hy).continuousAt
    rcases hw : H'.collapse y with w | w
    · have hwn : w ∉ range G.seam := fun e => hy' ⟨w, e, hw.symm⟩
      refine (Topology.IsOpenEmbedding.inl.continuousAt_iff).1 ?_
      exact continuous_inl.continuousAt.comp (G.contMDiffAt_collapse hwn).continuousAt
    · refine (Topology.IsOpenEmbedding.inr.continuousAt_iff).1 ?_
      exact continuous_inr.continuousAt
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), Sum.map id H.collapse (G'.collapse (f r)) =
      Equiv.sumAssoc _ _ _ (Sum.map G.collapse id (H'.collapse (f r))) := by
    filter_upwards [hoff, hf.eventually (H'.isClosed_range_seam.isOpen_compl.mem_nhds hy)]
      with r h1 h2 using (hcomm _ h2 h1).symm
  have hright : Tendsto (fun r => Sum.map id H.collapse (G'.collapse (f r))) (𝓝[>] 0)
      (𝓝 (Sum.inl p.1)) := by
    have hc : ContinuousAt (Sum.map id H.collapse :
        (C.toMarkedSurface.union AB.toMarkedSurface).surface.carrier →
          C.toMarkedSurface.surface.carrier ⊕
            (A.toMarkedSurface.union B.toMarkedSurface).surface.carrier) (Sum.inl p.1) :=
      (Topology.IsOpenEmbedding.inl.continuousAt_iff).1 continuous_inl.continuousAt
    exact hc.tendsto.comp hlim
  have huniq := tendsto_nhds_unique hright
    ((hH.tendsto.comp hf).congr' (hev.mono fun r e => e.symm))
  have e : Sum.map G.collapse id (H'.collapse y) = Sum.inl (Sum.inl p.1) :=
    (Equiv.sumAssoc _ _ _).injective huniq.symm
  rcases hw : H'.collapse y with w | w
  · rw [hw] at e
    exact ⟨w, (G.mem_range_seam_iff w).2 (Sum.inl_injective e), rfl⟩
  · rw [hw] at e
    exact absurd e Sum.inr_ne_inl

end Line

end FarTopology.ConformalBlocks
