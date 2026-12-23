/-
Two cuts of a torus along curves which cross once transport a comparison alike.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.LoopOperator

/-!
# The step across a crossing on a torus

On a connected surface of genus one, two cuts whose curves cross once transport a comparison of
genus zero alike, given that linked cuts do, the frames of `TorusFrames`, and that pushing a pair
of dual labels round a label separates the labels.

With `J`, `J'` the transported maps, the ratio commutes with the loop operators of the frames, so
it preserves each component along the second cut, hence commutes with the twist along it.  So `J`
intertwines both twists, and their product carries the first cut to one linked with the second.

## Main results

* `FarTopology.ConformalBlocks.cutTransport_eq_of_loopFrames`: with a marked point of the unit
  label.
* `FarTopology.ConformalBlocks.cutTransport_eq_of_crossesOnce`,
  `FarTopology.ConformalBlocks.glueTransport_eq_of_crossesOnce`: for every labelling.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface AlgebraicTopology
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

/-- A surface without first cohomology has spheres for components. -/
theorem hasRankLE_of_subsingleton (S : MarkedSurface) (k : ℕ)
    [Subsingleton (singularCohomologyB ℤ S.surface.carrier ℤ 1)] : HasRankLE k S := fun x => by
  rw [Module.finrank_zero_of_subsingleton]
  exact Nat.zero_le _

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {V W : BordismB.ModularFunctor Λ}
  {I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A}

/-- **Crossing cuts on a torus with a point of the unit label**: the transported maps agree. -/
theorem cutTransport_eq_of_loopFrames (hsep : SeparatesLabels V)
    (hI : IsComparisonOn V W (HasRankLE 0) I)
    (hlink : ∀ {S : MarkedSurface} (E E' : SurfaceCut S) (l : S.points → Λ), IsLinked E E' →
      cutTransport V W I E l = cutTransport V W I E' l)
    {Y : MarkedSurface} {A B : SurfaceCut Y} (hA : HasRankLE 0 A.source)
    (hB : HasRankLE 0 B.source) (T : TwistFrame A B) {r : Y.points}
    (hloop : ∀ {p q : ((standardSphere 3).union (standardSphere 3)).points}
      {c : Module.RaySpace (TangentSpace (𝓡 2)
          (p : ((standardSphere 3).union (standardSphere 3)).surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2)
          (q : ((standardSphere 3).union (standardSphere 3)).surface.carrier))}
      (G : ((standardSphere 3).union (standardSphere 3)).Glueing p q c (standardSphere 4)),
      Set.range G.seam = {x | x.1 1 = x.1 2} →
      (∀ j : Fin 4, (∃ x, G.collapse (standardNumbering 4 j).1 = Sum.inl x) ↔ j = 0 ∨ j = 3) →
      Nonempty (LoopFrame A B r G))
    (l : Y.points → Λ) (hl : l r = LabelSet.one) :
    cutTransport V W I A l = cutTransport V W I B l := by
  classical
  obtain ⟨p, q, c, G, hseam, hG, hsep⟩ := hsep
  obtain ⟨M⟩ := hloop G hseam hG
  set JA := cutTransport V W I A l
  set JB := cutTransport V W I B l
  -- the ratio of the two transported maps
  let eB := LinearEquiv.ofBijective JB (cutTransport_bijective hI B hB l)
  let P : V.obj (Labeled.mk Y l) →ₗ[ℂ] V.obj (Labeled.mk Y l) := eB.symm.toLinearMap ∘ₗ JA
  have hP : ∀ x, JB (P x) = JA x := fun x => eB.apply_symm_apply _
  -- components along the second cut
  let E : V.obj (Labeled.mk Y l) ≃ₗ[ℂ]
      ⨁ μ, V.obj (Labeled.mk B.source (B.glueing.label (pushLabel B.diffeo l) μ)) :=
    (LinearEquiv.ofBijective (V.map (pushHom B.diffeo l 0)).hom.hom (bijective_map V _)).trans
      (V.glueIso B.glueing _)
  have hE : ∀ x μ, E x μ = cutComponent V B l μ x := fun _ _ => rfl
  -- it keeps every component
  have hblock : ∀ μ a ν, ν ≠ μ → cutComponent V B l ν
      (P (E.symm (DirectSum.lof ℂ Λ _ μ a))) = 0 := by
    intro μ a ν hν
    obtain ⟨L, s, hne, hLJ, hLs⟩ := M.exists_operator hI hlink hA hB
      (hasRankLE_of_subsingleton _ _) hG (hsep μ ν hν.symm) l hl
    set x := E.symm (DirectSum.lof ℂ Λ _ μ a)
    have hLx : L x = s μ • x := cutComponent_ext (D := B) fun κ => by
      rw [hLs, map_smul]
      by_cases hκ : κ = μ
      · rw [hκ]
      · rw [← hE, show E x κ = 0 from (congrFun (congrArg DFunLike.coe (E.apply_symm_apply _))
          κ).trans (DFinsupp.single_eq_of_ne hκ), smul_zero, smul_zero]
    have hPL : L (P x) = P (L x) := (cutTransport_bijective hI B hB l).1
      ((hLJ x (P x) (hP x).symm).symm.trans (hP (L x)).symm)
    have h := hLs ν (P x)
    rw [hPL, hLx, map_smul, map_smul] at h
    by_contra h0
    exact hne (smul_left_injective ℂ h0 h)
  -- so it commutes with the twist along the second cut
  set tB := conjHom B.diffeo T.upperB T.upperB_apply l
  set tA := conjHom A.diffeo T.upperA T.upperA_apply l
  obtain ⟨θ, hθ⟩ := T.exists_cutComponent_eq_smul (V := V) l
  have hPT : P ∘ₗ (V.map tB).hom.hom = (V.map tB).hom.hom ∘ₗ P := by
    suffices h : (P ∘ₗ (V.map tB).hom.hom) ∘ₗ E.symm.toLinearMap =
        ((V.map tB).hom.hom ∘ₗ P) ∘ₗ E.symm.toLinearMap from
      LinearMap.ext fun x => by simpa using congrFun (congrArg DFunLike.coe h) (E x)
    refine DirectSum.linearMap_ext ℂ fun μ => LinearMap.ext fun a => ?_
    change P (V.map tB (E.symm _)) = V.map tB (P (E.symm _))
    set x := E.symm (DirectSum.lof ℂ Λ _ μ a)
    have hTx : V.map tB x = θ μ • x := cutComponent_ext (D := B) fun κ => by
      rw [hθ, map_smul]
      by_cases hκ : κ = μ
      · rw [hκ]
      · rw [← hE, show E x κ = 0 from (congrFun (congrArg DFunLike.coe (E.apply_symm_apply _))
          κ).trans (DFinsupp.single_eq_of_ne hκ), smul_zero, smul_zero]
    rw [hTx, map_smul]
    refine cutComponent_ext (D := B) fun κ => ?_
    rw [hθ, map_smul]
    by_cases hκ : κ = μ
    · rw [hκ]
    · rw [hblock μ a κ hκ, smul_zero, smul_zero]
  -- so the first map intertwines both twists and their product
  have hBt : ∀ x, JA (V.map tB x) = W.map tB (JA x) := fun x => by
    rw [← hP (V.map tB x), ← hP x, show P (V.map tB x) = V.map tB (P x) from
      congrFun (congrArg DFunLike.coe hPT) x]
    exact cutTransport_conjHom hI B hB T.isGluedB T.upperB_apply l (P x)
  have hAt : ∀ x, JA (V.map tA x) = W.map tA (JA x) :=
    cutTransport_conjHom hI A hA T.isGluedA T.upperA_apply l
  refine LinearMap.ext fun x => ?_
  have h := map_cutTransport_pullback hI A hA
    (((conjDiffeo A.diffeo T.upperA).trans (conjDiffeo B.diffeo T.upperB)).trans
      (conjDiffeo A.diffeo T.upperA)) ((tA ≫ tB) ≫ tA) rfl x
  rw [cutTransport_eq_of_reflTransGen (fun E E' h => hlink E E' l h) T.chain, map_comp_apply,
    map_comp_apply, map_comp_apply, map_comp_apply, hAt, hBt, hAt] at h
  exact ((bijective_map W tA).injective ((bijective_map W tB).injective
    ((bijective_map W tA).injective h))).symm

/-- **In genus one a single crossing keeps the transported comparison.** -/
theorem cutTransport_eq_of_crossesOnce (hsep : SeparatesLabels V)
    (hI : IsComparisonOn V W (HasRankLE 0) I)
    (hlink : ∀ {S : MarkedSurface} (E E' : SurfaceCut S) (l : S.points → Λ), IsLinked E E' →
      cutTransport V W I E l = cutTransport V W I E' l)
    (hdescent : ∀ {S : MarkedSurface}, ConnectedSpace S.surface.carrier → HasRankLE 1 S →
      ∀ A B : SurfaceCut S, CrossesOnce A.curve B.curve → Nonempty (DescentFrame A B))
    (htwist : ∀ {S : MarkedSurface}, ConnectedSpace S.surface.carrier → HasRankLE 1 S →
      ∀ A B : SurfaceCut S, HasRankLE 0 A.source → HasRankLE 0 B.source →
        CrossesOnce A.curve B.curve → Nonempty (TwistFrame A B))
    (hloop : ∀ {S : MarkedSurface}, ConnectedSpace S.surface.carrier → HasRankLE 1 S →
      ∀ A B : SurfaceCut S, HasRankLE 0 A.source → HasRankLE 0 B.source →
        CrossesOnce A.curve B.curve → ∀ (r : S.points)
          {p q : ((standardSphere 3).union (standardSphere 3)).points}
          {c : Module.RaySpace (TangentSpace (𝓡 2)
              (p : ((standardSphere 3).union (standardSphere 3)).surface.carrier)) →
            Module.RaySpace (TangentSpace (𝓡 2)
              (q : ((standardSphere 3).union (standardSphere 3)).surface.carrier))}
          (G : ((standardSphere 3).union (standardSphere 3)).Glueing p q c (standardSphere 4)),
          Set.range G.seam = {x | x.1 1 = x.1 2} →
          (∀ j : Fin 4, (∃ x, G.collapse (standardNumbering 4 j).1 = Sum.inl x) ↔
            j = 0 ∨ j = 3) →
          Nonempty (LoopFrame A B r G))
    {Y : MarkedSurface} [ConnectedSpace Y.surface.carrier] (hY : HasRankLE 1 Y)
    (D D' : SurfaceCut Y) (h : CrossesOnce D.curve D'.curve) (l : Y.points → Λ) :
    cutTransport V W I D l = cutTransport V W I D' l := by
  obtain ⟨F⟩ := hdescent inferInstance hY D D' h
  obtain ⟨T⟩ := htwist F.connectedSpace F.hasRankLE_base F.cutA F.cutB F.hasRankLE_cutA
    F.hasRankLE_cutB F.crossesOnce
  rw [cutTransport_eq_of_reflTransGen (fun E E' h => hlink E E' l h) F.chainA,
    cutTransport_eq_of_reflTransGen (fun E E' h => hlink E E' l h) F.chainB]
  refine LinearMap.ext fun x => (bijective_map W (pushHom F.diffeo l 0)).injective ?_
  rw [map_cutTransport_pullback hI _ F.liftA.hasRankLE_source _ _ rfl,
    map_cutTransport_pullback hI _ F.liftB.hasRankLE_source _ _ rfl]
  generalize V.map (pushHom F.diffeo l 0) x = z
  generalize pushLabel F.diffeo l = lU at z ⊢
  refine (W.glueIso F.glueing lU).injective (DFinsupp.ext fun κ => ?_)
  rw [F.liftA.glueIso_cutTransport hI F.sumA.hasRankLE_source,
    F.liftB.glueIso_cutTransport hI F.sumB.hasRankLE_source]
  generalize V.glueIso F.glueing lU z κ = u
  have hT : HasRankLE 0 (standardSphere 1) := hasRankLE_of_subsingleton _ _
  have hsplit := sumLabels_restrict (F.glueing.label lU κ)
  set a := fun y => F.glueing.label lU κ (F.base.sumInl (standardSphere 1) y)
  set b := fun y => F.glueing.label lU κ (F.base.sumInr (standardSphere 1) y) with hb
  revert u
  rw [← hsplit]
  intro u
  refine (W.unionIso (Labeled.mk F.base a) (Labeled.mk (standardSphere 1) b)).injective ?_
  refine (F.sumA.unionIso_cutTransport hI F.hasRankLE_cutA hT a b u).trans
    (Eq.trans ?_ (F.sumB.unionIso_cutTransport hI F.hasRankLE_cutB hT a b u).symm)
  by_cases hκ : κ = LabelSet.one
  · rw [cutTransport_eq_of_loopFrames hsep hI hlink F.hasRankLE_cutA F.hasRankLE_cutB T
      (r := F.point) (hloop F.connectedSpace F.hasRankLE_base F.cutA F.cutB F.hasRankLE_cutA
        F.hasRankLE_cutB F.crossesOnce F.point) a ((F.glueing.label_left _ _).trans hκ)]
  · have : Subsingleton (V.obj (Labeled.mk (standardSphere 1) b)) :=
      (Module.finrank_zero_iff (R := ℂ)).1 ((finrank_disc b).2 fun h => hκ
        (eq_one_of_dual_eq_one ((F.glueing.label_right lU κ).symm.trans h)))
    generalize V.unionIso (Labeled.mk F.base a) (Labeled.mk (standardSphere 1) b) u = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y w => simp [Subsingleton.elim w 0]
    | add y w hy hw => simp only [map_add, hy, hw]

/-- The same, on vectors: two morphisms over the cuts carry equal vectors to the transports. -/
theorem glueTransport_eq_of_crossesOnce (hsep : SeparatesLabels V)
    (hI : IsComparisonOn V W (HasRankLE 0) I)
    (hlink : ∀ {S : MarkedSurface} (E E' : SurfaceCut S) (l : S.points → Λ), IsLinked E E' →
      cutTransport V W I E l = cutTransport V W I E' l)
    (hdescent : ∀ {S : MarkedSurface}, ConnectedSpace S.surface.carrier → HasRankLE 1 S →
      ∀ A B : SurfaceCut S, CrossesOnce A.curve B.curve → Nonempty (DescentFrame A B))
    (htwist : ∀ {S : MarkedSurface}, ConnectedSpace S.surface.carrier → HasRankLE 1 S →
      ∀ A B : SurfaceCut S, HasRankLE 0 A.source → HasRankLE 0 B.source →
        CrossesOnce A.curve B.curve → Nonempty (TwistFrame A B))
    (hloop : ∀ {S : MarkedSurface}, ConnectedSpace S.surface.carrier → HasRankLE 1 S →
      ∀ A B : SurfaceCut S, HasRankLE 0 A.source → HasRankLE 0 B.source →
        CrossesOnce A.curve B.curve → ∀ (r : S.points)
          {p q : ((standardSphere 3).union (standardSphere 3)).points}
          {c : Module.RaySpace (TangentSpace (𝓡 2)
              (p : ((standardSphere 3).union (standardSphere 3)).surface.carrier)) →
            Module.RaySpace (TangentSpace (𝓡 2)
              (q : ((standardSphere 3).union (standardSphere 3)).surface.carrier))}
          (G : ((standardSphere 3).union (standardSphere 3)).Glueing p q c (standardSphere 4)),
          Set.range G.seam = {x | x.1 1 = x.1 2} →
          (∀ j : Fin 4, (∃ x, G.collapse (standardNumbering 4 j).1 = Sum.inl x) ↔
            j = 0 ∨ j = 3) →
          Nonempty (LoopFrame A B r G))
    {Y : MarkedSurface} [ConnectedSpace Y.surface.carrier] (hY : HasRankLE 1 Y)
    (D D' : SurfaceCut Y) (hD : HasRankLE 0 D.source) (hD' : HasRankLE 0 D'.source)
    (h : CrossesOnce D.curve D'.curve)
    (l : Y.points → Λ) (lD : D.target.points → Λ) (lD' : D'.target.points → Λ)
    (f : Labeled.mk Y l ⟶ Labeled.mk D.target lD) (f' : Labeled.mk Y l ⟶ Labeled.mk D'.target lD')
    (hf : f.toMorphism.isotopyClass = Quot.mk _ D.diffeo)
    (hf' : f'.toMorphism.isotopyClass = Quot.mk _ D'.diffeo)
    (x : V.obj (Labeled.mk Y l)) (y z : W.obj (Labeled.mk Y l))
    (hy : W.map f y = glueTransport V W I D.glueing lD (V.map f x))
    (hz : W.map f' z = glueTransport V W I D'.glueing lD' (V.map f' x)) : y = z := by
  have e₁ : y = cutTransport V W I D l x := (bijective_map W f).injective
    (hy.trans (map_cutTransport I D (hI.natural_self hD) f hf x).symm)
  have e₂ : z = cutTransport V W I D' l x := (bijective_map W f').injective
    (hz.trans (map_cutTransport I D' (hI.natural_self hD') f' hf' x).symm)
  rw [e₁, e₂, cutTransport_eq_of_crossesOnce hsep hI hlink hdescent htwist hloop hY D D' h l]

end FarTopology.ConformalBlocks
