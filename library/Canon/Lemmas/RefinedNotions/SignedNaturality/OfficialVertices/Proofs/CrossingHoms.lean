/-
Stabilisations read on a surface with a torus in the place of a disc.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.ChangedMaps
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.CrossingSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnCrossings

/-!
# Stabilisations on a surface with a torus

The surface of a vertex is read on one with a disc, and that of a stabilised vertex on the surface
with a torus in the place of the disc.  Then the isomorphism of the stabilisation is, on the signed
complexes of these surfaces, the map `x ↦ x × {c}`.

## Main results

* `RefinedNotions.SignedNaturality.ClassComplex.IsCarriedBy.exists_comp_eq`: complexes to which one
  complex is carried are carried to each other.
* `RefinedNotions.SignedNaturality.exists_isCrossingHom`,
  `RefinedNotions.SignedNaturality.exists_isCrossingHom_circleTwist`: the isomorphism of a
  stabilisation.
-/

open CategoryTheory Set Function Metric FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FloerTheory.NaturalityStabilisation
open HeegaardFloer Bruschlinsky FarFloer.ContactIndependence StatementNotions
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Two ways to the path on the surface with the torus. -/
private theorem comp_eq_of_comp_eq {C : Type*} [Category C] {A B D F G L M : C} {x : A ⟶ B}
    {y : B ⟶ D} {z : D ⟶ F} {w w' : F ⟶ G} {i : A ⟶ L} {a a' : L ⟶ M} {g : M ⟶ G} {t : L ⟶ F}
    (h : x ≫ y ≫ z = i ≫ t) (hw : w = w') (ha : a = a') (h' : t ≫ w' = a' ≫ g) :
    x ≫ y ≫ z ≫ w = i ≫ a ≫ g := by
  rw [hw, ha, ← h', reassoc_of% h]

/-- A morphism along two isomorphisms. -/
private theorem inv_comp_comp_hom {C : Type*} [Category C] {A B A' B' : C} (t : A ≅ B)
    (t' : A' ≅ B') (g : B ⟶ B') : t.inv ≫ (t.hom ≫ g ≫ t'.inv) ≫ t'.hom = g := by
  simp

/-- Two ways to the path on the surface with the torus, along two isomorphisms. -/
private theorem comp_eq_of_iso {C : Type*} [Category C] {A B D F G G' L M M' : C} {x : A ⟶ B}
    {y : B ⟶ D} {z : D ⟶ F} {w : F ⟶ G} {w' : F ⟶ G'} {i : A ⟶ L} {a : L ⟶ M} {a' : L ⟶ M'}
    {g : M' ⟶ G'} {t : M ≅ M'} {t' : G ≅ G'} (h : x ≫ y ≫ z ≫ w' = i ≫ a' ≫ g)
    (hw : w ≫ t'.hom = w') (ha : a ≫ t.hom = a') : x ≫ y ≫ z ≫ w = i ≫ a ≫ t.hom ≫ g ≫ t'.inv := by
  rw [← cancel_mono t'.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hw, reassoc_of% ha, h]

/-- **Complexes to which one complex is carried**: when the generators of the one are all reached,
it is carried to the other one, with any signs that fit. -/
theorem ClassComplex.IsCarriedBy.exists_comp_eq {A B C : ClassComplex} {ι : A.basis → B.basis}
    {κ : A.basis → C.basis} {ε η : A.basis → ℤˣ} (h : A.IsCarriedBy B ι ε) (hι : Surjective ι)
    (h' : A.IsCarriedBy C κ η) {τ : C.basis → ℤˣ}
    (hτ : ∀ x y, ε x * η x * τ (κ x) = ε y * η y * τ (κ y)) :
    ∃ (ξ : B.basis → C.basis) (g : B.IsCarriedBy C ξ fun v => τ (ξ v)), (∀ x, ξ (ι x) = κ x) ∧
      ClassComplex.hom _ h.isMap ≫ ClassComplex.hom _ g.isMap = ClassComplex.hom _ h'.isMap := by
  obtain ⟨ρ, hρ⟩ := hι.hasRightInverse
  have hρ' : LeftInverse ρ ι := fun x => h.injective (hρ _)
  have g₀ := (h.symm hρ' hρ).trans h'
  have g : B.IsCarriedBy C (κ ∘ ρ) fun v => τ ((κ ∘ ρ) v) := by
    refine ⟨g₀.injective, g₀.classes_iff, g₀.exists_eq, fun v w => (g₀.entry v w).trans ?_⟩
    refine congrArg (· * _) ((Units.val_mul _ _).symm.trans ((congrArg Units.val ?_).trans
      (Units.val_mul _ _)))
    exact (by decide : ∀ a b c a' b' c' : ℤˣ, a * b * c = a' * b' * c' →
      a * b * (a' * b') = c * c') _ _ _ _ _ _ (hτ (ρ v) (ρ w))
  have e : (fun x => κ (ρ (ι x))) = κ := funext fun x => congrArg κ (hρ' x)
  have g' : A.IsCarriedBy C κ fun x => ε x * τ (κ x) := by
    have := h.trans g
    simpa only [comp_def, hρ' _] using this
  refine ⟨_, g, fun x => congrArg κ (hρ' x), (h.hom_comp_hom g).trans
    ((ClassComplex.hom_congr ?_).trans (g'.hom_eq h' fun x y _ => ?_))⟩
  · exact congrArg₂ signedChains e (funext fun x => by rw [comp_apply, hρ' x])
  · exact (by decide : ∀ a b c a' b' c' : ℤˣ, a * b * c = a' * b' * c' →
      a * c * b = a' * c' * b') _ _ _ _ _ _ (hτ x y)

section Points

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)} {k : K.ConnectedSum ε ≃ₜ D'.Surface}
  {E : PointedDiagram} {c : BoundaryCoordinates E.Surface 1} {ψ : E.Surface → D.Surface}
  {ψ' : ModelSurface c → D'.Surface}
  (hold : ∀ x, ψ x ∉ K.chart.symm '' ball 0 1 → ψ' (oldMap c x) = k (K.oldPart ε (ψ x)))
  (hlower : ψ' '' (newMap c '' range torusLower) = k '' (K.newPart ε '' range K.lowerCircle))
  (hupper : ψ' '' (newMap c '' range torusUpper) = k '' (K.newPart ε '' range K.upperCircle))

include hlower hupper

/-- The crossing of the circles of the torus is carried to that of the new circles. -/
theorem apply_newMap_crossing_of_image :
    ψ' (newMap c (AngleTorus.mk 1 1)) = k (K.newPart ε K.crossing) := by
  obtain ⟨_, ⟨a, ha, rfl⟩, hac⟩ := hlower.subset (mem_image_of_mem _ (mem_image_of_mem _ ⟨1, rfl⟩))
  obtain ⟨_, ⟨b, hb, rfl⟩, hbc⟩ := hupper.subset (mem_image_of_mem _ (mem_image_of_mem _ ⟨1, rfl⟩))
  obtain rfl : a = b := (K.newPart ε).injOn (mem_newPart_source (Or.inl ha))
    (mem_newPart_source (Or.inr hb)) (k.injective (hac.trans hbc.symm))
  exact hac.symm.trans (congrArg (k ∘ K.newPart ε) (K.inter_eq.subset ⟨ha, hb⟩))

include hold

/-- **The tuples `x × {c}`** are carried to such tuples. -/
theorem carries_gluePoint_of_appendsCrossing {v : SymmetricProductSpace E.Surface E.d}
    {x : D.Generator} (hv : Carries ψ v x.1) {x' : D'.SymProduct}
    (hx : K.AppendsCrossing ε k x.1 x') :
    Carries ψ' (gluePoint (oldMap c) (v, newMap c (AngleTorus.mk 1 1))) x' := by
  have hoff := mem_offDatum (K := K) x
  obtain ⟨q, τ, rfl, hq⟩ := hv
  obtain ⟨p, σ, hpx, rfl⟩ := hx
  obtain ⟨π, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hq.trans hpx.symm)
  let P : Fin (E.d + 1) → ModelSurface c :=
    Fin.cons (newMap c (AngleTorus.mk 1 1)) (oldMap c ∘ q)
  refine ⟨P, σ.trans ((π.trans τ).optionCongr.trans (finSuccEquiv _).symm),
    (gluePoint_mk (e := oldMap c) q (newMap c (AngleTorus.mk 1 1))).symm,
    congrArg SymmetricProductSpace.mk (funext fun i => ?_)⟩
  show ψ' (P ((finSuccEquiv _).symm ((π.trans τ).optionCongr (σ i)))) = k ((σ i).elim _ _)
  rcases σ i with _ | j
  · exact apply_newMap_crossing_of_image hlower hupper
  · exact hold _ fun h => hoff _ (hpx ▸ SymmetricProductSpace.mem_points_mk.2 ⟨j, rfl⟩)
      (image_mono ball_subset_closedBall h)

end Points

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {X : BasedThreeManifold} {s : X.SpinClass}
  {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
  {K : StabilisationDatum n.diagram n.path} {ε : Ioo (0 : ℝ) (1 / 4)}
  {k : K.ConnectedSum ε ≃ₜ n'.diagram.Surface} {hd : 0 < n.diagram.genus + 1 - 1}
  {hd' : 0 < n'.diagram.genus + 1 - 1} {W : C(n.diagram.Surface, Circle)}
  {W' : C(n'.diagram.Surface, Circle)}
  {j : CirclePath (E := AnalyticBridge.pointed n'.diagram hd') (spinTuples s n'.diagram)
    (FloerAnalysis.Isotopy.isDiagramFamily_lower _) (FloerAnalysis.Isotopy.isDiagramFamily_upper _)
    (AnalyticBridge.pointed n'.diagram hd').crosses (ownSurface n' hd')}

variable (hp : K.IsPlacedBy ε n'.diagram j.2.1 k)
  (hgen : n'.diagram.genus = n.diagram.genus + 1) (hi : IsStabilisedOrientation K ε k o o')
  {μ : n.diagram.Generator → ℤˣ} {μ' : n'.diagram.Generator → ℤˣ}
  (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) μ)
  (h' : IsAbsolute o' (classTwist W' {n'.diagram.lower}) (n'.diagram.spinGenerators s) μ')
  (hj : (AnalyticBridge.data n'.diagram hd').IsPath j.2.1)
  (hlow : IsLowRegular (D := AnalyticBridge.pointed n'.diagram hd') 3
    (n'.diagram.spinGenerators s) j.2.1)
  {m : n.diagram.integralHomology o n.path .hat (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
    n'.diagram.integralHomology o' j.2.1 .hat (n'.diagram.spinGenerators s)}
  (hm : IsInducedBySignedRelation (K.AppendsCrossing ε k) 1 o o' .hat n.path j.2.1
    (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) m)
  {c : n'.diagram.integralHomology o' j.2.1 .hat (n'.diagram.spinGenerators s) →ₗ[ℤ[X]]
    n'.diagram.integralHomology o' n'.path .hat (n'.diagram.spinGenerators s)}
  (hc : IsSignedStripCount o' j.2.1 n'.path c)
  {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'} (he : e.toLinearMap = c ∘ₗ m)
  {E : PointedDiagram} {N : NeckPlace E} {i : Fin E.k} {b : BoundaryCoordinates E.Surface 1}
  {l : ℝ} {hb : IsShrunkCoordinate b N.coord l} {u : C(E.Surface, Circle)}
  {u' : C(ModelSurface b, Circle)} (hu : ∀ x ∉ (b.coord 0).source, u' (oldMap b x) = u x)
  (hu' : ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap b y) = 1)
  {ψ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface}
  {ψ' : ModelSurface b ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface}
  (hold : ∀ x, ψ x ∉ K.chart.symm '' ball 0 1 → ψ' (oldMap b x) = k (K.oldPart ε (ψ x)))
  (hlower : ψ' '' (newMap b '' range torusLower) = k '' (K.newPart ε '' range K.lowerCircle))
  (hupper : ψ' '' (newMap b '' range torusUpper) = k '' (K.newPart ε '' range K.upperCircle))
  {S : TupleSystem E} {a₁ b₁ : CircleFamily E} {ha : IsDiagramFamily E a₁}
  {hb₁ : IsDiagramFamily E b₁} {hx : CurveFamily.Crosses a₁ b₁} {Z : MarkedSurface E.Surface}
  {r : CirclePath S ha hb₁ hx Z} {S' : TupleSystem (N.model hb)}
  {ha' : IsDiagramFamily (N.model hb) (N.addCircle hb a₁ torusLower)}
  {hb' : IsDiagramFamily (N.model hb) (N.addCircle hb b₁ torusUpper)}
  {hx' : CurveFamily.Crosses (N.addCircle hb a₁ torusLower) (N.addCircle hb b₁ torusUpper)}
  {Z' : MarkedSurface (N.model hb).Surface}
  {q : CirclePath (E := N.model hb) S' ha' hb' hx' Z'}
  (ha₀ : N.Misses a₁) (hb₀ : N.Misses b₁)
  (hr : IsCarried (P := AnalyticBridge.pointed n.diagram hd) ψ.symm (ownPath n hd) r)
  (hq : IsCarried (P := AnalyticBridge.pointed n'.diagram hd') (Q := N.model hb) ψ'.symm j q)
  (hS : ∀ x, hr.diagram.generatorEquiv x ∈ {x | x.1 ∈ S a₁ b₁} → x ∈ n.diagram.spinGenerators s)
  (hS' : ∀ x, hq.diagram.generatorEquiv x ∈ {x | x.1 ∈ S' (N.addCircle hb a₁ torusLower)
    (N.addCircle hb b₁ torusUpper)} → x ∈ n'.diagram.spinGenerators s)
  (H : HasTranslateIsos (D := ownDiagram n' hd') W' (0 : Fin 1) {x | x.1 ∈ spinTuples s n'.diagram
    (AnalyticBridge.pointed n'.diagram hd').lower (AnalyticBridge.pointed n'.diagram hd').upper})
  (hk hS₀)
include hp hgen hi hj hlow hm hc he hu hu' hold hlower hupper ha₀ hb₀ hS hS'

/-- **Stabilisations on a surface with a torus in the place of a disc**: the isomorphism is the map
`x ↦ x × {c}`. -/
theorem exists_isCrossingHom {h₁ h₂} :
    ∃ g, IsCrossingHom i u u' (AngleTorus.mk 1 1) r q g ∧
      officialHom e ≫ (ownIso hd' h').hom ≫
          ((signedTheory H hk hS₀).pathIso (ownPath n' hd') j).hom ≫
            circleCarry (P := AnalyticBridge.pointed n'.diagram hd') (Q := N.model hb) (W := W')
              (W' := u') (0 : Fin 1) i hq h₂ =
        (ownIso hd h).hom ≫ circleCarry (P := AnalyticBridge.pointed n.diagram hd) (W := W)
          (W' := u) (0 : Fin 1) i hr h₁ ≫ g := by
  obtain ⟨e₀, he₀⟩ := exists_generatorEquiv hp
  let κ : n.diagram.spinGenerators s ≃ n'.diagram.spinGenerators s := e₀.subtypeEquiv fun x =>
    FurtherProofs.CrossingClass.mem_spinGenerators_iff_of_appendsCrossing hp s ((he₀ x _).2 rfl)
  have hκ : ∀ x y, K.AppendsCrossing ε k x.1.1 y.1.1 ↔ y = κ x := fun x y =>
    (he₀ x.1 y.1).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  obtain ⟨g₀, hg₀⟩ := exists_isCarriedBy_comp_pathIso (W := W) (hd := hd) h h' hj hlow hκ hm hc he H
    hk hS₀
  obtain ⟨η, hη⟩ := hr.exists_isCarrySign h₁
  obtain ⟨η', hη'⟩ := hq.exists_isCarrySign h₂
  have K₁ := hη.isCarriedBy hr (0 : Fin 1) i
  have K₂ := IsCarrySign.isCarriedBy (P := AnalyticBridge.pointed n'.diagram hd')
    (Q := N.model hb) hη' hq (0 : Fin 1) i
  have hι : ∀ v, ∃ x, hr.diagram.member hr.mem x = v := fun v => by
    obtain ⟨y, hy⟩ := hr.diagram.generatorEquiv.surjective v.1
    exact ⟨⟨y, hS y (hy ▸ v.2)⟩, Subtype.ext hy⟩
  obtain ⟨ξ, g, hξ, hg⟩ := K₁.exists_comp_eq hι (g₀.trans K₂) (τ := fun v =>
    markedSign (withCircles ha' hb' hx') Z' v.1) fun x y => by
      have key : ∀ a b c d e : ℤˣ, c * (a * b * d) * e = a * b * c * d * e := by decide
      exact (key _ _ _ _ _).trans ((crossingSigns_mul_eq hp hgen hi ha₀ hb₀ h h' hold hlower hupper
        hu hu' hr.diagram hq.diagram hη hη' x.2 y.2 ((hκ x _).2 rfl) ((hκ y _).2 rfl)).trans
          (key _ _ _ _ _).symm)
  refine ⟨_, ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ξ, fun v => ?_, fun v => ?_, g, rfl⟩, comp_eq_of_comp_eq hg₀
    (circleCarry_eq (P := AnalyticBridge.pointed n'.diagram hd') (Q := N.model hb) hη')
      (circleCarry_eq hη) ((g₀.hom_comp_hom K₂).trans hg.symm)⟩
  · obtain ⟨y, hy⟩ := hq.diagram.generatorEquiv.surjective v.1
    obtain ⟨x, hx₀⟩ := κ.surjective ⟨y, hS' y (hy ▸ v.2)⟩
    exact ⟨_, (hξ x).trans ((congrArg (hq.diagram.member hq.mem) hx₀).trans (Subtype.ext hy))⟩
  · obtain ⟨x, rfl⟩ := hι v
    have hc₀ := hr.diagram.carries_iff.2 (Eq.refl (hr.diagram.generatorEquiv x.1))
    have hc₁ := carries_gluePoint_of_appendsCrossing hold hlower hupper
      (Carries.symm (h := ψ.symm.toHomeomorph) hc₀) ((hκ x _).2 rfl)
    have hc₂ := hq.diagram.carries_iff.2 (Eq.refl (hq.diagram.generatorEquiv (κ x).1))
    exact (congrArg (fun v => v.1.1) (hξ x)).trans
      (hc₂.unique (Carries.symm (h := ψ'.toHomeomorph) hc₁))

/-- The same for other maps to the circle of the classes of `u` and `u'`. -/
theorem exists_isCrossingHom_circleTwist {V : C(E.Surface, Circle)}
    {V' : C((N.model hb).Surface, Circle)} (hV : cls V = cls u) (hV' : cls V' = cls u') (h₁ h₂) :
    ∃ g, IsCrossingHom i u u' (AngleTorus.mk 1 1) r q
        ((circleTwist i hV r).inv ≫ g ≫ (circleTwist (E := N.model hb) i hV' q).hom) ∧
      officialHom e ≫ (ownIso hd' h').hom ≫
          ((signedTheory H hk hS₀).pathIso (ownPath n' hd') j).hom ≫
            circleCarry (P := AnalyticBridge.pointed n'.diagram hd') (Q := N.model hb) (W := W')
              (W' := V') (0 : Fin 1) i hq h₂ =
        (ownIso hd h).hom ≫ circleCarry (P := AnalyticBridge.pointed n.diagram hd) (W := W)
          (W' := V) (0 : Fin 1) i hr h₁ ≫ g := by
  obtain ⟨g, hg, key⟩ := exists_isCrossingHom hp hgen hi h h' hj hlow hm hc he hu hu' hold hlower
    hupper ha₀ hb₀ hr hq hS hS' H hk hS₀ (h₁ := hV ▸ h₁) (h₂ := hV' ▸ h₂)
  exact ⟨(circleTwist i hV r).hom ≫ g ≫ (circleTwist (E := N.model hb) i hV' q).inv,
    (congrArg (IsCrossingHom i u u' (AngleTorus.mk 1 1) r q) (inv_comp_comp_hom (circleTwist i hV r)
      (circleTwist (E := N.model hb) i hV' q) g)).mpr hg,
    comp_eq_of_iso key circleCarry_comp_circleTwist circleCarry_comp_circleTwist⟩

end RefinedNotions.SignedNaturality
