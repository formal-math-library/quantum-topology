import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.FrameLifts
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.TranslatedFrames

/-!
# Modifications of a versal bundle lift along thickenings

A versal bundle maps to each thickening of a bundle to which it maps.  So a modification of it lifts
along a thickening if the bundle before the modification and a loop with its class do.

## Main result

* `SatakeTheory.HeckeSlices.exists_modification_lift`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra
open ClassicalLanglands LanglandsStatement DerivedGeometry SatakeTheory.OneLabel

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}

/-- A versal bundle maps to a thickening of a bundle to which it maps. -/
theorem FramedPoint.IsVersal.exists_hom {n : ℕ}
    {c : FramedPoint hV hs (BasedFunctor.id (bunStack X (hopfGroup k H)).toBasedCategory)}
    (hc : c.IsVersal n) {b b₀ : BunPoint X (hopfGroup k H)} {p : b ⟶ b₀}
    (hp : IsThickening p.map) {q : specOver b.algebra ⟶ X} {hq : ⊤ ≤ q.left ⁻¹ᵁ V}
    (τ : DiscFrame hV hs hq b.torsor) {q₀ : specOver b₀.algebra ⟶ X} {hq₀ : ⊤ ≤ q₀.left ⁻¹ᵁ V}
    (τ₀ : DiscFrame hV hs hq₀ b₀.torsor) (hpos : algHomEquivSpec p.map.hom ≫ q = q₀)
    (hτ : τ₀.hom ≫ p.torsor.hom = discOverMap p.map ≫ τ.hom)
    {f : (c.point : BunPoint X (hopfGroup k H)) ⟶ b₀}
    (hf : algHomEquivSpec f.map.hom ≫ c.position = q₀)
    (hf' : τ₀.hom ≫ f.torsor.hom = discOverMap f.map ≫ c.frame.hom) :
    ∃ g : (c.point : BunPoint X (hopfGroup k H)) ⟶ b, g.map ≫ p.map = f.map ∧
      algHomEquivSpec g.map.hom ≫ c.position = q ∧
      jetι n _ ≫ τ.hom ≫ g.torsor.hom = jetι n _ ≫ discOverMap g.map ≫ c.frame.hom ∧
      p.torsor.hom ≫ g.torsor.hom = f.torsor.hom := by
  let t : FramedPoint hV hs (BasedFunctor.id (bunStack X (hopfGroup k H)).toBasedCategory) :=
    ⟨b, q, hq, τ⟩
  let t₀ : FramedPoint hV hs (BasedFunctor.id (bunStack X (hopfGroup k H)).toBasedCategory) :=
    ⟨b₀, q₀, hq₀, τ₀⟩
  let p' : FramedPoint.Hom n t t₀ := ⟨p, hpos, congrArg (jetι n _ ≫ ·) hτ⟩
  let f' : FramedPoint.Hom n c t₀ := ⟨f, hf, congrArg (jetι n _ ≫ ·) hf'⟩
  obtain ⟨g, hg⟩ := hc p' hp.1 hp.2 f'
  exact ⟨g.hom, congrArg BunPoint.Hom.map hg, g.position_comp, g.frame_comp,
    congrArg (fun m : (c.point : BunPoint X (hopfGroup k H)) ⟶ b₀ => m.torsor.hom) hg⟩

variable {S S₀ : CommAlgCat.{u} k} {n : ℕ} {b : BunPoint X (hopfGroup k H)}
  {x : specOver b.algebra ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {σ : DiscFrame hV hs hx b.torsor}
  (hc : FramedPoint.IsVersal n (⟨b, x, hx, σ⟩ : FramedPoint hV hs
    (BasedFunctor.id (bunStack X (hopfGroup k H)).toBasedCategory)))
  {M : Modification S₀ (oneTuple x) b.torsor} {f : S ⟶ S₀} (hf : IsThickening f)

include hc hf

/-- A versal bundle maps to a thickening of its inverse image at a modification. -/
theorem FramedPoint.IsVersal.exists_mapOver {q : specOver S ⟶ X} {hq : ⊤ ≤ q.left ⁻¹ᵁ V}
    (hpos : algHomEquivSpec f.hom ≫ q = paramTuple (oneTuple x) M.map ⟨⟩)
    {N : SchemeTorsor (hopfGroup k H) (X ⊗ specOver S)} (τ : DiscFrame hV hs hq N)
    (m : MapOver (X ◁ algHomEquivSpec f.hom)
      (b.torsor.pullback (X ◁ algHomEquivSpec M.map)) N)
    (hm : (targetFrame σ M).hom ≫ m.hom = discOverMap f ≫ τ.hom) :
    ∃ (g : b.algebra ⟶ S) (r : MapOver (X ◁ algHomEquivSpec g.hom) N b.torsor),
      g ≫ f = CommAlgCat.ofHom M.map ∧ algHomEquivSpec g.hom ≫ x = q ∧
        jetι n S ≫ τ.hom ≫ r.hom = jetι n S ≫ discOverMap g ≫ σ.hom ∧
          m.hom ≫ r.hom = b.torsor.pullbackFst (X ◁ algHomEquivSpec M.map) := by
  obtain ⟨g, hg, hq', hj, hg'⟩ := hc.exists_hom (b := ⟨S, N⟩)
    (b₀ := ⟨S₀, b.torsor.pullback (X ◁ algHomEquivSpec M.map)⟩) (p := ⟨f, m⟩) hf τ
    (targetFrame σ M) hpos hm (f := ⟨CommAlgCat.ofHom M.map, .ofPullback _ _⟩) rfl
    (targetFrame_fst σ M)
  exact ⟨g.map, g.torsor, hg, hq', hj, hg'⟩

/-- **Modifications of a versal bundle lift along thickenings** with the bundle before them and a
loop with their class, up to an arc close to the unit. -/
theorem exists_modification_lift [Algebra.FinitePresentation k H] [Algebra.Smooth k H]
    {E : SchemeTorsor (hopfGroup k H) (X ⊗ specOver S)}
    (e : MapOver (X ◁ algHomEquivSpec f.hom) M.source E) {g : LoopGroup k H S}
    (h : modificationClass σ M = loopTorsorClass k H S₀ ((loopGroupPresheaf k H).map f g)) :
    ∃ (φ : b.algebra ⟶ S) (hφ : f.hom.comp φ.hom = M.map)
      (off : MapOver (graphsComplementι (paramTuple (oneTuple x) φ.hom))
        (b.torsor.pullback (offToBase (oneTuple x) φ.hom)) E) (a : ArcGroup k H S),
      M.off.hom ≫ e.hom = (offMap (oneTuple x) b.torsor hφ).hom ≫ off.hom ∧
        jetι n S ≫ arcMap a = jetι n S ≫ arcMap 1 ∧
          modificationClass σ (⟨φ.hom, E, off⟩ : Modification S (oneTuple x) b.torsor) =
            loopTorsorClass k H S (ArcGroup.toLoopGroup k H S a * g) := by
  obtain ⟨q, hq, hpos⟩ := exists_position_comp_eq hf hV (le_preimage_paramTuple hx M.map)
  obtain ⟨τ₀, h₀⟩ := (exists_isLoopFrame_iff σ M).2 h
  obtain ⟨τ, hτ⟩ := DiscFrame.exists_lift hf hq hpos e ⟨τ₀, h₀.comp_proj⟩
  obtain ⟨t, ht, ht', h'⟩ := exists_translated_frame σ h₀ hτ
  obtain ⟨N, a, τ', m, r₀, ha, hm, hr₀, hr₀'⟩ := exists_target_extension σ M hpos e ht h'
  obtain ⟨φ, r, hφ, rfl, hj, hr⟩ := hc.exists_mapOver hf hpos τ' r₀ hr₀'
  obtain ⟨l, off, hoff, hl⟩ := exists_off a r
  have hφ' : f.hom.comp φ.hom = M.map := congrArg CommAlgCat.Hom.hom hφ
  obtain ⟨c, hb⟩ := σ.exists_twist r hq rfl τ'
  refine ⟨φ, hφ', off, c, ?_, ?_, (exists_isLoopFrame_iff σ ⟨φ.hom, E, off⟩).1
    ⟨τ.hom, isLoopFrame_mul σ ⟨φ.hom, E, off⟩ (by
      rw [Category.assoc, ← hoff]
      rfl) (lift_offFrame_eq σ ⟨φ.hom, E, off⟩ hl ht ha hb) τ ht'⟩⟩
  · rw [off_comp_eq_offMap hφ' hm hr₀ hr hl, hoff]
  · refine jetι_arcMap_of_act b.torsor (σ := discOverMap φ ≫ σ.hom) ?_
    rw [arcMap_one, b.torsor.action.act_one_point, ← hj, hb]

end SatakeTheory.HeckeSlices

end
