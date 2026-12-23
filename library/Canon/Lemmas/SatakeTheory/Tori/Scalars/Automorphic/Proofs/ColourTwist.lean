import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.TwistKept
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.SignKept
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.TwistTransport

/-!
# The half twist at the colours in terms of chains

Sheaves on the global spaces are half-twisted at the colours when the changes of sign at each colour
of Hecke kind act by negation.

## Main results

* `SatakeTheory.isHalfTwisted_keepColours_iff`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

/-- A loop that changes the sign of a root lies over an operation with output of Hecke kind. -/
theorem isHecke_of_isNegationLoop {ρ : FactorisationOperation.{u + 1}}
    {e : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋1⦌}
    (h : (localOperations k H X).app _ e = (nerve _).σ 0 (nerveEquiv.symm ρ))
    (he : IsNegationLoop e) : (FactorisationOperation.colour ρ).isHecke = true := by
  obtain ⟨-, -, A, f, ⟨⟨D⟩, -⟩, hA⟩ := he
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := reducedChains (k := k)) (g := nerveMap (RootedChainPoint.toBase k H X))) (op ⦋1⦌))
      ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ e)
  have hop : A.chain.operation = ρ := by
    refine ((congrArg (fun F : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 1 =>
      ((RootedChainPoint.toBase k H X).obj (F.obj 0)).1) hA).symm.trans ?_).trans
        (congrArg (fun F : ComposableArrows FactorisationOperation.{u + 1} 1 => F.obj 0) h)
    exact (congrArg (fun F : ComposableArrows (OperationWithAlgebra k) 1 => (F.obj 0).1) h₁).symm
  exact hop ▸ D.isHecke

/-- **The half twist at the colours**: the changes of sign at each colour of Hecke kind act by
negation. -/
theorem isHalfTwisted_keepColours_iff (σ : ComposableArrows HeckeActionOperad.{u + 1} 0)
    (s : {s : partPoints (globalOperations χ hχ) σ ⟶ moduleFamily k //
      IsCorrespondenceSection (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k) σ
        s}) :
    IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ ⟨σ, s⟩) ↔
      ∀ (b : Fin (σ.obj 0).points.index.card) (e : (partPoints (globalOperations χ hχ) σ) _⦋1⦌),
        ((σ.obj 0).points.colour b).isHecke = true →
        (pullback.fst _ (globalOperations χ hχ)).app _ e =
          (nerve (SubOperation HeckeActionOperad.toFinPtd σ)).σ 0
            (nerveEquiv.symm ⟨0, 0, 0, le_rfl, le_rfl, algebraEmbedding.toFun _ b⟩) →
        (∃ R, (pullback.snd _ (globalOperations χ hχ) ≫ globalAlgebras χ hχ).app _ e =
          (DGAlgebra k).σ 0 R) →
        (∃ c₀, (dgPointChains χ hχ).app _ ((pullback.snd _ (globalOperations χ hχ)).app _ e) =
          ComposableArrows.mk₁ (colourSign χ hχ b c₀)) →
        Prestack.IsNegationEdge
          ((pullback.snd _ (globalOperations χ hχ) ≫ globalAlgebras χ hχ).app _
            ((partPoints (globalOperations χ hχ) σ).δ 1 e))
          (s.1.app _ ((partPoints (globalOperations χ hχ) σ).δ 1 e)) (s.1.app _ e) := by
  let y := fun b : Fin (σ.obj 0).points.index.card =>
    (⟨0, 0, 0, le_rfl, le_rfl, b⟩ : SubOperation FactorisationOperad.toFinPtd (σ ⋙ algebraPart))
  have hm : ∀ b a : Fin (σ.obj 0).points.index.card,
      (σ.map (homOfLE (le_refl (0 : Fin 1)))).points.index a = some b → (a : ℕ) = b :=
    fun b a ha => congrArg Fin.val (Option.some_injective _ ((index_map_self _ a).symm.trans ha))
  have hkeep : ∀ bp : (partPoints (localOperations k H X) (σ ⋙ algebraPart)) _⦋1⦌,
      (pullback.fst _ (globalOperations χ hχ)).app _ ((colourPartPoints χ hχ σ).app _ bp) =
        (nerveMap (SubOperation.keep algebraEmbedding σ)).app _
          ((pullback.fst _ (localOperations k H X)).app _ bp) :=
    fun bp => ConcreteCategory.congr_hom (NatTrans.congr_app (partPoints.keep_fst algebraEmbedding
      (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) σ) (op ⦋1⦌)) bp
  have hpoint : ∀ bp : (partPoints (localOperations k H X) (σ ⋙ algebraPart)) _⦋1⦌,
      (pullback.snd _ (globalOperations χ hχ)).app _ ((colourPartPoints χ hχ σ).app _ bp) =
        (keptColourDgPoints χ hχ).app _ ((partPoints.toKept algebraEmbedding σ).app _ bp) :=
    fun bp => ConcreteCategory.congr_hom (NatTrans.congr_app (partPoints.keep_snd algebraEmbedding
      (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) σ) (op ⦋1⦌)) bp
  have hlocal : ∀ bp : (partPoints (localOperations k H X) (σ ⋙ algebraPart)) _⦋1⦌,
      keptLocalPoints.point.app _ ((partPoints.toKept algebraEmbedding σ).app _ bp) =
        (pullback.snd _ (localOperations k H X)).app _ bp :=
    fun bp => ConcreteCategory.congr_hom (NatTrans.congr_app (show
      partPoints.toKept algebraEmbedding σ ≫ keptLocalPoints.point (k := k) (H := H) (X := X) =
        pullback.snd _ _ from pullback.lift_snd _ _ _) (op ⦋1⦌)) bp
  have halg : ∀ bp : (partPoints (localOperations k H X) (σ ⋙ algebraPart)) _⦋1⦌,
      (pullback.snd _ (globalOperations χ hχ) ≫ globalAlgebras χ hχ).app _
          ((colourPartPoints χ hχ σ).app _ bp) =
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _
          ((pullback.snd _ (localOperations k H X)).app _ bp) :=
    fun bp => ConcreteCategory.congr_hom
      (NatTrans.congr_app (colourPartPoints_dgAlgebra χ hχ σ) (op ⦋1⦌)) bp
  have : (SubOperation.keep algebraEmbedding σ).Faithful :=
    ⟨fun _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _⟩
  have hpart : ∀ b, (nerveMap (SubOperation.keep algebraEmbedding σ)).app (op ⦋1⦌)
      ((nerve (SubOperation FactorisationOperad.toFinPtd (σ ⋙ algebraPart))).σ 0
        (nerveEquiv.symm (y b))) = (nerve (SubOperation HeckeActionOperad.toFinPtd σ)).σ 0
          (nerveEquiv.symm ⟨0, 0, 0, le_rfl, le_rfl, algebraEmbedding.toFun _ b⟩) := fun b =>
    (σ_naturality_apply (nerveMap (SubOperation.keep algebraEmbedding σ)) 0 _).trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  constructor
  · rintro h b e hb hq ⟨R, hR⟩ ⟨c₀, hc⟩
    have hparts : ∀ z : SubOperation HeckeActionOperad.toFinPtd σ,
        z = ⟨0, 0, 0, le_rfl, le_rfl, algebraEmbedding.toFun _ b⟩ →
          z.root ∈ Set.range (algebraEmbedding.toFun (σ.obj z.last)) := by
      rintro _ rfl
      exact ⟨b, rfl⟩
    obtain ⟨bp, rfl⟩ := mem_range_keep_of_root_mem χ hχ σ e
      fun i => hparts _ (congrArg (fun F : ComposableArrows _ 1 => F.obj i) hq)
    have hq' : (pullback.fst _ (localOperations k H X)).app _ bp = (nerve (SubOperation
        FactorisationOperad.toFinPtd (σ ⋙ algebraPart))).σ 0 (nerveEquiv.symm (y b)) :=
      nerveMap_app_injective _ (injective_keep_obj σ) (op ⦋1⦌)
        ((hkeep bp).symm.trans (hq.trans (hpart b).symm))
    have hR' := (congrArg _ (hlocal bp)).trans ((halg bp).symm.trans hR)
    exact (isNegationEdge_keep_iff χ hχ σ s.1 bp).1 (h bp (eq_σ_δ_of_eq_σ hq') (hlocal bp ▸
      isNegationLoop_of_toChains χ hχ _ (operation_toKept σ bp (y b) hq') (m := b) (hm b)
        ⟨σ.obj 0, b, congrArg (fun g => (⟨_, _, g, b⟩ : ColourOperation.{u + 1})) (σ.map_id 0), hb⟩
        (eq_σ_δ_of_eq_σ hR') c₀ ((congrArg _ (hpoint bp)).symm.trans hc)))
  · intro h bp hq hloop
    obtain ⟨⟨f, l, la, _, _, b⟩, hq⟩ : ∃ x, (pullback.fst _ (localOperations k H X)).app _ bp =
        (nerve (SubOperation FactorisationOperad.toFinPtd (σ ⋙ algebraPart))).σ 0
          (nerveEquiv.symm x) :=
      ⟨_, hq.trans (congrArg ((nerve _).σ 0) (ComposableArrows.ext₀ rfl))⟩
    obtain rfl : f = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : la = 0 := Subsingleton.elim (α := Fin 1) _ _
    have hb : ((σ.obj 0).points.colour b).isHecke = true := by
      refine isHecke_of_isNegationLoop (ρ := (SubOperation.toOperation (σ ⋙ algebraPart)).obj (y b))
        ?_ hloop
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := nerveMap (SubOperation.toOperation (σ ⋙ algebraPart))) (g := localOperations k H X))
          (op ⦋1⦌)) bp).symm.trans ((congrArg
            ((nerveMap (SubOperation.toOperation (σ ⋙ algebraPart))).app _) hq).trans ?_)
      exact (σ_naturality_apply _ 0 _).trans (congrArg _ (ComposableArrows.ext₀ rfl))
    obtain ⟨c₀, hc₀⟩ := exists_toChains_eq_colourSign χ hχ _ (operation_toKept σ bp (y b) hq)
      (m := b) (hm b) ((hlocal bp).symm ▸ hloop)
    exact (isNegationEdge_keep_iff χ hχ σ s.1 bp).2 (h b _ hb
      ((hkeep bp).trans ((congrArg _ hq).trans (hpart b))) ⟨_, (halg bp).trans hloop.2.1⟩
      ⟨c₀, (congrArg _ (hpoint bp)).trans hc₀⟩)

end SatakeTheory

end
