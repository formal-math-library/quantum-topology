import Canon.Lemmas.LanglandsSpectral.HK.Proofs.ClassicalSurjectionDetect
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ClopenCrystals
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.PointDetection
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ReachedVanishing

/-!
# Crystals are zero if they vanish at points over fields

Let the points of a prestack in groupoids have, smooth locally, elements of a functor that descends
to algebras of finite type.  A crystal is zero if it vanishes at a set of points that contains, for
every element in a field, all points over an image of that element in an extension of the field.

## Main results

* `SatakeTheory.OneLabel.isZero_of_zeroOver`: the criterion.
* `SatakeTheory.OneLabel.zeroOver_reached`: crystals with pullback zero vanish at the points that
  receive a morphism from an image.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat DerivedGeometry ReducedPoints
open DerivedGeometry.ClassicalPrestack (classicalPointAt deRhamMap elementsPrestack elementsProj
  ofFunctor)
open DerivedGeometry.Prestack (sheafPullback)

noncomputable section

namespace SatakeTheory.OneLabel

variable {k : Type u} [Field k] [CharZero k] {B : ClassicalPrestack k}

/-- A crystal with pullback zero along a morphism vanishes at the points that the morphism
reaches. -/
theorem zeroOver_reached {A : ClassicalPrestack k} {Φ : A.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {C : Crystals B} (hC : IsZero ((crystalPullback Φ).obj C)) :
    ZeroOver {b | Tori.reached Φ b} C := by
  rintro y ⟨a, ⟨f⟩⟩ n
  obtain ⟨z, e, he⟩ := LanglandsSpectral.exists_invertible_edge_dgPointsMap y f
  obtain ⟨R, T, φ, hφ⟩ := exists_eq_algebraEdge
    ((Prestack.dgPoints.algebra B.deRham).app _ e.edge)
  have hR : (Prestack.dgPoints.algebra B.deRham).app _
      ((Prestack.dgPoints B.deRham : SSet.{u + 1}).δ 1 e.edge) = algebraVertex R := by
    rw [SSet.δ_naturality_apply, hφ]
    exact (algebraEdge φ).src_eq
  obtain ⟨M, hM⟩ := Prestack.exists_valueTuple_eq C.as.as hR
  have hv : ∀ m, M.toDGModule.HomologyVanishes m := fun m => by
    have h' := (homologyVanishes_crystalPullback_iff Φ C z m).1
      ((LanglandsTheory.isZero_iff_forall_homologyVanishes _).1 hC z m)
    rw [← e.src_eq, hM] at h'
    exact h' (⟨0, Nat.one_pos⟩ : Fin 1)
  intro a
  have := Prestack.forall_homologyVanishes_valueTuple_of_edge C.as.as φ hφ hM hv n
  rw [e.tgt_eq] at this
  exact this a

/-- **A crystal is zero if it vanishes at enough points over fields.** -/
theorem isZero_of_zeroOver {G : CommAlgCat.{u} k ⥤ Type u}
    (hG : ∀ (A : CommAlgCat.{u} k) [IsReduced A] (b : G.obj A), ∃ (S : FGSubalgebra A)
      (c : G.obj (CommAlgCat.of k S.1)), G.map (CommAlgCat.ofHom S.1.val) c = b)
    {V : Set B.obj} (hV : HoldsSmoothLocally fun b : B.obj => ∃ γ : G.obj (B.p.obj b),
      ∀ (L : Type u) [Field L] [Algebra k L] (w : G.obj (CommAlgCat.of k L)),
        ∃ (L' : Type u) (_ : Field L') (_ : Algebra k L') (g : L →ₐ[k] L'),
          ∀ ⦃c : B.obj⦄ (f : b ⟶ c) (ι : CommAlgCat.of k L' ⟶ B.p.obj c),
            G.map (B.p.map f) γ = G.map ι (G.map (CommAlgCat.ofHom g) w) → c ∈ V)
    {C : Crystals B} (hC : ZeroOver V C) : IsZero C := by
  suffices h : IsZero ((crystalPullback (BasedFunctor.id B.toBasedCategory)).obj C) by
    rwa [show crystalPullback (BasedFunctor.id B.toBasedCategory) = 𝟭 (Crystals B) from
      Prestack.sheafPullback_id _] at h
  refine Tori.isZero_obj_of_holdsSmoothLocally _ hV fun b ⟨γ, hγ⟩ _ => ?_
  let Z := elementsPrestack B (coyoneda.obj (op b))
  let q : Z.toBasedCategory ⥤ᵇ (ofFunctor G).toBasedCategory :=
    ClassicalPrestack.toFunctor (fun z => G.map (B.p.map z.2) γ) fun {z z'} φ =>
      (G.map_comp_apply (B.p.map z.2) (B.p.map φ.1) γ).symm.trans
        (congrArg (fun m => G.map m γ) ((B.p.map_comp _ _).symm.trans (congrArg B.p.map φ.2)))
  refine (LanglandsTheory.isZero_iff_forall_homologyVanishes _).2 fun y n a =>
    Prestack.forall_homologyVanishes_of_fieldPoints hG (deRhamMap q) _ (fun L _ _ w => ?_) y n a
  obtain ⟨L', _, _, g, hg⟩ := hγ L w
  refine ⟨L', inferInstance, inferInstance, g, fun R ι p _ hp m => ?_⟩
  refine (homologyVanishes_crystalPullback_iff (elementsProj B _) C p m).2 (hC _ ?_ m)
  rw [LanglandsTheory.classicalPointAt_dgPointsMap]
  have key : ∀ {X Y : CommAlgCat.{u} k} {s : G.obj X} {t : G.obj Y},
      (⟨X, s⟩ : G.Elements) = ⟨Y, t⟩ → ∃ e : Y = X, s = G.map (eqToHom e) t := by
    rintro X _ s _ ⟨⟩
    exact ⟨rfl, (G.map_id_apply _ s).symm⟩
  obtain ⟨e, he⟩ := key (show q.obj (classicalPointAt p) =
    G.elementsMk _ (G.map ι (G.map (CommAlgCat.ofHom g) w)) from congrArg nerveEquiv hp)
  exact hg (classicalPointAt p).2 (ι ≫ eqToHom e) (he.trans (G.map_comp_apply _ _ _).symm)

end SatakeTheory.OneLabel

end
