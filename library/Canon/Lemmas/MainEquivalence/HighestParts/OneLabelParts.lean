import Canon.Lemmas.MainEquivalence.HighestParts.Coefficients
import Canon.Lemmas.MainEquivalence.HighestParts.OfHighestParts

/-!
# One-label functors on the highest parts

A commutative monoidal functor `G` to the objects over one label is given on the graded
representations of a reductive group whose weights are at most zero, and depends on maps only
through the highest parts. If the values at representations with irreducible highest part come from
a fully faithful functor `F` on the representations of the Levi subgroup, so does `G`, with its
products.

## Main results

* `MainEquivalence.HighestPart.exists_iso`
-/

open CategoryTheory Functor MonoidalCategory HopfAlgebra FDComod SatakeTheory Functor.LaxMonoidal
  SatakeTheory.OneLabelFunctor InfinityCat LanglandsStatement FactorisationOperad Limits
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

universe w v u₁ u

namespace MainEquivalence.HighestPart

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {A L : Type u} [CommRing A] [HopfAlgebra k A] [CommRing L] [HopfAlgebra k L]

instance {ψ : H →ₐc[k] AddMonoidAlgebra k ℤ} {j : H →ₐc[k] L} (D : HighestPart ψ j) :
    D.functor.Linear k where
  map_smul {V W} f c := (cancel_mono (D.incl.app W)).1 <| by
    rw [Linear.smul_comp, D.incl.naturality, D.incl.naturality]
    exact hom_ext (LinearMap.ext fun v => rfl)

variable {l : X →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] L} {ρ : L →ₐc[k] A}
  {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ} [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ X] [Module.Finite ℤ X] {T : BorelTorus k H X}
  {𝒳 : Type u₁} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {F : OneLabelFunctor (FDComod k L) P}
  {G : OneLabelFunctor (levelRepresentations
    ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategory P}

/-- **One-label functors are known from their highest parts.** -/
theorem exists_iso (hH : IsReductive k H) (hl : T.IsDominant l)
    (hD : IsLeviDatum T.torus l π ι ρ ζ)
    (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))
    (hP : HasTuples P) (hF : F.IsFullyFaithful) (hFe : F.IsExchanged) (hGe : G.IsExchanged)
    (hG : G.IsRigid) [PreservesFiniteCoproducts F.toFiber] [PreservesFiniteCoproducts G.toFiber]
    (hk : ∀ (c : k) ⦃V : FDComod k L⦄ ⦃W⦄ (x : F.toFunctor.obj V ⟶ G.toFunctor.obj W)
      [P.IsHomLift (𝟙 (steps 1)) x],
      F.toFunctor.map (c • 𝟙 V) ≫ x = x ≫ G.toFunctor.map (c • 𝟙 W))
    (h₀ : ∀ ⦃V W⦄ (f g : V ⟶ W), D.functor.map f = D.functor.map g →
      G.toFunctor.map f = G.toFunctor.map g)
    (hs : ∀ V, Simple (D.functor.obj V) →
      Nonempty (F.toFiber.obj (D.functor.obj V) ≅ G.toFiber.obj V)) :
    ∃ e : D.functor ⋙ F.toFunctor ≅ G.toFunctor,
      (∀ V, P.IsHomLift (𝟙 (steps 1)) (e.hom.app V)) ∧
      IsTensorator e (Functor.Monoidal.μIso D.functor) := by
  have hL := hD.isReductive hH
  have := hD.connectedSpace
  have := hD.finiteType
  obtain ⟨S, _, _, i, g, K, _, e, hi, hg, hloc, _, _, _⟩ := D.exists_coefficients hH hl hD hL
  have h₁ := Functor.additive_of_iso e.symm
  have h₂ := Functor.linear_of_iso k e.symm
  have : K.Additive := ⟨fun {V W f g} => hom_ext (congrArg Hom.toLinearMap
    ((K ⋙ corestrict i.toCoalgHom).map_add (f := f) (g := g)) :)⟩
  have : K.Linear k := ⟨fun {V W} f c => hom_ext (congrArg Hom.toLinearMap
    ((K ⋙ corestrict i.toCoalgHom).map_smul c f) :)⟩
  obtain ⟨a, ha, hm⟩ := SatakeTheory.MainEquivalence.exists_iso_of_simple_obj hL hi hg hloc K hP hF
    hFe hGe hG hk (fun V W f f' h => h₀ f f' ((cancel_epi (e.hom.app V)).1 (by
      rw [← e.hom.naturality, ← e.hom.naturality]
      exact congrArg (fun f => (corestrict i.toCoalgHom).map f ≫ e.hom.app W) h))) fun V hV => by
        have : Simple ((K ⋙ corestrict i.toCoalgHom).obj V) :=
          LanglandsSatake.simple_corestrictObj_of_injective i.toCoalgHom hi (K.obj V)
        obtain ⟨j⟩ := hs V (Simple.of_iso (e.app V).symm)
        exact ⟨F.toFiber.mapIso (e.app V) ≪≫ j⟩
  refine ⟨isoWhiskerRight e.symm F.toFunctor ≪≫ a, fun V => ?_, fun V W h _ h₁ h₂ => ?_⟩
  · have := ha V
    exact inferInstanceAs (P.IsHomLift (𝟙 (steps 1)) (F.toFunctor.map (e.inv.app V) ≫ a.hom.app V))
  · obtain ⟨c, _, c₁, c₂⟩ := F.exists_pairMap F hP (F.toFunctor.map (e.inv.app V))
      (F.toFunctor.map (e.inv.app W))
    obtain ⟨x, _, x₁, x₂⟩ := F.exists_pairMap G hP (a.hom.app V) (a.hom.app W)
    obtain rfl : h = c ≫ x := pair_ext hP (by simp [h₁, x₁, reassoc_of% c₁])
      (by simp [h₂, x₂, reassoc_of% c₂])
    have h₃ := F.mul_natural (e.inv.app V) (e.inv.app W) c c₁ c₂
    have h₀ : NatTrans.IsMonoidal e.inv := inferInstance
    have h₅ := congrArg F.toFunctor.map (h₀.tensor V W)
    rw [F.toFunctor.map_comp, F.toFunctor.map_comp] at h₅
    rw [Category.assoc, hm V W x x₁ x₂, ← Category.assoc, h₃, Category.assoc]
    exact congrArg (F.mul _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ a.hom.app (V ⊗ W)) h₅.symm).trans (Category.assoc _ _ _)))

end MainEquivalence.HighestPart

end
