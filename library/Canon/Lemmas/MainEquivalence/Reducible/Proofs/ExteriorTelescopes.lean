import Canon.Lemmas.MainEquivalence.Reducible.ExteriorSteps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FunctionImages

/-!
# Direct images of exterior products as telescopes

Let `V` be a stack over the local systems with values in a product such that the functions on `V`
are the telescope of products of a sheaf `𝓜` with values of exterior products at a point `x`.  The
direct images from `V` to the local systems with values in the first factor are telescopes, too.
Their terms are values at `x`, times direct images of products of `𝓜` with sheaves on the local
systems with values in the second factor.

## Main results

* `MainEquivalence.exists_telescope_exterior`: the telescope, naturally.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  MonoidalCategory Pretriangulated Functor.LaxMonoidal Functor.OplaxMonoidal
  Triangulated.CompactThick
open LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.Tori

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  (x : point k ⟶ schemeDeRham X) {BG BL V : Prestack k}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours

/-- **Direct images of exterior products as telescopes**: the functions `𝓡` on `V` are the telescope
of the products of `𝓜` with the values of `χ n ⊠ 𝒱 n` at `x`, and `K n` is the value of `χ n`,
times `K 0`. -/
theorem exists_telescope_exterior {i : V ⟶ localSystems X (prod BG BL)} (hi : HasPerfectFibres i)
    {𝓡 𝓜 : ColoursQCoh hm (localSystems X (prod BG BL))}
    {γ : (pullbackColourMap hm i).obj 𝓡 ⟶ 𝟙_ _}
    (hγ : ∀ N, Function.Bijective fun φ : N ⟶ 𝓡 => (pullbackColourMap hm i).map φ ≫ γ)
    -- the telescope of the functions
    {χ : ℕ → ColoursQCoh hm BL} (p : ∀ n, χ 1 ⊗ χ n ≅ χ (n + 1)) (e : 𝟙_ _ ≅ χ 0)
    {𝒱 : ℕ → ColoursQCoh hm BG} (π : ∀ n, 𝒱 1 ⊗ 𝒱 n ⟶ 𝒱 (n + 1))
    (u : 𝓜 ⟶ 𝓜 ⊗ (pullbackColourMap hm (evaluationAt x (prod BG BL))).obj
      ((pullbackColourMap hm (prod.snd BG BL)).obj (χ 1) ⊗
        (pullbackColourMap hm (prod.fst BG BL)).obj (𝒱 1)))
    {a : _ ⟶ 𝓡} {b : 𝓡 ⟶ _}
    (h𝓡 : let E := pullbackColourMap hm (evaluationAt x (prod BG BL))
      let F := pullbackColourMap hm (prod.fst BG BL)
      let G := pullbackColourMap hm (prod.snd BG BL)
      Triangle.mk (telescopeMap.{u} (fun n => 𝓜 ⊗ E.obj (G.obj (χ n) ⊗ F.obj (𝒱 n))) fun n =>
        u ▷ _ ≫ (α_ _ _ _).hom ≫ 𝓜 ◁ (μ E _ _ ≫ E.map (exteriorMul G F (p n).hom (π n)))) a b ∈
          distTriang (ColoursQCoh hm (localSystems X (prod BG BL))))
    -- direct images
    {P : ColoursQCoh hm (localSystems X (prod BG BL)) ⥤ ColoursQCoh hm (localSystems X BG)}
    (aP : pullbackColourMap hm (localSystemsMap X (prod.fst BG BL)) ⊣ P)
    (hP : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) P)
    [∀ M N, IsIso (aP.projectionMapRight M N)] {K : ℕ → ColoursQCoh hm (localSystems X BL)}
    (c : ∀ n, (pullbackColourMap hm (evaluationAt x BL)).obj (χ 1) ⊗ K n ≅ K (n + 1))
    {q : V ⟶ localSystems X BG} (hq : i ≫ localSystemsMap X (prod.fst BG BL) = q)
    {r : V ⟶ localSystems X BL} (hr : i ≫ localSystemsMap X (prod.snd BG BL) = r)
    {Q : ColoursQCoh hm V ⥤ ColoursQCoh hm (localSystems X BG)} (aQ : pullbackColourMap hm q ⊣ Q) :
    let v := pullbackColourMap hm (evaluationAt x BG)
    let G := pullbackColourMap hm (localSystemsMap X (prod.snd BG BL))
    let s (n : ℕ) (Y : ColoursQCoh hm (localSystems X BG)) :=
      imageStep G (u ≫ 𝓜 ◁ (exteriorIso (evaluationIso x (prod.fst BG BL))
        (evaluationIso x (prod.snd BG BL)) (χ 1) (𝒱 1)).hom) (c n).hom aP ▷ (v.obj (𝒱 n) ⊗ Y) ≫
          (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).inv ≫ (μ v _ _ ≫ v.map (π n)) ▷ Y)
    ∃ z : ∀ n, tensorLeft (v.obj (𝒱 n)) ⋙ tensorLeft (P.obj (𝓜 ⊗ G.obj (K n))) ⟶
        pullbackColourMap hm q ⋙ tensorLeft ((pullbackColourMap hm r).obj (K 0)) ⋙ Q,
      (∀ n Y, s n Y ≫ (z (n + 1)).app Y = (z n).app Y) ∧
        ∀ Y, ∃ b, Triangle.mk (telescopeMap.{u} (fun n => P.obj (𝓜 ⊗ G.obj (K n)) ⊗ v.obj (𝒱 n) ⊗ Y)
          fun n => s n Y) (Sigma.desc fun n => (z n.down).app Y) b ∈
            distTriang (ColoursQCoh hm (localSystems X BG)) := by
  intro v G s
  let N := pullbackColourMap hm (localSystemsMap X (prod.fst BG BL)) ⋙ tensorLeft (G.obj (K 0))
  let ω := evaluationIso (hm := hm) x (prod.fst BG BL)
  let θ := evaluationIso (hm := hm) x (prod.snd BG BL)
  obtain ⟨c', hc', h⟩ := exists_telescope_directImages hi hγ h𝓡 aP hP hq aQ
  refine exists_telescope_natural (c := fun n => Functor.whiskerLeft N (c' n))
    (fun n Y => hc' n (N.obj Y)) (fun Y => h (N.obj Y)) (fun n => NatIso.ofComponents
      (fun Y => imageIso ω θ 𝓜 (𝒱 n) (chainIso _ p e c n) aP Y) fun φ => ?_) (fun n Y => ?_)
        (productValueIso (pullbackColourMap hm i) (pullbackColourMapOfEq hm hq).symm
          ((pullbackColourMapOfEq hm hr).symm.app (K 0)) Q)
  · exact imageIso_naturality ω θ 𝓜 (𝒱 n) (chainIso _ p e c n) aP φ
  · exact imageIso_step ω θ aP (π n) (whiskerRight_chainIso _ p e c n) u Y

end MainEquivalence

end
