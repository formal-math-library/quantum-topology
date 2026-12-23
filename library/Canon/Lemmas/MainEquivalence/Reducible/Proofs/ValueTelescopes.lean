import Canon.Lemmas.MainEquivalence.Reducible.Proofs.NamedTelescopes
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ValueForms

/-!
# Telescopes and values of forms

Let the functions on a prestack over the local systems with values in `BG × BL` be a telescope.
Then direct images from that prestack to the local systems with values in `BG` are telescopes.
They map to direct images from the local systems with values in a third prestack `BM`.  When the
functions restrict to products of forms and of values at a point `x`, these maps are contractions
with the values at `x`.

## Main results

* `MainEquivalence.exists_telescope_valueForms`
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
  (x : point k ⟶ schemeDeRham X) {BG BL BM V : Prestack k}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours

/-- **Telescopes and values of forms.**  If the restriction of functions to the local systems with
values in `BM` is a product with the values at `x` of forms `e n`, then the maps from the telescope
to direct images from these local systems are contractions with the values at `x` of `e n`. -/
theorem exists_telescope_valueForms {i : V ⟶ localSystems X (prod BG BL)} (hi : HasPerfectFibres i)
    {𝓡 𝓜 : ColoursQCoh hm (localSystems X (prod BG BL))}
    {γ : (pullbackColourMap hm i).obj 𝓡 ⟶ 𝟙_ _}
    (hγ : ∀ N, Function.Bijective fun φ : N ⟶ 𝓡 => (pullbackColourMap hm i).map φ ≫ γ)
    -- the telescope of the functions
    {χ : ℕ → ColoursQCoh hm BL} (p : ∀ n, χ 1 ⊗ χ n ≅ χ (n + 1)) (e₀ : 𝟙_ _ ≅ χ 0)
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
    [∀ M N, IsIso (aP.projectionMapRight M N)]
    {q : V ⟶ localSystems X BG} (hq : i ≫ localSystemsMap X (prod.fst BG BL) = q)
    {r : V ⟶ localSystems X BL} (hr : i ≫ localSystemsMap X (prod.snd BG BL) = r)
    {Q : ColoursQCoh hm V ⥤ ColoursQCoh hm (localSystems X BG)} (aQ : pullbackColourMap hm q ⊣ Q)
    -- the local systems with values in `BM`
    {h : BM ⟶ prod BG BL} {m : BM ⟶ BL} (ha : h ≫ prod.snd BG BL = m)
    {w : BM ⟶ BG} (hb : h ≫ prod.fst BG BL = w) {s : localSystems X BM ⟶ V}
    (hs : s ≫ i = localSystemsMap X h) (hq' : s ≫ q = localSystemsMap X w)
    (hr' : s ≫ r = localSystemsMap X m)
    {R : ColoursQCoh hm (localSystems X BM) ⥤ ColoursQCoh hm (localSystems X BG)}
    (aR : pullbackColourMap hm (localSystemsMap X w) ⊣ R)
    {ψ : (pullbackColourMap hm (localSystemsMap X h)).obj 𝓜 ⟶ 𝟙_ _}
    {e : ∀ n, (pullbackColourMap hm h).obj ((pullbackColourMap hm (prod.snd BG BL)).obj (χ n) ⊗
        (pullbackColourMap hm (prod.fst BG BL)).obj (𝒱 n)) ⟶ 𝟙_ _}
    (hf : ∀ n : ℕ, (pullbackColourMap hm (localSystemsMap X h)).map (Sigma.ι
        (fun n : ULift.{u} ℕ => 𝓜 ⊗ (pullbackColourMap hm (evaluationAt x (prod BG BL))).obj
          ((pullbackColourMap hm (prod.snd BG BL)).obj (χ n.down) ⊗
            (pullbackColourMap hm (prod.fst BG BL)).obj (𝒱 n.down))) ⟨n⟩ ≫ a) ≫
        imageForm (pullbackColourMapOfEq hm hs) γ =
      δ (pullbackColourMap hm (localSystemsMap X h)) _ _ ≫ (ψ ⊗ₘ formAt x h (e n)) ≫ (λ_ _).hom) :
    let v := pullbackColourMap hm (evaluationAt x BG)
    let G := pullbackColourMap hm (localSystemsMap X (prod.snd BG BL))
    let κ := (pullbackColourMapOfEq hm hq').symm
    let ρ := (pullbackColourMapOfEq hm hr').symm
    ∃ ε : (G ⋙ tensorLeft 𝓜 ⋙ P) ⋙ pullbackColourMap hm (localSystemsMap X w) ⟶
        pullbackColourMap hm (localSystemsMap X m),
      ∀ {K : ℕ → ColoursQCoh hm (localSystems X BL)}
        (c : ∀ n, (pullbackColourMap hm (evaluationAt x BL)).obj (χ 1) ⊗ K n ≅ K (n + 1))
        (Y : ColoursQCoh hm (localSystems X BG)),
      ∃ (y : _ ⟶ Q.obj ((pullbackColourMap hm r).obj (K 0) ⊗ (pullbackColourMap hm q).obj Y))
        (b : _),
        Triangle.mk (telescopeMap.{u} (fun n => P.obj (𝓜 ⊗ G.obj (K n)) ⊗ v.obj (𝒱 n) ⊗ Y) fun n =>
          imageStep G (u ≫ 𝓜 ◁ (exteriorIso (evaluationIso x (prod.fst BG BL))
            (evaluationIso x (prod.snd BG BL)) (χ 1) (𝒱 1)).hom) (c n).hom aP ▷ (v.obj (𝒱 n) ⊗ Y) ≫
              (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).inv ≫ (μ v _ _ ≫ v.map (π n)) ▷ Y)) y b ∈
                distTriang (ColoursQCoh hm (localSystems X BG)) ∧
        ∀ {N : ColoursQCoh hm (localSystems X BM)} (φ : (pullbackColourMap hm _).obj (K 0) ⊗
            (pullbackColourMap hm (localSystemsMap X w)).obj Y ⟶ N) (n : ℕ),
          Sigma.ι (fun n : ULift.{u} ℕ =>
              P.obj (𝓜 ⊗ G.obj (K n.down)) ⊗ v.obj (𝒱 n.down) ⊗ Y) ⟨n⟩ ≫
            y ≫ directImageArrow κ aQ aR ((boxIso ρ κ (K 0) Y).hom ≫ φ) =
            aR.homEquiv _ _ (δ (pullbackColourMap hm (localSystemsMap X w)) _ _ ≫ ε.app (K n) ▷ _ ≫
              contraction (pullbackColourMap hm (localSystemsMap X m))
                (pullbackColourMap hm (localSystemsMap X w))
                (chainIso (pullbackColourMap hm (evaluationAt x BL)) p e₀ c n).hom
                  (valueForm x m w ((boxIso (pullbackColourMapOfEq hm ha).symm
                    (pullbackColourMapOfEq hm hb).symm (χ n) (𝒱 n)).inv ≫ e n)) Y ≫ φ) := by
  intro v G κ ρ
  refine ⟨_, fun c Y => exists_telescope_forms x hi hγ p e₀ π u h𝓡 aP hP hq hr aQ hq' hr' aR
    (fun n => map_comp_valueForm x ha hb hs hq hq' hr hr' (hf n)) c Y⟩

end MainEquivalence

end
