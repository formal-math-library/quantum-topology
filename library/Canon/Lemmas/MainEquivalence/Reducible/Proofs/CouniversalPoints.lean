import Canon.Lemmas.MainEquivalence.Reducible.Proofs.CouniversalSystems
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PointedMaps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordClasses
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.UniversalCrystals

/-!
# Values of words on couniversal sheaves at a point

Words of dualisable labels act on half-twisted crystals at a point `x` of the curve.  Their values
are read as sheaves on local systems with points.  A couniversal map of the sheaves at `x` comes
from a map of sheaves with one label.  After this map, the actions of crystals on the values of the
words are the maps of sheaves.

## Main results

* `SatakeTheory.MainEquivalence.exists_couniversalWords`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory DerivedGeometry.Prestack
  SatakeTheory.ModuleFibre LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  Opposite
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open LanglandsTheory.RanTuples (Labels)
open MainEquivalence (LabelWord)

noncomputable section

namespace SatakeTheory.MainEquivalence

private theorem isIso_map_of_comp_inv_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {a a' b b' : C} {f : b ⟶ b'} {i : a ≅ b} {i' : a' ≅ b'} {g : a ⟶ a'}
    (h : f ≫ i'.inv = i.inv ≫ g) (hg : IsIso (F.map g)) : IsIso (F.map f) := by
  rw [(Iso.comp_inv_eq _).1 h, Category.assoc, F.map_comp, F.map_comp]
  infer_instance

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  [Quasicategory (DGAlgebra k)] (hH : HopfAlgebra.IsReductive k H) (hL : IsDetLine L)
  (hS : IsSatakeMap P Pd η S) (hI : IsIdentityOnTuples S)
  (hLS : IsPerfectArtinStack (localSystems X BG))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  -- the functor
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
  (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
  (hcolim : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
  (hC : ColouredFunctor (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
    (indexFunctor (spectralFamily.proj X BG)) (mapHo (spectralFamily.keepColours X BG))
    (mapHo (Φ ≫ pullback.fst _ _)))
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  {i₀ : mapHo (i ≫ (fibre _ _).ι) ⋙ mapHo (Φ ≫ pullback.fst _ _) ≅
    ((mapHo c ⋙ toColours (isCoCartesianFamily_moduleFamilyProj k) (localSystems X BG)) ⋙
      pullbackColourMap _ (forgetTuple X BG (ULift.{u} (Fin 0)))) ⋙
        (spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module 0}
  (hi₀ : ∀ M, (indexFunctor (spectralFamily.proj X BG)).IsHomLift
    (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) (i₀.hom.app M))
  {m : HoHalfTwistedProd L (pointsStack X (Labels.{u} 0)) ⥤
    ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
      (localSystemsWithTuples X BG (Labels.{u} 0))}
  {e₁ : labelledModules hS.1 hG 1 ⋙ mapHo (Φ ≫ pullback.fst _ _) ≅
    m ⋙ (spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module 1}
  (he₁ : ∀ M, (indexFunctor (spectralFamily.proj X BG)).IsHomLift
    (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 1)) (e₁.hom.app M))
  -- the point
  {x : point k ⟶ schemeDeRham X} (hx : IsUniversallyLeftAdjointable x)
  (hx' : SSet.leftFibrations (Hom.points x)) {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)}
  (hz : ∀ j, z ≫ Tori.entryPoint X j = x)
  {s : localSystems X BG ⟶ localSystemsWithTuples X BG (Labels.{u} 0)}
  (hs : s ≫ forgetTuple X BG _ = 𝟙 _) (hs' : s ≫ prod.snd _ _ = toPoint _ ≫ z)
  [∀ n, (colourPullback (prependPoint x n)).IsRightAdjoint] {𝒱 : Type*}

include hH hL hI hLS hc adj hi hcolim hx hx' hz hs hs'

/-- **Actions of crystals on the values of a colour** are maps of sheaves if this is so after a map
of modules that is invertible at `x`. -/
theorem bijective_value_comp_of_isIso {M M' : HoHalfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (g : M ⟶ M')
    (hg : IsIso ((colourPullback s).map (m.map g))) {a : LabelWord x 𝒱}
    {B : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (y : CrystalPair (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (sheafFamily.pullback_proj (representationPoints X BG).hom rfl rfl)
      (mapHo (pullback.fst _ _ ≫ pullback.snd _ S)) (fullCrystal a) 0
        ((mapHo (i ≫ (fibre _ _).ι)).obj (e.obj B)))
    {A : sheafColours (spreadPrestack X BG (Labels.{u} a.length))} {D : _} (μ : m.obj M' ⟶ D)
    (h : ∀ {N : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory}
        (E : ModuleAction (indexFunctor (representationFamily.proj X BG))
          (indexFunctor (plainProj (satakeFamily.proj hχ S)))
          (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
          (id : Fin (a.length + 1) → Fin (a.length + 1)) (fun _ : Fin 1 => (0 : Fin (a.length + 1)))
          (((representationReading X BG (isCoCartesianFamily_moduleFamilyProj k)).colour
            a.length).obj A) ((labelledModules hS.1 hG 1).obj M') N)
        {K} {j : (mapHo (Φ ≫ pullback.fst _ _)).obj N ≅ ((spectralReading x₀ BG
          (isCoCartesianFamily_moduleFamilyProj k)).module (a.length + 1)).obj K}
        (hj : (indexFunctor (spectralFamily.proj X BG)).IsHomLift
          (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (a.length + 1))) j.hom),
        Function.Bijective fun f : {f : y.object ⟶ N //
            (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift
              (actingCrystal a.length (Fin.elim0 : Fin 0 → Fin (a.length + 1))) f} =>
          (hC.crystals _).value (spectralCrystals x₀ BG) y (i := i₀.app (e.obj B)) (hi₀ _) f.2 hj ≫
            (hC.sameIso (T := spectralReading x₀ BG _) E (j := e₁.app _) (he₁ _) hj).inv ≫
              (systemRestrict _ X BG a.length).obj A ◁ (systemRelabel fun _ => 0).map μ)
    {N : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory}
    (E : ModuleAction (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
      (id : Fin (a.length + 1) → Fin (a.length + 1)) (fun _ : Fin 1 => (0 : Fin (a.length + 1)))
      (((representationReading X BG (isCoCartesianFamily_moduleFamilyProj k)).colour
        a.length).obj A) ((labelledModules hS.1 hG 1).obj M) N)
    {K} {j : (mapHo (Φ ≫ pullback.fst _ _)).obj N ≅ ((spectralReading x₀ BG
      (isCoCartesianFamily_moduleFamilyProj k)).module (a.length + 1)).obj K}
    (hj : (indexFunctor (spectralFamily.proj X BG)).IsHomLift
      (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (a.length + 1))) j.hom) :
    Function.Bijective fun f : {f : y.object ⟶ N //
        (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift
          (actingCrystal a.length (Fin.elim0 : Fin 0 → Fin (a.length + 1))) f} =>
      (hC.crystals _).value (spectralCrystals x₀ BG) y (i := i₀.app (e.obj B)) (hi₀ _) f.2 hj ≫
        (hC.sameIso (T := spectralReading x₀ BG _) E (j := e₁.app _) (he₁ _) hj).inv ≫
          (systemRestrict _ X BG a.length).obj A ◁
            (systemRelabel fun _ => 0).map (m.map g ≫ μ) := by
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let T₀ := spectralReading x₀ BG hm
  obtain ⟨hR, hG'⟩ := leftFibrations_chains (X := X) hH
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hc₁ := isColouring_satakeFamily hχ hS.1 hG hR hA
  have hn := isHomLift_labelledModules hS.1 hG g
  have hv := ((representationReading X BG hm).point a.length |>.obj A).obj_total
  obtain ⟨N₀, ⟨E₁⟩⟩ := exists_moduleAction hc₁ (id : Fin (a.length + 1) → Fin (a.length + 1))
    (fun _ : Fin 1 => (0 : Fin (a.length + 1)))
    (V := ((representationReading X BG hm).colour a.length).obj A) hv
    (N := (labelledModules hS.1 hG 1).obj M') (@IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hn)
  obtain ⟨f, ⟨hf, hf'⟩, -⟩ := E.existsUnique_isMap hc₁ E₁ (IsHomLift.id hv) hn
  -- their sheaves
  have hf₁ := hC.keepsLifts.isHomLift hf
  have hj₁ := @IsHomLift.lift_id_inv _ _ _ _ _ _ _ _ j hj
  obtain ⟨K₀, j₀, hj₀⟩ := T₀.exists_iso (T := (mapHo (Φ ≫ pullback.fst _ _)).obj N₀)
    (@IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hf₁)
  obtain ⟨φ, hφ, -⟩ := T₀.existsUnique (φ := j.inv ≫ (mapHo (Φ ≫ pullback.fst _ _)).map f ≫ j₀.hom)
    ((hj₀.comp_left_id hf₁).comp_left_id hj₁)
  replace hφ : j.hom ≫ (T₀.module (a.length + 1)).map φ =
      (mapHo (Φ ≫ pullback.fst _ _)).map f ≫ j₀.hom := by rw [hφ, j.hom_inv_id_assoc]
  have h₀ : E.IsMap E₁ (((representationReading X BG hm).colour a.length).map (𝟙 A))
      ((labelledModules hS.1 hG 1).map g) f := by
    rw [CategoryTheory.Functor.map_id]
    exact hf'
  have h₁ := hC.sameIso_naturality (T := T₀) E (j := e₁.app _) (he₁ _) hj h₀ (j' := e₁.app _)
    (he₁ _) hj₀ (β := m.map g) (e₁.hom.naturality g).symm hφ
  have h₂ : φ ≫ (hC.sameIso (T := T₀) E₁ (j := e₁.app _) (he₁ _) hj₀).inv =
      (hC.sameIso (T := T₀) E (j := e₁.app _) (he₁ _) hj).inv ≫
        _ ◁ (systemRelabel fun _ => 0).map (m.map g) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, h₁, CategoryTheory.Functor.map_id,
      id_tensorHom]
  have b₁ := bijective_crystalValue x₀ hH hL hLS hS.1 hI hc adj hi hΦ hcolim hC hi₀ B (Iso.refl _) y
    hj
  have b₂ := bijective_crystalValue x₀ hH hL hLS hS.1 hI hc adj hi hΦ hcolim hC hi₀ B (Iso.refl _) y
    hj₀
  have hφ' : IsIso ((colourPullback ((splitSystems X BG).atPoint x a.length)).map φ) :=
    isIso_map_of_comp_inv_eq _ h₂
      (isIso_atPoint_map hz hs hs' hg ((systemRestrict hm X BG a.length).obj A))
  have hp := isUniversallyLeftAdjointable_prependPoint hx hx' a.length
  have b₃ := (splitSystems X BG).bijective_beside_comp_of_isIso ((toColours hm _).obj B) hp.1 hp.2 φ
    hφ'
  have b₄ := (hC.crystals _).bijective_comp (spectralCrystals x₀ BG) y (hi₀ _) hj hj₀ hf hφ b₁ b₂ b₃
  refine (congrArg Function.Bijective (funext fun h => ?_)).mp ((h E₁ hj₀).comp b₄)
  refine (congrArg (· ≫ _) ((hC.crystals _).value_comp (spectralCrystals x₀ BG) y (hi₀ _) h.2 hj hj₀
    hφ (h.2.comp_right_id hf) rfl)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  exact (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans (congrArg (_ ◁ ·)
    ((systemRelabel fun _ => 0).map_comp _ _).symm)

/-- **Couniversal maps of sheaves at `x`**: such a map comes from a map `μ` of sheaves with one
label.  After `μ`, the actions of crystals on the values of words with dualisable labels are the
maps of sheaves. -/
theorem exists_couniversalWords (hη : IsClassifyingStack k Hd η)
    (hcc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
      IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
    (hcol : AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S))
    {G : HoHalfTwisted L ⥤ HoHalfTwistedProd L (pointsStack X (Labels.{u} 0))}
    {ε : G ⟶ hoHalfTwistedFst L (pointsStack X (Labels.{u} 0))}
    (hε : ∀ T, IsIso ((colourPullback s).map (m.map (ε.app T))))
    {T : HoHalfTwisted L} {Q} {κ : (colourPullback s).obj (m.obj (G.obj T)) ⟶ Q}
    (hκ : ∀ M, Function.Bijective fun g : M ⟶ T => (colourPullback s).map (m.map (G.map g)) ≫ κ)
    [Category* 𝒱] [MonoidalCategory 𝒱] {V : 𝒱ᵒᵖ ⥤ sheafColours BG}
    (hV : ∀ U, ∃ A, Nonempty (ExactPairing (V.obj U) A)) :
    ∃ (D : _) (μ : m.obj (G.obj T) ⟶ D) (ι : (colourPullback s).obj D ≅ Q),
      (colourPullback s).map μ ≫ ι.hom = κ ∧ ∀ (a : LabelWord x 𝒱)
        {N : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory}
        (E : ModuleAction (indexFunctor (representationFamily.proj X BG))
          (indexFunctor (plainProj (satakeFamily.proj hχ S)))
          (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
          (id : Fin (a.length + 1) → Fin (a.length + 1)) (fun _ : Fin 1 => (0 : Fin (a.length + 1)))
          (((representationReading X BG (isCoCartesianFamily_moduleFamilyProj k)).colour
            a.length).obj (a.colour V)) ((labelledModules hS.1 hG 1).obj (G.obj T)) N)
        {K} {j : (mapHo (Φ ≫ pullback.fst _ _)).obj N ≅ ((spectralReading x₀ BG
          (isCoCartesianFamily_moduleFamilyProj k)).module (a.length + 1)).obj K}
        (hj : (indexFunctor (spectralFamily.proj X BG)).IsHomLift
          (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (a.length + 1))) j.hom)
        {B : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
        (y : CrystalPair (indexFunctor (plainProj (satakeFamily.proj hχ S)))
          (sheafFamily.pullback_proj (representationPoints X BG).hom rfl rfl)
          (mapHo (pullback.fst _ _ ≫ pullback.snd _ S)) (fullCrystal a) 0
            ((mapHo (i ≫ (fibre _ _).ι)).obj (e.obj B))),
        Function.Bijective fun f : {f : y.object ⟶ N //
            (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift
              (actingCrystal a.length (Fin.elim0 : Fin 0 → Fin (a.length + 1))) f} =>
          (hC.crystals _).value (spectralCrystals x₀ BG) y (i := i₀.app (e.obj B)) (hi₀ _) f.2 hj ≫
            (hC.sameIso (T := spectralReading x₀ BG _) E (j := e₁.app _) (he₁ _) hj).inv ≫
              (systemRestrict _ X BG a.length).obj (a.colour V) ◁
                (systemRelabel fun _ => 0).map μ := by
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨γ, hγ⟩ := exists_iso_couniversalValues hH hS hη hLS hΦ hcc hcolim hcol x₀ hi
    (mapHo_comp Φ (pullback.fst _ _)) hC hi₀ he₁
  let r := pullbackColourMap hm (forgetTuple X BG (ULift.{u} (Fin 0))) ⋙
    systemRelabel (hm := hm) (X := X) (W := BG) (Fin.elim0 : Fin 0 → Fin 1)
  have hr : r ⋙ colourPullback s = 𝟭 _ :=
    (congrArg (· ⋙ colourPullback s) (colourPullback_of_comp (tupleChange_forgetTuple X BG
      fun i : ULift.{u} (Fin 0) => (⟨Fin.elim0 i.down⟩ : ULift.{u} (Fin 1))))).trans
        ((colourPullback_of_comp hs).trans (MainEquivalence.colourPullback_of_id rfl))
  obtain ⟨κ', hκ', hμ⟩ := exists_couniversal_restrict (r := r) (ρ := colourPullback s)
    (eqToIso hr) γ hε hκ
  refine ⟨_, m.map (ε.app T) ≫ γ.inv.app T ≫ r.map κ', (eqToIso hr).app Q, hμ,
    fun a N E K j hj B y => ?_⟩
  exact bijective_value_comp_of_isIso hH hL hS hI hLS hc adj hi hΦ hcolim hC x₀ hi₀ he₁ hx hx' hz hs
    hs' (ε.app T) (hε T) y (γ.inv.app T ≫ r.map κ') (fun E _ _ hj => hγ hκ'
      (x := fun j => V.obj (op (wordLabel a j))) (fun _ => hV _) (toSkeleton_wordColour V a) E hj y
        (i' := i₀.app (e.obj B)) (hi₀ _) (l := Fin.elim0)) E hj

end SatakeTheory.MainEquivalence

end
