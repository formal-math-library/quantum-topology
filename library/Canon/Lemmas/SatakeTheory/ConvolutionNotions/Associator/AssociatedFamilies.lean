import Canon.Lemmas.LanglandsSatake.Fibre.AssociatedEquation
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.Associator.Comparisons
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.AssociatedClasses

/-!
# Associated pairings are associated families of the system

The comparisons of external products and of inverse images in the system of smooth spaces are the
only ones with their values on sections.  So pairings over the field that are associated along some
such comparisons have equal composites in the system.  This is the converse of
`LanglandsSatake.isAssociatedPairings_of_classes`.

## Main results

* `LanglandsSatake.AreAssociated.of_comparisons`
* `LanglandsSatake.areAssociated_of_isAssociatedPairings`
-/

noncomputable section

universe w u v t

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  Opposite

open CategoryTheory.Abelian (Ext)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

set_option maxHeartbeats 1600000 in
-- eighteen arguments of two spellings are unified
/-- Families are associated when they are so in another spelling of the categories, with
comparisons that determine those of the system. -/
theorem AreAssociated.of_comparisons {V : Type t} [Category.{v} V] {M : V → Type (u + 1)}
    [∀ P, Category.{u} (M P)] [∀ P, Abelian (M P)] [∀ P, HasExt.{u} (M P)]
    [∀ P, EnoughInjectives (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
    {N : AssociatorSystem E} {P Q R U T W : V} {μPQ : (E.tensor.obj P).obj Q ⟶ U}
    {μUR : (E.tensor.obj U).obj R ⟶ W} {μQR : (E.tensor.obj Q).obj R ⟶ T}
    {μPT : (E.tensor.obj P).obj T ⟶ W}
    {hμ : N.assocV P Q R ≫ E.tmap (𝟙 P) μQR ≫ μPT = E.tmap μPQ (𝟙 R) ≫ μUR}
    {MP : M P} {MQ : M Q} {MR : M R} {MU : M U} {MT : M T} {MW MW' : M W}
    {x : ∀ i, Abelian.Ext ((Φ.pull μPQ).obj MU) (((E.ext P Q).obj MP).obj MQ) i}
    {y : ∀ i, Abelian.Ext ((Φ.pull μUR).obj MW) (((E.ext U R).obj MU).obj MR) i}
    {x' : ∀ i, Abelian.Ext ((Φ.pull μQR).obj MT) (((E.ext Q R).obj MQ).obj MR) i}
    {y' : ∀ i, Abelian.Ext ((Φ.pull μPT).obj MW') (((E.ext P T).obj MP).obj MT) i}
    {α : MW ⟶ MW'}
    {C₁' C₂' C₃' C₄' C₅' C₆' B' W' : Type (u + 1)} {c₁' : Category.{u} C₁'}
    {c₂' : Category.{u} C₂'} {c₃' : Category.{u} C₃'} {c₄' : Category.{u} C₄'}
    {c₅' : Category.{u} C₅'} {c₆' : Category.{u} C₆'} {b' : Category.{u} B'} {w' : Category.{u} W'}
    {a₁' : Abelian C₁'} {a₂' : Abelian C₂'} {a₃' : Abelian C₃'} {a₄' : Abelian C₄'}
    {a₅' : Abelian C₅'} {a₆' : Abelian C₆'} {e₁' : HasExt.{u} C₁'} {e₂' : HasExt.{u} C₂'}
    {e₃' : HasExt.{u} C₃'} {e₄' : HasExt.{u} C₄'} {e₅' : HasExt.{u} C₅'} {e₆' : HasExt.{u} C₆'}
    {E' : C₁' ⥤ B' ⥤ C₅'} {m' : B'} {F' : C₃' ⥤ C₆'} {G' : C₂' ⥤ C₅'} {H' : C₄' ⥤ C₆'}
    {T' : C₆' ⥤ C₅'} {Q' : W' ⥤ C₅'}
    {M₁' N₁' : C₁'} {M₂' N₂' : C₂'} {M₃' N₃' : C₃'} {M₄' N₄' : C₄'} {S' S₁' : W'} {S₂' : C₆'}
    {α' : S' ⟶ S₁'}
    {p₁ : ((Φ.pull (E.tmap μPQ (𝟙 R))).obj (((E.ext U R).obj MU).obj MR) ⟶
      ((E.ext _ R).obj ((Φ.pull μPQ).obj MU)).obj MR) → Prop}
    {p₂ : ((Φ.pull (E.tmap (𝟙 P) μQR)).obj (((E.ext P T).obj MP).obj MT) ⟶
      ((E.ext P _).obj MP).obj ((Φ.pull μQR).obj MT)) → Prop}
    {p₃ : ((Φ.pull (E.tmap μPQ (𝟙 R) ≫ μUR)).obj MW ⟶
      (Φ.pull (E.tmap μPQ (𝟙 R))).obj ((Φ.pull μUR).obj MW)) → Prop}
    {p₄ : ((Φ.pull (E.tmap (𝟙 P) μQR ≫ μPT)).obj MW' ⟶
      (Φ.pull (E.tmap (𝟙 P) μQR)).obj ((Φ.pull μPT).obj MW')) → Prop}
    {p₅ : ((Φ.pull (E.tmap μPQ (𝟙 R) ≫ μUR)).obj MW' ⟶
      (Φ.pull (N.assocV P Q R)).obj ((Φ.pull (E.tmap (𝟙 P) μQR ≫ μPT)).obj MW')) → Prop}
    {p₆ : ((Φ.pull (N.assocV P Q R)).obj (((E.ext P _).obj MP).obj (((E.ext Q R).obj MQ).obj MR)) ⟶
      ((E.ext _ R).obj (((E.ext P Q).obj MP).obj MQ)).obj MR) → Prop}
    {p₁' : (G'.obj N₂' ⟶ (E'.obj M₁').obj m') → Prop} {p₂' : (H'.obj N₄' ⟶ F'.obj M₃') → Prop}
    {p₃' : (Q'.obj S' ⟶ G'.obj M₂') → Prop} {p₄' : (S₂' ⟶ H'.obj M₄') → Prop}
    {p₅' : (Q'.obj S₁' ⟶ T'.obj S₂') → Prop}
    {p₆' : (T'.obj (F'.obj N₃') ⟶ (E'.obj N₁').obj m') → Prop}
    (u₁ : ∀ θ, p₁ θ → θ = (E.thetaLeft μPQ MR).app MU)
    (u₂ : ∀ θ, p₂ θ → θ = (E.thetaRight μQR MP).app MT)
    (u₃ : ∀ γ, p₃ γ → γ = (Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app MW)
    (u₄ : ∀ γ, p₄ γ → γ = (Φ.compMap (E.tmap (𝟙 P) μQR) μPT _ rfl).app MW')
    (u₅ : ∀ γ, p₅ γ → γ = (Φ.compMap (N.assocV P Q R) (E.tmap (𝟙 P) μQR ≫ μPT) _ hμ).app MW')
    (u₆ : ∀ a, p₆ a → a = N.assocM MP MQ MR)
    (hc : CompositeData.mk a₁' a₂' a₃' a₄' a₅' a₆' E' m' F' G' H' T' Q' α' p₁' p₂' p₃' p₄' p₅' p₆' =
      CompositeData.mk inferInstance inferInstance inferInstance inferInstance inferInstance
        inferInstance (E.ext _ R) MR ((E.ext P _).obj MP) (Φ.pull (E.tmap μPQ (𝟙 R)))
        (Φ.pull (E.tmap (𝟙 P) μQR)) (Φ.pull (N.assocV P Q R)) (Φ.pull (E.tmap μPQ (𝟙 R) ≫ μUR)) α
        p₁ p₂ p₃ p₄ p₅ p₆)
    (h₁ : AbelianEnds.mk a₁' M₁' N₁' =
      AbelianEnds.mk inferInstance ((Φ.pull μPQ).obj MU) (((E.ext P Q).obj MP).obj MQ))
    (h₂ : AbelianEnds.mk a₂' M₂' N₂' =
      AbelianEnds.mk inferInstance ((Φ.pull μUR).obj MW) (((E.ext U R).obj MU).obj MR))
    (h₃ : AbelianEnds.mk a₃' M₃' N₃' =
      AbelianEnds.mk inferInstance ((Φ.pull μQR).obj MT) (((E.ext Q R).obj MQ).obj MR))
    (h₄ : AbelianEnds.mk a₄' M₄' N₄' =
      AbelianEnds.mk inferInstance ((Φ.pull μPT).obj MW') (((E.ext P T).obj MP).obj MT))
    {x₀ : ∀ i, Ext M₁' N₁' i} {y₀ : ∀ i, Ext M₂' N₂' i} {x₁ : ∀ i, Ext M₃' N₃' i}
    {y₁ : ∀ i, Ext M₄' N₄' i}
    (hx : carryClasses h₁ x₀ = x) (hy : carryClasses h₂ y₀ = y)
    (hx' : carryClasses h₃ x₁ = x') (hy' : carryClasses h₄ y₁ = y')
    [(E'.flip.obj m').Additive] [F'.Additive] [G'.Additive] [H'.Additive] [T'.Additive]
    (h : ∃ (_ : PreservesFiniteLimits (E'.flip.obj m'))
      (_ : PreservesFiniteColimits (E'.flip.obj m'))
      (_ : PreservesFiniteLimits F') (_ : PreservesFiniteColimits F')
      (_ : PreservesFiniteLimits G') (_ : PreservesFiniteColimits G')
      (_ : PreservesFiniteLimits H') (_ : PreservesFiniteColimits H')
      (_ : PreservesFiniteLimits T') (_ : PreservesFiniteColimits T')
      (θ : G'.obj N₂' ⟶ (E'.flip.obj m').obj M₁') (θ' : H'.obj N₄' ⟶ F'.obj M₃')
      (γ : Q'.obj S' ⟶ G'.obj M₂') (γ' : S₂' ⟶ H'.obj M₄') (γT : Q'.obj S₁' ⟶ T'.obj S₂')
      (a : T'.obj (F'.obj N₃') ⟶ (E'.flip.obj m').obj N₁'),
      p₁' θ ∧ p₂' θ' ∧ p₃' γ ∧ p₄' γ' ∧ p₅' γT ∧ p₆' a ∧
        gradedComp (gradedPre γ (gradedPost (LanglandsSatake.gradedMap G' y₀) θ))
            (LanglandsSatake.gradedMap (E'.flip.obj m') x₀) =
          gradedPre (Q'.map α' ≫ γT) (gradedPost (LanglandsSatake.gradedMap T'
            (gradedComp (gradedPre γ' (gradedPost (LanglandsSatake.gradedMap H' y₁) θ'))
              (LanglandsSatake.gradedMap F' x₁))) a)) :
    AreAssociated N μPQ μUR μQR μPT hμ x y x' y' α := by
  subst hx hy hx' hy'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hθ, hθ', hγ, hγ', hγT, ha, heq⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, θ, θ', γ, γ', γT, a, hθ, hθ', hγ, hγ', hγT, ha, h⟩ :=
    exists_comparisons_carryClasses hc h₁ h₂ h₃ h₄ x₀ y₀ x₁ y₁ hθ hθ' hγ hγ' hγT ha heq
  obtain rfl := u₁ _ hθ
  obtain rfl := u₂ _ hθ'
  obtain rfl := u₃ _ hγ
  obtain rfl := u₄ _ hγ'
  obtain rfl := u₅ _ hγT
  obtain rfl := u₆ _ ha
  exact h

attribute [local instance] SheafOfModules.hasExt

attribute [local instance 10000] hasExt_modules hasSheafify_smooth wEqualsLocallyBijective_smooth

variable {k : Type u} [Field k] [CharZero k]

section Comparisons

attribute [local instance] smooth_prod

variable {P U Q W R : SmoothSpace k}

/-- The comparison of the system along `μ × 1` is the one taking `m ⊠ n` to `(1 ⊗ m) ⊠ n`. -/
theorem eq_thetaLeft_app (f : P ⟶ U) (A : U.Modules) (B : Q.Modules)
    {θ : ((smoothPullbackSystem k).pull ((smoothExternalSystem k).tmap f (𝟙 Q))).obj
      ((((smoothExternalSystem k).ext U Q).obj A).obj B) ⟶
        (((smoothExternalSystem k).ext P Q).obj (((smoothPullbackSystem k).pull f).obj A)).obj B}
    (h : IsPairingPullback ((smoothExternalSystem k).tmap f (𝟙 Q)).map
      (externalPairing U.toOver Q.toOver A B)
      (externalPairing P.toOver Q.toOver (((smoothPullbackSystem k).pull f).obj A) B)
      (fun _ => transferUnitOn f.map A le_rfl)
      (fun O => restrictDSection B
        (le_of_eq rfl : (𝟙 Q.toOver : Q.toOver ⟶ Q.toOver).left ⁻¹ᵁ O ≤ O)) θ) :
    θ = ((smoothExternalSystem k).thetaLeft f B).app A := by
  refine IsPairingPullback.eq ?_ ?_ (isGeneratedBy_externalPairing U.toOver Q.toOver A B) h ?_
  · rw [smoothExternalSystem_tmap_map]
    exact (prod.map_fst _ _).symm
  · rw [smoothExternalSystem_tmap_map]
    exact (prod.map_snd _ _).symm
  · have e : (fun O : Q.toOver.left.Opens => restrictDSection B
        (le_of_eq rfl : (𝟙 Q.toOver : Q.toOver ⟶ Q.toOver).left ⁻¹ᵁ O ≤ O)) =
        fun _ => AddMonoidHom.id _ :=
      funext fun O => AddMonoidHom.ext fun n => restrictDSection_self _ _ _
    rw [e]
    exact isPairingPullback_thetaLeft f A B

/-- The comparison of the system along `1 × μ` is the one taking `m ⊠ n` to `m ⊠ (1 ⊗ n)`. -/
theorem eq_thetaRight_app (f : P ⟶ U) (A : Q.Modules) (B : U.Modules)
    {θ : ((smoothPullbackSystem k).pull ((smoothExternalSystem k).tmap (𝟙 Q) f)).obj
      ((((smoothExternalSystem k).ext Q U).obj A).obj B) ⟶
        (((smoothExternalSystem k).ext Q P).obj A).obj (((smoothPullbackSystem k).pull f).obj B)}
    (h : IsPairingPullback ((smoothExternalSystem k).tmap (𝟙 Q) f).map
      (externalPairing Q.toOver U.toOver A B)
      (externalPairing Q.toOver P.toOver A (((smoothPullbackSystem k).pull f).obj B))
      (fun O => restrictDSection A
        (le_of_eq rfl : (𝟙 Q.toOver : Q.toOver ⟶ Q.toOver).left ⁻¹ᵁ O ≤ O))
      (fun _ => transferUnitOn f.map B le_rfl) θ) :
    θ = ((smoothExternalSystem k).thetaRight f A).app B := by
  refine IsPairingPullback.eq ?_ ?_ (isGeneratedBy_externalPairing Q.toOver U.toOver A B) h ?_
  · rw [smoothExternalSystem_tmap_map]
    exact (prod.map_fst _ _).symm
  · rw [smoothExternalSystem_tmap_map]
    exact (prod.map_snd _ _).symm
  · have e : (fun O : Q.toOver.left.Opens => restrictDSection A
        (le_of_eq rfl : (𝟙 Q.toOver : Q.toOver ⟶ Q.toOver).left ⁻¹ᵁ O ≤ O)) =
        fun _ => AddMonoidHom.id _ :=
      funext fun O => AddMonoidHom.ext fun n => restrictDSection_self _ _ _
    rw [e]
    exact isPairingPullback_thetaRight f A B

/-- The comparison of the system for a composite is the one fixing sections. -/
theorem eq_compMap_app (f : P ⟶ Q) (g : Q ⟶ U) {h : P ⟶ U} (hfg : f ≫ g = h) (A : U.Modules)
    {γ : ((smoothPullbackSystem k).pull h).obj A ⟶
      ((smoothPullbackSystem k).pull f).obj (((smoothPullbackSystem k).pull g).obj A)}
    (hγ : IsPullbackComposition (congrArg SmoothSpace.Hom.map hfg) A γ) :
    γ = ((smoothPullbackSystem k).compMap f g h hfg).app A :=
  IsPullbackComposition.eq hγ (isPullbackComposition_compMap k f g hfg A)

/-- The comparison of the two bracketings is the one taking `m ⊠ (n ⊠ l)` to `(m ⊠ n) ⊠ l`. -/
theorem eq_assocM (A : P.Modules) (B : Q.Modules) (C : R.Modules)
    {a : ((smoothPullbackSystem k).pull ((smoothAssociatorSystem k).assocV P Q R)).obj
      ((((smoothExternalSystem k).ext P _).obj A).obj
        ((((smoothExternalSystem k).ext Q R).obj B).obj C)) ⟶
      (((smoothExternalSystem k).ext _ R).obj
        ((((smoothExternalSystem k).ext P Q).obj A).obj B)).obj C}
    (h : IsPairingAssociator ((smoothAssociatorSystem k).assocV P Q R).map
      (externalPairing P.toOver Q.toOver A B)
      (externalPairing (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj P).obj Q)) R.toOver
        ((((smoothExternalSystem k).ext P Q).obj A).obj B) C)
      (externalPairing Q.toOver R.toOver B C)
      (externalPairing P.toOver
        (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj Q).obj R)) A
        ((((smoothExternalSystem k).ext Q R).obj B).obj C)) a) :
    a = (smoothAssociatorSystem k).assocM A B C := by
  refine IsPairingAssociator.eq ?_ ?_ ?_ (isGeneratedBy_externalPairing P.toOver
    (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj Q).obj R)) A _)
    (isGeneratedBy_externalPairing Q.toOver R.toOver B C) h (isPairingAssociator_assocM A B C)
  · rw [smoothAssociatorSystem_assocV]
    exact (prod.lift_fst _ _).symm
  · rw [smoothAssociatorSystem_assocV]
    exact ((prod.lift_snd_assoc _ _ _).trans (prod.lift_fst _ _)).symm
  · rw [smoothAssociatorSystem_assocV]
    exact ((prod.lift_snd_assoc _ _ _).trans (prod.lift_snd _ _)).symm

end Comparisons

set_option maxHeartbeats 1600000 in
-- the two spellings of the modules are unified
/-- **Associated pairings are associated families of the system.** -/
theorem areAssociated_of_isAssociatedPairings {P Q R U V W : SmoothSpace k}
    {p q r u v w : Over (Spec (CommRingCat.of k))}
    [Smooth p.hom] [Smooth q.hom] [Smooth r.hom] [Smooth u.hom] [Smooth v.hom]
    [Smooth (p ⨯ q).hom] [Smooth (q ⨯ r).hom]
    {μPQ : ((smoothExternalSystem k).tensor.obj P).obj Q ⟶ U}
    {μUR : ((smoothExternalSystem k).tensor.obj U).obj R ⟶ W}
    {μQR : ((smoothExternalSystem k).tensor.obj Q).obj R ⟶ V}
    {μPV : ((smoothExternalSystem k).tensor.obj P).obj V ⟶ W}
    (hμ : (smoothAssociatorSystem k).assocV P Q R ≫
        (smoothExternalSystem k).tmap (𝟙 P) μQR ≫ μPV =
      (smoothExternalSystem k).tmap μPQ (𝟙 R) ≫ μUR)
    {m₁ : p ⨯ q ⟶ u} {m₂ : u ⨯ r ⟶ w} {m₃ : q ⨯ r ⟶ v} {m₄ : p ⨯ v ⟶ w}
    {hm : (prod.associator p q r).hom ≫ prod.map (𝟙 p) m₃ ≫ m₄ = prod.map m₁ (𝟙 r) ≫ m₂}
    {MP : P.Modules} {MQ : Q.Modules} {MR : R.Modules} {MU : U.Modules} {MV : V.Modules}
    {MW MW' : W.Modules} {NP : SheafOfModules.{u} (differentialOperatorSheaf p)}
    {NQ : SheafOfModules.{u} (differentialOperatorSheaf q)}
    {NR : SheafOfModules.{u} (differentialOperatorSheaf r)}
    {NU : SheafOfModules.{u} (differentialOperatorSheaf u)}
    {NV : SheafOfModules.{u} (differentialOperatorSheaf v)}
    {NW NW' : SheafOfModules.{u} (differentialOperatorSheaf w)}
    {x₀ : ∀ i, Ext (((smoothPullbackSystem k).pull μPQ).obj MU)
      ((((smoothExternalSystem k).ext P Q).obj MP).obj MQ) i}
    {y₀ : ∀ i, Ext (((smoothPullbackSystem k).pull μUR).obj MW)
      ((((smoothExternalSystem k).ext U R).obj MU).obj MR) i}
    {x₁ : ∀ i, Ext (((smoothPullbackSystem k).pull μQR).obj MV)
      ((((smoothExternalSystem k).ext Q R).obj MQ).obj MR) i}
    {y₁ : ∀ i, Ext (((smoothPullbackSystem k).pull μPV).obj MW')
      ((((smoothExternalSystem k).ext P V).obj MP).obj MV) i}
    {α₀ : MW ⟶ MW'}
    {x : ∀ i, Ext ((modulePullback m₁).obj NU) (((externalProduct p q).obj NP).obj NQ) i}
    {y : ∀ i, Ext ((modulePullback m₂).obj NW) (((externalProduct u r).obj NU).obj NR) i}
    {x' : ∀ i, Ext ((modulePullback m₃).obj NV) (((externalProduct q r).obj NQ).obj NR) i}
    {y' : ∀ i, Ext ((modulePullback m₄).obj NW') (((externalProduct p v).obj NP).obj NV) i}
    {α : NW ⟶ NW'} (hx : HEq x₀ x) (hy : HEq y₀ y) (hx' : HEq x₁ x') (hy' : HEq y₁ y')
    (hα : HEq α₀ α)
    (h : IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) m₁ m₂ m₃ m₄ hm x y x'
      y' α)
    (hP : P.toOver = p := by rfl) (hQ : Q.toOver = q := by rfl) (hR : R.toOver = r := by rfl)
    (hU : U.toOver = u := by rfl) (hV : V.toOver = v := by rfl) (hW : W.toOver = w := by rfl)
    (h₁ : HEq μPQ.map m₁ := by rfl) (h₂ : HEq μUR.map m₂ := by rfl)
    (h₃ : HEq μQR.map m₃ := by rfl) (h₄ : HEq μPV.map m₄ := by rfl)
    (eP : HEq MP NP := by rfl) (eQ : HEq MQ NQ := by rfl) (eR : HEq MR NR := by rfl)
    (eU : HEq MU NU := by rfl) (eV : HEq MV NV := by rfl) (eW : HEq MW NW := by rfl)
    (eW' : HEq MW' NW' := by rfl) :
    AreAssociated (smoothAssociatorSystem k) μPQ μUR μQR μPV hμ x₀ y₀ x₁ y₁ α₀ := by
  subst hP hQ hR hU hV hW eP eQ eR eU eV eW eW' hα
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq h₄
  have key := hasComparisons_of_isAssociatedPairings
    (PQ := (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj P).obj Q)))
    (QR := (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj Q).obj R)))
    (p₁ := prod.fst) (q₁ := prod.snd) (p₂ := prod.fst) (q₂ := prod.snd) (m := μPQ.map)
    (n := μQR.map) (g := ((smoothExternalSystem k).tmap μPQ (𝟙 R)).map)
    (g' := ((smoothExternalSystem k).tmap (𝟙 P) μQR).map)
    (t := ((smoothAssociatorSystem k).assocV P Q R).map) rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    HEq.rfl HEq.rfl (heq_of_eq (smoothExternalSystem_tmap_map _ _))
    (heq_of_eq (smoothExternalSystem_tmap_map _ _))
    (heq_of_eq (smoothAssociatorSystem_assocV _ _ _)) (hgt := congrArg SmoothSpace.Hom.map hμ)
    (X₁ := ((smoothPullbackSystem k).pull μPQ).obj MU)
    (X₂ := (((smoothExternalSystem k).ext P Q).obj MP).obj MQ)
    (X₃ := ((smoothPullbackSystem k).pull μQR).obj MV)
    (X₄ := (((smoothExternalSystem k).ext Q R).obj MQ).obj MR) HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (u₁ := fun _ => transferUnitOn μPQ.map MU le_rfl)
    (u₃ := fun _ => transferUnitOn μQR.map MV le_rfl)
    (φ₂ := externalPairing P.toOver Q.toOver MP MQ) (φ₄ := externalPairing Q.toOver R.toOver MQ MR)
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    ((carryClasses_heq (by rfl) x₀).trans hx) ((carryClasses_heq (by rfl) x₁).trans hx') h
  refine AreAssociated.of_comparisons
    (E' := externalProduct (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj P).obj Q))
      R.toOver) (m' := MR)
    (F' := (externalProduct P.toOver
      (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj Q).obj R))).obj MP)
    (G' := modulePullback
      (X := SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj P).obj Q) ⨯ R.toOver)
      (Y := U.toOver ⨯ R.toOver) ((smoothExternalSystem k).tmap μPQ (𝟙 R)).map)
    (H' := modulePullback
      (X := P.toOver ⨯ SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj Q).obj R))
      (Y := P.toOver ⨯ V.toOver) ((smoothExternalSystem k).tmap (𝟙 P) μQR).map)
    (T' := modulePullback
      (X := SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj P).obj Q) ⨯ R.toOver)
      (Y := P.toOver ⨯ SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj Q).obj R))
      ((smoothAssociatorSystem k).assocV P Q R).map)
    (Q' := modulePullback
      (X := SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj P).obj Q) ⨯ R.toOver)
      (Y := W.toOver) (((smoothExternalSystem k).tmap μPQ (𝟙 R)).map ≫ μUR.map))
    (M₁' := ((smoothPullbackSystem k).pull μPQ).obj MU)
    (N₁' := (((smoothExternalSystem k).ext P Q).obj MP).obj MQ)
    (M₂' := (modulePullback μUR.map).obj MW)
    (N₂' := ((externalProduct U.toOver R.toOver).obj MU).obj MR)
    (M₃' := ((smoothPullbackSystem k).pull μQR).obj MV)
    (N₃' := (((smoothExternalSystem k).ext Q R).obj MQ).obj MR)
    (M₄' := (modulePullback μPV.map).obj MW')
    (N₄' := ((externalProduct P.toOver V.toOver).obj MP).obj MV)
    (p₁ := IsPairingPullback ((smoothExternalSystem k).tmap μPQ (𝟙 R)).map
      (externalPairing U.toOver R.toOver MU MR)
      (externalPairing (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj P).obj Q))
        R.toOver (((smoothPullbackSystem k).pull μPQ).obj MU) MR)
      (fun _ => transferUnitOn μPQ.map MU le_rfl)
      (fun O => restrictDSection MR
        (le_of_eq rfl : (𝟙 R.toOver : R.toOver ⟶ R.toOver).left ⁻¹ᵁ O ≤ O)))
    (p₂ := IsPairingPullback ((smoothExternalSystem k).tmap (𝟙 P) μQR).map
      (externalPairing P.toOver V.toOver MP MV)
      (externalPairing P.toOver
        (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj Q).obj R)) MP
        (((smoothPullbackSystem k).pull μQR).obj MV))
      (fun O => restrictDSection MP
        (le_of_eq rfl : (𝟙 P.toOver : P.toOver ⟶ P.toOver).left ⁻¹ᵁ O ≤ O))
      (fun _ => transferUnitOn μQR.map MV le_rfl))
    (p₃ := IsPullbackComposition rfl MW) (p₄ := IsPullbackComposition rfl MW')
    (p₅ := IsPullbackComposition (congrArg SmoothSpace.Hom.map hμ) MW')
    (p₆ := IsPairingAssociator ((smoothAssociatorSystem k).assocV P Q R).map
      (externalPairing P.toOver Q.toOver MP MQ)
      (externalPairing (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj P).obj Q)) R.toOver
        ((((smoothExternalSystem k).ext P Q).obj MP).obj MQ) MR)
      (externalPairing Q.toOver R.toOver MQ MR)
      (externalPairing P.toOver
        (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj Q).obj R)) MP
        ((((smoothExternalSystem k).ext Q R).obj MQ).obj MR)))
    (e₅' := SheafOfModules.hasExt _) (e₆' := SheafOfModules.hasExt _) (α' := α₀)
    (x₀ := _) (y₀ := y) (x₁ := _) (y₁ := y')
    (fun _ h => eq_thetaLeft_app μPQ MU MR h) (fun _ h => eq_thetaRight_app μQR MP MV h)
    (fun _ h => eq_compMap_app ((smoothExternalSystem k).tmap μPQ (𝟙 R)) μUR rfl MW h)
    (fun _ h => eq_compMap_app ((smoothExternalSystem k).tmap (𝟙 P) μQR) μPV rfl MW' h)
    (fun _ h => eq_compMap_app _ _ hμ MW' h) (fun _ h => eq_assocM MP MQ MR h)
    ?hc ?h₁ ?h₂ ?h₃ ?h₄ ?hx ?hy ?hx' ?hy' key
  case hc => rfl
  case h₁ => rfl
  case h₂ => rfl
  case h₃ => rfl
  case h₄ => rfl
  case hx => exact carryClasses_eq_of_heq (carryClasses_heq _ x₀) _
  case hy => exact carryClasses_eq_of_heq hy.symm _
  case hx' => exact carryClasses_eq_of_heq (carryClasses_heq _ x₁) _
  case hy' => exact carryClasses_eq_of_heq hy'.symm _

end SatakePackage.LanglandsSatake

end
