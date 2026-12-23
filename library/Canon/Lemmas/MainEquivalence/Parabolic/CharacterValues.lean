import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.FirstOrder.ChartDerivation
import Canon.Lemmas.MainEquivalence.Parabolic.LeviModification
import Canon.Lemmas.SatakeTheory.Tori.Modification.DiscOrder

/-!
# Values of characters at modifications

A character of the group turns a modification of torsors along points of a curve into one of lines.
If sections of the two torsors over an algebra over the disc are given, the character of the element
by which they differ off the points is, up to units, the function by which generators of the two
lines differ.

## Main results

* `MainEquivalence.coordinate_eq_of_smul_eq`: the case of the multiplicative group.
* `MainEquivalence.exists_mul_eq_pointHom`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  AlgebraicGeometry.SchemeTorsor HopfAlgebra LanglandsSpectral ClassicalLanglands LanglandsStatement
  LanglandsTheory.BunPicard SatakeTheory.Tori PositiveGradedBialgebra
open AlgebraicGeometry.Scheme.Modules
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace MainEquivalence

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Lines

variable {k : Type u} [Field k] {Y U T T' : Over (Spec (CommRingCat.of k))} {j : U ⟶ Y}
  {P Q : SchemeTorsor (multiplicativeGroup k) Y} {N : SchemeTorsor (multiplicativeGroup k) U}

/-- **Sections of two torsors of the multiplicative group** with one restriction differ by the
function by which the generators of the lines do. -/
theorem coordinate_eq_of_smul_eq (m : MapOver j N P) (m' : MapOver j N Q) {f : T ⟶ Y}
    {p : T ⟶ P.tot} (hp : p ≫ P.proj = f) {q : T ⟶ Q.tot} (hq : q ≫ Q.proj = f) (i : T' ⟶ T)
    {n : T' ⟶ N.tot} (hn : n ≫ m.hom = i ≫ p) {g : T' ⟶ multiplicativeGroup k}
    (hg : (lift n g ≫ N.act) ≫ m'.hom = i ≫ q) {V : Y.left.Opens} (hV : ⊤ ≤ f.left ⁻¹ᵁ V)
    {l : Γ(P.characterLine, V)} {s : Γ(Q.characterLine, V)} {a c : Γ(Y.left, V)}
    (h : pushApp j.left (bundleComparison m (FDComod.character k (1 : ℤ))) V (a • l) =
      pushApp j.left (bundleComparison m' (FDComod.character k (1 : ℤ))) V (c • s)) :
    i.left.appTop (f.left.appLE V ⊤ hV a * lineValue p (by rwa [hp]) l) =
      i.left.appTop (f.left.appLE V ⊤ hV c * lineValue q (by rwa [hq]) s) *
        MultiplicativePoint.coordinate g := by
  have h₁ : ⊤ ≤ (n ≫ N.proj).left ⁻¹ᵁ j.left ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, ← comp_mapOver_proj, hn, Category.assoc, hp]
    exact fun x _ => hV trivial
  have h₂ : ⊤ ≤ ((lift n g ≫ N.act) ≫ N.proj).left ⁻¹ᵁ j.left ⁻¹ᵁ V := by
    rwa [act_comp_proj_left]
  have h₃ : ⊤ ≤ ((i ≫ p) ≫ P.proj).left ⁻¹ᵁ V := fun x _ => by
    rw [Category.assoc, hp]
    exact hV trivial
  have h₄ : ⊤ ≤ ((i ≫ q) ≫ Q.proj).left ⁻¹ᵁ V := fun x _ => by
    rw [Category.assoc, hq]
    exact hV trivial
  rw [← lineValue_comp_smul hp i hV _ l h₃, ← lineValue_comp_smul hq i hV _ s h₄]
  refine (lineValue_congr hn.symm h₃ _).trans ((lineValue_comp_mapOver m n h₁ _ _).trans ?_)
  refine (congrArg (lineValue n h₁) h).trans ((lineValue_act n g h₁ h₂ _).symm.trans ?_)
  refine congrArg₂ (· * ·) ?_ ?_
  · exact (lineValue_comp_mapOver m' _ h₂ (hg ▸ h₄) _).symm.trans (lineValue_congr hg _ _)
  · exact ConcreteCategory.congr_hom (T'.left.presheaf.map_id _) _

end Lines

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

section Comparison

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y Y' : Over (Spec (CommRingCat.of k))} {P : SchemeTorsor (hopfGroup k H) Y}
  {Q : SchemeTorsor (hopfGroup k H) Y'} {f : Y' ⟶ Y}

/-- The map of the lines along a character that is given by a map of torsors. -/
def lineComparison (χ : AddMonoidAlgebra k ℤ →ₐc[k] H) (m : MapOver f Q P) :
    (characterTorsor χ P).characterLine ⟶
      (Scheme.Modules.pushforward f.left).obj (characterTorsor χ Q).characterLine :=
  haveI : IsAffineHom (hopfGroup k (AddMonoidAlgebra k ℤ)).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  haveI := HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec χ
  bundleComparison (inducedMapOver (algHomEquivSpec (χ : AddMonoidAlgebra k ℤ →ₐ[k] H)) m)
    (FDComod.character k (1 : ℤ))

/-- The map of lines takes generators to generators. -/
theorem isGenerator_lineComparison (χ : AddMonoidAlgebra k ℤ →ₐc[k] H) (m : MapOver f Q P)
    {V : Y.left.Opens} {l : Γ((characterTorsor χ P).characterLine, V)}
    (hl : IsGenerator (characterTorsor χ P).characterLine l) :
    IsGenerator (characterTorsor χ Q).characterLine (pushApp f.left (lineComparison χ m) V l) :=
  isGenerator_bundleComparison _ hl

end Comparison

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {A : Type u} [CommRing A] [Algebra k A]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)} {f : R →ₐ[k] A}
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {N : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  {off : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N}

variable (x P f) in
/-- The restriction of the inverse image of a torsor off the points. -/
def restrictPullback : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f))
    (P.pullback (X ◁ algHomEquivSpec f)) :=
  (MapOver.ofPullback P (X ◁ algHomEquivSpec f)).lift (.ofPullback P (offToBase x f)) _ rfl

/-- **The value of a character** at the element by which sections of the two torsors differ. -/
theorem exists_mul_eq_pointHom (χ : AddMonoidAlgebra k ℤ →ₐc[k] H)
    {e : AffineRestriction N (discι (paramTuple x f))} {φ} (hφ : IsAffineModel off e φ)
    {B C : Type u} [CommRing B] [Algebra k B] [Algebra (discRing (paramTuple x f)) B]
    [IsScalarTower k (discRing (paramTuple x f)) B] [CommRing C] [Algebra k C] {j : B →ₐ[k] C}
    {u : (discTorsor x P f).A →ₐ[discRing (paramTuple x f)] B}
    {v : e.torsor.A →ₐ[discRing (paramTuple x f)] B}
    {y y' : (puncturedTorsor x P f).A →ₐ[k] C}
    (hu : y.comp (discToPunctured x P f).toAlgHom = j.comp (u.restrictScalars k))
    (hv : y'.comp φ.toAlgHom = j.comp (v.restrictScalars k)) {m : Points k H C}
    (hm : (puncturedTorsor x P f).act y m = y')
    {V : (X ⊗ (Spec (.of A)).asOver (Spec (.of k))).left.Opens}
    (hV : ⊤ ≤ (algHomEquivSpec (IsScalarTower.toAlgHom k (discRing (paramTuple x f)) B) ≫
      discι (paramTuple x f)).left ⁻¹ᵁ V)
    {l : Γ((characterTorsor χ (P.pullback (X ◁ algHomEquivSpec f))).characterLine, V)}
    (hl : IsGenerator (characterTorsor χ (P.pullback (X ◁ algHomEquivSpec f))).characterLine l)
    {s : Γ((characterTorsor χ N).characterLine, V)}
    (hs : IsGenerator (characterTorsor χ N).characterLine s)
    {a c : Γ((X ⊗ (Spec (.of A)).asOver (Spec (.of k))).left, V)}
    (h : pushApp _ (lineComparison χ (restrictPullback x f P)) V (a • l) =
      pushApp _ (lineComparison χ off) V (c • s)) :
    ∃ α β : Bˣ, j ((Scheme.ΓSpecIso (.of B)).hom ((algHomEquivSpec (IsScalarTower.toAlgHom k
        (discRing (paramTuple x f)) B) ≫ discι (paramTuple x f)).left.appLE V ⊤ hV a) * α) =
      j ((Scheme.ΓSpecIso (.of B)).hom ((algHomEquivSpec (IsScalarTower.toAlgHom k
        (discRing (paramTuple x f)) B) ≫ discι (paramTuple x f)).left.appLE V ⊤ hV c) * β) *
          pointHom m (χ (AddMonoidAlgebra.single 1 1)) := by
  have : IsAffineHom (hopfGroup k (AddMonoidAlgebra k ℤ)).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  have := HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec χ
  let π := algHomEquivSpec (χ : AddMonoidAlgebra k ℤ →ₐ[k] H)
  let D := discRing (paramTuple x f)
  let g := X ◁ algHomEquivSpec f
  let b := IsScalarTower.toAlgHom k D B
  let T := algHomEquivSpec b ≫ discι (paramTuple x f)
  have ha₀ : (restrictPullback x f P).hom ≫ P.pullbackFst g = P.pullbackFst (offToBase x f) :=
    MapOver.lift_hom_fst (.ofPullback P g) (.ofPullback P (offToBase x f)) _ rfl
  have hT : (algHomEquivSpec (u.restrictScalars k) ≫ (discRestriction x P f).point) ≫ P.proj =
      T ≫ g := by
    rw [Category.assoc, AffineRestriction.point_proj, ← algHomEquivSpec_comp_assoc,
      show (u.restrictScalars k).comp (IsScalarTower.toAlgHom k D _) = b from
        AlgHom.ext fun s ↦ u.commutes s]
    exact (Category.assoc _ _ _).symm
  let p := (P.isPullback_pullbackFst g).lift _ T hT
  have hp : p ≫ P.pullbackFst g =
      algHomEquivSpec (u.restrictScalars k) ≫ (discRestriction x P f).point :=
    IsPullback.lift_fst ..
  have hp' : p ≫ (P.pullback g).proj = T := IsPullback.lift_snd ..
  let q₁ := algHomEquivSpec (v.restrictScalars k) ≫ e.point
  have hq₁ : q₁ ≫ N.proj = T := by
    rw [Category.assoc, AffineRestriction.point_proj, ← algHomEquivSpec_comp_assoc]
    exact congrArg (algHomEquivSpec · ≫ _) (AlgHom.ext fun s ↦ v.commutes s)
  let n := algHomEquivSpec y ≫ complementPoint x P f
  have hn : n ≫ (restrictPullback x f P).hom = algHomEquivSpec j ≫ p := by
    refine (P.isPullback_pullbackFst g).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, hp, ha₀, complementPoint_fst,
        ← discToPunctured_point, ← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc, hu]
    · rw [Category.assoc, Category.assoc, Category.assoc, hp',
        (restrictPullback x f P).isPullback.w,
        reassoc_of% (complementPoint_proj (x := x) (P := P) (f := f)), puncturedToComplement_ι,
        ← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc]
      exact congrArg (algHomEquivSpec · ≫ _) (AlgHom.ext fun s ↦
        ((congrArg y ((discToPunctured x P f).map_algebraMap s)).symm.trans
          (DFunLike.congr_fun hu (algebraMap _ _ s))).trans (congrArg j (u.commutes s)))
  let γ := algHomEquivSpec m.val.ofConv
  have hγ : (lift n γ ≫ (P.pullback (offToBase x f)).act) ≫ off.hom = algHomEquivSpec j ≫ q₁ := by
    have h : n ≫ off.hom = algHomEquivSpec (y.comp φ.toAlgHom) ≫ e.point := by
      rw [Category.assoc, ← hφ, algHomEquivSpec_comp_assoc]
    rw [Category.assoc, off.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, h,
      AffineRestriction.lift_act, ← e.torsor.isAlgebraCoaction.act_comp_of_isEquivariant
        (puncturedTorsor x P f).isAlgebraCoaction φ.isEquivariant,
      show (puncturedTorsor x P f).isAlgebraCoaction.act y m.val = y' from hm, hv,
      algHomEquivSpec_comp, Category.assoc]
  have key := coordinate_eq_of_smul_eq (inducedMapOver π (restrictPullback x f P))
    (inducedMapOver π off) (p := p ≫ toCharacterTorsor χ _) (q := q₁ ≫ toCharacterTorsor χ N)
    (f := T)
    (by rw [Category.assoc, toInducedAlong_proj, hp'])
    (by rw [Category.assoc, toInducedAlong_proj, hq₁]) (algHomEquivSpec j)
    (n := n ≫ toCharacterTorsor χ _) (g := γ ≫ π)
    (by rw [Category.assoc, toInducedAlong_inducedMapOver, ← Category.assoc, hn, Category.assoc])
    (by rw [lift_act_toCharacterTorsor, Category.assoc, toInducedAlong_inducedMapOver,
      ← Category.assoc, hγ, Category.assoc]) hV h
  have key' {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
      (ψ : A →ₐ[k] A') (s : Γ(Spec (.of A), ⊤)) :
      (Scheme.ΓSpecIso (.of A')).hom ((algHomEquivSpec ψ).left.appTop s) =
        ψ ((Scheme.ΓSpecIso (.of A)).hom s) :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ψ.toRingHom)) s
  have hp₁ : ⊤ ≤ ((p ≫ toCharacterTorsor χ (P.pullback g)) ≫
      (characterTorsor χ (P.pullback g)).proj).left ⁻¹ᵁ V := by
    rwa [Category.assoc, toInducedAlong_proj, hp']
  have hq₂ : ⊤ ≤ ((q₁ ≫ toCharacterTorsor χ N) ≫ (characterTorsor χ N).proj).left ⁻¹ᵁ V := by
    rwa [Category.assoc, toInducedAlong_proj, hq₁]
  have hα := (isUnit_lineValue _ hl (p ≫ toCharacterTorsor χ (P.pullback g)) hp₁).map
    (Scheme.ΓSpecIso (.of B)).hom.hom
  have hβ := (isUnit_lineValue _ hs (q₁ ≫ toCharacterTorsor χ N) hq₂).map
    (Scheme.ΓSpecIso (.of B)).hom.hom
  refine ⟨hα.unit, hβ.unit, ?_⟩
  have h' := (congrArg (Scheme.ΓSpecIso (.of C)).hom key).trans
    (map_mul (Scheme.ΓSpecIso (.of C)).hom.hom _ _)
  have h₁ (t s : Γ(((Spec (.of B)).asOver (Spec (.of k))).left, ⊤)) :
      (Scheme.ΓSpecIso (.of C)).hom ((algHomEquivSpec j).left.appTop (t * s)) =
        j ((Scheme.ΓSpecIso (.of B)).hom t * (Scheme.ΓSpecIso (.of B)).hom s) :=
    (key' j _).trans (congrArg j (map_mul (Scheme.ΓSpecIso (.of B)).hom.hom _ _))
  refine (h₁ _ _).symm.trans (h'.trans (congrArg₂ (· * ·) (h₁ _ _) ?_))
  rw [← algHomEquivSpec_comp]
  refine (key' (m.val.ofConv.comp (χ : AddMonoidAlgebra k ℤ →ₐ[k] H)) _).trans ?_
  exact congrArg (m.val.ofConv.comp (χ : AddMonoidAlgebra k ℤ →ₐ[k] H)) (by simp)

end MainEquivalence
