import Canon.Lemmas.ClassicalLanglands.TorsorDesc.Product
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedStack

/-!
# Twists of torsors

A homomorphism `ρ : G × G' → G` gives, for a `G`-torsor `P` and a `G'`-torsor `E` on one base, the
twist of `P` by `E`: the torsor induced along `ρ` from their fibre product. When `ρ` is the
identity on `G`, a section of `E` along a map of bases identifies `P` with its twist there.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.prodMapOver`: maps of fibre products of torsors.
* `AlgebraicGeometry.SchemeTorsor.twist`, `AlgebraicGeometry.SchemeTorsor.twistMap`: the twist.
* `AlgebraicGeometry.SchemeTorsor.toTwist`: the identification given by a section.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj
open LanglandsTheory.BunPicard

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] {Y Y' Y'' U U' : Over B}
  {P : SchemeTorsor G Y} {P' : SchemeTorsor G Y'} {P'' : SchemeTorsor G Y''}
  {E : SchemeTorsor G' Y} {E' : SchemeTorsor G' Y'} {E'' : SchemeTorsor G' Y''}

/-- The map of fibre products of torsors given by a pair of maps over one map of bases. -/
def prodMapOver {f : Y' ⟶ Y} (m : MapOver f P' P) (n : MapOver f E' E) :
    MapOver f (P'.prod E') (P.prod E) :=
  have w : (P'.prodFst E' ≫ m.hom) ≫ P.proj = (P'.prodSnd E' ≫ n.hom) ≫ E.proj := by
    rw [Category.assoc, m.isPullback.w, Category.assoc, n.isPullback.w, ← Category.assoc,
      (P'.isPullback_prodFst E').w, Category.assoc]
  have h₁ := (P.isPullback_prodFst E).lift_fst (P'.prodFst E' ≫ m.hom) (P'.prodSnd E' ≫ n.hom) w
  have h₂ := (P.isPullback_prodFst E).lift_snd (P'.prodFst E' ≫ m.hom) (P'.prodSnd E' ≫ n.hom) w
  have ha : (P'.prod E').act ≫ (P.isPullback_prodFst E).lift _ _ w =
      lift (fst _ _ ≫ (P.isPullback_prodFst E).lift _ _ w) (snd _ _) ≫ (P.prod E).act := by
    apply (P.isPullback_prodFst E).hom_ext
    · simp only [Category.assoc, h₁, act_prodFst, act_prodFst_assoc, m.act_hom, comp_lift_assoc,
        lift_fst_assoc, lift_snd_assoc, lift_snd]
    · simp only [Category.assoc, h₂, act_prodSnd, act_prodSnd_assoc, n.act_hom, comp_lift_assoc,
        lift_fst_assoc, lift_snd_assoc, lift_snd]
  { hom := (P.isPullback_prodFst E).lift _ _ w
    isPullback := isPullback_of_equivariant _
      (by rw [prod_proj, reassoc_of% h₁, m.isPullback.w, prod_proj, Category.assoc]) ha
    act_hom := ha }

@[reassoc (attr := simp)]
theorem prodMapOver_hom_fst {f : Y' ⟶ Y} (m : MapOver f P' P) (n : MapOver f E' E) :
    (prodMapOver m n).hom ≫ P.prodFst E = P'.prodFst E' ≫ m.hom :=
  IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
theorem prodMapOver_hom_snd {f : Y' ⟶ Y} (m : MapOver f P' P) (n : MapOver f E' E) :
    (prodMapOver m n).hom ≫ P.prodSnd E = P'.prodSnd E' ≫ n.hom :=
  IsPullback.lift_snd _ _ _ _

/-- Pairs of identities give the identity. -/
theorem prodMapOver_idMap {f : Y ⟶ Y} (hf : f = 𝟙 Y) :
    prodMapOver (.idMap P hf) (.idMap E hf) = .idMap (P.prod E) hf :=
  MapOver.ext ((P.isPullback_prodFst E).hom_ext (by simp) (by simp))

/-- Pairs of composites give the composite. -/
theorem prodMapOver_compOver {g : Y'' ⟶ Y'} {f : Y' ⟶ Y} {f' : Y'' ⟶ Y} (m' : MapOver g P'' P')
    (m : MapOver f P' P) (n' : MapOver g E'' E') (n : MapOver f E' E) (w : g ≫ f = f') :
    prodMapOver (m'.compOver m w) (n'.compOver n w) =
      (prodMapOver m' n').compOver (prodMapOver m n) w := by
  refine MapOver.ext ((P.isPullback_prodFst E).hom_ext ?_ ?_)
  · rw [prodMapOver_hom_fst]
    change P''.prodFst E'' ≫ m'.hom ≫ m.hom =
      ((prodMapOver m' n').hom ≫ (prodMapOver m n).hom) ≫ P.prodFst E
    rw [Category.assoc, prodMapOver_hom_fst, prodMapOver_hom_fst_assoc]
  · rw [prodMapOver_hom_snd]
    change P''.prodSnd E'' ≫ n'.hom ≫ n.hom =
      ((prodMapOver m' n').hom ≫ (prodMapOver m n).hom) ≫ P.prodSnd E
    rw [Category.assoc, prodMapOver_hom_snd, prodMapOver_hom_snd_assoc]

variable (ρ : G ⊗ G' ⟶ G) [IsMonHom ρ] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]

/-- **The twist** of a `G`-torsor by a `G'`-torsor along a homomorphism `G × G' → G`. -/
abbrev twist (P : SchemeTorsor G Y) (E : SchemeTorsor G' Y) : SchemeTorsor G Y :=
  inducedAlong ρ (P.prod E)

/-- The map of twists given by a pair of maps of torsors. -/
def twistMap {f : Y' ⟶ Y} (m : MapOver f P' P) (n : MapOver f E' E) :
    MapOver f (twist ρ P' E') (twist ρ P E) :=
  inducedMapOver ρ (prodMapOver m n)

section Section

variable {ρ} {j : U ⟶ Y} {j' : U' ⟶ Y'} {Q : SchemeTorsor G U} {Q' : SchemeTorsor G U'}

/-- **A section identifies a torsor with its twist**: the point `p` goes to the class of `(p, s)`
for the section `s` of `E` along `j`. -/
def toTwist (hρ : lift (𝟙 G) 1 ≫ ρ = 𝟙 G) (e : MapOver j Q P) (s : U ⟶ E.tot)
    (hs : s ≫ E.proj = j) : MapOver j Q (twist ρ P E) :=
  have w : e.hom ≫ P.proj = (Q.proj ≫ s) ≫ E.proj := by
    rw [e.isPullback.w, Category.assoc, hs]
  let L := (P.isPullback_prodFst E).lift e.hom (Q.proj ≫ s) w
  have h₁ : L ≫ P.prodFst E = e.hom := IsPullback.lift_fst _ _ _ _
  have h₂ : L ≫ P.prodSnd E = Q.proj ≫ s := IsPullback.lift_snd _ _ _ _
  have hL : Q.act ≫ L = lift (fst Q.tot G ≫ L) (lift (snd Q.tot G) 1) ≫ (P.prod E).act := by
    apply (P.isPullback_prodFst E).hom_ext
    · simp only [Category.assoc, h₁, act_prodFst, e.act_hom, comp_lift_assoc, lift_fst_assoc,
        lift_snd_assoc, lift_fst]
    · simp only [Category.assoc, h₂, act_prodSnd, comp_lift_assoc, lift_fst_assoc,
        lift_snd_assoc, lift_snd, reassoc_of% Q.act_proj]
      exact (E.action.act_one_point _).symm
  have ha : Q.act ≫ L ≫ toInducedAlong ρ (P.prod E) =
      lift (fst Q.tot G ≫ L ≫ toInducedAlong ρ (P.prod E)) (snd Q.tot G) ≫ (twist ρ P E).act := by
    have e₁ : lift (snd Q.tot G) 1 ≫ ρ = snd Q.tot G := by
      have h := snd Q.tot G ≫= hρ
      rwa [comp_lift_assoc, Category.comp_id, MonObj.comp_one] at h
    rw [reassoc_of% hL, act_toInducedAlong, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, e₁,
      Category.assoc]
  { hom := L ≫ toInducedAlong ρ (P.prod E)
    isPullback := isPullback_of_equivariant _
      (by rw [Category.assoc, toInducedAlong_proj, prod_proj, reassoc_of% h₁, e.isPullback.w]) ha
    act_hom := ha }

/-- The identification with the twist is natural in the torsors and in the section. -/
theorem toTwist_twistMap (hρ : lift (𝟙 G) 1 ≫ ρ = 𝟙 G) {e : MapOver j Q P} {e' : MapOver j' Q' P'}
    {s : U ⟶ E.tot} {s' : U' ⟶ E'.tot} (hs : s ≫ E.proj = j) (hs' : s' ≫ E'.proj = j')
    {f : Y' ⟶ Y} {g : U' ⟶ U} (m : MapOver f P' P) (n : MapOver f E' E) (q : MapOver g Q' Q)
    (hq : q.hom ≫ e.hom = e'.hom ≫ m.hom) (hn : s' ≫ n.hom = g ≫ s) :
    (toTwist hρ e' s' hs').hom ≫ (twistMap ρ m n).hom = q.hom ≫ (toTwist hρ e s hs).hom := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (toInducedAlong_inducedMapOver (π := ρ) (prodMapOver m n))).trans
      ((Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))))
  refine congrArg (· ≫ toInducedAlong ρ (P.prod E)) ((P.isPullback_prodFst E).hom_ext ?_ ?_)
  · rw [Category.assoc, prodMapOver_hom_fst, IsPullback.lift_fst_assoc, Category.assoc,
      IsPullback.lift_fst, hq]
  · rw [Category.assoc, prodMapOver_hom_snd, IsPullback.lift_snd_assoc, Category.assoc,
      Category.assoc, IsPullback.lift_snd, hn, reassoc_of% q.isPullback.w]

end Section

end AlgebraicGeometry.SchemeTorsor

end
