import Canon.Lemmas.MainEquivalence.MovingDivisors.ExtendedModifications

/-!
# The modifications of pairs over two bases

Two bundles over an `R`-algebra that agree on the base change to `R` of a part of a curve over `S`
are a modification of each other at points over `R`.  If these come from points over `S`, this is
the modification of the pair over `S`.

## Main results

* `SatakeTheory.MainEquivalence.exists_heckePointOfPart_hom`: the map of the modifications.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.HeckeKernel

namespace SatakeTheory.MainEquivalence

/-- An equation for a composite of three maps, carried along equalities of its parts. -/
private theorem comp_comp_eq_of_heq {C : Type*} [Category* C] {A B D E A' B' D' E' : C}
    {f : A ⟶ B} {g : B ⟶ D} {h : D ⟶ E} {r : A ⟶ E} {f' : A' ⟶ B'} {g' : B' ⟶ D'} {h' : D' ⟶ E'}
    {r' : A' ⟶ E'} (e : f ≫ g ≫ h = r) (hA : A = A') (hB : B = B') (hD : D = D') (hE : E = E')
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') (hr : HEq r r') : f' ≫ g' ≫ h' = r' := by
  subst hA hB hD hE
  cases hf
  cases hg
  cases hh
  cases hr
  exact e

section Torsors

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {D D' Y Y' U : Over B} {T : SchemeTorsor G D}
  {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {b c : D ⟶ Y} {α : Y ⟶ Y'} {v : U ⟶ D} {j : U ⟶ Y}

/-- The isomorphism of torsors under a common one, followed by a projection. -/
theorem commonIso_hom_fst (s : MapOver b T P) (t : MapOver c T (Q.pullback α)) (hs : v ≫ b = j)
    (ht : v ≫ c = j) {r : T.tot ⟶ Q.tot} (h : t.hom ≫ Q.pullbackFst α = r) :
    (commonIso s t hs ht).hom.hom ≫ (Q.pullback α).pullbackFst j ≫ Q.pullbackFst α =
      (toCommon s hs).hom ≫ r := by
  rw [← Category.assoc, commonIso_hom, Category.assoc, h]

end Torsors

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {S R : CommAlgCat.{u} k} {f : S ⟶ R} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map f.op)) {v : U ⟶ X}

section Self

variable [IsSeparated X.hom] {ι : Type u} [Fintype ι] {x : ι → ((algSpec (.of k)).obj (op S) ⟶ X)}
  (c : graphsComplement x ⟶ U) (hc : c ≫ lift v p = graphsComplementι x) {P Q : BunPoint X G}
  {a : S ⟶ P.algebra} {b : S ⟶ Q.algebra}
  (m : PartialBundle.restriction (p := p) v Q b ⟶ PartialBundle.restriction v P a)

/-- The map of the second bundle to the modification at points off the part. -/
def toOffPoint {y : ι → (testScheme P.algebra ⟶ X)} {o : graphsComplement y ⟶ familyPullback p a}
    {ho : o ≫ familyPullbackToCurve v a = graphsComplementι y} :
    Q ⟶ (heckeModified X G ι).obj (offPoint m y o ho) :=
  (⟨m.map, .ofPullback Q.torsor _⟩ : BunPoint.Hom Q ⟨P.algebra, _⟩)

/-- The modification of a pair is that at points off the part. -/
theorem exists_hom_offPoint_self : ∃ g : heckePointOfPart c hc m ⟶
      offPoint m _ (offToPart c hc a) (offToPart_toCurve c hc a),
    (heckeSource X G ι).map g = 𝟙 P ∧
      toModified c hc m ≫ (heckeModified X G ι).map g = toOffPoint m := by
  have h₁ := commonIso_hom_fst (ofRestriction P a) (toSecond m) (offToPart_toCurve c hc a)
    (offToPart_toCurve c hc a) (toSecond_fst m)
  obtain ⟨g, h, h', h''⟩ := exists_heckeHom_of_eq (Q := Q.torsor) (α := X ◁ testHom m.map)
    (β := (heckePointOfPart c hc m).modification) (β' := commonIso (ofRestriction P a) (toSecond m)
      (offToPart_toCurve c hc a) (offToPart_toCurve c hc a)) rfl
    (by exact .trans (comp_comp_eq_of_heq (heckePointOfPart_modification c hc m) rfl rfl rfl rfl
      .rfl .rfl .rfl .rfl) (.trans (offMapOfPart_hom c hc m) (.symm (comp_comp_eq_of_heq h₁ rfl rfl
        rfl rfl .rfl .rfl .rfl (heq_comp rfl rfl rfl .rfl (heq_comp rfl rfl rfl .rfl .rfl))))))
  exact ⟨g, BunPoint.Hom.ext h h', BunPoint.Hom.ext ((congrArg (m.map ≫ ·) h).trans
    (Category.comp_id _)) h''⟩

end Self

section Prestacks

open DerivedGeometry (ClassicalPrestack)

variable {Z B : ClassicalPrestack k} {s t : Z.toBasedCategory ⥤ᵇ B.toBasedCategory} {a b c : Z.obj}
  {g : a ⟶ c} {g₀ : b ⟶ c} {P Q : B.obj} {σ : P ⟶ s.obj a} {σ' : P ⟶ s.obj b} {σ'' : P ⟶ s.obj c}
  {τ : Q ⟶ t.obj a} {τ' : Q ⟶ t.obj b} {τ'' : Q ⟶ t.obj c}

/-- Maps to a common object give one between two objects over the same pair. -/
theorem exists_hom_of_common (i : IsIso σ') (i' : IsIso σ'') (h : σ ≫ s.map g = σ'')
    (h₀ : σ' ≫ s.map g₀ = σ'') (h' : τ ≫ t.map g = τ'') (h₀' : τ' ≫ t.map g₀ = τ'') :
    ∃ θ : a ⟶ b, σ ≫ s.map θ = σ' ∧ τ ≫ t.map θ = τ' := by
  have h₁ : IsIso (s.map g₀) := (IsIso.eq_inv_comp σ').2 h₀ ▸ inferInstance
  have h₂ : IsIso (Z.p.map g₀) := by
    have h₂ : IsIso (eqToHom (Functor.congr_obj s.w b) ≫ Z.p.map g₀ ≫
        eqToHom (Functor.congr_obj s.w c).symm) := by
      rw [← Functor.congr_hom s.w g₀]
      exact inferInstanceAs (IsIso (B.p.map (s.map g₀)))
    have := IsIso.of_isIso_comp_left (eqToHom (Functor.congr_obj s.w b))
      (Z.p.map g₀ ≫ eqToHom (Functor.congr_obj s.w c).symm)
    exact IsIso.of_isIso_comp_right (Z.p.map g₀) (eqToHom (Functor.congr_obj s.w c).symm)
  have := Z.isStronglyCocartesian g₀
  have : IsIso g₀ := Functor.IsStronglyCocartesian.isIso_of_base_isIso Z.p (Z.p.map g₀) g₀
  refine ⟨g ≫ inv g₀, ?_, ?_⟩
  · rw [s.map_comp, reassoc_of% h, s.toFunctor.map_inv, IsIso.comp_inv_eq, h₀]
  · rw [t.map_comp, reassoc_of% h', t.toFunctor.map_inv, IsIso.comp_inv_eq, h₀']

end Prestacks

section Extension

variable [IsSeparated X.hom] [Mono (lift v p)] {ι : Type u} [Fintype ι]
  {x : ι → ((algSpec (.of k)).obj (op S) ⟶ X)} (c : graphsComplement x ⟶ U)
  (hc : c ≫ lift v p = graphsComplementι x) {x' : ι → ((algSpec (.of k)).obj (op R) ⟶ X)}
  (hx : ∀ i, x' i = testHom f ≫ x i) (c' : graphsComplement x' ⟶ U')
  (hc' : c' ≫ lift (q ≫ v) p' = graphsComplementι x') {P Q : BunPoint X G} {a : R ⟶ P.algebra}
  {b : R ⟶ Q.algebra} {a' : S ⟶ P.algebra} {b' : S ⟶ Q.algebra} (ha : f ≫ a = a') (hb : f ≫ b = b')
  {m : PartialBundle.restriction (p := p') (q ≫ v) Q b ⟶ PartialBundle.restriction (q ≫ v) P a}
  {m' : PartialBundle.restriction (p := p) v Q b' ⟶ PartialBundle.restriction v P a'}
  (hm : PartialBundle.extendMap hq m ≫ PartialBundle.extendRestriction hq v P ha =
    PartialBundle.extendRestriction hq v Q hb ≫ m')

include hq hx hm in
/-- **The modification of a pair over an extension of the base** is that of the pair over the
base. -/
theorem exists_heckePointOfPart_hom : ∃ θ : heckePointOfPart c' hc' m ⟶ heckePointOfPart c hc m',
    (heckeSource X G ι).map θ = 𝟙 P ∧
      toModified c' hc' m ≫ (heckeModified X G ι).map θ = toModified c hc m' := by
  obtain ⟨g₀, h₀, h₀'⟩ := exists_hom_offPoint_self c hc m'
  have key (y : ι → (testScheme P.algebra ⟶ X)) (hy : y = fun i => testHom a' ≫ x i) :
      ∃ (o : graphsComplement y ⟶ familyPullback p a')
        (ho : o ≫ familyPullbackToCurve v a' = graphsComplementι y)
        (e : offPoint m' y o ho ⟶ offPoint m' _ (offToPart c hc a') (offToPart_toCurve c hc a')),
        (heckeSource X G ι).map e = 𝟙 P ∧
          toOffPoint m' ≫ (heckeModified X G ι).map e = toOffPoint m' := by
    subst hy
    exact ⟨_, _, 𝟙 _, (heckeSource X G ι).map_id _,
      (congrArg (_ ≫ ·) ((heckeModified X G ι).map_id _)).trans (Category.comp_id _)⟩
  obtain ⟨o, ho, e, he, he'⟩ := key (fun i => testHom a ≫ x' i)
    (funext fun i => by rw [hx, ← ha, PuncturedDiscData.testHom_comp, Category.assoc])
  obtain ⟨g, hg, hs, ht⟩ := exists_hom_offPoint hq c' hc' ha hb hm ho
  have h₁ : (heckeSource X G ι).map g = 𝟙 P := BunPoint.Hom.ext hg hs
  have h₂ : toModified c' hc' m ≫ (heckeModified X G ι).map g = toOffPoint m' :=
    BunPoint.Hom.ext ((congrArg (m.map ≫ ·) hg).trans ((Category.comp_id _).trans
      (map_eq_of_extendMap hq ha hb hm).symm)) ht
  have h₃ := (congrArg (𝟙 P ≫ ·) (((heckeSource X G ι).map_comp g e).trans
    ((congrArg₂ (· ≫ ·) h₁ he).trans (Category.comp_id (𝟙 P))))).trans (Category.comp_id (𝟙 P))
  have h₄ := (congrArg (toModified c' hc' m ≫ ·) ((heckeModified X G ι).map_comp g e)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans he'))
  obtain ⟨θ, hθ, hθ'⟩ := exists_hom_of_common (Z := heckeStack X G ι) (s := heckeSource X G ι)
    (t := heckeModified X G ι) (g := g ≫ e) (g₀ := g₀) (σ := 𝟙 P) (σ' := 𝟙 P)
      (IsIso.id P) (IsIso.id P) h₃
      ((congrArg (𝟙 P ≫ ·) h₀).trans (Category.comp_id (𝟙 P))) h₄ h₀'
  exact ⟨θ, (Category.id_comp _).symm.trans hθ, hθ'⟩

end Extension

end SatakeTheory.MainEquivalence

end
