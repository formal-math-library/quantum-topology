import Canon.Lemmas.MainEquivalence.CasselmanShalika.VariableFamilies
import Canon.Lemmas.MainEquivalence.Push.BundlesWithPush
import Canon.Lemmas.MainEquivalence.Push.PushClasses

/-!
# The universal bundle with a given push

Let the section of a type have its zeros at points of a curve whose graphs do not meet, with
multiplicities `n i`, and let `ν` be the cocharacter of the contraction. The bundles of this type
with a given push are the modifications at the points whose classes are those of arcs times
`ν (t) ^ n i`. If these classes are the points of affine spaces, then there is a universal such
bundle, and it lies over the product of the affine spaces.

## Main results

* `SatakeTheory.MainEquivalence.exists_push_of_arcs`: bundles with given arcs.
* `SatakeTheory.MainEquivalence.exists_universal_push_of_arcs`: **the universal bundle.**
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement LanglandsSpectral HopfAlgebra
open SatakeTheory.OpenWindow
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]

/-- The classes of arcs times a constant loop are natural in the algebra. -/
theorem map_loopTorsorClass_arc {S : Type u} [CommRing S] [Algebra k S] {A A' : CommAlgCat.{u} k}
    (ρ : A ⟶ A') (q : S →ₐ[k] A) (h : ArcGroup k H S) (g : LoopGroup k H k) :
    (torsorGrassmannian (hopfGroup k H)).map ρ (loopTorsorClass k H A (ArcGroup.toLoopGroup k H A
      (pointsMap k H (PowerSeries.mapAlgHom q) h) * constantLoop k H A g)) =
    loopTorsorClass k H A' (ArcGroup.toLoopGroup k H A'
      (pointsMap k H (PowerSeries.mapAlgHom (ρ.hom.comp q)) h) * constantLoop k H A' g) := by
  have h₁ : ArcGroup.toLoopGroup k H A' (pointsMap k H (PowerSeries.mapAlgHom ρ.hom)
      (pointsMap k H (PowerSeries.mapAlgHom q) h)) = pointsMap k H (mapCoeffAlgHom ρ.hom)
        (ArcGroup.toLoopGroup k H A (pointsMap k H (PowerSeries.mapAlgHom q) h)) :=
    congr($((arcGroupToLoopGroup k H).naturality ρ) _)
  have h₂ : pointsMap k H (mapCoeffAlgHom ρ.hom) (constantLoop k H A g) = constantLoop k H A' g :=
    map_constantLoop k H ρ _
  refine (map_loopTorsorClass k H ρ _).trans (congrArg (loopTorsorClass k H A') ?_)
  refine (map_mul (pointsMap k H (mapCoeffAlgHom ρ.hom)) _ _).trans ?_
  rw [← h₁, h₂]
  rfl

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {I : Type u} [Fintype I]

/-- **Inverse images of modifications** are seen on the classes. -/
theorem isPush_iff_class_eq {B : BunPoint X (hopfGroup k H)} {F : I → FramedPoint B}
    (hF : AreApart fun i => (F i).point) {A A' : CommAlgCat.{u} k}
    {M : Modification A (fun i => (F i).point) B.torsor}
    {M' : Modification A' (fun i => (F i).point) B.torsor}
    {a : I → (torsorGrassmannian (hopfGroup k H)).obj A} (ha : ∀ i, (F i).HasClass M (a i))
    {a' : I → (torsorGrassmannian (hopfGroup k H)).obj A'} (ha' : ∀ i, (F i).HasClass M' (a' i))
    (ρ : A ⟶ A') : M.IsPush ρ.hom M' ↔ ρ.hom.comp M.map = M'.map ∧
      ∀ i, (torsorGrassmannian (hopfGroup k H)).map ρ (a i) = a' i := by
  refine (isPush_iff_hasClass hF ρ M M').trans (and_congr_right' (forall_congr' fun i =>
    ⟨fun h => (existsUnique_hasClass F hF M' i).unique (h _ (ha i)) (ha' i), fun h c hc => ?_⟩))
  obtain rfl := (existsUnique_hasClass F hF M i).unique hc (ha i)
  exact h ▸ ha' i

variable {M : Over (Spec (CommRingCat.of k))} [GrpObj M] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {π : hopfGroup k H ⟶ M} [IsMonHom π]
  {c : Contraction (hopfGroup k H)} {c' : Contraction M} (hc' : c'.act = snd _ _)
  (hc : c.IsCompatible c' π) {V V₀ : BunPoint X M} {t : TypePush c' V V₀} [IsIso t.base]
  {E₀ : BundlesOfType X π V₀} (F : I → FramedPoint E₀.right) (hF : AreApart fun i => (F i).point)
  {n : I → ℕ}
  (hz : (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E₀.hom.map).op)).HasZeros
    fun i : Σ i, Fin (n i) => (F i.1).point)
  (hs : ∀ i, (F i).HasOrder (AlgHom.id k _)
    (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E₀.hom.map).op)) (n i))
  {ν : H →ₐc[k] AddMonoidAlgebra k ℤ} (hν : c.cocharacter = groupMap ν)

include hF hz hs hν hc' hc

/-- **Bundles of the type with a given push** and given arcs at the points. -/
theorem exists_push_of_arcs {A : CommAlgCat.{u} k} (φ : E₀.right.algebra →ₐ[k] A)
    (h : I → ArcGroup k H A) :
    ∃ (S : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op A)))
      (τ : V ⟶ (LanglandsTheory.BunPicard.inducedFunctor X π).obj ⟨A, S⟩)
      (p : t.Push c (StructuredArrow.mk (Y := (⟨A, S⟩ : BunPoint X (hopfGroup k H))) τ) E₀)
      (a : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) p.base.hom))
        (E₀.right.torsor.pullback (offToBase _ p.base.hom)) S), p.base = CommAlgCat.ofHom φ ∧
      p.map.IsOffMap _ a ∧ ∀ i, (F i).HasClass ⟨p.base.hom, S, a⟩ (loopTorsorClass k H A
        (ArcGroup.toLoopGroup k H A (h i) *
          constantLoop k H A (AffineGrassmannian.tPow k H ν ^ n i))) := by
  obtain ⟨⟨φ', S, a⟩, rfl, ha⟩ := exists_hasClass hF φ fun i => loopTorsorClass k H A
    (ArcGroup.toLoopGroup k H A (h i) * constantLoop k H A (AffineGrassmannian.tPow k H ν ^ n i))
  let f : V.algebra ⟶ A := (inv t.base ≫ E₀.hom.map) ≫ CommAlgCat.ofHom φ'
  have hf : E₀.hom.map ≫ CommAlgCat.ofHom φ' = t.base ≫ f :=
    ((congrArg (t.base ≫ ·) (Category.assoc _ _ _)).trans (IsIso.hom_inv_id_assoc _ _)).symm
  obtain ⟨m, hm⟩ := exists_pushMap_of_hasClass F hF hν (M := ⟨φ', S, a⟩)
    (fun i => (hs i).push hf) (exists_units_push hz hf) fun i => ⟨h i, ha i⟩
  obtain ⟨τ, hτ, -⟩ := t.existsUnique_type hc' hc E₀ hf m
  exact ⟨S, ⟨f, τ⟩, ⟨CommAlgCat.ofHom φ', hf, m, hτ⟩, a, rfl, hm, ha⟩

/-- **The universal bundle of the type with a given push**, if the classes of arcs times the powers
of the cocharacter are the points of affine spaces. -/
theorem exists_universal_push_of_arcs {σ : I → Type u}
    (h : ∀ i, ArcGroup k H (MvPolynomial (σ i) E₀.right.algebra))
    (hu : ∀ {A : CommAlgCat.{u} k} (φ : E₀.right.algebra →ₐ[k] A) [Algebra.FiniteType k A]
      [IsReduced A] (i : I) (h' : ArcGroup k H A),
        ∃! f : MvPolynomial (σ i) E₀.right.algebra →ₐ[k] A,
          f.comp (IsScalarTower.toAlgHom k E₀.right.algebra _) = φ ∧
            loopTorsorClass k H A (ArcGroup.toLoopGroup k H A
              (pointsMap k H (PowerSeries.mapAlgHom f) (h i)) *
                constantLoop k H A (AffineGrassmannian.tPow k H ν ^ n i)) =
              loopTorsorClass k H A (ArcGroup.toLoopGroup k H A h' *
                constantLoop k H A (AffineGrassmannian.tPow k H ν ^ n i)))
    (hσ : ∀ {E : BundlesOfType X π V} (p : t.Push c E E₀) (i : I),
      Nonempty (PointSection E.right (movedPoint (F i).point p.base.hom))) :
    ∃ (S : SchemeTorsor (hopfGroup k H)
        (X ⊗ (algSpec (.of k)).obj (op (.of k (MvPolynomial (Σ i, σ i) E₀.right.algebra)))))
      (τ : V ⟶ (LanglandsTheory.BunPicard.inducedFunctor X π).obj ⟨_, S⟩)
      (p : t.Push c (StructuredArrow.mk (Y := (⟨_, S⟩ : BunPoint X (hopfGroup k H))) τ) E₀)
      (a : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) p.base.hom))
        (E₀.right.torsor.pullback (offToBase _ p.base.hom)) S),
      p.base = CommAlgCat.ofHom (IsScalarTower.toAlgHom k E₀.right.algebra _) ∧
      p.map.IsOffMap _ a ∧ (∀ i, (F i).HasClass ⟨p.base.hom, S, a⟩
        (loopTorsorClass k H (.of k _) (ArcGroup.toLoopGroup k H _ (pointsMap k H
          (PowerSeries.mapAlgHom ((MvPolynomial.rename (Sigma.mk i)).restrictScalars k)) (h i)) *
            constantLoop k H (.of k _) (AffineGrassmannian.tPow k H ν ^ n i)))) ∧
      ∀ z' : (t.pushes c E₀).Elements, Algebra.FiniteType k z'.1.right.algebra →
        IsReduced z'.1.right.algebra →
          Nonempty (Unique ((t.pushes c E₀).elementsMk (StructuredArrow.mk τ) p ⟶ z')) := by
  obtain ⟨S, τ, p, a, hp, ha, hcl⟩ := exists_push_of_arcs hc' hc F hF hz hs hν
    (A := .of k (MvPolynomial (Σ i, σ i) E₀.right.algebra))
    (IsScalarTower.toAlgHom k E₀.right.algebra _) fun i => pointsMap k H
      (PowerSeries.mapAlgHom ((MvPolynomial.rename (Sigma.mk i)).restrictScalars k)) (h i)
  refine ⟨S, τ, p, a, hp, ha, hcl, fun ⟨E', p'⟩ h₁ h₂ => ?_⟩
  obtain ⟨a', ha', -⟩ := existsUnique_isOffMap_push hz p'
  let N : Modification (MvPolynomial (Σ i, σ i) E₀.right.algebra) (fun i => (F i).point)
    E₀.right.torsor := ⟨p.base.hom, S, a⟩
  let N' : Modification E'.right.algebra (fun i => (F i).point) E₀.right.torsor :=
    ⟨p'.base.hom, E'.right.torsor, a'⟩
  have hN' (i : I) : ∃ h' : ArcGroup k H E'.right.algebra, (F i).HasClass N' (loopTorsorClass k H _
      (ArcGroup.toLoopGroup k H _ h' * constantLoop k H _
        (AffineGrassmannian.tPow k H ν ^ n i))) := by
    obtain ⟨s⟩ := hσ p' i
    exact exists_hasClass_of_isOffMap F hF hν (M := N') (fun i => (hs i).push p'.map_comp_base)
      (@ha') i s
  choose h' hh' using hN'
  choose f hf hfu using fun i => hu p'.base.hom i (h' i)
  have key (ρ : MvPolynomial (Σ i, σ i) E₀.right.algebra →ₐ[k] E'.right.algebra) :
      Modification.IsPush ρ N N' ↔ ρ.comp (IsScalarTower.toAlgHom k E₀.right.algebra _) =
        p'.base.hom ∧ ∀ i, ρ.comp ((MvPolynomial.rename (Sigma.mk i)).restrictScalars k) = f i := by
    have hb : ρ.comp N.map = N'.map ↔
        ρ.comp (IsScalarTower.toAlgHom k E₀.right.algebra _) = p'.base.hom := by
      have hp' : p.base.hom = IsScalarTower.toAlgHom k E₀.right.algebra
          (MvPolynomial (Σ i, σ i) E₀.right.algebra) := congrArg (fun f => f.hom) hp
      change ρ.comp p.base.hom = _ ↔ _
      rw [hp']
    refine (isPush_iff_class_eq hF hcl hh' (CommAlgCat.ofHom ρ)).trans ((and_congr_left' hb).trans
      (and_congr_right fun hρ => forall_congr' fun i => ?_))
    refine (Eq.congr_left (map_loopTorsorClass_arc (CommAlgCat.ofHom ρ) _ (h i) _)).trans ?_
    have e : ((MvPolynomial.rename (R := E₀.right.algebra) (Sigma.mk (β := σ) i)).restrictScalars
        k).comp (IsScalarTower.toAlgHom k E₀.right.algebra _) =
          IsScalarTower.toAlgHom k E₀.right.algebra _ :=
      AlgHom.ext fun x => (MvPolynomial.rename (R := E₀.right.algebra) (Sigma.mk i)).commutes x
    have hρ' := (congrArg ρ.comp e).trans hρ
    exact ⟨fun e => hfu i _ ⟨hρ', e⟩, fun e => e ▸ (hf i).2⟩
  obtain ⟨g, hg, hg'⟩ := MvPolynomial.existsUnique_algHom_sigma fun i => (hf i).1
  have key' (ρ : MvPolynomial (Σ i, σ i) E₀.right.algebra →ₐ[k] E'.right.algebra) :
      Modification.IsPush ρ N N' ↔ ρ = g := (key ρ).trans ⟨hg' ρ, fun h => h ▸ hg⟩
  obtain ⟨m, hm, hmp⟩ := exists_hom_of_isPush hz ha ha' hc' hc ((key' g).2 rfl)
  refine ⟨⟨⟨⟨m, hmp⟩⟩, fun m' => Subtype.ext ?_⟩⟩
  have h₃ : p.baseChange m'.1 = p' := m'.2
  exact hom_eq_of_map_eq hz ha ha' h₃ hmp
    (((key' _).1 (isPush_of_hom hz ha ha' h₃)).trans hm.symm)

end SatakeTheory.MainEquivalence
