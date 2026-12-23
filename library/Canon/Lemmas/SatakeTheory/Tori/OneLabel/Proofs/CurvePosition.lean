import Canon.Lemmas.SatakeTheory.Existence.Values.SmoothOverReduced
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourDetection
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.DegreePosition
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.DiscVectors
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.FramedDiscs
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.FirstFrames
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.LocalFrames

/-!
# The position of a chain on the curve from its degrees

Over a reduced algebra the bundles of a chain with one step, for a torus, are in a position to each
other smooth locally.  On the curve that position is the difference of the degrees of the bundles at
the start and at the end, as it is over fields.

## Main results

* `SatakeTheory.Tori.exists_smooth_isAtPosition`: chains on discs have positions smooth locally.
* `SatakeTheory.Tori.eq_of_isAtPosition_curveDisc`: the position over a field.
* `SatakeTheory.Tori.exists_isAtPosition_curveDisc`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral SSet
open LanglandsStatement.FactorisationOperation (identity colour)
open LanglandsStatement.HeckeActionOperad SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open SatakeTheory.OneLabel (HasFrame chainsOver cutAt)

namespace SatakeTheory.Tori

section Pullback

variable {k : Type u} [CommRing k] {V Y : ClassicalPrestack k} {P : ObjectProperty Y.obj}

/-- A point whose image under a morphism has a property smooth locally has it smooth locally. -/
theorem exists_smooth_comap (hP : ∀ {a b : Y.obj}, (a ⟶ b) → P a → P b)
    (S : V.toBasedCategory ⥤ᵇ Y.toBasedCategory) (v : V.obj)
    (h : ∀ p : PrimeSpectrum (Y.p.obj (S.obj v)), ∃ (y : Y.obj) (m : S.obj v ⟶ y), P y ∧
      (Y.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (Y.p.map m).hom.toRingHom))
    (p : PrimeSpectrum (V.p.obj v)) : ∃ (w : V.obj) (m : v ⟶ w), P (S.obj w) ∧
      (V.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (V.p.map m).hom.toRingHom) := by
  obtain ⟨⟨C, _, q⟩, hl, hc⟩ := V
  obtain ⟨F, hF⟩ := S
  change C ⥤ Y.obj at F
  change F ⋙ Y.p = q at hF
  subst hF
  obtain ⟨b, m, hb, hm, s, hs⟩ := h p
  obtain ⟨w, n, e, hn, hsm, hw⟩ := OneLabel.exists_smooth_map v (Y.p.map m) hm s
  obtain ⟨θ, -, -⟩ := Y.existsUnique_factor m (F.map n) (eqToHom e) hn.symm
  exact ⟨w, n, hP θ hb, hsm, hs ▸ hw⟩

end Pullback

section Discs

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}

/-- Near a prime of a reduced algebra a point of the Grassmannian of a torus has one position, if
its second bundle has a section. -/
theorem exists_positionShape_of_hasFrame (hT : Function.Injective P.torus)
    (A : RootedGrassmannianPoint k H X 0) [_root_.IsReduced A.point.chain.algebra]
    (hA : HasFrame A.point.chain ((ChainPoint.endNode A.isHecke).around Set.univ))
    (p : Ideal A.point.chain.algebra) [hp : p.IsPrime] :
    ∃ g ∉ p, ∃ l : Λ →+ ℤ, ∀ (B : RootedGrassmannianPoint k H X 0) (f : A ⟶ B),
      IsUnit (f.hom.chain.map.hom g) → HasPositionShape B P l := by
  obtain ⟨s, hs⟩ := hA
  obtain ⟨c, hc, -⟩ := ChainMoves.existsUnique_isMove A.startNode_le_offNode
    ((ChainPoint.endNode A.isHecke).around_le_offPoints _) A.frame_proj hs
  exact exists_positionShape_of_isMove hT hs hc p

variable {ρ : FactorisationOperation.{u + 1}}

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The last bundle of a chain over an operation. -/
theorem hasFrame_endNode {b : (chainsOver k H X ρ).obj} (h : (colour ρ).isHecke = true)
    (hb : HasFrame b.1 (aroundAll (cutAt (ChainPoint.endNode h) b) ∅))
    (h' : (colour b.1.operation).isHecke = true) :
    HasFrame b.1 ((ChainPoint.endNode h').around Set.univ) := by
  obtain ⟨b, rfl⟩ := b
  exact hb

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Coalgebra.IsCocomm k H]
  (hH : IsReductive k H) (hρ : ρ = identity (FactorisationColour.whole 0 true))

/-- Near a prime of a reduced algebra a chain has one position, if its bundles have sections. -/
theorem exists_isAtPosition_of_isUnit (hT : Function.Injective P.torus)
    (b : (chainsOver k H X ρ).obj) [_root_.IsReduced b.1.algebra] (s : StartFrame b.1)
    (h : HasFrame b.1 ((ChainPoint.endNode s.isConnected.isHecke).around Set.univ))
    (p : PrimeSpectrum b.1.algebra) :
    ∃ g ∉ p.asIdeal, ∃ l : Λ →+ ℤ, ∀ (b' : (chainsOver k H X ρ).obj) (m : b ⟶ b'),
      IsUnit ((ChainPoint.Hom.map m.1).hom g) → IsAtPosition hH hρ P l b' := by
  have : _root_.IsReduced (framePoint hH hρ b s).point.chain.algebra :=
    ‹_root_.IsReduced b.1.algebra›
  obtain ⟨g, hg, l, hl⟩ :=
    exists_positionShape_of_hasFrame hT (framePoint hH hρ b s) h p.asIdeal (hp := p.isPrime)
  exact ⟨g, hg, l, fun b' m hm => ⟨_, hl _ (framePointMap hH hρ m s) hm⟩⟩

/-- **Over a reduced algebra a chain has a position smooth locally.** -/
theorem exists_smooth_isAtPosition (hT : Function.Injective P.torus) (b : (chainsOver k H X ρ).obj)
    (hb : _root_.IsReduced ((chainsOver k H X ρ).p.obj b))
    (p : PrimeSpectrum ((chainsOver k H X ρ).p.obj b)) :
    ∃ (b' : (chainsOver k H X ρ).obj) (m : b ⟶ b'), (∃ l, IsAtPosition hH hρ P l b') ∧
      ((chainsOver k H X ρ).p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap ((chainsOver k H X ρ).p.map m).hom.toRingHom) := by
  have hc : IsConnectedHecke ρ := hρ ▸ isConnectedHecke_identity
  obtain ⟨b₁, m, ⟨h₀, h₁⟩, hm, q, rfl⟩ :=
    ((OneLabel.holdsSmoothLocally_hasFrame (ChainPoint.startNode hc.isHecke)).inf
      (fun f h => h.map f.1 (OneLabel.lift_cutAt _ f).ge)
      (OneLabel.holdsSmoothLocally_hasFrame (ChainPoint.endNode hc.isHecke))) b p
  obtain ⟨s⟩ := LocalHecke.nonempty_startFrame hc h₀
  have : _root_.IsReduced b₁.1.algebra := by
    let : Algebra b.1.algebra b₁.1.algebra :=
      ((chainsOver k H X ρ).p.map m).hom.toRingHom.toAlgebra
    have : Algebra.Smooth b.1.algebra b₁.1.algebra := RingHom.smooth_algebraMap.1 hm
    have : _root_.IsReduced b.1.algebra := hb
    exact isReduced_of_smooth b.1.algebra b₁.1.algebra
  obtain ⟨g, hg, l, hl⟩ := exists_isAtPosition_of_isUnit hH hρ hT b₁ s (hasFrame_endNode _ h₁ _) q
  let ι : b₁.1.algebra ⟶ CommAlgCat.of k (Localization.Away g) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k b₁.1.algebra _)
  have hq : q ∈ Set.range (PrimeSpectrum.comap ι.hom.toRingHom) := by
    rw [show ι.hom.toRingHom = algebraMap b₁.1.algebra (Localization.Away g) from rfl,
      PrimeSpectrum.localization_away_comap_range _ g]
    exact hg
  have hι : ι.hom.toRingHom.Smooth :=
    RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away g)
  obtain ⟨r, rfl⟩ := hq
  obtain ⟨y, n, e, he, hn, hr⟩ := OneLabel.exists_smooth_map (X := chainsOver k H X ρ) b₁ ι hι r
  refine ⟨y, m ≫ n, ⟨l, hl y n ?_⟩, ?_, ?_⟩
  · have hg' : IsUnit (ι.hom g) := IsLocalization.Away.algebraMap_isUnit g
    exact (congrArg (fun f => f.hom g) he) ▸ hg'.map (eqToHom e).hom
  · rw [(chainsOver k H X ρ).p.map_comp]
    exact hm.comp hn
  · rw [(chainsOver k H X ρ).p.map_comp]
    exact hr.imp fun t ht => congrArg (PrimeSpectrum.comap _) ht

end Discs

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Coalgebra.IsCocomm k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L)
  {r : ℕ} (f : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {l : Fin r → ℤ}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {μ : Λ →+ ℤ}

/-- **Over a field the position of a chain on the curve is the difference of its degrees.** -/
theorem eq_of_isAtPosition_curveDisc
    (hn : ∀ i, P.cocharacterHom μ (coordinate f i (.single 1 1)) =
      AddMonoidAlgebra.single (-l i) 1)
    {a : (curveFibre X (hopfGroup k H) (mapOperation (colourAction.{u + 1} 0 e))).obj}
    (ha : IsField ((curveFibre X (hopfGroup k H) _).p.obj a)) {d : Fin r → ℤ}
    (h₀ : HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start _)).obj a))
    (h₁ : HasDegrees (coordinate f) (d + l) ((cutFunctor (finish _)).obj a)) {μ' : Λ →+ ℤ}
    (h : IsAtPosition hH rfl P μ' ((curveDisc hL hG e t).obj a)) : μ' = μ := by
  obtain ⟨σ, hσ⟩ := h
  let K := (trivialRoots t _).obj a
  obtain ⟨hB, x, hx⟩ := exists_crossChain hG K (colourChainInclusion_obj_discPoint hG s
    ((chainColour hG e).obj K)).symm
  let C := framePoint hH rfl ((curveDisc hL hG e t).obj a) σ
  obtain ⟨e₀, e₁⟩ := lift_colourNodes a x hB hx C.isHecke
  have : IsDomain K.1.chain.algebra := ha.isDomain
  have : IsReduced (testScheme K.1.chain.algebra).left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of K.1.chain.algebra)))
  let : Field K.1.chain.algebra := ha.toField
  have : Subsingleton (testScheme K.1.chain.algebra).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K.1.chain.algebra))
  have : Nontrivial C.point.chain.algebra := by
    rw [show C.point.chain.algebra = _ from (curveDisc hL hG e t).w_obj a]
    exact ha.nontrivial
  refine cocharacter_ext (P := P) f fun i => ?_
  obtain ⟨n, hi⟩ := exists_pairing (P := P) μ' (coordinate f i)
  have h := degree_eq_add_of_shape (C := C) x e₀.ge e₁.ge hσ hi (h₀ i) (h₁ i)
  rw [Pi.add_apply] at h
  rw [hi, hn, show n = -l i by omega]

/-- **The position of a chain on the curve from its degrees**, smooth locally. -/
theorem exists_isAtPosition_curveDisc (hT : Function.Injective P.torus)
    (hn : ∀ i, P.cocharacterHom μ (coordinate f i (.single 1 1)) =
      AddMonoidAlgebra.single (-l i) 1)
    {a : (curveFibre X (hopfGroup k H) (mapOperation (colourAction.{u + 1} 0 e))).obj}
    (ha : IsReduced ((curveFibre X (hopfGroup k H) _).p.obj a)) {d : Fin r → ℤ}
    (h₀ : HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start _)).obj a))
    (h₁ : HasDegrees (coordinate f) (d + l) ((cutFunctor (finish _)).obj a))
    (p : PrimeSpectrum ((curveFibre X (hopfGroup k H) _).p.obj a)) :
    ∃ (a' : (curveFibre X (hopfGroup k H) (mapOperation (colourAction.{u + 1} 0 e))).obj)
      (m : a ⟶ a'), IsAtPosition hH rfl P μ ((curveDisc hL hG e t).obj a') ∧
        ((curveFibre X (hopfGroup k H) _).p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap
            ((curveFibre X (hopfGroup k H) _).p.map m).hom.toRingHom) := by
  obtain ⟨a', m, ⟨μ', h⟩, hm, q, hq⟩ := exists_smooth_comap (fun f ⟨l, hl⟩ => ⟨l, hl.map f⟩)
    (curveDisc hL hG e t) a (exists_smooth_isAtPosition hH rfl hT _
      ((curveDisc hL hG e t).w_obj a ▸ ha)) p
  obtain ⟨M, hM, -⟩ := Ideal.exists_le_maximal _ q.isPrime.ne_top
  obtain ⟨z, φ, hφ⟩ := (curveFibre X (hopfGroup k H) _).exists_lift a'
    (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k M))
  have hz : IsField ((curveFibre X (hopfGroup k H) _).p.obj z) := by
    rw [@IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ φ hφ]
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient M).1 hM
  obtain rfl := eq_of_isAtPosition_curveDisc hH hL hG t f hn hz
    (h₀.of_hom ((cutFunctor _).map (m ≫ φ))) (h₁.of_hom ((cutFunctor _).map (m ≫ φ)))
    (h.map ((curveDisc hL hG e t).map φ))
  exact ⟨a', m, h, hm, q, hq⟩

end SatakeTheory.Tori

end
