import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ChainFrames
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedChains
import Canon.Lemmas.SatakeTheory.Unique.Values.ArcAlgebra
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.TorsorPoints

/-!
# Maps of crystals on chains and on framed ones

Framed chains are the chains with a coordinate and a frame of the first bundle.  These are a torsor,
and their algebra is connected and contracts to a smooth one.  So maps of crystals on chains are
those of their pullbacks to framed ones.

## Main results

* `SatakeTheory.OneLabel.DiscFrame.exists_frameAlgebra`: the algebra of frames.
* `SatakeTheory.OneLabel.FramedChain.toElements`: framed chains as chains with a frame, an
  equivalence.
* `SatakeTheory.OneLabel.bijective_hoPullback_framedToLoops`: maps of crystals.
-/

noncomputable section

universe u

open CategoryTheory SSet Simplicial InfinityCat AlgebraicGeometry HopfAlgebra DerivedGeometry
  DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack LanglandsStatement
open scoped PowerSeries LaurentPolynomial

namespace SatakeTheory.OneLabel

/-- The map of discs of a map of algebras changes the coefficients of power series. -/
theorem DiscChange.disc_ofUnit_one {k : Type u} [CommRing k] {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    (DiscChange.ofUnit φ 1).disc = PowerSeries.mapAlgHom φ.hom :=
  AlgHom.ext fun f => (discOfUnit_apply φ _ f).trans (by
    rw [Units.val_one, mul_one, PowerSeries.X_subst]
    rfl)

namespace DiscFrame

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {R S : CommAlgCat.{u} k}

/-- The frame of a point of `H[T;T⁻¹]` in power series. -/
def ofAlgHom (ψ : H[T;T⁻¹] →ₐ[k] (R : Type u)⟦X⟧) : DiscFrame k H R where
  factor := Units.map (ψ : H[T;T⁻¹] →* (R : Type u)⟦X⟧) (unitOfInvertible (LaurentPolynomial.T 1))
  arc := Points.ofAlgHom k H (ψ.comp (IsScalarTower.toAlgHom k H _))

theorem bijective_ofAlgHom :
    Function.Bijective (ofAlgHom : (H[T;T⁻¹] →ₐ[k] (R : Type u)⟦X⟧) → DiscFrame k H R) := by
  refine ⟨fun ψ ψ' h => AlgHom.coe_ringHom_injective ?_, fun g => ?_⟩
  · refine AddMonoidAlgebra.ringHom_ext' (RingHom.ext fun a => ?_) (MonoidHom.ext_mint ?_)
    · exact congr(($h).arc.val.ofConv a)
    · exact congr(($h).factor.val)
  · let f : H[T;T⁻¹] →+* (R : Type u)⟦X⟧ :=
      LaurentPolynomial.eval₂ (g.arc.val.ofConv : H →+* (R : Type u)⟦X⟧) g.factor
    have hC (a : H) : f (LaurentPolynomial.C a) = g.arc.val.ofConv a :=
      LaurentPolynomial.eval₂_C _ _ a
    refine ⟨{ f with commutes' r := ?_ }, DiscFrame.ext (Units.ext ?_)
      (Units.ext (WithConv.ofConv_injective (AlgHom.ext hC)))⟩
    · exact (congrArg f (LaurentPolynomial.algebraMap_apply r)).trans
        ((hC _).trans (g.arc.val.ofConv.commutes r))
    · exact (LaurentPolynomial.eval₂_T _ _ 1).trans (congrArg Units.val (zpow_one g.factor))

theorem move_ofAlgHom (φ : R ⟶ S) (ψ : H[T;T⁻¹] →ₐ[k] (R : Type u)⟦X⟧) :
    move φ 1 (ofAlgHom ψ) = ofAlgHom ((PowerSeries.mapAlgHom φ.hom).comp ψ) := by
  rw [← DiscChange.disc_ofUnit_one]
  exact DiscFrame.ext (one_mul _) (one_mul _)

variable (k H) in
/-- **The algebra of frames**: they are its points, it is connected, and it contracts to a smooth
one. -/
theorem exists_frameAlgebra [IsAlgClosed k] [CharZero k] [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] :
    ∃ B : CommAlgCat.{u} k, ContractsToSmooth k B ∧ ConnectedSpace (PrimeSpectrum B) ∧
      ∃ e : ∀ R : CommAlgCat.{u} k, (B ⟶ R) → DiscFrame k H R, (∀ R, Function.Bijective (e R)) ∧
        ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (γ : B ⟶ R), e S (γ ≫ φ) = move φ 1 (e R γ) := by
  have := smooth_laurentPolynomial k H
  have : IsDomain H := isDomain_of_connectedSpace k H
  obtain ⟨B, _, _, hB, hc, e, he⟩ := exists_arcAlgebra k H[T;T⁻¹]
  exact ⟨.of k B, hB, hc, fun R γ => ofAlgHom (e R γ.hom), fun R => bijective_ofAlgHom.comp
    ((e R).bijective.comp ConcreteCategory.homEquiv.bijective), fun φ γ =>
      (congrArg ofAlgHom (he φ.hom γ.hom)).trans (move_ofAlgHom φ _).symm⟩

/-- Changes of frames over one algebra are bijective. -/
theorem bijective_along {c : DiscChange R R} (hc : c.base = 𝟙 R) (s : DiscFrame k H R) :
    Function.Bijective (along c s) := by
  obtain ⟨d, -, hcd, hdc⟩ := DiscChange.exists_inverse hc
  let t : DiscFrame k H R := along d 1 ⟨s.factor⁻¹, s.arc⁻¹⟩
  have h : along d t s = 1 := by
    refine DiscFrame.ext ((congrArg (· * _) (one_mul _)).trans ?_)
      ((congrArg (· * _) (one_mul _)).trans ?_) <;>
    exact (map_mul _ _ _).symm.trans ((congrArg _ (inv_mul_cancel _)).trans (map_one _))
  have h' : along c s t = 1 := by
    rw [along_along, hdc, along_one]
    exact DiscFrame.ext (mul_inv_cancel _) (mul_inv_cancel _)
  exact Function.bijective_iff_has_inverse.2 ⟨along d t,
    fun _ => by rw [along_along, hcd, h, id_along], fun _ => by rw [along_along, hdc, h', id_along]⟩

/-- A change after one over an algebra. -/
theorem move_id_move (φ : R ⟶ S) (r : DiscFrame k H S) (s t : DiscFrame k H R) :
    move φ r (move (𝟙 R) s t) = move (𝟙 S) (move φ r s) (move φ 1 t) := by
  rw [move_move, move_move, move_one, Category.id_comp, Category.comp_id]

end DiscFrame

namespace FramedChain

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ}

/-- Maps of framed chains keep the frame. -/
theorem frameOf_chain {P Q : FramedChain k H n} (f : P ⟶ Q) :
    LoopChain.frameOf 0 ((chain k H n).map f) = 1 :=
  DiscFrame.ext (DiscChange.factor_ofUnit _ 1) (LoopChain.eq_arc _ (by
    change ArcGroup.toLoopGroup k H Q.base 1 =
      1⁻¹ * 1 * (DiscChange.ofUnit (Hom.base f) 1).loops H 1
    rw [map_one, map_one, inv_one, mul_one, mul_one]))

/-- Maps of chains that keep the frames are maps of framed chains. -/
theorem exists_map_chain_eq {P Q : FramedChain k H n}
    (χ : (⟨P.base, Fin.cons 1 P.loop⟩ : LoopChain k H (Fin (n + 1))) ⟶
      ⟨Q.base, Fin.cons 1 Q.loop⟩) (h : LoopChain.frameOf 0 χ = 1) :
    ∃ f : P ⟶ Q, (chain k H n).map f = χ := by
  obtain ⟨c, s, hi⟩ := χ
  have hc : DiscChange.ofUnit c.base 1 = c := DiscChange.ext_factor rfl
    ((DiscChange.factor_ofUnit _ 1).trans (congrArg DiscFrame.factor h).symm)
  have hs : 1 = s := by
    have h' := (congrArg (ArcGroup.toLoopGroup k H Q.base) (congrArg DiscFrame.arc h)).symm.trans
      (LoopChain.toLoopGroup_arc _ 0)
    change ArcGroup.toLoopGroup k H Q.base 1 = 1⁻¹ * s * c.loops H 1 at h'
    rwa [map_one, map_one, inv_one, one_mul, mul_one] at h'
  subst hs
  refine ⟨⟨c.base, fun i => ?_⟩, LoopChain.Hom.ext hc rfl⟩
  have h' := hi i.succ
  rw [mul_one, ← hc] at h'
  exact h'

/-- Chains with a frame of the first bundle are isomorphic to framed ones. -/
theorem exists_hom_chain (z : LoopChain k H (Fin (n + 1))) (s : DiscFrame k H z.base) :
    ∃ (P : FramedChain k H n) (χ : (⟨P.base, Fin.cons 1 P.loop⟩ : LoopChain k H (Fin (n + 1))) ⟶ z),
      IsIso (LoopChain.Hom.change χ).base ∧ LoopChain.frameOf 0 χ = s := by
  obtain ⟨d, -, -, hd⟩ := DiscChange.exists_inverse
    (rfl : (DiscChange.ofUnit (𝟙 z.base) s.factor).base = 𝟙 z.base)
  let g := z.loop 0 * ArcGroup.toLoopGroup k H z.base s.arc
  let P : FramedChain k H n := ⟨z.base, fun i => d.loops H (g⁻¹ * z.loop i.succ)⟩
  have h₀ : ArcGroup.toLoopGroup k H z.base s.arc =
      (z.loop 0)⁻¹ * g * (DiscChange.ofUnit (𝟙 z.base) s.factor).loops H 1 := by
    rw [map_one, mul_one, inv_mul_cancel_left]
  have hi (i : Fin n) : (z.loop i.succ)⁻¹ * g *
      (DiscChange.ofUnit (𝟙 z.base) s.factor).loops H (P.loop i) = 1 := by
    rw [← DiscChange.loops_comp, hd, DiscChange.loops_id]
    group
  exact ⟨P, ⟨DiscChange.ofUnit (𝟙 z.base) s.factor, g, Fin.cases ⟨s.arc, h₀⟩ fun i =>
    (hi i).symm ▸ one_mem _⟩, IsIso.id z.base,
      DiscFrame.ext (DiscChange.factor_ofUnit _ _) (LoopChain.eq_arc _ h₀)⟩

variable (k H n) in
/-- Framed chains as chains with a frame of the first bundle. -/
def toElements : (framedChains k H n).toBasedCategory ⥤ᵇ
    (elementsPrestack (loopPrestack k H (Fin (n + 1)))
      (LoopChain.framesAt k H 0)).toBasedCategory where
  toFunctor :=
    { obj := fun P => ⟨(chain k H n).obj P, (1 : DiscFrame k H P.base)⟩
      map := fun f => CategoryOfElements.homMk _ _ ((chain k H n).map f)
        ((DiscFrame.move_one _ _).trans (frameOf_chain f))
      map_id := fun P => CategoryOfElements.ext _ _ _ ((chain k H n).map_id P)
      map_comp := fun f g => CategoryOfElements.ext _ _ _ ((chain k H n).map_comp f g) }
  w := rfl

instance isEquivalence_toElements : (toElements k H n).toFunctor.IsEquivalence where
  faithful := ⟨fun h => Hom.ext (congrArg (fun m => (LoopChain.Hom.change m.1).base) h)⟩
  full := ⟨fun {P Q} m => (exists_map_chain_eq (P := P) (Q := Q) m.1
    ((DiscFrame.move_one _ _).symm.trans m.2)).imp fun _ hf => CategoryOfElements.ext _ _ _ hf⟩
  essSurj := ⟨fun z => by
    obtain ⟨P, χ, hχ, h⟩ := exists_hom_chain z.1 z.2
    let E := elementsPrestack (loopPrestack k H (Fin (n + 1))) (LoopChain.framesAt k H 0)
    let m : (toElements k H n).obj P ⟶ z :=
      CategoryOfElements.homMk _ _ χ ((DiscFrame.move_one _ _).trans h)
    have : IsIso (E.p.map m) := hχ
    have := E.isStronglyCocartesian m
    have := Functor.IsStronglyCocartesian.isIso_of_base_isIso E.p (E.p.map m) m
    exact ⟨P, ⟨asIso m⟩⟩⟩

end FramedChain

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] {n : ℕ}

/-- **Maps of crystals on chains are those on framed chains.** -/
theorem bijective_hoPullback_framedToLoops
    {𝒩 : Set ((QCoh (framedChains k H n).deRham : SSet.{u + 1}) _⦋0⦌)}
    (hsum : ∀ (J : Type u) (N : J → (QCoh (framedChains k H n).deRham : SSet.{u + 1}) _⦋0⦌)
      (N' : (QCoh (framedChains k H n).deRham : SSet.{u + 1}) _⦋0⦌), (∀ j, N j ∈ 𝒩) →
        (∃ c : ∀ j, hoObj (N j) ⟶ hoObj N',
          Nonempty (Limits.IsColimit (Limits.Cofan.mk (hoObj N') c))) → N' ∈ 𝒩)
    (hloop : ∀ N N', N ∈ 𝒩 → InfinityCat.IsSuspension _ N' N → N' ∈ 𝒩)
    {M N : (QCoh (loopPrestack k H (Fin (n + 1))).deRham : SSet.{u + 1}) _⦋0⦌}
    (hM : (dmodPullback (framedToLoops k H n)).app _ M ∈ leftOrthogonal _ 𝒩)
    (hN : (dmodPullback (framedToLoops k H n)).app _ N ∈ 𝒩) :
    Function.Bijective ((hoPullback (framedToLoops k H n)).map : (hoObj M ⟶ hoObj N) → _) := by
  obtain ⟨B, hB, _, e, he, hnat⟩ := DiscFrame.exists_frameAlgebra k H
  exact bijective_hoPullback_comp_elementsProj (P := loopPrestack k H (Fin (n + 1)))
    (LoopChain.framesAt k H 0) (fun x _ p => ⟨x, 𝟙 x, ⟨(1 : DiscFrame k H x.base)⟩,
      RingHom.Smooth.id _, p, congrFun PrimeSpectrum.comap_id p⟩) B hB
    (fun b s γ => DiscFrame.move (𝟙 _) s (e _ γ))
    (fun b s => (DiscFrame.bijective_along rfl s).comp (he _))
    (fun m s γ => (DiscFrame.move_id_move _ _ _ _).trans
      (congrArg (DiscFrame.move _ _) (hnat _ _).symm))
    (r := FramedChain.toElements k H n) (isEquivalence_dmodPullback_of_isEquivalence _)
    hsum hloop hM hN

end SatakeTheory.OneLabel

end
