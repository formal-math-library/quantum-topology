import Canon.Lemmas.MainEquivalence.Centre.DeterminantLine
import Canon.Lemmas.MainEquivalence.Centre.GluingMatrix
import Canon.Lemmas.MainEquivalence.Centre.Proofs.GerbeAction
import Canon.Lemmas.MainEquivalence.Centre.RootedSelfProducts
import Canon.Lemmas.MainEquivalence.Centre.UniversalAutomorphism
import Canon.Lemmas.MainEquivalence.Chart.GluedSections
import Canon.Lemmas.MainEquivalence.Gluing.GluedSelfProduct
import Canon.Lemmas.MainEquivalence.Groups.SimplyConnectedTypeA
import Canon.Lemmas.MainEquivalence.Lines.SelfCoproduct
import Canon.Lemmas.MainEquivalence.VacuumFibre.SimpleRootSections

/-!
# Automorphisms of a bundle whose unipotent part does not split

Let `G` be simply connected of type `A`, and let a bundle of its Borel subgroup have the torus
bundle `ρ(ω)` and simple classes that are all nonzero.  Then the automorphisms of a square root at
the bundle of `G` are the product of the centre of `G`, the signs and an affine space.

## Main results

* `SatakeTheory.MainEquivalence.point_gerbeAction`, `SatakeTheory.MainEquivalence.root_gerbeAction`: the
  action of the centre and the signs.
* `MainEquivalence.exists_selfCoproduct`: the automorphisms.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor TensorProduct HopfAlgebra LanglandsStatement ClassicalLanglands
  DerivedGeometry
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X F G : Over (Spec (CommRingCat.of k))} [GrpObj F] [GrpObj G]
  {j : F ⟶ G} [IsMonHom j] (hj : IsCentralPoint j) {L : StackLine (bunStack X G)}
  (hL : ∀ z, bunCentre hj z ∈ lineStabiliser L)

/-- The action on the bundle of a square root. -/
theorem point_gerbeAction (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F) (ε : ℤˣ)
    (x : SquareRootPoint L) :
    ((gerbeAction hj hL (z, ε)).1.app x).point = (bunCentre hj z).1.app x.point := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact Category.id_comp _
  · exact Category.id_comp _

/-- The action on the root. -/
theorem root_gerbeAction (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F) (ε : ℤˣ)
    (x : SquareRootPoint L) (δ : x.root) : ((gerbeAction hj hL (z, ε)).1.app x).root δ = ε • δ := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact (one_smul _ _).symm
  · exact ((Units.neg_smul 1 δ).trans (congrArg _ (one_smul _ δ))).symm

end SatakeTheory.MainEquivalence

namespace MainEquivalence

open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)
open SatakeTheory.MainEquivalence (bunCentre gerbeAction curveGenus bunCentre_mem_lineStabiliser
  point_gerbeAction root_gerbeAction)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ} {m : ℕ} {α : Fin m → Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup X} (w : TorusFrame F)
  [IsMonHom (algHomEquivSpec (P.centreHom : H →ₐ[k] AddMonoidAlgebra k (Λ ⧸ AddSubgroup.closure
    P.simpleRoots)))] (hj : IsCentralPoint (algHomEquivSpec (P.centreHom : H →ₐ[k]
      AddMonoidAlgebra k (Λ ⧸ AddSubgroup.closure P.simpleRoots))))
  {L : StackLine (bunStack X (hopfGroup k H))} (hL : IsDetLine L)

open scoped Classical in
/-- **The automorphisms of a square root** at a bundle with nonzero simple classes: central points,
signs and an affine space. -/
theorem exists_selfCoproduct (hG : IsReductive k H) (hα : IsTypeA P α)
    (hP : AddSubgroup.closure P.positiveCoroots = ⊤) {θ : X.left.Modules}
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hF : IsRhoTorsor P.toBorelTorus θ F) (hX : 1 ≤ curveGenus X)
    {ι : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} (U : RootDecomposition P.torus D.P)
    (hD : D.torus = P.torus) (c : w.RootCocycles D)
    {ξ : Fin c.number → k} (hξ : ∀ i, ∃ l, D.P.root (c.index l) = α i ∧ ξ l ≠ 0)
    {a : BunUnipotentPoint P.toBorelTorus X F}
    (ha : w.IsGluedBy a (w.gluing D c.index c.value fun l => algebraMap k _ (ξ l)))
    {x : SquareRootPoint L} (hax : x.point = a.groupPoint)
    (hx : Function.Bijective (algebraMap k ((squareRootGerbe L).p.obj x))) :
    ∃ (r : ℕ) (d : (squareRootGerbe L).obj) (n n' : (x : (squareRootGerbe L).obj) ⟶ d)
      (φ : (squareRootGerbe L).p.obj d ≃ₐ[k] ((𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
        hopfGroup k (AddMonoidAlgebra k (Λ ⧸ AddSubgroup.closure P.simpleRoots))) × ℤˣ →
          MvPolynomial (Fin r) k)),
      (∀ {z : (squareRootGerbe L).obj} (f g : (x : (squareRootGerbe L).obj) ⟶ z), ∃! t : d ⟶ z,
        n ≫ t = f ∧ n' ≫ t = g) ∧
      ∀ γ (i : d ⟶ x), n ≫ i = 𝟙 (x : (squareRootGerbe L).obj) → n' ≫ i = (gerbeAction hj
        (fun z => bunCentre_mem_lineStabiliser hj z hL) γ).1.app x →
          ((squareRootGerbe L).p.map i).hom (φ.symm (Pi.single γ 1)) = 1 := by
  obtain ⟨e, χ, he, hχ, hf⟩ := exists_equiv_specialLinear hG hα hP
  obtain ⟨p, hn, hne, hγ⟩ := exists_matrix_of_gluing e he hα hχ w U hD c hξ
  let t (i : Fin (m + 1)) : w.curve.Aˣ := w.point.toHomUnits (ofAdd (χ i))
  have ht (i : Fin m) : ((t i.castSucc / t i.succ : w.curve.Aˣ) : w.curve.A) =
      w.point (ofAdd (α i)) := by
    rw [← hχ, ofAdd_sub, ← MonoidHom.coe_toHomUnits, map_div]
  obtain ⟨r, V, hV, hz⟩ := exists_isUniversal_of_flag e he hα hχ (t := t) hγ hn
    (by simpa only [ht] using hne) (by
      simp only [ht]
      exact fun i => exists_section_simpleRoot w hG hθω hF hX (hα.range_eq ▸ ⟨i, rfl⟩)) hf
  obtain ⟨R, hR⟩ : ∃ R : Restriction w.cover x.point, R.family.IsGluedBy
      (pointsMap k H (Algebra.TensorProduct.includeRight : _ →ₐ[k] x.point.algebra ⊗[k] _)
        ((List.ofFn fun l => D.x (c.index l) (ξ l • c.value l)).prod * D.tor w.point)) := by
    rw [hax]
    refine ⟨restriction w.cover a.groupPoint, ?_⟩
    convert ha.isGluedBy_family _ using 1
    rw [map_mul, D.map_tor, map_list_prod, List.map_ofFn]
    refine congrArg (List.prod · * _) (congrArg List.ofFn (funext fun l => ?_))
    refine (D.map_x _ _ _).trans (congrArg (D.x _) ?_)
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  obtain ⟨b, m₁, m₂, φ, hb, hb'⟩ := exists_coproduct_of_isGluedBy hj hx R hR hV
  have hb₁ z (i : b ⟶ x.point) (hi : m₁ ≫ i = 𝟙 x.point)
      (hi' : m₂ ≫ i = (bunCentre hj z).1.app x.point) :
      i.map.hom (φ.symm (Pi.single z 1)) = 1 := by
    obtain ⟨θ, h, h'⟩ := hb' z i hi hi'
    rw [h, hz z θ h', map_one]
  obtain ⟨d, n, n', ψ, hd, hd'⟩ := exists_coproduct_squareRootPoint
    (isUnit_iff_ne_zero.2 (two_ne_zero (α := k))) hb (map_eq_map_of_coproduct (L := L) hx hb φ
      (ρ := fun z => ⟨bunCentre hj z, bunCentre_mem_lineStabiliser hj z hL⟩) hb₁)
  refine ⟨r, d, n, n', ψ.trans ((AlgEquiv.piCongrRight fun _ => φ).trans
    { toFun f p := f p.2 p.1
      invFun f ε z := f (z, ε)
      map_mul' _ _ := rfl
      map_add' _ _ := rfl
      commutes' _ := rfl }), hd, ?_⟩
  rintro ⟨z, ε⟩ i hi hi'
  obtain ⟨s, ⟨hs, hs'⟩, -⟩ := hb (𝟙 x.point) ((bunCentre hj z).1.app x.point)
  refine (hd' i s ε (hs.trans (congrArg SquareRootPoint.Hom.point hi).symm)
    (hs'.trans ((point_gerbeAction hj _ z ε x).symm.trans
      (congrArg SquareRootPoint.Hom.point hi').symm)) (fun δ => ?_) _).trans ?_
  · rw [hi, hi']
    exact root_gerbeAction hj _ z ε x δ
  · refine Eq.trans (congrArg (s.map.hom ∘ φ.symm) (funext fun z' => ?_)) (hb₁ z s hs hs')
    simp [Pi.single_apply]

end MainEquivalence

end
