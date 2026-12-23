import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.FramedZeros
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LiftedPairs
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairLoops
import Canon.Lemmas.MainEquivalence.Push.LiftedPushes

/-!
# The loops of pairs over two bundles with a push

Let a bundle for the Borel subgroup and its push have the same push as another bundle. The first and
the last bundle give a family of pairs of bundles for the reductive group. Over a smooth domain, and
after an extension of it, the members of these pairs differ by translations times loops of the
unipotent radical.

## Main result

* `SatakeTheory.MainEquivalence.exists_loops_of_familyProduct`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral HopfAlgebra DerivedGeometry
open AlgebraicGeometry.SchemeTorsor (MapOver)
open MainEquivalence MainEquivalence.PartialBundle TensorProduct
open SatakeTheory.OneLabel SatakeTheory.OpenWindow
open LanglandsTheory.BunPicard (inducedFunctor inducedAlong)
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

section Triangles

variable {C : Type*} [Category* C] {A A₁ A₂ B D F : C} {u : A ⟶ B} {e : B ⟶ D} {γ : D ⟶ F}
  {ω : A₂ ≅ F}

private theorem eq_comp_of_iso {A₀ : C} {m : A₀ ⟶ A₂} {α : A₀ ⟶ A₁} {ρ : A₁ ⟶ A}
    (h : m ≫ ω.hom = α ≫ ρ ≫ (u ≫ e) ≫ γ) : m = (α ≫ ρ) ≫ u ≫ e ≫ γ ≫ ω.inv := by
  rw [← Category.comp_id m, ← ω.hom_inv_id, reassoc_of% h]
  simp

private theorem comp_eq_comp_of_iso {Y Y' Z Z' : C} {m' : Y ⟶ Y'} {m₂ : Y' ⟶ A₂} {p' : Y' ⟶ Z'}
    {w : Z' ⟶ D} (h : m₂ ≫ ω.hom = p' ≫ w ≫ γ) {p : Y ⟶ Z} {m : Z ⟶ Z'} (h₂ : m' ≫ p' = p ≫ m)
    {α : Z ⟶ A₁} {ρ : A₁ ⟶ A} (h₁ : m ≫ w = α ≫ ρ ≫ u ≫ e) :
    m' ≫ m₂ = (p ≫ α ≫ ρ) ≫ u ≫ e ≫ γ ≫ ω.inv := by
  rw [← Category.comp_id m₂, ← ω.hom_inv_id, reassoc_of% h, reassoc_of% h₂, reassoc_of% h₁]
  simp

end Triangles

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {ι : Type u} {D : CellDatum k H ι Λ (Λ →+ ℤ)}
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus)
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {S : CommAlgCat.{u} k} {c₁ c c₀ : Contraction P.borelGroup}
  {c₁' c' c₀' : Contraction P.torusGroup} (hc₁' : c₁'.act = snd _ _) (hc₀' : c₀'.act = snd _ _)
  (hc₀ : c₀.IsCompatible c₀' (groupMap r)) {ν₁ ν₀ : Λ →+ ℤ} (hcν₁ : c₁.cocharacter =
    groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν₁).comp P.torusRestriction))
  (hcν₀ : c₀.cocharacter =
    groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν₀).comp P.torusRestriction))
  {V V₀ V₁ : BunPoint X P.torusGroup} {t : TypePush c' V V₀} {t₀ : TypePush c₀' V₀ V₁}
  [IsIso t.base] [IsIso t₀.base] {h' : c₁'.IsComposite c' c₀'}
  {l : MapOver (X ◁ (algSpec (.of k)).map t.base.op) t.line t₀.line}
  {hl : l.hom ≫ t₀.sec.toFun = t.sec.toFun}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  (r₁ : (t.trans h' t₀ l hl).SectionMap s) (r₀ : t₀.SectionMap s) [IsIso r₁.base] [IsIso r₀.base]
  {E₁ : BundlesOfType X (groupMap r) V₁} {g : E₁.right.algebra ⟶ S}
  (hg₁ : ∀ {E : BundlesOfType X (groupMap r) V} (p : (t.trans h' t₀ l hl).Push c₁ E E₁),
    g ≫ r₁.base ≫ E.hom.map = p.base)
  (hg₀ : ∀ {E : BundlesOfType X (groupMap r) V₀} (p : t₀.Push c₀ E E₁),
    g ≫ r₀.base ≫ E.hom.map = p.base)
  {L : StackLine (bunStack X (hopfGroup k H))}
  {R : BunPoint X P.borelGroup ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.borelInclusion)

include hev htor hr hc₁' hc₀' hc₀ hcν₁ hcν₀ in
/-- **The loops of pairs in a product of families of bundles with a push.** Let the bundle `y` be
the push of `z`. A pair over a smooth domain, with a map from the family that `z` and `z₀` give, has
an extension over which the two bundles differ, at framed points, by translations times loops of the
unipotent radical. If these loops are arcs, then `y` and `z₀` have a common base change there. -/
theorem exists_loops_of_familyProduct [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    (hgt : E₁.hom.map ≫ g ≫ r₁.base = (t.trans h' t₀ l hl).base)
    (hgt₀ : E₁.hom.map ≫ g ≫ r₀.base = t₀.base) {m : ℕ} (hs : s.HasDegree m)
    (h : c₁.IsComposite c c₀)
    {z : ((t.trans h' t₀ l hl).pushPrestack c₁ E₁).obj} {y z₀ : (t₀.pushPrestack c₀ E₁).obj}
    (p : t.Push c z.1 y.1) (hp : p.trans h y.2 = z.2)
    (a : FamilyProduct (r₁.rootedPair hg₁ i z) (r₀.rootedPair hg₀ i z₀))
    {b : (rootedPairsOff L s.partToBase s.partToCurve).obj} (v : a.pair ⟶ b)
    [Algebra.Smooth k b.fst.point.fst.algebra] [IsDomain b.fst.point.fst.algebra] :
    ∃ (d : (rootedPairsOff L s.partToBase s.partToCurve).obj) (e : b ⟶ d) (J : Type u)
      (_ : Fintype J) (n : J → ℕ) (F : J → FramedPoint d.fst.point.fst)
      (u : J → LoopGroup k H d.fst.point.fst.algebra),
      Algebra.Smooth k d.fst.point.fst.algebra ∧ IsDomain d.fst.point.fst.algebra ∧
      Function.Injective e.fst.point.fst.map.hom ∧ (∀ j, 0 < n j) ∧
      AreApart (fun j => (F j).point) ∧
      (s.pullback (X ◁ (algSpec (.of k)).map (rootStructure d.fst).op)).HasZeros
        (fun i : Σ j, Fin (n j) => (F i.1).point) ∧
      (∀ j, ∀ a ∈ P.radical, (u j).val.ofConv a = 0) ∧
      HasLoops (f := rootStructure d.fst) (g := rootStructure d.snd) d.iso.hom F
        (fun j => (DiscChange.ofUnit d.iso.hom.map 1).loops H
          ((constantLoop k H d.fst.point.fst.algebra (P.loopPoint (n j • (ν₁ - ν₀))))⁻¹ * u j)) ∧
      ((∀ j, u j ∈ (ArcGroup.toLoopGroup k H d.fst.point.fst.algebra).range) →
        ∃ (w : (t₀.pushPrestack c₀ E₁).obj) (f : y ⟶ w) (n : z₀ ⟶ w)
          (ε : b.fst.point.fst.algebra ⟶ w.1.right.algebra), Nontrivial w.1.right.algebra ∧
          f.1.right.map = (p.base ≫ (i.inv.app z.1.right).map ≫ a.fromLeft) ≫
            v.fst.point.fst.map ≫ ε ∧
          n.1.right.map = ((i.inv.app z₀.1.right).map ≫ a.fromRight) ≫
            v.fst.point.fst.map ≫ ε) := by
  obtain ⟨⟨A, T⟩, φ, e, J, _, n, F, h₁, h₂, h₃, he, hn, hF, hz, hs'⟩ :=
    hs.exists_framedPoints (H := H ⧸ P.borel) (P := E₁.right) g (rootStructure b.fst)
  obtain ⟨d, μ, hμ⟩ := (rootedPairsOff L s.partToBase s.partToCurve).exists_lift b e
  obtain rfl : d.fst.point.fst.algebra = A := @IsHomLift.codomain_eq _ _ _ _
    (rootedPairsOff L s.partToBase s.partToCurve).p _ _ _ _ _ μ hμ
  have hμ' : μ.fst.point.fst.map = e := (@IsHomLift.fac' _ _ _ _
    (rootedPairsOff L s.partToBase s.partToCurve).p _ _ _ _ _ μ hμ).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have hd : rootStructure b.fst ≫ e = rootStructure d.fst :=
    hμ' ▸ PartialBundle.Hom.base_map ((restrictRoots L s.partToBase s.partToCurve).map μ.fst)
  obtain ⟨Z, m₁, w, hw, Z₀, m₀, w₀, hw₀, hiw, hiw₀, e₁, e₀, hγ⟩ :=
    exists_pushes_of_hom r₀ hg₀ i r₁ hg₁ a (v ≫ μ)
  obtain ⟨Y, m', p', hp', hp'', e₂⟩ := p.exists_baseChange_trans h hp m₁
  let E : BundlesOfType X (groupMap r) V₁ :=
    StructuredArrow.mk (E₁.hom ≫ (inducedFunctor X (groupMap r)).map φ)
  let mE : E₁ ⟶ E := StructuredArrow.homMk φ rfl
  let γ : restriction (p := s.partToBase) s.partToCurve d.fst.point.fst (rootStructure d.fst) ⟶
    restriction s.partToCurve d.snd.point.fst (rootStructure d.snd) := d.iso.hom
  have : IsIso γ.map := ((partialBundles s.partToBase (hopfGroup k H)).p.mapIso
    d.iso).isIso_hom
  let θ : d.fst.point.fst.algebra ≅ d.fst.point.fst.algebra := Iso.refl _
  have hθ : rootStructure b.fst ≫ e = rootStructure d.fst ≫ θ.inv :=
    hd.trans (Category.comp_id _).symm
  have hz' : (s.pullback (X ◁ (algSpec (.of k)).map (rootStructure d.fst ≫ θ.inv).op)).HasZeros
      fun i : Σ i, Fin (n i) => (F i.1).point := by
    rw [← hθ]
    exact hz
  have hs'' : ∀ j, (F j).HasOrder (H := H ⧸ P.borel) (AlgHom.id k _)
      (s.pullback (X ◁ (algSpec (.of k)).map (rootStructure d.fst ≫ θ.inv).op)) (n j) := by
    rw [← hθ]
    exact hs'
  obtain ⟨K, u, hK, hu, hl, hu'⟩ := exists_hasLoops_of_pushPair hev htor hr hc₁' hc₀' hc₀ hcν₁ hcν₀
    r₁ r₀ hH hgt hgt₀ p' Y.2 h hp'' (p₀ := Z₀.2) (γ := γ) (hw := hw) (hw₀ := hw₀) (h₁ := hg₁ Z.2)
      (h₀ := hg₀ Z₀.2) hγ mE θ ((Category.comp_id _).trans (h₁.symm.trans (congrArg (g ≫ ·) hd)))
        (F := F) (n := n) hF hz' hs''
  have hK' (j : J) : (K j).point = (F j).point := (hK j).trans
    ((congrArg (· ≫ (F j).point) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp _))
  refine ⟨d, μ, J, inferInstance, n, K, u, h₂, h₃, ?_, hn, ?_, ?_, hu, ?_, fun hj => ?_⟩
  · rw [hμ']
    exact he
  · rw [funext hK']
    exact hF
  · rw [funext fun i : Σ j, Fin (n j) => hK' i.1, ← hd]
    exact hz
  · refine (congrArg (HasLoops (f := rootStructure d.fst) (g := rootStructure d.snd) d.iso.hom K)
      (funext fun j => ?_)).mp hl
    congr 1
  · obtain ⟨m₂, hm, hm'⟩ := hu' hj
    let ω : Z₀.1.right.algebra ≅ d.snd.point.fst.algebra := @asIso _ _ _ _ w₀.map hiw₀
    let δ : d.fst.point.fst.algebra ≅ d.snd.point.fst.algebra := @asIso _ _ _ _ γ.map this
    refine ⟨Z₀, m' ≫ ⟨m₂, hm'⟩, m₀, μ.fst.point.fst.map ≫ δ.hom ≫ ω.inv, ?_, ?_, ?_⟩
    · exact (ω.hom ≫ δ.inv).hom.toRingHom.domain_nontrivial
    · exact comp_eq_comp_of_iso hm e₂ e₁
    · exact eq_comp_of_iso e₀

end SatakeTheory.MainEquivalence

end
