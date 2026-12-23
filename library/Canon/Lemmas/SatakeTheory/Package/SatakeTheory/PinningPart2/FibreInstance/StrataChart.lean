import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.FibreInstance.CellChart

/-!
# The embedded product over a stratum of Iwahori cells

A stratum of level `M + N` whose closed points are the classes of an Iwahori cell in the closure of
the orbit of a `θ` bounded at level `N` lies in an affine open over which the moved slice data are
an embedded product: the cell is a coordinate subspace of translates of level `N`.

## Main results

* `SatakeTheory.exists_cellEmbedding_stratum`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.MatrixRealisation
  SatakePackage.LanglandsStatement.MatrixRealisation LanglandsSatake

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient smooth_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) (P : BorelTorus k H X)
  (ρ : MatrixRealisation k H) {M N : ℕ} {θ : X →+ ℤ} (hbθ : ρ.IsBounded N (P.loopPoint θ))

include hG hbθ in
/-- **The embedded product over an Iwahori stratum** in the closure of the orbit of `θ`: open in
pairs, over an affine open holding the stratum, a product for twisted pairs and for twisted
products of Satake modules. -/
theorem exists_cellEmbedding_stratum {l : X →+ ℤ}
    (hl : P.grassmannianPoint l ∈ closure (P.arcOrbit θ))
    {Z : Set (ρ.latticeAmbient (M + N) k).left} (hZ : IsLocallyClosed Z)
    (hcl : ∃ (ι : Type u) (_ : Finite ι) (D : CellDatum k H ι X (X →+ ℤ)) (b : D.P.Base)
      (F : RootDecomposition P.torus D.P) (_ : D.P.IsReduced),
      (∀ x l, D.P.toLinearMap x l = l x) ∧ D.torus = P.torus ∧ D.root = F.rootCurve ∧
      Z ∩ closedPoints (ρ.latticeAmbient (M + N) k).left = ρ.levelPoints (M + N)
        (loopQuotientPoint k H (CommAlgCat.of k k) '' (D.iwahoriDatum b).cell l)) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra.Smooth k S)
      (_ : Smooth (parameterSpace (k := k) S).hom)
      (_ : PreconnectedSpace (parameterSpace (k := k) S).left)
      (u : parameterSpace (k := k) S ⟶ ρ.latticeAmbient (M + N) k) (_ : IsOpenImmersion u.left)
      (e : ρ.latticeAmbient M k ⟶ ρ.latticeAmbient (M + N) k) (_ : IsClosedImmersion e.left)
      (j : parameterSpace (k := k) S ⨯ ρ.latticeAmbient (M + N) k ⟶
        ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k) (_ : IsOpenImmersion j.left),
      Z ⊆ Set.range u.left ∧
      j ≫ prod.fst = prod.fst ≫ u ∧
      Set.range j.left = (prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶
        _).left ⁻¹' Set.range u.left ∧
      (∀ (C : Set (ρ.latticeAmbient (M + N) k).left) (D₀ : Set (ρ.latticeAmbient M k).left)
          (K : Set (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k).left),
        IsLocallyClosed C → C ⊆ closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) →
        IsClosed D₀ → D₀ ⊆ closure (ρ.loopClosedPoint M '' {g | ρ.IsBounded M g}) → IsClosed K →
        (∀ y : LoopGroup k H k, ρ.IsBounded N y → ρ.loopClosedPoint (M + N) y ∈ C →
          ∀ x : baseOver k k ⟶ ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k,
            x ≫ prod.fst = ρ.loopPoint (M + N) y →
            (x.left (IsLocalRing.closedPoint k) ∈ K ↔
              ∃ h : LoopGroup k H k, ρ.IsBounded M h ∧ ρ.loopClosedPoint M h ∈ D₀ ∧
                x = prod.lift (ρ.loopPoint (M + N) y) (ρ.loopPoint (M + N) (y * h)))) →
        j.left ⁻¹' ((prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶
            _).left ⁻¹' C ∩ K) =
          (prod.fst : parameterSpace (k := k) S ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹'
              (u.left ⁻¹' C) ∩
            (prod.snd : parameterSpace (k := k) S ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹'
              (e.left '' D₀)) ∧
      ∀ (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k)))
          (B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient M k))),
        ρ.IsSatakeModule P (M + N) A → IsZeroOn A
          ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
            isClosed_closure.isOpen_compl⟩ →
        ρ.IsSatakeModule P M B →
        Nonempty ((restrictDModules j).obj (((twistedProduct ρ M (M + N)).obj A).obj B) ≅
          ((externalProduct (parameterSpace (k := k) S) (ρ.latticeAmbient (M + N) k)).obj
            ((restrictDModules u).obj A)).obj ((pushforwardDModule e).obj B)) := by
  obtain ⟨ι, _, D, b, F, _, hev, htor, hroot, hcl⟩ := hcl
  have hθne : (ρ.schubertPoints P N θ).Nonempty := ⟨_, P.loopPoint θ, ⟨hbθ, 1, by simp⟩, rfl⟩
  obtain ⟨g, hg, he⟩ := ρ.exists_isBounded_of_mem_closure hG P hθne hl
  have hbl : ρ.IsBounded N (P.loopPoint l) := ρ.isBounded_of_class_eq hG P he hg
  let Fw := fun j => (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some
  obtain ⟨d, p, φ, T, hsub, hloop⟩ := exists_coordinateLocus_iwahori hG Fw D F b hev htor hroot
    (hbl.mono (Nat.le_add_left N M)) hZ hcl
  obtain ⟨S, i₁, i₂, i₃, i₄, i₄', u, i₅, e, i₆, j, i₇, hu, hrest⟩ :=
    exists_cellEmbedding hG Fw hbl φ T hloop
  exact ⟨S, i₁, i₂, i₃, i₄, i₄', u, i₅, e, i₆, j, i₇, hsub.trans hu, hrest⟩

end SatakePackage.SatakeTheory

end
