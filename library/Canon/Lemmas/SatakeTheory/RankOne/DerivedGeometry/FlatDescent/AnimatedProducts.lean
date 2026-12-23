import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductDiagrams
import Canon.Lemmas.DerivedGeometry.FlatDescent.AnimatedDescent
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.FlatDescent.ProductHomology

/-!
# Products of animated algebras from semifree algebras

When semifree algebras model animated algebras, a finite product diagram of animated algebras
comes, up to natural equivalence, from a diagram of semifree algebras whose legs exhibit the
homology at the added object as the product of the homologies at the factors.

## Main results

* `DerivedGeometry.exists_product_of_animated`: the diagram of semifree algebras.
-/

universe v w u

open CategoryTheory SSet Simplicial Limits MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

/-- A fan that differs from a limit fan by isomorphisms is a limit fan. -/
theorem nonempty_isLimit_fan_of_isIso {C : Type w} [Category.{v} C] {ι : Type*} {X X' : C}
    {Y Y' : ι → C} (f : ∀ i, X ⟶ Y i) (f' : ∀ i, X' ⟶ Y' i) (a : X' ⟶ X) (ha : IsIso a)
    (b : ∀ i, Y' i ⟶ Y i) (hb : ∀ i, IsIso (b i)) (h : ∀ i, a ≫ f i = f' i ≫ b i)
    (hf : Nonempty (IsLimit (Fan.mk X f))) : Nonempty (IsLimit (Fan.mk X' f')) := by
  obtain ⟨L⟩ := hf
  have := ha
  refine ⟨Fan.IsLimit.mk _
    (fun s => L.lift (Fan.mk s.pt fun i => s.proj i ≫ b i) ≫ CategoryTheory.inv a)
    (fun s i => ?_) fun s m hm => ?_⟩
  · have hfac : L.lift (Fan.mk s.pt fun i => s.proj i ≫ b i) ≫ f i = s.proj i ≫ b i :=
      L.fac _ ⟨i⟩
    have := hb i
    rw [← cancel_mono (b i), Category.assoc]
    show _ ≫ f' i ≫ b i = _
    rw [← h, Category.assoc, IsIso.inv_hom_id_assoc, hfac]
  · rw [← cancel_mono a, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    refine L.hom_ext fun ⟨i⟩ => ?_
    show (m ≫ a) ≫ f i = L.lift (Fan.mk s.pt fun i => s.proj i ≫ b i) ≫ f i
    rw [show L.lift (Fan.mk s.pt fun i => s.proj i ≫ b i) ≫ f i = s.proj i ≫ b i from
      L.fac _ ⟨i⟩,
      Category.assoc, h, ← Category.assoc, ← hm i]
    rfl

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The object added to a family, as a vertex. -/
abbrev productVertex (n : ℕ) : (nerve (ProductShape.{u} n)ᵒᵖ) _⦋0⦌ :=
  nerveEquiv.symm (op (WithTerminal.star : ProductShape n))

/-- The arrow to a factor of a product, as a simplex. -/
abbrev productEdge {n : ℕ} (i : Fin n) : (nerve (ProductShape.{u} n)ᵒᵖ) _⦋1⦌ :=
  (nerve.edgeMk (Quiver.Hom.op ((productShapeCofan.{u} n).inj ⟨i⟩))).edge

/-- A finite product diagram of animated algebras is, up to natural equivalence, the image of a
diagram of semifree algebras whose legs are jointly bijective on homology. -/
theorem exists_product_of_animated (hT : InfinityCat.IsEquivalence (toAnimated k)) {n : ℕ}
    {F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k} (hF : IsProductDiagram F) :
    ∃ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (T : Fin n → {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : ∀ i, R.1 ⟶ (T i).1)
      (Y : nerve (ProductShape.{u} n)ᵒᵖ ⟶ DGAlgebra k),
      Y.app (op ⦋0⦌) (productVertex n) = algebraVertex R ∧
        (∀ i, Y.app (op ⦋1⦌) (productEdge i) = (algebraEdge (φ i)).edge) ∧
        (∀ d, Function.Bijective fun c i => CommDGAlgCat.homologyModuleMap (φ i) d c) ∧
        AreNaturallyEquivalent (Y ≫ toAnimated k) F := by
  obtain ⟨hD, hA, G, h₁, h₂⟩ := id hT
  have hnat : AreNaturallyEquivalent ((F ≫ G) ≫ toAnimated k) F := by
    have h := h₂.comp_left F
    rwa [Category.comp_id, ← Category.assoc] at h
  let e := fun i : Fin n => productLeg F ⟨i⟩
  have hlim :
      Nonempty (IsLimit (Fan.mk _ fun i => homotopyHom ((e i).map (G ≫ toAnimated k)))) := by
    obtain ⟨H, H₀, H₁, hH⟩ := id h₂
    have hc : ∀ v, InfinityCat.IsInvertibleEdge (MapEdge.component H H₀ H₁ v) := fun v =>
      isInvertibleEdge_of_edge_eq (f := Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const v) (𝟙 Δ[1]) ≫ H))) rfl (hH v)
    obtain ⟨L⟩ := nonempty_isLimit_fan_productLeg hF
    refine nonempty_isLimit_fan_of_isIso (fun i => homotopyHom (e i)) _
      (homMk (V := (truncation 2).obj (animatedAlgebras k))
        (MapEdge.component H H₀ H₁ _).toTruncated)
      ((isInvertibleEdge_iff_isIso_class _).1 (hc _)) _
      (fun i => (isInvertibleEdge_iff_isIso_class _).1 (hc _)) (fun i => ?_)
      ⟨L.whiskerEquivalence (Discrete.equivalence Equiv.ulift.symm) |>.ofIsoLimit
        (Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)⟩
    have hsq := homMk_component_square H H₀ H₁ (e i)
    rw [show (e i).map (𝟙 (animatedAlgebras k)) = e i from Edge.ext rfl] at hsq
    exact hsq
  suffices key : ∀ (a : (DGAlgebra k) _⦋0⦌) (b : Fin n → (DGAlgebra k) _⦋0⦌)
      (g : ∀ i, SSet.Edge a (b i)),
      Nonempty (IsLimit (Fan.mk _ fun i => homotopyHom ((g i).map (toAnimated k)))) →
      (F ≫ G).app (op ⦋0⦌) (productVertex n) = a →
      (∀ i, (F ≫ G).app (op ⦋1⦌) (productEdge i) = (g i).edge) →
      ∃ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
        (T : Fin n → {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : ∀ i, R.1 ⟶ (T i).1)
        (Y : nerve (ProductShape.{u} n)ᵒᵖ ⟶ DGAlgebra k),
        Y.app (op ⦋0⦌) (productVertex n) = algebraVertex R ∧
          (∀ i, Y.app (op ⦋1⦌) (productEdge i) = (algebraEdge (φ i)).edge) ∧
          (∀ d, Function.Bijective fun c i => CommDGAlgCat.homologyModuleMap (φ i) d c) ∧
          AreNaturallyEquivalent (Y ≫ toAnimated k) F from
    key _ _ (fun i => (e i).map G) hlim rfl fun _ => rfl
  intro a b g hg ha hb
  obtain ⟨R, rfl⟩ := exists_eq_algebraVertex_dg a
  choose T hTb using fun i => exists_eq_algebraVertex_dg (b i)
  obtain rfl : b = fun i => algebraVertex (T i) := funext hTb
  choose φ hφ using fun i => exists_algebraEdge_eq (g i)
  obtain rfl : (fun i => algebraEdge (φ i)) = g := funext fun i => Edge.ext (hφ i)
  exact ⟨R, T, φ, F ≫ G, ha, hb, bijective_homologyModuleMap_of_isLimit_animatedFan φ hg, hnat⟩

end SatakeTheory.RankOne.DerivedGeometry

end
