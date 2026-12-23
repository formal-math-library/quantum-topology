import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.LocalSystemMembers
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.AffineThickening
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ProductClasses

/-!
# Deformations of direct images from families of local systems

Let a family of local systems be a split first-order deformation, with the connecting map `d` of the
extension of its algebra.  The maps from products of crystals and representations to the direct
image factor, after `d`, through the operator of a derivation that reaches the Lie algebra.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_comp_eq`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry DerivedGeometry.Prestack
open LanglandsSpectral LanglandsStatement Pretriangulated

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Factors of a map, seen through equivalences. -/
theorem exists_eq_comp_of_iso {A B B' M : Type*} [Category* A] [Category* B] [Category* B']
    [Category* M] {L : A ⥤ B} [L.Full] [L.Faithful] {G : M ⥤ A} {E : M ⥤ B'} {G' : B' ⥤ B}
    (i : E ⋙ G' ≅ G ⋙ L) {X X' : M} {d : X ⟶ X'} {P P' : B'} (b : E.obj X ≅ P)
    (c : E.obj X' ≅ P') {δ : P ⟶ P'} (h : b.hom ≫ δ = E.map d ≫ c.hom) {N N' : A} {g : N ⟶ N'}
    {f : N ⟶ G.obj X}
    (hf : ∃ ψ, (L.map f ≫ i.inv.app X ≫ G'.map b.hom) ≫ G'.map δ = L.map g ≫ ψ) :
    ∃ ψ, f ≫ G.map d = g ≫ ψ := by
  obtain ⟨ψ, hψ⟩ := hf
  obtain ⟨φ, hφ⟩ := L.map_surjective (ψ ≫ G'.map c.inv ≫ i.hom.app X')
  have hi : i.inv.app X ≫ G'.map (E.map d) = L.map (G.map d) ≫ i.inv.app X' :=
    (i.inv.naturality d).symm
  have h' : b.hom ≫ δ ≫ c.inv = E.map d := by
    rw [← Category.assoc, h, Category.assoc, c.hom_inv_id, Category.comp_id]
  refine ⟨φ, L.map_injective ?_⟩
  rw [L.map_comp, L.map_comp, hφ, ← reassoc_of% hψ]
  simp only [← G'.map_comp_assoc]
  rw [h', reassoc_of% hi]
  simp

/-- Factors of a map under an adjunction. -/
theorem map_comp_homEquiv_symm {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {H : D ⥤ C}
    (a : F ⊣ H) {T T' Z : C} {L : D} (j : H.obj L ≅ Z) {κ : F.obj T ⟶ L} {r : T ⟶ T'} {κ' : T' ⟶ Z}
    (h : a.homEquiv _ _ κ ≫ j.hom = r ≫ κ') :
    F.map r ≫ (a.homEquiv _ _).symm (κ' ≫ j.inv) = κ := by
  rw [← a.homEquiv_naturality_left_symm, ← Category.assoc, ← h, Category.assoc, j.hom_inv_id,
    Category.comp_id, Equiv.symm_apply_apply]

attribute [local instance] additiveColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k}

/-- The class of a split first-order deformation factors on products through the operators of a
derivation that reaches the Lie algebra. -/
theorem exists_forall_comp_eq_of_lift (hGd : HopfAlgebra.IsReductive k Hd)
    {J : Type (u + 1)} [Category.{u} J] {D : J ⥤ CommAlgCat.{u} k}
    {x : nerve J ⟶ points (localSystems X BG)}
    {V : FDComod.{u, u} k Hd ⥤ sheafColours BG} [V.Braided] [V.Additive] {Q : FDComod.{u, u} k Hd}
    {w : NaturalDerivation (𝟭 (FDComod.{u, u} k Hd)) Q} (hw : w.ReachesLieAlgebra)
    {T : sheafColours (localSystems X BG)}
    {t : (ColourProduct.pointValues X V).obj Q ⟶ (colourPullback (forgetTuple X BG PUnit)).obj T}
    (ht : Functor.IsUniversalArrowTo _ t) {s} (h : IsResolvedLift (nerveMap D) x s) {i j : J}
    (m : i ⟶ j) (σ : D.obj j ⟶ D.obj i) (hσ : σ ≫ D.map m = 𝟙 _) {ε : D.obj i}
    (hε : ∀ a, (D.map m).hom a = 0 ↔ ∃ b, a = b * ε) (hε' : ∀ b, b * ε = 0 ↔ (D.map m).hom b = 0)
    {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj i))) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X BG))} (adjG : h.value i ⊣ G)
    {I : Ideal (D.obj i)} (hI : I = RingHom.ker (D.map m).hom) {F : ModuleCat.{u} (D.obj i) ⥤
      StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj i)))}
    (hF : F = ordinaryModules (D.obj i)) {d} (hd : Triangle.mk (F.map (ModuleCat.ofHom I.subtype))
      (F.map (ModuleCat.ofHom I.mkQ)) d ∈ distTriang _) :
    ∃ κ : T ⟶ (toColours _).obj (G.obj ((F.obj (.of _ I))⟦(1 : ℤ)⟧)),
      ∀ {T' : sheafColours (localSystems X BG)} {r : T ⟶ T'} {κ'}, κ = r ≫ κ' →
        ∀ {N N'} {g : N ⟶ N'}, IsProductOperator (fun U => withCoefficients
            (ColourProduct.pointValues X V) (w.app U) (t ≫ (colourPullback _).map r)) g →
          ∀ b : N ⟶ G.obj (F.obj (.of _ (_ ⧸ I))), ∃ ψ, b ≫ G.map d = g ≫ ψ := by
  subst hF
  have := hGd.isSemisimple_comod
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have hV (p : Preadditive (sheafColours BG)) (hp : additiveColours BG = p) :
      @Functor.Additive _ _ _ _ _ p V := hp ▸ inferInstance
  have := hV _ (additiveColours_eq (hm := hm) BG)
  obtain ⟨O, f', K, E, G', adj, e, b₀, c₀, hbc⟩ :=
    h.exists_splitThickening m hσ hm hε hε' hI hd adjG
  obtain ⟨κ, hκ⟩ := exists_forall_givesClassOver V hw ht K f'
  let j := G'.mapIso c₀.symm ≪≫ e.app _
  exact ⟨(adj.comp K.adj).homEquiv _ _ κ ≫ j.hom, fun hr _ _ _ hg b => exists_eq_comp_of_iso e b₀ c₀
    hbc (hg.exists_comp_map_boundary (hκ (map_comp_homEquiv_symm (adj.comp K.adj) j hr)) adj _)⟩

/-- **The class of a first-order deformation factors on products** through the operators of a
derivation that reaches the Lie algebra. -/
theorem exists_forall_comp_eq (hGd : HopfAlgebra.IsReductive k Hd)
    {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (localSystems X BG).obj}
    {V : FDComod.{u, u} k Hd ⥤ sheafColours BG} [V.Braided] [V.Additive] {Q : FDComod.{u, u} k Hd}
    {w : NaturalDerivation (𝟭 (FDComod.{u, u} k Hd)) Q} (hw : w.ReachesLieAlgebra)
    {T : sheafColours (localSystems X BG)}
    {t : (ColourProduct.pointValues X V).obj Q ⟶ (colourPullback (forgetTuple X BG PUnit)).obj T}
    (ht : Functor.IsUniversalArrowTo _ t) {s}
    (h : IsResolvedLift (nerveMap (localSystemAlgebras X Hd)) f.left s)
    {A A₀ : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} (m : A ⟶ A₀)
    (σ : A₀.toBunPoint.algebra ⟶ A.toBunPoint.algebra) (hσ : σ ≫ m.toBunHom.map = 𝟙 _)
    {ε : A.toBunPoint.algebra} (hε : ∀ a, m.toBunHom.map.hom a = 0 ↔ ∃ b, a = b * ε)
    (hε' : ∀ b, b * ε = 0 ↔ m.toBunHom.map.hom b = 0)
    {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k A.toBunPoint.algebra)) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X BG))} (adjG : h.value ⟨A, trivial⟩ ⊣ G)
    {I : Ideal A.toBunPoint.algebra} (hI : I = RingHom.ker m.toBunHom.map.hom) {d}
    (hd : Triangle.mk ((ordinaryModules A.toBunPoint.algebra).map (ModuleCat.ofHom I.subtype))
      ((ordinaryModules _).map (ModuleCat.ofHom I.mkQ)) d ∈ distTriang _) :
    ∃ κ : T ⟶ (toColours _).obj (G.obj (((ordinaryModules _).obj (.of _ I))⟦(1 : ℤ)⟧)),
      ∀ {T' : sheafColours (localSystems X BG)} {r : T ⟶ T'} {κ'}, κ = r ≫ κ' →
        ∀ {N N'} {g : N ⟶ N'}, IsProductOperator (fun U => withCoefficients
            (ColourProduct.pointValues X V) (w.app U) (t ≫ (colourPullback _).map r)) g →
          ∀ b : N ⟶ G.obj ((ordinaryModules _).obj (.of _ (_ ⧸ I))), ∃ ψ, b ≫ G.map d = g ≫ ψ :=
  exists_forall_comp_eq_of_lift (D := localSystemAlgebras X Hd) hGd hw ht h (i := ⟨A, trivial⟩)
    (j := ⟨A₀, trivial⟩) (ObjectProperty.homMk m) σ hσ hε hε' adjG hI
    (F := ordinaryModules A.toBunPoint.algebra) rfl hd

end SatakeTheory.MainEquivalence

end
