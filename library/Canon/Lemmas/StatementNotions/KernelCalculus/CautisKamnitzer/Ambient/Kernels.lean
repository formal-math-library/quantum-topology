/-
The elementary kernels under a change of the ambient space.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Kernels
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Ambient.Sheaves
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.IsoTransport.Convolution

/-!
# The elementary kernels in a larger ambient space

For blocks of lengths `N ≤ M` the transport from the products of the varieties in the larger space
takes the kernels of caps, cups, crossings and identities to those of the smaller space and
commutes with convolution.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_transport_capKernel`, `nonempty_transport_cupKernel`,
  `nonempty_transport_crossingKernel`, `nonempty_transport_diagonal`
* `KernelCalculus.CautisKamnitzer.nonempty_transport_convolution`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Map.IsReindexing

open KernelCalculus

variable {P P' : Type} [Preorder P] [Preorder P'] {X : GradedRingDiagram P}
  {X' : GradedRingDiagram P'} {φ : Map X' X} (hφ : φ.IsReindexing)

/-- The functors of opens and weights commute with lowering the weights. -/
def siteShiftWeightIso (m : ℤ) :
    Site.shiftWeight (X := X') m ⋙ hφ.site ≅ hφ.site ⋙ Site.shiftWeight (X := X) m :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {A B} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Subtype.ext ((hφ.bijective_app B.pos).1 ?_)
    refine (φ.siteFunctor_map_app hφ.bijective_app ((Site.shiftWeight m).map f)).trans ?_
    refine (Site.shiftWeight_map_val m f).trans ?_
    exact ((congrArg (φ.app B.pos) (Site.shiftWeight_map_val m (hφ.site.map f))).trans
      (φ.siteFunctor_map_app hφ.bijective_app f)).symm

/-- Restriction commutes with twists. -/
def restrictionTwistIso (m : ℤ) :
    X.twist m ⋙ hφ.restriction ≅ hφ.restriction ⋙ X'.twist m :=
  NatIso.ofComponents
    (fun M => ObjectProperty.isoMk _ (Functor.isoWhiskerRight (hφ.siteShiftWeightIso m) M.obj).symm)
    fun {M M'} g => by
      ext A y
      exact (ConcreteCategory.congr_hom
        (g.hom.naturality ((hφ.siteShiftWeightIso m).inv.app A)) y).symm

/-- Transport commutes with twists, on objects. -/
theorem nonempty_transport_derivedTwist (m : ℤ) (K : DerivedCategory X.Modules) :
    Nonempty (hφ.transport.obj ((X.derivedTwist m).obj K) ≅
      (X'.derivedTwist m).obj (hφ.transport.obj K)) := by
  obtain ⟨L, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := DerivedCategory.Q (C := X.Modules)) K
  exact ⟨hφ.transport.mapIso ((X.derivedTwist m).mapIso e.symm ≪≫
      (X.twist m).mapDerivedCategoryFactors.app L) ≪≫
    hφ.restriction.mapDerivedCategoryFactors.app _ ≪≫
    DerivedCategory.Q.mapIso
      ((Functor.mapHomologicalComplexCompIso (hφ.restrictionTwistIso m) _).app L ≪≫
        ((Functor.mapHomologicalComplexCompIso
          (Iso.refl (hφ.restriction ⋙ X'.twist m)) _).app L).symm) ≪≫
    ((X'.twist m).mapDerivedCategoryFactors.app _).symm ≪≫
    (X'.derivedTwist m).mapIso
      ((hφ.restriction.mapDerivedCategoryFactors.app L).symm ≪≫ hφ.transport.mapIso e)⟩

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Map.IsReindexing

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open KernelCalculus

/-- Transport of a sheaf in one degree, twisted. -/
theorem nonempty_transport_shiftedSheaf {P P' : Type} [Preorder P] [Preorder P']
    {X : GradedRingDiagram P} {X' : GradedRingDiagram P'} {φ : GradedRingDiagram.Map X' X}
    (hφ : φ.IsReindexing) {M : X.Modules} {M' : X'.Modules} (e : M' ≅ hφ.restriction.obj M)
    (m k : ℤ) : Nonempty (hφ.transport.obj (shiftedSheaf M m k) ≅ shiftedSheaf M' m k) := by
  obtain ⟨t⟩ := hφ.nonempty_transport_derivedTwist k
    ((DerivedCategory.singleFunctor X.Modules m).obj M)
  exact ⟨t ≪≫ (X'.derivedTwist k).mapIso
    ((hφ.restriction.mapDerivedCategorySingleFunctor m).app M ≪≫
      (DerivedCategory.singleFunctor X'.Modules m).mapIso e.symm)⟩

variable (w : Fin 2 → ℤ) {N M a b c : ℕ} (h : N ≤ M)

/-- The transport of kernels from the larger ambient space. -/
@[reducible] def ambientTransport (haN : a ≤ N) (haM : a ≤ M) (hbN : b ≤ N) (hbM : b ≤ M) :
    DerivedCategory ((chartDiagram haM 2 w).prod (chartDiagram hbM 2 w)).Modules ⥤
      DerivedCategory ((chartDiagram haN 2 w).prod (chartDiagram hbN 2 w)).Modules :=
  (isReindexing_ambientPairMap h 2 w haN haM hbN hbM).transport

variable (haN : a ≤ N) (haM : a ≤ M) (ha₂N : a + 2 ≤ N) (ha₂M : a + 2 ≤ M) (i : Fin (a + 1))

/-- **The kernels of caps correspond.** -/
theorem nonempty_transport_capKernel :
    Nonempty ((ambientTransport w h haN haM ha₂N ha₂M).obj (capKernel w haM ha₂M i) ≅
      capKernel w haN ha₂N i) :=
  nonempty_transport_shiftedSheaf _ (capSheafAmbientIso h 2 w haN haM ha₂N ha₂M i) _ _

/-- **The kernels of cups correspond.** -/
theorem nonempty_transport_cupKernel :
    Nonempty ((ambientTransport w h ha₂N ha₂M haN haM).obj (cupKernel w ha₂M haM i) ≅
      cupKernel w ha₂N haN i) :=
  nonempty_transport_shiftedSheaf _ (cupSheafAmbientIso h 2 w haN haM ha₂N ha₂M i) _ _

/-- **The kernels of crossings correspond.** -/
theorem nonempty_transport_crossingKernel (l : Fin 4) :
    Nonempty ((ambientTransport w h ha₂N ha₂M ha₂N ha₂M).obj (crossingKernel w ha₂M l i) ≅
      crossingKernel w ha₂N l i) :=
  match l with
  | 0 => nonempty_transport_shiftedSheaf _ (crossingSheafAmbientIso h 2 w ha₂N ha₂M i) _ _
  | 1 => nonempty_transport_shiftedSheaf _ (twistedCrossingSheafAmbientIso h 2 w ha₂N ha₂M i) _ _
  | 2 => nonempty_transport_shiftedSheaf _ (crossingSheafAmbientIso h 2 w ha₂N ha₂M i) _ _
  | 3 => nonempty_transport_shiftedSheaf _ (twistedCrossingSheafAmbientIso h 2 w ha₂N ha₂M i) _ _

/-- **The kernels of identities correspond.** -/
theorem nonempty_transport_diagonal :
    Nonempty ((ambientTransport w h haN haM haN haM).obj
        ((DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf haM 2 w)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf haN 2 w)) :=
  ⟨((isReindexing_ambientPairMap h 2 w haN haM haN haM).restriction.mapDerivedCategorySingleFunctor
      0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (diagonalSheafAmbientIso h haN haM 2 w).symm⟩

/-- **Transport commutes with convolution.** -/
theorem nonempty_transport_convolution (hbN : b ≤ N) (hbM : b ≤ M) (hcN : c ≤ N) (hcM : c ≤ M)
    (Q : DerivedCategory ((chartDiagram hbM 2 w).prod (chartDiagram hcM 2 w)).Modules)
    (P : DerivedCategory ((chartDiagram haM 2 w).prod (chartDiagram hbM 2 w)).Modules) :
    letI := wordOrder b
    Nonempty ((ambientTransport w h haN haM hcN hcM).obj
        (((convolution (chartDiagram haM 2 w) (chartDiagram hbM 2 w) (chartDiagram hcM 2 w)).obj
          Q).obj P) ≅
      ((convolution (chartDiagram haN 2 w) (chartDiagram hbN 2 w) (chartDiagram hcN 2 w)).obj
        ((ambientTransport w h hbN hbM hcN hcM).obj Q)).obj
          ((ambientTransport w h haN haM hbN hbM).obj P)) :=
  letI := wordOrder b
  (Map.IsReindexing.nonempty_convolution_transport (isReindexing_ambientMap h hbN hbM 2 w)
    (isReindexing_ambientMap h haN haM 2 w) (isReindexing_ambientMap h hcN hcM 2 w) rfl Q P).map
    Iso.symm

end KernelCalculus.CautisKamnitzer

end
