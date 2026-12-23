import Canon.AlgebraicTopology.Spectrum.SModule.RModule
import Canon.AlgebraicTopology.Spectrum.SpaceAction
import Canon.Lemmas.StableHomotopy.BasedSetModel

/-!
# Modules over the sphere in based sets

In the smash structure of based sets the sphere is an S-algebra, and its modules are the based
sets: the action is the unit map and every based map is linear. The based set with one point is
initial. Over `ℝ⁰` the based spaces are the spectra, so the zero-sphere and its cone are explicit.
-/

noncomputable section

namespace BasedSetModel

open CategoryTheory Limits CoordinateFree unitInterval Topology

/-- The sphere as an S-algebra over based sets: unit the identity, product `λ`. -/
def sphereAlgebra : pointedSmash.SAlgebra where
  carrier := ⟨sphere, isSModule sphere⟩
  unit := 𝟙 _
  mul := unitMapApp sphere
  mul_assoc := hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨⟨_ | ⟨⟩, ha⟩, ⟨_ | ⟨⟩, hb⟩⟩, h⟩, ⟨_ | ⟨⟩, hc⟩⟩
    all_goals first | rfl | contradiction
  unit_mul := by
    change (pointedSmash.smash.map (𝟙 sphere)).app sphere ≫ unitMapApp sphere = unitMapApp sphere
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
    exact Category.id_comp _
  mul_unit := by
    change (pointedSmash.smash.obj sphere).map (𝟙 sphere) ≫ unitMapApp sphere =
      (braidIso sphere sphere).hom ≫ unitMapApp sphere
    rw [CategoryTheory.Functor.map_id]
    refine (Category.id_comp _).trans (hom_ext' fun x => ?_)
    rcases x with _ | ⟨⟨_ | ⟨⟩, ha⟩, ⟨_ | ⟨⟩, hb⟩⟩
    all_goals first | rfl | contradiction

/-- A module over the sphere acts by the unit map. -/
theorem act_eq (M : sphereAlgebra.Mod) : M.obj.act = unitMapApp M.obj.carrier := by
  have h : smMap (𝟙 sphere) (𝟙 M.obj.carrier) ≫ M.obj.act = unitMapApp M.obj.carrier :=
    M.obj.act_unit
  rw [smMap_id] at h
  exact (Category.id_comp M.obj.act).symm.trans h

/-- Every based map between modules over the sphere is linear. -/
def homOfMap {M N : sphereAlgebra.Mod} (f : M.obj.carrier ⟶ N.obj.carrier) : M ⟶ N :=
  ObjectProperty.homMk ⟨f, by
    rw [act_eq M, act_eq N]
    exact pointedSmash.unitMap.naturality f⟩

/-- The sphere as a module over itself. -/
abbrev sphereModule : sphereAlgebra.Mod := pointedSmash.selfRModule sphereAlgebra

/-- A based set as a module over the sphere. -/
def moduleOf (Z : Alg) : sphereAlgebra.Mod :=
  ⟨⟨Z, unitMapApp Z,
    (congrArg (· ≫ unitMapApp Z) (pointedSmash.unitMap_assoc sphere Z).symm).trans
      ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pointedSmash.unitMap.naturality (unitMapApp Z)).symm)),
    by
      change smMap (𝟙 sphere) (𝟙 Z) ≫ unitMapApp Z = unitMapApp Z
      rw [smMap_id]
      exact Category.id_comp _⟩, isSModule Z⟩

/-- Maps of modules over the sphere agree once their functions agree. -/
theorem mod_hom_ext {M N : sphereAlgebra.Mod} {f g : M ⟶ N}
    (h : ∀ x, fn f.hom.hom x = fn g.hom.hom x) : f = g :=
  ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext (hom_ext' h))

/-- The zero module over the sphere. -/
def zeroModule : sphereAlgebra.Mod := moduleOf (mkAlg PUnit PUnit.unit)

/-- The map out of the zero module. -/
def fromZero (M : sphereAlgebra.Mod) : zeroModule ⟶ M :=
  homOfMap (ofMk M.obj.carrier (fun _ => pt M.obj.carrier) rfl)

/-- The zero module is initial. -/
def isInitialZero : IsInitial zeroModule :=
  IsInitial.ofUniqueHom fromZero fun _ m => mod_hom_ext fun _ => fn_base m.hom.hom

/-- The cofiber of the sphere module in its cone: the interval with its ends at the base point. -/
def cofiber : sphereAlgebra.Mod := moduleOf (mkAlg {t : I // t ≠ 0} ⟨1, one_ne_zero⟩)

/-- The cofiber is not zero: the middle of the interval is a point besides the base point. -/
theorem cofiber_ne_zero : ∃ z : car cofiber.obj.carrier, z ≠ pt cofiber.obj.carrier :=
  ⟨⟨⟨1 / 2, by norm_num, by norm_num⟩, fun h => by
      have := congrArg Subtype.val h; norm_num at this⟩,
    fun h => by
      have e : (1 / 2 : ℝ) = 1 := congrArg (fun z : {t : I // t ≠ 0} => (z.1 : ℝ)) h
      norm_num at e⟩

/-- A based space as a spectrum over `ℝ⁰`. -/
def spaceSpectrum (Z : Type) [TopologicalSpace Z] (z : Z) : Spectrum.{0, 0} univR0 :=
  ⟨{ space := fun _ => Z
     topologicalSpace := fun _ => inferInstance
     base := fun _ => z
     structureMap := fun _ _ _ => ⟨fun p => p.2.elim z fun _ => p.1,
       continuous_prod_of_discrete_right.2 fun a => by
         induction a using OnePoint.rec with
         | infty => exact continuous_const
         | coe a => exact continuous_id⟩
     structureMap_base := fun _ _ _ a => by induction a using OnePoint.rec <;> rfl
     structureMap_infty := fun _ _ _ _ => rfl
     structureMap_self := fun _ _ => rfl
     structureMap_trans := fun _ _ _ _ _ _ _ _ => rfl }, isSpectrum_R0 _⟩

/-- A based continuous map is a map of spectra over `ℝ⁰`. -/
def spaceMap {Z : Type} [TopologicalSpace Z] {z : Z} (Y : Spectrum.{0, 0} univR0)
    (f : C(Z, Y.obj.space V0)) (hf : f z = Y.obj.base V0) : spaceSpectrum Z z ⟶ Y :=
  ObjectProperty.homMk
    { map := fun V => Subsingleton.elim V0 V ▸ f
      map_base := fun V => by
        obtain rfl : V = V0 := Subsingleton.elim _ _
        exact hf
      map_structureMap := fun V W h p => by
        obtain ⟨x, a⟩ := p
        obtain rfl : V = V0 := Subsingleton.elim _ _
        obtain rfl : W = V0 := Subsingleton.elim _ _
        induction a using OnePoint.rec with
        | infty => exact hf.trans (Y.obj.structureMap_infty _ _ _ _).symm
        | coe a =>
          rw [Subsingleton.elim a 0]
          exact (Y.obj.structureMap_self _ _).symm }

instance : DiscreteTopology (CoordinateFree.Sphere 0) := by
  have : Finite (CoordinateFree.Sphere 0) := inferInstanceAs (Finite (Option _))
  infer_instance

instance (V : univR0) : DiscreteTopology (OnePoint ↥V.1) := by
  have : Finite (OnePoint ↥V.1) := inferInstanceAs (Finite (Option _))
  infer_instance

instance : DiscreteTopology (CoordinateFree.Sphere 0 × CoordinateFree.Sphere 0) := inferInstance

/-- The sphere spectrum `S⁰` over `ℝ⁰`: the based space `S⁰`. -/
def sphereZero : SuspensionSpectrum.{0, 0, 0} univR0 (OnePoint.infty : CoordinateFree.Sphere 0) where
  spectrum := spaceSpectrum (CoordinateFree.Sphere 0) OnePoint.infty
  unit :=
    { map := fun _ => ⟨fun p => p.1.elim OnePoint.infty fun _ => p.2, continuous_of_discreteTopology⟩
      map_infty := fun _ _ => rfl
      map_base := fun _ v => by induction v using OnePoint.rec <;> rfl
      map_structureMap := fun _ _ _ _ _ _ => rfl }
  universal Y g := by
    refine ⟨spaceMap Y ⟨fun x => g.map V0 (OnePoint.some 0, x), continuous_of_discreteTopology⟩
      (g.map_base _ _), fun V => ?_, fun f hf => specHom_ext fun V x => ?_⟩
    · obtain rfl : V = V0 := Subsingleton.elim _ _
      refine ContinuousMap.ext fun ⟨v, x⟩ => ?_
      induction v using OnePoint.rec with
      | infty => exact (g.map_base _ _).trans (g.map_infty _ x).symm
      | coe v => rw [Subsingleton.elim v 0]; rfl
    · obtain rfl : V = V0 := Subsingleton.elim _ _
      exact DFunLike.congr_fun (hf V0) (OnePoint.some 0, x)

/-- The cone on `S⁰` over `ℝ⁰`: the interval based at `1`. -/
def coneZero : SmashWithSpace.{0, 0, 0} sphereZero.spectrum (1 : I) where
  spectrum := spaceSpectrum I 1
  unit :=
    { map := fun _ => show C(CoordinateFree.Sphere 0 × I, I) from
        ⟨fun p => OnePoint.elim p.1 1 fun _ => p.2, continuous_prod_of_discrete_left.2 fun a => by
          induction a using OnePoint.rec with
          | infty => exact continuous_const
          | coe a => exact continuous_id⟩
      map_base_left := fun _ _ => rfl
      map_base_right := fun _ e => by induction e using OnePoint.rec <;> rfl
      map_structureMap := fun _ _ _ p _ => by
        obtain ⟨x, a⟩ := p
        induction a using OnePoint.rec <;> induction x using OnePoint.rec <;> rfl }
  universal Y g := by
    refine ⟨spaceMap Y ((g.map V0).comp ((ContinuousMap.const I
        (OnePoint.some 0 : CoordinateFree.Sphere 0)).prodMk (ContinuousMap.id I)))
      (g.map_base_right _ _), fun V => ?_, fun f hf => specHom_ext fun V t => ?_⟩
    · obtain rfl : V = V0 := Subsingleton.elim _ _
      refine ContinuousMap.ext fun ⟨x, t⟩ => ?_
      induction x using OnePoint.rec with
      | infty => exact (g.map_base_right _ _).trans (g.map_base_left _ t).symm
      | coe v =>
        exact congrArg (fun y : EuclideanSpace ℝ (Fin 0) =>
          g.map V0 (OnePoint.some y, t)) (Subsingleton.elim _ _)
    · obtain rfl : V = V0 := Subsingleton.elim _ _
      exact DFunLike.congr_fun (hf V0) (OnePoint.some 0, t)

end BasedSetModel

end
