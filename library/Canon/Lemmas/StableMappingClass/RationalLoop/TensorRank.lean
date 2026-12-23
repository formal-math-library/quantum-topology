import Canon.Lemmas.StableMappingClass.RationalLoop.Tensor
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Shifting degrees along the loop object

The part of a simplicial vector space in degree zero is split off by the map to the constant
object on its homology there; on the rest, the connecting map of the loop sequence lowers degrees,
also after tensoring.

## Main definitions

* `StableMappingClass.RationalLoop.toZero`: the map to the constant object on `H₀`.
* `StableMappingClass.RationalLoop.loopSES`, `StableMappingClass.RationalLoop.loopSESHom`: the loop
  sequence and its maps.

## Main results

* `StableMappingClass.RationalLoop.loopSES_δ_bijective`,
  `StableMappingClass.RationalLoop.loopSES_tensor_δ_injective`: the shift of degrees.
-/

open CategoryTheory Limits AlgebraicTopology Opposite Simplicial MonoidalCategory

noncomputable section

namespace StableMappingClass.RationalLoop

variable {M N : SMod}

/-- The differential out of degree one is the difference of the two faces. -/
theorem d_one_zero (M : SMod) :
    (chains M).d 1 0 = M.δ 0 - M.δ 1 := by
  simp [chains, alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Fin.sum_univ_two,
    sub_eq_add_neg]

/-- Every class of degree zero is the class of a chain. -/
theorem zeroClass_surjective : Function.Surjective (zeroClass (M := M)) := by
  intro c
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective ((chains M).homologyπ 0)).1 inferInstance c
  refine ⟨((chains M).iCycles 0).hom z, ?_⟩
  refine Eq.trans (congrArg ((chains M).homologyπ 0).hom ?_) hz
  apply (ModuleCat.mono_iff_injective ((chains M).iCycles 0)).1 inferInstance
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((chains M).liftCycles_i (𝟙 ((chains M).X 0)) 0 (by simp) (by simp))) _

/-- A boundary has zero class. -/
theorem zeroClass_boundary (w : M.obj (op ⦋1⦌)) :
    zeroClass ((M.δ 0).hom w) = zeroClass ((M.δ 1).hom w) := by
  rw [← sub_eq_zero, ← map_sub]
  have h : (chains M).liftCycles ((chains M).d 1 0) 0 (by simp) (by simp) ≫
      (chains M).homologyπ 0 = 0 :=
    (chains M).liftCycles_homologyπ_eq_zero_of_boundary ((chains M).d 1 0) 0 (by simp) (𝟙 _)
      (by simp)
  have e : (chains M).d 1 0 ≫ (chains M).liftCycles (𝟙 ((chains M).X 0)) 0 (by simp) (by simp) =
      (chains M).liftCycles ((chains M).d 1 0) 0 (by simp) (by simp) := by
    rw [← cancel_mono ((chains M).iCycles 0), Category.assoc, HomologicalComplex.liftCycles_i,
      HomologicalComplex.liftCycles_i, Category.comp_id]
  have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) w
  rw [← e, d_one_zero] at this
  exact this

/-- Classes of degree zero are natural. -/
theorem homolMap_zeroClass (f : M ⟶ N) (v : M.obj (op ⦋0⦌)) :
    homolMap f 0 (zeroClass v) = zeroClass ((f.app (op ⦋0⦌)).hom v) := by
  let F := (alternatingFaceMapComplex _).map f
  have h : (chains M).liftCycles (𝟙 ((chains M).X 0)) 0 (by simp) (by simp) ≫
      (chains M).homologyπ 0 ≫ HomologicalComplex.homologyMap F 0 =
      f.app (op ⦋0⦌) ≫ (chains N).liftCycles (𝟙 ((chains N).X 0)) 0 (by simp) (by simp) ≫
        (chains N).homologyπ 0 := by
    rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [← cancel_mono ((chains N).iCycles 0), Category.assoc, Category.assoc,
      HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i,
      HomologicalComplex.liftCycles_i_assoc]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) v

/-- The homology of a constant simplicial vector space vanishes in positive degrees. -/
theorem homol_const_succ_eq_zero (V : ModuleCat.{0} ℚ) (n : ℕ)
    (x : homol ((SimplicialObject.const _).obj V) (n + 1)) : x = 0 := by
  let e := (SimplicialObject.Augmented.ExtraDegeneracy.const V).homotopyEquiv
  have hz : IsZero (((ChainComplex.single₀ (ModuleCat.{0} ℚ)).obj V).homology (n + 1)) :=
    HomologicalComplex.isZero_single_obj_homology _ _ _ _ (Nat.succ_ne_zero n)
  have : Subsingleton (homol ((SimplicialObject.const _).obj V) (n + 1) : ModuleCat.{0} ℚ) :=
    ModuleCat.subsingleton_of_isZero (hz.of_iso (e.toHomologyIso (n + 1)))
  exact Subsingleton.elim x 0

variable (M) in
/-- The map to the constant object on the homology of degree zero. -/
def toZero : M ⟶ (SimplicialObject.const _).obj (homol M 0) where
  app n := ModuleCat.ofHom
    (zeroClass ∘ₗ (M.map (SimplexCategory.const ⦋0⦌ n.unop 0).op).hom)
  naturality a b φ := by
    ext x
    show zeroClass ((M.map (SimplexCategory.const ⦋0⦌ b.unop 0).op).hom
      ((M.map φ.unop.op).hom x)) = zeroClass ((M.map (SimplexCategory.const ⦋0⦌ a.unop 0).op).hom x)
    rw [map_hom_map, SimplexCategory.const_comp]
    let j : Fin (a.unop.len + 1) := φ.unop.toOrderHom 0
    let edge : ⦋1⦌ ⟶ a.unop := SimplexCategory.Hom.mk
      ⟨![0, j], fun s t h => by fin_cases s <;> fin_cases t <;> simp_all⟩
    have h := zeroClass_boundary ((M.map edge.op).hom x)
    rw [SimplicialObject.δ, SimplicialObject.δ, map_hom_map, map_hom_map] at h
    have e0 : SimplexCategory.δ (0 : Fin 2) ≫ edge = SimplexCategory.const ⦋0⦌ a.unop j := by
      ext i : 3; fin_cases i; rfl
    have e1 : SimplexCategory.δ (1 : Fin 2) ≫ edge = SimplexCategory.const ⦋0⦌ a.unop 0 := by
      ext i : 3; fin_cases i; rfl
    rw [e0, e1] at h
    exact h

/-- The map to the homology of degree zero is onto in every degree. -/
theorem toZero_surjective (n : ℕ) : Function.Surjective ((toZero M).app (op ⦋n⦌)) := by
  intro c
  obtain ⟨v, hv⟩ := zeroClass_surjective c
  refine ⟨(M.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op).hom v, ?_⟩
  show zeroClass ((M.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op).hom _) = c
  rw [map_hom_map, map_hom_eq_self _ (by ext i : 3; fin_cases i; rfl), hv]

/-- On homology of degree zero the map to it is injective. -/
theorem homolMap_toZero_injective : Function.Injective (homolMap (toZero M) 0) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨v, rfl⟩ := zeroClass_surjective c
  rw [homolMap_zeroClass] at hc
  obtain ⟨w, hw⟩ := exists_eq_boundary _ hc
  rw [d_one_zero] at hw
  have h0 : ((toZero M).app (op ⦋0⦌)).hom v = 0 := by
    rw [← hw]
    exact sub_self w
  refine Eq.trans (congrArg zeroClass ?_) h0
  exact (map_hom_eq_self _ (by ext i : 3; fin_cases i; rfl) v).symm

/-- A map of simplicial vector spaces commutes with the maps to homology of degree zero. -/
theorem toZero_natural (f : M ⟶ N) :
    f ≫ toZero N = toZero M ≫ (SimplicialObject.const _).map (ModuleCat.ofHom (homolMap f 0)) := by
  ext n x
  show zeroClass ((N.map _).hom ((f.app n).hom x)) = homolMap f 0 (zeroClass _)
  rw [homolMap_zeroClass]
  exact congrArg zeroClass (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (f.naturality (SimplexCategory.const ⦋0⦌ n.unop 0).op)) x).symm

/-- The sequence that splits off the homology of degree zero. -/
def zeroSES (M : SMod) : SES := kerSES (toZero M) toZero_surjective

/-- The part of positive degree has no homology in degree zero. -/
theorem homol_ker_toZero_eq_zero (c : homol (kerObj (toZero M)) 0) : c = 0 := by
  have h : homolMap (kerIncl (toZero M)) 0 c = 0 :=
    homolMap_toZero_injective ((zeroSES M).proj_incl 0 c |>.trans (map_zero _).symm)
  obtain ⟨d, rfl⟩ := (zeroSES M).exists_δ_eq c h
  rw [show d = 0 from homol_const_succ_eq_zero _ 0 d, map_zero]
  rfl

/-- Without homology in degree zero every simplex is the end of a reduced path. -/
theorem redEnd_surjective (h : ∀ c : homol M 0, c = 0) (p : ℕ) :
    Function.Surjective ((redEnd M).app (op ⦋p⦌)) := by
  intro x
  let v := (M.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ 0).op).hom x
  obtain ⟨w₀, hw₀⟩ := exists_eq_boundary v (h _)
  rw [d_one_zero] at hw₀
  let w : M.obj (op ⦋1⦌) := w₀
  have hw : (M.δ 0).hom w - (M.δ 1).hom w = v := hw₀
  let w' : M.obj (op ⦋1⦌) := w - (M.map (SimplexCategory.σ 0).op).hom ((M.δ 1).hom w)
  have hw0 : (M.δ 0).hom w' = v := by
    refine Eq.trans (map_sub (M.δ 0).hom _ _) ?_
    rw [← hw]
    refine congrArg _ ?_
    exact (map_hom_map M _ _ _).trans (map_hom_eq_self M (SimplexCategory.δ_comp_σ_self (i := 0)) _)
  have hw1 : (M.δ 1).hom w' = 0 := by
    refine Eq.trans (map_sub (M.δ 1).hom _ _) (sub_eq_zero.2 ?_)
    exact ((map_hom_map M _ _ _).trans
      (map_hom_eq_self M (SimplexCategory.δ_comp_σ_succ (i := 0)) _)).symm
  let c : ⦋p + 1⦌ ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  let z : ⦋p + 1⦌ ⟶ ⦋1⦌ := coneShift.map (SimplexCategory.const ⦋p⦌ ⦋0⦌ 0)
  let y : M.obj (op ⦋p + 1⦌) :=
    (M.map (SimplexCategory.σ 0).op).hom x - (M.map c.op).hom v + (M.map z.op).hom w'
  have hmap : ∀ {a : SimplexCategory} (f : a ⟶ ⦋p + 1⦌),
      (M.map f.op).hom y = (M.map (f ≫ SimplexCategory.σ 0).op).hom x - (M.map (f ≫ c).op).hom v +
        (M.map (f ≫ z).op).hom w' := fun f => by
    simp only [y, map_add, map_sub, map_hom_map]
  have e1 : coneVertex.app ⦋p⦌ ≫ SimplexCategory.σ 0 = SimplexCategory.const ⦋0⦌ ⦋p⦌ 0 := by
    ext i : 3; fin_cases i; rfl
  have e2 : coneVertex.app ⦋p⦌ ≫ c = 𝟙 _ := by ext i : 3; fin_cases i; rfl
  have e3 : coneVertex.app ⦋p⦌ ≫ z = SimplexCategory.δ 1 := by ext i : 3; fin_cases i; rfl
  have hstart : (M.map (coneVertex.app ⦋p⦌).op).hom y = 0 := by
    refine (hmap (coneVertex.app ⦋p⦌)).trans ?_
    have a1 := congrArg (fun t => (M.map t.op).hom x) e1
    have a2 := (congrArg (fun t => (M.map t.op).hom v) e2).trans (map_hom_eq_self M rfl v)
    have a3 : (M.map (coneVertex.app ⦋p⦌ ≫ z).op).hom w' = 0 :=
      (congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ => (M.map t.op).hom w') e3).trans hw1
    exact (congrArg₂ (· + ·) (congrArg₂ (· - ·) a1 a2) a3).trans ((add_zero _).trans (sub_self v))
  refine ⟨⟨y, hstart⟩, ?_⟩
  show (M.map (coneFace.app ⦋p⦌).op).hom y = x
  refine (hmap (coneFace.app ⦋p⦌)).trans ?_
  have f1 : coneFace.app ⦋p⦌ ≫ SimplexCategory.σ 0 = 𝟙 _ := by
    ext i : 3
    exact Fin.predAbove_zero_succ
  have f2 : coneFace.app ⦋p⦌ ≫ c = SimplexCategory.const ⦋p⦌ ⦋0⦌ 0 := by ext i : 3; rfl
  have f3 : coneFace.app ⦋p⦌ ≫ z = SimplexCategory.const ⦋p⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ 0 := by
    ext i : 3; rfl
  have b1 := (congrArg (fun t => (M.map t.op).hom x) f1).trans (map_hom_eq_self M rfl x)
  have b2 := congrArg (fun t => (M.map t.op).hom v) f2
  have b3 := (congrArg (fun t => (M.map t.op).hom w') f3).trans
    ((map_hom_map M _ (SimplexCategory.δ 0) w').symm.trans (congrArg _ hw0))
  exact (congrArg₂ (· + ·) (congrArg₂ (· - ·) b1 b2) b3).trans (sub_add_cancel x _)

/-- The sequence of loops, paths and end points. -/
def loopSES (M : SMod) (h : ∀ c : homol M 0, c = 0) : SES := kerSES (redEnd M) (redEnd_surjective h)

/-- The homology of the loop object is the homology one degree up. -/
theorem loopSES_δ_bijective (h : ∀ c : homol M 0, c = 0) (n : ℕ) :
    Function.Bijective ((loopSES M h).δ n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨b, hb⟩ := (loopSES M h).exists_proj_eq x hx
    rw [← hb, show b = 0 from homol_redPath_eq_zero M _ b, map_zero]
  · exact (loopSES M h).exists_δ_eq y (homol_redPath_eq_zero M _ _)

/-- Without homology in degree zero a tensor product has none either. -/
theorem homol_tensor_zero_eq_zero (h : ∀ c : homol M 0, c = 0) (T : SMod)
    (x : homol (M ⊗ T) 0) : x = 0 := by
  obtain ⟨b, hb⟩ := ((loopSES M h).tensor T).proj_zero_surjective x
  rw [← hb, show b = 0 from homol_redPath_tensor_eq_zero M T 0 b, map_zero]
  rfl

/-- The connecting map of the tensored loop sequence is injective. -/
theorem loopSES_tensor_δ_injective (h : ∀ c : homol M 0, c = 0) (T : SMod) (n : ℕ) :
    Function.Injective (((loopSES M h).tensor T).δ n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨b, hb⟩ := ((loopSES M h).tensor T).exists_proj_eq x hx
  rw [← hb, show b = 0 from homol_redPath_tensor_eq_zero M T _ b, map_zero]

/-- The map of reduced paths of a map. -/
def redPathMap (f : M ⟶ N) : redPath M ⟶ redPath N :=
  kerLift (pathStart N) (kerIncl (pathStart M) ≫ Functor.whiskerLeft coneShift.op f) (by
    have h : Functor.whiskerLeft coneShift.op f ≫ pathStart N =
        pathStart M ≫ (SimplicialObject.const _).map (f.app (op ⦋0⦌)) := by
      refine NatTrans.ext (funext fun n => ?_)
      exact (f.naturality (coneVertex.app n.unop).op).symm
    rw [Category.assoc, h, ← Category.assoc, kerIncl_comp, Limits.zero_comp])

/-- Ends of reduced paths are natural. -/
theorem redPathMap_end (f : M ⟶ N) : redPathMap f ≫ redEnd N = redEnd M ≫ f := by
  rw [redEnd, redEnd, ← Category.assoc, redPathMap, kerLift_incl, Category.assoc, Category.assoc]
  congr 1
  refine NatTrans.ext (funext fun n => ?_)
  exact (f.naturality (coneFace.app n.unop).op).symm

/-- The map of loop objects of a map. -/
def loopMap (f : M ⟶ N) : loopObj M ⟶ loopObj N :=
  kerLift (redEnd N) (kerIncl (redEnd M) ≫ redPathMap f) (by
    rw [Category.assoc, redPathMap_end, ← Category.assoc, kerIncl_comp, Limits.zero_comp])

/-- The map of tensored loop sequences. -/
def loopSESHom (h : ∀ c : homol M 0, c = 0) {T : SMod} (e : M ⟶ M) (f : T ⟶ T) :
    SES.Hom ((loopSES M h).tensor T) ((loopSES M h).tensor T) where
  sub := loopMap e ⊗ₘ f
  mid := redPathMap e ⊗ₘ f
  quo := e ⊗ₘ f
  comm_incl := by
    show (loopMap e ⊗ₘ f) ≫ kerIncl (redEnd M) ▷ T = kerIncl (redEnd M) ▷ T ≫ (redPathMap e ⊗ₘ f)
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, loopMap, kerLift_incl,
      Category.comp_id, Category.id_comp]
  comm_proj := by
    show (redPathMap e ⊗ₘ f) ≫ redEnd M ▷ T = redEnd M ▷ T ≫ (e ⊗ₘ f)
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, redPathMap_end,
      Category.comp_id, Category.id_comp]

end StableMappingClass.RationalLoop
