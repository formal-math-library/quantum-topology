/-
The fixed string nets of a tree sphere as the morphisms of the centre.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeNormal
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreePlaquettes
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.FixedNets

/-!
# The space of a sphere with discs

On a tree sphere the string nets fixed by every plaquette are, by their values, the morphisms of
the Drinfeld centre from the unit to the product of the duals of the colours of the discs.

## Main definitions

* `treeObject`: the product of the duals of the colours of the discs, in the Drinfeld centre.
* `treeNetEquiv`: this isomorphism.

## Main results

* `evalTree_eq_forget_map_treeNetEquiv`: it is given by the evaluation.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D} {Y : F → Option (Center C)} {f₀ : F} {T : TreeShape}
  (h : IsTreeSphere M base Y f₀ T)

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
include h in
/-- The value of a graph with a free vertex in the 2-cell. -/
theorem evalTree_rootPlane (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f)
    (φ : 𝟙_ C ⟶ boundaryWord M o base X f₀) :
    evalTree k o h (rootPlane k h X ψ φ) =
      φ ≫ wordValue h (leafMate M o base Y X ψ) (pairTo o X) := by
  classical
  refine (evalTree_mk k o h X _).trans ?_
  show eqToHom _ ≫ Function.update ψ f₀ (eqToHom _ ≫ φ) f₀ ≫ _ = _
  rw [Function.update_self, Category.assoc]
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (eqToHom_trans _ _)).trans
    (Category.id_comp _))).trans ?_
  refine congrArg (φ ≫ ·) (congrArg (fun m => eqToHom _ ≫ m ≫ (ρ_ _).hom)
    (T.value_congr _ _ _ 0 (base f₀) (fun i hi => ?_) _))
  exact congrArg (fun m => mateThrough (yd := (discSource (Y (M.face (M.flip i))))ᘁ)
    (pairTo o X i (M.flip i)) (m ≫ sideTo (leg M o X) (M.flip i) _))
    (Function.update_of_ne (h.face_flip_ne hi) _ _)

omit [IsAlgClosed k] in
include h in
/-- What a plaquette away from the root kills has no value. -/
theorem iSup_ker_le_ker_evalTree
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) :
    (⨆ p : {p : V // p ≠ M.vert (base f₀)},
        LinearMap.ker (extendedPlaquette k M o base Y p.1)) ≤ LinearMap.ker (evalTree k o h) :=
  iSup_le fun p z hz => by
    rw [LinearMap.mem_ker, ← evalTree_extendedPlaquette_of_ne o h hdim p.2 z, LinearMap.mem_ker.1 hz,
      map_zero]

section Product

variable [Fintype V] [DecidableEq V]

include h in
/-- The product of the plaquettes kills what one of them kills. -/
theorem iSup_ker_le_ker_noncommProd
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) :
    (⨆ p : {p : V // p ≠ M.vert (base f₀)},
        LinearMap.ker (extendedPlaquette k M o base Y p.1)) ≤
      LinearMap.ker (Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base Y)
        (fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q)) := by
  refine iSup_le fun p z hz => ?_
  have hidem := isIdempotentElem_plaquettes k M o base Y hdim h.face_base (C := C)
  have hcomm : ((Finset.univ : Finset V) : Set V).Pairwise fun p q => Commute
      (extendedPlaquette k (C := C) M o base Y p) (extendedPlaquette k M o base Y q) :=
    fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q
  have hc : Commute (extendedPlaquette k (C := C) M o base Y p.1)
      (Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base Y) hcomm) :=
    Finset.noncommProd_commute _ _ _ _ fun q _ => commute_extendedPlaquette k M o base Y p.1 q
  have hfix := (noncommProd_apply_eq_self_iff _ hidem Finset.univ hcomm
    (Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base Y) hcomm z)).1
    (LinearMap.congr_fun (isIdempotentElem_noncommProd _ hidem Finset.univ hcomm).eq z) p.1
    (Finset.mem_univ _)
  rw [LinearMap.mem_ker, ← hfix]
  refine (LinearMap.congr_fun hc.eq z).trans ?_
  rw [Module.End.mul_apply, LinearMap.mem_ker.1 hz, map_zero]

end Product

variable (k o)
  (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)

/-- The product of the duals of the colours of the discs, as an object of the Drinfeld centre. -/
def treeObject (M : CombinatorialMapB D V E F) (base : F → D) (Y : F → Option (Center C)) (f₀ : F)
    (T : TreeShape) : DrinfeldCenter C :=
  treeBlock M base Y f₀ T

include h in
/-- The values of fixed string nets, as morphisms of the centre. -/
def treeNetValue : fixedNets k M o base Y →ₗ[k]
    (𝟙_ (DrinfeldCenter C) ⟶ treeObject M base Y f₀ T) where
  toFun x := DrinfeldCenter.homMk (evalTree k o h x.1) fun U => by
    classical
    have : Finite V := Finite.of_surjective M.vert M.vert_surjective
    let _ : Fintype V := Fintype.ofFinite V
    exact evalTree_comm_of_mem_range o h hdim
      ((range_noncommProd _ (isIdempotentElem_plaquettes k M o base Y hdim h.face_base)
        fun p q _ => commute_extendedPlaquette k M o base Y p q).ge x.2) U
  map_add' x y := DrinfeldCenter.hom_ext (map_add (evalTree k o h) x.1 y.1)
  map_smul' c x := DrinfeldCenter.hom_ext (map_smul (evalTree k o h) c x.1)

include h in
/-- A fixed string net is determined by its value, and every morphism of the centre is one. -/
theorem bijective_treeNetValue : Function.Bijective (treeNetValue k o h hdim) := by
  classical
  have : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  have hidem := isIdempotentElem_plaquettes k M o base Y hdim h.face_base (C := C)
  have hcomm : ((Finset.univ : Finset V) : Set V).Pairwise fun p q => Commute
      (extendedPlaquette k (C := C) M o base Y p) (extendedPlaquette k M o base Y q) :=
    fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q
  let P := Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base Y) hcomm
  obtain ⟨X₀, ψ₀, hn⟩ := exists_isNormalGraph h o
  have := hn.isIso_wordValue h
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun g => ?_⟩
  · have hx0 : evalTree k o h x.1 = 0 :=
      (congrArg (DrinfeldCenter.forget C).map hx).trans (DrinfeldCenter.forget_map_zero _ _)
    obtain ⟨r, hr, _, ⟨φ, rfl⟩, hsum⟩ := Submodule.mem_sup.1
      ((iSup_ker_sup_range_rootPlane (k := k) h hn).ge (Submodule.mem_top (x := x.1)))
    have hφ : φ = 0 := by
      rw [← cancel_mono (wordValue h (leafMate M o base Y X₀ ψ₀) (pairTo o X₀)),
        Limits.zero_comp, ← evalTree_rootPlane (k := k) h]
      rwa [← hsum, map_add, LinearMap.mem_ker.1 (iSup_ker_le_ker_evalTree h hdim hr), zero_add] at hx0
    rw [hφ, map_zero, add_zero] at hsum
    refine Subtype.ext ?_
    rw [← (noncommProd_apply_eq_self_iff _ hidem Finset.univ hcomm x.1).2
      fun p _ => (mem_fixedNets k M o base Y).1 x.2 p, ← hsum]
    exact LinearMap.mem_ker.1 (iSup_ker_le_ker_noncommProd h hdim hr)
  · let f : 𝟙_ C ⟶ (treeBlock M base Y f₀ T).1 := (DrinfeldCenter.forget C).map g
    refine ⟨⟨P (rootPlane k h X₀ ψ₀ (f ≫ inv (wordValue h (leafMate M o base Y X₀ ψ₀)
        (pairTo o X₀)))), ?_⟩, DrinfeldCenter.hom_ext ?_⟩
    · exact (range_noncommProd _ hidem fun p q _ =>
        commute_extendedPlaquette k M o base Y p q).le ⟨_, rfl⟩
    · refine (evalTree_noncommProd_extendedPlaquette o h hdim _).trans ?_
      rw [evalTree_rootPlane h, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      exact encircleAverage_of_hom k hdim g

/-- **The space of a sphere with discs.**  The string nets of a tree sphere fixed by all
plaquettes are the morphisms of the centre from the unit to the product of the duals of the
colours of the discs. -/
def treeNetEquiv : fixedNets k M o base Y ≃ₗ[k]
    (𝟙_ (DrinfeldCenter C) ⟶ treeObject M base Y f₀ T) :=
  LinearEquiv.ofBijective (treeNetValue k o h hdim) (bijective_treeNetValue k o h hdim)

/-- The isomorphism is given by the evaluation. -/
theorem evalTree_eq_forget_map_treeNetEquiv (x : fixedNets k M o base Y) :
    evalTree k o h x.1 = (DrinfeldCenter.forget C).map (treeNetEquiv k o h hdim x) :=
  rfl

end ShortProofs.TuraevViroExtended
