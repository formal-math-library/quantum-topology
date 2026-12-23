import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.SatakeTheory.GroundLinear.UnitProduct

/-!
# Forgetting the action

Complexes of `k`-modules act on complexes of `A`-modules.  Forgetting the action and putting the
unit complex in place of every complex of `A`-modules is a functor on the operator category.  It
keeps the complexes of `k`-modules and their tensor products, but it does not keep the tensor
products of both kinds of complexes.

## Main definitions and results

* `SatakeTheory.ActionTuple.forgetAction k A`: the functor;
* `SatakeTheory.ActionTuple.ofComplexes_comp_forgetAction`: it keeps complexes of `k`-modules;
* `SatakeTheory.ActionTuple.forgetAction_map_single`: it is constant on complexes of `A`-modules.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace SatakeTheory

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- The zero map of dg modules. -/
def zeroHom {R : DGAlgCat.{u} k} (M N : DGModule R) : M ⟶ N :=
  dgModuleHom 0 (fun r _ => (smul_zero r).symm) (fun _ => zero_mem _) fun _ => (map_zero _).symm

namespace ActionEntry

/-- A complex of `k`-modules, or the unit complex in place of a complex of `A`-modules. -/
noncomputable def plain (x : ActionEntry k A) : SemifreeModule (groundAlgebra k).obj :=
  match x with
  | .inl V => V
  | .inr _ => ActionTuple.unitComplex k

/-- The identity on complexes of `k`-modules, zero on the unit complex. -/
noncomputable def fromPlain (x : ActionEntry k A) : x.plain.toDGModule ⟶ x.toDGModule :=
  match x with
  | .inl V => 𝟙 V.toDGModule
  | .inr _ => zeroHom _ _

/-- The identity on the unit complex, zero on complexes of `k`-modules. -/
noncomputable def plainToUnit (x : ActionEntry k A) :
    x.plain.toDGModule ⟶ (ActionTuple.unitComplex k).toDGModule :=
  match x with
  | .inl _ => zeroHom _ _
  | .inr _ => 𝟙 _

/-- Elements of the plain complex are equal if both maps take them to equal elements. -/
theorem plain_ext {x : ActionEntry k A} {v w : x.plain.toDGModule.carrier}
    (h₁ : x.isRight = false → x.fromPlain.toLinearMap v = x.fromPlain.toLinearMap w)
    (h₂ : x.isRight = true → x.plainToUnit.toLinearMap v = x.plainToUnit.toLinearMap w) :
    v = w := by
  match x with
  | .inl _ => exact h₁ rfl
  | .inr _ => exact h₂ rfl

end ActionEntry

/-- A sum of truth values that is one has one true term. -/
theorem exists_eq_singleton {p : ℕ} {S : Finset (Fin p)} {c : Fin p → Bool}
    (h : ∑ a ∈ S, (c a).toNat = 1) : ∃ a, (S.filter fun a => c a = true) = {a} := by
  refine Finset.card_eq_one.1 ((Finset.card_filter _ _).trans
    (Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h))
  cases c a <;> rfl

/-- A map of dg modules, as a multilinear map with one input. -/
def unaryMap {R : CommDGAlgCat.{u} k} {p : ℕ} (M : Fin p → DGModule R.obj) (a : Fin p)
    {S : Finset (Fin p)} (hS : S = {a}) {N : DGModule R.obj} (g : M a ⟶ N) :
    MultilinearMap (𝟙 R.obj) M S N :=
  .ofSemilinear (𝟙 R.obj) M a hS N g.toLinearMap.toAddMonoidHom g.map_mem
    (fun r u => g.toLinearMap.map_smul r u) g.map_d

/-- The sign of regrouping depends on the pointed map at the inputs alone. -/
lemma crossing_congr {p q : ℕ} {α β : Fin p → Option (Fin q)} {S : Finset (Fin p)}
    (h : ∀ a ∈ S, α a = β a) (d : Fin p → ℤ) : crossing α S d = crossing β S d :=
  Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
    if_congr (by rw [Crosses, Crosses, h a ha, h b hb]) rfl rfl

section Map

variable {p : ℕ} {M : Fin p → ActionEntry k A} {S S' : Finset (Fin p)}

/-- The multilinear map that remains when complexes of `k`-modules do not act. -/
noncomputable def plainMap (y : ActionEntry k A)
    (hS : S' = S.filter fun a => (M a).isRight = y.isRight)
    (hc : ∑ a ∈ S, (M a).isRight.toNat = y.isRight.toNat)
    (f : MultilinearMap (𝟙 (groundAlgebra k).obj) (fun a => (M a).plain.toDGModule) S
      y.toDGModule) :
    MultilinearMap (𝟙 (groundAlgebra k).obj) (fun a => (M a).plain.toDGModule) S'
      y.plain.toDGModule :=
  match y with
  | .inl _ =>
    have h : S = S' := hS.symm ▸ (Finset.filter_true_of_mem fun a ha =>
      Bool.toNat_eq_zero.1 (Finset.sum_eq_zero_iff.1 hc a ha)).symm
    h ▸ f
  | .inr _ =>
    have h : ∃ a, S' = {a} := hS ▸ exists_eq_singleton hc
    unaryMap _ h.choose h.choose_spec (M h.choose).plainToUnit

variable {y : ActionEntry k A} (hS : S' = S.filter fun a => (M a).isRight = y.isRight)
  (hc : ∑ a ∈ S, (M a).isRight.toNat = y.isRight.toNat)
  (f : MultilinearMap (𝟙 (groundAlgebra k).obj) (fun a => (M a).plain.toDGModule) S y.toDGModule)
  (x : ∀ a, (M a).plain.toDGModule.Homog)

theorem fromPlain_plainMap (hy : y.isRight = false) :
    y.fromPlain.toLinearMap ((plainMap y hS hc f).toFun x) = f.toFun x := by
  match y with
  | .inl W =>
    obtain rfl : S = S' := hS.symm ▸ (Finset.filter_true_of_mem fun a ha =>
      Bool.toNat_eq_zero.1 (Finset.sum_eq_zero_iff.1 hc a ha)).symm
    rfl
  | .inr K => exact absurd hy (by simp)

theorem plainToUnit_plainMap (hy : y.isRight = true) {a : Fin p} (ha : a ∈ S') :
    y.plainToUnit.toLinearMap ((plainMap y hS hc f).toFun x) =
      (M a).plainToUnit.toLinearMap (x a).val := by
  match y with
  | .inl W => exact absurd hy (by simp)
  | .inr K =>
    have h : ∃ a, S' = {a} := hS ▸ exists_eq_singleton hc
    obtain rfl : a = h.choose := Finset.mem_singleton.1 (h.choose_spec ▸ ha)
    rfl

end Map

section Ground

variable {n m : FinPtd.{u}} {M : Fin n.card → DGModule (groundAlgebra k).obj}
  {N : Fin m.card → DGModule (groundAlgebra k).obj}
  (F : (⟨groundAlgebra k, n, M⟩ : ModuleTuple.{u} k) ⟶ ⟨groundAlgebra k, m, N⟩)

/-- The multilinear maps of a map of tuples over the ground algebra. -/
noncomputable def groundMaps (j : Fin m.card) :
    MultilinearMap (𝟙 (groundAlgebra k).obj) M (fibre F.indexHom j) (N j) :=
  (congrArg (fun φ => φ.hom) (groundAlgebra_hom_ext F.algHom (𝟙 _)) :
    F.algHom.hom = 𝟙 (groundAlgebra k).obj) ▸ F.maps j

lemma groundMaps_toFun (j : Fin m.card) : (groundMaps F j).toFun = (F.maps j).toFun := by
  obtain ⟨φ, α, F⟩ := F
  obtain rfl : φ = 𝟙 _ := groundAlgebra_hom_ext _ _
  rfl

end Ground

namespace ActionTuple

variable {X Y Z : ActionTuple k A}

/-- The tuple with the unit complex in place of each complex of `A`-modules. -/
noncomputable def plain (X : ActionTuple k A) : SemifreeOperators (groundAlgebra k) :=
  ⟨X.index, fun a => (X.obj a).plain⟩

/-- The maps of the plain complexes to the members. -/
noncomputable def fromPlain (X : ActionTuple k A) : X.plain.toModuleTuple ⟶ X.toModuleTuple :=
  familyHom fun a => (X.obj a).fromPlain

/-- A map of tuples sends complexes of `A`-modules that it keeps to complexes of `A`-modules. -/
lemma isRight_of_indexHom (F : X ⟶ Y) {a : Fin X.index.card} {j : Fin Y.index.card}
    (h : F.1.indexHom a = some j) (ha : (X.obj a).isRight = true) :
    (Y.obj j).isRight = true := by
  have h₁ := Finset.single_le_sum (f := fun a => (X.obj a).isRight.toNat)
    (fun _ _ => Nat.zero_le _) (mem_fibre.2 h)
  rw [(F.2 j).1, ha] at h₁
  cases hj : (Y.obj j).isRight
  · rw [hj] at h₁
    exact absurd h₁ (by decide)
  · rfl

lemma isRight_eq_false (F : X ⟶ Y) {a : Fin X.index.card} {j : Fin Y.index.card}
    (h : F.1.indexHom a = some j) (hj : (Y.obj j).isRight = false) :
    (X.obj a).isRight = false :=
  Bool.eq_false_iff.2 fun ha => absurd (hj.symm.trans (isRight_of_indexHom F h ha)) (by decide)

/-- The map of positions that forgets the complexes of `k`-modules that act. -/
def plainIndex (F : X ⟶ Y) : X.index ⟶ Y.index := fun a =>
  (F.1.indexHom a).filter fun j => (X.obj a).isRight == (Y.obj j).isRight

lemma plainIndex_eq_some (F : X ⟶ Y) {a : Fin X.index.card} {j : Fin Y.index.card} :
    plainIndex F a = some j ↔
      F.1.indexHom a = some j ∧ (X.obj a).isRight = (Y.obj j).isRight := by
  rw [plainIndex, Option.filter_eq_some_iff, beq_iff_eq]

lemma fibre_plainIndex (F : X ⟶ Y) (j : Fin Y.index.card) : fibre (plainIndex F) j =
    (fibre F.1.indexHom j).filter fun a => (X.obj a).isRight = (Y.obj j).isRight := by
  ext a
  rw [mem_fibre, plainIndex_eq_some, Finset.mem_filter, mem_fibre]

lemma fibre_plainIndex_of_eq_false (F : X ⟶ Y) {j : Fin Y.index.card}
    (hj : (Y.obj j).isRight = false) : fibre (plainIndex F) j = fibre F.1.indexHom j :=
  (fibre_plainIndex F j).trans (Finset.filter_true_of_mem fun _ ha =>
    (isRight_eq_false F (mem_fibre.1 ha) hj).trans hj.symm)

lemma plainIndex_id (X : ActionTuple k A) : plainIndex (𝟙 X) = 𝟙 X.index := by
  funext a
  exact (plainIndex_eq_some _).2 ⟨rfl, rfl⟩

lemma plainIndex_comp (F : X ⟶ Y) (G : Y ⟶ Z) :
    plainIndex (F ≫ G) = plainIndex F ≫ plainIndex G := by
  funext a
  ext l
  change _ ↔ (plainIndex F a).bind (plainIndex G) = some l
  rw [plainIndex_eq_some, Option.bind_eq_some_iff]
  simp only [plainIndex_eq_some]
  constructor
  · rintro ⟨h, hl⟩
    obtain ⟨j, hj, hjl⟩ := Option.bind_eq_some_iff.1 h
    have e : (X.obj a).isRight = (Y.obj j).isRight := Bool.eq_iff_iff.2
      ⟨isRight_of_indexHom F hj, fun h => hl.trans (isRight_of_indexHom G hjl h)⟩
    exact ⟨j, ⟨hj, e⟩, hjl, e.symm.trans hl⟩
  · rintro ⟨j, ⟨hj, e⟩, hjl, e'⟩
    exact ⟨Option.bind_eq_some_iff.2 ⟨j, hj, hjl⟩, e.trans e'⟩

/-- Forgetting the action, on maps of tuples. -/
noncomputable def plainHom (F : X ⟶ Y) : X.plain ⟶ Y.plain :=
  ⟨{ algHom := 𝟙 _
     indexHom := plainIndex F
     maps := fun j => plainMap (Y.obj j) (fibre_plainIndex F j) (F.2 j).1
      (groundMaps (X.fromPlain ≫ F.1) j) }, rfl⟩

lemma fromPlain_plainHom (F : X ⟶ Y) {j : Fin Y.index.card} (hj : (Y.obj j).isRight = false)
    (x : ∀ a, (X.obj a).plain.toDGModule.Homog) :
    (Y.obj j).fromPlain.toLinearMap (((plainHom F).1.maps j).toFun x) =
      (F.1.maps j).toFun fun a => applyHomog (X.obj a).fromPlain (x a) :=
  (fromPlain_plainMap _ _ _ x hj).trans ((congrFun (groundMaps_toFun _ j) x).trans
    (familyHom_comp_maps _ F.1 j x))

lemma plainToUnit_plainHom (F : X ⟶ Y) {j : Fin Y.index.card} (hj : (Y.obj j).isRight = true)
    {a : Fin X.index.card} (ha : plainIndex F a = some j)
    (x : ∀ a, (X.obj a).plain.toDGModule.Homog) :
    (Y.obj j).plainToUnit.toLinearMap (((plainHom F).1.maps j).toFun x) =
      (X.obj a).plainToUnit.toLinearMap (x a).val :=
  plainToUnit_plainMap _ _ _ x hj (mem_fibre.2 ha)

/-- Maps of plain tuples are equal if their maps of positions and their values are. -/
theorem plain_hom_ext {F G : X.plain ⟶ Y.plain} (h : F.1.indexHom = G.1.indexHom)
    (h₁ : ∀ j x, (Y.obj j).isRight = false →
      (Y.obj j).fromPlain.toLinearMap ((F.1.maps j).toFun x) =
        (Y.obj j).fromPlain.toLinearMap ((G.1.maps j).toFun x))
    (h₂ : ∀ j x, (Y.obj j).isRight = true →
      (Y.obj j).plainToUnit.toLinearMap ((F.1.maps j).toFun x) =
        (Y.obj j).plainToUnit.toLinearMap ((G.1.maps j).toFun x)) : F = G :=
  Subtype.ext (ModuleTuple.Hom.ext (groundAlgebra_hom_ext _ _) h fun j x =>
    ActionEntry.plain_ext (h₁ j x) (h₂ j x))

lemma plainHom_id (X : ActionTuple k A) : plainHom (𝟙 X) = 𝟙 X.plain :=
  plain_hom_ext (plainIndex_id X) (fun _ x hj => fromPlain_plainHom (𝟙 X) hj x) fun j x hj =>
    plainToUnit_plainHom (𝟙 X) hj (congrFun (plainIndex_id X) j) x

/-- One complex of `A`-modules goes to a complex of `A`-modules when the action is forgotten. -/
lemma exists_fibre_plainIndex (F : X ⟶ Y) {j : Fin Y.index.card}
    (hj : (Y.obj j).isRight = true) : ∃ a, fibre (plainIndex F) j = {a} := by
  rw [fibre_plainIndex, hj]
  exact exists_eq_singleton ((F.2 j).1.trans (congrArg Bool.toNat hj))

lemma plainHom_comp (F : X ⟶ Y) (G : Y ⟶ Z) : plainHom (F ≫ G) = plainHom F ≫ plainHom G := by
  refine plain_hom_ext (plainIndex_comp F G) (fun l x hl => ?_) fun l x hl => ?_
  · refine (fromPlain_plainHom (F ≫ G) hl x).trans (Eq.trans ?_
      ((map_zsmul (Z.obj l).fromPlain.toLinearMap _ _).trans
        (congrArg _ (fromPlain_plainHom G hl _))).symm)
    refine congrArg₂ (fun (s : ℤ) (w : (Z.obj l).toDGModule.carrier) => s • w) ?_
      ((G.1.maps l).toFun_congr_val fun j hj =>
        (fromPlain_plainHom F (isRight_eq_false G (mem_fibre.1 hj) hl) x).symm)
    have hS : fibre (plainIndex F ≫ plainIndex G : X.index ⟶ Z.index) l =
        fibre (F ≫ G).1.indexHom l :=
      (congrArg (fun α : X.index ⟶ Z.index => fibre α l) (plainIndex_comp F G)).symm.trans
        (fibre_plainIndex_of_eq_false (F ≫ G) hl)
    have hF : ∀ a ∈ fibre (F ≫ G).1.indexHom l, plainIndex F a = F.1.indexHom a := fun a ha => by
      obtain ⟨j, hj, hjl⟩ := Option.bind_eq_some_iff.1 (mem_fibre.1 ha)
      have h := isRight_eq_false G hjl hl
      exact ((plainIndex_eq_some F).2 ⟨hj, (isRight_eq_false F hj h).trans h.symm⟩).trans hj.symm
    refine congrArg (fun z : ℤ => (z.negOnePow : ℤ)) (Eq.trans (crossing_congr hF _).symm ?_)
    exact congrArg (fun S => crossing (plainIndex F) S fun a => (x a).degree) hS.symm
  · obtain ⟨a, ha⟩ := exists_fibre_plainIndex (F ≫ G) hl
    have ha' := mem_fibre.1 (ha ▸ Finset.mem_singleton_self a : a ∈ fibre (plainIndex (F ≫ G)) l)
    refine (plainToUnit_plainHom (F ≫ G) hl ha' x).trans (Eq.trans ?_
      (map_zsmul (Z.obj l).plainToUnit.toLinearMap _ _).symm)
    rw [plainIndex_comp] at ha ha'
    obtain ⟨j, hj, hjl⟩ := Option.bind_eq_some_iff.1 ha'
    refine Eq.trans ?_ (congrArg _ ((plainToUnit_plainHom G hl hjl _).trans
      (plainToUnit_plainHom F (((plainIndex_eq_some G).1 hjl).2.trans hl) hj x))).symm
    have h₀ : crossing (plainIndex F) (fibre (plainIndex F ≫ plainIndex G : X.index ⟶ Z.index) l)
        (fun a => (x a).degree) = 0 := by
      refine crossing_eq_zero _ fun b hb c hc h => ?_
      rw [ha, Finset.mem_singleton] at hb hc
      exact h.1.ne (hb.trans hc.symm)
    refine Eq.trans ?_ (congrArg (fun z : ℤ => (z.negOnePow : ℤ) • _) h₀).symm
    rw [Int.negOnePow_zero, Units.val_one, one_smul]

variable (k A) in
/-- Forgetting the action. -/
noncomputable def forgetAction : ActionTuple k A ⥤ SemifreeOperators (groundAlgebra k) where
  obj := plain
  map := plainHom
  map_id := plainHom_id
  map_comp := plainHom_comp

/-- Complexes of `k`-modules stay as they are. -/
lemma ofComplexes_comp_forgetAction : ofComplexes k A ⋙ forgetAction k A = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun X Y F => heq_of_eq
    (plain_hom_ext (X := (ofComplexes k A).obj X) (Y := (ofComplexes k A).obj Y)
      (funext fun _ => Option.ext fun _ => (plainIndex_eq_some _).trans (and_iff_left rfl))
      (fun _ x hj => fromPlain_plainHom ((ofComplexes k A).map F) hj x)
      fun _ _ hj => absurd hj (by simp [ofComplexes]))

/-- Chain maps of complexes of `A`-modules go to the identity of the unit complex. -/
lemma forgetAction_map_single {K L : ChainComplex (ModuleCat.{u} A) ℤ} (f : K ⟶ L) :
    (forgetAction k A).map ((single k A).map f) =
      𝟙 (⟨FinPtd.of 1, fun _ => unitComplex k⟩ : SemifreeOperators (groundAlgebra k)) := by
  have h : ∀ a : Fin 1, plainIndex ((single k A).map f) a = some a := fun _ =>
    (plainIndex_eq_some ((single k A).map f)).2 ⟨rfl, rfl⟩
  exact plain_hom_ext (X := (single k A).obj K) (Y := (single k A).obj L) (funext h)
    (fun _ _ hj => absurd hj (by simp [single]))
    fun j x hj => plainToUnit_plainHom ((single k A).map f) hj (h j) x

end ActionTuple

end SatakeTheory
