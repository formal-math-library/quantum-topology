/-
The Deligne–Kelly product and the category of vector spaces as universal 1-cells between families of
locally presentable linear categories.
-/
import Canon.Lemmas.PrOperad.ModuleCat
import Canon.Lemmas.PrTensor.CompactGenerators
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.EilenbergWatts
import Canon.Lemmas.PrTensor.PrOp2.Cells

/-!
# Universal 1-cells between families of locally presentable linear categories

Let `T` be a functor of two variables that exhibits `P` as a Deligne–Kelly product of `A` and `B`.
It is a 1-cell from the family of the two categories `A` and `B` to `P`, and every 1-cell from this
family to a category `D` that uses both variables factors through it, up to isomorphism, in
essentially one way.  In the same way the line in the category of vector spaces is a universal
1-cell of no variable.

## Main results

* `PrTensor.PrOp2.exists_ofBifunctor_comp_iso`,
  `PrTensor.PrOp2.existsUnique_ofBifunctor_whiskerLeft_eq`: the universal property of a
  Deligne–Kelly product.
* `PrTensor.PrOp2.exists_lineHom_comp_iso`, `PrTensor.PrOp2.existsUnique_lineHom_whiskerLeft_eq`:
  the category of vector spaces is the unit.
-/

universe w

open CategoryTheory CategoryTheory.Limits

namespace PrTensor.PrOp2

variable {k : Type w} [Field k] {A B P D : Pr.{w, w, w + 1} k}

/-- Every isomorphism between the functors of two variables of two 1-cells with the same index map
comes from an isomorphism of the 1-cells. -/
theorem Hom.nonempty_iso_of_toBifunctor {f g : pair A B ⟶ one D} (h : f.index = g.index)
    (e : toBifunctor f ≅ toBifunctor g) : Nonempty (f ≅ g) := by
  obtain ⟨η, hη, -⟩ := existsUnique_toBifunctor h e.hom
  obtain ⟨η', hη', -⟩ := existsUnique_toBifunctor h.symm e.inv
  refine ⟨⟨η, η', ?_, ?_⟩⟩
  · refine (existsUnique_toBifunctor rfl (𝟙 (toBifunctor f))).unique (fun a b => ?_) fun a b => rfl
    exact (congrArg₂ (· ≫ ·) (hη a b) (hη' a b)).trans
      (NatTrans.congr_app (NatTrans.congr_app e.hom_inv_id a) b)
  · refine (existsUnique_toBifunctor rfl (𝟙 (toBifunctor g))).unique (fun a b => ?_) fun a b => rfl
    exact (congrArg₂ (· ≫ ·) (hη' a b) (hη a b)).trans
      (NatTrans.congr_app (NatTrans.congr_app e.inv_hom_id a) b)

section

variable {T : A ⥤ B ⥤ P} (hT : IsDeligneKellyProduct k T)
include hT

/-- Every 1-cell from the family of two categories `A` and `B` to a category `D` that sends both
indices to the index of `D` is, up to isomorphism, the composite of the universal functor of a
Deligne–Kelly product `P` of `A` and `B` with a cocontinuous linear functor from `P` to `D`. -/
theorem exists_ofBifunctor_comp_iso (g : pair A B ⟶ one D)
    (hg : ∀ i, g.index i = some (0 : Fin 1)) :
    ∃ h : one P ⟶ one D, h.index (0 : Fin 1) = some (0 : Fin 1) ∧
      Nonempty (Hom.ofBifunctor T hT.isCocontinuousBilinear ≫ h ≅ g) := by
  have := hT.isEquivalence D
  let Φ := postcompBilinear k D T hT.isCocontinuousBilinear
  let F : (cocontinuousBilinear k A B D).FullSubcategory :=
    ⟨Hom.toBifunctor g, Hom.isCocontinuousBilinear_toBifunctor g hg⟩
  refine ⟨Hom.ofFunctor (Φ.objPreimage F).obj (Φ.objPreimage F).property, rfl, ?_⟩
  exact Hom.nonempty_iso_of_toBifunctor (funext fun i => (hg i).symm)
    (Functor.isoWhiskerRight (Hom.toBifunctorOfBifunctorIso T hT.isCocontinuousBilinear)
      ((Functor.whiskeringRight B P D).obj (Φ.objPreimage F).obj) ≪≫
        (cocontinuousBilinear k A B D).ι.mapIso (Φ.objObjPreimageIso F))

/-- Every 2-cell between the composites of the universal functor of a Deligne–Kelly product `P` with
two cocontinuous linear functors from `P` to `D` comes from exactly one 2-cell between these
functors. -/
theorem existsUnique_ofBifunctor_whiskerLeft_eq (h h' : one P ⟶ one D)
    (hh : h.index (0 : Fin 1) = some (0 : Fin 1)) (hh' : h'.index (0 : Fin 1) = some (0 : Fin 1))
    (β : Hom.ofBifunctor T hT.isCocontinuousBilinear ≫ h ⟶
      Hom.ofBifunctor T hT.isCocontinuousBilinear ≫ h') :
    ∃! θ : h ⟶ h',
      Bicategory.whiskerLeft (Hom.ofBifunctor T hT.isCocontinuousBilinear) θ = β := by
  have hi : h.index = h'.index := funext fun j => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
    exact hh.trans hh'.symm
  have hH := Hom.isCocontinuousLinear_toFunctor h hh
  have hH' := Hom.isCocontinuousLinear_toFunctor h' hh'
  obtain ⟨γ, hγ⟩ := hT.exists_natTrans_app hH hH'
    (fun a b => β.natTrans.app ((Hom.pairFunctor A B).obj (a, b)) (0 : Fin 1))
    fun {a a' b b'} f g =>
      congrFun (β.natTrans.naturality ((Hom.pairFunctor A B).map (X := (a, b)) (Y := (a', b'))
        (f, g))) (0 : Fin 1)
  obtain ⟨θ, hθ, huniq⟩ := Hom.existsUnique_toFunctor hi γ
  refine ⟨θ, (Hom.existsUnique_toBifunctor β.2 (Functor.curry.map
    (Functor.whiskerLeft (Hom.pairFunctor A B) (Functor.whiskerRight β.natTrans
      (Pi.eval (fun _ : Fin 1 => (D : Type (w + 1))) 0))))).unique
        (fun a b => (hθ _).trans (hγ a b)) fun a b => rfl, fun θ' h'' => huniq θ' ?_⟩
  have e : Functor.whiskerLeft (Functor.pi' fun _ : Fin 1 => 𝟭 (P : Type (w + 1)))
      (Functor.whiskerRight θ'.natTrans (Pi.eval (fun _ : Fin 1 => (D : Type (w + 1))) 0)) = γ :=
    hT.natTrans_ext hH hH' fun a b => by
      rw [hγ, ← h'']
      rfl
  exact NatTrans.congr_app e

end

/-! ### The unit -/

/-- Every object of a cocomplete linear category is the value at the line of a cocontinuous linear
functor on the category of vector spaces. -/
theorem exists_obj_iso {E : Type (w + 1)} [Category.{w} E] [Preadditive E] [Linear k E]
    [HasColimitsOfSize.{w, w} E] (x : E) : ∃ T : ModuleCat.{w} k ⥤ E,
      IsCocontinuousLinear k T ∧ Nonempty (T.obj (ModuleCat.of k k) ≅ x) := by
  obtain ⟨T, adj, hT⟩ := PrTensorLemmas.exists_copowerAdjunction k x
  let Y := (linearCoyoneda k E).obj (Opposite.op x)
  refine ⟨T, hT, ⟨(Coyoneda.ext x (T.obj (ModuleCat.of k k))
    (fun {z} f => (adj.homEquiv _ z).symm (PrTensorLemmas.vec k (Y.obj z) f))
    (fun {z} f => (adj.homEquiv _ z f).hom (1 : k)) (fun {z} f => ?_) (fun {z} f => ?_)
      fun {z z'} f g => ?_).symm⟩⟩
  · rw [Equiv.apply_symm_apply]
    exact one_smul k f
  · rw [Equiv.symm_apply_eq]
    exact ModuleCat.hom_ext (LinearMap.ext_ring (one_smul k _))
  · rw [adj.homEquiv_naturality_right]
    rfl

variable (k) in
/-- The category of vector spaces, as a locally presentable linear category. -/
abbrev vect : Pr.{w, w, w + 1} k where
  carrier := ModuleCat.{w} k
  isLocallyPresentable := isLocallyPresentable_moduleCat k

variable (k) in
/-- The 1-cell from the empty family to the category of vector spaces that stands for the line. -/
def lineHom : empty k ⟶ one (vect k) :=
  Hom.ofObj (D := vect k) (ModuleCat.of k k)

/-- Every 1-cell from the empty family to a category is, up to isomorphism, the composite of the
line with a cocontinuous linear functor. -/
theorem exists_lineHom_comp_iso (g : empty k ⟶ one D) :
    ∃ h : one (vect k) ⟶ one D, h.index (0 : Fin 1) = some (0 : Fin 1) ∧
      Nonempty (lineHom k ≫ h ≅ g) := by
  have := hasColimitsOfSize_carrier D
  obtain ⟨T, hT, ⟨e⟩⟩ := exists_obj_iso (k := k) (Hom.toObj g)
  refine ⟨Hom.ofFunctor T hT, rfl, ?_⟩
  rw [← Hom.ofObj_toObj g]
  exact ⟨isoMk (NatIso.ofComponents (fun x => Pi.isoMk fun _ => e) fun {x y} f => by
      obtain rfl : x = y := funext fun i => i.elim0
      obtain rfl : f = 𝟙 _ := funext fun i => i.elim0
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id]) (funext fun i => i.elim0)⟩

/-- The 2-cells between the composites of the line with two cocontinuous linear functors are induced
by exactly one 2-cell between the functors. -/
theorem existsUnique_lineHom_whiskerLeft_eq (h h' : one (vect k) ⟶ one D)
    (hh : h.index (0 : Fin 1) = some (0 : Fin 1)) (hh' : h'.index (0 : Fin 1) = some (0 : Fin 1))
    (β : lineHom k ≫ h ⟶ lineHom k ≫ h') :
    ∃! θ : h ⟶ h', Bicategory.whiskerLeft (lineHom k) θ = β := by
  obtain ⟨_, _, _⟩ := Hom.isCocontinuousLinear_toFunctor h hh
  obtain ⟨_, _, _⟩ := Hom.isCocontinuousLinear_toFunctor h' hh'
  obtain ⟨θ, hθ⟩ := PrTensorLemmas.exists_natTrans_app_unit (Hom.toFunctor h) (Hom.toFunctor h')
    (β.natTrans.app (fun i => i.elim0) (0 : Fin 1))
  have hi : h.index = h'.index := funext fun j => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
    exact hh.trans hh'.symm
  obtain ⟨η, hη, hη'⟩ := Hom.existsUnique_toFunctor hi θ
  refine ⟨η, ?_, fun η' h'' => hη' η' ?_⟩
  · refine hom₂_ext (NatTrans.ext (funext fun x => funext fun j => ?_))
    obtain rfl : x = fun i => i.elim0 := funext fun i => i.elim0
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
    exact (hη _).trans hθ
  · let θ' : Hom.toFunctor h ⟶ Hom.toFunctor h' :=
      Functor.whiskerLeft _ (Functor.whiskerRight η'.natTrans _)
    have e : θ' = θ := PrTensorLemmas.natTrans_ext_of_app_unit (by rw [hθ, ← h'']; rfl)
    exact NatTrans.congr_app e

end PrTensor.PrOp2
