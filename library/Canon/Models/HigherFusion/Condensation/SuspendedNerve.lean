import Canon.Lemmas.HigherCat.DiscreteDouble
import Canon.Lemmas.HigherCat.ElementsSegal
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.StrictSegalGlue
import Canon.Lemmas.HigherCat.SuspensionSegal
import Canon.Lemmas.HigherCat.ZeroLineSquareComplete

/-!
# The suspension of the nerve of a category

When every isomorphism of a category is an identity, the suspension of its nerve, the 2-category
with two objects `0` and `1` and that category of morphisms from `0` to `1`, is a complete
2-fold Segal space.

## Main results

* `HigherFusion.SuspendedNerve.isCompleteNFoldSegal`: the suspension of the nerve is complete.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.SuspendedNerve

variable (C : Type u) [Category.{u} C]

/-- The sets of simplices of the suspension of the nerve of `C`. -/
def sets : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u :=
  suspension.obj (discreteSpace.obj (nerve C)) ⋙ (evaluation _ _).obj (op ⦋0⦌)

/-- The suspension of the nerve has discrete levels. -/
def discreteIso : sets C ⋙ discrete ≅ suspension.obj (discreteSpace.obj (nerve C)) :=
  NatIso.ofComponents
    (fun K => NatIso.ofComponents
      (fun j => Equiv.toIso
        { toFun := fun p => (⟨p.1, p.2⟩ :
            SuspensionSimplex (discreteSpace.obj (nerve C)) K.unop j)
          invFun := fun p => (⟨p.1, p.2⟩ :
            SuspensionSimplex (discreteSpace.obj (nerve C)) K.unop (op ⦋0⦌))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
      (fun θ => by
        ext p
        refine SuspensionSimplex.ext rfl ?_
        obtain ⟨⟨c, z⟩, hp⟩ := p
        cases z <;> rfl))
    (fun f => by
      ext j p
      rfl)

variable {C}

/-- A simplex over a constant map to `⦋1⦌` is determined by the map. -/
theorem ext_const {K : (Fin 2 → SimplexCategory)ᵒᵖ} {p q : (sets C).obj K}
    (h : p.1.1.down = q.1.1.down) (hc : IsConstantMap p.1.1.down) : p = q :=
  SuspensionSimplex.ext_of_isConstantMap h hc

variable (C) in
/-- In the first direction the sets of simplices are strict Segal. -/
theorem isStrictSegal_first (k : Fin 2 → SimplexCategory) :
    SSet.IsStrictSegal ((sliceFunctor 0 k).op ⋙ sets C) := by
  let Z := discreteSpace.obj (nerve C)
  have : SSet.KanComplex (Z.obj (op fun j : Fin 1 => k j.succ)) := discrete_kanComplex _
  have h := isSegalSpace_suspension_curry_comp_evaluation Z (op fun j : Fin 1 => k j.succ)
  rw [curry_comp_evaluation (suspension.obj Z) _ (k 0), consAt_obj_succ] at h
  exact (isSegalSpace_comp_discrete_iff_isStrictSegal _).1
    (h.of_iso (Functor.isoWhiskerLeft (sliceFunctor 0 k).op (discreteIso C).symm))

variable (C) in
/-- The simplices over the maps from a fixed `a` to `⦋1⦌`: a point over a constant map, the nerve
over each other map. -/
def row (a : SimplexCategory) : SSet.{u} where
  obj b := {p : ULift.{u} (a ⟶ ⦋1⦌) × Option ((nerve C).obj b) //
    p.2 = none ↔ IsConstantMap p.1.down}
  map θ := ↾fun p => ⟨(p.1.1, p.1.2.map ((nerve C).map θ)), by
    rw [Option.map_eq_none_iff]; exact p.2⟩
  map_id b := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨⟨c, z⟩, hp⟩ => ?_
    refine Subtype.ext (Prod.ext rfl ?_)
    cases z
    · rfl
    · exact congrArg some (Functor.map_id_apply (nerve C) _ _)
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨⟨c, z⟩, hp⟩ => ?_
    refine Subtype.ext (Prod.ext rfl ?_)
    cases z
    · rfl
    · exact congrArg some (Functor.map_comp_apply (nerve C) _ _ _)

variable (C) in
/-- The second direction is a row. -/
def rowIso (k : Fin 2 → SimplexCategory) : (sliceFunctor 1 k).op ⋙ sets C ≅ row C (k 0) :=
  NatIso.ofComponents
    (fun b => Equiv.toIso
      { toFun := fun p => ⟨(p.1.1, p.1.2), p.2⟩
        invFun := fun p => ⟨(p.1.1, p.1.2), p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
    (fun {a b} θ => by
      ext p
      obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := p
      have e : (sliceFunctor 1 k).map θ.unop 0 ≫ c = c := Category.id_comp _
      refine Subtype.ext (Prod.ext (ULift.ext _ _ e) ?_)
      show (if IsConstantMap ((sliceFunctor 1 k).map θ.unop 0 ≫ c) then none else _) =
        z.map ((nerve C).map θ)
      by_cases h : IsConstantMap c
      · obtain rfl : z = none := hp.2 h
        exact if_pos (e.symm ▸ h)
      · exact if_neg (fun h' => h (e ▸ h')))

/-- A simplex of a row over a constant map is determined by the map. -/
theorem row_ext_const {a : SimplexCategory} {b : SimplexCategoryᵒᵖ} {p q : (row C a).obj b}
    (h : p.1.1 = q.1.1) (hc : IsConstantMap p.1.1.down) : p = q :=
  Subtype.ext (Prod.ext h ((p.2.2 hc).trans (q.2.2 (h ▸ hc)).symm))

/-- The simplices of a row over a map that is not constant are those of the nerve. -/
theorem exists_eq_some {a : SimplexCategory} {b : SimplexCategoryᵒᵖ} (p : (row C a).obj b)
    (hp : ¬ IsConstantMap p.1.1.down) : ∃ z, p.1.2 = some z :=
  Option.ne_none_iff_exists'.1 fun h => hp (p.2.1 h)

/-- Simplices of a row over some simplices of the nerve have the same map exactly when these
agree. -/
theorem map_eq_some {a : SimplexCategory} {b b' : SimplexCategoryᵒᵖ} (θ : b ⟶ b')
    {p : (row C a).obj b} {q : (row C a).obj b'} {z : (nerve C).obj b} {w : (nerve C).obj b'}
    (hp : p.1.2 = some z) (hq : q.1.2 = some w) (h : (row C a).map θ p = q) :
    (nerve C).map θ z = w := by
  have h' : p.1.2.map ((nerve C).map θ) = q.1.2 := congrArg (fun x => x.1.2) h
  rw [hp, hq] at h'
  exact Option.some.inj h'

variable (C) in
/-- The rows are strict Segal. -/
theorem isStrictSegal_row (a : SimplexCategory) : (row C a).IsStrictSegal := by
  refine isStrictSegal_of_existsUnique_glue fun m y z h => ?_
  have hc : y.1.1 = z.1.1 :=
    congrArg (fun p : (row C a).obj (op ⦋0⦌) => p.1.1) h
  by_cases hy : IsConstantMap y.1.1.down
  · refine ⟨⟨(y.1.1, none), iff_of_true rfl hy⟩,
      ⟨row_ext_const rfl hy, row_ext_const hc hy⟩, fun x hx => ?_⟩
    have e : x.1.1 = y.1.1 := congrArg (fun p : (row C a).obj (op ⦋m⦌) => p.1.1) hx.1
    exact row_ext_const e (e.symm ▸ hy)
  · obtain ⟨y', hy'⟩ := exists_eq_some y hy
    obtain ⟨z', hz'⟩ := exists_eq_some z (hc ▸ hy)
    have h₂ : (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op y' =
        (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op z' :=
      map_eq_some _ hy' ((congrArg (Option.map _) hz').trans rfl) h
    obtain ⟨x', ⟨hx₁, hx₂⟩, hu⟩ := existsUnique_glue_of_strictSegal
      (SSet.StrictSegal.ofIsStrictSegal (nerve C)) m 1 y' z' h₂
    refine ⟨⟨(y.1.1, some x'), iff_of_false (Option.some_ne_none x') hy⟩, ⟨?_, ?_⟩,
      fun x hx => ?_⟩
    · exact Subtype.ext (Prod.ext rfl ((congrArg some hx₁).trans hy'.symm))
    · exact Subtype.ext (Prod.ext hc ((congrArg some hx₂).trans hz'.symm))
    · have e : x.1.1 = y.1.1 := congrArg (fun p : (row C a).obj (op ⦋m⦌) => p.1.1) hx.1
      obtain ⟨w, hw⟩ := exists_eq_some x (e.symm ▸ hy)
      exact Subtype.ext (Prod.ext e (hw.trans (congrArg some
        (hu w ⟨map_eq_some _ hw hy' hx.1, map_eq_some _ hw hz' hx.2⟩))))

variable (C) in
/-- In the second direction the sets of simplices are strict Segal. -/
theorem isStrictSegal_second (k : Fin 2 → SimplexCategory) :
    SSet.IsStrictSegal ((sliceFunctor 1 k).op ⋙ sets C) := by
  have := isStrictSegal_row C (k 0)
  exact (isSegalSpace_comp_discrete_iff_isStrictSegal _).1
    (((isSegalSpace_comp_discrete_iff_isStrictSegal _).2 this).of_iso
      (Functor.isoWhiskerRight (rowIso C k).symm discrete))

/-- In the first direction the suspension is complete: an arrow with an inverse stays at one
object. -/
theorem complete_first (k : Fin 2 → SimplexCategory) :
    IsCompleteSegalSpace (((sliceFunctor 0 (zeroAfter 0 k)).op ⋙ sets C) ⋙ discrete) := by
  let Y : SSet.{u} := (sliceFunctor 0 (zeroAfter 0 k)).op ⋙ sets C
  have : Y.IsStrictSegal := isStrictSegal_first C (zeroAfter 0 k)
  refine isCompleteSegalSpace_comp_discrete_of_forall_δ Y fun t ⟨v, hv⟩ => ?_
  let c : ⦋2⦌ ⟶ ⦋1⦌ := t.1.1.down
  have hc : c.toOrderHom (0 : Fin 3) = c.toOrderHom (2 : Fin 3) := by
    have e : SimplexCategory.σ (0 : Fin 1) ≫ v.1.1.down = SimplexCategory.δ (1 : Fin 3) ≫ c :=
      congrArg (fun p => p.1.1.down) hv
    exact (congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ => f.toOrderHom 0) e).symm.trans
      (congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ => f.toOrderHom 1) e)
  have hcon : IsConstantMap (SimplexCategory.δ (2 : Fin 3) ≫ c) :=
    (show IsConstantMap c from hc).comp _
  refine ⟨Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op t, ?_⟩
  refine ext_const ?_ ((show IsConstantMap c from hc).comp _ |>.comp _)
  change SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 ≫ c =
    SimplexCategory.δ (2 : Fin 3) ≫ c
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext (i : Fin 2)
  match i with
  | 0 => rfl
  | 1 =>
    exact le_antisymm (c.toOrderHom.monotone (show (0 : Fin 3) ≤ 1 by decide))
      (hc ▸ c.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide))

/-- In the nerve of a category in which every isomorphism is an identity an edge with a left and
a right inverse is degenerate. -/
theorem exists_σ_eq_of_inverses
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h)
    (τ τ' : ComposableArrows C 2) (h : ∃ w, (nerve C).σ 0 w = (nerve C).δ (1 : Fin 3) τ)
    (h' : ∃ w, (nerve C).σ 0 w = (nerve C).δ (1 : Fin 3) τ')
    (he : (nerve C).δ (2 : Fin 3) τ = (nerve C).δ (0 : Fin 3) τ') :
    ∃ x, (nerve C).σ 0 x = (nerve C).δ (2 : Fin 3) τ := by
  have hiso : ∀ e : ComposableArrows C 1, IsIso e.hom ↔
      ∃ v : (nerve C) _⦋0⦌, (nerve C).σ (0 : Fin 1) v = e :=
    (forall_isIso_hom_iff_exists_σ_eq_iff C).2 hC
  let e : ComposableArrows C 1 := (nerve C).δ (2 : Fin 3) τ
  refine (hiso e).1 ?_
  have h₁ : IsIso ((nerve C).δ (1 : Fin 3) τ : ComposableArrows C 1).hom := (hiso _).2 h
  have h₂ : IsIso ((nerve C).δ (1 : Fin 3) τ' : ComposableArrows C 1).hom := (hiso _).2 h'
  have key : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c), IsIso (f ≫ g) →
      IsSplitMono f ∧ IsSplitEpi g := fun f g _ =>
    ⟨IsSplitMono.mk' ⟨g ≫ inv (f ≫ g), (Category.assoc _ _ _).symm.trans (IsIso.hom_inv_id _)⟩,
      IsSplitEpi.mk' ⟨inv (f ≫ g) ≫ f, (Category.assoc _ _ _).trans (IsIso.inv_hom_id _)⟩⟩
  have : IsSplitMono e.hom := (key (τ.map' 0 1) (τ.map' 1 2) ((congrArg (fun x => IsIso x) (τ.map'_comp 0 1 2)).mp h₁)).1
  have hs : IsSplitEpi ((nerve C).δ (0 : Fin 3) τ' : ComposableArrows C 1).hom :=
    (key (τ'.map' 0 1) (τ'.map' 1 2) ((congrArg (fun x => IsIso x) (τ'.map'_comp 0 1 2)).mp h₂)).2
  have : IsSplitEpi e.hom := by
    change IsSplitEpi ((nerve C).δ (2 : Fin 3) τ : ComposableArrows C 1).hom
    exact (congrArg (fun x : ComposableArrows C 1 => IsSplitEpi x.hom) he).mpr hs
  exact isIso_of_mono_of_isSplitEpi e.hom

/-- In the second direction the suspension is complete when every isomorphism of the category is
an identity. -/
theorem complete_second (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h)
    (k : Fin 2 → SimplexCategory) :
    IsCompleteSegalSpace (((sliceFunctor 1 k).op ⋙ sets C) ⋙ discrete) := by
  refine IsCompleteSegalSpace.of_iso (Functor.isoWhiskerRight (rowIso C k).symm discrete) ?_
  have := isStrictSegal_row C (k 0)
  refine isCompleteSegalSpace_comp_discrete_of_forall_δ_δ _ fun t t' ⟨v, hv⟩ ⟨v', hv'⟩ htt => ?_
  by_cases ht : IsConstantMap t.1.1.down
  · exact ⟨⟨(t.1.1, none), iff_of_true rfl ht⟩, row_ext_const rfl ht⟩
  · have e : t.1.1 = t'.1.1 :=
      congrArg (fun p : (row C (k 0)).obj (op ⦋1⦌) => p.1.1) htt
    have hcv : v.1.1 = t.1.1 := congrArg (fun p : (row C (k 0)).obj (op ⦋1⦌) => p.1.1) hv
    have hcv' : v'.1.1 = t'.1.1 := congrArg (fun p : (row C (k 0)).obj (op ⦋1⦌) => p.1.1) hv'
    obtain ⟨τ, hτ⟩ := exists_eq_some t ht
    obtain ⟨τ', hτ'⟩ := exists_eq_some t' (e ▸ ht)
    obtain ⟨w, hw⟩ := exists_eq_some v (hcv.symm ▸ ht)
    obtain ⟨w', hw'⟩ := exists_eq_some v' (hcv'.symm ▸ e ▸ ht)
    have h₁ : (nerve C).σ 0 w = (nerve C).δ 1 τ :=
      map_eq_some _ hw ((congrArg (Option.map _) hτ).trans rfl) hv
    have h₁' : (nerve C).σ 0 w' = (nerve C).δ 1 τ' :=
      map_eq_some _ hw' ((congrArg (Option.map _) hτ').trans rfl) hv'
    have hedge : (nerve C).δ 2 τ = (nerve C).δ 0 τ' :=
      map_eq_some _ hτ ((congrArg (Option.map _) hτ').trans rfl) htt
    obtain ⟨x, hx⟩ := exists_σ_eq_of_inverses hC τ τ' ⟨w, h₁⟩ ⟨w', h₁'⟩ hedge
    exact ⟨⟨(t.1.1, some x), iff_of_false (Option.some_ne_none x) ht⟩, Subtype.ext (Prod.ext rfl
      ((congrArg some hx).trans (congrArg (Option.map _) hτ).symm))⟩

variable (C) in
/-- Behind an index `0` the levels do not change. -/
theorem bijective_map_freezeFunctor (i : Fin 2) (k l : Fin 2 → SimplexCategory) :
    Function.Bijective ((sets C).map ((freezeFunctor i k).map (toZero l)).op) := by
  fin_cases i
  · constructor
    · intro p q h
      have e := congrArg (fun x => x.1.1.down) h
      exact ext_const ((Category.id_comp _).symm.trans (e.trans (Category.id_comp _))) rfl
    · intro p
      exact ⟨⟨(p.1.1, none), iff_of_true rfl rfl⟩,
        ext_const (Category.id_comp _) rfl⟩
  · change Function.Bijective ((sets C).map ((freezeFunctor (1 : Fin 2) k).map (toZero l)).op)
    have : IsIso ((freezeFunctor (1 : Fin 2) k).map (toZero l)) := by
      refine (isIso_pi_iff _).2 fun j => ?_
      fin_cases j
      · exact inferInstanceAs (IsIso (𝟙 (k 0)))
      · exact inferInstanceAs (IsIso (𝟙 ⦋0⦌))
    exact (isIso_iff_bijective _).1 inferInstance

/-- The suspension of the nerve of a category in which every isomorphism is an identity is a
complete 2-fold Segal space. -/
theorem isCompleteNFoldSegal
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) :
    IsCompleteNFoldSegal (suspension.obj (discreteSpace.obj (nerve C))) := by
  refine IsCompleteNFoldSegal.of_iso (discreteIso C) ⟨(isNFoldSegal_comp_discrete_iff _).2
    ⟨fun i k => ?_, bijective_map_freezeFunctor C⟩, fun k => discrete_kanComplex _,
    fun i => (satisfiesCSS_comp_discrete_iff _ i).2 fun k => ?_⟩
  · fin_cases i
    exacts [isStrictSegal_first C k, isStrictSegal_second C k]
  · fin_cases i
    exacts [complete_first k, complete_second hC (zeroAfter 1 k)]

end HigherFusion.SuspendedNerve
