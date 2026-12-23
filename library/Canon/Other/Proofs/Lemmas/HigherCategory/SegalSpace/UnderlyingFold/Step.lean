import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.UnderlyingFold.Fibre
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.UnderlyingFold.Lines

/-!
# Making a diagram of Segal spaces constant above a vanishing entry

The fibre product making an injectively fibrant diagram constant above one direction keeps the
constancy above the earlier directions, the Segal conditions along lines and contractible values.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon.vertexProducts

open MultiSimplicialSpace

variable {D : Type} [SmallCategory D] {n : ℕ} {i : Fin n}
  {X : D × (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- A line on which the index is fixed is a Segal space. -/
theorem isSegalSpace_fixed {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ w, SSet.KanComplex (F.obj w)) (c : MultiSimplex n) :
    SimplicialSpace.IsSegalSpace (((Functor.const SimplexCategory).obj c).op ⋙ F) := by
  let e : (Functor.const SimplexCategoryᵒᵖ).obj (F.obj (op c)) ≅
      ((Functor.const SimplexCategory).obj c).op ⋙ F :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
      change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ F.map (𝟙 (op c))
      rw [F.map_id]
  exact ((isCompleteSegalSpace_const _ (hF (op c))).toIsSegalSpace).of_levelwise (F := e.hom)
    (fun a ↦ IsWeakEquivalence.of_isIso (e.app a).hom) fun _ ↦ hF _

/-- An entry changed along a line changes the line only in its fixed index. -/
theorem isSegalSpace_line_comp (G : (MultiSimplex n)ᵒᵖ ⥤ (MultiSimplex n)ᵒᵖ)
    (hX : ∀ x, SSet.KanComplex (X.obj x)) (L₁ : SimplexCategoryᵒᵖ ⥤ D) (v : (MultiSimplex n)ᵒᵖ)
    (h : SimplicialSpace.IsSegalSpace (L₁ ⋙ Prod.sectL D (G.obj v) ⋙ X)) :
    SimplicialSpace.IsSegalSpace (L₁ ⋙ Prod.sectL D v ⋙ (𝟭 D).prod G ⋙ X) := by
  let e : L₁ ⋙ Prod.sectL D (G.obj v) ⋙ X ≅ L₁ ⋙ Prod.sectL D v ⋙ (𝟭 D).prod G ⋙ X :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
      change X.map (Prod.mkHom (L₁.map f) (𝟙 (G.obj v))) ≫ 𝟙 _ =
        𝟙 _ ≫ X.map (Prod.mkHom (L₁.map f) (G.map (𝟙 v)))
      rw [G.map_id, Category.comp_id, Category.id_comp]
  exact h.of_levelwise (F := e.hom)
    (fun a ↦ IsWeakEquivalence.of_isIso (e.app a).hom) fun _ ↦ hX _

/-- Constancy above an earlier direction gives invertibility up to homotopy of the degeneracy from
the index vanishing above a later one. -/
theorem IsConstantAbove.isWeakEquivalence_map_aboveCounit {i' : Fin n} (hi : i' < i)
    (hX : IsConstantAbove X i') (k : Vanishing D i) (hk : k.obj.2.unop i' = ⦋0⦌) :
    IsWeakEquivalence (X.map ((incl D i).map ((aboveCounit D i).app k))) := by
  obtain ⟨⟨d, ⟨v⟩⟩, hv⟩ := k
  change v i' = ⦋0⦌ at hk
  let z := zeroAbove i v
  have hz : z i' = ⦋0⦌ := (if_neg (not_lt.2 hi.le)).trans hk
  have e : zeroAbove i' z = zeroAbove i' v := funext fun j ↦ by
    by_cases h : i' < j
    · exact (if_pos h).trans (if_pos h).symm
    · exact (if_neg h).trans ((if_neg fun h' ↦ h (hi.trans h')).trans (if_neg h).symm)
  have hcomp : toZeroAbove i v ≫ toZeroAbove i' z = toZeroAbove i' v ≫ eqToHom e.symm := by
    funext j
    change toZeroAbove i v j ≫ toZeroAbove i' z j = toZeroAbove i' v j ≫ (eqToHom e.symm) j
    by_cases h : i' < j
    · have : Subsingleton (v j ⟶ zeroAbove i' z j) := by
        rw [show zeroAbove i' z j = ⦋0⦌ from if_pos h]
        infer_instance
      exact Subsingleton.elim _ _
    · rw [toZeroAbove, toZeroAbove, toZeroAbove, dif_neg h, dif_neg h,
        dif_neg fun h' ↦ h (hi.trans h'), Functor.eqToHom_proj]
      exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
  have w₁ := hX ⟨(d, op z), hz⟩
  have w₂ := hX ⟨(d, op v), hk⟩
  change IsWeakEquivalence (X.map (Prod.mkHom (𝟙 d) (toZeroAbove i' z).op)) at w₁
  change IsWeakEquivalence (X.map (Prod.mkHom (𝟙 d) (toZeroAbove i' v).op)) at w₂
  change IsWeakEquivalence (X.map (Prod.mkHom (𝟙 d) (toZeroAbove i v).op))
  refine (IsWeakEquivalence.comp_iff_right w₁).1 ?_
  rw [← X.map_comp]
  have : Prod.mkHom (𝟙 d) (toZeroAbove i' z).op ≫ Prod.mkHom (𝟙 d) (toZeroAbove i v).op =
      eqToHom (congrArg (fun w ↦ (d, op w)) e) ≫ Prod.mkHom (𝟙 d) (toZeroAbove i' v).op := by
    rw [mkHom_eq_eqToHom D]
    refine Prod.ext (by simp) ?_
    change (toZeroAbove i' z).op ≫ (toZeroAbove i v).op =
      eqToHom (congrArg op e) ≫ (toZeroAbove i' v).op
    rw [← op_comp, hcomp, op_comp, eqToHom_op]
  rw [this, X.map_comp]
  exact (IsWeakEquivalence.of_isIso _).comp w₂

/-- A map is cartesian over the vertices in a direction: a map into the target whose restrictions
to the vertices lift through one into the source lifts, uniquely with these restrictions. -/
def IsVertexCartesian {U : D × (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (η : U ⟶ X) (i : Fin n) : Prop :=
  ∀ (x : D × (MultiSimplex n)ᵒᵖ) {T : SSet.{u}} (u : T ⟶ X.obj x) (v : T ⟶ U.obj x),
    (∀ a, u ≫ X.map (vertexHom D i x a) = v ≫ η.app x ≫ X.map (vertexHom D i x a)) →
      ∃! w, w ≫ η.app x = u ∧
        ∀ a, w ≫ U.map (vertexHom D i x a) = v ≫ U.map (vertexHom D i x a)

/-- Maps into a product over the vertices agree when their restrictions to the vertices do. -/
theorem hom_ext_vertex {A : Vanishing D i ⥤ SSet.{u}} {x : D × (MultiSimplex n)ᵒᵖ} {T : SSet.{u}}
    {u v : T ⟶ (obj A).obj x}
    (h : ∀ a, u ≫ (obj A).map (vertexHom D i x a) = v ≫ (obj A).map (vertexHom D i x a)) :
    u = v := by
  refine hom_ext fun a ↦ ?_
  have e := congrArg (fun f ↦ f ≫ proj A _ 0 ≫
    A.map (eqToHom (retraction_obj_incl D i ((retraction D i).obj x)))) (h a)
  simp only [Category.assoc, map_proj_assoc, ← A.map_comp, retraction_map_vertexHom,
    eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id] at e
  have ha : ((vertexHom D i x a).2.unop i).toOrderHom 0 = a := by
    change (MultiSimplex.vertex i x.2.unop a i).toOrderHom 0 = a
    rw [MultiSimplex.vertex_self]
    rfl
  rwa [ha] at e

/-- The fibre product along the products over the vertices is cartesian over them. -/
theorem IsVertexCartesian.of_isPullback {M : Vanishing D i ⥤ SSet.{u}} {p : M ⟶ incl D i ⋙ X}
    {U : D × (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {η : U ⟶ X} {q : U ⟶ obj M}
    (sq : IsPullback η q (unit D i X) (map p)) : IsVertexCartesian η i := by
  intro x T u v h
  have sqx := sq.map ((evaluation _ _).obj x)
  have hw : u ≫ (unit D i X).app x = (v ≫ q.app x) ≫ (map p).app x := by
    rw [Category.assoc]
    have e : η.app x ≫ (unit D i X).app x = q.app x ≫ (map p).app x := sqx.w
    rw [← e]
    refine hom_ext fun a ↦ ?_
    rw [Category.assoc, Category.assoc, Category.assoc]
    change u ≫ lift _ x _ ≫ proj _ x a = v ≫ η.app x ≫ lift _ x _ ≫ proj _ x a
    rw [lift_proj]
    exact h a
  refine ⟨sqx.lift u (v ≫ q.app x) hw, ⟨sqx.lift_fst _ _ hw, fun a ↦ ?_⟩, fun w ⟨h₁, h₂⟩ ↦ ?_⟩
  · refine (sq.map ((evaluation _ _).obj _)).hom_ext ?_ ?_
    · change (_ ≫ U.map _) ≫ η.app _ = (_ ≫ U.map _) ≫ η.app _
      rw [Category.assoc, Category.assoc, η.naturality, ← Category.assoc,
        show sqx.lift u (v ≫ q.app x) hw ≫ η.app x = u from sqx.lift_fst _ _ hw]
      exact h a
    · change (_ ≫ U.map _) ≫ q.app _ = (_ ≫ U.map _) ≫ q.app _
      rw [Category.assoc, Category.assoc, q.naturality, ← Category.assoc,
        show sqx.lift u (v ≫ q.app x) hw ≫ q.app x = v ≫ q.app x from sqx.lift_snd _ _ hw,
        Category.assoc]
  · refine sqx.hom_ext (h₁.trans (sqx.lift_fst _ _ hw).symm) (hom_ext_vertex fun a ↦ ?_)
    change (w ≫ q.app x) ≫ _ = (sqx.lift u _ hw ≫ q.app x) ≫ _
    rw [show sqx.lift u (v ≫ q.app x) hw ≫ q.app x = v ≫ q.app x from sqx.lift_snd _ _ hw,
      Category.assoc, Category.assoc, ← q.naturality, ← Category.assoc, ← Category.assoc, h₂ a]

/-- Making a diagram constant above one direction: the universal map to an injectively fibrant
diagram from one constant above it keeps constancy above earlier directions, the Segal conditions
along lines and contractible values. -/
theorem exists_step (hX : IsInjectivelyFibrant X) (i : Fin n) :
    ∃ (U : D × (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) (η : U ⟶ X),
      IsInjectivelyFibrant U ∧ IsInjectiveFibration η ∧ IsVertexCartesian η i ∧
      IsConstantAbove U i ∧
      (∀ i' < i, IsConstantAbove X i' → IsConstantAbove U i') ∧
      (∀ W, IsConstantAbove W i → IsWeakEquivalence (mapSpace.postcomp W η)) ∧
      ((∀ d, IsNUpleSegalSpace (Prod.sectR d _ ⋙ X)) →
        ∀ d, IsNUpleSegalSpace (Prod.sectR d _ ⋙ U)) ∧
      (∀ L₁ : SimplexCategoryᵒᵖ ⥤ D,
        (∀ v, SimplicialSpace.IsSegalSpace (L₁ ⋙ Prod.sectL D v ⋙ X)) →
          ∀ v, SimplicialSpace.IsSegalSpace (L₁ ⋙ Prod.sectL D v ⋙ U)) ∧
      ∀ d, (∀ v, IsWeakEquivalence (terminal.from (X.obj (d, v)))) →
        ∀ v, IsWeakEquivalence (terminal.from (U.obj (d, v))) := by
  obtain ⟨M, p, U, η, q, t, ht, sq, hRp, hη, hMK, hp, hU, huniv⟩ := exists_fibre_above hX i
  have hUf : IsInjectivelyFibrant U := hη.isInjectivelyFibrant hX
  have hK := hX.kanComplex_obj
  have hηapp : ∀ x, IsWeakEquivalence
      (X.map ((incl D i).map ((aboveCounit D i).app ((retraction D i).obj x)))) →
      IsWeakEquivalence (η.app x) := fun x hx ↦ by
    have e : (map p).app x = Limits.Pi.map fun _ : Fin ((x.2.unop i).len + 1) ↦
        p.app ((retraction D i).obj x) :=
      hom_ext fun a ↦ (map_app_proj p x a).trans
        (Limits.Pi.map_π (fun _ ↦ p.app ((retraction D i).obj x)) a).symm
    have hw : IsWeakEquivalence ((map p).app x) :=
      e ▸ isWeakEquivalence_piMap _ fun _ ↦ hp _ hx
    have := hRp.fibration_app x
    have : SSet.KanComplex ((obj (incl D i ⋙ X)).obj x) := kanComplex_obj (fun k ↦ hK _) x
    exact IsWeakEquivalence.of_rlp (MorphismProperty.of_isPullback
      (sq.map ((evaluation _ _).obj x)).flip
        (IsWeakEquivalence.rlp_of_fibration (p := (map p).app x) hw))
  have hline : ∀ L : SimplexCategoryᵒᵖ ⥤ D × (MultiSimplex n)ᵒᵖ,
      SimplicialSpace.IsSegalSpace (L ⋙ X) →
      SimplicialSpace.IsSegalSpace (L ⋙ obj (incl D i ⋙ X)) →
      SimplicialSpace.IsSegalSpace (L ⋙ obj M) → SimplicialSpace.IsSegalSpace (L ⋙ U) :=
    fun L h₂ h₀ h₁ ↦ SimplicialSpace.IsSegalSpace.of_isPullback_fibration
      (sq.map ((Functor.whiskeringLeft _ _ _).obj L)).flip (fun a ↦ hRp.fibration_app _) h₁ h₂ h₀
  have hfixed : ∀ (L : SimplexCategoryᵒᵖ ⥤ D × (MultiSimplex n)ᵒᵖ) (c : SimplexCategory)
      (hc : ∀ a, (L.obj a).2.unop i = c),
      (∀ {a b} (f : a ⟶ b), (L.map f).2.unop i = eqToHom ((hc b).trans (hc a).symm)) →
      SimplicialSpace.IsSegalSpace (L ⋙ X) →
      SimplicialSpace.IsSegalSpace (L ⋙ retraction D i ⋙ incl D i ⋙ X) →
      SimplicialSpace.IsSegalSpace (L ⋙ retraction D i ⋙ aboveRetraction D i ⋙ aboveIncl D i ⋙
        incl D i ⋙ X) → SimplicialSpace.IsSegalSpace (L ⋙ U) :=
    fun L c hc hmap h₂ h₀ h₁ ↦ hline L h₂
      (isSegalSpace_line_of_fixed (fun _ ↦ hK _) L hc hmap h₀)
      (isSegalSpace_line_of_fixed hMK L hc hmap
        (h₁.of_levelwise (F := Functor.whiskerLeft (L ⋙ retraction D i) t) (fun _ ↦ ht _)
          fun _ ↦ hMK _))
  refine ⟨U, η, hUf, hη, .of_isPullback sq, hU, fun i' hi hXi k ↦ ?_, huniv, fun hS d ↦ ?_,
      fun L₁ hS v ↦ ?_,
    fun d hd v ↦ ?_⟩
  · have hne : i' ≠ i := hi.ne
    have hw : ∀ x : D × (MultiSimplex n)ᵒᵖ, x.2.unop i' = ⦋0⦌ → IsWeakEquivalence (η.app x) :=
      fun x hx ↦ hηapp x (hXi.isWeakEquivalence_map_aboveCounit hi _
        ((MultiSimplex.reset_obj_of_ne i hne _).trans hx))
    refine (IsWeakEquivalence.comp_iff_left (hw _ k.property)).1 ?_
    refine (congrArg IsWeakEquivalence
      (η.naturality ((incl D i').map ((aboveCounit D i').app k)))).mpr ?_
    exact (hw _ ((zeroAbove_apply_self i' _).trans k.property)).comp (hXi k)
  · refine ⟨fun w ↦ hUf.kanComplex_obj _, fun l v ↦ ?_⟩
    change SimplicialSpace.IsSegalSpace (((directionFunctor l v).op ⋙ Prod.sectR d _) ⋙ U)
    by_cases h : l = i
    · subst h
      exact hline _ ((hS d).isSegal l v) (isSegalSpace_line_self (fun _ ↦ hK _) d v)
        (isSegalSpace_line_self hMK d v)
    · refine hfixed _ (v i) (fun a ↦ directionFunctor_obj_of_ne (Ne.symm h) a.unop)
        (fun f ↦ (directionFunctor_map_of_ne (Ne.symm h) f.unop).trans (eqToHom_trans _ _))
        ((hS d).isSegal l v) ?_ ?_
      · change SimplicialSpace.IsSegalSpace
          ((directionFunctor l v ⋙ MultiSimplex.reset i).op ⋙ Prod.sectR d _ ⋙ X)
        rw [directionFunctor_comp_reset h]
        exact (hS d).isSegal _ _
      · change SimplicialSpace.IsSegalSpace
          (((directionFunctor l v ⋙ MultiSimplex.reset i) ⋙ zeroAboveFunctor i).op ⋙
            Prod.sectR d _ ⋙ X)
        rw [directionFunctor_comp_reset h]
        by_cases h' : i < l
        · rw [directionFunctor_comp_zeroAbove_of_lt h']
          exact isSegalSpace_fixed (fun _ ↦ hK _) _
        · rw [directionFunctor_comp_zeroAbove h']
          exact (hS d).isSegal _ _
  · refine hfixed (L₁ ⋙ Prod.sectL D v) (v.unop i) (fun _ ↦ rfl) (fun _ ↦ rfl) (hS v)
      (isSegalSpace_line_comp (MultiSimplex.reset i).op hK L₁ v (hS _))
      (isSegalSpace_line_comp ((MultiSimplex.reset i ⋙ zeroAboveFunctor i)).op hK L₁ v (hS _))
  · have hpt : ∀ {x y : D × (MultiSimplex n)ᵒᵖ} (f : x ⟶ y), x.1 = d → y.1 = d →
        IsWeakEquivalence (X.map f) := fun {x y} f hx hy ↦ by
      obtain ⟨_, x⟩ := x
      obtain ⟨_, y⟩ := y
      cases hx
      cases hy
      refine (IsWeakEquivalence.comp_iff_left (hd y)).1 ?_
      rw [terminal.comp_from]
      exact hd x
    rw [← terminal.comp_from (η.app (d, v))]
    exact (hηapp (d, v) (hpt _ rfl rfl)).comp (hd v)

end Canon.vertexProducts
