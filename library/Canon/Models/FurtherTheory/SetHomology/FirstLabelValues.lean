import Canon.FactorizationHomology.Models.CubeMonoidGrid
import Canon.FactorizationHomology.Models.FirstLabelCircle
import Canon.Models.FurtherTheory.SetHomology.MonoidValues
import Canon.Models.FurtherTheory.SetHomology.NerveFamilies

/-!
# Factorization homology of the monoid of first labels over the circle

The monoid of first labels is not commutative.  Its factorization homology over the circle, in sets
with the cartesian product, is the monoid modulo `a * b = b * a`: every element is given by a class
of labelled unions of intervals, and a map to a commutative monoid separates the two classes.

## Main definitions and results

* `FurtherTheory.SetHomology.marking`: the map to a commutative monoid.
* `FurtherTheory.SetHomology.nonempty_iso_circle`: the value at the circle.
-/

open CategoryTheory SSet Simplicial Opposite
open InfinityCat FactorizationHomology ChainFactorization ChainFactorization.TruthValueTheories

noncomputable section

namespace FurtherTheory.SetHomology

variable {n : ℕ}

/-- The families of unions of cubes and their rectilinear morphisms. -/
def rectNerve (n : ℕ) : nerve (RectFam.{1} n) ⟶ (cubeFamilies.{1} n : SSet.{1}) :=
  CoherentNerve.ofNerve _ ≫ RectFam.nerveIso.hom

theorem edgeOf_rectNerve {a b : RectFam.{1} n} (f : a ⟶ b) :
    (edgeOf (rectNerve n) f).edge.1 = (pieceEdge f.1).edge :=
  RectFam.nerveMap_app_edge f

theorem rectNerve_comp_algebra :
    rectNerve 1 ≫ FirstLabel.algebra = nerveMap FirstLabel.cubesFunctor := by
  rw [rectNerve, Category.assoc, FirstLabel.nerveIso_hom_comp_algebra]
  ext d x
  exact CoherentNerve.toNerveApp_ofOrderFunctor FirstLabel.isConstantOnEdges_cubesFunctor _ x

/-- The families of unions of cubes as families of framed manifolds. -/
def inclusion (n : ℕ) : RectFam.{1} n ⥤ FrFam.{1} n where
  obj a := a.1
  map f := f.1

theorem rectNerve_comp_monoidMap (B : Type) [AddCommMonoid B] :
    rectNerve n ≫ (cubeFamilies.{1} n).ι ≫ monoidMap B n =
      nerveMap (inclusion n ⋙ monoidFunctor B n) := by
  refine hom_ext_of_edges fun e => ?_
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (congrArg ((monoidMap B n).app _) (edgeOf_rectNerve f)).trans ?_
  exact (FrOp.toNerve_app_edge _ f.1).trans
    (nerveMap_app_mk₁ (inclusion n ⋙ monoidFunctor B n) f).symm

/-! ### From first labels to a commutative monoid -/

open FirstLabel

/-- The component of an interval. -/
def component {k : ℕ} (a : Fin k) : _root_.ConnectedComponents (Piece.pts (Sum.inl k : Piece 1)) :=
  ConnectedComponents.mk (a, middle)

theorem mk_eq_component {k : ℕ} (a : Fin k) (p : Cube 1) : (ConnectedComponents.mk (a, p) :
    _root_.ConnectedComponents (Piece.pts (Sum.inl k : Piece 1))) = component a :=
  connectedComponents_mk_cube_eq a p middle

theorem component_injective {k : ℕ} : Function.Injective (component (k := k)) := fun a b h => by
  have := congrArg (continuous_fst (X := Fin k) (Y := Cube 1)).connectedComponentsLift h
  exact this

theorem exists_eq_component {k : ℕ}
    (y : _root_.ConnectedComponents (Piece.pts (Sum.inl k : Piece 1))) : ∃ a, y = component a := by
  obtain ⟨⟨a, p⟩, rfl⟩ := ConnectedComponents.surjective_coe y
  exact ⟨a, mk_eq_component a p⟩

open scoped Classical in
/-- The function that is infinite at the labelled intervals. -/
def mark {k : ℕ} (c : Fin k → Option Bool) :
    _root_.ConnectedComponents (Piece.pts (Sum.inl k : Piece 1)) →₀ ℕ∞ :=
  Finsupp.onFinset (Finset.univ.image component)
    (fun y => if ∃ a, component a = y ∧ c a ≠ none then ⊤ else 0) fun y hy => by
      obtain ⟨a, ha, -⟩ := (ite_ne_right_iff.1 hy).1
      exact Finset.mem_image.2 ⟨a, Finset.mem_univ a, ha⟩

theorem mark_component {k : ℕ} (c : Fin k → Option Bool) (a : Fin k) :
    mark c (component a) = if c a = none then 0 else ⊤ := by
  rw [mark, Finsupp.onFinset_apply]
  split_ifs with h₁ h₂ h₂
  · obtain ⟨b, hb, hc⟩ := h₁
    exact (hc (component_injective hb ▸ h₂)).elim
  · rfl
  · rfl
  · exact (h₁ ⟨a, rfl, h₂⟩).elim

theorem mapPartial_eq_top {α β : Type} {φ : α → Option β} {z : α →₀ ℕ∞} {a : α} {b : β}
    (h : φ a = some b) (hz : z a = ⊤) : Finsupp.mapPartial φ z b = ⊤ := by
  rw [← Finsupp.single_add_erase a z, Finsupp.mapPartial_add,
    Finsupp.mapPartial_single_of_eq_some h, Finsupp.add_apply, Finsupp.single_eq_same, hz, top_add]

variable {m l : ℕ} {k : Fin m → ℕ} {N : Fin l → ℕ}

theorem firstLabel_ne_none {ι : Type*} [Finite ι] {pos : ι → ℝ} {x : ι → Option Bool} {p : ι}
    (h : x p ≠ none) : firstLabel pos x ≠ none := by
  have h' := exists_isFirst (pos := pos) h
  rw [firstLabel, dif_pos h']
  exact h'.choose_spec.1

theorem componentsFunctor_map_component {f : RectFam.cubes.{1} (n := 1) k ⟶ RectFam.cubes N}
    {i : Fin m} {a : Fin (k i)} {j : Fin l} {d : Fin (N j)} (h : target f.1 ⟨i, a⟩ = some ⟨j, d⟩) :
    ((FrFam.componentsFunctor 1).map f.1).1.2 ⟨i, component a⟩ = some ⟨j, component d⟩ := by
  obtain ⟨e, ρ, he, -, hρ⟩ := exists_rectMap h
  refine (congrArg (fun s => FrFam.componentOfSlot s (component a)) he).trans ?_
  refine congrArg (fun c => some (⟨j, c⟩ : (FrFam.componentsObj (RectFam.cubesFam N)).total)) ?_
  exact (congrArg ConnectedComponents.mk (hρ middle)).trans (mk_eq_component d _)

/-- Labels are marked in the same places before and after moving them. -/
theorem mark_firstLabel (f : RectFam.cubes.{1} (n := 1) k ⟶ RectFam.cubes N) (j : Fin l)
    (z : ∀ i, FrFam.Hom.index f.1 i = some j → Fin (k i) → Option Bool) :
    mark (fun d => firstLabel (centre f.1) (labels f.1 ⟨j, d⟩ z)) =
      TypeProd.freeMap ℕ∞ ((FrFam.componentsFunctor 1).map f.1)
        (TypeProd.extend (FrFam.Hom.index f.1) j fun i hi => mark (z i hi)) j := by
  ext y
  obtain ⟨d, rfl⟩ := exists_eq_component y
  rw [mark_component]
  let X := (FrFam.componentsFunctor 1).obj (RectFam.cubesFam.{1} (n := 1) k)
  let x : ∀ i, X.mem i →₀ ℕ∞ :=
    TypeProd.extend (FrFam.Hom.index f.1) j fun i hi => mark (z i hi)
  have hx : ∀ i (hi : FrFam.Hom.index f.1 i = some j), x i = mark (z i hi) := fun i hi =>
    TypeProd.extend_of_eq (X := fun i => X.mem i →₀ ℕ∞) _ hi
  have hs : ∀ i c, Finsupp.sigmaFinsuppEquivPiFinsupp.symm x ⟨i, c⟩ = x i c :=
    TypeProd.sigmaFinsuppEquivPiFinsupp_symm_apply x
  refine Eq.trans ?_ (TypeProd.freeMap_apply ((FrFam.componentsFunctor 1).map f.1) x j _).symm
  by_cases h : ∃ p, labels f.1 ⟨j, d⟩ z p ≠ none
  · obtain ⟨⟨i, a⟩, hp⟩ := h
    have ht := target_of_labels_ne_none hp
    rw [if_neg (firstLabel_ne_none hp)]
    refine (mapPartial_eq_top (componentsFunctor_map_component ht) ((hs i _).trans ?_)).symm
    rw [hx i (index_of_target ht)]
    exact (mark_component _ a).trans (if_neg fun h0 => hp ((labels_of_target ht).trans h0))
  · simp only [not_exists, not_not] at h
    rw [if_pos (firstLabel_eq_none h)]
    refine (Finsupp.mapPartial_apply_eq_zero _ _ _ fun ⟨i, c⟩ hc => (hs i c).trans ?_).symm
    by_cases hi : FrFam.Hom.index f.1 i = some j
    · obtain ⟨a, rfl⟩ := exists_eq_component c
      obtain ⟨d', hd'⟩ := exists_target f hi a
      have e := (componentsFunctor_map_component hd').symm.trans hc
      obtain rfl := component_injective (eq_of_heq (Sigma.mk.inj (Option.some.inj e)).2)
      rw [hx i hi]
      exact (mark_component _ a).trans (if_pos ((labels_of_target hd').symm.trans (h _)))
    · exact DFunLike.congr_fun
        (TypeProd.extend_of_ne (X := fun i => X.mem i →₀ ℕ∞) _ hi) c

/-- The function that is infinite at the labelled intervals of a piece. -/
def markPiece (P : Piece 1) (c : Fin (numCubes P) → Option Bool) :
    _root_.ConnectedComponents P.pts →₀ ℕ∞ :=
  match P, c with
  | Sum.inl _, c => mark c
  | Sum.inr _, _ => 0

/-- The natural transformation from first labels to a commutative monoid. -/
def marking : cubesFunctor ⟶ inclusion 1 ⋙ monoidFunctor ℕ∞ 1 where
  app a := ⟨some, fun j z => markPiece (a.1.piece j) (z j rfl)⟩
  naturality a b f := by
    obtain ⟨m, k, rfl⟩ := RectFam.exists_eq_cubes a
    obtain ⟨l, N, rfl⟩ := RectFam.exists_eq_cubes b
    exact TypeProd.hom_ext (funext fun i => Option.bind_fun_some _) fun j z =>
      mark_firstLabel f j fun i hi => z i ((Option.bind_fun_some _).trans hi)

/-! ### Labels -/

variable {A : Family (cubeFamilies.proj.{1} 1)} (P : A.Presents FirstLabel.algebra)

/-- The labels of the intervals of a family. -/
def labelIso {m : ℕ} (k : Fin m → ℕ) :
    A.obj (cubesVertex k) ≅ cubesFunctor.obj (RectFam.cubes k) :=
  P.iso (cubesVertex k) ≪≫ (eqToIso (obj_eq_value rectNerve_comp_algebra (RectFam.cubes k))).symm

theorem labelIso_naturality (f : RectFam.cubes.{1} (n := 1) k ⟶ RectFam.cubes N) :
    A.map (cubeEdge f) ≫ (labelIso P N).hom = (labelIso P k).hom ≫ cubesFunctor.map f := by
  have h : cubeEdge f = edgeOf (rectNerve 1) f :=
    Edge.ext (Subtype.ext (edgeOf_rectNerve f).symm)
  have h₁ := P.naturality (cubeEdge f)
  have h₂ := map_comp_eqToHom_value rectNerve_comp_algebra f
  rw [← h] at h₂
  refine ((reassoc_of% h₁) _).trans (Eq.trans (congrArg ((P.iso (cubesVertex k)).hom ≫ ·) ?_)
    (Category.assoc _ _ _).symm)
  exact (Iso.comp_inv_eq _).2 (((Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 h₂)).symm)

/-- The labels of a union of intervals. -/
def label {k : ℕ} (c : Labels A k) : Fin k → Option Bool :=
  (labelIso P fun _ : Fin 1 => k).hom.map (0 : Fin 1) fun i _ => c i

theorem label_act {k l : ℕ} (ρ : Emb1 (Sum.inl k : Piece 1) (Sum.inl l)) (hρ : ρ.IsRect)
    (c : Labels A k) : label P (fun j => A.act (cubeEdge (rectSingle ρ hρ)) j fun i _ => c i) =
      pushLabels ρ (label P c) := by
  refine (TypeProd.map_eq_of_eq (labelIso_naturality P (rectSingle ρ hρ)) (0 : Fin 1)
    fun i _ => c i).trans ?_
  refine Eq.trans ?_ (pushLabels_eq_cubesFunctor ρ hρ (label P c))
  refine congrArg ((cubesFunctor.map (rectHom ρ hρ)).map (0 : Fin 1))
    (funext₂ fun (j : Fin 1) _ => ?_)
  obtain rfl := Subsingleton.elim 0 j
  rfl

theorem index_labelIso {m : ℕ} (k : Fin m → ℕ) : (labelIso P k).hom.index = some := by
  have h : KeepsIndex (labelIso P k).hom := .comp (P.index (cubesVertex k))
    (keepsIndex_eqToHom (obj_eq_value rectNerve_comp_algebra _).symm)
  exact funext fun i => by
    obtain ⟨j, hj, hji⟩ := h i
    exact hj.trans (congrArg some (Fin.ext hji))

theorem bijective_label (k : ℕ) : Function.Bijective (label P (k := k)) := by
  have h (i : Fin 1) : (labelIso P fun _ : Fin 1 => k).hom.index i = some (0 : Fin 1) :=
    (congrFun (index_labelIso P _) i).trans (congrArg some (Subsingleton.elim i 0))
  exact (TypeProd.bijective_map_of_isIso (labelIso P fun _ : Fin 1 => k).hom (0 : Fin 1)).comp
    ⟨fun c c' hc => funext fun i => congrFun₂ hc i (h i), fun c => ⟨fun i => c i (h i), rfl⟩⟩

/-! ### The map to functions on components -/

theorem injective_vertexOf_rectNerve : Function.Injective (vertexOf (rectNerve n)) := fun a b h =>
  Subtype.ext ((FrOp.family_vertex a.1).symm.trans ((congrArg (fun x => FrOp.family x.1) h).trans
    (FrOp.family_vertex b.1)))

theorem exists_eq_edgeOf_rectNerve (e : (cubeFamilies.{1} n : SSet.{1}) _⦋1⦌) :
    ∃ (a b : RectFam.{1} n) (f : a ⟶ b), e = (edgeOf (rectNerve n) f).edge := by
  obtain ⟨a, b, f, h⟩ : ∃ (a b : RectFam.{1} n) (f : a ⟶ b), RectFam.nerveIso.inv.app _ e =
      (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ _⟩
  exact ⟨a, b, f, (congrArg (fun φ => φ.app (op ⦋1⦌) e) RectFam.nerveIso.inv_hom_id).symm.trans
    (congrArg (RectFam.nerveIso.hom.app _) h)⟩

theorem exists_hom_mark : ∃ φ : A.Hom ((monoidFamily ℕ∞ 1).restrict (cubeFamilies.{1} 1).ι),
    ∀ (k : ℕ) (c : Labels A k), φ.app (cubesVertex fun _ : Fin 1 => k) (0 : Fin 1) (c (0 : Fin 1)) =
      mark (label P c) := by
  obtain ⟨θ, hθ, h⟩ := exists_isTransformation injective_vertexOf_rectNerve
    exists_eq_edgeOf_rectNerve rectNerve_comp_algebra (rectNerve_comp_monoidMap ℕ∞) marking
    fun c i => ⟨i, rfl, rfl⟩
  obtain ⟨φ, hφ⟩ := Family.exists_hom P ((Family.presentsOfMap (monoidMap ℕ∞ 1)).restrict _) hθ
  refine ⟨φ, fun k c => ?_⟩
  have h₁ := hφ (cubesVertex fun _ : Fin 1 => k)
  have h₂ := h (RectFam.cubes fun _ : Fin 1 => k)
  have h₃ : A.vertical _ (φ.app (cubesVertex fun _ : Fin 1 => k)) =
      (labelIso P fun _ => k).hom ≫ marking.app (RectFam.cubes fun _ => k) := by
    refine (Category.comp_id _).symm.trans (h₁.symm.trans (Eq.trans ?_
      (congrArg ((labelIso P _).hom ≫ ·) (h₂.trans (Category.comp_id _)))))
    exact (congrArg ((P.iso _).hom ≫ ·) (Iso.inv_hom_id_assoc (eqToIso (obj_eq_value
      rectNerve_comp_algebra (RectFam.cubes fun _ => k))) _).symm).trans (Category.assoc _ _ _).symm
  exact TypeProd.map_eq_of_eq h₃ (0 : Fin 1) fun i _ => c i

/-! ### The circle -/

variable {L : Family (FrOp.proj.{1} 1)} {η : A.Hom (L.restrict (cubeFamilies.{1} 1).ι)}

/-- The labels of a union of intervals, by their names. -/
def labelEquiv (k : ℕ) : Labels A k ≃ (Fin k → Option Bool) :=
  Equiv.ofBijective (label P) (bijective_label P k)

variable (η) in
/-- The element of the factorization homology given by a class of labelled unions of intervals. -/
def ofClass {M : FramedManifold 1} (q : Value (Sum.inr M)) : L.at (Sum.inr M) :=
  Quot.lift (fun u => onCubes η u.2.1 ((labelEquiv P u.1).symm u.2.2)) (fun u v ⟨φ, hj, hc⟩ => by
    obtain ⟨ρ, hρ, hφ⟩ := φ.exists_isRect_joined
    refine (onCubes_eq_of_joined ρ hρ (hj.trans (joined_comp_left _ hφ)) _).trans
      (congrArg (onCubes η v.2.1) ((Equiv.eq_symm_apply _).2 ((label_act P ρ hρ _).trans ?_)))
    rw [hc, pushLabels_eq_of_joined hφ]
    exact congrArg (pushLabels ρ) ((labelEquiv P u.1).apply_symm_apply _)) q

theorem ofClass_classOf {M : FramedManifold 1} {k : ℕ} (g : Emb1 (Sum.inl k) (Sum.inr M))
    (c : Labels A k) : ofClass P η (classOf g (label P c)) = onCubes η g c :=
  congrArg (onCubes η g) ((labelEquiv P k).symm_apply_apply c)

theorem surjective_ofClass (hη : IsUniversal η) (hA : A.IsStrong) (hL : L.IsStrong)
    (M : FramedManifold 1) : Function.Surjective (ofClass P η (M := M)) := fun v => by
  obtain ⟨k, g, c, rfl⟩ := exists_eq_onCubes hη hA hL v
  exact ⟨_, ofClass_classOf P g c⟩

theorem injective_ofClass_circle (hη : IsUniversal η) :
    Function.Injective (ofClass P η (M := FramedManifold.circle)) := fun q q' h => by
  obtain ⟨φ, hφ⟩ := exists_hom_mark P
  obtain ⟨ψ, hψ, -⟩ := hη _ (isStrong_monoidFamily ℕ∞) φ
  let f := (fullArc 0).componentsMap
  have hf : Function.Injective f := fun y y' _ => by
    obtain ⟨a, rfl⟩ := exists_eq_component y
    obtain ⟨a', rfl⟩ := exists_eq_component y'
    rw [Subsingleton.elim a a']
  let F := ψ.app (FrOp.vertex (FrFam.single (Sum.inr FramedManifold.circle))) (0 : Fin 1)
  have key (o : Option Bool) : F (ofClass P η (classOf (fullArc 0) fun _ => o)) =
      Finsupp.mapDomain f (mark fun _ => o) := by
    obtain ⟨c, hc⟩ := (labelEquiv P 1).surjective fun _ => o
    refine (congrArg F (hc ▸ ofClass_classOf P (fullArc 0) c :
      ofClass P η (classOf (fullArc 0) fun _ => o) = onCubes η (fullArc 0) c)).trans
        ((ψ.naturality (pieceEdge (FrFam.singleHom (fullArc 0))) (0 : Fin 1) _).trans
          (Eq.trans ?_ (monoidFamily_act ℕ∞ (fullArc 0) fun _ => mark fun _ => o)))
    refine congrArg ((monoidFamily ℕ∞ 1).act (pieceEdge (FrFam.singleHom (fullArc 0))) (0 : Fin 1))
      (funext₂ fun (i : Fin 1) _ => ?_)
    obtain rfl := Subsingleton.elim 0 i
    exact (hψ (cubesVertex fun _ : Fin 1 => 1) (0 : Fin 1) _).trans
      ((hφ 1 c).trans (congrArg mark hc))
  obtain ⟨o, rfl⟩ := exists_eq_classOf_fullArc q
  obtain ⟨o', rfl⟩ := exists_eq_classOf_fullArc q'
  have h' := DFunLike.congr_fun (Finsupp.mapDomain_injective hf
    ((key o).symm.trans ((congrArg F h).trans (key o')))) (component 0)
  rw [mark_component, mark_component] at h'
  rcases o with _ | b <;> rcases o' with _ | b'
  · rfl
  · simp at h'
  · simp at h'
  · exact classOf_fullArc_eq b b'

/-- **The factorization homology of the monoid of first labels over the circle** is the monoid
modulo `a * b = b * a`, a set with two elements. -/
theorem nonempty_iso_circle
    {G : (FunTensor (cubeFamilies.proj.{1} 1) TypeProd.proj : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} 1) TypeProd.proj : SSet.{1})}
    (hG : IsFactorizationHomology TypeProd.proj G)
    {a : (FunTensor (cubeFamilies.proj.{1} 1) TypeProd.proj : SSet.{1}) _⦋0⦌}
    (ha : toMap a = FirstLabel.algebra) :
    Nonempty (value (toMap (G.app _ a)) (FrOp.vertex (FrFam.single (Sum.inr FramedManifold.circle)))
      ≅ TypeProd.single.obj (Option Unit)) := by
  obtain ⟨A, ⟨P⟩⟩ := Family.exists_presents (isSymMonFunctor_toMap a).1
  have hA : A.IsStrong :=
    (Family.isStrong_iff P (isSymMonFunctor_toMap a).1).2 (isSymMonFunctor_toMap a)
  obtain ⟨L, hL, ⟨Q⟩, η, hη⟩ := exists_isUniversal hG P
  rw [ha] at P
  obtain ⟨e⟩ := nonempty_iso_single ((Equiv.ofBijective _ ⟨injective_ofClass_circle P hη,
    surjective_ofClass P hη hA hL _⟩).symm.trans circleValueEquiv)
  exact ⟨(Q.iso _).symm ≪≫ e⟩

end FurtherTheory.SetHomology
