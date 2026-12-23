/-
The vertices of the 2-cells between the two surfaces of a merge.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipMap
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergeScalar
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergeSum

/-!
# The vertices of the 2-cells of a merge

On the vector of a labelled state the quadrilateral left by the first erasure has the vertex
`oldCut` from the side after the diagonal, a triangle has the vertex of its corners, and two
vertices with four and three legs are contracted along two strands by `nestContract`.

## Main results

* `nestContract_four_three`: four and three legs contracted along two strands.
* `cutVertex_quad_turned`: the vertex of the quadrilateral from its second side.
* `cutVertex_of_corners`: the vertex of a kept triangle with given corners.
* `Reads.lift_target`: what the tetrahedron reads, the merged surface reads.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StateSum StringNet
open PreAbstractSimplicialComplex
open _root_.TuraevViro (DiscClosure)
open _root_.TuraevViro.Excision (discWordTurn discWord_of_eq_none IsPushout)
open _root_.TuraevViro.RelativeComplex (LabelledState mapEdge mapTriangle)
open ShortProofs.TuraevViroRelative (StateIndex stateIndex)

section Lists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **Vertices with four and three legs contracted along two strands.** -/
theorem nestContract_four_three {J : Type t} (A : J → C) {a b c d : J} {L₁ L₂ : List J}
    {p r p' : J} (e₁ : L₁ = [p, r]) (e₂ : L₂ = [p']) {Q₁ Q₂ P₂ P₁ R S U : C} (hQ₁ : Q₁ = A a)
    (hQ₂ : Q₂ = A b) (hP₂ : P₂ = A c) (hP₁ : P₁ = A d) (hR : R = A p) (hS : S = A r)
    (hU : U = A p') (φ : 𝟙_ C ⟶ Q₁ ⊗ (Q₂ ⊗ (R ⊗ (S ⊗ 𝟙_ C))))
    (χ : 𝟙_ C ⟶ P₂ ⊗ (P₁ ⊗ (U ⊗ 𝟙_ C))) (ev₂ : P₂ ⊗ Q₂ ⟶ 𝟙_ C) (ev₁ : P₁ ⊗ Q₁ ⟶ 𝟙_ C)
    (ev₂' : A c ⊗ A b ⟶ 𝟙_ C) (ev₁' : A d ⊗ A a ⟶ 𝟙_ C)
    (hev₂ : eqToHom (by rw [hP₂, hQ₂]) ≫ ev₂' = ev₂)
    (hev₁ : eqToHom (by rw [hP₁, hQ₁]) ≫ ev₁' = ev₁)
    (e : Q₁ ⊗ (Q₂ ⊗ (R ⊗ (S ⊗ 𝟙_ C))) = listObj A (a :: b :: L₁))
    (e' : P₂ ⊗ (P₁ ⊗ (U ⊗ 𝟙_ C)) = listObj A (c :: d :: L₂))
    (eq : R ⊗ (S ⊗ (U ⊗ 𝟙_ C)) = listObj A (L₁ ++ L₂)) :
    nestContract ev₂' ev₁' (φ ≫ eqToHom e) (χ ≫ eqToHom e') ≫ (appIso A L₁ L₂).inv =
      (χ ≫ (α_ _ _ _).inv ≫
        contractLeg (nestEval ev₂ ev₁) (φ ≫ (α_ _ _ _).inv) ▷ (U ⊗ 𝟙_ C) ≫
        (α_ _ _ _).hom ≫ R ◁ ((ρ_ S).hom ▷ _)) ≫ eqToHom eq := by
  subst e₁ e₂ hQ₁ hQ₂ hP₂ hP₁ hR hS hU hev₂ hev₁
  simp only [nestContract, eqToHom_refl, Category.id_comp, Category.comp_id, appIso_cons_inv,
    appIso_nil_inv]
  monoidal

variable [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}

/-- Corresponding darts have the same pairing of their legs. -/
theorem eqToHom_comp_legPairing (o : Orientation M) (o' : Orientation M') (X : E → C)
    (X' : E' → C) {z : D} {z' : D'} (ho : o.1 z = o'.1 z')
    (hX : X (M.edge z) = X' (M'.edge z')) {W : C}
    (e : W = leg M o X (M.flip z) ⊗ leg M o X z)
    (e' : W = leg M' o' X' (M'.flip z') ⊗ leg M' o' X' z') :
    eqToHom e ≫ legPairing o X z = eqToHom e' ≫ legPairing o' X' z' := by
  have key : ∀ (b b' : Bool) (Z Z' : C) (hb : b = b') (hZ : Z = Z')
      (u : W = signed (!b) Z ⊗ signed b Z) (u' : W = signed (!b') Z' ⊗ signed b' Z'),
      eqToHom u ≫ signedPairing b Z = eqToHom u' ≫ signedPairing b' Z' := by
    rintro b b' Z Z' rfl rfl u u'
    rfl
  unfold legPairing
  rw [eqToHom_trans_assoc, eqToHom_trans_assoc]
  exact key _ _ _ _ ho hX _ _

end Lists

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section Surface

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v)

omit [Field k] [IsAlgClosed k] in
/-- A triangle with three given corners, in increasing order. -/
theorem triangle_eq_of_corners {Vp : Type*} [LinearOrder Vp] {f : Vp → Fin n} (hf : StrictMono f)
    {t : K.OrdTriangle} {x y z a b c : Vp}
    (ht : ({f x, f y, f z} : Finset (Fin n)) = {t.1.1, t.1.2.1, t.1.2.2}) (hab : a < b)
    (hbc : b < c) (hset : ({a, b, c} : Set Vp) = {x, y, z}) : t.1 = (f a, f b, f c) := by
  classical
  have hset' : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) = {f a, f b, f c} := by
    rw [← ht]
    refine Finset.coe_injective ?_
    simpa only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton] using (congrArg (f '' ·) hset).symm
  have m₁ := (Finset.ext_iff.1 hset' t.1.1).1 (by simp)
  have m₂ := (Finset.ext_iff.1 hset' t.1.2.1).1 (by simp)
  have m₃ := (Finset.ext_iff.1 hset' t.1.2.2).1 (by simp)
  have u₁ : t.1.1 < t.1.2.1 := t.2.1
  have u₂ : t.1.2.1 < t.1.2.2 := t.2.2.1
  have v₁ := hf hab
  have v₂ := hf hbc
  simp only [Finset.mem_insert, Finset.mem_singleton] at m₁ m₂ m₃
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> omega

variable {D₀ V₀ E₀ F₀ : Type} [Finite D₀] {M₀ : CombinatorialMapB D₀ V₀ E₀ F₀}
  {ι₀ : D₀ → K.Dart} {d : K.Dart} {o₀ : StringNet.Orientation M₀}
  {b₁ : {b : K.OrdTriangle ⊕ ι → K.Dart // ∀ f, S.toMap.face (b f) = f}}
  {base₀ : F₀ → D₀} (Y : ι → Center C)
  (hc : EraseCompatible S.toMap M₀ ι₀ d S.orientation o₀ b₁.1 base₀)
  (hb : ∀ j : ι, S.base.1 (Sum.inr j) = b₁.1 (Sum.inr j)) {Y₀ : F₀ → Option (Center C)}
  (hY₀ : ∀ f, S.colours Y f = Y₀ (hc.1.faceMap f))
  (hY : Y₀ (hc.1.faceMap (S.toMap.face d)) = none)
  (z : LabelledState k C K) (a : ∀ j : ι, 𝟙_ C ⟶ S.discSides Y z.1 j)

/-- **The vertex of a kept triangle with given corners.** -/
theorem cutVertex_of_corners {Vp : Type*} [LinearOrder Vp] {f : Vp → Fin n} (hf : StrictMono f)
    (χ : Vp → Vp → SimpleClass C)
    (hχ : ∀ (e : K.OrdEdge) (x y : Vp), e.1 = (f x, f y) → z.1 e = χ x y)
    (s : Vp → Vp → Vp → StateIndex k C)
    (hs : ∀ (t : K.OrdTriangle) (a b c : Vp), t.1 = (f a, f b, f c) →
      s a b c = stateIndex k z.1 t (z.2 t)) {f₀ : F₀}
    (hx : ι₀ (base₀ f₀) ≠ (S.rot⁻¹ * Dart.flip K) d) {t : K.OrdTriangle}
    (hface : S.face (ι₀ (base₀ f₀)) = Sum.inl t) {x y w : Vp} (hxy : x ≠ y) (hxw : x ≠ w)
    (hyw : y ≠ w) (h₁ : (ι₀ (base₀ f₀)).1 = (f x, f y))
    (h₂ : ((S.rot⁻¹ * Dart.flip K) (ι₀ (base₀ f₀))).1 = (f y, f w)) (e) :
    cutVertex k S Y hc hb hY₀ hY z a f₀ =
      cornerVertex (modelEdges k χ) hxw.symm
        (modelState k χ s w y x hyw.symm hxw.symm hxy.symm) ≫ eqToHom e := by
  obtain ⟨ea, hea⟩ := cutVertex_of_triangle k S Y hc hb hY₀ hY z a hx hface
    ((S.face_side t).trans hface.symm)
  obtain ⟨hw, hn₁, hn₂, -, hset⟩ := triangle_cycle S hface
  have hleg : ((modelEdges k χ).obj y x ⊗ ((modelEdges k χ).obj w y ⊗
      ((modelEdges k χ).obj x w ⊗ 𝟙_ C)) : C) =
      listObj (leg S.toMap S.orientation fun e => (z.1 e).out)
        (walk S.toMap (ι₀ (base₀ f₀))) := by
    rw [hw, modelObj_eq_leg k S z.1 hf χ hχ h₁, modelObj_eq_leg k S z.1 hf χ hχ h₂,
      modelObj_eq_leg k S z.1 hf χ hχ (d := (S.rot⁻¹ * Dart.flip K)
        ((S.rot⁻¹ * Dart.flip K) (ι₀ (base₀ f₀)))) (hn₂.trans (by rw [h₁, h₂]))]
  refine hea.trans ((congrArg (· ≫ eqToHom ea) (turnWalk_triangleStateVector k S z.1 hf χ hχ s t
    (z.2 t) hxy hxw hyw h₁ h₂ hface (fun a b c hab hbc he => hs t a b c
      (triangle_eq_of_corners hf (by rw [h₁, h₂] at hset; exact hset) hab hbc he))
    ((S.face_side t).trans hface.symm) hleg)).trans ?_)
  rw [Category.assoc, eqToHom_trans]

omit [Finite D₀] hb hY₀ hY in
/-- **The vertex of a triangle read from a side with given corners.** -/
theorem discWordTurn_cellVector_of_corners
    (base' : {b : K.OrdTriangle ⊕ ι → K.Dart // ∀ f, S.toMap.face (b f) = f})
    (hb' : ∀ f, S.colours Y f ≠ none → S.base.1 f = base'.1 f) {f₀ : K.OrdTriangle ⊕ ι}
    (hnone : S.colours Y f₀ = none) {Vp : Type*} [LinearOrder Vp] {f : Vp → Fin n}
    (hf : StrictMono f) (χ : Vp → Vp → SimpleClass C)
    (hχ : ∀ (e : K.OrdEdge) (x y : Vp), e.1 = (f x, f y) → z.1 e = χ x y)
    (s : Vp → Vp → Vp → StateIndex k C)
    (hs : ∀ (t : K.OrdTriangle) (a b c : Vp), t.1 = (f a, f b, f c) →
      s a b c = stateIndex k z.1 t (z.2 t)) {x y w : Vp} (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (h₁ : (base'.1 f₀).1 = (f x, f y))
    (h₂ : ((S.rot⁻¹ * Dart.flip K) (base'.1 f₀)).1 = (f y, f w)) (e) :
    discWordTurn (leg S.toMap S.orientation fun e => (z.1 e).out)
        ((S.base.2 f₀).trans (base'.2 f₀).symm) (S.colours Y f₀) (hb' f₀)
        (cellVector k S Y z a f₀) =
      cornerVertex (modelEdges k χ) hxw.symm
        (modelState k χ s w y x hyw.symm hxw.symm hxy.symm) ≫ eqToHom e := by
  rcases f₀ with t | i
  · obtain ⟨-, -, -, -, hset⟩ := triangle_cycle S (t := t) (d := base'.1 (Sum.inl t)) (base'.2 _)
    exact turnWalk_triangleStateVector k S z.1 hf χ hχ s t (z.2 t) hxy hxw hyw h₁ h₂ (base'.2 _)
      (fun a b c hab hbc he => hs t a b c (triangle_eq_of_corners hf (by
        rw [h₁, h₂] at hset; exact hset) hab hbc he)) _ e
  · exact absurd hnone (Option.some_ne_none _)

variable {n' mM : ℕ} {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')}
  {v' : ι → Fin n'} {S' : DiscClosure K' P' v'} {MM : PreAbstractSimplicialComplex (Fin mM)}

/-- **A kept 2-cell has the same vertex on both surfaces**, up to identifications of its word. -/
theorem discWordTurn_cellVector_eq_cutVertex {q : Fin n → Fin mM} {q' : Fin n' → Fin mM}
    (hq : StrictMono q) (hq' : StrictMono q') (hqm : ∀ s ∈ K.faces, s.image q ∈ MM.faces)
    (hqm' : ∀ s ∈ K'.faces, s.image q' ∈ MM.faces)
    (base' : {b : K'.OrdTriangle ⊕ ι → K'.Dart // ∀ f, S'.toMap.face (b f) = f})
    (hb' : ∀ f, S'.colours Y f ≠ none → S'.base.1 f = base'.1 f) {g₀ : F₀}
    (hxn : ι₀ (base₀ g₀) ≠ (S.rot⁻¹ * Dart.flip K) d) {f₀ : K'.OrdTriangle ⊕ ι}
    (ρ : K'.Dart → K.Dart)
    (hw : walk S.toMap (ι₀ (base₀ g₀)) = (walk S'.toMap (base'.1 f₀)).map ρ)
    (hρ : ∀ y, q (ρ y).1.1 = q' y.1.1 ∧ q (ρ y).1.2 = q' y.1.2)
    (hdisc : ∀ i : ι, f₀ = Sum.inr i ↔ S.face (ι₀ (base₀ g₀)) = Sum.inr i)
    (w : LabelledState k C MM) {z' : LabelledState k C K'}
    (hz : w.restrict q hq hqm k = z) (hz' : w.restrict q' hq' hqm' k = z')
    (a' : ∀ j : ι, 𝟙_ C ⟶ S'.discSides Y z'.1 j) (ha : ∀ i, ∃ e, a' i = a i ≫ eqToHom e) (e) :
    discWordTurn (leg S'.toMap S'.orientation fun e => (z'.1 e).out)
        ((S'.base.2 f₀).trans (base'.2 f₀).symm) (S'.colours Y f₀) (hb' f₀)
        (cellVector k S' Y z' a' f₀) ≫ eqToHom e =
      cutVertex k S Y hc hb hY₀ hY z a g₀ := by
  rcases f₀ with t' | i
  · obtain ⟨t, hft⟩ : ∃ t, S.face (ι₀ (base₀ g₀)) = Sum.inl t := by
      rcases hcase : S.face (ι₀ (base₀ g₀)) with t | i
      · exact ⟨t, rfl⟩
      · exact absurd ((hdisc i).2 hcase) Sum.inl_ne_inr
    have hf' : S'.face (base'.1 (Sum.inl t')) = Sum.inl t' := base'.2 _
    rw [(triangle_cycle S hft).1, (triangle_cycle S' hf').1] at hw
    simp only [List.map_cons, List.cons.injEq] at hw
    have hv : q (ι₀ (base₀ g₀)).1.1 = q' (base'.1 (Sum.inl t')).1.1 ∧
        q (ι₀ (base₀ g₀)).1.2 = q' (base'.1 (Sum.inl t')).1.2 := by
      rw [hw.1]
      exact hρ _
    have hn : q ((S.rot⁻¹ * Dart.flip K) (ι₀ (base₀ g₀))).1.2 =
        q' ((S'.rot⁻¹ * Dart.flip K') (base'.1 (Sum.inl t'))).1.2 := by
      rw [hw.2.1]
      exact (hρ _).2
    have hT := corners_eq_of_sides S S' hq hq' hft hf' hv hn
    have hi : stateIndex k z.1 t (z.2 t) = stateIndex k z'.1 t' (z'.2 t') := by
      subst hz hz'
      exact congrArg (fun T => stateIndex k w.1 T (w.2 T))
        (Subtype.ext (Prod.ext hT.1 (Prod.ext hT.2.1 hT.2.2)) :
          mapTriangle q hq hqm t = mapTriangle q' hq' hqm' t')
    obtain ⟨eb, heb⟩ := cutVertex_of_triangle k S Y hc hb hY₀ hY z a hxn hft
      ((S.face_side t).trans hft.symm)
    rw [heb]
    show turnWalk S'.toMap _ _ (S'.triangleStateVector k z'.1 t' (z'.2 t')) ≫ _ = _
    rw [← turnWalk_triangleStateVector_eq k S S' hq hq' z.1 z'.1 t t' _ _ hi hft hf' hv hn
      ((S.face_side t).trans hft.symm) ((S'.face_side t').trans hf'.symm) (eb.trans e.symm)]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))
  · obtain ⟨eb, heb⟩ := cutVertex_of_disc k S Y hc hb hY₀ hY z a hxn ((hdisc i).1 rfl)
    obtain ⟨ea, hea⟩ := ha i
    rw [heb, discWordTurn_of_base_eq _ (hb' (Sum.inr i) (Option.some_ne_none _))]
    show (a' i ≫ eqToHom _) ≫ eqToHom e = _
    rw [hea]
    simp only [Category.assoc, eqToHom_trans]

variable [L₀ : LinearOrder (Fin 4)] {f : Fin 4 → Fin n}
  (hf : @StrictMono (Fin 4) (Fin n) L₀.toPreorder _ f) (e01 e12 e23 e03 x j : SimpleClass C)
  (σ₀ σ₂ p q : StateIndex k C)
  (hχ : ∀ (e : K.OrdEdge) (a b : Fin 4), e.1 = (f a, f b) →
    z.1 e = quadLabels e01 e12 e23 e03 x j a b)
  (hs : ∀ (t : K.OrdTriangle) (a b c : Fin 4), t.1 = (f a, f b, f c) →
    quadStates k σ₀ σ₂ p q a b c = stateIndex k z.1 t (z.2 t))

include hf hχ hs in
/-- **The vertex of the quadrilateral read from its second side.** -/
theorem cutVertex_quad_turned {f₀ : F₀} (hu₀ : ι₀ (base₀ f₀) = (S.rot⁻¹ * Dart.flip K) d)
    (hd : d.1 = (f 1, f 3)) (hdu : ((S.rot⁻¹ * Dart.flip K) d).1 = (f 3, f 2))
    (hdw : ((S.rot⁻¹ * Dart.flip K) (S.toMap.flip d)).1 = (f 1, f 0)) (hnone : Y₀ f₀ = none)
    {a₀ a₁ a₂ a₃ : D₀} (hw₀ : walk M₀ (base₀ f₀) = [a₀, a₁, a₂, a₃]) {d₁ : D₀}
    (hd₁ : d₁ = a₁) (hw₁ : walk M₀ a₁ = [a₁, a₂, a₃, a₀]) (i₁ : (ι₀ a₁).1 = (f 2, f 1))
    (i₂ : (ι₀ a₂).1 = (f 1, f 0)) (i₃ : (ι₀ a₃).1 = (f 0, f 3))
    (hface : M₀.face (base₀ f₀) = M₀.face d₁) (hy : Y₀ f₀ ≠ none → base₀ f₀ = d₁) (e) :
    discWordTurn (leg M₀ o₀ fun e => (z.1 (hc.1.edgeMap e)).out) hface (Y₀ f₀) hy
        (cutVertex k S Y hc hb hY₀ hY z a f₀) =
      oldCut k e01 e12 e23 e03 x σ₀ σ₂ j p q ≫ eqToHom e := by
  subst hd₁
  obtain ⟨ha₀, hstep⟩ := walk_four hw₀
  have i₀ : (ι₀ a₀).1 = (f 3, f 2) := by rw [ha₀, hu₀, hdu]
  have hleg : ∀ {p r : Fin 4} {v : D₀}, (ι₀ v).1 = (f p, f r) →
      (modelEdges k (quadLabels e01 e12 e23 e03 x j)).obj r p =
        leg M₀ o₀ (fun e => (z.1 (hc.1.edgeMap e)).out) v :=
    fun {p r v} hv => (modelObj_eq_leg k S z.1 hf _ hχ hv).trans
      (hc.obj_eq (fun b e => signed b (z.1 e).out) v).symm
  have l23 := hleg (p := 3) (r := 2) i₀
  have l12 := hleg (p := 2) (r := 1) i₁
  have l01 := hleg (p := 1) (r := 0) i₂
  have l30 := hleg (p := 0) (r := 3) i₃
  have e₀ : ((modelEdges k (quadLabels e01 e12 e23 e03 x j)).obj 2 3 ⊗
      ((modelEdges k (quadLabels e01 e12 e23 e03 x j)).obj 1 2 ⊗
        ((modelEdges k (quadLabels e01 e12 e23 e03 x j)).obj 0 1 ⊗
          ((modelEdges k (quadLabels e01 e12 e23 e03 x j)).obj 3 0 ⊗ 𝟙_ C))) : C) =
      listObj (leg M₀ o₀ fun e => (z.1 (hc.1.edgeMap e)).out) (walk M₀ (base₀ f₀)) := by
    rw [hw₀, l23, l12, l01, l30]
  have e₁ : ((modelEdges k (quadLabels e01 e12 e23 e03 x j)).obj 1 2 ⊗
      ((modelEdges k (quadLabels e01 e12 e23 e03 x j)).obj 0 1 ⊗
        ((modelEdges k (quadLabels e01 e12 e23 e03 x j)).obj 3 0 ⊗
          ((modelEdges k (quadLabels e01 e12 e23 e03 x j)).obj 2 3 ⊗ 𝟙_ C))) : C) =
      listObj (leg M₀ o₀ fun e => (z.1 (hc.1.edgeMap e)).out) (walk M₀ d₁) := by
    rw [hw₁, l23, l12, l01, l30]
  have h32 : f 3 ≠ f 2 := hf.injective.ne (by decide)
  rw [cutVertex_of_quad k S Y hc hb hY₀ hY z a hf (quadLabels e01 e12 e23 e03 x j) hχ
      (quadStates k σ₀ σ₂ p q) hs hu₀ (x := 1) (y := 3) (u := 2) (w := 0) (by decide) (by decide)
      (by decide) (by decide) (by decide) hd hdu hdw
      (e₀.trans (discWord_of_eq_none hnone _).symm),
    ← eqToHom_trans e₀ (discWord_of_eq_none hnone _).symm, ← Category.assoc,
    discWordTurn_of_none _ _ hnone _ _ _ (discWord_of_eq_none hnone _).symm,
    turnWalk_eq_turnList_singleton M₀ _ _ hstep
      (fun hh => by
        have := congrArg (fun v => (ι₀ v).1.1) hh
        beta_reduce at this
        rw [← ha₀, i₁, i₀] at this
        exact h32 this.symm)
      (rest := [d₁, a₂, a₃]) (by rw [hw₀, ha₀]; rfl) (by rw [hw₁, ha₀]; rfl),
    turnList_four _ _ _ (by rw [← ha₀]; exact l23) l12 l01 l30 e₀ e₁, Category.assoc,
    eqToHom_trans]
  rfl

end Surface

section Target

variable {nB n mM : ℕ} {KS' : PreAbstractSimplicialComplex (Fin nB)}
  {K : PreAbstractSimplicialComplex (Fin n)} {LW : PreAbstractSimplicialComplex (Fin 4)}
  {M : PreAbstractSimplicialComplex (Fin mM)} {i : Fin nB → Fin n} {j : Fin nB → Fin 4}
  {f : Fin n → Fin mM} {g : Fin 4 → Fin mM} {π : Equiv.Perm (Fin 4)}

/-- **What the tetrahedron reads, the merged surface reads** on the merged triangle. -/
theorem Reads.lift_target {χ : Fin 4 → Fin 4 → SimpleClass C}
    {s : Fin 4 → Fin 4 → Fin 4 → StateIndex k C} (hp : IsPushout KS' K LW M i j f g)
    (hK' : ∀ s : Finset (Fin nB), s ∈ KS'.faces ↔ s.Nonempty ∧ s.image j ⊆ {π 0, π 2, π 3})
    (pre : {a : Fin 4 // a ≠ 1} → Fin nB) (hpre : ∀ a, j (pre a) = π a.1)
    {y : LabelledState k C LW} {z : LabelledState k C K}
    (hz : z.restrict i hp.strictMono_left hp.image_left_mem k =
      y.restrict j hp.strictMono_right hp.image_right_mem k) (hy : Reads k π y χ s) :
    (∀ (e : K.OrdEdge) (a b : {a : Fin 4 // a ≠ 1}), e.1 = (i (pre a), i (pre b)) →
      z.1 e = χ a.1 b.1) ∧
    ∀ (t : K.OrdTriangle) (a b c : {a : Fin 4 // a ≠ 1}),
      t.1 = (i (pre a), i (pre b), i (pre c)) → s a.1 b.1 c.1 = stateIndex k z.1 t (z.2 t) := by
  classical
  have hlt : ∀ {a b : {a : Fin 4 // a ≠ 1}}, i (pre a) < i (pre b) → pre a < pre b :=
    fun h => hp.strictMono_left.lt_iff_lt.1 h
  have hmem : ∀ S : Finset {a : Fin 4 // a ≠ 1}, S.Nonempty → S.image pre ∈ KS'.faces := by
    intro S hS
    refine (hK' _).2 ⟨hS.image _, ?_⟩
    rw [Finset.image_image]
    intro v hv
    obtain ⟨⟨a, ha⟩, -, rfl⟩ := Finset.mem_image.1 hv
    rw [Function.comp_apply, hpre]
    have : ∀ a : Fin 4, a ≠ 1 → a = 0 ∨ a = 2 ∨ a = 3 := by decide
    rcases this a ha with rfl | rfl | rfl <;> simp
  refine ⟨fun e a b he => ?_, fun t a b c ht => ?_⟩
  · obtain ⟨h₁, h₂⟩ : e.1.1 = i (pre a) ∧ e.1.2 = i (pre b) := Prod.ext_iff.1 he
    let e' : KS'.OrdEdge := ⟨(pre a, pre b), hlt (by rw [← h₁, ← h₂]; exact e.2.1), by
      simpa [Finset.image_insert] using hmem {a, b} (by simp)⟩
    have hi : mapEdge i hp.strictMono_left hp.image_left_mem e' = e :=
      Subtype.ext (Prod.ext h₁.symm h₂.symm)
    refine (congrArg z.1 hi).symm.trans
      ((congrArg (fun w : LabelledState k C KS' => w.1 e') hz).trans ?_)
    exact hy.1 (mapEdge j hp.strictMono_right hp.image_right_mem e') a.1 b.1
      (Prod.ext (hpre a) (hpre b))
  · obtain ⟨h₁, h₂, h₃⟩ : t.1.1 = i (pre a) ∧ t.1.2.1 = i (pre b) ∧ t.1.2.2 = i (pre c) := by
      rw [ht]; exact ⟨rfl, rfl, rfl⟩
    let t' : KS'.OrdTriangle := ⟨(pre a, pre b, pre c), hlt (by rw [← h₁, ← h₂]; exact t.2.1),
      hlt (by rw [← h₂, ← h₃]; exact t.2.2.1), by
        simpa [Finset.image_insert] using hmem {a, b, c} (by simp)⟩
    have hi : mapTriangle i hp.strictMono_left hp.image_left_mem t' = t :=
      Subtype.ext (Prod.ext h₁.symm (Prod.ext h₂.symm h₃.symm))
    refine Eq.trans ?_ (congrArg (fun t => stateIndex k z.1 t (z.2 t)) hi)
    refine (hy.2 (mapTriangle j hp.strictMono_right hp.image_right_mem t') a.1 b.1 c.1
      (Prod.ext (hpre a) (Prod.ext (hpre b) (hpre c)))).trans ?_
    exact congrArg (fun w : LabelledState k C KS' => stateIndex k w.1 t' (w.2 t')) hz.symm

end Target

end ShortProofs.TuraevViroExtended
