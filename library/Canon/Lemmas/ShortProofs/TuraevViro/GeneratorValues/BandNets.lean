/-
The functional of a band on coloured graphs with arbitrary colours inside the band.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandFunctional
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.StateNets
import Canon.Lemmas.StringNet.ExtendedStateSumLoops
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# The functional of a band on coloured graphs

The functional of a band reads a coloured graph by its sphere value inside the spine, whatever
the colours off the spine: with simple colours this is the definition, and a colour off the spine
is split into simple ones by the same slide on the surface and on the cut sphere.  The roots of
the dimensions off the spine cancel against the weights of the graphs.

## Main definitions

* `stateVertex`: the vertex colour of the state of a vertex of a coloured graph.
* `IsBandIn.bandValue`: the scalar and the values at the discs, for any colours.
* `IsBandIn.bandNet`: the functional on coloured graphs.

## Main results

* `sum_extendedMk_signedMap`: the colour of one edge split.
* `IsBandIn.bandNet_mk`: the value of the functional.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision
open scoped TensorProduct

section Split

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  {base : F → D} (Y : F → Option (Center C))

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Identities absorbed next to an endomorphism of a strand. -/
theorem signedToMixed_comp_mixedMap_toSource (b : Bool) {A : C} (u : A ⟶ A) :
    signedToMixed b A ≫ mixedMap b u (𝟙 A) ≫ toSource b (𝟙 A) = signedMap b u (𝟙 A) := by
  cases b
  · exact ((Category.id_comp _).trans (congrArg (· ≫ (𝟙 A)ᘁ) rightAdjointMate_id)).trans
      (Category.id_comp _)
  · exact ((Category.id_comp _).trans (Category.comp_id _))

/-- **A coloured graph is the sum of the graphs with the strand across one edge split.** -/
theorem sum_extendedMk_signedMap (hbase : ∀ f, M.face (base f) = f) {J : Type*} (s : Finset J)
    {X : E → C} {X' : J → E → C} (e₀ : E) (β : ∀ j e, X e ⟶ X' j e) (γ : ∀ j e, X' j e ⟶ X e)
    (hne : ∀ j ∈ s, ∀ e, e ≠ e₀ → β j e ≫ γ j e = 𝟙 (X e))
    (hsum : ∑ j ∈ s, β j e₀ ≫ γ j e₀ = 𝟙 (X e₀))
    (φ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f) :
    ∑ j ∈ s, extendedMk k M o base Y (X' j) (fun f => φ f ≫
        listMap (fun d => signedMap (o.1 d) (β j (M.edge d)) (γ j (M.edge d))) (walk M (base f))) =
      extendedMk k M o base Y X φ := by
  classical
  let x : ExtendedMixedSpace k M o base Y X X := PiTensorProduct.tprod k fun f =>
    φ f ≫ listMap (fun d => signedToMixed (o.1 d) (X (M.edge d))) (walk M (base f))
  let L : (∀ e, X e ⟶ X e) → extendedSpace k C M o base Y := fun u =>
    extendedGraphClass k M o base Y X
      (extendedMixedSpaceMapRight k M o base Y hbase X X X u x)
  have hL : ∀ u : ∀ e, X e ⟶ X e, L u = extendedMk k M o base Y X (fun f => φ f ≫
      listMap (fun d => signedMap (o.1 d) (u (M.edge d)) (𝟙 (X (M.edge d))))
        (walk M (base f))) := by
    intro u
    change extendedGraphClass k M o base Y X
      (extendedMixedSpaceMap k M o base Y (fun e => 𝟙 (X e)) u x) = _
    rw [extendedMixedSpaceMap_tprod, extendedGraphClass_tprod]
    refine congrArg _ (funext fun f => ?_)
    rw [Category.assoc, Category.assoc, ← listMap_comp, ← listMap_comp]
    congr 2
    funext d
    exact signedToMixed_comp_mixedMap_toSource (o.1 d) (u (M.edge d))
  have hu : ∀ j ∈ s, (fun e => β j e ≫ γ j e) =
      Function.update (fun e => 𝟙 (X e)) e₀ (β j e₀ ≫ γ j e₀) := fun j hj => funext fun e => by
    by_cases he : e = e₀
    · subst he
      rw [Function.update_self]
    · rw [Function.update_of_ne he, hne j hj e he]
  have h1 : ∀ j ∈ s, extendedMk k M o base Y (X' j) (fun f => φ f ≫
      listMap (fun d => signedMap (o.1 d) (β j (M.edge d)) (γ j (M.edge d)))
        (walk M (base f))) = L (Function.update (fun e => 𝟙 (X e)) e₀ (β j e₀ ≫ γ j e₀)) := by
    intro j hj
    rw [extendedMk_comp_signedMap k o base Y (β j) (γ j) φ, ← hu j hj, hL]
  rw [Finset.sum_congr rfl h1]
  refine Eq.trans ?_ (Eq.trans (hL fun e => 𝟙 (X e)) ?_)
  · simp only [L]
    rw [← map_sum, ← LinearMap.sum_apply, ← MultilinearMap.map_update_sum, hsum,
      Function.update_eq_self]
  · refine congrArg _ (funext fun f => ?_)
    simp only [signedMap_id, listMap_id, Category.comp_id]

end Split

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] (k : Type w) [Field k]
  [Linear k C] [MonoidalLinear k C]

/-- The vertex colour of a state that gives a vertex of a coloured graph of the left dual
colours. -/
def stateVertex (y : Option (DrinfeldCenter C)) {W : C}
    (φ : discSource (y.map fun Z => (ᘁZ : DrinfeldCenter C)) ⟶ W) : 𝟙_ C ⟶ discWord y W :=
  (discAdjunctEquiv k (y.map fun Z => (ᘁZ : DrinfeldCenter C)) W).symm φ ≫
    discWordMap (exists_discHom_rightDual_leftDual y).choose_spec.choose W

/-- The vertex colour is natural in the sides of the 2-cell. -/
theorem stateVertex_comp_discMap (y : Option (DrinfeldCenter C)) {W W' : C}
    (φ : discSource (y.map fun Z => (ᘁZ : DrinfeldCenter C)) ⟶ W) (g : W ⟶ W') :
    stateVertex k y φ ≫ discMap y g = stateVertex k y (φ ≫ g) := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (discMap_comp_discWordMap _ g).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  apply (discAdjunctEquiv k _ W').injective
  refine Eq.trans ?_ (LinearEquiv.apply_symm_apply _ _).symm
  exact (discAdjunct_comp_discMap _ _ g).trans
    (congrArg (· ≫ g) (LinearEquiv.apply_symm_apply (discAdjunctEquiv k _ W) φ))

/-- The vertex colour and back. -/
theorem discAdjunct_stateVertex (y : Option (DrinfeldCenter C)) {W : C}
    (φ : discSource (y.map fun Z => (ᘁZ : DrinfeldCenter C)) ⟶ W) :
    discAdjunct (y.map fun Z => (ᘁZ : DrinfeldCenter C))
      (stateVertex k y φ ≫ discWordMap (exists_discHom_rightDual_leftDual y).choose W) = φ := by
  refine (congrArg (discAdjunct _) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·)
      ((exists_discHom_rightDual_leftDual y).choose_spec.choose_spec.2 W)).trans
      (Category.comp_id _)))).trans
    (LinearEquiv.apply_symm_apply (discAdjunctEquiv k _ W) φ)

end Vertex

section Casts

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Equalities absorbed on a signed strand are an equality. -/
theorem exists_signedMap_eq_eqToHom (b : Bool) {A B : C} {β : A ⟶ B} {γ : B ⟶ A} (e : A = B)
    (hβ : β = eqToHom e) (hγ : γ = eqToHom e.symm) :
    ∃ h : signed b A = signed b B, signedMap b β γ = eqToHom h := by
  subst e hβ hγ
  refine ⟨rfl, ?_⟩
  simp [signedMap_id]

omit [RightRigidCategory C] in
/-- An equality absorbed behind the leg of a disc is an equality. -/
theorem discMap_eqToHom (y : Option (Center C)) {W W' : C} (e : W = W') :
    discMap y (eqToHom e) = eqToHom (congrArg (discWord y) e) := by
  subst e
  cases y
  · rfl
  · exact MonoidalCategory.whiskerLeft_id _ _

omit [RightRigidCategory C] in
/-- Products of morphisms along a list and along its image. -/
theorem listMap_comp_eqToHom_map {L L' : Type t} (p : L' → L) {A B : L → C}
    (u : ∀ y, A y ⟶ B y) : ∀ (l' : List L') (l : List L), l'.map p = l →
    ∀ (hA : listObj (fun x => A (p x)) l' = listObj A l)
      (hB : listObj B l = listObj (fun x => B (p x)) l'),
      eqToHom hA ≫ listMap u l ≫ eqToHom hB = listMap (fun x => u (p x)) l' := by
  intro l' l hl
  subst hl
  induction l' with
  | nil =>
    intro hA hB
    change eqToHom hA ≫ 𝟙 _ ≫ eqToHom hB = 𝟙 _
    simp
  | cons x l' ih =>
    intro hA hB
    have hA' : listObj (fun x => A (p x)) l' = listObj A (l'.map p) :=
      listObj_eq_of_map (P := A) (ι := p) (fun _ => rfl) rfl
    have hB' : listObj B (l'.map p) = listObj (fun x => B (p x)) l' :=
      (listObj_eq_of_map (P := B) (ι := p) (fun _ => rfl) rfl).symm
    change eqToHom hA ≫ (u (p x) ⊗ₘ listMap u (l'.map p)) ≫ eqToHom hB =
      u (p x) ⊗ₘ listMap (fun x => u (p x)) l'
    rw [← ih hA' hB']
    have e₁ : eqToHom hA = A (p x) ◁ eqToHom hA' := by simp
    have e₂ : eqToHom hB = B (p x) ◁ eqToHom hB' := by simp
    rw [e₁, e₂, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

end Casts

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Rm : Type t} [Finite Rm] {ι : Type*} [Fintype ι] {S : BandShape C Rm ι}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)} {Γ : Set E}
  {j : Rm → D} {disc : ι → F}

namespace IsBandIn

variable (h : IsBandIn S M o base Y Γ j disc) (hs : h.cutRim.IsCutSphere k C o base)
  (g : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k)

/-- The scalar of the cells of the band times the values at the discs, for any colours. -/
def bandValue (X : E → C)
    (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 X f)) : k :=
  h.cutRim.cutScalar o base hs X (discHollow Y ψ)
      (fun q => g (rimColour M j X) q ≫ eqToHom (h.rootObj_eq _ q)) *
    ∏ i, θ (rimColour M j X) i (ψ (disc i) ≫ eqToHom (h.discObj_eq _ i))

omit [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] [Preadditive C] [Finite Rm] [Fintype ι]
  [IsAlgClosed k] [Field k] in
include h in
/-- The edges at a disc and at the rim are on the spine. -/
theorem edge_mem_of_ne_none {d : D} (hd : Y (M.face d) ≠ none) : M.edge d ∈ Γ :=
  by_contra fun e => hd (h.cutRim.face_mem d e)

omit [IsSpherical C] [IsAlgClosed k] [IsFusion k C] in
/-- **The value is the sum of the values with the colour of an edge off the spine split.** -/
theorem sum_bandValue_signedMap {J : Type*} (s : Finset J) {X : E → C} {X' : J → E → C} {e₀ : E}
    (he₀ : e₀ ∉ Γ) (β : ∀ j e, X e ⟶ X' j e) (γ : ∀ j e, X' j e ⟶ X e)
    (hne : ∀ j ∈ s, ∀ e, e ≠ e₀ → β j e ≫ γ j e = 𝟙 (X e))
    (hsum : ∑ j ∈ s, β j e₀ ≫ γ j e₀ = 𝟙 (X e₀))
    (hΓ : ∀ x, ∀ e ∈ Γ, ∃ h : X e = X' x e, β x e = eqToHom h ∧ γ x e = eqToHom h.symm)
    (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 X f)) :
    ∑ x ∈ s, h.bandValue hs g θ (X' x) (fun f => ψ f ≫ discMap (Y f)
        (listMap (fun d => signedMap (o.1 d) (β x (M.edge d)) (γ x (M.edge d)))
          (walk M (base.1 f)))) =
      h.bandValue hs g θ X ψ := by
  classical
  have hlam : ∀ x, rimColour M j (X' x) = rimColour M j X := fun x => funext fun b =>
    ((hΓ x _ (by rw [M.edge_flip_eq]; exact h.cutRim.edge_rim b)).1).symm
  -- the discs see no change
  have hdisc : ∀ x i, θ (rimColour M j (X' x)) i ((ψ (disc i) ≫ discMap (Y (disc i))
      (listMap (fun d => signedMap (o.1 d) (β x (M.edge d)) (γ x (M.edge d)))
        (walk M (base.1 (disc i))))) ≫ eqToHom (h.discObj_eq (X' x) i)) =
      θ (rimColour M j X) i (ψ (disc i) ≫ eqToHom (h.discObj_eq X i)) := by
    intro x i
    obtain ⟨e, he⟩ := exists_listMap_eq_eqToHom
      (fun d => signedMap (o.1 d) (β x (M.edge d)) (γ x (M.edge d))) (walk M (base.1 (disc i)))
      fun d hd => by
        have hf : M.face d = disc i := ((mem_walk_iff M _ _).1 hd).trans (base.2 _)
        obtain ⟨e, hb, hc⟩ := hΓ x (M.edge d) (h.edge_mem_of_ne_none
          (by rw [hf, h.colour_eq i]; exact Option.some_ne_none _))
        exact exists_signedMap_eq_eqToHom _ e hb hc
    rw [he, discMap_eqToHom]
    have key : ∀ {lam lam' : Rm → C} (e : lam' = lam) {W W' : C} (φ : 𝟙_ C ⟶ W) (q : W = W')
        (p : W = S.discObj lam i) (p' : W' = S.discObj lam' i),
        θ lam' i ((φ ≫ eqToHom q) ≫ eqToHom p') = θ lam i (φ ≫ eqToHom p) := by
      intro lam lam' e W W' φ q p p'
      subst e q
      simp
    exact key (hlam x) _ _ _ _
  simp only [bandValue, hdisc, ← Finset.sum_mul]
  refine congrArg (· * _) ?_
  -- the cut sphere sees the split
  obtain ⟨d₀, hd₀⟩ := M.edge_surjective e₀
  have hA : ∀ d, M.edge d = e₀ → Y (M.face d) = none := fun d e =>
    h.cutRim.face_mem d (e ▸ he₀)
  let e₁ := h.cutRim.cutMap.edge (.inl ⟨d₀, hA d₀ hd₀⟩)
  have he₁ : h.cutRim.cutEdge e₁ = e₀ := by
    rw [IsCutRim.cutEdge_edge]
    exact hd₀
  have huniq : ∀ y, h.cutRim.cutEdge y = e₀ → y = e₁ := fun y hy => by
    obtain ⟨z, rfl⟩ := h.cutRim.cutMap.edge_surjective y
    rw [IsCutRim.cutEdge_edge] at hy
    rcases z with d | b
    · rw [cutProj_inl, ← hd₀] at hy
      rcases (M.edge_eq_iff _ _).1 hy with e | e
      · exact congrArg _ (congrArg Sum.inl (Subtype.ext e.symm))
      · refine ((h.cutRim.cutMap.edge_eq_iff _ _).2 (Or.inr ?_))
        refine ((h.cutRim.cutFlip_inl_inner ?_).trans (congrArg Sum.inl (Subtype.ext e.symm))).symm
        rw [hy, hd₀]
        exact he₀
    · rw [cutProj_inr, M.edge_flip_eq] at hy
      exact absurd (hy ▸ h.cutRim.edge_rim b) he₀
  have key := sum_extendedMk_signedMap k (h.cutRim.cutOrientation o) (fun _ => none)
    (h.cutRim.cutBase base).2 s e₁ (fun x e => β x (h.cutRim.cutEdge e))
    (fun x e => γ x (h.cutRim.cutEdge e))
    (fun x hx e he => hne x hx _ fun e' => he (huniq e e'))
    (by rw [he₁]; exact hsum)
    (h.cutRim.cutVertices o base X (discHollow Y ψ)
      fun q => g (rimColour M j X) q ≫ eqToHom (h.rootObj_eq _ q))
  simp only [IsCutRim.cutScalar, ← key, map_sum]
  refine Finset.sum_congr rfl fun x _ => congrArg (sphereValue hs) (congrArg _ (funext ?_))
  rintro (⟨f, hf⟩ | q)
  · simp only [IsCutRim.cutVertices, discHollow, dif_pos (show Y f = none from hf), Category.assoc]
    refine (congrArg (ψ f ≫ ·) ?_).trans
      ((congrArg (ψ f ≫ ·) (Category.assoc _ _ _)).symm.trans (Category.assoc _ _ _).symm)
    have hw := h.cutRim.map_walk_cutMap ⟨base.1 f, (base.2 f).symm ▸ hf⟩
    have hm := listMap_comp_eqToHom_map (cutProj M {f | Y f = none} j)
      (fun d => signedMap (o.1 d) (β x (M.edge d)) (γ x (M.edge d))) _ _ hw
      (h.cutRim.boundaryWord_cutMap o base X ⟨f, hf⟩)
      (h.cutRim.boundaryWord_cutMap o base (X' x) ⟨f, hf⟩).symm
    refine Eq.trans ?_ (congrArg (eqToHom _ ≫ eqToHom _ ≫ ·) hm)
    have aux : ∀ {y : Option (Center C)}, y = none → ∀ {W W' A B Z Z₀ : C} (G : W ⟶ W')
        (a : discWord y W = A) (b : A = B) (c : B = W) (d : W' = Z)
        (p : discWord y W' = Z₀) (q : Z₀ = Z),
        discMap y G ≫ eqToHom p ≫ eqToHom q =
          eqToHom a ≫ eqToHom b ≫ eqToHom c ≫ G ≫ eqToHom d := by
      intro y hy W W' A B Z Z₀ G a b c d p q
      subst hy
      obtain rfl := a
      obtain rfl := b
      obtain rfl := d
      obtain rfl := p
      simp only [discMap, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact (Category.comp_id G).trans (Category.id_comp G).symm
    exact aux hf _ _ _ _ _ _ _
  · simp only [IsCutRim.cutVertices]
    obtain ⟨e, he⟩ := exists_listMap_eq_eqToHom
      (fun d => signedMap ((h.cutRim.cutOrientation o).1 d)
        (β x (h.cutRim.cutEdge (h.cutRim.cutMap.edge d)))
        (γ x (h.cutRim.cutEdge (h.cutRim.cutMap.edge d))))
      (walk h.cutRim.cutMap ((h.cutRim.cutBase base).1 (Sum.inr q))) fun d hd => by
        have hd' : d ∈ walk h.cutRim.cutMap (.inr q.out) := hd
        rw [h.cutRim.map_walk_root, List.mem_map] at hd'
        obtain ⟨b, -, rfl⟩ := hd'
        obtain ⟨e, hb, hc⟩ := hΓ x (h.cutRim.cutEdge (h.cutRim.cutMap.edge (.inr b))) (by
          rw [IsCutRim.cutEdge_edge, cutProj_inr, M.edge_flip_eq]
          exact h.cutRim.edge_rim b)
        exact exists_signedMap_eq_eqToHom _ e hb hc
    rw [he]
    exact (eqToHom_congr_family (fun lam => g lam q) (hlam x) _
      ((h.rootObj_eq X q).trans e)).trans
      ((congrArg (_ ≫ ·) (eqToHom_trans _ _).symm).trans (Category.assoc _ _ _).symm)

variable (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (w : k)

/-- **The functional of a band on coloured graphs.** -/
def bandNet : extendedSpace k C M o base.1 (leftDualColours Y) →ₗ[k] k :=
  (h.bandFunctional hs g θ r.1 w).comp (stateNetEquiv k M o base Y r).symm.toLinearMap

/-- The vertices of the states of a coloured graph. -/
abbrev stateVertices (X : E → C)
    (φ : ∀ f, discSource (leftDualColours Y f) ⟶ boundaryWord M o base.1 X f) (f : F) :
    𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 X f) :=
  stateVertex k (Y f) (φ f)

omit [IsSpherical C] in
/-- The value with simple colours on all edges. -/
theorem bandNet_mk_out (l : E → SimpleClass C)
    (φ : ∀ f, discSource (leftDualColours Y f) ⟶
      boundaryWord M o base.1 (fun e => (l e).out) f) :
    (∏ᶠ e ∈ Γ, r.1 (l e)) *
        h.bandNet hs g θ r w (extendedMk k M o base.1 (leftDualColours Y) (fun e => (l e).out) φ) =
      w ^ Nat.card {x : V // ∀ b, M.vert (j b) ≠ x} *
        h.bandValue hs g θ (fun e => (l e).out)
          (stateVertices (k := k) (fun e => (l e).out) φ) := by
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have hx : stateNetEquiv k M o base Y r
      (discLabelIncl k M o base Y l (PiTensorProduct.tprod k
        (stateVertices (k := k) (fun e => (l e).out) φ))) =
      (∏ᶠ e, r.1 (l e)) •
        extendedMk k M o base.1 (leftDualColours Y) (fun e => (l e).out) φ := by
    simp only [stateNetEquiv, LinearEquiv.trans_apply, graphMapEquiv_apply]
    rw [dualColourEquiv_tprod, extendedWeightedDualGraphMap_discLabelIncl, discGraphClass_tprod]
    refine congrArg ((∏ᶠ e, r.1 (l e)) • ·) (congrArg _ (funext fun f => ?_))
    exact discAdjunct_stateVertex k (Y f) (φ f)
  have hne : ∀ i, r.1 i ≠ 0 := fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2 i)
  have h2 : (∏ᶠ e, r.1 (l e)) *
      h.bandNet hs g θ r w (extendedMk k M o base.1 (leftDualColours Y) (fun e => (l e).out) φ) =
      bandWeight Γ j M r.1 w l * h.bandValue hs g θ (fun e => (l e).out)
        (stateVertices (k := k) (fun e => (l e).out) φ) := by
    rw [← smul_eq_mul, ← map_smul, ← hx, bandNet, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, h.bandFunctional_tprod]
    rfl
  have hsplit : (∏ᶠ e, r.1 (l e)) = (∏ᶠ e ∈ Γ, r.1 (l e)) * ∏ᶠ e ∈ Γᶜ, r.1 (l e) := by
    rw [← finprod_mem_union disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
      Set.union_compl_self, finprod_mem_univ]
  have h0 : ∏ᶠ e ∈ Γᶜ, r.1 (l e) ≠ 0 := by
    let _ : Fintype E := Fintype.ofFinite E
    classical
    rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite _)]
    exact Finset.prod_ne_zero_iff.2 fun e _ => hne _
  refine mul_left_cancel₀ h0 ?_
  rw [hsplit, bandWeight] at h2
  linear_combination h2

omit [IsSpherical C] in
/-- **The value of the functional on a graph with arbitrary colours off the spine.** -/
theorem bandNet_mk (X : E → C) (l : E → SimpleClass C) (hl : ∀ e ∈ Γ, X e = (l e).out)
    (φ : ∀ f, discSource (leftDualColours Y f) ⟶ boundaryWord M o base.1 X f) :
    (∏ᶠ e ∈ Γ, r.1 (l e)) *
        h.bandNet hs g θ r w (extendedMk k M o base.1 (leftDualColours Y) X φ) =
      w ^ Nat.card {x : V // ∀ b, M.vert (j b) ≠ x} *
        h.bandValue hs g θ X (stateVertices (k := k) X φ) := by
  classical
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  let _ : Fintype E := Fintype.ofFinite E
  suffices H : ∀ (n : ℕ) (X : E → C), (∀ e ∈ Γ, X e = (l e).out) →
      (Finset.univ.filter fun e => ¬∃ c : SimpleClass C, X e = c.out).card = n →
      ∀ φ : ∀ f, discSource (leftDualColours Y f) ⟶ boundaryWord M o base.1 X f,
      (∏ᶠ e ∈ Γ, r.1 (l e)) *
          h.bandNet hs g θ r w (extendedMk k M o base.1 (leftDualColours Y) X φ) =
        w ^ Nat.card {x : V // ∀ b, M.vert (j b) ≠ x} *
          h.bandValue hs g θ X (stateVertices (k := k) X φ) from H _ X hl rfl φ
  clear hl φ X
  intro n
  induction n with
  | zero =>
    intro X hl hn φ
    have hall : ∀ e, ∃ c : SimpleClass C, X e = c.out := fun e => by_contra fun hc =>
      absurd (Finset.mem_filter.2 ⟨Finset.mem_univ e, hc⟩)
        (by rw [Finset.card_eq_zero.1 hn]; exact Finset.notMem_empty e)
    choose c hc using hall
    let l' : E → SimpleClass C := fun e => if e ∈ Γ then l e else c e
    obtain rfl : X = fun e => (l' e).out := funext fun e => by
      by_cases he : e ∈ Γ
      · simp [l', he, hl e he]
      · simp [l', he, hc e]
    rw [finprod_mem_congr rfl fun e (he : e ∈ Γ) =>
      congrArg r.1 (show l e = l' e by simp [l', he])]
    exact h.bandNet_mk_out hs g θ r w l' φ
  | succ n ih =>
    intro X hl hn φ
    obtain ⟨e₀, he⟩ := Finset.card_pos.1 ((Nat.succ_pos n).trans_eq hn.symm)
    have he₀ : e₀ ∉ Γ := fun e => (Finset.mem_filter.1 he).2 ⟨l e₀, hl e₀ e⟩
    obtain ⟨dec⟩ := nonempty_decomposition_out k (X e₀)
    let X' : Fin dec.n → E → C := fun x => Function.update X e₀ (dec.idx x).out
    let β : ∀ x e, X e ⟶ X' x e := fun x e =>
      if he : e = e₀ then eqToHom (congrArg X he) ≫ dec.π x ≫
        eqToHom (by rw [he]; simp [X'])
      else eqToHom (by simp [X', Function.update_of_ne he])
    let γ : ∀ x e, X' x e ⟶ X e := fun x e =>
      if he : e = e₀ then eqToHom (by rw [he]; simp [X']) ≫ dec.ι x ≫
        eqToHom (congrArg X he.symm)
      else eqToHom (by simp [X', Function.update_of_ne he])
    have hne : ∀ x, ∀ e, e ≠ e₀ → β x e ≫ γ x e = 𝟙 (X e) := fun x e he => by
      simp [β, γ, he]
    have hsum : ∑ x, β x e₀ ≫ γ x e₀ = 𝟙 (X e₀) := by
      simp [β, γ, dec.total]
    have hΓ : ∀ x, ∀ e ∈ Γ,
        ∃ h : X e = X' x e, β x e = eqToHom h ∧ γ x e = eqToHom h.symm := fun x e he => by
      have hne' : e ≠ e₀ := fun e' => he₀ (e' ▸ he)
      exact ⟨by simp [X', Function.update_of_ne hne'], by simp [β, hne'], by simp [γ, hne']⟩
    let φ' := fun x f => φ f ≫
      listMap (fun d => signedMap (o.1 d) (β x (M.edge d)) (γ x (M.edge d))) (walk M (base.1 f))
    have h1 : ∑ x, extendedMk k M o base.1 (leftDualColours Y) (X' x) (φ' x) =
        extendedMk k M o base.1 (leftDualColours Y) X φ :=
      sum_extendedMk_signedMap k o (leftDualColours Y) base.2 Finset.univ e₀ β γ
        (fun x _ => hne x) hsum φ
    have h2 := h.sum_bandValue_signedMap hs g θ Finset.univ he₀ β γ (fun x _ => hne x) hsum hΓ
      (stateVertices (k := k) X φ)
    rw [← h1, map_sum, Finset.mul_sum, ← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcard : (Finset.univ.filter fun e => ¬∃ c : SimpleClass C, X' x e = c.out).card = n := by
      have e : (Finset.univ.filter fun e => ¬∃ c : SimpleClass C, X' x e = c.out) =
          (Finset.univ.filter fun e => ¬∃ c : SimpleClass C, X e = c.out).erase e₀ := by
        ext e
        by_cases h' : e = e₀
        · subst h'
          simp [X']
        · simp [X', h']
      rw [e, Finset.card_erase_of_mem he, hn, Nat.add_sub_cancel]
    rw [ih (X' x) (fun e he => (hΓ x e he).1.symm.trans (hl e he)) hcard (φ' x)]
    refine congrArg (_ * ·) (congrArg _ (funext fun f => ?_))
    exact (stateVertex_comp_discMap k (Y f) (φ f) _).symm

end IsBandIn

end ShortProofs.TuraevViroExtended
