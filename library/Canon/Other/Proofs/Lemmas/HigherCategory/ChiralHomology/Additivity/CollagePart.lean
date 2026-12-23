import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.CollageStage
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.InertSection
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.EquivalenceEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.JoinChains
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.UliftMap

/-!
# Parts of the slices of the collage

Over a simplex of the collage starting at discs, a lift of the inert pointed maps to arrows of
little discs gives a part of its slice: a map which is right anodyne onto the slice over the first
vertex, and over which the pointed sets are those of the simplex preceded by the inert maps.

## Main results

* `Canon.PartialGrid.exists_part`
* `Canon.PartialGrid.collageBase_fromGridSlice`
-/

open CategoryTheory Simplicial Opposite
open scoped CategoryTheory.Join

universe u

namespace Canon.PartialGrid

open RelativeExtension RelativeJoin

variable {n : ℕ}

/-- A vertex which is not a partial grid is a set of discs. -/
theorem eq_discsPoint (v : (upCollage.{u} n) _⦋0⦌) (h : ¬ IsUpGrid.{u} n v) :
    v = discsPoint.{u} n
      ((collageBase n).app (op ⦋0⦌) v.down : ComposableArrows SegalGammaᵒᵖ 0).right.unop :=
  ULift.ext _ _ (Subtype.ext (Prod.ext (coherentNerve.vertex_ext rfl)
    (ComposableArrows.ext₀ (not_not.1 h))))

/-- The first vertex of a simplex which does not start at a grid is the last set of discs below. -/
theorem firstVertex_eq_discsPoint {k : ℕ} (ρ : (upCollage.{u} n) _⦋k⦌)
    (hρ : ¬ IsUpGrid.{u} n (RelativeExtension.firstVertex ρ)) :
    RelativeExtension.firstVertex ρ = discsPoint.{u} n (chainBelow ρ).right := by
  refine (eq_discsPoint _ hρ).trans (congrArg (discsPoint.{u} n) (congrArg unop ?_))
  refine (congrArg (fun c : ComposableArrows SegalGammaᵒᵖ 0 ↦ c.obj (Fin.last 0))
    (NatTrans.naturality_apply (collageBase n) (vertexMap (a := ⦋k⦌) (0 : Fin (k + 1))).op
      ρ.down)).trans ?_
  exact congrArg ((collageBase n).app (op ⦋k⦌) ρ.down : ComposableArrows SegalGammaᵒᵖ k).obj
    (Fin.rev_last k).symm

/-- Slices over equal simplices have the same simplices. -/
theorem coe_eqToHom_app {X : SSet.{u}} {P : X _⦋0⦌ → Prop} {k : ℕ} {ρ ρ' : X _⦋k⦌} (e : ρ = ρ')
    {a : SimplexCategoryᵒᵖ} (x : (overSimplex P ρ : SSet.{u}).obj a) :
    ((eqToHom (congrArg (fun v ↦ (overSimplex P v : SSet.{u})) e)).app a x).1 = x.1 := by
  subst e
  rfl

/-- Over a vertex the slice is the slice over its first vertex. -/
theorem isIso_toFirst_zero {X : SSet.{u}} (P : X _⦋0⦌ → Prop) (ρ : X _⦋0⦌) :
    IsIso (toFirst P ρ) := by
  have hv : vertexMap (0 : Fin (0 + 1)) = 𝟙 (⦋0⦌ : SimplexCategory) :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  have hm : ∀ a, rightMap (n := 0) (vertexMap (0 : Fin (0 + 1))) a = 𝟙 (joinObj 0 a) := fun a ↦
    hom_ext fun z ↦ by
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.len) (n := 0) z
      · exact rightFun_left _ i
      · exact (rightFun_right _ i).trans (congrArg _ (Subsingleton.elim (α := Fin 1) _ _))
  have hfst : RelativeExtension.firstVertex ρ = ρ :=
    (congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ X.map f.op ρ) hv).trans
      (X.map_id_apply _ ρ)
  have : ∀ a, IsIso ((toFirst P ρ).app a) := fun a ↦ by
    have happ : ∀ σ, ((toFirst P ρ).app a σ).1 = σ.1 := fun σ ↦
      (congrArg (fun f : joinObj 0 a.unop ⟶ joinObj 0 a.unop ↦ X.map f.op σ.1) (hm a.unop)).trans
        (X.map_id_apply (op (joinObj 0 a.unop)) σ.1)
    refine (isIso_iff_bijective _).2 ⟨fun σ τ h ↦ Subtype.ext
      ((happ σ).symm.trans ((congrArg Subtype.val h).trans (happ τ))), fun τ ↦ ?_⟩
    exact ⟨⟨τ.1, τ.2.1.trans hfst, τ.2.2⟩, Subtype.ext (happ _)⟩
  exact NatIso.isIso_of_isIso_app _

section Chains

variable {C : Type*} [Category C]

/-- Chains are equal if they agree up to an object and from it on. -/
theorem chain_ext_of_split {N : ℕ} {F G : ComposableArrows C N} (q : Fin (N + 1))
    (ho : ∀ i, F.obj i = G.obj i)
    (hl : ∀ {i j : Fin (N + 1)} (u : i ⟶ j), j ≤ q → F.map u ≍ G.map u)
    (hr : ∀ {i j : Fin (N + 1)} (u : i ⟶ j), q ≤ i → F.map u ≍ G.map u) : F = G := by
  refine Functor.hext ho fun i j u ↦ ?_
  rcases le_total j q with hj | hj
  · exact hl u hj
  rcases le_total q i with hi | hi
  · exact hr u hi
  have key : ∀ {x y z x' y' z' : C} (_ : x = x') (_ : y = y') (_ : z = z') (f : x ⟶ y)
      (g : y ⟶ z) (f' : x' ⟶ y') (g' : y' ⟶ z'), f ≍ f' → g ≍ g' → f ≫ g ≍ f' ≫ g' := by
    rintro x y z _ _ _ rfl rfl rfl f g f' g' hf hg
    rw [eq_of_heq hf, eq_of_heq hg]
  rw [Subsingleton.elim u (homOfLE hi ≫ homOfLE hj), F.map_comp, G.map_comp]
  exact key (ho i) (ho q) (ho j) _ _ _ _ (hl (homOfLE hi) le_rfl) (hr (homOfLE hj) le_rfl)

/-- Chains with a common face have the same arrows between its vertices. -/
theorem map_heq_of_face {a b : SimplexCategory} {F G : ComposableArrows C b.len} (y : a ⟶ b)
    (h : y.toOrderHom.monotone.functor ⋙ F = y.toOrderHom.monotone.functor ⋙ G)
    {i j : Fin (b.len + 1)} (u : i ⟶ j) {i' j' : Fin (a.len + 1)} (hij : i' ≤ j')
    (hi : y.toOrderHom i' = i) (hj : y.toOrderHom j' = j) : F.map u ≍ G.map u := by
  subst hi hj
  rw [Subsingleton.elim u (y.toOrderHom.monotone.functor.map (homOfLE hij))]
  exact Functor.hcongr_hom h (homOfLE hij)

/-- Chains on a join are equal if they agree on the left with the first vertex on the right and
on the right. -/
theorem chain_ext_of_sides {k : ℕ} {a : SimplexCategory}
    {F G : ComposableArrows C (joinObj k a).len}
    (h₁ : (rightMap (vertexMap (0 : Fin (k + 1))) a).toOrderHom.monotone.functor ⋙ F =
      (rightMap (vertexMap (0 : Fin (k + 1))) a).toOrderHom.monotone.functor ⋙ G)
    (h₂ : (rightIncl k a).toOrderHom.monotone.functor ⋙ F =
      (rightIncl k a).toOrderHom.monotone.functor ⋙ G) : F = G := by
  let v : (⦋0⦌ : SimplexCategory) ⟶ ⦋k⦌ := vertexMap (0 : Fin (k + 1))
  let q : Fin (a.len + k + 1 + 1) := right (0 : Fin (k + 1))
  have hq : (q : ℕ) = a.len + 1 := Nat.add_zero _
  have hfst : ∀ i : Fin (a.len + k + 1 + 1), i ≤ q →
      ∃ i' : Fin (a.len + 0 + 1 + 1), (i' : ℕ) = i ∧ rightFun v i' = i := fun i hi ↦ by
    obtain ⟨l, rfl⟩ | ⟨l, rfl⟩ := exists_left_or_right (m := a.len) (n := k) i
    · exact ⟨left (n := 0) l, rfl, rightFun_left _ l⟩
    · obtain rfl : l = 0 := Fin.ext (by
        have := Fin.le_def.1 hi
        simp only [RelativeJoin.right, hq] at this
        show (l : ℕ) = 0
        omega)
      exact ⟨right (m := a.len) (0 : Fin 1), rfl, rightFun_right _ _⟩
  have hsnd : ∀ i : Fin (a.len + k + 1 + 1), q ≤ i →
      ∃ i' : Fin (k + 1), (i' : ℕ) + (a.len + 1) = i ∧ right i' = i := fun i hi ↦ by
    have h := Fin.le_def.1 hi
    rw [hq] at h
    exact ⟨⟨i - (a.len + 1), by omega⟩, Nat.sub_add_cancel h,
      Fin.ext (show a.len + 1 + ((i : ℕ) - (a.len + 1)) = i by omega)⟩
  refine chain_ext_of_split q (fun i ↦ ?_) (fun {i j} u hj ↦ ?_) fun {i j} u hi ↦ ?_
  · rcases le_total i q with hi | hi
    · obtain ⟨i', -, rfl⟩ := hfst i hi
      exact Functor.congr_obj h₁ i'
    · obtain ⟨i', -, rfl⟩ := hsnd i hi
      exact Functor.congr_obj h₂ i'
  · obtain ⟨i', hi', rfl⟩ := hfst i ((leOfHom u).trans hj)
    obtain ⟨j', hj', rfl⟩ := hfst j hj
    refine map_heq_of_face (rightMap v a) h₁ u (i' := i') (j' := j') ?_ rfl rfl
    have := Fin.le_def.1 (leOfHom u)
    exact Fin.le_def.2 (by omega)
  · obtain ⟨i', hi', rfl⟩ := hsnd i hi
    obtain ⟨j', hj', rfl⟩ := hsnd j (hi.trans (leOfHom u))
    refine map_heq_of_face (rightIncl k a) h₂ u (i' := i') (j' := j') ?_ rfl rfl
    have := Fin.le_def.1 (leOfHom u)
    exact Fin.le_def.2 (by omega)

end Chains

variable {k : ℕ} (ω : ComposableArrows SegalGamma k) {a : SimplexCategory}

/-- On the left with the first vertex on the right the pointed sets of inert maps before a chain
are those of an arrow with these inert maps. -/
theorem comp_cellBase_eq_gammaChain (κ : (nerve (InertArrows n ω.right)ᵒᵖ).obj (op a))
    (x : (gridSlice n ω.right : SSet.{0}).obj (op a))
    (hx : pointedChain x =
      (κ : ComposableArrows (InertArrows n ω.right)ᵒᵖ a.len) ⋙ (ObjectProperty.ι _).op) :
    (rightMap (vertexMap (0 : Fin (k + 1))) a).toOrderHom.monotone.functor ⋙
      ((joinChain k _).app (op a) (ULift.up.{u} κ)).down ⋙ cellBase ω = gammaChain x := by
  let v : (⦋0⦌ : SimplexCategory) ⟶ ⦋k⦌ := vertexMap (0 : Fin (k + 1))
  let F : ComposableArrows SegalGammaᵒᵖ (a.len + 1) :=
    joinFace (ULift.up.{u} κ) (rightMap v a) ⋙ cellBase ω
  show F = gammaChain x
  have hbase : x.1.2 = (κ : ComposableArrows (InertArrows n ω.right)ᵒᵖ a.len) ⋙
      (ObjectProperty.ι _).op ⋙ pointedMapsBase n ω.right := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (toPointedMaps_proj (n := n) (m := ω.right)) (op a)) x
    exact h.symm.trans (congrArg (fun G ↦ G ⋙ pointedMapsBase n ω.right) hx)
  have h₀ : (SSet.overVertex.initialFace a).toOrderHom.monotone.functor ⋙ F =
      (SSet.overVertex.initialFace a).toOrderHom.monotone.functor ⋙ gammaChain x := by
    refine Eq.trans ?_ (gammaChain_comp_castSucc x).symm
    have e : SSet.overVertex.initialFace a ≫ rightMap v a = leftIncl k a := hom_ext fun i ↦
      rightFun_left v i
    let κ' : (SSet.uliftFunctor.{u, 0}.obj (nerve (InertArrows n ω.right)ᵒᵖ)).obj (op a) :=
      ULift.up.{u} κ
    refine (congrArg (fun y : a ⟶ joinObj k a ↦ joinFace κ' y ⋙ cellBase ω) e).trans ?_
    refine (congrArg (fun G ↦ G ⋙ cellBase ω) (joinFace_leftIncl κ')).trans ?_
    exact Eq.trans (by rfl) (congrArg (fun G ↦ G ⋙ (occupied n).op) hbase).symm
  have hleft : ∀ i : Fin (a.len + 1), (rightMap v a).toOrderHom i.castSucc = left i :=
    fun i ↦ rightFun_left v i
  have hright : (rightMap v a).toOrderHom (Fin.last (a.len + 1)) = right (0 : Fin (k + 1)) :=
    rightFun_right v (0 : Fin 1)
  have hobj : F.obj (Fin.last _) = (gammaChain x).obj (Fin.last _) := by
    refine Eq.trans ?_ (gammaChain_last x).symm
    refine (congrArg (cellBase ω).obj
      (joinFace_obj_right (ULift.up.{u} κ) (rightMap v a) hright)).trans ?_
    exact congrArg (fun j ↦ op (ω.obj j)) (Fin.rev_zero k)
  refine chain_ext_of_split (Fin.last a.len).castSucc (fun i ↦ ?_) (fun {i j} u hj ↦ ?_)
    fun {i j} u hi ↦ ?_
  · induction i using Fin.lastCases with
    | last => exact hobj
    | cast i => exact Functor.congr_obj h₀ i
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2
      (ne_of_lt (lt_of_le_of_lt hj (Fin.castSucc_lt_last _)))
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2
      (ne_of_lt (lt_of_le_of_lt (leOfHom u) (Fin.castSucc_lt_last j)))
    exact map_heq_of_face (SSet.overVertex.initialFace a) h₀ u (i' := i) (j' := j)
      (Fin.castSucc_le_castSucc_iff.1 (leOfHom u)) rfl rfl
  · have hid : ∀ l, F.obj l = (gammaChain x).obj l → ∀ u : l ⟶ l,
        F.map u ≍ (gammaChain x).map u := fun l e u ↦ by
      rw [Subsingleton.elim u (𝟙 l), F.map_id, (gammaChain x).map_id, e]
    rcases (Fin.le_last j).eq_or_lt with rfl | hj
    · rcases (Fin.le_last i).eq_or_lt with rfl | hi'
      · exact hid _ hobj u
      obtain rfl : i = (Fin.last a.len).castSucc := le_antisymm (Fin.le_def.2 (by
        have := Fin.lt_def.1 hi'
        simp only [Fin.val_last] at this
        simp only [Fin.val_castSucc, Fin.val_last]
        omega)) hi
      let U : InertArrows n ω.right :=
        ((κ : ComposableArrows (InertArrows n ω.right)ᵒᵖ a.len).obj (Fin.last a.len)).unop
      let J : ComposableArrows ((InertArrows n ω.right)ᵒᵖ ⋆ Fin (k + 1)) (a.len + 1) :=
        joinFace (ULift.up.{u} κ) (rightMap v a)
      have hedge : ∀ {y z : (InertArrows n ω.right)ᵒᵖ ⋆ Fin (k + 1)} (_ : y = .left (op U))
          (_ : z = .right 0) (f : y ⟶ z), (cellBase ω).map f ≍ U.obj.hom.op := by
        rintro _ _ rfl rfl f
        rw [Subsingleton.elim (α := PUnit) f (Join.edge (op U) (0 : Fin (k + 1)))]
        show (ω.map (homOfLE (Fin.le_last (Fin.rev (0 : Fin (k + 1))))) ≫ U.obj.hom).op ≍ _
        have key : ∀ (j : Fin (k + 1)) (_ : j = Fin.last k),
            (ω.map (homOfLE (Fin.le_last j)) ≫ U.obj.hom).op ≍ U.obj.hom.op := by
          rintro _ rfl
          rw [show homOfLE (Fin.le_last (Fin.last k)) = 𝟙 _ from rfl, ω.map_id]
          exact heq_of_eq (congrArg Quiver.Hom.op (Category.id_comp _))
        exact key _ (Fin.rev_zero k)
      refine (hedge (y := J.obj _) (z := J.obj _)
        (joinFace_obj_left _ _ (hleft (Fin.last a.len)))
        (joinFace_obj_right _ _ hright) (J.map u)).trans ?_
      have hU : StructuredArrow.mk (T := occupied n) (pointedMap x (Fin.last a.len)) = U.obj :=
        congrArg unop (Functor.congr_obj hx (Fin.last a.len))
      have hop : ∀ {A B : StructuredArrow ω.right (occupied n)}, A = B → A.hom.op ≍ B.hom.op := by
        rintro A _ rfl
        rfl
      refine (hop hU.symm).trans ?_
      show ((eqToHom (gammaChain_castSucc x (Fin.last a.len)).symm ≫
        (gammaChain x).map (homOfLE (Fin.le_last _)) ≫ eqToHom (gammaChain_last x))) ≍ _
      refine ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ?_
      rw [Subsingleton.elim u (homOfLE (Fin.le_last _))]
    · obtain rfl : i = j := le_antisymm (leOfHom u) ((Fin.le_def.2 (by
        have := Fin.lt_def.1 hj
        simp only [Fin.val_last] at this
        simp only [Fin.val_castSucc, Fin.val_last]
        omega)).trans hi)
      refine hid _ ?_ u
      obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt hj)
      exact Functor.congr_obj h₀ l

/-- On the right the pointed sets of inert maps before a chain are those of the chain. -/
theorem inclRight_comp_cellBase {c : ComposableArrows SegalGammaᵒᵖ k} (hω : reverseChain c = ω) :
    Join.inclRight (InertArrows n ω.right)ᵒᵖ (Fin (k + 1)) ⋙ cellBase ω = c := by
  subst hω
  have key : ∀ {i i' j j' : Fin (k + 1)} (u : i ⟶ j) (u' : i' ⟶ j'), i = i' → j = j' →
      c.map u ≍ c.map u' := by
    rintro i _ j _ u u' rfl rfl
    rw [Subsingleton.elim u u']
  exact Functor.hext (fun i ↦ congrArg c.obj i.rev_rev) fun i j u ↦
    key _ _ i.rev_rev j.rev_rev

/-- A map into the arrows from `m` discs which is right anodyne lifts to the slice over a simplex
starting at `m` discs. -/
theorem exists_lift_gridSlice {m : SegalGamma} (ρ : (upCollage.{u} n) _⦋k⦌)
    (hv : RelativeExtension.firstVertex ρ = discsPoint.{u} n m) {B : SSet.{u}}
    (g : B ⟶ SSet.uliftFunctor.{u, 0}.obj (gridSlice n m : SSet.{0})) [Mono g]
    (hg : SSet.rightAnodyne g) :
    ∃ i : B ⟶ overSimplex (IsUpGrid.{u} n) ρ, Mono i ∧ Mono (i ≫ toFirst (IsUpGrid.{u} n) ρ) ∧
      SSet.rightAnodyne (i ≫ toFirst (IsUpGrid.{u} n) ρ) ∧
        ∀ {a : SimplexCategory} (b : B.obj (op a)),
          (upCollage.{u} n).map (rightMap (vertexMap (0 : Fin (k + 1))) a).op
              (i.app (op a) b).1 = ⟨joinSimplex n m (g.app (op a) b).down⟩ := by
  obtain ⟨e, he⟩ : ∃ e : (overSimplex (IsUpGrid.{u} n) (discsPoint.{u} n m) : SSet.{u}) ≅
      overSimplex (IsUpGrid.{u} n) (RelativeExtension.firstVertex ρ),
        ∀ {a : SimplexCategoryᵒᵖ} (x), (e.hom.app a x).1 = x.1 :=
    ⟨eqToIso (congrArg (fun v ↦ (overSimplex (IsUpGrid.{u} n) v : SSet.{u})) hv.symm),
      coe_eqToHom_app hv.symm⟩
  obtain ⟨i, hi⟩ := SSet.exists_hom_of_rlp (rlp_toFirst (IsUpGrid.{u} n) ρ)
    ((g ≫ fromGridSlice.{u} n m) ≫ e.hom)
  have hm : Mono (i ≫ toFirst (IsUpGrid.{u} n) ρ) := by
    rw [hi]
    exact mono_comp _ _
  refine ⟨i, mono_of_mono i (toFirst (IsUpGrid.{u} n) ρ), hm, ?_, fun {a} b ↦ ?_⟩
  · rw [hi]
    exact (SSet.rightAnodyne.cancel_right_of_respectsIso _ _).2
      ((SSet.rightAnodyne.cancel_right_of_respectsIso g (fromGridSlice.{u} n m)).2 hg)
  · exact (congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app hi (op a)) b)).trans
      (he ((fromGridSlice.{u} n m).app (op a) (g.app (op a) b)))

/-- **A part of the slice over a simplex starting at discs.** A lift of the inert pointed maps
gives a map into the slice which is right anodyne onto the slice over the first vertex; below it
the pointed sets are the inert maps followed by those of the simplex. -/
theorem exists_part (ρ : (upCollage.{u} n) _⦋k⦌)
    (hρ : ¬ IsUpGrid.{u} n (RelativeExtension.firstVertex ρ))
    (s : nerve (InertArrows n (chainBelow ρ).right)ᵒᵖ ⟶
      (gridSlice n (chainBelow ρ).right : SSet.{0}))
    (hs : s ≫ toPointedMaps n (chainBelow ρ).right = nerveMap (ObjectProperty.ι _).op)
    (hsa : SSet.rightAnodyne s) :
    ∃ i : SSet.uliftFunctor.{u, 0}.obj (nerve (InertArrows n (chainBelow ρ).right)ᵒᵖ) ⟶
        overSimplex (IsUpGrid.{u} n) ρ,
      Mono i ∧ Mono (i ≫ toFirst (IsUpGrid.{u} n) ρ) ∧
        SSet.rightAnodyne (i ≫ toFirst (IsUpGrid.{u} n) ρ) ∧
        ∀ {a : SimplexCategoryᵒᵖ}
          (κ : (SSet.uliftFunctor.{u, 0}.obj
            (nerve (InertArrows n (chainBelow ρ).right)ᵒᵖ)).obj a),
          (collageBase n).app (op (joinObj k a.unop)) (i.app a κ).1.down =
            ((joinChain k _).app a κ).down ⋙ cellBase (chainBelow ρ) := by
  have hmono : Mono s := by
    have : Mono (s ≫ toPointedMaps n (chainBelow ρ).right) := by
      rw [hs]
      have : ∀ l, Mono ((nerveMap (ObjectProperty.ι
          (fun f : StructuredArrow (chainBelow ρ).right (occupied n) ↦
            SegalGamma.IsInert f.hom)).op).app l) :=
        fun l ↦ (mono_iff_injective _).2 fun c c' h ↦ by
          have key : ∀ {x x' y y' : (InertArrows n (chainBelow ρ).right)ᵒᵖ} (_ : x = x')
              (_ : y = y') (f : x ⟶ y) (f' : x' ⟶ y'),
              (ObjectProperty.ι _).op.map f ≍ (ObjectProperty.ι _).op.map f' → f ≍ f' := by
            rintro x _ y _ rfl rfl f f' e
            exact heq_of_eq ((ObjectProperty.ι _).op.map_injective (eq_of_heq e))
          have hobj : ∀ l, c.obj l = c'.obj l := fun l ↦
            unop_injective (ObjectProperty.FullSubcategory.ext
              (congrArg unop (Functor.congr_obj h l)))
          exact Functor.hext hobj fun a b f ↦
            key (hobj a) (hobj b) _ _ (Functor.hcongr_hom h f)
      exact NatTrans.mono_of_mono_app _
    exact mono_of_mono s (toPointedMaps n (chainBelow ρ).right)
  have : ∀ l, Mono ((SSet.uliftFunctor.{u, 0}.map s).app l) := fun l ↦
    (mono_iff_injective _).2 fun x y e ↦ ULift.ext _ _
      ((mono_iff_injective (s.app l)).1 inferInstance (congrArg ULift.down e))
  have : Mono (SSet.uliftFunctor.{u, 0}.map s) := NatTrans.mono_of_mono_app _
  obtain ⟨i, hi, him, hia, hval⟩ := exists_lift_gridSlice ρ (firstVertex_eq_discsPoint ρ hρ)
    (SSet.uliftFunctor.{u, 0}.map s) (SSet.rightAnodyne_uliftFunctor_map hsa)
  refine ⟨i, hi, him, hia, fun {a} κ ↦ ?_⟩
  obtain ⟨a⟩ := a
  obtain ⟨κ⟩ := κ
  refine chain_ext_of_sides ?_ ?_
  · refine (NatTrans.naturality_apply (collageBase n)
      (rightMap (vertexMap (0 : Fin (k + 1))) a).op (i.app (op a) ⟨κ⟩).1.down).symm.trans ?_
    refine (congrArg ((collageBase n).app _) (congrArg ULift.down (hval ⟨κ⟩))).trans ?_
    refine (comp_cellBase_eq_gammaChain.{u} (chainBelow ρ) κ (s.app (op a) κ) ?_).symm
    show (toPointedMaps n (chainBelow ρ).right).app (op a) (s.app (op a) κ) =
      (nerveMap (ObjectProperty.ι _).op).app (op a) κ
    rw [← hs, NatTrans.comp_app, ConcreteCategory.comp_apply]
  · refine (NatTrans.naturality_apply (collageBase n)
      (rightIncl k a).op (i.app (op a) ⟨κ⟩).1.down).symm.trans ?_
    refine (congrArg ((collageBase n).app _)
      (congrArg ULift.down (i.app (op a) ⟨κ⟩).2.1)).trans ?_
    refine ((congrArg (fun G ↦ G ⋙ cellBase (chainBelow ρ))
      (joinFace_rightIncl (ULift.up.{u} κ))).trans ?_).symm
    exact inclRight_comp_cellBase (chainBelow ρ) rfl

/-- Over a set of discs the lift itself is such a part. -/
theorem collageBase_fromGridSlice {m : SegalGamma}
    (s : nerve (InertArrows n m)ᵒᵖ ⟶ (gridSlice n m : SSet.{0}))
    (hs : s ≫ toPointedMaps n m = nerveMap (ObjectProperty.ι _).op) {a : SimplexCategoryᵒᵖ}
    (κ : (SSet.uliftFunctor.{u, 0}.obj
      (nerve (InertArrows n (chainBelow (discsPoint.{u} n m)).right)ᵒᵖ)).obj a) :
    (collageBase n).app (op (joinObj 0 a.unop))
        ((SSet.uliftFunctor.{u, 0}.map s ≫ fromGridSlice.{u} n m).app a κ).1.down =
      ((joinChain 0 _).app a κ).down ⋙ cellBase (chainBelow (discsPoint.{u} n m)) := by
  obtain ⟨a⟩ := a
  obtain ⟨κ⟩ := κ
  have h := comp_cellBase_eq_gammaChain.{u} (chainBelow (discsPoint.{u} n m)) κ
    (s.app (op a) κ) (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op a)) κ :)
  have hm : rightMap (n := 0) (vertexMap (0 : Fin (0 + 1))) a = 𝟙 (joinObj 0 a) :=
    hom_ext fun z ↦ by
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.len) (n := 0) z
      · exact rightFun_left _ i
      · exact (rightFun_right _ i).trans (congrArg _ (Subsingleton.elim (α := Fin 1) _ _))
  rw [hm] at h
  exact h.symm

end Canon.PartialGrid
