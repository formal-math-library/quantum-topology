import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Equivalences and colimits along trivial fibrations

A trivial fibration lifts a family of compatible maps on subobjects of a simplex of its base.
Hence it reflects equivalence edges, it gives a trivial fibration of the simplicial sets of cocones
under a diagram, and initial vertices and colimit cocones are preserved and reflected.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet.modelCategoryQuillen

universe u

namespace SSet

variable {E B : SSet.{u}} {p : E ⟶ B}

/-- A trivial fibration lifts a map of the base, extending compatible lifts on the images of
finitely or infinitely many maps. -/
theorem exists_lift_of_family (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    {ι : Type*} {Z : ι → SSet.{u}} {X : SSet.{u}} (a : ∀ i, Z i ⟶ X) (f : ∀ i, Z i ⟶ E)
    (v : X ⟶ B) (hf : ∀ i, f i ≫ p = a i ≫ v)
    (hc : ∀ i j m (z : (Z i).obj m) (z' : (Z j).obj m),
      (a i).app m z = (a j).app m z' → (f i).app m z = (f j).app m z') :
    ∃ l : X ⟶ E, (∀ i, a i ≫ l = f i) ∧ l ≫ p = v := by
  let S : X.Subcomplex := ⨆ i, Subcomplex.range (a i)
  have mem : ∀ {m} (w : (S : SSet.{u}).obj m), ∃ i, ∃ z : (Z i).obj m, (a i).app m z = w.1 := by
    rintro m ⟨w, hw⟩
    simpa [S] using hw
  choose ix z hz using @mem
  let g : (S : SSet.{u}) ⟶ E :=
    { app := fun m ↦ ↾fun w ↦ (f (ix w)).app m (z w)
      naturality := fun m m' φ ↦ ConcreteCategory.hom_ext _ _ fun w ↦ by
        refine Eq.trans ?_ (NatTrans.naturality_apply (f (ix w)) φ (z w))
        refine hc _ _ _ _ _ ?_
        rw [hz, NatTrans.naturality_apply (a (ix w)) φ, hz]
        rfl }
  have : Mono S.ι := inferInstance
  have := hp S.ι this
  have sq : CommSq g S.ι p v := ⟨by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hf (ix w)) m) (z w)).trans ?_
    exact congrArg (v.app m) (hz w)⟩
  refine ⟨sq.lift, fun i ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_,
    sq.fac_right⟩
  have hy : (a i).app m y ∈ S.obj m := by simpa [S] using ⟨i, y, rfl⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left m) ⟨_, hy⟩).trans ?_
  exact hc _ _ _ _ _ (hz ⟨_, hy⟩)

/-- The start and the end of an edge, as restrictions along constant maps. -/
theorem Edge.map_const {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    ∀ c : Fin 2, X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ c).op e.edge = ![x, y] c := by
  intro c
  match c with
  | 0 =>
    refine Eq.trans ?_ e.src_eq
    exact congrArg (fun k : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ X.map k.op e.edge) (by decide)
  | 1 =>
    refine Eq.trans ?_ e.tgt_eq
    exact congrArg (fun k : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ X.map k.op e.edge) (by decide)

/-- A trivial fibration lifts an edge of the base between given lifts of its ends. -/
theorem exists_edge_of_rlp (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) {x y : E _⦋0⦌}
    (b : Edge (p.app _ x) (p.app _ y)) : ∃ e : Edge x y, p.app _ e.edge = b.edge := by
  obtain ⟨l, hl, hl'⟩ := exists_lift_of_family hp
    (fun c : Fin 2 ↦ stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ c))
    (fun c ↦ yonedaEquiv.symm (![x, y] c)) (yonedaEquiv.symm b.edge)
    (fun c ↦ by
      refine yonedaEquiv.injective ?_
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_comp, yonedaEquiv_map]
      refine Eq.trans ?_ (yonedaEquiv_symm_app_objEquiv_symm _ _).symm
      rw [b.map_const]
      match c with
      | 0 => rfl
      | 1 => rfl)
    fun c c' m z z' h ↦ by
      obtain rfl : z = z' := stdSimplex.objEquiv.injective
        (SimplexCategory.isTerminalZero.hom_ext _ _)
      obtain rfl : c = c' := congrArg (fun t ↦ stdSimplex.asOrderHom t 0) h
      rfl
  have hv : ∀ c : Fin 2, E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ c).op (yonedaEquiv l) = ![x, y] c :=
    fun c ↦ yonedaEquiv.symm.injective (by
      rw [← yonedaEquiv_symm_naturality_left, Equiv.symm_apply_apply, hl])
  refine ⟨Edge.mk (yonedaEquiv l) ?_ ?_, ?_⟩
  · refine Eq.trans ?_ (hv 0)
    exact congrArg (fun k : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ E.map k.op (yonedaEquiv l)) (by decide)
  · refine Eq.trans ?_ (hv 1)
    exact congrArg (fun k : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ E.map k.op (yonedaEquiv l)) (by decide)
  · show p.app _ (yonedaEquiv l) = b.edge
    rw [← yonedaEquiv_comp, hl', Equiv.apply_symm_apply]

/-- Two equal simplices of different faces of a triangle are constant at a common vertex. -/
theorem constant_of_faces_eq :
    ∀ i j : Fin 3, i ≠ j → ∀ a b a' b' : Fin 2,
      (SimplexCategory.δ i).toOrderHom a = (SimplexCategory.δ j).toOrderHom b →
        (SimplexCategory.δ i).toOrderHom a' = (SimplexCategory.δ j).toOrderHom b' →
          a = a' ∧ b = b' := by
  decide

/-- A trivial fibration lifts a triangle of the base with given lifts of its sides. -/
theorem exists_compStruct_of_rlp (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    {x₀ x₁ x₂ : E _⦋0⦌} {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂} {e₀₂ : Edge x₀ x₂}
    (h : Edge.CompStruct (e₀₁.map p) (e₁₂.map p) (e₀₂.map p)) :
    Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂) := by
  let e : Fin 3 → E _⦋1⦌ := ![e₁₂.edge, e₀₂.edge, e₀₁.edge]
  have he : ∀ (i : Fin 3) (c : Fin 2), E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ c).op (e i) =
      ![x₀, x₁, x₂] ((SimplexCategory.δ i).toOrderHom c) := by
    intro i c
    fin_cases i <;> refine (Edge.map_const _ c).trans ?_ <;> fin_cases c <;> rfl
  have hσ : ∀ i, p.app _ (e i) = B.δ i h.simplex := by
    intro i
    fin_cases i
    · exact h.d₀.symm
    · exact h.d₁.symm
    · exact h.d₂.symm
  obtain ⟨l, hl, -⟩ := exists_lift_of_family hp (fun i : Fin 3 ↦ stdSimplex.δ.{u} i)
    (fun i ↦ yonedaEquiv.symm (e i)) (yonedaEquiv.symm h.simplex)
    (fun i ↦ by
      rw [yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, hσ])
    fun i j m z z' hz ↦ by
      obtain ⟨α, rfl⟩ := stdSimplex.objEquiv.symm.surjective z
      obtain ⟨β, rfl⟩ := stdSimplex.objEquiv.symm.surjective z'
      rw [yonedaEquiv_symm_app_objEquiv_symm, yonedaEquiv_symm_app_objEquiv_symm]
      have hz' : α ≫ SimplexCategory.δ i = β ≫ SimplexCategory.δ j :=
        congrArg stdSimplex.objEquiv hz
      by_cases hij : i = j
      · subst hij
        rw [(cancel_mono (SimplexCategory.δ i)).1 hz']
      have hk : ∀ k, (SimplexCategory.δ i).toOrderHom (α.toOrderHom k) =
          (SimplexCategory.δ j).toOrderHom (β.toOrderHom k) := fun k ↦
        congrArg (fun f : m.unop ⟶ ⦋2⦌ ↦ f.toOrderHom k) hz'
      let φ := SimplexCategory.const m.unop ⦋0⦌ 0
      have hα : α = φ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ (α.toOrderHom 0) :=
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦
          (constant_of_faces_eq i j hij _ _ _ _ (hk k) (hk 0)).1))
      have hβ : β = φ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ (β.toOrderHom 0) :=
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦
          (constant_of_faces_eq i j hij _ _ _ _ (hk k) (hk 0)).2))
      rw [hα, hβ, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, he, he, hk 0]
  have hδ : ∀ i, E.δ i (yonedaEquiv l) = e i := fun i ↦ by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hl i, Equiv.apply_symm_apply]
  exact ⟨Edge.CompStruct.mk (yonedaEquiv l) (hδ 2) (hδ 0) (hδ 1)⟩

/-- A trivial fibration reflects equivalence edges. -/
theorem isEquivalenceEdge_of_rlp (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    {x y : E _⦋0⦌} {e : Edge x y} (he : IsEquivalenceEdge_o (e.map p)) : IsEquivalenceEdge_o e := by
  obtain ⟨I⟩ := he
  obtain ⟨f, hf⟩ := exists_edge_of_rlp hp I.inv
  have hf' : f.map p = I.inv := Edge.ext hf
  obtain ⟨a⟩ := exists_compStruct_of_rlp hp (e₀₁ := e) (e₁₂ := f) (e₀₂ := Edge.id x) (by
    rw [hf', Edge.map_id]; exact I.homInvId)
  obtain ⟨b⟩ := exists_compStruct_of_rlp hp (e₀₁ := f) (e₁₂ := e) (e₀₂ := Edge.id y) (by
    rw [hf', Edge.map_id]; exact I.invHomId)
  exact ⟨⟨f, a, b⟩⟩

/-- A trivial fibration preserves and reflects initial vertices. -/
theorem isInitialVertex_map_iff_of_rlp (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    (x : E _⦋0⦌) : IsInitialVertex_o (p.app _ x) ↔ IsInitialVertex_o x := by
  constructor
  · intro h m φ hφ
    obtain ⟨σ, hσ⟩ := h m (φ ≫ p) (congrArg (p.app _) hφ)
    have : Mono (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι := inferInstance
    have := hp _ this
    have sq : CommSq φ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι p σ := ⟨hσ.symm⟩
    exact ⟨sq.lift, sq.fac_left⟩
  · intro h m φ hφ
    obtain ⟨l, hl, hl'⟩ := exists_lift_of_family hp
      (fun _ : Unit ↦ (yonedaEquiv.symm (boundaryVertexZero.{u} m) : Δ[0] ⟶ _))
      (fun _ ↦ yonedaEquiv.symm x) φ
      (fun _ ↦ by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hφ])
      fun _ _ _ z z' _ ↦ congrArg _
        (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
    have hl₀ : l.app _ (boundaryVertexZero m) = x := yonedaEquiv.symm.injective (by
      rw [← yonedaEquiv_symm_comp, hl ()])
    obtain ⟨σ, hσ⟩ := h m l hl₀
    exact ⟨σ ≫ p, by rw [reassoc_of% hσ, hl']⟩

variable {K S T : SSet.{u}} (F : K ⟶ S) {q : S ⟶ T}

/-- Postcomposing cocones with a trivial fibration is a trivial fibration. -/
theorem coconeSpace_o.rlp_map (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (coconeSpace_o.map F q) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {f t} sq ↦ ?_⟩
  let top (l : SimplexCategoryᵒᵖ) : (stdSimplex.obj l.unop : SSet.{u}).obj l :=
    stdSimplex.objEquiv.symm (𝟙 l.unop)
  let a : CoconeSimplex (F ≫ q) (op ⦋m⦌) := yonedaEquiv t
  let at₂ (l : SimplexCategoryᵒᵖ) (k : K.obj l) : (K ⊗ stdSimplex.obj l.unop : SSet.{u}).obj l :=
    (k, top l)
  let at₃ (l : SimplexCategoryᵒᵖ) (k : K.obj l) (r : (Δ[1] : SSet.{u}).obj l) :
      ((K ⊗ stdSimplex.obj l.unop) ⊗ Δ[1] : SSet.{u}).obj l := ((k, top l), r)
  let boundaryPiece (l : SimplexCategoryᵒᵖ) (k : K.obj l) (w : (∂Δ[m] : SSet.{u}).obj l)
      (r : (Δ[1] : SSet.{u}).obj l) :
      ((K ⊗ (∂Δ[m] : SSet.{u})) ⊗ Δ[1] : SSet.{u}).obj l := ((k, w), r)
  have hfw : ∀ {l} (w : (∂Δ[m] : SSet.{u}).obj l),
      CoconeSimplex.postcomp (f.app l w) q =
        (coconeSpace_o (F ≫ q)).map (stdSimplex.objEquiv w.1).op a := fun {l} w ↦ by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w l) w).trans ?_
    show t.app l w.1 = _
    rw [← yonedaEquiv_symm_app_objEquiv_symm]
    simp
  have : Mono (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι := inferInstance
  have := hq _ this
  have sqApex : CommSq (f ≫ coconeSpace_o.apex F) (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι q
      (yonedaEquiv.symm a.apex) := ⟨by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_
    refine (congrArg CoconeSimplex.apex (hfw w)).trans ?_
    show T.map (stdSimplex.objEquiv w.1).op a.apex = (yonedaEquiv.symm a.apex).app l w.1
    rw [← yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]⟩
  let h : (K ⊗ (∂Δ[m] : SSet.{u})) ⊗ Δ[1] ⟶ S :=
    { app := fun l ↦ ↾fun z ↦ (f.app l z.1.2).hom.app l (at₃ l z.1.1 z.2)
      naturality := fun l l' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        have e : f.app l' ((∂Δ[m] : SSet.{u}).map g z.1.2) =
            (coconeSpace_o F).map g (f.app l z.1.2) := NatTrans.naturality_apply f g _
        refine (congrArg (fun s : CoconeSimplex F l' ↦
          s.hom.app l' (at₃ l' (K.map g z.1.1) ((Δ[1] : SSet.{u}).map g z.2))) e).trans ?_
        refine Eq.trans ?_ (NatTrans.naturality_apply (f.app l z.1.2).hom g (at₃ l z.1.1 z.2))
        refine congrArg ((f.app l z.1.2).hom.app l') (Prod.ext (Prod.ext rfl ?_) rfl)
        exact stdSimplex.objEquiv.injective ((Category.id_comp g.unop).trans
          (Category.comp_id g.unop).symm) }
  obtain ⟨L, hL, hLq⟩ := exists_lift_of_family hq
    (ι := Option Bool)
    (Z := fun
      | none => (K ⊗ (∂Δ[m] : SSet.{u})) ⊗ Δ[1]
      | some _ => K ⊗ Δ[m])
    (fun
      | none => (K ◁ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι) ▷ Δ[1]
      | some false => ι₀
      | some true => ι₁)
    (fun
      | none => h
      | some false => fst _ _ ≫ F
      | some true => snd _ _ ≫ sqApex.lift)
    a.hom
    (fun
      | none => by
        refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨k, w⟩, s⟩ ↦ ?_
        refine (congrArg (fun b : CoconeSimplex (F ≫ q) l ↦ b.hom.app l (at₃ l k s))
          (hfw w)).trans ?_
        refine congrArg (a.hom.app l) (Prod.ext (Prod.ext rfl ?_) rfl)
        exact stdSimplex.objEquiv.injective (Category.id_comp (stdSimplex.objEquiv w.1))
      | some false => by
        show (fst _ _ ≫ F) ≫ q = ι₀ ≫ a.hom
        rw [Category.assoc, a.hom_zero]
      | some true => by
        show (snd _ _ ≫ sqApex.lift) ≫ q = ι₁ ≫ a.hom
        rw [Category.assoc, sqApex.fac_right, a.hom_one])
    (by
      have h₀ : ∀ l (z : ((K ⊗ (∂Δ[m] : SSet.{u})) ⊗ Δ[1] : SSet.{u}).obj l)
          (z' : (K ⊗ Δ[m] : SSet.{u}).obj l),
          ((K ◁ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι) ▷ Δ[1]).app l z = ι₀.app l z' →
            h.app l z = (fst _ _ ≫ F).app l z' := by
        rintro l ⟨⟨k, w⟩, s⟩ z' hz
        obtain rfl : s = ((ι₀ (X := K ⊗ stdSimplex.obj l.unop)).app l (at₂ l k)).2 :=
          (congrArg Prod.snd hz :)
        obtain rfl : k = z'.1 := congrArg (fun r ↦ r.1.1) hz
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (f.app l w).hom_zero l) (at₂ l z'.1)
      have h₁ : ∀ l (z : ((K ⊗ (∂Δ[m] : SSet.{u})) ⊗ Δ[1] : SSet.{u}).obj l)
          (z' : (K ⊗ Δ[m] : SSet.{u}).obj l),
          ((K ◁ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι) ▷ Δ[1]).app l z = ι₁.app l z' →
            h.app l z = (snd _ _ ≫ sqApex.lift).app l z' := by
        rintro l ⟨⟨k, w⟩, s⟩ z' hz
        obtain rfl : s = ((ι₁ (X := K ⊗ stdSimplex.obj l.unop)).app l (at₂ l k)).2 :=
          (congrArg Prod.snd hz :)
        obtain rfl : k = z'.1 := congrArg (fun r ↦ r.1.1) hz
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (f.app l w).hom_one l)
          (at₂ l z'.1)).trans ?_
        show (yonedaEquiv.symm (f.app l w).apex).app l (top l) = sqApex.lift.app l z'.2
        have hw : w.1 = z'.2 := congrArg (fun r ↦ r.1.2) hz
        rw [← hw]
        refine Eq.trans ?_ (ConcreteCategory.congr_hom
          (NatTrans.congr_app sqApex.fac_left l) w).symm
        rw [yonedaEquiv_symm_app_objEquiv_symm, op_id, Functor.map_id_apply]
        rfl
      have ne : ∀ l (z z' : (K ⊗ Δ[m] : SSet.{u}).obj l), ι₀.app l z ≠ ι₁.app l z' :=
        fun l z z' hz ↦ by
          have h01 : (0 : Fin 2) = 1 :=
            congrArg (fun r : ((K ⊗ Δ[m]) ⊗ Δ[1] : SSet.{u}).obj l ↦
              stdSimplex.asOrderHom r.2 0) hz
          exact absurd h01 (by decide)
      rintro (_ | ⟨(_ | _)⟩) (_ | ⟨(_ | _)⟩) l z z' hz
      · exact congrArg (h.app l) (Prod.ext
          (Prod.ext (congrArg (fun r ↦ r.1.1) hz) (Subtype.ext (congrArg (fun r ↦ r.1.2) hz)))
          (congrArg Prod.snd hz :))
      · exact h₀ l z z' hz
      · exact h₁ l z z' hz
      · exact (h₀ l z' z hz.symm).symm
      · exact congrArg _ (congrArg Prod.fst hz)
      · exact absurd hz (ne l z z')
      · exact (h₁ l z' z hz.symm).symm
      · exact absurd hz.symm (ne l z' z)
      · exact congrArg _ (congrArg Prod.fst hz))
  let s : CoconeSimplex F (op ⦋m⦌) :=
    ⟨yonedaEquiv sqApex.lift, L, hL (some false), by
      rw [Equiv.symm_apply_apply]; exact hL (some true)⟩
  refine ⟨⟨⟨yonedaEquiv.symm (show (coconeSpace_o F) _⦋m⦌ from s), ?_, ?_⟩⟩⟩
  · refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_
    show (yonedaEquiv.symm (show (coconeSpace_o F) _⦋m⦌ from s)).app l w.1 = _
    rw [← Equiv.symm_apply_apply stdSimplex.objEquiv w.1, yonedaEquiv_symm_app_objEquiv_symm]
    refine CoconeSimplex.ext ?_ ?_
    · show S.map _ (yonedaEquiv sqApex.lift) = _
      rw [← yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app sqApex.fac_left l) w
    · refine SSet.hom_ext fun l' ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨k, y⟩, r⟩ ↦ ?_
      let g : l ⟶ l' := (stdSimplex.objEquiv y).op
      have e : f.app l' ((∂Δ[m] : SSet.{u}).map g w) =
          (coconeSpace_o F).map g (f.app l w) := NatTrans.naturality_apply f g w
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hL none) l')
        (boundaryPiece l' k ((∂Δ[m] : SSet.{u}).map g w) r) :).trans ?_
      refine (congrArg (fun b : CoconeSimplex F l' ↦ b.hom.app l' (at₃ l' k r)) e).trans ?_
      refine congrArg ((f.app l w).hom.app l') (Prod.ext (Prod.ext rfl ?_) rfl)
      exact stdSimplex.objEquiv.injective (Category.id_comp (stdSimplex.objEquiv y))
  · refine yonedaEquiv.injective ((yonedaEquiv_comp _ _).trans ?_)
    rw [Equiv.apply_symm_apply]
    refine CoconeSimplex.ext ?_ hLq
    show q.app _ (yonedaEquiv sqApex.lift) = a.apex
    rw [← yonedaEquiv_comp, sqApex.fac_right, Equiv.apply_symm_apply]

/-- A trivial fibration preserves and reflects colimit cocones. -/
theorem isColimitCocone_map_iff_of_rlp (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q)
    (η : (coconeSpace_o F) _⦋0⦌) :
    IsColimitCocone_o ((coconeSpace_o.map F q).app _ η) ↔ IsColimitCocone_o η :=
  isInitialVertex_map_iff_of_rlp (coconeSpace_o.rlp_map F hq) η

end SSet
