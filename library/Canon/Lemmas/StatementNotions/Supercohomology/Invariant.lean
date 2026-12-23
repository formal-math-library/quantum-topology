import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.StatementNotions.Supercohomology.FreeSpace
import Canon.Lemmas.StatementNotions.Supercohomology.GroupClass
import Canon.Lemmas.StatementNotions.Supercohomology.Monotone
import Canon.Lemmas.StatementNotions.Supercohomology.PointClass

/-!
# Supercohomology classes of a group as invariant cocycles

Every map of superspaces from the classifying space of a group `(G, ε)` to the superspace of
supercohomology is homotopic to the map of an invariant cocycle on `G`.  If `ε` is not the unit, two
invariant cocycles have the same class exactly when an invariant cocycle on `G × {0, 1}` joins them.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat

namespace StatementNotions

open Supercocycle Supersimplex

variable {G : Type} [Group G]

/-- The simplex of the classifying space of a group given by elements at the vertices. -/
def groupSimplex {n : ℕ} (v : Fin (n + 1) → G) : ComposableArrows (SingleObj G) n where
  obj _ := SingleObj.star G
  map {i j} _ := (v j * (v i)⁻¹ : G)
  map_id i := mul_inv_cancel (v i)
  map_comp {i j k} _ _ := (mul_assoc _ _ _).symm.trans (congrArg (· * (v i)⁻¹)
    (inv_mul_cancel_right (v k) (v j))) |>.symm

theorem groupSimplex_eq {n : ℕ} {v : Fin (n + 1) → G} {σ : ComposableArrows (SingleObj G) n}
    (h : ∀ i j (f : i ⟶ j), @id G (σ.map f) = v j * (v i)⁻¹) : groupSimplex v = σ := by
  refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := PUnit) _ _) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (h i j f).symm

variable {θ : IdInvolution (SingleObj G)} {ε : G} (hθ : θ.app (SingleObj.star G) = ε)

theorem groupSimplex_vertexElement {n : ℕ} (σ : θ.superspace.X _⦋n⦌) :
    groupSimplex (vertexElement σ) = σ := by
  refine groupSimplex_eq fun i j f => ?_
  have h : σ.map (homOfLE (Fin.zero_le j)) = σ.map (homOfLE (Fin.zero_le i)) ≫ σ.map f := by
    rw [← σ.map_comp]
    rfl
  exact eq_mul_inv_of_mul_eq h.symm

theorem groupSimplex_mul {n : ℕ} (v : Fin (n + 1) → G) (g : G) :
    groupSimplex (fun i => v i * g) = groupSimplex v :=
  groupSimplex_eq fun i j _ => show v j * (v i)⁻¹ = v j * g * (v i * g)⁻¹ by group

/-- The values of an equivariant map as cocycles of sequences of elements. -/
def mapFamily (f : θ.superspace ⟶ supercohomologySpace) : MonotoneFamily G where
  val {n} v := f.hom.app (op ⦋n⦌) (groupSimplex v)
  val_comp {m n} v φ hφ :=
    NatTrans.naturality_apply f.hom (SimplexCategory.mkHom ⟨φ, hφ⟩ : ⦋m⦌ ⟶ ⦋n⦌).op (groupSimplex v)

include hθ in
theorem involution_comm (g : G) : ε * g = g * ε := by
  have h := θ.naturality (X := SingleObj.star G) (Y := SingleObj.star G) g
  rw [hθ] at h
  exact h

include hθ in
theorem involution_mul_self : ε * ε = 1 := by
  have h := θ.square (SingleObj.star G)
  rw [hθ] at h
  exact h

include hθ in
/-- Fermion parity multiplies the elements at the vertices. -/
theorem smulApp_groupSimplex {n : ℕ} (p : Fin (n + 1) → ZMod 2) (v : Fin (n + 1) → G) :
    smulApp BZTwo.X θ.superspace.X (word p) (groupSimplex v) =
      groupSimplex fun i => (if p i = 0 then 1 else ε) * v i := by
  refine (groupSimplex_eq fun i j f => ?_).symm
  have h (w : Parity.{0}) : @id G (θ.pow w (SingleObj.star G)) =
      if w.down.toAdd = 0 then 1 else ε := by
    unfold IdInvolution.pow
    exact if_congr ⟨fun h => h ▸ rfl, fun h => ULift.ext _ _ h⟩ rfl hθ
  refine (congrArg (fun g : G => g * (v j * (v i)⁻¹)) (h _)).trans ?_
  change (if p j - p i = 0 then 1 else ε) * _ = _
  have h1 : ε⁻¹ = ε := inv_eq_of_mul_eq_one_left (involution_mul_self hθ)
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h2 (p i) with hi | hi <;> rcases h2 (p j) with hj | hj <;> rw [hi, hj]
  · simp
  · simp [mul_assoc]
  · simp [h1, ← mul_assoc, involution_comm hθ]
  · have h3 := involution_comm hθ (v j * (v i)⁻¹)
    rw [sub_self, if_pos rfl, if_neg one_ne_zero, one_mul, mul_inv_rev, h1, ← mul_assoc,
      mul_assoc ε, h3, mul_assoc, involution_mul_self hθ, mul_one]

include hθ in
theorem mapFamily_parity (f : θ.superspace ⟶ supercohomologySpace) {n : ℕ}
    (p : Fin (n + 1) → ZMod 2) (v : Fin (n + 1) → G) :
    (mapFamily f).val (fun i => (if p i = 0 then 1 else ε) * v i) =
      translate p ((mapFamily f).val v) := by
  refine (congrArg (f.hom.app (op ⦋n⦌)) (smulApp_groupSimplex hθ p v).symm).trans ?_
  refine ((isModHom_iff_smulApp _ _ _ _).1 f.isModHom (op ⦋n⦌) (word p) (groupSimplex v)).trans ?_
  have h (u v w : ZMod 2) : u - w + (v - w) = u + v := by
    revert u v w
    decide
  refine Supersimplex.ext (funext fun i => funext fun j => ?_) rfl rfl rfl
  exact congrArg ((f.hom.app (op ⦋n⦌) (groupSimplex v)).parity i j + ·) (h (p i) (p j) (p 0))

/-- The invariant cocycle of an equivariant map. -/
def mapCocycle (f : θ.superspace ⟶ supercohomologySpace) : Supersimplex G := (mapFamily f).cocycle

theorem pullback_mul_mapCocycle (f : θ.superspace ⟶ supercohomologySpace) (g : G) :
    pullback (· * g) (mapCocycle f) = mapCocycle f :=
  ((mapFamily f).cocycle_comap _).symm.trans (MonotoneFamily.cocycle_congr fun v =>
    congrArg (f.hom.app _) (groupSimplex_mul v g))

include hθ in
theorem pullback_parity_mapCocycle (f : θ.superspace ⟶ supercohomologySpace) {κ : Type}
    (v : κ → G) (p : κ → ZMod 2) :
    pullback (fun i => (if p i = 0 then 1 else ε) * v i) (mapCocycle f) =
      translate p (pullback v (mapCocycle f)) := by
  refine ((mapFamily f).cocycle_comap _).symm.trans (Eq.trans ?_
    (congrArg (translate p) ((mapFamily f).cocycle_comap v)))
  exact MonotoneFamily.cocycle_translate fun w => mapFamily_parity hθ f (p ∘ w) (v ∘ w)

/-- **Every equivariant map is homotopic to the map of its invariant cocycle.** -/
theorem mk_groupClass_mapCocycle [SSet.KanComplex supercohomologySpace.X]
    (f : θ.superspace ⟶ supercohomologySpace) :
    SSet.π₀.mk (Superspace.toMapSpace f) = SSet.π₀.mk (Superspace.toMapSpace (groupClass hθ
      (mapCocycle f) (pullback_mul_mapCocycle f) (pullback_parity_mapCocycle hθ f))) := by
  let R := mapFamily f
  have h0 {n : ℕ} (v : Fin (n + 1) → G) (g : G) (w : Fin (n + 1) → Fin 2) :
      R.homotopy (fun i => v i * g) w = R.homotopy v w :=
    (R.homotopy_translate (p := fun _ => 0) (fun a => (congrArg (f.hom.app _)
      (groupSimplex_mul (v ∘ a) g)).trans (translate_zero _).symm) w).trans (translate_zero _)
  let e : (Superspace.mapSpace θ.superspace supercohomologySpace) _⦋1⦌ :=
    ⟨{ app := fun c b => ↾fun p => R.homotopy (vertexElement p.2) b.unop.toOrderHom
       naturality := fun {c d} φ b => by
        ext p
        refine Eq.trans ?_ (R.homotopy_comp (vertexElement p.2) b.unop.toOrderHom
          (φ.unop.toOrderHom.monotone))
        refine (congrArg (R.homotopy · _) (funext (vertexElement_map φ p.2))).trans (h0 _ _ _) },
      fun c b z p => by
        refine (congrArg (R.homotopy · b.unop.toOrderHom)
          (funext (vertexElement_smul hθ z p.2))).trans ?_
        exact R.homotopy_translate (v := vertexElement p.2)
          (v' := fun i => (if potential z i = 0 then 1 else ε) * vertexElement p.2 i)
          (p := potential z) (fun a => mapFamily_parity hθ f (potential z ∘ a)
          (vertexElement p.2 ∘ a)) b.unop.toOrderHom⟩
  refine SSet.π₀.sound ⟨e, ?_, ?_⟩
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine Eq.trans ?_ ((R.homotopy_zero (vertexElement p.2)).trans
      (congrArg (f.hom.app c) (groupSimplex_vertexElement p.2)))
    exact congrArg (R.homotopy (vertexElement p.2)) (funext fun i =>
      congrArg (Fin.succAbove (1 : Fin 2)) (Subsingleton.elim (α := Fin 1) _ 0))
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine Eq.trans ?_ (R.homotopy_one (vertexElement p.2))
    exact congrArg (R.homotopy (vertexElement p.2)) (funext fun i =>
      congrArg (Fin.succAbove (0 : Fin 2)) (Subsingleton.elim (α := Fin 1) _ 0))

/-- The cocycle of the map of an invariant cocycle is the given one. -/
theorem mapCocycle_groupClass (x : Supersimplex G) (hx : ∀ g, pullback (· * g) x = x)
    (hx' : ∀ {κ : Type} (v : κ → G) (p : κ → ZMod 2),
      pullback (fun i => (if p i = 0 then 1 else ε) * v i) x = translate p (pullback v x)) :
    mapCocycle (groupClass hθ x hx hx') = x :=
  (MonotoneFamily.cocycle_congr (R' := .ofCocycle x) fun v =>
    congrArg (pullback v) (hx (v 0)⁻¹)).trans (MonotoneFamily.cocycle_ofCocycle x)

/-- A cocycle on `G × {0, 1}` that is invariant in the same sense joins two cocycles on `G`. -/
structure IsHomotopy (ε : G) (X : Supersimplex (G × Fin 2)) (x y : Supersimplex G) : Prop where
  /-- Right translations preserve the cocycle. -/
  pullback_mul (g : G) : pullback (fun v => (v.1 * g, v.2)) X = X
  /-- Multiplication of vertices by `ε` changes the cocycle by fermion parity. -/
  pullback_parity {κ : Type} (v : κ → G × Fin 2) (p : κ → ZMod 2) :
    pullback (fun i => ((if p i = 0 then 1 else ε) * (v i).1, (v i).2)) X =
      translate p (pullback v X)
  /-- The first end. -/
  pullback_zero : pullback (fun g => (g, 0)) X = x
  /-- The second end. -/
  pullback_one : pullback (fun g => (g, 1)) X = y

/-- The cocycles of an equivariant homotopy. -/
def edgeFamily
    (a : (equivariantHom BZTwo.{0}.X θ.superspace.X supercohomologySpace.X).toSSet _⦋1⦌) :
    EdgeFamily G where
  val {n} v b := a.1.app (op ⦋n⦌) (SimplexCategory.mkHom b : ⦋n⦌ ⟶ ⦋1⦌).op (groupSimplex v)
  val_comp {m n} v b φ := ihom_app_map a.1 (SimplexCategory.mkHom b : ⦋n⦌ ⟶ ⦋1⦌).op
    (SimplexCategory.mkHom φ : ⦋m⦌ ⟶ ⦋n⦌).op (groupSimplex v)

theorem pullback_mul_edgeFamily
    (a : (equivariantHom BZTwo.{0}.X θ.superspace.X supercohomologySpace.X).toSSet _⦋1⦌) (g : G) :
    pullback (fun v => (v.1 * g, v.2)) (edgeFamily a).cocycle = (edgeFamily a).cocycle :=
  ((edgeFamily a).family.cocycle_comap _).symm.trans (MonotoneFamily.cocycle_congr fun {n} v =>
    congrArg (fun σ => pullback (MonotoneFamily.place (fun i => (v i).2) id)
      (a.1.app _ (SimplexCategory.mkHom (EdgeFamily.half n) : ⦋n + 1 + n⦌ ⟶ ⦋1⦌).op σ))
      (groupSimplex_mul (MonotoneFamily.extend (fun i => (v i).1) id) g))

include hθ in
theorem edgeFamily_parity
    (a : (equivariantHom BZTwo.{0}.X θ.superspace.X supercohomologySpace.X).toSSet _⦋1⦌) {n : ℕ}
    (p : Fin (n + 1) → ZMod 2) (v : Fin (n + 1) → G) (b : Fin (n + 1) →o Fin 2) :
    (edgeFamily a).val (fun i => (if p i = 0 then 1 else ε) * v i) b =
      translate p ((edgeFamily a).val v b) := by
  refine (congrArg (a.1.app (op ⦋n⦌) _) (smulApp_groupSimplex hθ p v).symm).trans ?_
  refine (a.2 (op ⦋n⦌) _ (word p) (groupSimplex v)).trans ?_
  have h (u v w : ZMod 2) : u - w + (v - w) = u + v := by
    revert u v w
    decide
  refine Supersimplex.ext (funext fun i => funext fun j => ?_) rfl rfl rfl
  exact congrArg (((edgeFamily a).val v b).parity i j + ·) (h (p i) (p j) (p 0))

include hθ in
theorem pullback_parity_edgeFamily
    (a : (equivariantHom BZTwo.{0}.X θ.superspace.X supercohomologySpace.X).toSSet _⦋1⦌) {κ : Type}
    (v : κ → G × Fin 2) (p : κ → ZMod 2) :
    pullback (fun i => ((if p i = 0 then 1 else ε) * (v i).1, (v i).2)) (edgeFamily a).cocycle =
      translate p (pullback v (edgeFamily a).cocycle) := by
  refine ((edgeFamily a).family.cocycle_comap _).symm.trans (Eq.trans ?_
    (congrArg (translate p) ((edgeFamily a).family.cocycle_comap v)))
  refine MonotoneFamily.cocycle_translate fun {n} w => ?_
  have h := edgeFamily_parity hθ a (MonotoneFamily.extend (p ∘ w) id)
    (MonotoneFamily.extend (fun i => (v (w i)).1) id) (EdgeFamily.half n)
  refine (congrArg (pullback (MonotoneFamily.place (fun i => (v (w i)).2) id)) h).trans ?_
  refine congrArg (fun q => translate q (pullback (MonotoneFamily.place (fun i => (v (w i)).2) id)
    ((edgeFamily a).val (MonotoneFamily.extend (fun i => (v (w i)).1) id) (EdgeFamily.half n))))
    (funext fun i => ?_)
  unfold MonotoneFamily.place
  split_ifs
  exacts [MonotoneFamily.extend_left (p ∘ w) id i, MonotoneFamily.extend_right (p ∘ w) id i]

theorem cocycle_atEnd (f : θ.superspace ⟶ supercohomologySpace) (j : Fin 2)
    {a : (equivariantHom BZTwo.{0}.X θ.superspace.X supercohomologySpace.X).toSSet _⦋1⦌}
    (h : (equivariantHom BZTwo.{0}.X θ.superspace.X supercohomologySpace.X).toSSet.δ j.rev a =
      CobordismLow.equivariantVertex f.hom) :
    ((edgeFamily a).atEnd j).cocycle = mapCocycle f := by
  refine MonotoneFamily.cocycle_congr fun {n} v => ?_
  have h1 : (SimplexCategory.mkHom (OrderHom.const _ j) : ⦋n⦌ ⟶ ⦋1⦌) =
      ⦋n⦌.const ⦋0⦌ 0 ≫ SimplexCategory.δ j.rev := hom_eq fun i => by
    have h : ∀ j k : Fin 2, k = j.rev → j = k.succAbove (0 : Fin 1) := by decide
    exact h j _ rfl
  have h2 := congrArg (fun b => b.1.app (op ⦋n⦌) (⦋n⦌.const ⦋0⦌ 0).op (groupSimplex v)) h
  refine Eq.trans ?_ h2
  exact congrArg (fun b => a.1.app (op ⦋n⦌) b.op (groupSimplex v)) h1

/-- A string of elements of `ℤ/2` is determined by its values at the vertices. -/
theorem word_potential {n : ℕ} (z : BZTwo.{0}.X _⦋n⦌) : word (potential z) = z := by
  refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := PUnit) _ _) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h : z.map (homOfLE (Fin.zero_le j)) = z.map (homOfLE (Fin.zero_le i)) ≫ z.map f := by
    rw [← z.map_comp]
    rfl
  exact ULift.ext _ _ (sub_eq_of_eq_add (congrArg (fun w : Parity.{0} => w.down.toAdd) h))

include hθ in
/-- Fermion parity acts freely if `ε` is not the unit. -/
theorem smulApp_injective (hε : ε ≠ 1) (c : SimplexCategoryᵒᵖ) (σ : θ.superspace.X.obj c) :
    Function.Injective fun z : BZTwo.{0}.X.obj c => smulApp BZTwo.X θ.superspace.X z σ := by
  intro z w h
  refine (word_potential z).symm.trans (Eq.trans (congrArg word (funext fun i => ?_))
    (word_potential w))
  have h1 := mul_right_cancel ((vertexElement_smul hθ z σ i).symm.trans
    ((congrArg (vertexElement (θ := θ) · i) h).trans (vertexElement_smul hθ w σ i)))
  have h2 : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
  refine h2 _ _ ?_
  split_ifs at h1 with h3 h4 h4
  exacts [iff_of_true h3 h4, (hε h1.symm).elim, (hε h1).elim, iff_of_false h3 h4]

include hθ in
/-- If `ε` is not the unit, the cocycles of equivariant maps in one class are joined by an invariant
cocycle. -/
theorem exists_isHomotopy [SSet.KanComplex supercohomologySpace.X] (hε : ε ≠ 1)
    {f g : θ.superspace ⟶ supercohomologySpace}
    (h : SSet.π₀.mk (Superspace.toMapSpace f) = SSet.π₀.mk (Superspace.toMapSpace g)) :
    ∃ X, IsHomotopy ε X (mapCocycle f) (mapCocycle g) := by
  have hfree := smulApp_injective hθ hε
  have := CobordismLurie.Equivariant.kanComplex_equivariantHom (Y := supercohomologySpace.X) hfree
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _
    ((CobordismLurie.Equivariant.isWeakEquivalence_precomp_snd_universalSpace
    (Y := supercohomologySpace.X) hfree).bijective_mapπ₀.1
    (a₁ := SSet.π₀.mk (CobordismLow.equivariantVertex f.hom))
    (a₂ := SSet.π₀.mk (CobordismLow.equivariantVertex g.hom)) h)
  refine ⟨(edgeFamily e.edge).cocycle, pullback_mul_edgeFamily _, pullback_parity_edgeFamily hθ _,
    ?_, ?_⟩
  · exact ((edgeFamily e.edge).pullback_cocycle 0).trans (cocycle_atEnd f 0 e.src_eq)
  · exact ((edgeFamily e.edge).pullback_cocycle 1).trans (cocycle_atEnd g 1 e.tgt_eq)

/-- Invariant cocycles that are joined by an invariant cocycle have the same class. -/
theorem IsHomotopy.mk_groupClass_eq [SSet.KanComplex supercohomologySpace.X]
    {X : Supersimplex (G × Fin 2)} {x y : Supersimplex G} (h : IsHomotopy ε X x y)
    (hx : ∀ g, pullback (· * g) x = x) (hx' : ∀ {κ : Type} (v : κ → G) (p : κ → ZMod 2),
      pullback (fun i => (if p i = 0 then 1 else ε) * v i) x = translate p (pullback v x))
    (hy : ∀ g, pullback (· * g) y = y) (hy' : ∀ {κ : Type} (v : κ → G) (p : κ → ZMod 2),
      pullback (fun i => (if p i = 0 then 1 else ε) * v i) y = translate p (pullback v y)) :
    SSet.π₀.mk (Superspace.toMapSpace (groupClass hθ x hx hx')) =
      SSet.π₀.mk (Superspace.toMapSpace (groupClass hθ y hy hy')) := by
  let e : (Superspace.mapSpace θ.superspace supercohomologySpace) _⦋1⦌ :=
    ⟨{ app := fun c b => ↾fun p =>
         pullback (fun i => (vertexElement p.2 i, b.unop.toOrderHom i)) X
       naturality := fun {c d} φ b => by
        ext p
        refine Eq.trans ?_ (congrArg (pullback fun i => (vertexElement p.2 (φ.unop.toOrderHom i),
          b.unop.toOrderHom (φ.unop.toOrderHom i)))
            (h.pullback_mul (vertexElement p.2 (φ.unop.toOrderHom 0))⁻¹))
        exact congrArg (fun v => pullback (fun i => (v i,
          b.unop.toOrderHom (φ.unop.toOrderHom i))) X) (funext (vertexElement_map φ p.2)) },
      fun c b z p => by
        refine Eq.trans ?_ (h.pullback_parity (fun i => (vertexElement p.2 i, b.unop.toOrderHom i))
          (potential z))
        exact congrArg (fun v => pullback (fun i => (v i, b.unop.toOrderHom i)) X)
          (funext (vertexElement_smul hθ z p.2))⟩
  refine SSet.π₀.sound ⟨e, ?_, ?_⟩
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine Eq.trans ?_ (congrArg (pullback (vertexElement p.2)) h.pullback_zero)
    exact congrArg (fun v => pullback (fun i => (vertexElement p.2 i, v i)) X) (funext fun i =>
      congrArg (Fin.succAbove (1 : Fin 2)) (Subsingleton.elim (α := Fin 1) _ 0))
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine Eq.trans ?_ (congrArg (pullback (vertexElement p.2)) h.pullback_one)
    exact congrArg (fun v => pullback (fun i => (vertexElement p.2 i, v i)) X) (funext fun i =>
      congrArg (Fin.succAbove (0 : Fin 2)) (Subsingleton.elim (α := Fin 1) _ 0))

end StatementNotions
