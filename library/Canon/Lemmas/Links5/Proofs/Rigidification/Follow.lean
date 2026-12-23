/-
Families of maps over chains of arrows, as coherent families over sequences of morphisms.
-/
import Canon.Lemmas.Links5.Proofs.Rigidification.Coordinates

/-!
# Families over chains of arrows as coherent families over sequences of morphisms

In the proofs, a coherent functor acts by maps for chains of arrows. They give maps for sequences of
morphisms, and a homotopy coherent diagram.

## Main definitions

* `Links5.Rigidification.ElementFamily`: families of maps over chains of arrows.
* `Links5.Rigidification.ElementFamily.toChainFamily`: their maps for sequences of morphisms.
* `Links5.Rigidification.diagram`: the homotopy coherent diagram of a coherent functor.

## Main results

* `Links5.Rigidification.ElementFamily.IsCompatible.isCoherent`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial CobordismGeneral.CoherentLimits Published5

namespace Links5.Rigidification

universe w w'

variable {q : SimplexCategoryᵒᵖ}

variable {P : Type} [SmallCategory P] {I : Type w} [Category.{w'} I] (D : CoherentFunctor P I)
  (d : I) (W : P ⥤ Type) (A : SSet.{0})

/-- A family of maps out of the chains of paths to the last vertex, one for every chain of arrows
and every element of `W` at its first vertex. -/
abbrev ElementFamily : Type :=
  ∀ ⦃n : ℕ⦄ (c : ComposableArrows P n), W.obj c.left →
    (chains (ConePaths (Fin.last n)) ⊗ A ⟶ (D.obj c.right).obj d)

variable {D d W A}

/-- On a path through a monotone map, the family is the action after the value on the restricted
chain. -/
def ElementFamily.IsCompatible (Φ : ElementFamily D d W A) : Prop :=
  ∀ ⦃m' m : ℕ⦄ (θ : Fin (m' + 1) →o Fin (m + 1)) (c : ComposableArrows P m) (w : W.obj c.left)
    ⦃q : SimplexCategoryᵒᵖ⦄ (x : Fin (q.unop.len + 1) →o ConePaths (Fin.last m'))
    (p : Fin (q.unop.len + 1) →o Paths (θ (Fin.last m')) (Fin.last m)) (a : A.obj q),
    (Φ c w).app q (coneCompChain (coneMapChain θ x) p, a) =
      (D.act c (θ (Fin.last m')) (Fin.last m) d).app q
        (p, (Φ (θ.monotone.functor ⋙ c) (W.map (c.map (homOfLE (Fin.zero_le (θ 0)))) w)).app q
          (x, a))

/-- The value of a family at the sequence `p` followed by the chain `c`, where the first vertex of
`c` takes the place of the end of `p`. -/
def follow (Φ : ElementFamily D d W A) {x : P} (w : W.obj x) (t : ℕ → (Δ[1] : SSet.{0}).obj q)
    (a : A.obj q) : ∀ {y : P} (_ : Quiver.Path x y) {n : ℕ} (c : ComposableArrows P n)
      (_ : y ⟶ c.left), ((D.obj c.right).obj d).obj q
  | _, .nil, n, c, g => (Φ c (W.map g w)).app q (stops n t, a)
  | _, .cons p f, _, c, g => follow Φ w t a p (c.precomp (f ≫ g)) (𝟙 _)

/-- The morphism of a chain with a new first arrow out of the new first vertex. -/
theorem precomp_map_zero {m : ℕ} (c : ComposableArrows P m) {x : P} (f : x ⟶ c.left)
    (i : Fin (m + 1)) :
    (c.precomp f).map (homOfLE (Fin.zero_le i.succ)) = f ≫ c.map (homOfLE (Fin.zero_le i)) :=
  (c.precomp f).map_comp (X := 0) (Y := 1) (Z := i.succ) (homOfLE (Fin.zero_le _))
    (homOfLE (Fin.succ_le_succ_iff.2 (Fin.zero_le i)))

/-- An extended monotone map restricts chains with a new first arrow. -/
theorem extendHom_comp_precomp {m' m : ℕ} (θ : Fin (m' + 1) →o Fin (m + 1))
    (c : ComposableArrows P m) {x : P} (f : x ⟶ c.left) :
    (extendHom θ).monotone.functor ⋙ c.precomp f =
      ComposableArrows.precomp (θ.monotone.functor ⋙ c)
        (f ≫ c.map (homOfLE (Fin.zero_le (θ 0)))) := by
  refine ComposableArrows.ext_succ rfl rfl ((precomp_map_zero c f (θ 0)).trans ?_)
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The values at equal chains agree. -/
theorem follow_congr {Φ : ElementFamily D d W A} {x : P} {w : W.obj x}
    {t : ℕ → (Δ[1] : SSet.{0}).obj q} {a : A.obj q} {y : P} {p : Quiver.Path x y} {n : ℕ}
    {c c' : ComposableArrows P n} (h : c = c') {g : y ⟶ c.left} {g' : y ⟶ c'.left}
    (hg : HEq g g') : HEq (follow Φ w t a p c g) (follow Φ w t a p c' g') := by
  subst h
  rw [eq_of_heq hg]

/-- On a sequence followed by a path through a monotone map, the value of a compatible family is the
action after the value at the sequence followed by the restricted chain. -/
theorem follow_eq {Φ : ElementFamily D d W A} (hΦ : Φ.IsCompatible) {x : P} (w : W.obj x)
    {t t' : ℕ → (Δ[1] : SSet.{0}).obj q} (a : A.obj q) {y : P} (p : Quiver.Path x y) {m' m : ℕ}
    (θ : Fin (m' + 1) →o Fin (m + 1)) (c : ComposableArrows P m) (g : y ⟶ c.left)
    (T : Fin (q.unop.len + 1) →o Paths (θ (Fin.last m')) (Fin.last m))
    (ht : ∀ i < p.length, t i = t' i)
    (hT : stops m (fun i => t (p.length + i)) =
      coneCompChain (coneMapChain θ (stops m' fun i => t' (p.length + i))) T) :
    follow Φ w t a p c g =
      (D.act c (θ (Fin.last m')) (Fin.last m) d).app q
        (T, follow Φ w t' a p (θ.monotone.functor ⋙ c)
          (g ≫ c.map (homOfLE (Fin.zero_le (θ 0))))) := by
  induction p generalizing m' m with
  | nil =>
    simp only [Quiver.Path.length_nil, Nat.zero_add] at hT
    refine (congrArg (fun s => (Φ c (W.map g w)).app q (s, a)) hT).trans
      ((hΦ θ c _ _ T a).trans ?_)
    exact congrArg (fun v => (D.act c (θ (Fin.last m')) (Fin.last m) d).app q
      (T, (Φ (θ.monotone.functor ⋙ c) v).app q (stops m' t', a))) (W.map_comp_apply _ _ w).symm
  | cons p f ih =>
    refine (ih (extendHom θ) (c.precomp (f ≫ g)) (𝟙 _) (mapChain (succHom m) T) ?_ ?_).trans ?_
    · exact fun i hi => ht i (hi.trans p.length.lt_succ_self)
    · refine stops_extend (ht _ p.length.lt_succ_self) ?_
      simpa only [Quiver.Path.length_cons, Nat.add_assoc, Nat.add_comm 1] using hT
    · refine (D.act_map (succHom m) (c.precomp (f ≫ g)) (θ (Fin.last m')) (Fin.last m) d q T
        _).symm.trans (congrArg (fun v =>
          (D.act c (θ (Fin.last m')) (Fin.last m) d).app q (T, v)) ?_)
      refine eq_of_heq (follow_congr ((extendHom_comp_precomp θ c (f ≫ g)).trans
        (congrArg _ (Category.assoc f g _))) (heq_of_eq ?_))
      exact (Category.id_comp _).trans ((c.precomp (f ≫ g)).map_id 0)

/-- Only the first coordinates matter. -/
theorem follow_congr_coord {Φ : ElementFamily D d W A} {x : P} (w : W.obj x)
    {t t' : ℕ → (Δ[1] : SSet.{0}).obj q} (a : A.obj q) {y : P} (p : Quiver.Path x y) {n : ℕ}
    (c : ComposableArrows P n) (g : y ⟶ c.left) (h : ∀ i < p.length + n, t i = t' i) :
    follow Φ w t a p c g = follow Φ w t' a p c g := by
  induction p generalizing n with
  | nil =>
    refine congrArg (fun s => (Φ c (W.map g w)).app q (s, a)) (OrderHom.ext _ _ (funext fun l =>
      ConePaths.ext (Set.ext fun i => ?_)))
    refine or_congr_right' fun hi => ?_
    rw [h i (Nat.lt_add_left _ (Fin.val_lt_last hi))]
  | cons p f ih => exact ih _ _ fun i hi => h i (hi.trans_eq (Nat.succ_add_eq_add_succ _ _).symm)

/-- The values are natural in the simplices. -/
theorem map_follow {Φ : ElementFamily D d W A} {x : P} (w : W.obj x)
    (t : ℕ → (Δ[1] : SSet.{0}).obj q) (a : A.obj q) {y : P} (p : Quiver.Path x y) {n : ℕ}
    (c : ComposableArrows P n) (g : y ⟶ c.left) {r : SimplexCategoryᵒᵖ} (θ : q ⟶ r) :
    ((D.obj c.right).obj d).map θ (follow Φ w t a p c g) =
      follow Φ w (fun i => (Δ[1] : SSet.{0}).map θ (t i)) (A.map θ a) p c g := by
  induction p generalizing n with
  | nil => exact (NatTrans.naturality_apply (Φ c (W.map g w)) θ _).symm
  | cons p f ih => exact ih (c.precomp (f ≫ g)) (𝟙 _)

/-- The first coordinates, continued by `0`. -/
def extend {n : ℕ} (s : (cube.{0} n).obj q) (i : ℕ) : (Δ[1] : SSet.{0}).obj q :=
  if h : i < n then s ⟨i, h⟩ else SSet.stdSimplex.const 1 0 q

/-- The family over the sequences of morphisms. -/
def ElementFamily.toChainFamily (Φ : ElementFamily D d W A) :
    ChainFamily W A fun x => (D.obj x).obj d := fun _ z w p =>
  { app q := ↾fun u => follow Φ w (extend u.1) u.2 p (ComposableArrows.mk₀ z) (𝟙 z)
    naturality q r θ := ConcreteCategory.hom_ext _ _ fun u => by
      refine Eq.trans ?_ (map_follow w (extend u.1) u.2 p (ComposableArrows.mk₀ z) (𝟙 z) θ).symm
      refine congrArg (follow Φ w · (A.map θ u.2) p (ComposableArrows.mk₀ z) (𝟙 z))
        (funext fun i => ?_)
      unfold extend
      split_ifs <;> rfl }

/-- The values of the family over the sequences of morphisms. -/
theorem value_toChainFamily (Φ : ElementFamily D d W A) {x z : P} (w : W.obj x)
    (p : Quiver.Path x z) (t : ℕ → (Δ[1] : SSet.{0}).obj q) (a : A.obj q) :
    value (Φ.toChainFamily w p) t a = follow Φ w t a p (ComposableArrows.mk₀ z) (𝟙 z) :=
  follow_congr_coord w a p _ _ fun _ hi => dif_pos hi

variable (D d) in
/-- The action of a coherent functor on its value at `x`, as a family over the morphisms out of
`x`. -/
def actFamily (x : P) : ElementFamily D d (coyoneda.obj (op x)) ((D.obj x).obj d) :=
  fun n c u => shiftHom n ▷ _ ≫ D.act (c.precomp (show x ⟶ c.left from u)) 0 (Fin.last (n + 1)) d

/-- The action of a coherent functor on its value is a compatible family. -/
theorem isCompatible_actFamily (x : P) : (actFamily D d x).IsCompatible := by
  intro m' m θ c (u : x ⟶ c.left) q s p a
  let v : x ⟶ c.obj (θ 0) := u ≫ c.map (homOfLE (Fin.zero_le (θ 0)))
  change (D.act (c.precomp u) 0 (Fin.last (m + 1)) d).app q
      (⟨fun l => ConePaths.shift (((s l).map θ).comp (p l)), _⟩, a) =
    (D.act c (θ (Fin.last m')) (Fin.last m) d).app q
      (p, (D.act (ComposableArrows.precomp (θ.monotone.functor ⋙ c) v) 0
        (Fin.last (m' + 1)) d).app q ((shiftHom m').app q s, a))
  have e : HEq ((D.act (ComposableArrows.precomp (θ.monotone.functor ⋙ c) v) 0
        (Fin.last (m' + 1)) d).app q ((shiftHom m').app q s, a))
      ((D.act (c.precomp u) (extendHom θ 0) (extendHom θ (Fin.last (m' + 1))) d).app q
        (mapChain (extendHom θ) ((shiftHom m').app q s), a)) :=
    (D.act_congr (extendHom_comp_precomp θ c u).symm _ _ d q _ HEq.rfl).trans
      (heq_of_eq (D.act_map (extendHom θ) (c.precomp u) _ _ d q _ _))
  rw [eq_of_heq e]
  refine Eq.trans ?_ (D.act_map (succHom m) (c.precomp u) (θ (Fin.last m')) (Fin.last m) d q p
    _).symm
  refine Eq.trans ?_ (D.act_comp (c.precomp u) _ _ _ d q _ _ _).symm
  exact congrArg (fun s => (D.act (c.precomp u) 0 (Fin.last (m + 1)) d).app q (s, a))
    (OrderHom.ext _ _ (funext fun l => ConePaths.shift_comp_map θ (s l) (p l)))

/-- It restricts a chain to the one with an identity in first place. -/
theorem collapseHom_comp {n : ℕ} (c : ComposableArrows P n) :
    (collapseHom n).monotone.functor ⋙ c = c.precomp (𝟙 c.left) := by
  refine ComposableArrows.ext_succ rfl rfl ?_
  exact (c.map_id 0).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

section Rules

variable {Φ : ElementFamily D d W A} (hΦ : Φ.IsCompatible) {t : ℕ → (Δ[1] : SSet.{0}).obj q}
  (a : A.obj q) {x y z : P} (w : W.obj x)

include hΦ

/-- Where the coordinate of the first vertex of the chain is `0`, this vertex may be left out. -/
theorem follow_face (p : Quiver.Path x y) {n : ℕ} (c : ComposableArrows P n) (f : z ⟶ c.left)
    (g : y ⟶ z) (ht : t p.length = SSet.stdSimplex.const 1 0 q) :
    follow Φ w t a p (c.precomp f) g = follow Φ w (skip p.length t) a p c (g ≫ f) := by
  refine (follow_eq hΦ w a p (t' := skip p.length t) (succHom n) (c.precomp f) g
    (constChain (Paths.refl (Fin.last (n + 1)))) (fun i hi => (if_pos hi).symm)
      (OrderHom.ext _ _ (funext fun l => ?_))).trans (D.act_refl _ _ d q _)
  rw [stops_succ, show t (p.length + 0) = _ from ht]
  refine (ConePaths.prepend_zero _).trans (congrArg (fun s : Fin (q.unop.len + 1) →o _ =>
    ((s l).map (succHom n)).comp (Paths.refl (Fin.last (n + 1)))) (congrArg (stops n)
      (funext fun i => (if_neg (Nat.not_lt.2 (Nat.le_add_right _ i))).symm)))

/-- Where the first coordinate is `0`, the first morphism may be left out. -/
theorem follow_first (f : x ⟶ y) (p : Quiver.Path y z) {n : ℕ} (c : ComposableArrows P n)
    (g : z ⟶ c.left) (ht : t 0 = SSet.stdSimplex.const 1 0 q) :
    follow Φ w t a (f.toPath.comp p) c g = follow Φ (W.map f w) (skip 0 t) a p c g := by
  induction p generalizing n with
  | nil =>
    refine (follow_face hΦ a w .nil c (f ≫ g) (𝟙 x) ht).trans ?_
    refine congrArg (fun v => (Φ c v).app q (stops n (skip 0 t), a)) ?_
    rw [Category.id_comp]
    exact W.map_comp_apply f g w
  | cons p f' ih => exact ih (c.precomp (f' ≫ g)) (𝟙 _)

/-- Where a later coordinate is `0`, the morphisms before and after it may be composed. -/
theorem follow_inner {y' y'' : P} (p : Quiver.Path x y) (f : y ⟶ y') (g : y' ⟶ y'')
    (p' : Quiver.Path y'' z) {n : ℕ} (c : ComposableArrows P n) (e : z ⟶ c.left)
    (ht : t (p.cons f).length = SSet.stdSimplex.const 1 0 q) :
    follow Φ w t a (((p.cons f).cons g).comp p') c e =
      follow Φ w (skip (p.cons f).length t) a ((p.cons (f ≫ g)).comp p') c e := by
  induction p' generalizing n with
  | nil =>
    refine (follow_face hΦ a w (p.cons f) c (g ≫ e) (𝟙 _) ht).trans ?_
    refine congrArg (β := ((D.obj c.right).obj d).obj q)
      (fun h => follow Φ w (skip (p.cons f).length t) a p (c.precomp h) (𝟙 y)) ?_
    simp
  | cons p' f' ih => exact ih (c.precomp (f' ≫ e)) (𝟙 _)

/-- An identity before the chain may be left out if the coordinates before and after it are replaced
by their maximum. -/
theorem follow_id {n : ℕ} (c : ComposableArrows P n) (p : Quiver.Path x c.left) :
    follow Φ w t a (p.cons (𝟙 c.left)) c (𝟙 _) = follow Φ w (merge p.length t) a p c (𝟙 _) := by
  refine Eq.trans ?_ ((follow_eq hΦ w a p (t := merge p.length t) (t' := t) (collapseHom n) c (𝟙 _)
    (constChain (Paths.refl (Fin.last n))) (fun i hi => if_pos hi) (stops_merge n _ t)).trans
      (D.act_refl _ _ d q _)).symm
  refine eq_of_heq (follow_congr ((congrArg _ (Category.comp_id _)).trans (collapseHom_comp c).symm)
    (heq_of_eq ?_))
  exact ((Category.id_comp _).trans (c.map_id 0)).symm

/-- Where the coordinate of the first vertex of the chain is `1`, the value is the action of the
chain on the value of the sequence before it. -/
theorem follow_vertex {n : ℕ} (c : ComposableArrows P n) (p : Quiver.Path x y) (f : y ⟶ c.left)
    (ht : t p.length = SSet.stdSimplex.const 1 1 q) :
    follow Φ w t a p (c.precomp f) (𝟙 y) = (D.act (c.precomp f) 0 (Fin.last (n + 1)) d).app q
      ((shiftHom n).app q (stops n fun i => t (p.length + 1 + i)),
        follow Φ w t a p (ComposableArrows.mk₀ y) (𝟙 y)) := by
  refine (follow_eq hΦ w a p (t' := t) (m' := 0) ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ (c.precomp f)
    (𝟙 y) ((shiftHom n).app q (stops n fun i => t (p.length + 1 + i))) (fun i hi => rfl)
      (OrderHom.ext _ _ (funext fun l => ?_))).trans ?_
  · rw [stops_succ, show t (p.length + 0) = _ from ht]
    refine (ConePaths.prepend_one _).trans (congrArg₂ (fun (s : ConePaths (0 : Fin 1)) u =>
      (s.map ⟨fun _ => (0 : Fin (n + 2)), fun _ _ _ => le_rfl⟩).comp (ConePaths.shift u)) ?_ ?_)
    · exact ConePaths.ext (Set.ext fun i => iff_of_true (Subsingleton.elim (α := Fin 1) _ _)
        (.inl (Subsingleton.elim (α := Fin 1) _ _)))
    · simp only [Nat.add_assoc, Nat.add_comm 1]
  · refine congrArg (fun b => (D.act (c.precomp f) 0 (Fin.last (n + 1)) d).app q (_, b)) ?_
    refine eq_of_heq (follow_congr (ComposableArrows.ext₀ rfl) (heq_of_eq ?_))
    exact (Category.id_comp _).trans ((c.precomp f).map_id 0)

/-- Where a coordinate is `1`, the value is that of the actions of the morphisms after it. -/
theorem follow_comp {y' : P} (p : Quiver.Path x y) (f : y ⟶ y') (p' : Quiver.Path y' z) {n : ℕ}
    (c : ComposableArrows P n) (e : z ⟶ c.left)
    (ht : t p.length = SSet.stdSimplex.const 1 1 q) :
    follow Φ w t a ((p.cons f).comp p') c e =
      follow (actFamily D d y) (W := coyoneda.obj (op y)) f (fun i => t ((p.cons f).length + i))
        (follow Φ w t a p (ComposableArrows.mk₀ y) (𝟙 y)) p' c e := by
  induction p' generalizing n with
  | nil => exact follow_vertex hΦ a w c p (f ≫ e) ht
  | cons p' f' ih => exact ih (c.precomp (f' ≫ e)) (𝟙 _)

/-- An identity may be left out if the coordinates before and after it are replaced by their
maximum. -/
theorem follow_id_comp (p : Quiver.Path x y) (p' : Quiver.Path y z) :
    follow Φ w t a ((p.cons (𝟙 y)).comp p') (ComposableArrows.mk₀ z) (𝟙 z) =
      follow Φ w (merge p.length t) a (p.comp p') (ComposableArrows.mk₀ z) (𝟙 z) := by
  by_cases h : p'.length = 0
  · obtain rfl := p'.eq_of_length_zero h
    obtain rfl := p'.eq_nil_of_length_zero h
    exact follow_id hΦ a w (ComposableArrows.mk₀ y) p
  · obtain ⟨v, g, p', rfl, -⟩ := p'.length_ne_zero_iff_eq_comp.1 h
    suffices ∀ {n : ℕ} (c : ComposableArrows P n) (e : z ⟶ c.left),
        follow Φ w t a ((p.cons (𝟙 y)).comp (g.toPath.comp p')) c e =
          follow Φ w (merge p.length t) a (p.comp (g.toPath.comp p')) c e from this _ _
    clear h
    intro n c e
    induction p' generalizing n with
    | nil => exact follow_id hΦ a w (c.precomp (g ≫ e)) p
    | cons p' f' ih => exact ih (c.precomp (f' ≫ e)) (𝟙 _)

/-- The family over the sequences of morphisms of a compatible family is coherent. -/
theorem ElementFamily.IsCompatible.isCoherent :
    Φ.toChainFamily.IsCoherent fun y => (actFamily D d y).toChainFamily := by
  intro q t a x w
  refine ⟨fun y z f p ht => ?_, fun y y' y'' z p f g p' ht => ?_, fun y z p p' => ?_,
    fun y y' z p f p' ht => ?_⟩
  · rw [value_toChainFamily, value_toChainFamily]
    exact follow_first hΦ a w f p _ _ ht
  · rw [value_toChainFamily, value_toChainFamily]
    exact follow_inner hΦ a w p f g p' _ _ ht
  · rw [value_toChainFamily, value_toChainFamily]
    exact follow_id_comp hΦ a w p p'
  · rw [value_toChainFamily, value_toChainFamily, value_toChainFamily]
    exact follow_comp hΦ a w p f p' _ _ ht

end Rules

/-- An identity in first place does not change the action. -/
theorem act_precomp_id {n : ℕ} (c : ComposableArrows P n)
    (s : Fin (q.unop.len + 1) →o Paths (0 : Fin (n + 2)) (Fin.last (n + 1)))
    (a : ((D.obj c.left).obj d).obj q) :
    (D.act (c.precomp (𝟙 c.left)) 0 (Fin.last (n + 1)) d).app q (s, a) =
      (D.act c 0 (Fin.last n) d).app q (mapChain (collapseHom n) s, a) :=
  (eq_of_heq (D.act_congr (collapseHom_comp c).symm 0 (Fin.last (n + 1)) d q s HEq.rfl)).trans
    (D.act_map (collapseHom n) c 0 (Fin.last (n + 1)) d q s a)

variable (D d) in
/-- The values at `d` of a coherent functor, as a homotopy coherent diagram. -/
def diagram : CoherentDiagram P where
  obj x := (D.obj x).obj d
  map x := (actFamily D d x).toChainFamily
  map_id x q t a := by
    rw [value_toChainFamily]
    refine (congrArg (fun u => (actFamily D d x (ComposableArrows.mk₀ x) u).app q (stops 0 t, a))
      (Category.comp_id (𝟙 x))).trans ((act_precomp_id (ComposableArrows.mk₀ x) _ a).trans
        (Eq.trans ?_ (D.act_refl (ComposableArrows.mk₀ x) (0 : Fin 1) d q a)))
    refine congrArg (fun s => (D.act (ComposableArrows.mk₀ x) 0 0 d).app q (s, a))
      (OrderHom.ext _ _ (funext fun l => Paths.ext (Set.ext fun i => ?_)))
    rw [Subsingleton.elim (α := Fin 1) i 0]
    exact iff_of_true
      (mapChain (collapseHom 0) ((shiftHom 0).app q (stops 0 t)) l : Paths.{0} _ _).2.1 rfl
  map_id_comp {x y z} f p q t a := by
    rw [value_toChainFamily, value_toChainFamily]
    suffices ∀ {n : ℕ} (c : ComposableArrows P n) (e : z ⟶ c.left),
        follow (actFamily D d x) (𝟙 x) t a (f.toPath.comp p) c e =
          follow (actFamily D d x) f (skip 0 t) a p c e from this _ _
    intro n c e
    induction p generalizing n with
    | nil =>
      refine (congrArg (fun u => (actFamily D d x (c.precomp (f ≫ e)) u).app q
        (stops (n + 1) t, a)) (Category.comp_id (𝟙 x))).trans
          ((act_precomp_id (c.precomp (f ≫ e)) _ a).trans ?_)
      exact congrArg (fun s => (D.act (c.precomp (f ≫ e)) 0 (Fin.last (n + 1)) d).app q (s, a))
        (mapChain_collapseHom n t)
    | cons p f' ih => exact ih (c.precomp (f' ≫ e)) (𝟙 _)
  isCoherent x := (isCompatible_actFamily x).isCoherent

end Links5.Rigidification
