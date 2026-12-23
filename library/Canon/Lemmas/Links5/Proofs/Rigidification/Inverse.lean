/-
Coherent families over sequences of morphisms, as families over chains of arrows.
-/
import Canon.Lemmas.Links5.Proofs.Rigidification.Follow

/-!
# Coherent families over sequences of morphisms as families over chains of arrows

A coherent family over sequences of morphisms has a value at every chain of arrows. The values are
compatible with all monotone maps of chains, since the rules of coherence treat those that leave out
or repeat one vertex.

## Main definitions

* `Links5.Rigidification.sequence`: the sequence of the arrows of a chain.
* `Links5.Rigidification.ofChainFamily`: the values at the chains of arrows.

## Main results

* `Links5.Rigidification.isCompatible_ofChainFamily`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial CobordismGeneral.CoherentLimits Published5

namespace Links5.Rigidification

universe w w'

variable {q : SimplexCategoryᵒᵖ}

/-- Only the first `n` coordinates matter. -/
theorem value_congr {n : ℕ} {A B : SSet.{0}} (φ : cube n ⊗ A ⟶ B)
    {t t' : ℕ → (Δ[1] : SSet.{0}).obj q} (h : ∀ i < n, t i = t' i) (a : A.obj q) :
    value φ t a = value φ t' a :=
  congrArg (fun s => φ.app q (s, a)) (funext fun i : Fin n => h i i.2)

/-- The value is natural in the simplices. -/
theorem map_value {n : ℕ} {A B : SSet.{0}} (φ : cube n ⊗ A ⟶ B) (t : ℕ → (Δ[1] : SSet.{0}).obj q)
    (a : A.obj q) {r : SimplexCategoryᵒᵖ} (θ : q ⟶ r) :
    B.map θ (value φ t a) = value φ (fun i => (Δ[1] : SSet.{0}).map θ (t i)) (A.map θ a) :=
  (NatTrans.naturality_apply φ θ _).symm

variable {P : Type} [SmallCategory P]

/-- The sequence of the arrows of a chain. -/
def sequence : ∀ {n : ℕ} (c : ComposableArrows P n), Quiver.Path c.left c.right
  | 0, _ => .nil
  | _ + 1, c => (c.map' 0 1).toPath.comp (sequence c.δ₀)

/-- The length of the sequence of the arrows of a chain. -/
theorem length_sequence {n : ℕ} (c : ComposableArrows P n) : (sequence c).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (Quiver.Path.length_comp _ _).trans ((Nat.add_comm _ _).trans (congrArg _ (ih _)))

variable {I : Type w} [Category.{w'} I] {D : CoherentFunctor P I} {d : I} {W : P ⥤ Type}
  {A : SSet.{0}}

/-- The value of a family at the sequence of the arrows of a chain. -/
theorem follow_sequence (Φ : ElementFamily D d W A) {x : P} (w : W.obj x)
    (t : ℕ → (Δ[1] : SSet.{0}).obj q) (a : A.obj q) {n : ℕ} (c : ComposableArrows P n)
    (p : Quiver.Path x c.left) :
    follow Φ w t a (p.comp (sequence c)) (ComposableArrows.mk₀ c.right) (𝟙 _) =
      follow Φ w t a p c (𝟙 _) := by
  induction n with
  | zero =>
    obtain ⟨y, rfl⟩ := c.mk₀_surjective
    rfl
  | succ n ih =>
    obtain ⟨c, y, f, rfl⟩ := c.precomp_surjective
    refine (congrArg (fun r => follow Φ w t a r (ComposableArrows.mk₀ c.right) (𝟙 c.right))
      (p.comp_assoc f.toPath (sequence c)).symm).trans ((ih c (p.cons f)).trans ?_)
    exact congrArg (β := ((D.obj c.right).obj d).obj q)
      (fun f => follow Φ w t a p (c.precomp f) (𝟙 y)) (Category.comp_id f)

/-- A family over sequences of morphisms, as a family over chains of arrows. -/
noncomputable def ofChainFamily (φ : ChainFamily W A fun x => (D.obj x).obj d) :
    ElementFamily D d W A := fun n c w =>
  { app q := ↾fun (u : (Fin (q.unop.len + 1) →o ConePaths (Fin.last n)) × A.obj q) =>
      value (φ w (sequence c)) (coords u.1) u.2
    naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun u =>
      (map_value (φ w (sequence c)) (coords u.1) u.2 θ).symm }

variable (φ : ChainFamily W A fun x => (D.obj x).obj d) {x : P} (w : W.obj x)
  (t : ℕ → (Δ[1] : SSet.{0}).obj q) (a : A.obj q)

/-- The values at the chains. -/
theorem ofChainFamily_nil {n : ℕ} (c : ComposableArrows P n) (g : x ⟶ c.left) :
    follow (ofChainFamily φ) w t a .nil c g = value (φ (W.map g w) (sequence c)) t a :=
  value_congr (φ (W.map g w) (sequence c)) (t := coords (stops n t))
    (fun _ hi => coords_stops t (hi.trans_eq (length_sequence c))) a

/-- The values at the other sequences followed by a chain. -/
theorem ofChainFamily_cons {y z : P} (p : Quiver.Path x y) (f : y ⟶ z) {n : ℕ}
    (c : ComposableArrows P n) (g : z ⟶ c.left) : follow (ofChainFamily φ) w t a (p.cons f) c g =
      value (φ w ((p.cons (f ≫ g)).comp (sequence c))) t a := by
  induction p generalizing z n with
  | nil =>
    refine (ofChainFamily_nil φ w t a (c.precomp (f ≫ g)) (𝟙 x)).trans ?_
    exact congrArg (fun v => value (φ v (sequence (c.precomp (f ≫ g)))) t a) (W.map_id_apply x w)
  | cons p f' ih =>
    refine (ih f' (c.precomp (f ≫ g)) (𝟙 _)).trans ?_
    refine (congrArg (fun h => value (φ w ((p.cons h).comp (sequence (c.precomp (f ≫ g))))) t a)
      (Category.comp_id f')).trans ?_
    exact congrArg (fun r => value (φ w r) t a)
      ((p.cons f').comp_assoc (f ≫ g).toPath (sequence c)).symm

/-- The value of a family at the sequence of the arrows of a chain. -/
theorem value_sequence (Φ : ElementFamily D d W A) {n : ℕ} (c : ComposableArrows P n)
    (w : W.obj c.left) (t : ℕ → (Δ[1] : SSet.{0}).obj q) (a : A.obj q) :
    value (Φ.toChainFamily w (sequence c)) t a = (Φ c w).app q (stops n t, a) := by
  rw [value_toChainFamily]
  refine (congrArg (fun p => follow Φ w t a p (ComposableArrows.mk₀ c.right) (𝟙 c.right))
    (sequence c).nil_comp.symm).trans ((follow_sequence Φ w t a c .nil).trans ?_)
  exact congrArg (fun v => (Φ c v).app q (stops n t, a)) (W.map_id_apply _ w)

/-- A family over sequences of morphisms is recovered from the family over chains of arrows. -/
theorem toChainFamily_ofChainFamily : (ofChainFamily φ).toChainFamily = φ := by
  funext x z w p
  refine NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun u => ?_)
  have h (t : ℕ → (Δ[1] : SSet.{0}).obj q) (a : A.obj q) :
      follow (ofChainFamily φ) w t a p (ComposableArrows.mk₀ z) (𝟙 z) = value (φ w p) t a := by
    cases p with
    | nil =>
      exact (ofChainFamily_nil φ w t a (ComposableArrows.mk₀ x) (𝟙 x)).trans
        (congrArg (fun v => value (φ v .nil) t a) (W.map_id_apply _ w))
    | cons p f =>
      exact (ofChainFamily_cons φ w t a p f (ComposableArrows.mk₀ z) (𝟙 z)).trans
        (congrArg (fun f => value (φ w (p.cons f)) t a) (Category.comp_id f))
  exact (h (extend u.1) u.2).trans
    (congrArg (fun s => (φ w p).app q (s, u.2)) (funext fun i : Fin p.length => dif_pos i.2))

/-- A family over chains of arrows is recovered from the family over sequences of morphisms. -/
theorem ofChainFamily_toChainFamily (Φ : ElementFamily D d W A) :
    ofChainFamily Φ.toChainFamily = Φ := by
  funext n c w
  refine NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun u => ?_)
  exact (value_sequence Φ c w (coords u.1) u.2).trans
    (congrArg (fun s => (Φ c w).app q (s, u.2)) (stops_coords u.1))

section Coherent

variable {φ} (h : φ.IsCoherent (diagram D d).map) {t} {y z : P}

include h

/-- Where the coordinate of the first vertex of the chain is `0`, this vertex may be left out. -/
theorem ofChainFamily_face (p : Quiver.Path x y) {n : ℕ} (c : ComposableArrows P n)
    (f : z ⟶ c.left) (g : y ⟶ z) (ht : t p.length = SSet.stdSimplex.const 1 0 q) :
    follow (ofChainFamily φ) w t a p (c.precomp f) g =
      follow (ofChainFamily φ) w (skip p.length t) a p c (g ≫ f) := by
  cases p with
  | nil =>
    refine (ofChainFamily_nil φ w t a (c.precomp f) g).trans
      (Eq.trans ?_ (ofChainFamily_nil φ w _ a c _).symm)
    refine ((h t a (W.map g w)).1 f (sequence c) ht).trans ?_
    exact congrArg (fun v => value (φ v (sequence c)) (skip 0 t) a) (W.map_comp_apply g f w).symm
  | cons p f' =>
    refine (ofChainFamily_cons φ w t a p f' (c.precomp f) g).trans
      (Eq.trans ?_ (ofChainFamily_cons φ w _ a p f' c _).symm)
    refine (congrArg (fun r => value (φ w r) t a)
      ((p.cons (f' ≫ g)).comp_assoc f.toPath (sequence c)).symm).trans
        (((h t a w).2.1 p (f' ≫ g) f (sequence c) ht).trans ?_)
    exact congrArg (fun e => value (φ w ((p.cons e).comp (sequence c))) (skip (p.length + 1) t) a)
      (Category.assoc f' g f)

/-- An identity in first place in the chain may be left out. -/
theorem ofChainFamily_id (p : Quiver.Path x y) {n : ℕ} (c : ComposableArrows P n) (g : y ⟶ c.left) :
    follow (ofChainFamily φ) w t a p (c.precomp (𝟙 _)) g =
      follow (ofChainFamily φ) w (merge p.length t) a p c g := by
  cases p with
  | nil =>
    refine (ofChainFamily_nil φ w t a (c.precomp (𝟙 _)) g).trans
      (Eq.trans ?_ (ofChainFamily_nil φ w _ a c _).symm)
    refine ((h t a (W.map g w)).2.2.1 .nil (sequence c)).trans ?_
    exact congrArg (fun r => value (φ (W.map g w) r) (merge 0 t) a) (sequence c).nil_comp
  | cons p f =>
    refine (ofChainFamily_cons φ w t a p f (c.precomp (𝟙 _)) g).trans
      (Eq.trans ?_ (ofChainFamily_cons φ w _ a p f c _).symm)
    refine (congrArg (fun r => value (φ w r) t a)
      ((p.cons (f ≫ g)).comp_assoc (𝟙 c.left : c.left ⟶ c.left).toPath (sequence c)).symm).trans ?_
    exact (h t a w).2.2.1 (p.cons (f ≫ g)) (sequence c)

/-- Where the coordinate of the first vertex of the chain is `1`, the value is the action of the
chain on the value of the sequence before it. -/
theorem ofChainFamily_vertex (p : Quiver.Path x y) {n : ℕ} (c : ComposableArrows P n)
    (f : z ⟶ c.left) (g : y ⟶ z) (ht : t p.length = SSet.stdSimplex.const 1 1 q) :
    follow (ofChainFamily φ) w t a p (c.precomp f) g =
      (D.act (c.precomp f) 0 (Fin.last (n + 1)) d).app q
        ((shiftHom n).app q (stops n fun i => t (p.length + 1 + i)),
          follow (ofChainFamily φ) w t a p (ComposableArrows.mk₀ z) g) := by
  cases p with
  | nil =>
    refine (ofChainFamily_nil φ w t a (c.precomp f) g).trans
      (((h t a (W.map g w)).2.2.2 .nil f (sequence c) ht).trans ?_)
    refine (value_sequence (actFamily D d z) c f _ _).trans ?_
    exact congrArg (fun b => (D.act (c.precomp f) 0 (Fin.last (n + 1)) d).app q (_, b))
      (ofChainFamily_nil φ w t a (ComposableArrows.mk₀ z) g).symm
  | cons p f' =>
    refine (ofChainFamily_cons φ w t a p f' (c.precomp f) g).trans
      ((congrArg (fun r => value (φ w r) t a)
        ((p.cons (f' ≫ g)).comp_assoc f.toPath (sequence c)).symm).trans
          (((h t a w).2.2.2 (p.cons (f' ≫ g)) f (sequence c) ht).trans ?_))
    refine (value_sequence (actFamily D d z) c f _ _).trans ?_
    exact congrArg (fun b => (D.act (c.precomp f) 0 (Fin.last (n + 1)) d).app q (_, b))
      (ofChainFamily_cons φ w t a p f' (ComposableArrows.mk₀ z) g).symm

end Coherent

/-- The end of a sequence may be moved along a morphism. -/
theorem exists_follow (Φ : ElementFamily D d W A) {x y z : P} (w : W.obj x) (p : Quiver.Path x y)
    (g : y ⟶ z) (a : A.obj q) :
    ∃ (x' : P) (w' : W.obj x') (p' : Quiver.Path x' z), p'.length = p.length ∧
      ∀ (t : ℕ → (Δ[1] : SSet.{0}).obj q) {n : ℕ} (c : ComposableArrows P n) (e : z ⟶ c.left),
        follow Φ w t a p c (g ≫ e) = follow Φ w' t a p' c e := by
  cases p with
  | nil => exact ⟨z, W.map g w, .nil, rfl, fun t n c e =>
      congrArg (fun v => (Φ c v).app q (stops n t, a)) (W.map_comp_apply g e w)⟩
  | cons p f => exact ⟨x, w, p.cons (f ≫ g), rfl, fun t n c e =>
      congrArg (β := ((D.obj c.right).obj d).obj q)
        (fun h => follow Φ w t a p (c.precomp h) (𝟙 _)) (Category.assoc f g e).symm⟩

/-- On a sequence followed by a path through a monotone map, the value of a coherent family is the
action after the value at the sequence followed by the restricted chain. -/
theorem ofChainFamily_eq {φ : ChainFamily W A fun x => (D.obj x).obj d}
    (h : φ.IsCoherent (diagram D d).map) {m' m : ℕ} {x y : P} (w : W.obj x)
    {t t' : ℕ → (Δ[1] : SSet.{0}).obj q} (a : A.obj q) (p : Quiver.Path x y)
    (θ : Fin (m' + 1) →o Fin (m + 1)) (c : ComposableArrows P m) (g : y ⟶ c.left)
    (T : Fin (q.unop.len + 1) →o Paths (θ (Fin.last m')) (Fin.last m))
    (ht : ∀ i < p.length, t i = t' i)
    (hT : stops m (fun i => t (p.length + i)) =
      coneCompChain (coneMapChain θ (stops m' fun i => t' (p.length + i))) T) :
    follow (ofChainFamily φ) w t a p c g =
      (D.act c (θ (Fin.last m')) (Fin.last m) d).app q
        (T, follow (ofChainFamily φ) w t' a p (θ.monotone.functor ⋙ c)
          (g ≫ c.map (homOfLE (Fin.zero_le (θ 0))))) := by
  induction hk : m' + m using Nat.strong_induction_on generalizing m' m x y w t t' p θ c g T with
  | h k ih =>
  by_cases h₀ : θ 0 = 0
  · obtain _ | m' := m'
    · -- `θ` is the inclusion of the first vertex
      obtain rfl : θ = ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ := OrderHom.ext _ _ (funext fun i =>
        (congrArg θ (Subsingleton.elim (α := Fin 1) i 0)).trans h₀)
      let θ : Fin 1 →o Fin (m + 1) := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
      have hc (c : ComposableArrows P m) (g : y ⟶ c.left) :
          follow (ofChainFamily φ) w t a p (ComposableArrows.mk₀ c.left) g =
            follow (ofChainFamily φ) w t' a p (θ.monotone.functor ⋙ c) (g ≫ c.map (𝟙 0)) := by
        refine (follow_congr_coord w a p _ _ ht).trans ?_
        have e := (congrArg (g ≫ ·) (c.map_id 0)).trans (Category.comp_id g)
        exact eq_of_heq (follow_congr (c := ComposableArrows.mk₀ c.left)
          (c' := θ.monotone.functor ⋙ c) (ComposableArrows.ext₀ rfl) (heq_of_eq e.symm))
      obtain _ | m := m
      · obtain ⟨z, rfl⟩ := c.mk₀_surjective
        refine (hc (ComposableArrows.mk₀ z) g).trans
          ((D.act_refl (ComposableArrows.mk₀ z) (0 : Fin 1) d q _).symm.trans ?_)
        refine congrArg (fun s => (D.act (ComposableArrows.mk₀ z) 0 0 d).app q (s, _))
          (OrderHom.ext _ _ (funext fun l => Paths.ext (Set.ext fun i => ?_)))
        rw [Subsingleton.elim (α := Fin 1) i 0]
        exact iff_of_true rfl (T l).2.1
      · obtain ⟨c, v, f, rfl⟩ := c.precomp_surjective
        have hT' (l : Fin (q.unop.len + 1)) : SSet.stdSimplex.asOrderHom (t p.length) l = 1 ∧
            ConePaths.shift (stops m (fun i => t (p.length + 1 + i)) l) = T l := by
          have e (i : Fin (m + 2)) := Set.ext_iff.1 (congrArg ConePaths.val
            ((stops_succ m _ l).symm.trans (DFunLike.congr_fun hT l))) i
          have h₀ : 0 ∈ (T l).1 := (T l).2.1
          refine ⟨?_, Paths.ext (Set.ext fun i => ?_)⟩
          · obtain ⟨i, -, hi⟩ | h := (e 0).2 (.inr h₀)
            exacts [(Fin.succ_ne_zero i hi).elim, h.2]
          · simp only [Nat.add_assoc, Nat.add_comm 1]
            constructor
            · rintro (rfl | hi)
              · exact h₀
              · obtain ⟨_, -, rfl⟩ | h := (e i).1 (.inl hi)
                exacts [h₀, h]
            · exact fun hi => ((e i).2 (.inr hi)).symm.imp And.left id
        have h₁ : t p.length = SSet.stdSimplex.const 1 1 q :=
          SSet.stdSimplex.ext (d := q.unop.len) _ _ fun l => (hT' l).1
        refine (ofChainFamily_vertex w a h p c f g h₁).trans ?_
        exact congrArg₂ (fun s b => (D.act (c.precomp f) 0 (Fin.last (m + 1)) d).app q (s, b))
          (OrderHom.ext _ _ (funext fun l => (hT' l).2)) (hc (c.precomp f) g)
    · by_cases h₁ : θ 1 = 0
      · -- the first vertex is repeated
        obtain ⟨η, rfl⟩ : ∃ η : Fin (m' + 1) →o Fin (m + 1), θ = η.comp (collapseHom m') :=
          ⟨_, eq_comp_collapseHom (h₀.trans h₁.symm)⟩
        refine (ih _ (by omega) w p η c g T (t := t) (t' := merge p.length t') ?_ ?_ rfl).trans ?_
        · exact fun i hi => (ht i hi).trans (if_pos hi).symm
        · refine hT.trans (congrArg (fun s => coneCompChain s T) ?_)
          rw [stops_merge]
          refine OrderHom.ext _ _ (funext fun l => ConePaths.ext ?_)
          let s := stops (m' + 1) (fun i => t' (p.length + i)) l
          have h : collapseHom m' '' s.1 ∪ {Fin.last m'} = collapseHom m' '' s.1 :=
            Set.union_eq_left.2 (Set.singleton_subset_iff.2 ⟨Fin.last (m' + 1), s.2.1, rfl⟩)
          exact (Set.image_comp η (collapseHom m') s.1).trans (congrArg (η '' ·) h.symm)
        · refine congrArg (fun b => (D.act c (η (Fin.last m')) (Fin.last m) d).app q (T, b)) ?_
          refine (ofChainFamily_id w a h p (η.monotone.functor ⋙ c) _).symm.trans ?_
          exact eq_of_heq (follow_congr (collapseHom_comp (η.monotone.functor ⋙ c)).symm HEq.rfl)
      · -- the first vertex is taken once, and becomes part of the sequence before the chain
        obtain _ | m := m
        · exact (h₁ (Subsingleton.elim (α := Fin 1) _ _)).elim
        obtain ⟨η, rfl⟩ := exists_extendHom h₀ h₁
        obtain ⟨T, rfl⟩ := exists_mapChain (i := η (Fin.last m')) (j := Fin.last m) T
        obtain ⟨c, v, f, rfl⟩ := c.precomp_surjective
        have hT' (l : Fin (q.unop.len + 1)) := prepend_inj ((stops_succ m _ l).symm.trans
          ((DFunLike.congr_fun hT l).trans ((congrArg (fun x => (x.map (extendHom η)).comp
            ((T l).map (succHom m))) (stops_succ m' _ l)).trans
              (ConePaths.prepend_comp_map η _ (T l) _).symm)))
        obtain ⟨x', w', p', hp, hf⟩ := exists_follow (ofChainFamily φ) w p (show y ⟶ v from g) a
        have hg : g = (show y ⟶ v from g) ≫ 𝟙 v := (Category.comp_id _).symm
        refine (congrArg (follow (ofChainFamily φ) w t a p (c.precomp f)) hg).trans
          ((hf t (c.precomp f) (𝟙 v)).trans ?_)
        have hl (i : ℕ) : (p'.cons f).length + i = p.length + (i + 1) := by
          rw [Quiver.Path.length_cons, hp, Nat.add_assoc, Nat.add_comm 1]
        have e₁ (i : ℕ) (hi : i < (p'.cons f).length) : t i = t' i := by
          obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 (hi.trans_eq (hl 0))
          · exact ht i hi
          · exact SSet.stdSimplex.ext (d := q.unop.len) _ _ fun l => (hT' l).2
        have e₂ : stops m (fun i => t ((p'.cons f).length + i)) =
            coneCompChain (coneMapChain η (stops m' fun i => t' ((p'.cons f).length + i))) T := by
          simp only [hl]
          exact OrderHom.ext _ _ (funext fun l => (hT' l).1)
        refine (congrArg (β := ((D.obj c.right).obj d).obj q)
          (fun e => follow (ofChainFamily φ) w' t a p' (c.precomp e) (𝟙 v))
            (Category.comp_id f).symm).trans
              ((ih _ (by omega) w' (p'.cons f) η c (𝟙 _) T e₁ e₂ rfl).trans ?_)
        refine Eq.trans ?_
          (D.act_map (succHom m) (c.precomp f) (η (Fin.last m')) (Fin.last m) d q T _)
        refine congrArg (fun b => (D.act c (η (Fin.last m')) (Fin.last m) d).app q (T, b)) ?_
        refine Eq.trans ?_ ((hf t' ((extendHom η).monotone.functor ⋙ c.precomp f) (𝟙 v)).symm.trans
          (congrArg (follow (ofChainFamily φ) w t' a p _)
            (congrArg (g ≫ ·) ((c.precomp f).map_id 0).symm)))
        exact eq_of_heq (follow_congr ((congrArg (fun e => ComposableArrows.precomp
          (η.monotone.functor ⋙ c) (f ≫ e)) (Category.id_comp _)).trans
            (extendHom_comp_precomp η c f).symm) HEq.rfl)
  · -- the first vertex is not taken, and is left out
    obtain _ | m := m
    · exact (h₀ (Subsingleton.elim (α := Fin 1) _ _)).elim
    obtain ⟨η, rfl⟩ := exists_succHom_comp h₀
    obtain ⟨T, rfl⟩ := exists_mapChain (i := η (Fin.last m')) (j := Fin.last m) T
    obtain ⟨c, v, f, rfl⟩ := c.precomp_surjective
    have hT' (l : Fin (q.unop.len + 1)) : (stops m fun i => t (p.length + (i + 1))) l =
        coneCompChain (coneMapChain η (stops m' fun i => t' (p.length + i))) T l ∧
          SSet.stdSimplex.asOrderHom (t p.length) l = 0 :=
      prepend_inj ((stops_succ m (fun i => t (p.length + i)) l).symm.trans
        ((DFunLike.congr_fun hT l).trans (comp_succHom_comp η _ (T l))))
    have h₂ : t p.length = SSet.stdSimplex.const 1 0 q :=
      SSet.stdSimplex.ext (d := q.unop.len) _ _ fun l => (hT' l).2
    refine (ofChainFamily_face w a h p c f g h₂).trans ?_
    refine (ih _ (by omega) w p η c (g ≫ f) T (t := skip p.length t) (t' := t') ?_ ?_ rfl).trans ?_
    · exact fun i hi => (if_pos hi).trans (ht i hi)
    · refine OrderHom.ext _ _ (funext fun l => Eq.trans ?_ (hT' l).1)
      exact congrArg (fun t => stops m t l) (funext fun i =>
        if_neg (Nat.not_lt.2 (Nat.le_add_right _ i)))
    · refine Eq.trans ?_
        (D.act_map (succHom m) (c.precomp f) (η (Fin.last m')) (Fin.last m) d q T _)
      refine congrArg (fun e => (D.act c (η (Fin.last m')) (Fin.last m) d).app q
        (T, follow (ofChainFamily φ) w t' a p (η.monotone.functor ⋙ c) e)) ?_
      exact (Category.assoc g f _).trans (congrArg (g ≫ ·) (precomp_map_zero c f (η 0)).symm)

/-- The family over chains of arrows of a coherent family is compatible. -/
theorem isCompatible_ofChainFamily {φ : ChainFamily W A fun x => (D.obj x).obj d}
    (h : φ.IsCoherent (diagram D d).map) : (ofChainFamily φ).IsCompatible := by
  intro m' m θ c w q x p a
  have e : stops m (fun i => coords (coneCompChain (coneMapChain θ x) p) (0 + i)) =
      coneCompChain (coneMapChain θ (stops m' fun i => coords x (0 + i))) p := by
    simp only [Nat.zero_add, stops_coords]
  refine Eq.trans ?_ ((ofChainFamily_eq h w a .nil θ c (𝟙 _) p
    (fun i hi => (Nat.not_lt_zero i hi).elim) e).trans ?_)
  · exact congrArg₂ (fun v s => (ofChainFamily φ c v).app q (s, a)) (W.map_id_apply _ w).symm
      (stops_coords _).symm
  · exact congrArg₂ (fun e s => (D.act c (θ (Fin.last m')) (Fin.last m) d).app q
      (p, (ofChainFamily φ (θ.monotone.functor ⋙ c) (W.map e w)).app q (s, a)))
        (Category.id_comp _) (stops_coords x)

end Links5.Rigidification
