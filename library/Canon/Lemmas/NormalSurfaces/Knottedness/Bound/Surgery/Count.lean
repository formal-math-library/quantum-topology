/-
The counts of the pattern after a surgery against the folded surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Surgery.FoldsEuler
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Surgery.Pattern
import Canon.Lemmas.NormalSurfaces.Knottedness.Cost

/-!
# Components after a surgery

The points of the base, with the gluing of the companion, are flags of a folded surface, and the
points left in place with the arcs of the surgery are the flags of the new pattern.  Every
component of the new pattern lies in one component of the folded surface and has at least its
Euler characteristic, as the others that lie there have at most two each.

## Main definitions

* `PatternedComplex.IsPairRemoval.foldClass`: the points of one component of the folded surface.

## Main results

* `Knottedness.IsFolding.eulerChar_le_component`: a component against its folded surface.
* `PatternedComplex.IsPairRemoval.eulerChar_le_part`: the same for patterns.
* `PatternedComplex.IsPairRemoval.crossings_part_le`: the crossings of such a component.
* `PatternedComplex.IsPairRemoval.signedCount_pattern`: the signed numbers are unchanged.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface FlagMove

/-- A surface with boundary has Euler characteristic at most twice the number of components. -/
theorem IsBorderedSurface.eulerChar_le_two_mul {Φ : Type*} [Finite Φ] {r₀ r₁ r₂ : Perm Φ}
    (h : IsBorderedSurface r₀ r₁ r₂) :
    eulerChar r₀ r₁ r₂ ≤ 2 * Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) := by
  classical
  set S := flagSetoid (doublePerm r₀) (doublePerm r₁) (doubleSwap r₂ h.invol₂)
  have hsame : ∀ s, flagSetoid r₀ r₁ r₂ ≤ S.comap fun φ => (φ, s) := fun s => by
    refine flagSetoid_le (fun φ => flagSetoid_apply₀ _ _ _ (φ, s))
      (fun φ => flagSetoid_apply₁ _ _ _ (φ, s)) fun φ => ?_
    by_cases hφ : r₂ φ = φ
    · rw [hφ]
    · have := flagSetoid_apply₂ (doublePerm r₀) (doublePerm r₁) (doubleSwap r₂ h.invol₂) (φ, s)
      rwa [doubleSwap_apply, if_neg hφ] at this
  have hcard : Nat.card (Quotient S) ≤ Nat.card (Quotient (flagSetoid r₀ r₁ r₂) × Bool) := by
    refine Nat.card_le_card_of_surjective (fun p => Quotient.mk S (p.1.out, p.2)) fun q => ?_
    induction q using Quotient.inductionOn with
    | _ u =>
      exact ⟨(Quotient.mk _ u.1, u.2),
        Quotient.sound (hsame u.2 (Quotient.mk_out (s := flagSetoid r₀ r₁ r₂) u.1))⟩
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hcard
  have hd : 0 ≤ defect (doublePerm r₀) (doublePerm r₁) (doubleSwap r₂ h.invol₂) :=
    defect_nonneg h.isFlagSurface_double
  rw [defect, h.eulerChar_double] at hd
  change 0 ≤ 2 * (Nat.card (Quotient S) : ℤ) - _ at hd
  omega

namespace IsFolding

variable {X : Type*} {a b c g : Perm X} {e : Perm {x // c x = x}} (h : IsFolding a b c g)

include h

/-- Pairing keeps the components of the folded surface. -/
theorem flagSetoid_pair (x : X) : flagSetoid a b g x (c x) := by
  by_cases hx : c x = x
  · rw [hx]
  obtain ⟨y, hy, hyf⟩ := h.exists_fold x hx
  have hle : circleSetoid b g ≤ (circleSetoid b g).comap c :=
    circleSetoid_le (fun z => by
        show circleSetoid b g (c z) (c (b z))
        rw [h.pair_flip]
        exact circleSetoid_left b g _)
      fun z => by
        show circleSetoid b g (c z) (c (g z))
        rw [h.pair_glue]
        exact circleSetoid_right b g _
  exact (le_sup_right : circleSetoid b g ≤ flagSetoid a b g)
    (Setoid.trans' _ hy (Setoid.trans' _ (hyf ▸ circleSetoid_right b g y)
      (Setoid.symm' _ (hle hy))))

/-- The surgery gives a surface with boundary. -/
theorem IsChainEnd.isBorderedSurface [Finite X] (he : h.IsChainEnd e) :
    IsBorderedSurface e h.keptFlip h.keptGlue where
  invol₀ := IsChainEnd.apply_apply h he
  invol₁ x := Subtype.ext (h.flip_flip x.1)
  invol₂ x := Subtype.ext (h.glue_glue x.1)
  ne₀ := he.ne
  ne₁ x e' := h.flip_ne x.1 (congrArg Subtype.val e')
  comm := IsChainEnd.apply_glue h he
  ne₀₂ := he.ne_glue

/-- A chain stays in one component of the folded surface. -/
theorem flagSetoid_chain {x y : X} (hxy : circleSetoid a c x y) : flagSetoid a b g x y :=
  circleSetoid_le (r := flagSetoid a b g) (flagSetoid_apply₀ a b g) h.flagSetoid_pair hxy

/-- A component after the surgery has at least the Euler characteristic of its connected folded
surface. -/
theorem eulerChar_le_component_of_isConnected [Finite X] (he : h.IsChainEnd e)
    (hc : IsConnected a b g) (k : {x // c x = x}) :
    FlagSurface.eulerChar a b g ≤ FlagSurface.eulerChar (componentPerm₀ e h.keptFlip h.keptGlue k)
      (componentPerm₁ e h.keptFlip h.keptGlue k) (componentPerm₂ e h.keptFlip h.keptGlue k) := by
  classical
  set r₀ := e
  set r₁ := h.keptFlip
  set r₂ := h.keptGlue
  have h₀ := apply_mem_class_iff (flagSetoid_apply₀ r₀ r₁ r₂) k
  have h₁ := apply_mem_class_iff (flagSetoid_apply₁ r₀ r₁ r₂) k
  have h₂ := apply_mem_class_iff (flagSetoid_apply₂ r₀ r₁ r₂) k
  have hrest : IsBorderedSurface (r₀.subtypePerm (apply_mem_compl_iff h₀))
      (r₁.subtypePerm (apply_mem_compl_iff h₁)) (r₂.subtypePerm (apply_mem_compl_iff h₂)) :=
    have hb := IsChainEnd.isBorderedSurface h he
    ⟨fun x => Subtype.ext (hb.invol₀ x.1), fun x => Subtype.ext (hb.invol₁ x.1),
      fun x => Subtype.ext (hb.invol₂ x.1), fun x e' => hb.ne₀ x.1 (congrArg Subtype.val e'),
      fun x e' => hb.ne₁ x.1 (congrArg Subtype.val e'), fun x => Subtype.ext (hb.comm x.1),
      fun x e' => hb.ne₀₂ x.1 (congrArg Subtype.val e')⟩
  have hadd := eulerChar_eq_add h₀ h₁ h₂
  have hcard := NormalSurfaces.card_quotient_eq_add_of_isSaturated (flagSetoid r₀ r₁ r₂)
    (K := Component r₀ r₁ r₂ k) fun x y e' hx => Setoid.trans' (flagSetoid r₀ r₁ r₂) hx e'
  have hle2 := hrest.eulerChar_le_two_mul
  rw [flagSetoid_subtypePerm] at hle2
  have hone : Nat.card (Quotient ((flagSetoid r₀ r₁ r₂).comap
      (Subtype.val : Component r₀ r₁ r₂ k → {x // c x = x}))) = 1 := by
    refine Nat.card_eq_one_iff_unique.2
      ⟨⟨fun p q => ?_⟩, ⟨Quotient.mk _ ⟨k, (flagSetoid r₀ r₁ r₂).refl' k⟩⟩⟩
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    rename_i x y
    exact Quotient.sound (Setoid.trans' (flagSetoid r₀ r₁ r₂) (Setoid.symm' _ x.2) y.2)
  have hall : Nat.card (Quotient (flagSetoid a b g)) = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨⟨fun p q => by
      induction p using Quotient.inductionOn
      induction q using Quotient.inductionOn
      exact Quotient.sound (hc _ _)⟩, ⟨Quotient.mk _ k.1⟩⟩
  have hkey := h.eulerChar_add_le he
  rw [hadd, hcard, hone, hall] at hkey
  unfold componentPerm₀ componentPerm₁ componentPerm₂
  push_cast at hkey
  omega

/-- One component of a folded surface is a folded surface. -/
private theorem isFolding_component (k : X) :
    IsFolding (componentPerm₀ a b g k) (componentPerm₁ a b g k)
      (c.subtypePerm (apply_mem_class_iff h.flagSetoid_pair k) : Perm (Component a b g k))
      (componentPerm₂ a b g k) :=
  { arc_arc := fun x => Subtype.ext (h.arc_arc x.1)
    flip_flip := fun x => Subtype.ext (h.flip_flip x.1)
    pair_pair := fun x => Subtype.ext (h.pair_pair x.1)
    glue_glue := fun x => Subtype.ext (h.glue_glue x.1)
    arc_ne := fun x e' => h.arc_ne x.1 (congrArg Subtype.val e')
    flip_ne := fun x e' => h.flip_ne x.1 (congrArg Subtype.val e')
    arc_glue := fun x => Subtype.ext (h.arc_glue x.1)
    pair_flip := fun x => Subtype.ext (h.pair_flip x.1)
    pair_glue := fun x => Subtype.ext (h.pair_glue x.1)
    pair_ne_flip := fun x e' => h.pair_ne_flip x.1 (congrArg Subtype.val e')
    pair_ne_arc := fun x e' => h.pair_ne_arc x.1 (congrArg Subtype.val e')
    arc_ne_glue := fun x e' => h.arc_ne_glue x.1 (congrArg Subtype.val e')
    fold_arc := fun x hx hf => Subtype.ext (h.fold_arc x.1 (fun e' => hx (Subtype.ext e'))
      (congrArg Subtype.val hf))
    exists_fold := fun x hx => by
      obtain ⟨y, hy, hyf⟩ := h.exists_fold x.1 fun e' => hx (Subtype.ext e')
      have hyY : y ∈ Component a b g k := Setoid.trans' _ x.2
        ((le_sup_right : circleSetoid b g ≤ flagSetoid a b g) hy)
      refine ⟨⟨y, hyY⟩, ?_, Subtype.ext hyf⟩
      rw [show circleSetoid (componentPerm₁ a b g k) (componentPerm₂ a b g k) = _ from
        FlagMove.circleSetoid_subtypePerm
        (apply_mem_class_iff (flagSetoid_apply₁ a b g) k)
        (apply_mem_class_iff (flagSetoid_apply₂ a b g) k)]
      exact hy }

/-- **A component after the surgery has at least the Euler characteristic of the component of the
folded surface in which it lies.** -/
theorem eulerChar_le_component [Finite X] (he : h.IsChainEnd e) (k : {x // c x = x}) :
    FlagSurface.eulerChar (componentPerm₀ a b g k.1) (componentPerm₁ a b g k.1)
        (componentPerm₂ a b g k.1) ≤
      FlagSurface.eulerChar (componentPerm₀ e h.keptFlip h.keptGlue k)
        (componentPerm₁ e h.keptFlip h.keptGlue k) (componentPerm₂ e h.keptFlip h.keptGlue k) := by
  classical
  let Y := Component a b g k.1
  have hc' : ∀ x, c x ∈ Y ↔ x ∈ Y := apply_mem_class_iff h.flagSetoid_pair k.1
  let aY : Perm Y := componentPerm₀ a b g k.1
  let bY : Perm Y := componentPerm₁ a b g k.1
  let gY : Perm Y := componentPerm₂ a b g k.1
  let cY : Perm Y := c.subtypePerm hc'
  have hY : IsFolding aY bY cY gY := isFolding_component h k.1
  -- kept flags of the component
  let emb : {u : Y // cY u = u} → {x // c x = x} := fun u => ⟨u.1.1, congrArg Subtype.val u.2⟩
  have hemb : Function.Injective emb := fun u v e' =>
    Subtype.ext (Subtype.ext (congrArg (fun z : {x // c x = x} => z.1) e'))
  have hrange : ∀ {z : {x // c x = x}}, z.1 ∈ Y → ∃ u, emb u = z := fun {z} hz =>
    ⟨⟨⟨z.1, hz⟩, Subtype.ext z.2⟩, rfl⟩
  have hmem : ∀ u, (e (emb u)).1 ∈ Y := fun u =>
    Setoid.trans' _ u.1.2 (h.flagSetoid_chain (he.chain (emb u)))
  let f : {u : Y // cY u = u} → {u : Y // cY u = u} := fun u =>
    ⟨⟨(e (emb u)).1, hmem u⟩, Subtype.ext (e (emb u)).2⟩
  have hf : Function.Involutive f := fun u => by
    refine hemb ?_
    show e (e (emb u)) = emb u
    exact IsChainEnd.apply_apply h he _
  let eY : Perm {u : Y // cY u = u} := hf.toPerm f
  have heY : ∀ u, emb (eY u) = e (emb u) := fun u => rfl
  have hchain : circleSetoid aY cY = (circleSetoid a c).comap Subtype.val :=
    FlagMove.circleSetoid_subtypePerm (apply_mem_class_iff (flagSetoid_apply₀ a b g) k.1) hc'
  have he' : hY.IsChainEnd eY :=
    { ne := fun u e' => he.ne (emb u) (by rw [← heY, e'])
      chain := fun u => by
        rw [hchain]
        exact he.chain (emb u)
      ne_glue := fun u e' => he.ne_glue (emb u) (by rw [← heY, e']; rfl) }
  have hcY : IsConnected aY bY gY := isConnected_component a b g k.1
  obtain ⟨k', hk'⟩ := hrange (z := k) ((flagSetoid a b g).refl' k.1)
  refine (hY.eulerChar_le_component_of_isConnected he' hcY k').trans_eq ?_
  -- the two components are one
  have hle : flagSetoid eY hY.keptFlip hY.keptGlue ≤
      (flagSetoid e h.keptFlip h.keptGlue).comap emb :=
    flagSetoid_le (fun u => flagSetoid_apply₀ e h.keptFlip h.keptGlue (emb u))
      (fun u => flagSetoid_apply₁ e h.keptFlip h.keptGlue (emb u))
      fun u => flagSetoid_apply₂ e h.keptFlip h.keptGlue (emb u)
  let φ : Component eY hY.keptFlip hY.keptGlue k' → Component e h.keptFlip h.keptGlue k :=
    fun u => ⟨emb u.1, by
      show flagSetoid e h.keptFlip h.keptGlue k (emb u.1)
      rw [← hk']
      exact hle u.2⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨z, hz⟩
    let P : {x // c x = x} → Prop := fun z =>
      ∃ u, emb u = z ∧ flagSetoid eY hY.keptFlip hY.keptGlue k' u
    have hstep : ∀ {σ : Perm {x // c x = x}} {τ : Perm {u : Y // cY u = u}},
        (∀ z, σ (σ z) = z) → (∀ u, emb (τ u) = σ (emb u)) →
        (∀ u, flagSetoid eY hY.keptFlip hY.keptGlue u (τ u)) → ∀ z, P z = P (σ z) := by
      intro σ τ hσ hem hτ z
      refine propext ⟨fun ⟨u, hu, hu'⟩ => ⟨τ u, by rw [hem, hu], Setoid.trans' _ hu' (hτ u)⟩,
        fun ⟨u, hu, hu'⟩ => ⟨τ u, by rw [hem, hu, hσ], Setoid.trans' _ hu' (hτ u)⟩⟩
    have hker : flagSetoid e h.keptFlip h.keptGlue ≤ Setoid.ker P :=
      flagSetoid_le (hstep (IsChainEnd.apply_apply h he) heY (flagSetoid_apply₀ _ _ _))
        (hstep (τ := hY.keptFlip) (fun z => Subtype.ext (h.flip_flip z.1)) (fun _ => rfl)
          (flagSetoid_apply₁ _ _ _))
        (hstep (τ := hY.keptGlue) (fun z => Subtype.ext (h.glue_glue z.1)) (fun _ => rfl)
          (flagSetoid_apply₂ _ _ _))
    obtain ⟨u, hu, hu'⟩ : P z := cast (hker hz) ⟨k', hk', Setoid.refl' _ _⟩
    exact ⟨⟨u, hu'⟩, Subtype.ext hu⟩
  let E := Equiv.ofBijective φ ⟨fun u v e' => Subtype.ext (hemb (congrArg Subtype.val e')), hsurj⟩
  unfold FlagSurface.eulerChar
  rw [numCircles_congr (a := componentPerm₁ eY hY.keptFlip hY.keptGlue k')
      (b := componentPerm₂ eY hY.keptFlip hY.keptGlue k')
      (a' := componentPerm₁ e h.keptFlip h.keptGlue k)
      (b' := componentPerm₂ e h.keptFlip h.keptGlue k) E (fun _ => rfl) fun _ => rfl,
    numCircles_congr (a := componentPerm₀ eY hY.keptFlip hY.keptGlue k')
      (b := componentPerm₂ eY hY.keptFlip hY.keptGlue k')
      (a' := componentPerm₀ e h.keptFlip h.keptGlue k)
      (b' := componentPerm₂ e h.keptFlip h.keptGlue k) E (fun _ => rfl) fun _ => rfl,
    numCircles_congr (a := componentPerm₀ eY hY.keptFlip hY.keptGlue k')
      (b := componentPerm₁ eY hY.keptFlip hY.keptGlue k')
      (a' := componentPerm₀ e h.keptFlip h.keptGlue k)
      (b' := componentPerm₁ e h.keptFlip h.keptGlue k) E (fun _ => rfl) fun _ => rfl]

end IsFolding

namespace PatternedComplex.IsPairRemoval

open Pattern

variable {C : PatternedComplex} {count : Fin C.size → ℕ} {hc : ∀ d, count (C.flip d) = count d}
  {a c g : Perm (Point count)} (h : IsPairRemoval hc a c g)

include h

/-- The points with the gluing of the companion are a folded surface, once every paired point
reaches a fold round its edge. -/
theorem isFolding (hfold : ∀ x, c x ≠ x →
      ∃ y, circleSetoid (reversePoint C.flip C.flip_flip hc) g x y ∧ g y = c y) :
    IsFolding a (reversePoint C.flip C.flip_flip hc) c g where
  arc_arc := h.isArcSystem.arc_arc
  flip_flip := (reversePoint C.flip C.flip_flip hc).symm_apply_apply
  pair_pair := h.pair_pair
  glue_glue := h.glue_glue
  arc_ne := h.arc_ne
  flip_ne x e := C.flip_ne x.1 (by
    rw [← fst_reversePoint C.flip C.flip_flip hc x, e])
  arc_glue := h.arc_glue
  pair_flip := h.pair_flip
  pair_glue := h.pair_glue
  pair_ne_flip x e := C.flip_ne x.1 (by
    rw [← fst_reversePoint C.flip C.flip_flip hc x, ← e, h.fst_pair])
  pair_ne_arc x e := h.isArcSystem.dart_ne x (by rw [← e, h.fst_pair])
  arc_ne_glue := h.arc_ne_glue
  fold_arc := h.fold_arc
  exists_fold := hfold

/-- The arc of the pattern ends its chain. -/
theorem isChainEnd {b' : Perm (Point count)} (hF : IsFolding a b' c g) :
    hF.IsChainEnd h.otherEnd where
  ne x := (h.otherEnd_spec x).1
  chain x := (h.otherEnd_spec x).2
  ne_glue x e := by
    obtain ⟨p, rfl⟩ := (partEquiv fun z => c z = z).surjective x
    exact h.pattern.isBorderedSurface.ne₀₂ p (oldPoint_injective (fun z => c z = z)
      ((h.oldPoint_arc p).trans ((congrArg Subtype.val e).trans (h.oldPoint_gluePoint p).symm)))

omit h in
/-- The points of the component of the folded surface at a point. -/
def foldClass (hc : ∀ d, count (C.flip d) = count d) (a g : Perm (Point count)) (x : Point count) :
    Set (Point count) :=
  Component a (reversePoint C.flip C.flip_flip hc) g x

variable (hfold : ∀ x, c x ≠ x →
    ∃ y, circleSetoid (reversePoint C.flip C.flip_flip hc) g x y ∧ g y = c y)
  {keep : Point h.pattern.count → Prop} (hk : h.pattern.IsPartition keep)

include hfold

/-- A connected part of the pattern lies in one component of the folded surface. -/
theorem part_mem_foldClass (hconn : (part hk).IsConnected) (q₀ q : Point (part hk).count) :
    oldPoint (fun z => c z = z) (oldPoint keep q) ∈
      foldClass hc a g (oldPoint (fun z => c z = z) (oldPoint keep q₀)) := by
  have hF := h.isFolding hfold
  let b := reversePoint C.flip C.flip_flip hc
  let f := fun q : Point (part hk).count => oldPoint (fun z => c z = z) (oldPoint keep q)
  show flagSetoid a b g (f q₀) (f q)
  have hle : flagSetoid (part hk).arc (part hk).flipPoint (part hk).gluePoint ≤
      (flagSetoid a b g).comap f := by
    refine flagSetoid_le (fun x => ?_) (fun x => ?_) fun x => ?_ <;>
      show flagSetoid a b g (f x) (f _)
    · have e' : f ((part hk).arc x) = (h.otherEnd (partEquiv _ (oldPoint keep x))).1 :=
        (congrArg _ (oldPoint_partArc hk x)).trans (h.oldPoint_arc _)
      rw [e']
      exact hF.flagSetoid_chain (h.otherEnd_spec (partEquiv (fun z => c z = z) (oldPoint keep x))).2
    · have e' : f ((part hk).flipPoint x) = b (f x) :=
        (congrArg _ (Pattern.oldPoint_flipPoint hk x)).trans (h.oldPoint_flipPoint _)
      rw [e']
      exact flagSetoid_apply₁ a b g _
    · have e' : f ((part hk).gluePoint x) = g (f x) :=
        (congrArg _ (Pattern.oldPoint_gluePoint hk x)).trans (h.oldPoint_gluePoint _)
      rw [e']
      exact flagSetoid_apply₂ a b g _
  exact hle (hconn.flags q₀ q)

/-- **A connected part of the pattern has at least the Euler characteristic of the component of
the folded surface in which it lies.** -/
theorem eulerChar_le_part (hconn : (part hk).IsConnected) (q₀ : Point (part hk).count) :
    FlagSurface.eulerChar
        (componentPerm₀ a (reversePoint C.flip C.flip_flip hc) g
          (oldPoint (fun z => c z = z) (oldPoint keep q₀)))
        (componentPerm₁ a (reversePoint C.flip C.flip_flip hc) g
          (oldPoint (fun z => c z = z) (oldPoint keep q₀)))
        (componentPerm₂ a (reversePoint C.flip C.flip_flip hc) g
          (oldPoint (fun z => c z = z) (oldPoint keep q₀))) ≤
      (part hk).eulerChar := by
  have hF := h.isFolding hfold
  let e := partEquiv fun z => c z = z
  let k := e (oldPoint keep q₀)
  refine (hF.eulerChar_le_component (h.isChainEnd hF) k).trans_eq ?_
  let f : Point (part hk).count → {x // c x = x} := fun q => e (oldPoint keep q)
  have harc : ∀ q, f ((part hk).arc q) = h.otherEnd (f q) := fun q => Subtype.ext <| by
    exact (congrArg (oldPoint fun z => c z = z) (oldPoint_partArc hk q)).trans (h.oldPoint_arc _)
  have hflip : ∀ q, f ((part hk).flipPoint q) = hF.keptFlip (f q) := fun q => Subtype.ext <| by
    exact (congrArg (oldPoint fun z => c z = z) (Pattern.oldPoint_flipPoint hk q)).trans
      (h.oldPoint_flipPoint _)
  have hglue : ∀ q, f ((part hk).gluePoint q) = hF.keptGlue (f q) := fun q => Subtype.ext <| by
    exact (congrArg (oldPoint fun z => c z = z) (Pattern.oldPoint_gluePoint hk q)).trans
      (h.oldPoint_gluePoint _)
  let S := flagSetoid h.otherEnd hF.keptFlip hF.keptGlue
  have hle : flagSetoid (part hk).arc (part hk).flipPoint (part hk).gluePoint ≤ S.comap f :=
    flagSetoid_le (fun q => by show S (f q) _; rw [harc]; exact flagSetoid_apply₀ _ _ _ _)
      (fun q => by show S (f q) _; rw [hflip]; exact flagSetoid_apply₁ _ _ _ _)
      fun q => by show S (f q) _; rw [hglue]; exact flagSetoid_apply₂ _ _ _ _
  let φ : Point (part hk).count → Component h.otherEnd hF.keptFlip hF.keptGlue k :=
    fun q => ⟨f q, hle (hconn.flags q₀ q)⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨z, hz⟩
    let P : {x // c x = x} → Prop := fun z => ∃ q, f q = z
    have hstep : ∀ {σ : Perm {x // c x = x}} {τ : Point (part hk).count → Point (part hk).count},
        (∀ z, σ (σ z) = z) → (∀ q, f (τ q) = σ (f q)) → ∀ z, P z = P (σ z) :=
      fun {σ τ} hσ hτ z => propext ⟨fun ⟨q, hq⟩ => ⟨τ q, by rw [hτ, hq]⟩,
        fun ⟨q, hq⟩ => ⟨τ q, by rw [hτ, hq, hσ]⟩⟩
    have hker : S ≤ Setoid.ker P :=
      flagSetoid_le (hstep (IsFolding.IsChainEnd.apply_apply hF (h.isChainEnd hF)) harc)
        (hstep (fun z => Subtype.ext (hF.flip_flip z.1)) hflip)
        (hstep (fun z => Subtype.ext (hF.glue_glue z.1)) hglue)
    obtain ⟨q, hq⟩ : P z := cast (hker hz) ⟨q₀, rfl⟩
    exact ⟨q, Subtype.ext hq⟩
  let E : Point (part hk).count ≃ Component h.otherEnd hF.keptFlip hF.keptGlue k :=
    Equiv.ofBijective φ ⟨fun p q e' => oldPoint_injective keep
      (e.injective (congrArg Subtype.val e')), hsurj⟩
  unfold Pattern.eulerChar FlagSurface.eulerChar
  rw [numCircles_congr (a := (part hk).flipPoint) (b := (part hk).gluePoint)
      (a' := componentPerm₁ h.otherEnd hF.keptFlip hF.keptGlue k)
      (b' := componentPerm₂ h.otherEnd hF.keptFlip hF.keptGlue k) E
      (fun q => Subtype.ext (hflip q)) fun q => Subtype.ext (hglue q),
    numCircles_congr (a := (part hk).arc) (b := (part hk).gluePoint)
      (a' := componentPerm₀ h.otherEnd hF.keptFlip hF.keptGlue k)
      (b' := componentPerm₂ h.otherEnd hF.keptFlip hF.keptGlue k) E
      (fun q => Subtype.ext (harc q)) fun q => Subtype.ext (hglue q),
    numCircles_congr (a := (part hk).arc) (b := (part hk).flipPoint)
      (a' := componentPerm₀ h.otherEnd hF.keptFlip hF.keptGlue k)
      (b' := componentPerm₁ h.otherEnd hF.keptFlip hF.keptGlue k) E
      (fun q => Subtype.ext (harc q)) fun q => Subtype.ext (hflip q)]

/-- A connected part crosses no more marks than its component of the folded surface has points
left in place at them. -/
theorem crossings_part_le (hconn : (part hk).IsConnected) (q₀ : Point (part hk).count) :
    2 * (part hk).crossings ≤ Nat.card {x // x ∈ foldClass hc a g
        (oldPoint (fun z => c z = z) (oldPoint keep q₀)) ∧
      c x = x ∧ C.mark x.1 = true ∧ C.kind x.1 = .lake} := by
  classical
  rw [two_mul_crossings]
  have hcard : ∑ d with C.mark d ∧ C.kind d = .lake, (part hk).count d =
      Nat.card {q : Point (part hk).count // C.mark q.1 = true ∧ C.kind q.1 = .lake} := by
    rw [Nat.card_congr (Equiv.subtypeSigmaEquiv (fun d => Fin ((part hk).count d))
      fun d => C.mark d = true ∧ C.kind d = .lake), Nat.card_sigma]
    rw [Finset.sum_subtype (F := inferInstance) (p := fun d => C.mark d = true ∧ C.kind d = .lake)
      _ (by simp)]
    simp
  rw [hcard]
  refine Nat.card_le_card_of_injective (fun q => ⟨oldPoint (fun z => c z = z) (oldPoint keep q.1),
    h.part_mem_foldClass hfold hk hconn q₀ q.1,
    keep_oldPoint (fun z => c z = z) (oldPoint keep q.1), q.2⟩) fun p q e => ?_
  exact Subtype.ext (oldPoint_injective keep
    (oldPoint_injective (fun z => c z = z) (congrArg Subtype.val e)))

omit hfold in
/-- **Removing pairs of opposite signs keeps the signed numbers.** -/
theorem signedCount_pattern (s : Point count → Bool) (hs : ∀ x, c x ≠ x → s (c x) = !s x)
    (d : Fin C.size) :
    h.pattern.signedCount (s ∘ oldPoint fun z => c z = z) d =
      ∑ i : Fin (count d), sideSign (s ⟨d, i⟩) := by
  classical
  let K : Finset (Fin (count d)) := keptNumbers (fun z => c z = z) d
  have hkept : ∑ i : Fin (partCount (fun z => c z = z) d),
      sideSign (s (oldPoint (fun z => c z = z) ⟨d, i⟩)) = ∑ i ∈ K, sideSign (s ⟨d, i⟩) := by
    show ∑ i : Fin (partCount (fun z => c z = z) d),
      sideSign (s ⟨d, K.orderEmbOfFin rfl i⟩) = _
    conv_rhs => rw [← Finset.image_orderEmbOfFin_univ K rfl,
      Finset.sum_image fun a _ b _ e => (K.orderEmbOfFin rfl).injective e]
    rfl
  have hrest : ∑ i ∈ Finset.univ.filter (fun i : Fin (count d) => c ⟨d, i⟩ ≠ ⟨d, i⟩),
      sideSign (s ⟨d, i⟩) = 0 := by
    let τ : Fin (count d) → Fin (count d) := fun i =>
      Fin.cast (congrArg count (h.fst_pair ⟨d, i⟩)) (c ⟨d, i⟩).2
    have hτ : ∀ i, (⟨d, τ i⟩ : Point count) = c ⟨d, i⟩ := fun i =>
      Point.ext_val (h.fst_pair ⟨d, i⟩).symm rfl
    refine Finset.sum_involution (fun i _ => τ i) (fun i hi => ?_) (fun i hi _ e => ?_)
      (fun i hi => ?_) fun i _ => ?_
    · rw [Finset.mem_filter] at hi
      rw [hτ, hs _ hi.2]
      cases s ⟨d, i⟩ <;> simp [sideSign]
    · rw [Finset.mem_filter] at hi
      exact hi.2 (by rw [← hτ, e])
    · rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hτ, h.pair_pair]
      exact Ne.symm hi.2
    · refine eq_of_heq (Sigma.mk.inj (?_ : (⟨d, τ (τ i)⟩ : Point count) = ⟨d, i⟩)).2
      rw [hτ, hτ, h.pair_pair]
  show ∑ i : Fin (partCount (fun z => c z = z) d),
    sideSign (s (oldPoint (fun z => c z = z) ⟨d, i⟩)) = _
  rw [hkept, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (count d) => c ⟨d, i⟩ = ⟨d, i⟩), hrest, add_zero]
  exact Finset.sum_congr (Finset.ext fun i => by simp [K, keptNumbers]) fun _ _ => rfl

end PatternedComplex.IsPairRemoval

end NormalSurfaces.Knottedness
