/-
A crossed pairing that is a relative Deligne product is universal.
-/
import Canon.Lemmas.TensorCat.InducedTransformationExistence
import Canon.Lemmas.TensorCat.Suspension.Balanced

/-!
# Relative Deligne products are universal pairings

When the balanced functor of a crossed pairing `p` is a relative Deligne product, a module
transformation out of the product is prescribed on the values of `p`, and a crossed pairing `q`
gives a right exact functor on the product whose lineators are found on the values of `p`. So `p`
is universal among crossed pairings.

## Main results

* `TensorCat.Suspension.isUniversal_of_isRelativeDeligneProduct`: universality.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxRightLinear

noncomputable section

namespace TensorCat.Suspension

open CategoryTheory.SemisimpleModuleCat

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopLeftAction

variable {X Y P T : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ}

omit [BraidedCategory B] in
/-- A 1-morphism of `Mod(A)` is right exact linear. -/
theorem isRightExactLinear_hom (F : P ⟶ T) : IsRightExactLinear k F.functor :=
  let ⟨h₁, h₂, h₃⟩ := F.isRightExactLinear
  ⟨h₁, h₂, h₃⟩

omit [BraidedCategory B] in
/-- The action of an object is right exact linear. -/
theorem isRightExactLinear_actionRight (T : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ)
    (c : Bᴹᵒᵖ) : IsRightExactLinear k (actionRight T.carrier c) :=
  let ⟨h₁, h₂, h₃⟩ := isRightExactLinear_of_map (k := k) (A := Bᴹᵒᵖ) (M := T) (N := T)
    (actionRight T.carrier c) fun f g r => by
      change (f + r • g) ⊵ᵣ c = f ⊵ᵣ c + r • g ⊵ᵣ c
      rw [IsLinearRightAction.add_actionHomLeft (k := k),
        IsLinearRightAction.smul_actionHomLeft (k := k)]
  ⟨h₁, h₂, h₃⟩

variable {p : Pairing X Y P} {q : Pairing X Y T}

/-- The first lineator passes the isomorphism moving `d`, with the exchange on the other
side. -/
theorem lin_balIso (hq : q.Crossed) (x : X.carrier) (c d : Bᴹᵒᵖ) (y : Y.carrier) :
    (q.lin (.inl ()) (x ⊙ᵣ d, y) c).hom ≫ (balIso q x d y).hom ⊵ᵣ c =
      q.functor.map (X := ((x ⊙ᵣ d) ⊙ᵣ c, y)) (Y := ((x ⊙ᵣ c) ⊙ᵣ d, y))
          ((swap x c d).inv, 𝟙 y) ≫
        (balIso q (x ⊙ᵣ c) d y).hom ≫ (q.lin (.inl ()) (x, y ⊙ᵣ d) c).hom := by
  have h := map_pair_comp q (swap x c d).inv (swap x c d).hom (𝟙 y) (𝟙 y)
  rw [Iso.inv_hom_id, Category.id_comp] at h
  rw [balIso_lin hq, ← reassoc_of% h]
  exact (congrArg (· ≫ _) (q.functor.map_id (((x ⊙ᵣ d) ⊙ᵣ c, y) : X.carrier × Y.carrier))).trans
    (Category.id_comp _) |>.symm

omit [BraidedCategory B] in
/-- The value of the balanced functor of a pairing on a pair of morphisms. -/
theorem map_fst_snd {x x' : X.carrier} {y y' : Y.carrier} (f : x ⟶ x') (g : y ⟶ y') :
    q.functor.map (X := (x, y)) (Y := (x', y)) (f, 𝟙 y) ≫
        q.functor.map (X := (x', y)) (Y := (x', y')) (𝟙 x', g) =
      q.functor.map (X := (x, y)) (Y := (x', y')) (f, g) := by
  rw [← map_pair_comp, Category.comp_id, Category.id_comp]

/-- Two squares with the same edge give the square of the composite around them. -/
theorem comm_of_lineators {D : Type*} [Category D] {a a' b b' w w' z z' : D} (l : a ⟶ w)
    (r : b ≅ w) (l' : a' ⟶ w') (r' : b' ≅ w') (d' : w' ≅ z') {d : w ⟶ z} {m : z ⟶ z'}
    {ta : a ⟶ a'} {tb : b ⟶ b'} (hl : ta ≫ l' ≫ d'.hom = (l ≫ d) ≫ m)
    (hr : tb ≫ r'.hom ≫ d'.hom = (r.hom ≫ d) ≫ m) :
    (l ≫ r.inv) ≫ tb = ta ≫ l' ≫ r'.inv := by
  rw [← cancel_mono (r'.hom ≫ d'.hom)]
  simp [hr, hl]

/-- Natural families out of the product that agree on the values of the pairing are equal. -/
private theorem eq_of_naturality (hp : p.Crossed)
    (h : letI := braidedRightAction B X.carrier
      IsRelativeDeligneProduct k (balancedOfPairing p hp))
    {H H' : P.carrier ⥤ T.carrier} (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H')
    {a b : ∀ t : P.carrier, H.obj t ⟶ H'.obj t}
    (ha : ∀ {s s' : P.carrier} (f : s ⟶ s'), H.map f ≫ a s' = a s ≫ H'.map f)
    (hb : ∀ {s s' : P.carrier} (f : s ⟶ s'), H.map f ≫ b s' = b s ≫ H'.map f)
    (hab : ∀ (x : X.carrier) (y : Y.carrier),
      a (p.functor.obj (x, y)) = b (p.functor.obj (x, y))) (t : P.carrier) : a t = b t := by
  let act := braidedRightAction B X.carrier
  let η : H ⟶ H' := { app := a, naturality := fun _ _ f => ha f }
  let θ : H ⟶ H' := { app := b, naturality := fun _ _ f => hb f }
  have hηθ : η = θ := h.natTrans_ext (IsLocallyFinite.abelian (k := k) (C := T.carrier)) hH hH'
    fun x y => hab x y
  exact congrArg (fun ξ : H ⟶ H' => ξ.app t) hηθ

section Lift

variable (hp : p.Crossed) (hq : q.Crossed) (G : P.carrier ⥤ T.carrier)
  (hG : IsRightExactLinear k G)
  (e : ∀ (x : X.carrier) (y : Y.carrier), G.obj (p.functor.obj (x, y)) ≅ q.functor.obj (x, y))
  (he : ∀ {x x' : X.carrier} {y y' : Y.carrier} (f : x ⟶ x') (g : y ⟶ y'),
    G.map (p.functor.map (X := (x, y)) (Y := (x', y')) (f, g)) ≫ (e x' y').hom =
      (e x y).hom ≫ q.functor.map (X := (x, y)) (Y := (x', y')) (f, g))
  (heb : ∀ (x : X.carrier) (c : Bᴹᵒᵖ) (y : Y.carrier),
    G.map (balIso p x c y).hom ≫ (e x (y ⊙ᵣ c)).hom =
      (e (x ⊙ᵣ c) y).hom ≫ (balIso q x c y).hom)

/-- The lineator of an induced functor on the values of the pairing. -/
def slotIso (x : X.carrier) (y : Y.carrier) (c : Bᴹᵒᵖ) :
    G.obj (p.functor.obj (x, y) ⊙ᵣ c) ≅ G.obj (p.functor.obj (x, y)) ⊙ᵣ c :=
  G.mapIso (p.lin (.inl ()) (x, y) c).symm ≪≫ e (x ⊙ᵣ c) y ≪≫ q.lin (.inl ()) (x, y) c ≪≫
    (actionRight T.carrier c).mapIso (e x y).symm

omit [BraidedCategory B] in
theorem slotIso_hom (x : X.carrier) (y : Y.carrier) (c : Bᴹᵒᵖ) :
    G.map (p.lin (.inl ()) (x, y) c).hom ≫ (slotIso G e x y c).hom ≫ (e x y).hom ⊵ᵣ c =
      (e (x ⊙ᵣ c) y).hom ≫ (q.lin (.inl ()) (x, y) c).hom := by
  change G.map _ ≫ (G.map _ ≫ (e (x ⊙ᵣ c) y).hom ≫ (q.lin (.inl ()) (x, y) c).hom ≫
    (e x y).inv ⊵ᵣ c) ≫ _ = _
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.symm_hom]
  erw [Iso.hom_inv_id]
  simp [← MonoidalRightAction.comp_actionHomLeft]

variable (h : letI := braidedRightAction B X.carrier
  IsRelativeDeligneProduct k (balancedOfPairing p hp))

include hq hG he heb h

/-- The lineators on the values of the pairing extend to the product. -/
theorem exists_lineator (c : Bᴹᵒᵖ) :
    ∃ ε : ∀ t : P.carrier, G.obj (t ⊙ᵣ c) ≅ G.obj t ⊙ᵣ c,
      (∀ {t t' : P.carrier} (f : t ⟶ t'),
        G.map (f ⊵ᵣ c) ≫ (ε t').hom = (ε t).hom ≫ G.map f ⊵ᵣ c) ∧
      ∀ (x : X.carrier) (y : Y.carrier),
        (ε (p.functor.obj (x, y))).hom = (slotIso G e x y c).hom := by
  let act := braidedRightAction B X.carrier
  obtain ⟨φ, hφ⟩ := h.exists_iso (IsLocallyFinite.abelian (k := k) (C := T.carrier))
    (H := actionRight P.carrier c ⋙ G) (H' := G ⋙ actionRight T.carrier c)
    ((isRightExactLinear_actionRight P c).comp hG)
    (hG.comp (isRightExactLinear_actionRight T c)) (fun x y => slotIso G e x y c)
    (fun {x x' y y'} f g => by
      change G.map ((p.functor.map (X := (x, y)) (Y := (x', y)) (f, 𝟙 y) ≫
          p.functor.map (X := (x', y)) (Y := (x', y')) (𝟙 x', g)) ⊵ᵣ c) ≫ _ =
        (slotIso G e x y c).hom ≫ G.map (p.functor.map (X := (x, y)) (Y := (x', y)) (f, 𝟙 y) ≫
          p.functor.map (X := (x', y)) (Y := (x', y')) (𝟙 x', g)) ⊵ᵣ c
      rw [map_fst_snd, ← cancel_epi (G.map (p.lin (.inl ()) (x, y) c).hom),
        ← cancel_mono ((e x' y').hom ⊵ᵣ c)]
      simp only [Category.assoc]
      have hpn := p.lin_natural (.inl ()) (i := (x, y)) (i' := (x', y')) (f, g) c
      have hqn := q.lin_natural (.inl ()) (i := (x, y)) (i' := (x', y')) (f, g) c
      rw [← MonoidalRightAction.comp_actionHomLeft, he,
        MonoidalRightAction.comp_actionHomLeft, reassoc_of% slotIso_hom G e x y c,
        ← G.map_comp_assoc]
      erw [← hpn]
      rw [G.map_comp, Category.assoc]
      erw [slotIso_hom, ← hqn]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (he (f ⊵ᵣ c) g)).trans (Category.assoc _ _ _)))
    (fun x b y => by
      change G.map ((balIso p x (mop b) y).hom ⊵ᵣ c) ≫ (slotIso G e x (y ⊙ᵣ mop b) c).hom =
        (slotIso G e (x ⊙ᵣ mop b) y c).hom ≫ G.map (balIso p x (mop b) y).hom ⊵ᵣ c
      rw [← cancel_epi (G.map (p.lin (.inl ()) (x ⊙ᵣ mop b, y) c).hom),
        ← cancel_mono ((e x (y ⊙ᵣ mop b)).hom ⊵ᵣ c)]
      simp only [Category.assoc]
      rw [← MonoidalRightAction.comp_actionHomLeft, heb,
        MonoidalRightAction.comp_actionHomLeft, reassoc_of% slotIso_hom G e (x ⊙ᵣ mop b) y c,
        lin_balIso hq, ← G.map_comp_assoc, lin_balIso hp]
      simp only [G.map_comp, Category.assoc]
      rw [slotIso_hom, reassoc_of% (heb (x ⊙ᵣ c) (mop b) y)]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (he (swap x c (mop b)).inv (𝟙 y))).trans (Category.assoc _ _ _)))
  exact ⟨fun t => φ.app t, fun f => φ.hom.naturality f, hφ⟩

/-- An induced functor is a 1-morphism that restricts to the pairing it was induced from. -/
theorem lifts_of_induced : p.Lifts q := by
  choose ε εn εp using exists_lineator hp hq G hG e he heb h
  let act := braidedRightAction B X.carrier
  have hl : ∀ {t t' : P.carrier} (f g : t ⟶ t') (r : k),
      G.map (f + r • g) = G.map f + r • G.map g := fun f g r => by
    obtain ⟨_, _, _⟩ := hG
    simp
  have hnat : ∀ (t : P.carrier) {c c' : Bᴹᵒᵖ} (g : c ⟶ c'),
      G.map (t ⊴ᵣ g) ≫ (ε c' t).hom = (ε c t).hom ≫ G.obj t ⊴ᵣ g := fun t c c' g => by
    refine eq_of_naturality hp h
      ((isRightExactLinear_actionRight P c).comp hG)
      (hG.comp (isRightExactLinear_actionRight T c'))
      (a := fun t => G.map (t ⊴ᵣ g) ≫ (ε c' t).hom)
      (b := fun t => (ε c t).hom ≫ G.obj t ⊴ᵣ g)
      (fun {s s'} f => by
        change G.map (f ⊵ᵣ c) ≫ G.map (s' ⊴ᵣ g) ≫ _ =
          (G.map (s ⊴ᵣ g) ≫ _) ≫ G.map f ⊵ᵣ c'
        rw [Category.assoc, ← εn, ← G.map_comp_assoc, ← G.map_comp_assoc, action_exchange])
      (fun {s s'} f => by
        change G.map (f ⊵ᵣ c) ≫ (ε c s').hom ≫ G.obj s' ⊴ᵣ g =
          ((ε c s).hom ≫ G.obj s ⊴ᵣ g) ≫ G.map f ⊵ᵣ c'
        rw [reassoc_of% εn c f, Category.assoc, action_exchange])
      (fun x y => ?_) t
    change G.map (p.functor.obj (x, y) ⊴ᵣ g) ≫ (ε c' (p.functor.obj (x, y))).hom =
      (ε c (p.functor.obj (x, y))).hom ≫ G.obj (p.functor.obj (x, y)) ⊴ᵣ g
    rw [εp, εp, ← cancel_epi (G.map (p.lin (.inl ()) (x, y) c).hom),
      ← cancel_mono ((e x y).hom ⊵ᵣ c')]
    simp only [Category.assoc]
    rw [action_exchange, reassoc_of% slotIso_hom G e x y c, ← G.map_comp_assoc]
    erw [← p.lin_naturalA (.inl ()) (x, y) g]
    rw [G.map_comp, Category.assoc]
    erw [slotIso_hom, ← q.lin_naturalA (.inl ()) (x, y) g]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (he (x ⊴ᵣ g) (𝟙 y))).trans (Category.assoc _ _ _))
  let F : P ⟶ T := homMk G (fun t c => ε c t) hnat (fun f c => εn c f)
    (fun t c c' => ?_) (fun t => ?_) hl
  · refine ⟨F, ⟨Multi.isoMk (NatIso.ofComponents (fun i => e i.1 i.2)
      fun {i j} f => he f.1 f.2) ?_⟩⟩
    rintro (_ | _) ⟨x, y⟩ c
    · change (e (x ⊙ᵣ c) y).hom ≫ (q.lin (.inl ()) (x, y) c).hom =
        (G.map (p.lin (.inl ()) (x, y) c).hom ≫ (ε c (p.functor.obj (x, y))).hom) ≫
          (e x y).hom ⊵ᵣ c
      rw [εp, Category.assoc, slotIso_hom]
    · change (e x (y ⊙ᵣ c)).hom ≫ (q.lin (.inr ()) (x, y) c).hom =
        (G.map (p.lin (.inr ()) (x, y) c).hom ≫ (ε c (p.functor.obj (x, y))).hom) ≫
          (e x y).hom ⊵ᵣ c
      rw [εp, ← cancel_epi (G.map (balIso p x c y).hom), Category.assoc, reassoc_of% heb,
        ← G.map_comp_assoc, balIso_hom q, balIso_hom p, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Iso.inv_hom_id, Category.comp_id, Category.comp_id, slotIso_hom]
  · have ha : ∀ {s s' : P.carrier} (f : s ⟶ s'), G.map (f ⊵ᵣ (c ⊗ c')) ≫
          (ε (c ⊗ c') s').hom ≫ (αᵣ (G.obj s') c c').hom =
        ((ε (c ⊗ c') s).hom ≫ (αᵣ (G.obj s) c c').hom) ≫ (G.map f ⊵ᵣ c) ⊵ᵣ c' := fun f => by
      rw [reassoc_of% εn (c ⊗ c') f, actionHomLeft_tensor]
      simp
    have hb : ∀ {s s' : P.carrier} (f : s ⟶ s'), G.map (f ⊵ᵣ (c ⊗ c')) ≫
          G.map (αᵣ s' c c').hom ≫ (ε c' (s' ⊙ᵣ c)).hom ≫ (ε c s').hom ⊵ᵣ c' =
        (G.map (αᵣ s c c').hom ≫ (ε c' (s ⊙ᵣ c)).hom ≫ (ε c s).hom ⊵ᵣ c') ≫
          (G.map f ⊵ᵣ c) ⊵ᵣ c' := fun f => by
      simp only [Category.assoc]
      rw [← MonoidalRightAction.comp_actionHomLeft, ← εn,
        MonoidalRightAction.comp_actionHomLeft, ← reassoc_of% εn c' (f ⊵ᵣ c),
        ← G.map_comp_assoc, ← G.map_comp_assoc, actionHomLeft_tensor]
      simp
    refine eq_of_naturality hp h
      ((isRightExactLinear_actionRight P (c ⊗ c')).comp hG)
      ((hG.comp (isRightExactLinear_actionRight T c)).comp
        (isRightExactLinear_actionRight T c'))
      (a := fun t => (ε (c ⊗ c') t).hom ≫ (αᵣ (G.obj t) c c').hom)
      (b := fun t => G.map (αᵣ t c c').hom ≫ (ε c' (t ⊙ᵣ c)).hom ≫ (ε c t).hom ⊵ᵣ c')
      (fun f => ha f) (fun f => hb f)
      (fun x y => ?_) t
    change (ε (c ⊗ c') (p.functor.obj (x, y))).hom ≫
        (αᵣ (G.obj (p.functor.obj (x, y))) c c').hom =
      G.map (αᵣ (p.functor.obj (x, y)) c c').hom ≫ (ε c' (p.functor.obj (x, y) ⊙ᵣ c)).hom ≫
        (ε c (p.functor.obj (x, y))).hom ⊵ᵣ c'
    rw [εp, εp, ← cancel_epi (G.map (p.lin (.inl ()) (x, y) (c ⊗ c')).hom),
      ← cancel_mono (((e x y).hom ⊵ᵣ c) ⊵ᵣ c')]
    have hpa : (p.lin (.inl ()) (x, y) (c ⊗ c')).hom ≫ (αᵣ (p.functor.obj (x, y)) c c').hom =
        p.functor.map (X := (x ⊙ᵣ (c ⊗ c'), y)) (Y := ((x ⊙ᵣ c) ⊙ᵣ c', y))
            ((αᵣ x c c').hom, 𝟙 y) ≫
          (p.lin (.inl ()) (x ⊙ᵣ c, y) c').hom ≫ (p.lin (.inl ()) (x, y) c).hom ⊵ᵣ c' :=
      p.lin_assoc (.inl ()) (x, y) c c'
    have hqa : (q.lin (.inl ()) (x, y) (c ⊗ c')).hom ≫ (αᵣ (q.functor.obj (x, y)) c c').hom =
        q.functor.map (X := (x ⊙ᵣ (c ⊗ c'), y)) (Y := ((x ⊙ᵣ c) ⊙ᵣ c', y))
            ((αᵣ x c c').hom, 𝟙 y) ≫
          (q.lin (.inl ()) (x ⊙ᵣ c, y) c').hom ≫ (q.lin (.inl ()) (x, y) c).hom ⊵ᵣ c' :=
      q.lin_assoc (.inl ()) (x, y) c c'
    simp only [Category.assoc]
    have hα : (αᵣ (G.obj (p.functor.obj (x, y))) c c').hom ≫ ((e x y).hom ⊵ᵣ c) ⊵ᵣ c' =
        (e x y).hom ⊵ᵣ (c ⊗ c') ≫ (αᵣ (q.functor.obj (x, y)) c c').hom := by
      rw [actionHomLeft_tensor]
      simp
    rw [hα, reassoc_of% slotIso_hom G e x y (c ⊗ c'), hqa, ← G.map_comp_assoc, hpa,
      G.map_comp, G.map_comp, Category.assoc, Category.assoc, reassoc_of% εn c',
      ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
      slotIso_hom, εp, MonoidalRightAction.comp_actionHomLeft]
    erw [reassoc_of% slotIso_hom G e (x ⊙ᵣ c) y c', reassoc_of% he]
  · have ha : ∀ {s s' : P.carrier} (f : s ⟶ s'),
        G.map (f ⊵ᵣ 𝟙_ Bᴹᵒᵖ) ≫ (ε (𝟙_ Bᴹᵒᵖ) s').hom ≫ (ρᵣ (G.obj s')).hom =
          ((ε (𝟙_ Bᴹᵒᵖ) s).hom ≫ (ρᵣ (G.obj s)).hom) ≫ G.map f := fun f => by
      rw [reassoc_of% εn (𝟙_ Bᴹᵒᵖ) f, ← actionUnitIso_hom_naturality, Category.assoc]
    have hb : ∀ {s s' : P.carrier} (f : s ⟶ s'),
        G.map (f ⊵ᵣ 𝟙_ Bᴹᵒᵖ) ≫ G.map (ρᵣ s').hom = G.map (ρᵣ s).hom ≫ G.map f := fun f => by
      rw [← G.map_comp, ← G.map_comp, ← actionUnitIso_hom_naturality]
    refine eq_of_naturality hp h
      ((isRightExactLinear_actionRight P (𝟙_ Bᴹᵒᵖ)).comp hG) hG
      (a := fun t => (ε (𝟙_ Bᴹᵒᵖ) t).hom ≫ (ρᵣ (G.obj t)).hom)
      (b := fun t => G.map (ρᵣ t).hom)
      (fun f => ha f) (fun f => hb f)
      (fun x y => ?_) t
    change (ε (𝟙_ Bᴹᵒᵖ) (p.functor.obj (x, y))).hom ≫ (ρᵣ (G.obj (p.functor.obj (x, y)))).hom =
      G.map (ρᵣ (p.functor.obj (x, y))).hom
    have hpu : (p.lin (.inl ()) (x, y) (𝟙_ Bᴹᵒᵖ)).hom ≫ (ρᵣ (p.functor.obj (x, y))).hom =
        p.functor.map (X := (x ⊙ᵣ 𝟙_ Bᴹᵒᵖ, y)) (Y := (x, y)) ((ρᵣ x).hom, 𝟙 y) :=
      p.lin_unit (.inl ()) (x, y)
    have hqu : (q.lin (.inl ()) (x, y) (𝟙_ Bᴹᵒᵖ)).hom ≫ (ρᵣ (q.functor.obj (x, y))).hom =
        q.functor.map (X := (x ⊙ᵣ 𝟙_ Bᴹᵒᵖ, y)) (Y := (x, y)) ((ρᵣ x).hom, 𝟙 y) :=
      q.lin_unit (.inl ()) (x, y)
    rw [εp, ← cancel_epi (G.map (p.lin (.inl ()) (x, y) (𝟙_ Bᴹᵒᵖ)).hom), ← G.map_comp, hpu,
      ← cancel_mono (e x y).hom, he, ← hqu]
    simp only [Category.assoc]
    rw [actionUnitIso_hom_naturality, reassoc_of% slotIso_hom G e x y (𝟙_ Bᴹᵒᵖ)]

end Lift

/-- The abelian structure over a given preadditive structure that underlies one. -/
private abbrev abelianOfExists {C : Type u} [Category.{v} C] [pre : Preadditive C]
    (h : ∃ a : Abelian C, a.toPreadditive = pre) : Abelian C where
  toPreadditive := pre
  normalMonoOfMono := by
    obtain ⟨a, rfl⟩ := h
    exact fun f _ => a.normalMonoOfMono f
  normalEpiOfEpi := by
    obtain ⟨a, rfl⟩ := h
    exact fun f _ => a.normalEpiOfEpi f
  has_finite_products := by
    obtain ⟨a, rfl⟩ := h
    exact a.has_finite_products
  has_kernels := by
    obtain ⟨a, rfl⟩ := h
    exact a.has_kernels
  has_cokernels := by
    obtain ⟨a, rfl⟩ := h
    exact a.has_cokernels

/-- **A crossed pairing whose balanced functor is a relative Deligne product is universal.** -/
theorem isUniversal_of_isRelativeDeligneProduct (hp : p.Crossed)
    (h : letI := braidedRightAction B X.carrier
      IsRelativeDeligneProduct k (balancedOfPairing p hp)) : p.IsUniversal where
  crossed := hp
  dense :=
    letI := braidedRightAction B X.carrier
    { faithful := fun T => ⟨fun {F F'} {η θ} hηθ => Subtype.ext
        (h.natTrans_ext (IsLocallyFinite.abelian (k := k) (C := T.carrier)) (isRightExactLinear_hom F)
          (isRightExactLinear_hom F') fun x y =>
            congrArg (fun t : Multi.pushObj F p ⟶ Multi.pushObj F' p => t.nat.app (x, y)) hηθ)⟩
      full := fun T => ⟨fun {F F'} t => by
        let act := braidedRightAction B X.carrier
        obtain ⟨φ, hφ⟩ := h.exists_natTrans (IsLocallyFinite.abelian (k := k) (C := T.carrier))
          (isRightExactLinear_hom F) (isRightExactLinear_hom F') (fun x y => t.nat.app (x, y))
          (fun {x x' y y'} f g => by
            change F.functor.map (p.functor.map (X := (x, y)) (Y := (x', y)) (f, 𝟙 y) ≫
                p.functor.map (X := (x', y)) (Y := (x', y')) (𝟙 x', g)) ≫ t.nat.app (x', y') =
              t.nat.app (x, y) ≫ F'.functor.map (p.functor.map (X := (x, y)) (Y := (x', y)) (f, 𝟙 y) ≫
                p.functor.map (X := (x', y)) (Y := (x', y')) (𝟙 x', g))
            rw [map_fst_snd]
            exact t.nat.naturality (X := (x, y)) (Y := (x', y')) (f, g))
          (fun x b y => by
            change F.functor.map (balIso p x (mop b) y).hom ≫ t.nat.app (x, y ⊙ᵣ mop b) =
              t.nat.app (x ⊙ᵣ mop b, y) ≫ F'.functor.map (balIso p x (mop b) y).hom
            have hl : t.nat.app (x ⊙ᵣ mop b, y) ≫
                  F'.functor.map (p.lin (.inl ()) (x, y) (mop b)).hom ≫ δᵣ F'.functor _ _ =
                (F.functor.map (p.lin (.inl ()) (x, y) (mop b)).hom ≫ δᵣ F.functor _ _) ≫
                  t.nat.app (x, y) ⊵ᵣ mop b :=
              t.comm (.inl ()) (x, y) (mop b)
            have hr : t.nat.app (x, y ⊙ᵣ mop b) ≫
                  F'.functor.map (p.lin (.inr ()) (x, y) (mop b)).hom ≫ δᵣ F'.functor _ _ =
                (F.functor.map (p.lin (.inr ()) (x, y) (mop b)).hom ≫ δᵣ F.functor _ _) ≫
                  t.nat.app (x, y) ⊵ᵣ mop b :=
              t.comm (.inr ()) (x, y) (mop b)
            rw [balIso_hom, Functor.map_comp, Functor.map_comp]
            exact comm_of_lineators (F.functor.map (p.lin (.inl ()) (x, y) (mop b)).hom)
              (F.functor.mapIso (p.lin (.inr ()) (x, y) (mop b)))
              (F'.functor.map (p.lin (.inl ()) (x, y) (mop b)).hom)
              (F'.functor.mapIso (p.lin (.inr ()) (x, y) (mop b)))
              (lineator F' (p.functor.obj (x, y)) (mop b)) hl hr)
        refine ⟨hom₂Mk φ fun s c => ?_, Multi.hom_ext fun i => hφ i.1 i.2⟩
        refine eq_of_naturality hp h
          ((isRightExactLinear_actionRight P c).comp (isRightExactLinear_hom F))
          ((isRightExactLinear_hom F').comp (isRightExactLinear_actionRight T c))
          (a := fun s => φ.app (s ⊙ᵣ c) ≫ δᵣ F'.functor s c)
          (b := fun s => δᵣ F.functor s c ≫ φ.app s ⊵ᵣ c)
          (fun {s s'} f => by
            change F.functor.map (f ⊵ᵣ c) ≫ φ.app (s' ⊙ᵣ c) ≫ δᵣ F'.functor s' c =
              (φ.app (s ⊙ᵣ c) ≫ δᵣ F'.functor s c) ≫ F'.functor.map f ⊵ᵣ c
            rw [φ.naturality_assoc, δᵣ_naturality_left, Category.assoc])
          (fun {s s'} f => by
            change F.functor.map (f ⊵ᵣ c) ≫ δᵣ F.functor s' c ≫ φ.app s' ⊵ᵣ c =
              (δᵣ F.functor s c ≫ φ.app s ⊵ᵣ c) ≫ F'.functor.map f ⊵ᵣ c
            rw [δᵣ_naturality_left_assoc, Category.assoc,
              ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
              φ.naturality])
          (fun x y => ?_) s
        change φ.app (p.functor.obj (x, y) ⊙ᵣ c) ≫ δᵣ F'.functor (p.functor.obj (x, y)) c =
          δᵣ F.functor (p.functor.obj (x, y)) c ≫ φ.app (p.functor.obj (x, y)) ⊵ᵣ c
        rw [← cancel_epi (F.functor.map (p.lin (.inl ()) (x, y) c).hom), φ.naturality_assoc]
        erw [hφ (x ⊙ᵣ c) y, hφ x y]
        exact (t.comm (.inl ()) (x, y) c).trans (Category.assoc _ _ _)⟩ }
  lifts {T} q hq := by
    let act := braidedRightAction B X.carrier
    have hT := IsLocallyFinite.abelian (k := k) (C := T.carrier)
    have hE := letI := abelianOfExists hT; h.isEquivalence T.carrier
    obtain ⟨G, ⟨i⟩⟩ := hE.essSurj.mem_essImage (balancedOfPairing q hq)
    let e : ∀ (x : X.carrier) (y : Y.carrier),
        G.1.obj (p.functor.obj (x, y)) ≅ q.functor.obj (x, y) := fun x y =>
      { hom := (i.hom.1.app x).app y
        inv := (i.inv.1.app x).app y
        hom_inv_id := (congrArg (fun t => (t.1.app x).app y) i.hom_inv_id :)
        inv_hom_id := (congrArg (fun t => (t.1.app x).app y) i.inv_hom_id :) }
    refine lifts_of_induced hp hq G.1 G.2 e (fun {x x' y y'} f g => ?_)
      (fun x c y => by
        first
          | exact i.hom.2 x (unmop c) y
          | exact (i.hom.2 x (unmop c) y).symm) h
    have h₁ : G.1.map (p.functor.map (X := (x, y)) (Y := (x', y)) (f, 𝟙 y)) ≫ (e x' y).hom =
        (e x y).hom ≫ q.functor.map (X := (x, y)) (Y := (x', y)) (f, 𝟙 y) :=
      NatTrans.naturality_app i.hom.1 y f
    have h₂ : G.1.map (p.functor.map (X := (x', y)) (Y := (x', y')) (𝟙 x', g)) ≫ (e x' y').hom =
        (e x' y).hom ≫ q.functor.map (X := (x', y)) (Y := (x', y')) (𝟙 x', g) :=
      (i.hom.1.app x').naturality g
    rw [← map_fst_snd f g, G.1.map_comp, Category.assoc, ← map_fst_snd (q := q) f g]
    exact (congrArg (_ ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _)))

end TensorCat.Suspension

end
